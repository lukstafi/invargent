(** Replay of the requirements a call or constructor places on a typed hole. *)

open Defs
open Terms

(** Deterministic work counters for one definition body or test.
    {!Make.run_obs_graph} counts the replay. Constraint generation adds the
    counts for the target lists it built. *)
type obs_stats = {
  obs_target_visits : int;
  (** Graph node visits while sorting each call's and constructor's holes into
      target lists. Unwinding an application and looking for a lambda at its
      head count too. *)
  obs_target_path_checks : int;
  (** Branch paths compared while grouping per-arm targets. *)
  obs_target_entries : int;
  (** Total length of the target lists. *)
  obs_visits : int;
  (** Graph node visits across collection and discovery. *)
  obs_coverage_lookups : int;
  (** Attachment probes per environment and individual probes for partial coverage. *)
  obs_coverage_pass_checks : int;
  (** Environment comparisons and IDs indexed for fragmented coverage. *)
  obs_coverage_pair_checks : int;
  (** Targets compared with a growing run, and runs clipped to inner attachments. *)
  obs_coverage_inserts : int;
  (** Entries inserted into [scoped_covered]. *)
  obs_coverage_removes : int;
  (** Entries removed from [scoped_covered] on scope exit. *)
}

let empty_obs_stats = {
  obs_target_visits = 0;
  obs_target_path_checks = 0;
  obs_target_entries = 0;
  obs_visits = 0;
  obs_coverage_lookups = 0;
  obs_coverage_pass_checks = 0;
  obs_coverage_pair_checks = 0;
  obs_coverage_inserts = 0;
  obs_coverage_removes = 0;
}

let add_obs_stats a b = {
  obs_target_visits = a.obs_target_visits + b.obs_target_visits;
  obs_target_path_checks = a.obs_target_path_checks + b.obs_target_path_checks;
  obs_target_entries = a.obs_target_entries + b.obs_target_entries;
  obs_visits = a.obs_visits + b.obs_visits;
  obs_coverage_lookups = a.obs_coverage_lookups + b.obs_coverage_lookups;
  obs_coverage_pass_checks = a.obs_coverage_pass_checks + b.obs_coverage_pass_checks;
  obs_coverage_pair_checks = a.obs_coverage_pair_checks + b.obs_coverage_pair_checks;
  obs_coverage_inserts = a.obs_coverage_inserts + b.obs_coverage_inserts;
  obs_coverage_removes = a.obs_coverage_removes + b.obs_coverage_removes;
}

let obs_coverage_ops s =
  s.obs_coverage_lookups + s.obs_coverage_pass_checks
  + s.obs_coverage_pair_checks + s.obs_coverage_inserts
  + s.obs_coverage_removes

module Make (Constraint : sig
  type cnstrnt
  val shallow_atoms : formula -> cnstrnt -> formula
end) = struct
  open Constraint

  type guard_observation =
    | Evaluated of cnstrnt
    | Passed of cnstrnt * formula
    (** The guards before an operand: what evaluating them asks, and their
        comparisons. The comparisons hold where the operand runs, but typing
        does not give them to it. *)
    | Entered_let of cnstrnt * typ * atom * (cns_name * formula) list
    | Rigid of {vars : VarSet.t; flexible : bool}
    (** The variables of an enclosing local written scheme, which a hole in
        its definition cannot choose (#432); built only for hole reports.
        Inference itself can specialize those of a [flexible] scheme, written
        with [_]. *)
    | Local_precond of atom * typ list option
    (** Enclosing predicate or lambda link. An inferred local predicate
        carries its uses outside detached branches, so a recovered guard
        cannot specialize its arrow against an existing caller. *)

  type guard_hole_info = {
    gh_kind : guard_hole_kind;
    gh_then_cn : cnstrnt;
    gh_then_chis : int * int;
    gh_then_holes : bool;
    gh_else : (cnstrnt * (int * int) * bool) option;
    gh_ex_link : (int * int * typ * loc) option;
    gh_else_open : (var_name * cnstrnt) option;
    (** The [else] arm of a plain [if], with a result variable of its own in
        place of the hole's goal. *)
    gh_contracts : (int * typ_scheme option Lazy.t) list;
    (** Structural contracts of the local definitions complete at the hole,
        each composed only from contracts completed before it (#1037).
        A definition enclosing the hole is not yet complete, so its
        contract, which would summarize the hole's own body, is absent. *)
    gh_uses : string list;
    (** The local variables the detached branches use (#966). Their
        constraints never reach the observation graph. Inference refuses
        the definition's ordinary holes when any guard has a use, and
        discovery reads another guard's result among them. *)
    gh_asserted : VarSet.t ref;
    (** The left index of each inequality that an [assert num] of the
        definition generated. *)
    gh_instances : (VarSet.t * string) list ref;
    (** The variables of each scheme the definition instantiates, with the
        name of the function or constructor. *)
    gh_calls : loc list ref;
    (** The uses of each recursive definition within its own body. *)
    gh_passing : int list;
    (** The predicates of the inferred definitions that hold the hole, or are
        nested in one that does. What they return can depend on the hole. *)
  }

  (* What an arm of a choice requires of a hole (#1032). *)
  type arm_requirement = {
    ar_premise : formula option;
    (** The facts that select the arm; [None] when the graph cannot state
        them. *)
    ar_binders : VarSet.t;
    (** The variables that the patterns of the premise introduce (#1101). *)
    ar_atoms : formula;
  }

  (* What constraint generation saw at a hole (#432): its expected type, the
     observations of the enclosing patterns, guards and lets, the atoms of the
     constructor applications and calls whose arguments hold it, and the
     environment. The hole itself contributes no constraint, so these are
     captured here rather than read back from the constraint. *)
  type hole_observation = {
    hole_id : int;
    hole_loc : loc;
    hole_goal : typ;
    hole_scope : guard_observation Lazy.t list;
    hole_requires : formula ref;
    hole_arm_requires : arm_requirement list ref;
    (** The report decides whether these bind the hole (#1032). *)
    hole_let_bodies : cnstrnt list ref;
    (** What follows each [let] whose right-hand side holds the hole (#1383). *)
    hole_obs_unavailable : string option ref;
    hole_recursive_use : bool ref;
    (** The program uses a recursive call's result that carries the hole
        (#1031). The report decides whether the use constrains the hole
        (#1099). *)
    hole_unproved : bool ref;
    (** The report rests on what #1153 added: the replay went past a choice or
        took a tuple apart, or the hole must falsify a dead arm's premise.
        Code that the replay does not read can then ask for more. A
        constructor pattern can fix the hole's type there, for instance. The
        report also sets this when it could not read what the item requires
        (#1334). *)
    hole_gamma : (string * typ_scheme) list;
    hole_outer : (string * typ_scheme) list;
    hole_cases : (typ * Holes.split_site) option;
    hole_split_outer : (typ * guard_observation Lazy.t list) option;
    hole_guard : guard_hole_info option;
    hole_in_body : bool;
    hole_seq_eligible : bool ref;
  }

  (* Lightweight evaluation graph built alongside constraint generation when
     holes are present (#470, #543, #675).
     - Replayed to [Goal]: straight-line single-arm lambdas, irrefutable [let]s,
       every arm of a choice whose first arm has a guard or a
       refutable pattern, keeping each arm's premise beside
       what it requires (#1032, #1101, #1153), lexical (non-caller-dependent)
       closures (including captured known scalars), per-arm replay into
       non-shadowed match arm bodies and refutable [let] bodies for lexical
       holes inside those bodies (one arm at a time, keyed by structural branch
       path), direct calls to constrained functions with first-order arguments,
       and unattached guard holes ([hole_seq_eligible]) reached in unused-result
       position ([result_unused]: discarded by [;], wildcard/unit [let], or
       returned directly by the top-level definition) through local closures
       invoked under non-operator saturated unshadowed sequencing ([e1; e2],
       which puts [e1] in a [Seq_discard_scope] frame and [e2] in a
       [Seq_tail_scope] one, as [builtin_progseq] has no precondition). Such a guard
       keeps its report when a branch returns its result from an unused sequence
       tail (#968) or from a discarded operand (#1038). An unshadowed built-in
       [Integer] or [Bool] parameter can receive an [Ov_unknown] or [Ov_hole]
       argument. So can a global with no precondition whose first parameter
       is universally quantified or a built-in scalar, including through a
       single [let k = g] naming that global. Each later parameter of these
       two kinds can too. A tuple passes there when each of its components
       would, unless one is a closure (#1153). Collection also accepts the
       target hole itself when it has a single target. Uninvoked closures contribute nothing.
     - Fail-closed [Unavailable]: applying [Ov_none], [Ov_unknown] or [Ov_hole]
       as a function, passing callbacks or closures to opaque callees or
       constructors, applying an unconstrained local [let rec] or one whose
       RHS captures any outer variable (collection skips its body),
       caller-dependent closures crossing a branch choice,
       refutable [let], or branching/aborting sibling, outer holes captured
       into, applied to, or returned from a branch (an unattached guard hole
       in the body of a captured closure that does not depend on its caller
       keeps its report, #1102, unless an assertion reads its result or code
       that discovery does not replay can reach it), holes in refutable/later
       guards or shadowed arms under an enclosing call or constructor,
       non-enclosing [Oe_abort] or refutable [let] during collection, bare constrained functions ([Ov_cns_ref]) invoked
       outside the attachment that emitted their constraints, hole-bearing
       values returned from sequencing operands (and non-hole values returned
       from consumed sequencing operands, which stay opaque like [d_apply]),
       closures built in a branch or returned at an unused sequence tail,
       a function with captured variables returned by an arm of a choice, an
       [assert false] arm that the hole's value may reach (#1101), unless a
       single integer comparison selects the arm (#1153),
       guard results bound before such a sequence and returned by it (#968),
       holes reached through invoked local closures inside [App] or non-tuple
       [Cons] arguments ([Oe_arg_scope], including all ordinary expression
       holes under sequencing, attached or consumed-result guard holes, and
       shadowed, partially applied, or operator-position [(e1; f) x]
       [builtin_progseq]; recovering arbitrary calls would need a value
       domain), and step-budget exhaustion.
     The item's constraint also holds the uses that the graph refuses to
     follow. Where it leaves the type of an expression hole free,
     [Infer.hole_reports] reports any type instead of the refusal (#1153).
     A report that rests on the replay of a choice outside tail position, on a
     tuple's component or on a dead arm's complement is withheld where the
     item's constraint holds an obligation that nothing has read (#1153). Any
     report on an expression hole or a case split is withheld where the answer
     picks an index that the item's constraint leaves open, since a filling may
     go with another choice (#1211). So is a report where only a package that the
     item infers gives a variable in scope its type (#1318), or only code beneath
     a [let] whose package can have no value (#1337). The answer to a guard hole
     is not checked for that.
     The graph does not know that a [let] opens a package, since inference
     decides it later, so it counts what the body asks as asked on every path.
     [Infer.hole_reports] finds each of these requirements in the item's
     constraint and puts it beneath the condition under which the package has a
     value (#1337).
     Discovery (#774) tracks a hole returned as a value separately from a hole in
     an unevaluated body. A later use as an operator or argument after a
     [let] or a partial application can fall outside the original attachment.
     A use beyond that attachment makes the hole unavailable. A direct call
     to a global without a precondition can pass the result on. A trusted
     scalar result or a straight-line lambda that ignores its argument
     ends the flow of that argument.
     Discovery marks a hole whose value leaves a local function through a
     recursive call's result that the program uses (#1031). [Infer.hole_reports]
     refuses a marked hole unless the item's constraint shows that nothing
     constrains it (#1099). A marked guard hole is always refused. Within its own
     definition a function's name is an inner reference, and [Ov_recur] stands
     for what applying one gives, through aliases and partial applications.
     Each such call has a fresh instance of the function's scheme, so an
     arithmetic operand and a pattern that inspects the result count as uses
     too. A result that is discarded, never used, forwarded, or returned again
     is not a use. A complete written scheme fixes the instance, so its calls
     refuse nothing.
     Passing the result to a call is a use, whatever the callee does with it.
     Only a global function whose scheme leaves the argument free passes it on.
     A function that carries the result counts like the result itself. A
     closure over it is read even when it is never called: the arms of a
     function share a type, a written type constrains what a definition
     returns, and a guard constrains its operands.
     Some marks are wider than needed. A function that ignores the result, or
     only returns it, still counts as a use. So does unpacking a tuple bound to
     a name, and a second argument to a global function that took the result.
     The constraint clears these when the hole can have any type. A hole with a
     type of its own stays refused: a captured hole after arithmetic, for
     instance, although its type is not generalized. When the used value is a
     function, be it a recursive call's result or the recursive function itself,
     every hole written in it or reached through its captures is marked, even
     one it does not return. The same goes for a function whose application
     gives the used value.
     Two cases stay outside: the recursive calls of a toplevel definition,
     whose name the graph does not bind, and the type [()] a sequence or a unit
     pattern gives a discarded result. For an expression hole (#1100) or a
     case split (#1171) that the graph does not refuse, [Infer.hole_reports]
     reads what such uses require from the item's constraint. The arms of a
     split take over what it requires. The hole is refused where those
     requirements could restrict an index or a type that a caller chooses, and
     where the hole's type decides whether an arm is reachable (#1151). Where
     only its index does, the report has a note (#1242). It is also refused
     where a call of a function that holds the hole changes the type of a
     parameter, so that a filling may have another type at the call than at the
     hole (#1267, #1317). A guard hole takes only the check of its edit from
     such a reading (#1156), so two more uses can leave its goal too general:
     one of a recursive call's result behind a [let rec] alias (#1099), and one
     of a local [let rec]'s result after its definition, as in [g 1 + 1] (#1100).
     Closures, recursive definitions, and ambiguous sets are hash-consed.
     Emitted constraints deduplicate by [oe_id] and calls memoize. Discovery
     skips collection for unavailable holes and reuses independent inner
     attachments while retracing an enclosing collection. It skips unchanged
     reverse-sibling walks in [Oe_seq]/[Oe_bag]/[Oe_app]. *)
  type arg_scope_kind =
    | Ordinary_scope
    | Seq_discard_scope
    | Seq_tail_scope

  type obs_step =
    | Step_arm of int * int
    | Step_refut_let of int

  type obs_expr = {
    oe_id : int;
    oe_fvs : string list;
    oe_lo : int;
    oe_hi : int;
    oe_kind : obs_kind;
  }
  and obs_arm = {
    oa_whole : string list;
    oa_other : string list;
    oa_vars : string list;
    oa_ignores_argument : bool;
    oa_guarded : bool;
    oa_first_guard : obs_expr option;
    oa_later_guards : obs_expr list;
    oa_body : obs_expr;
    oa_dead : loc option;
    (** Where the [assert false] is that the arm consists of. *)
    oa_has_prem : bool;
    oa_binders : VarSet.t;
    oa_pattern : formula;
    (** What a match with the arm's pattern establishes about the scrutinee
        and the variables [oa_binders] that the pattern introduces. *)
    oa_premise : cnstrnt option;
    (** What the arm's guards establish for its body, or [None] when a guard
        hole also decides its selection. *)
  }
  (* The scheme a [let rec] gives its name: inferred, a partial signature, or
     a complete one. *)
  and scheme_source = Inferred_scheme | Partial_scheme | Complete_scheme
  and obs_kind =
    | Oe_cns of cnstrnt list
    | Oe_hole of hole_observation
    | Oe_abort
    | Oe_seq of obs_expr list * obs_expr option
    | Oe_bag of obs_expr list
    | Oe_var of string * (int * (bool list * bool) option) option
    | Oe_global_alias of string * string
    | Oe_lam of cnstrnt * obs_arm list * obs_arm list
    | Oe_app of obs_expr * obs_expr
    | Oe_let of string list * string list * obs_expr * obs_expr * bool * bool
    (** The flags are the pattern's [oa_has_prem], and whether it fixes the
        shape of a part of the value, beyond [()] and the tuples written in
        place. *)
    | Oe_letrec of string * obs_expr * obs_expr * scheme_source
    (** The flag says that the definition has a complete written scheme. Its
        recursive calls use that scheme and cannot constrain its holes. *)
    | Oe_attach of hole_observation list
        * (obs_step list * hole_observation list) list
        * hole_observation list * obs_expr
    | Oe_arg_scope of int list * arg_scope_kind * obs_expr

  type result_scope = In_spine | Escaped

  (* What a bag holds beside the values it lists, in increasing order: an
     unknown value or a function, then a function whose body can use a
     captured variable. *)
  type bag_rest = Nothing_else | Opaque_part | Closure_part

  type obs_val =
    | Ov_none
    | Ov_unknown
    (* Only collection's single target may pass an opaque parameter. *)
    | Ov_hole of int option
    | Ov_result of hole_observation * result_scope
    | Ov_recur of recur
    | Ov_exhausted
    | Ov_cns_ref of int * int * (bool list * bool) option
    | Ov_rec_def of rec_def * rec_ref
    | Ov_cns_rec of int * int * (bool list * bool) option * rec_def * obs_val
    | Ov_bag of int * int list * obs_val list * bag_rest
    | Ov_ambiguous of int * obs_val list
    | Ov_lam of int * int * obs_arm list * obs_arm list * (string * obs_val) list * bool * bool
  and rec_def = {
    rd_id : int;
    (** The first of four value ids, one for each [rec_ref]. *)
    rd_written : bool;
    rd_cap_vals : obs_val list;
    rd_has_capture : bool;
    mutable rd_val : obs_val;
    (** A definition can be an alias of another, but no chain of aliases
        returns to its start: [Terms.let_rec_error] refuses a right-hand side
        that evaluates to its own name (#1082). *)
    mutable rd_has_h : bool;
    mutable rd_caller_dep : bool;
  }
  and rec_ref = {
    rf_inner : bool;
    (** The name within its definition. *)
    rf_passed : bool;
    (** A parameter bound to the definition, which depends on the caller. *)
  }
  (* What an inner reference's application returns. *)
  and recur = {
    rr_id : int;
    rr_source : recur_source;
    rr_written : bool;
    rr_depth : int;
    mutable rr_used : bool;
  }
  and recur_source =
    | Rs_pending of int
    (** The result of a lambda or of a cached expression, by [oe_id], read
        while its walk is under way. All its walks share this value: one for
        each would let closures that capture it grow without end. *)
    | Rs_value of obs_val
    | Rs_applied of recur
    (** The result of applying a pending result. *)

  (* A pending result applied to more arguments than this counts as used. *)
  let recur_depth_limit = 8
  let obs_step_budget = 4096
  let obs_exhausted_msg = "hole requirement replay exceeded step budget"
  let obs_ambiguous_msg = "hole requirement depends on an unresolved branch"
  (* An unknown value can hold a function that has requirements of its own, and
     the graph does not follow what a declared function does with it. The type of
     the parameter rules that out only for an integer or a Boolean. *)
  let obs_other_parameter_msg =
    "hole requirement depends on a call with a parameter that the function's type does not make an integer or a Boolean"
  let obs_external_cb_msg = "hole requirement depends on a constrained function passed as a callback"
  let obs_indirect_target_msg = "hole requirement depends on an invoked local closure"
  let obs_picked_msg = "hole requirement depends on an index or a type that inference picked"
  let obs_later_use_msg = "hole requirement depends on a later use of its result"
  (* For a hole that decides this and whose goal can be wrong. *)
  let obs_reachable_msg = "a match arm could become unreachable, depending on the hole's value"
  (* Not a refusal, but the note [Holes.incomplete]. *)
  let obs_incomplete_msg =
    "a filling can meet everything listed here and still make a match arm unreachable"
  let obs_left_out_msg = "the definition can ask more of its inputs than is listed here"
  let obs_same_constructors_msg =
    "types that a conditional requirement equates at one index have the same constructors at all"
  let obs_callers_msg = "hole requirement may restrict an index or a type that a caller chooses"
  let obs_recursive_use_msg = "hole requirement depends on a use of a recursive call's result"
  let obs_detached_guard_msg =
    "hole requirement may depend on the detached branches of a guard hole"

  let outer_ref = {rf_inner = false; rf_passed = false}

  (* Cache keys reserve 0 through -3 for fixed values and positive IDs for
     interned values. Each hole h (starting at 1) gets three distinct keys
     so a collection target (-4 - 3h) cannot stand for a result inside its
     application spine (-5 - 3h) or one that has escaped it (-6 - 3h). *)
  let obs_val_id = function
    | Ov_none -> 0
    | Ov_exhausted -> -1
    | Ov_unknown -> -2
    | Ov_hole None -> -3
    | Ov_hole (Some hid) -> -4 - 3 * hid
    | Ov_result (h, In_spine) -> -5 - 3 * h.hole_id
    | Ov_result (h, Escaped) -> -6 - 3 * h.hole_id
    | Ov_rec_def (rd, r) ->
      rd.rd_id + (if r.rf_inner then 1 else 0) + (if r.rf_passed then 2 else 0)
    | Ov_recur r -> r.rr_id
    | Ov_cns_ref (id, _, _)
    | Ov_cns_rec (id, _, _, _, _)
    | Ov_bag (id, _, _, _)
    | Ov_ambiguous (id, _)
    | Ov_lam (id, _, _, _, _, _, _) -> id

  let rec obs_val_has_holes = function
    | Ov_none | Ov_unknown | Ov_hole _ | Ov_exhausted | Ov_cns_ref _ -> false
    | Ov_result (_, scope) -> scope = Escaped
    | Ov_recur _ -> true
    | Ov_rec_def (rd, _) -> rd.rd_has_h
    | Ov_cns_rec (_, _, _, _, cur) -> obs_val_has_holes cur
    | Ov_bag (_, _, vs, _) | Ov_ambiguous (_, vs) -> vs <> []
    | Ov_lam (_, _, _, _, _, has_h, _) -> has_h

  let rec obs_val_caller_dep = function
    | Ov_lam (_, _, _, _, _, _, caller_dep) -> caller_dep
    | Ov_rec_def (rd, r) -> r.rf_passed || rd.rd_caller_dep
    | Ov_cns_rec (_, _, _, _, cur) -> obs_val_caller_dep cur
    | _ -> false

  (* Whether a value holds a function whose body could use a hole through a
     captured variable. Collection reads its uses only when it is called. *)
  let hides_uses = function
    | Ov_lam (_, _, _, _, captured, _, _) -> captured <> []
    | Ov_rec_def (rd, _) | Ov_cns_rec (_, _, _, rd, _) -> rd.rd_has_capture
    | Ov_bag (_, _, _, rest) -> rest = Closure_part
    | _ -> false

  let bind_obs_unknown env vars =
    List.fold_left (fun acc x -> (x, Ov_unknown) :: acc) env vars

  let collect_hole_vals vs =
    let seen = ref [] in
    let rec add acc v =
      match v with
      | Ov_ambiguous (_, inner) | Ov_bag (_, _, inner, _) ->
        List.fold_left add acc inner
      | Ov_rec_def (rd, _) ->
        if List.mem rd.rd_id !seen then acc
        else begin
          seen := rd.rd_id :: !seen;
          add acc rd.rd_val
        end
      | Ov_cns_rec (_, _, _, _, cur) -> add acc cur
      | Ov_result _ | Ov_recur _ | Ov_lam (_, _, _, _, _, true, _) ->
        if List.exists (fun y -> obs_val_id y = obs_val_id v) acc then acc else v :: acc
      | _ -> acc in
    List.sort (fun a b -> compare (obs_val_id a) (obs_val_id b)) (List.fold_left add [] vs)

  let collect_bag_info vs =
    let exhausted = ref false in
    let rest = ref Nothing_else in
    let found part = rest := max !rest part in
    let cns_ids = ref [] in
    let hole_vs = ref [] in
    let seen_rec = ref [] in
    let add_cns cid =
      if not (List.mem cid !cns_ids) then cns_ids := cid :: !cns_ids in
    let add_hole v =
      if not (List.exists (fun y -> obs_val_id y = obs_val_id v) !hole_vs) then
        hole_vs := v :: !hole_vs in
    let rec scan = function
      | Ov_none -> ()
      | Ov_unknown | Ov_hole _ -> found Opaque_part
      | (Ov_result _ | Ov_recur _) as v -> found Opaque_part; add_hole v
      | Ov_exhausted -> exhausted := true
      | Ov_cns_ref (_, cid, _) -> add_cns cid
      | Ov_rec_def (rd, r) as v ->
        (* The body alone would not show that this is a recursive use. *)
        if r.rf_inner && rd.rd_has_h && not rd.rd_written then begin
          found Opaque_part;
          add_hole v
        end;
        if not (List.mem rd.rd_id !seen_rec) then begin
          seen_rec := rd.rd_id :: !seen_rec;
          List.iter scan rd.rd_cap_vals;
          scan rd.rd_val
        end
      | Ov_cns_rec (_, cid, _, rd, cur) ->
        add_cns cid;
        scan (Ov_rec_def (rd, outer_ref));
        scan cur
      | Ov_bag (_, cids, hvs, part) ->
        found part;
        List.iter add_cns cids;
        List.iter add_hole hvs
      | Ov_ambiguous (_, hvs) ->
        found Opaque_part;
        List.iter add_hole hvs
      | Ov_lam (_, _, _, _, _, has_h, _) as v ->
        found (if hides_uses v then Closure_part else Opaque_part);
        if has_h then add_hole v in
    List.iter scan vs;
    !exhausted,
    List.sort compare !cns_ids,
    List.sort (fun a b -> compare (obs_val_id a) (obs_val_id b)) !hole_vs,
    !rest

  let captured_obs_entries fvs env =
    List.filter_map (fun x ->
        match List.assoc_opt x env with
        | None -> None
        | Some v -> Some (x, obs_val_id v, v)) fvs

  let arm_oes arm =
    let gs = match arm.oa_first_guard with
      | Some g -> g :: arm.oa_later_guards
      | None -> arm.oa_later_guards in
    arm.oa_body :: gs

  let is_straight_line_lam arms shadowed_arms =
    shadowed_arms = [] &&
    match arms with
    | [arm] -> not arm.oa_guarded && not arm.oa_has_prem && arm.oa_dead = None
    | _ -> false

  let ignores_argument = function
    | Ov_lam (_, _, arms, shadowed, _, _, _) when is_straight_line_lam arms shadowed ->
      (List.hd arms).oa_ignores_argument
    | _ -> false

  let rec is_immediate_choice oe =
    match oe.oe_kind with
    | Oe_lam (_, arms, shadowed_arms) -> not (is_straight_line_lam arms shadowed_arms)
    | Oe_seq (_, Some ret) -> is_immediate_choice ret
    | Oe_attach (_, _, _, inner) | Oe_arg_scope (_, _, inner) -> is_immediate_choice inner
    | _ -> false

  type result_pos =
    | Pos_discarded
    | Pos_tail
    | Pos_consumed

  (* The arms entered on the way to a collected constraint. The premise and
     the binders are as in [arm_requirement]. *)
  type arm_context = {
    ac_id : int;
    ac_premise : formula option;
    ac_binders : VarSet.t;
    mutable ac_atoms : formula;
  }

  type reached_summary = {
    rs_id : int;
    mutable rs_direct : (hole_observation * result_pos) list;
    mutable rs_children : (reached_summary * result_pos) list;
  }

  (* [unknown_params] gives, for the scheme of a function, which parameters
     admit an unknown argument, and whether the result is a built-in scalar. *)
  let run_obs_graph ?on_hole_obs ?(globals : (string * typ_scheme) list = [])
      ?(unknown_params = fun _ -> None) recorded root =
    let visits = ref 0 in
    let coverage_lookups = ref 0 in
    let coverage_pass_checks = ref 0 in
    let coverage_pair_checks = ref 0 in
    let coverage_inserts = ref 0 in
    let coverage_removes = ref 0 in
    let lam_intern = Hashtbl.create 32 in
    let rec_def_intern = Hashtbl.create 16 in
    let caller_dep_intern = Hashtbl.create 32 in
    let cns_ref_intern = Hashtbl.create 16 in
    let cns_rec_intern = Hashtbl.create 16 in
    let bag_intern = Hashtbl.create 16 in
    let amb_intern = Hashtbl.create 16 in
    let next_val_id = ref 0 in
    let next_summary_id = ref 0 in
    let attached_done = Hashtbl.create 32 in
    (* Each enclosing collection contributes its exact target ranges and
       captured environment at each independent inner attachment. *)
    let scoped_covered = Hashtbl.create 32 in
    let tainted_walk_cache = Hashtbl.create 32 in
    let has_holes (lo, hi) oe = oe.oe_lo <= oe.oe_hi && oe.oe_lo <= hi && lo <= oe.oe_hi in
    let intersect (lo1, hi1) (lo2, hi2) = (max lo1 lo2, min hi1 hi2) in
    let set_hole_unavailable msg h =
      if !(h.hole_obs_unavailable) = None then h.hole_obs_unavailable := Some msg in
    let iter_holes_in (lo, hi) f =
      List.iter (fun h ->
          if lo <= h.hole_id && h.hole_id <= hi then f h)
        recorded in
    (* The roots share one [seen] table, so a graph several roots capture
       is traversed once. *)
    let iter_vals_holes ?(on_recur = ignore) ?on_result allowed f vs =
      let on_result = Option.value ~default:f on_result in
      let seen = Hashtbl.create 8 in
      let rec visit = function
        | Ov_none | Ov_unknown | Ov_hole _ | Ov_exhausted | Ov_cns_ref _ -> ()
        | Ov_result (_, In_spine) -> ()
        | Ov_recur r -> on_recur r
        | Ov_result (h, Escaped) ->
          let lo, hi = allowed in
          if lo <= h.hole_id && h.hole_id <= hi then on_result h
        | Ov_rec_def (rd, _) ->
          if not (Hashtbl.mem seen rd.rd_id) then begin
            Hashtbl.add seen rd.rd_id ();
            visit rd.rd_val
          end
        | Ov_cns_rec (_, _, _, _, cur) -> visit cur
        | Ov_bag (_, _, vs, _) | Ov_ambiguous (_, vs) -> List.iter visit vs
        | Ov_lam (id, _, arms, _, cap_env, has_h, _) ->
          if has_h && not (Hashtbl.mem seen id) then begin
            Hashtbl.add seen id ();
            List.iter (fun arm ->
                List.iter (fun oe ->
                    if has_holes allowed oe then
                      iter_holes_in (intersect allowed (oe.oe_lo, oe.oe_hi)) f)
                  (arm_oes arm))
              arms;
            List.iter (fun (_, cv) -> visit cv) cap_env
          end in
      List.iter visit vs in
    let iter_val_holes allowed f v = iter_vals_holes allowed f [v] in
    let use_recur r = if not r.rr_written then r.rr_used <- true in
    let mark_val_holes_unavailable msg allowed v =
      iter_vals_holes ~on_recur:use_recur allowed (set_hole_unavailable msg) [v] in
    (* A branch may call a closure it captures as if it had defined it
       there (#1102). That suits an unattached guard in the closure's body:
       no call encloses it, so its report depends only on where its result
       goes, which the walk of each arm follows. Every other hole the value
       reaches is refused: an attached one could be charged with a callback
       that only this branch supplies, and a result was computed outside the
       branch. A closure that depends on its caller is refused whole.
       Returns whether the arms can reach such a guard. *)
    let entered = Hashtbl.create 8 in
    let refuse_entered ?except msg vs =
      iter_vals_holes (1, max_int) (fun h ->
          if Hashtbl.mem entered h.hole_id && except <> Some h.hole_id then
            set_hole_unavailable msg h) vs in
    (* Code that the walks do not replay can still use an admitted guard:
       the detached branches of another guard, a shadowed arm, or a closure
       that nothing calls. *)
    let detached_uses = ref [] in
    (* An assertion constrains its operands, and no report on a guard states
       what it asks of the guard's result. *)
    let asserted_vals = ref [] in
    let built_lams = Hashtbl.create 32 in
    let enter_captured msg allowed v =
      let found = ref false in
      let refuse = set_hole_unavailable msg in
      (match v with
       | (Ov_lam _ | Ov_rec_def _ | Ov_cns_rec _) when not (obs_val_caller_dep v) ->
         iter_vals_holes ~on_recur:use_recur ~on_result:refuse allowed (fun h ->
             if !(h.hole_seq_eligible) then begin
               found := true;
               Hashtbl.replace entered h.hole_id ()
             end else refuse h) [v]
       | _ -> mark_val_holes_unavailable msg allowed v);
      !found in
    let merge_intervals ivs =
      let sorted = List.sort (fun (a1, b1) (a2, b2) ->
          let c = compare a1 a2 in if c <> 0 then c else compare b1 b2) ivs in
      let rec coalesce = function
        | [] -> []
        | [x] -> [x]
        | (a1, b1) :: (a2, b2) :: rest when a2 <= b1 + 1 ->
          coalesce ((a1, max b1 b2) :: rest)
        | x :: rest -> x :: coalesce rest in
      coalesce sorted in
    let val_intervals_cache = Hashtbl.create 32 in
    let val_hole_intervals v =
      let seen = Hashtbl.create 8 in
      let rec collect acc = function
        | Ov_none | Ov_unknown | Ov_hole _ | Ov_recur _ | Ov_exhausted | Ov_cns_ref _ -> acc, true
        | Ov_result (h, _) -> (h.hole_id, h.hole_id) :: acc, true
        | Ov_rec_def (rd, _) ->
          if not rd.rd_has_h then acc, true
          else if Hashtbl.mem seen rd.rd_id then acc, false
          else begin
            Hashtbl.add seen rd.rd_id ();
            let acc', complete = collect acc rd.rd_val in
            acc', complete && rd.rd_val <> Ov_none
          end
        | Ov_cns_rec (_, _, _, _, cur) -> collect acc cur
        | Ov_bag (id, _, vs, _) | Ov_ambiguous (id, vs) ->
          if vs = [] then acc, true
          else begin
            match Hashtbl.find_opt val_intervals_cache id with
            | Some cached -> cached @ acc, true
            | None ->
              let raw, complete =
                List.fold_left (fun (a, c) x ->
                    let a', c' = collect a x in a', c && c')
                  ([], true) vs in
              let ivs = merge_intervals raw in
              if complete then Hashtbl.replace val_intervals_cache id ivs;
              ivs @ acc, complete
          end
        | Ov_lam (id, _, arms, _, cap_env, has_h, _) ->
          if not has_h then acc, true
          else begin
            match Hashtbl.find_opt val_intervals_cache id with
            | Some cached -> cached @ acc, true
            | None ->
              if Hashtbl.mem seen id then acc, false
              else begin
                Hashtbl.add seen id ();
                let own =
                  List.fold_left (fun acc arm ->
                      List.fold_left (fun acc oe ->
                          if oe.oe_lo <= oe.oe_hi then (oe.oe_lo, oe.oe_hi) :: acc else acc)
                        acc (arm_oes arm))
                    [] arms in
                let raw, complete =
                  List.fold_left (fun (a, c) (_, cv) ->
                      let a', c' = collect a cv in a', c && c')
                    (own, true) cap_env in
                let ivs = merge_intervals raw in
                if complete then Hashtbl.replace val_intervals_cache id ivs;
                ivs @ acc, complete
              end
          end in
      merge_intervals (fst (collect [] v)) in
    let intersect_intervals allowed ivs =
      List.filter_map (fun r ->
          let lo, hi = intersect allowed r in
          if lo <= hi then Some (lo, hi) else None)
        ivs in
    (* Target order follows the argument traversal. Extend either end of
       a run, but never bridge a gap left by another arm or a skipped hole. *)
    let target_ranges targets =
      let add ranges h =
        let id = h.hole_id in
        match ranges with
        | [] -> [id, id]
        | (lo, hi) :: rest ->
          incr coverage_pair_checks;
          if id = lo - 1 then (id, hi) :: rest
          else if id = hi + 1 then (lo, id) :: rest
          else (id, id) :: ranges in
      let ranges = List.fold_left add [] targets in
      ranges, List.length ranges in
    let intern_ambiguous vs =
      let hole_vs = collect_hole_vals vs in
      let key = List.map obs_val_id hole_vs in
      match Hashtbl.find_opt amb_intern key with
      | Some v -> v
      | None ->
        incr next_val_id;
        let v = Ov_ambiguous (!next_val_id, hole_vs) in
        Hashtbl.add amb_intern key v;
        v in
    let intern_cns_ref cns_id params_opt =
      match params_opt with
      | Some ([], true) -> Ov_none
      | Some ([], false) -> Ov_unknown
      | _ ->
        let key = (cns_id, params_opt) in
        match Hashtbl.find_opt cns_ref_intern key with
        | Some v -> v
        | None ->
          incr next_val_id;
          let v = Ov_cns_ref (!next_val_id, cns_id, params_opt) in
          Hashtbl.add cns_ref_intern key v;
          v in
    let step_cns_params = function
      | Some (_ :: rest, ret_sc) -> Some (rest, ret_sc)
      | Some ([], ret_sc) -> Some ([], ret_sc)
      | None -> None in
    let next_param_trusted_scalar = function
      | Some (s :: _, _) -> s
      | _ -> false in
    let intern_cns_rec cns_id params_opt rd cur =
      let key = (cns_id, params_opt, rd.rd_id, obs_val_id cur) in
      match Hashtbl.find_opt cns_rec_intern key with
      | Some v -> v
      | None ->
        incr next_val_id;
        let v = Ov_cns_rec (!next_val_id, cns_id, params_opt, rd, cur) in
        Hashtbl.add cns_rec_intern key v;
        v in
    let intern_bag_parts cns_ids hole_vs rest =
      if cns_ids = [] && hole_vs = [] && rest = Nothing_else then Ov_none
      else
        let key = (cns_ids, List.map obs_val_id hole_vs, rest) in
        match Hashtbl.find_opt bag_intern key with
        | Some v -> v
        | None ->
          incr next_val_id;
          let v = Ov_bag (!next_val_id, cns_ids, hole_vs, rest) in
          Hashtbl.add bag_intern key v;
          v in
    let intern_bag vs =
      let exhausted, cns_ids, hole_vs, rest = collect_bag_info vs in
      if exhausted then Ov_exhausted else intern_bag_parts cns_ids hole_vs rest in
    let bind_obs_env env whole_names other_names v =
      let env =
        if other_names = [] then env
        else
          let comp = match v with
            | Ov_none -> Ov_none
            | Ov_unknown -> Ov_unknown
            | Ov_exhausted -> Ov_exhausted
            | Ov_bag _ -> v
            | _ -> intern_bag [v] in
          List.fold_left (fun acc x -> (x, comp) :: acc) env other_names in
      List.fold_left (fun acc x -> (x, v) :: acc) env whole_names in
    let rec mark_caller_dep = function
      | Ov_lam (id, oe_id, arms, shadowed_arms, cap_env, has_h, false) ->
        (match Hashtbl.find_opt caller_dep_intern id with
         | Some v -> v
         | None ->
           incr next_val_id;
           let v = Ov_lam (!next_val_id, oe_id, arms, shadowed_arms, cap_env, has_h, true) in
           Hashtbl.add caller_dep_intern id v;
           v)
      | Ov_rec_def (rd, r) -> Ov_rec_def (rd, {r with rf_passed = true})
      | Ov_cns_rec (_, cns_id, params_opt, rd, cur) ->
        intern_cns_rec cns_id params_opt rd (mark_caller_dep cur)
      | v -> v in
    let intern_lam oe_id fvs arms shadowed_arms env =
      let entries = captured_obs_entries fvs env in
      let key = (oe_id, List.map (fun (x, id, _) -> (x, id)) entries) in
      match Hashtbl.find_opt lam_intern key with
      | Some v -> v
      | None ->
        incr next_val_id;
        let cap_env = List.map (fun (x, _, v) -> (x, v)) entries in
        let has_h =
          List.exists (fun arm ->
              List.exists (fun oe -> oe.oe_lo <= oe.oe_hi) (arm_oes arm)) arms
          || List.exists (fun (_, v) -> obs_val_has_holes v) cap_env in
        let caller_dep = List.exists (fun (_, v) -> obs_val_caller_dep v) cap_env in
        let v = Ov_lam (!next_val_id, oe_id, arms, shadowed_arms, cap_env, has_h, caller_dep) in
        Hashtbl.add lam_intern key v;
        v in
    (* A partial application can still hold its first argument. On exit
       from its attachment and on entry to an enclosing one, follow the
       evaluated captures and preserve sharing within that scope. *)
    let map_results change =
      let mapped = Hashtbl.create 8 in
      let rec visit = function
        | Ov_bag (_, ids, vs, rest) ->
          intern_bag_parts ids (List.map visit vs) rest
        | Ov_ambiguous (_, vs) -> intern_ambiguous (List.map visit vs)
        | Ov_lam (id, oid, arms, shadowed, caps, _, dep) as v ->
          (match Hashtbl.find_opt mapped id with
           | Some r -> r
           | None ->
             let caps' = List.map (fun (x, cv) -> x, visit cv) caps in
             let r =
               if List.for_all2 (fun (_, a) (_, b) -> a == b) caps caps' then v
               else
                 let r = intern_lam oid (List.map fst caps') arms shadowed caps' in
                 if dep then mark_caller_dep r else r in
             Hashtbl.add mapped id r;
             r)
        | v -> change v in
      visit in
    let escape = map_results (function
        | Ov_result (h, In_spine) -> Ov_result (h, Escaped)
        | v -> v) in
    let within_argument known_ids v =
      if known_ids = [] then v
      else map_results (function
          | Ov_result (h, Escaped) when List.mem h.hole_id known_ids ->
            Ov_result (h, In_spine)
          | v -> v) v in
    let taint_val_for_branch v =
      if obs_val_caller_dep v then intern_ambiguous [v] else v in
    let taint_caller_dep_opt env =
      if not (List.exists (fun (_, v) -> obs_val_caller_dep v) env)
      then None
      else
        let seen = Hashtbl.create 16 in
        let changed = ref false in
        let env' =
          List.map (fun (x, v) ->
              if Hashtbl.mem seen x then (x, v)
              else begin
                Hashtbl.add seen x ();
                if obs_val_caller_dep v then begin
                  changed := true;
                  (x, intern_ambiguous [v])
                end else (x, v)
              end)
            env in
        if !changed then Some env' else None in
    let taint_caller_dep env =
      match taint_caller_dep_opt env with
      | Some env' -> env'
      | None -> env in
    (* Discovery can see a branch inside a recursive body that collection
       skips. Keep those environments distinct. A scalar result can stand
       for a collected reference. Applying that reference inside the attachment
       would have failed collection or set [used_outer]. Reversing the roles
       could hide a callback that only discovery sees.
       Collection already treated a non-target result as an opaque hole.
       Discovery knowing its source cannot add requirements to that pass. *)
    let covers discovered collected =
      List.equal (fun (x, id, v) (y, cid, cv) ->
          x = y && (id = cid || match v, cv with
            | Ov_result _, Ov_hole None -> true
            | Ov_none, Ov_cns_ref _ -> true
            | _ -> false))
        discovered collected in
    let intern_rec_def letrec_oe_id env x rhs written =
      let outer_fvs = List.filter (fun y -> y <> x) rhs.oe_fvs in
      let rhs_outer = captured_obs_entries outer_fvs env in
      let key = (letrec_oe_id, List.map (fun (y, id, _) -> (y, id)) rhs_outer) in
      let rd =
        match Hashtbl.find_opt rec_def_intern key with
        | Some rd -> rd
        | None ->
          let rd_id = !next_val_id + 1 in
          next_val_id := !next_val_id + 4;
          let rd = {
            rd_id;
            rd_written = (written = Complete_scheme);
            rd_cap_vals = List.map (fun (_, _, v) -> v) rhs_outer;
            rd_has_capture = outer_fvs <> [];
            rd_val = Ov_none;
            rd_has_h = rhs.oe_lo <= rhs.oe_hi
                       || List.exists (fun (_, _, v) -> obs_val_has_holes v) rhs_outer;
            rd_caller_dep = List.exists (fun (_, _, v) -> obs_val_caller_dep v) rhs_outer;
          } in
          Hashtbl.add rec_def_intern key rd;
          rd in
      rd, (x, Ov_rec_def (rd, {outer_ref with rf_inner = true})) :: env in
    let lookup_var env x cns_ref_opt =
      match List.assoc_opt x env with
      | Some (Ov_rec_def (rd, _) as v) ->
        (match cns_ref_opt with
         | Some (cns_id, params_opt) -> intern_cns_rec cns_id params_opt rd v
         | None -> v)
      | Some Ov_none ->
        (match cns_ref_opt with
         | Some (cns_id, params_opt) -> intern_cns_ref cns_id params_opt
         | None -> Ov_none)
      | Some Ov_unknown | None ->
        (match cns_ref_opt with
         | Some (cns_id, params_opt) -> intern_cns_ref cns_id params_opt
         | None -> Ov_unknown)
      | Some v -> v in
    let global_without_precondition env e =
      match e.oe_kind with
      | Oe_seq (_, Some {oe_kind = Oe_var (x, None); _})
          when not (List.mem_assoc x env) -> Some x
      | _ -> None in
    (* The original scheme tells us what the callee can do with its
       argument. The local binding remains monomorphic, so discovery
       must still check later uses of a hole passed through it. *)
    let original_scheme env e =
      let origin = match e.oe_kind with
        | Oe_seq (_, Some {oe_kind = Oe_global_alias (_, g); _}) -> Some g
        | _ -> global_without_precondition env e in
      Option.bind origin (fun x -> List.assoc_opt x globals) in
    let polymorphic_argument env e =
      match original_scheme env e with
      | Some (vs, [], Fun (TVar v, _)) -> List.mem v vs
      | _ -> false in
    (* A global with no precondition whose first parameter admits an unknown
       argument passes for a constrained one whose only constraint is its
       type (#1101). The emitted type equations link the argument to the
       result when the scheme shares their type variable. The answer is [Error]
       with the reason where the parameter admits no unknown argument. *)
    let known_callee env e =
      match e.oe_kind, original_scheme env e with
      | Oe_seq ({oe_id; oe_kind = Oe_cns _; _} :: _, _), Some ((_, [], _) as scheme) ->
        (match unknown_params scheme with
         | Some (true :: _, _) as params -> Ok (Some (intern_cns_ref oe_id params))
         | Some (false :: _, _) -> Error obs_other_parameter_msg
         | _ -> Ok None)
      | _ -> Ok None in
    let collect_for_hole ~path ~single_target env oe =
      let emitted = Hashtbl.create 32 in
      let every_path = {ac_id = 0; ac_premise = Some []; ac_binders = VarSet.empty; ac_atoms = []} in
      let arm_contexts = Hashtbl.create 8 in
      let context = ref every_path in
      let collected = Hashtbl.create 32 in
      let visited_attaches = ref [] in
      (* Each frame carries its 1-based stack depth and [used_outer] flag.
         Two stacks in the same collection share their common ancestor as a
         physical tail, so [mark_outer_scopes] aligns depths in O(diff) steps. *)
      let open_attaches : (int * bool ref) list ref = ref [] in
      let applied_cns_stack : int list ref list ref = ref [] in
      let active_cache = Hashtbl.create 32 in
      let steps = ref 0 in
      let unavailable = ref None in
      let set_unavail msg = if !unavailable = None then unavailable := Some msg in
      let past_choice = ref false in
      let emit id cns =
        if not (Hashtbl.mem emitted id) then
          Hashtbl.add emitted id !open_attaches;
        (* A constraint first met under a guard can recur on every path. *)
        let ctx = !context in
        if not (Hashtbl.mem collected (id, every_path.ac_id)
                || Hashtbl.mem collected (id, ctx.ac_id)) then begin
          Hashtbl.add collected (id, ctx.ac_id) ();
          ctx.ac_atoms <- List.fold_left shallow_atoms ctx.ac_atoms cns
        end in
      let in_context ctx f =
        let saved = !context in
        context := ctx;
        Fun.protect ~finally:(fun () -> context := saved) f in
      (* [stage] separates what an arm's pattern establishes from what its
         guards add. [extend] adds the facts of that stage. *)
      let arm_context stage lam_oe_id idx binders extend =
        let parent = !context in
        match parent.ac_premise with
        | None -> parent
        | Some facts ->
          let ac_premise = extend facts in
          let unchanged = match ac_premise with
            | Some facts' -> facts' == facts
            | None -> false in
          if unchanged then parent
          else
            let key = (parent.ac_id, stage, lam_oe_id, idx) in
            match Hashtbl.find_opt arm_contexts key with
            | Some ctx -> ctx
            | None ->
              let ctx = {ac_id = Hashtbl.length arm_contexts + 1; ac_premise;
                         ac_binders = VarSet.union binders parent.ac_binders;
                         ac_atoms = []} in
              Hashtbl.add arm_contexts key ctx;
              ctx in
      let mark_outer_scopes cur emit_scopes =
        let rec drop_to d = function
          | (fd, _) :: rest when fd > d -> drop_to d rest
          | s -> s in
        let rec mark_above d = function
          | (fd, used_outer) :: rest when fd > d ->
            used_outer := true;
            mark_above d rest
          | s -> s in
        let rec sync s1 s2 =
          if s1 == s2 then ()
          else match s1, s2 with
            | (_, used_outer) :: r1, _ :: r2 ->
              used_outer := true;
              sync r1 r2
            | (_, used_outer) :: r1, [] ->
              used_outer := true;
              sync r1 []
            | [], _ -> () in
        match cur, emit_scopes with
        | [], _ -> ()
        | _, [] -> List.iter (fun (_, u) -> u := true) cur
        | (d1, _) :: _, (d2, _) :: _ ->
          if d1 > d2 then sync (mark_above d2 cur) emit_scopes
          else sync cur (drop_to d1 emit_scopes) in
      let check_cns_ref cns_id =
        (match !applied_cns_stack with
         | top :: _ -> if not (List.mem cns_id !top) then top := cns_id :: !top
         | [] -> ());
        match Hashtbl.find_opt emitted cns_id with
        | None -> set_unavail obs_external_cb_msg
        | Some emit_scopes ->
          if emit_scopes != !open_attaches then
            mark_outer_scopes !open_attaches emit_scopes in
      let check_opaque_arg ~allow_unknown v =
        let seen = ref [] in
        let rec scan = function
          | Ov_none -> ()
          | Ov_unknown | Ov_hole None | Ov_result _ | Ov_recur _ ->
            if not allow_unknown then set_unavail obs_ambiguous_msg
          | Ov_hole (Some hid) ->
            if not allow_unknown && single_target <> Some hid then
              set_unavail obs_ambiguous_msg
          | Ov_exhausted -> set_unavail obs_exhausted_msg
          | Ov_cns_ref (_, cns_id, _) ->
            check_cns_ref cns_id;
            set_unavail obs_external_cb_msg
          | Ov_cns_rec (_, cns_id, _, rd, _) ->
            check_cns_ref cns_id;
            scan (Ov_rec_def (rd, outer_ref))
          | Ov_rec_def (rd, _) ->
            if not (List.mem rd.rd_id !seen) then begin
              seen := rd.rd_id :: !seen;
              List.iter scan rd.rd_cap_vals;
              set_unavail obs_ambiguous_msg
            end
          | Ov_bag (_, cns_ids, _, rest) ->
            List.iter check_cns_ref cns_ids;
            if cns_ids <> [] then set_unavail obs_external_cb_msg;
            (match rest with
             | Nothing_else -> ()
             (* A component of a tuple is as unknown as the parameter allows. *)
             | Opaque_part when allow_unknown -> past_choice := true
             | Opaque_part | Closure_part -> set_unavail obs_ambiguous_msg)
          | Ov_ambiguous _ | Ov_lam _ ->
            set_unavail obs_ambiguous_msg in
        scan v in
      (* The argument of a function that has requirements. *)
      let check_constrained_arg params_opt v =
        (match v, params_opt with
         | Ov_unknown, Some (false :: _, _) -> set_unavail obs_other_parameter_msg
         | _ -> ());
        check_opaque_arg ~allow_unknown:(next_param_trusted_scalar params_opt) v in
      let step_arm_for lam_oe_id =
        List.find_map (function
            | Step_arm (id, idx) when id = lam_oe_id -> Some idx
            | _ -> None)
          path in
      let has_refut_let let_oe_id =
        List.mem (Step_refut_let let_oe_id) path in
      let rec eval ~tail env oe =
        incr visits;
        match oe.oe_kind with
        | Oe_cns cns ->
          emit oe.oe_id cns;
          Ov_none, false
        | Oe_hole h ->
          let target = if single_target = Some h.hole_id then single_target else None in
          Ov_hole target, false
        | Oe_abort ->
          set_unavail obs_ambiguous_msg;
          Ov_unknown, true
        | Oe_seq (es, ret) ->
          let env', branched =
            List.fold_left (fun (env_cur, br) e ->
                let _, b = eval ~tail:false env_cur e in
                let env_cur = if b then taint_caller_dep env_cur else env_cur in
                (env_cur, br || b))
              (env, false) es in
          (match ret with
           | Some e ->
             let res, b = eval ~tail env' e in
             res, branched || b
           | None -> Ov_none, branched)
        | Oe_bag es ->
          let env', branched, vals =
            List.fold_left (fun (env_cur, br, acc) e ->
                let v, b = eval ~tail:false env_cur e in
                let env_cur = if b then taint_caller_dep env_cur else env_cur in
                (env_cur, br || b, v :: acc))
              (env, false, []) es in
          ignore env';
          intern_bag vals, branched
        | Oe_var (x, cns_ref_opt) ->
          lookup_var env x cns_ref_opt, false
        | Oe_global_alias (x, _) -> lookup_var env x None, false
        | Oe_lam (eq, arms, shadowed_arms) ->
          emit oe.oe_id [eq];
          intern_lam oe.oe_id oe.oe_fvs arms shadowed_arms env, false
        | Oe_let (whole, other, rhs, body, has_prem, _) ->
          let v, rhs_branched = eval ~tail:false env rhs in
          if has_prem then begin
            if has_refut_let oe.oe_id then
              let env' = taint_caller_dep env in
              let v' = taint_val_for_branch v in
              let res, _ = eval ~tail (bind_obs_env env' whole other v') body in
              res, true
            else begin
              set_unavail obs_ambiguous_msg;
              intern_ambiguous [], true
            end
          end else begin
            let env' = bind_obs_env env whole other v in
            let env' = if rhs_branched then taint_caller_dep env' else env' in
            let res, body_branched = eval ~tail env' body in
            res, rhs_branched || body_branched
          end
        | Oe_letrec (x, rhs, body, written) ->
          let rd, env_rec = intern_rec_def oe.oe_id env x rhs written in
          let v_rhs, rhs_branched = eval ~tail:false env_rec rhs in
          if rd.rd_val = Ov_none then rd.rd_val <- v_rhs;
          rd.rd_has_h <- rd.rd_has_h || obs_val_has_holes v_rhs;
          rd.rd_caller_dep <- rd.rd_caller_dep || obs_val_caller_dep v_rhs;
          let env_body = (x, Ov_rec_def (rd, outer_ref)) :: env in
          let env_body = if rhs_branched then taint_caller_dep env_body else env_body in
          let res, body_branched = eval ~tail env_body body in
          res, rhs_branched || body_branched
        | Oe_attach (_, _, _, inner) ->
          let used_outer = ref false in
          let saved = !open_attaches in
          let depth = match saved with (d, _) :: _ -> d + 1 | [] -> 1 in
          open_attaches := (depth, used_outer) :: saved;
          let res =
            Fun.protect ~finally:(fun () -> open_attaches := saved) (fun () ->
                eval ~tail env inner) in
          if not !used_outer then
            visited_attaches :=
              (oe.oe_id, inner.oe_lo, inner.oe_hi, captured_obs_entries inner.oe_fvs env)
              :: !visited_attaches;
          res
        | Oe_arg_scope (_, _, inner) ->
          eval ~tail env inner
        | Oe_app (e1, e2) ->
          let v1, b1 = eval ~tail:false env e1 in
          let env2 = if b1 then taint_caller_dep env else env in
          let v2, b2 = eval ~tail:false env2 e2 in
          let v1 = if b2 then taint_val_for_branch v1 else v1 in
          let v1 =
            if v1 <> Ov_unknown then v1 else match known_callee env e1 with
              | Ok callee -> Option.value ~default:v1 callee
              | Error msg ->
                (match v2 with Ov_unknown | Ov_hole _ -> set_unavail msg | _ -> ());
                v1 in
          let res, b3 = apply ~immediate_choice:(is_immediate_choice e1) ~tail v1 v2 in
          res, b1 || b2 || b3
      and apply ~immediate_choice ~tail v1 v2 =
        match v1 with
        | Ov_none | Ov_unknown | Ov_hole _ | Ov_result _ | Ov_recur _ ->
          check_opaque_arg ~allow_unknown:false v2;
          set_unavail obs_ambiguous_msg;
          Ov_unknown, false
        | Ov_exhausted ->
          set_unavail obs_exhausted_msg;
          Ov_exhausted, false
        | Ov_cns_ref (_, cns_id, params_opt) ->
          check_cns_ref cns_id;
          check_constrained_arg params_opt v2;
          intern_cns_ref cns_id (step_cns_params params_opt), false
        | Ov_cns_rec (_, cns_id, params_opt, rd, _) ->
          check_cns_ref cns_id;
          List.iter (check_opaque_arg ~allow_unknown:false) rd.rd_cap_vals;
          check_constrained_arg params_opt v2;
          if rd.rd_has_capture then set_unavail obs_ambiguous_msg;
          intern_cns_ref cns_id (step_cns_params params_opt), false
        | Ov_rec_def (rd, _) ->
          List.iter (check_opaque_arg ~allow_unknown:false) rd.rd_cap_vals;
          check_opaque_arg ~allow_unknown:false v2;
          set_unavail obs_ambiguous_msg;
          Ov_unknown, false
        | Ov_bag (_, cns_ids, _, rest) as v ->
          List.iter check_cns_ref cns_ids;
          if cns_ids <> [] then set_unavail obs_external_cb_msg;
          if rest <> Nothing_else then set_unavail obs_ambiguous_msg;
          check_opaque_arg ~allow_unknown:false v2;
          intern_bag [v; v2], false
        | Ov_ambiguous _ as v ->
          set_unavail obs_ambiguous_msg;
          v, true
        | Ov_lam (v1_id, lam_oe_id, arms, shadowed_arms, cap_env, _, v1_caller_dep) ->
          let v2 = if immediate_choice then v2 else mark_caller_dep v2 in
          let key = (v1_id, obs_val_id v2, tail, !context.ac_id) in
          match Hashtbl.find_opt active_cache key with
          | Some (res, br, unavail_opt, used_cns) ->
            Option.iter set_unavail unavail_opt;
            List.iter check_cns_ref used_cns;
            res, br
          | None ->
            incr steps;
            if !steps > obs_step_budget then begin
              set_unavail obs_exhausted_msg;
              Ov_exhausted, false
            end else begin
              Hashtbl.replace active_cache key (Ov_unknown, false, None, []);
              let before_unavail = !unavailable in
              let saved_cns = !applied_cns_stack in
              let local_cns = ref [] in
              applied_cns_stack := local_cns :: saved_cns;
              let res, br =
                Fun.protect ~finally:(fun () -> applied_cns_stack := saved_cns) (fun () ->
                    if is_straight_line_lam arms shadowed_arms then
                      let arm = List.hd arms in
                      eval ~tail (bind_obs_env cap_env arm.oa_whole arm.oa_other v2) arm.oa_body
                    else
                      match step_arm_for lam_oe_id with
                      | Some idx ->
                        let arm = List.nth arms idx in
                        let cap_env' = taint_caller_dep cap_env in
                        let v2' = taint_val_for_branch v2 in
                        let r, _ =
                          eval ~tail (bind_obs_env cap_env' arm.oa_whole arm.oa_other v2') arm.oa_body in
                        r, true
                      | None ->
                        (match arms with
                         | arm0 :: _ when arm0.oa_has_prem || arm0.oa_guarded ->
                           if not tail then past_choice := true;
                           List.iteri (fun idx arm ->
                               eval_choice_arm lam_oe_id idx
                                 (bind_obs_env cap_env arm.oa_whole arm.oa_other v2) arm)
                             (arms @ shadowed_arms)
                         | _ ->
                           set_unavail obs_ambiguous_msg);
                        intern_ambiguous (v2 :: List.map snd cap_env), true) in
              let used_cns = !local_cns in
              (match !applied_cns_stack with
               | top :: _ ->
                 List.iter (fun cid ->
                     if not (List.mem cid !top) then top := cid :: !top)
                   used_cns
               | [] -> ());
              let res = if v1_caller_dep then mark_caller_dep res else res in
              let added_unavail = if before_unavail = None then !unavailable else None in
              Hashtbl.replace active_cache key (res, br, added_unavail, used_cns);
              res, br
            end
      (* The targets lie outside the arms, so a callback of the caller keeps
         its value here. The arm's premise records that it may not run. *)
      and eval_choice_arm lam_oe_id idx env arm =
        let guards = Option.to_list arm.oa_first_guard @ arm.oa_later_guards in
        in_context (arm_context `Pattern lam_oe_id idx arm.oa_binders (fun facts ->
            Some (List.rev_append arm.oa_pattern facts))) (fun () ->
            (* Typing assumes no comparison while it checks the guards. *)
            List.iter (fun g -> ignore (eval ~tail:false env g)) guards;
            in_context (arm_context `Guards lam_oe_id idx VarSet.empty (fun facts ->
                Option.map (shallow_atoms facts) arm.oa_premise)) (fun () ->
                (* An arm that is [assert false] requires its premise to fail. *)
                match arm.oa_dead with
                | Some loc ->
                  let ctx = !context in
                  if ctx == every_path then set_unavail obs_ambiguous_msg
                  else ctx.ac_atoms <- CFalse loc :: ctx.ac_atoms
                | None ->
                  let res, _ = eval ~tail:true env arm.oa_body in
                  if hides_uses res then set_unavail obs_ambiguous_msg)) in
      ignore (eval ~tail:true env oe);
      let arm_requires =
        Hashtbl.fold (fun _ ctx acc -> ctx :: acc) arm_contexts []
        |> List.filter (fun ctx -> ctx.ac_atoms <> [])
        |> List.sort (fun a b -> compare a.ac_id b.ac_id)
        |> List.map (fun ctx ->
            {ar_premise = ctx.ac_premise; ar_binders = ctx.ac_binders;
             ar_atoms = List.rev ctx.ac_atoms}) in
      List.rev every_path.ac_atoms, arm_requires, !past_choice, !unavailable,
      !visited_attaches in
    let recurs = Hashtbl.create 8 in
    let recur_of ?(written = false) source =
      let key = match source with
        | Rs_pending oe_id -> 0, oe_id, written
        | Rs_value v -> 1, obs_val_id v, written
        | Rs_applied r -> 2, r.rr_id, written in
      match Hashtbl.find_opt recurs key with
      | Some r -> Ov_recur r
      | None ->
        incr next_val_id;
        let rr_depth = match source with Rs_applied r -> r.rr_depth + 1 | _ -> 0 in
        let r = {rr_id = !next_val_id; rr_source = source; rr_written = written;
                 rr_depth; rr_used = false} in
        Hashtbl.add recurs key r;
        Ov_recur r in
    let recursive_result written v =
      match v with
      | Ov_recur _ -> if written then Ov_unknown else v
      | _ when not (obs_val_has_holes v) -> v
      | Ov_lam _ | Ov_rec_def _ | Ov_cns_rec _ -> recur_of ~written (Rs_value v)
      | _ -> if written then Ov_unknown else recur_of (Rs_value v) in
    let record results oe_id res =
      let known = Option.value ~default:[] (Hashtbl.find_opt results oe_id) in
      let res = escape res in
      if not (List.exists (fun v -> obs_val_id v = obs_val_id res) known) then
        Hashtbl.replace results oe_id (res :: known) in
    (* What each lambda's body and each cached expression returned. *)
    let walk_results = Hashtbl.create 8 in
    (* What the arms of a function with several return. They share a type. *)
    let joined_results = Hashtbl.create 8 in
    let discover_cache = Hashtbl.create 32 in
    let visited_arms = Hashtbl.create 32 in
    let visited_instances = Hashtbl.create 32 in
    (* A walk that looks for only some of an arm's holes does not stand for
       the arm: it leaves the closures inside unread. *)
    let visit_arm (lo, hi) lam_id lam_oe_id cap_env idx arm =
      if List.for_all (fun oe -> oe.oe_lo > oe.oe_hi || lo <= oe.oe_lo && oe.oe_hi <= hi)
          (arm_oes arm) then begin
        Hashtbl.replace visited_arms (lam_oe_id, idx) ();
        Hashtbl.replace visited_instances (lam_id, idx) (lam_oe_id, cap_env)
      end in
    let deferred_lams = ref [] in
    let d_steps = ref 0 in
    let has_seq_eligible =
      List.exists (fun h -> !(h.hole_seq_eligible)) recorded in
    (* Each frame holds its known targets, the summaries it checked, and,
       if it sequences, the guards it exempted. *)
    let active_arg_frames :
      (int list * (int * bool, unit) Hashtbl.t * (int, unit) Hashtbl.t option) list ref =
      ref [] in
    let hole_collectors : reached_summary list ref = ref [] in
    let seq_exempted : (int, hole_observation) Hashtbl.t = Hashtbl.create 8 in
    let consumed_reach : (int, unit) Hashtbl.t = Hashtbl.create 8 in
    let consumed_checked : (int * bool, unit) Hashtbl.t = Hashtbl.create 16 in
    let compose_unused outer_unused = function
      | Pos_discarded -> true
      | Pos_tail -> outer_unused
      | Pos_consumed -> false in
    let check_hole_frame h ~result_unused (known, _, exempt) =
      if not (List.mem h.hole_id known) then
        match exempt with
        | Some ids when result_unused && !(h.hole_seq_eligible) ->
          Hashtbl.replace seq_exempted h.hole_id h;
          Hashtbl.replace ids h.hole_id ()
        | _ -> set_hole_unavailable obs_indirect_target_msg h in
    let check_hole_against_frames ~result_unused h =
      if not result_unused && !(h.hole_seq_eligible) then
        Hashtbl.replace consumed_reach h.hole_id ();
      List.iter (check_hole_frame h ~result_unused) !active_arg_frames in
    let record_reached_hole ~eff_unused ~rel_pos h =
      check_hole_against_frames ~result_unused:eff_unused h;
      match !hole_collectors with
      | top :: _ -> top.rs_direct <- (h, rel_pos) :: top.rs_direct
      | [] -> () in
    let record_reached_summary ~eff_unused ~rel_pos summary =
      (match !hole_collectors with
       | top :: _ -> top.rs_children <- (summary, rel_pos) :: top.rs_children
       | [] -> ());
      if has_seq_eligible then begin
        let rec visit_consumed cur_unused s =
          let key = (s.rs_id, cur_unused) in
          if not (Hashtbl.mem consumed_checked key) then begin
            Hashtbl.add consumed_checked key ();
            List.iter (fun (h, pos) ->
                if not (compose_unused cur_unused pos) && !(h.hole_seq_eligible) then
                  Hashtbl.replace consumed_reach h.hole_id ())
              s.rs_direct;
            List.iter (fun (child, pos) ->
                visit_consumed (compose_unused cur_unused pos) child)
              s.rs_children
          end in
        visit_consumed eff_unused summary
      end;
      if !active_arg_frames <> [] then
        List.iter (fun ((_, checked, _) as frame) ->
            let rec visit cur_unused s =
              let key = (s.rs_id, cur_unused) in
              if not (Hashtbl.mem checked key) then begin
                Hashtbl.add checked key ();
                List.iter (fun (h, pos) ->
                    check_hole_frame h ~result_unused:(compose_unused cur_unused pos) frame)
                  s.rs_direct;
                List.iter (fun (child, pos) ->
                    visit (compose_unused cur_unused pos) child)
                  s.rs_children
              end in
            visit eff_unused summary)
          !active_arg_frames in
    let with_tainted_cache ~eff_unused ~rel_pos allowed env oe f =
      if taint_caller_dep_opt env <> None then f ~rel_pos allowed
      else
        let entries = captured_obs_entries oe.oe_fvs env in
        let own_ivs = if oe.oe_lo <= oe.oe_hi then [(oe.oe_lo, oe.oe_hi)] else [] in
        let all_ivs =
          List.fold_left (fun acc (_, _, v) ->
              if obs_val_has_holes v then val_hole_intervals v @ acc else acc)
            own_ivs entries in
        let eff_ivs = intersect_intervals allowed (merge_intervals all_ivs) in
        let eff_allowed =
          match eff_ivs with
          | [] -> (1, 0)
          | (lo, _) :: _ ->
            let rec last_hi = function
              | [(_, hi)] -> hi
              | _ :: rest -> last_hi rest
              | [] -> 0 in
            (lo, last_hi eff_ivs) in
        let key =
          (oe.oe_id, eff_ivs, List.map (fun (x, id, _) -> (x, id)) entries,
           has_seq_eligible && eff_unused) in
        match Hashtbl.find_opt tainted_walk_cache key with
        | Some (res, br, summary_opt) ->
          Option.iter (record_reached_summary ~eff_unused ~rel_pos) summary_opt;
          res, br
        | None ->
          let summary_opt =
            if eff_ivs <> [] then begin
              incr next_summary_id;
              Some { rs_id = !next_summary_id; rs_direct = []; rs_children = [] }
            end else None in
          let reentered =
            if own_ivs <> [] || List.exists (fun (_, _, v) -> obs_val_has_holes v) entries
            then recur_of (Rs_pending oe.oe_id) else Ov_unknown in
          Hashtbl.replace tainted_walk_cache key (reentered, false, summary_opt);
          let saved_collectors = !hole_collectors in
          Option.iter (fun s -> hole_collectors := s :: saved_collectors) summary_opt;
          let body_rel_pos = if summary_opt <> None then Pos_tail else rel_pos in
          let res, br =
            Fun.protect ~finally:(fun () -> hole_collectors := saved_collectors) (fun () ->
                f ~rel_pos:body_rel_pos eff_allowed) in
          record walk_results oe.oe_id res;
          Hashtbl.replace tainted_walk_cache key (res, br, summary_opt);
          (match summary_opt, !hole_collectors with
           | Some s, top :: _ -> top.rs_children <- (s, rel_pos) :: top.rs_children
           | _ -> ());
          res, br in
    (* Sequencing may yet report a more specific reason on a cached call. *)
    let later_uses = Hashtbl.create 8 in
    let later_use h = Hashtbl.replace later_uses h.hole_id h in
    (* A hole has one lexical site. Its attachment precedes it on every
       walk, including the walk that fills a cache. An alias inside that
       attachment still benefits from the same collection. *)
    let attached = Hashtbl.create 8 in
    let note_target h = Hashtbl.replace attached h.hole_id () in
    let uncovered oe entries is_avail =
      incr coverage_lookups;
      let covering =
        List.filter_map (fun (ranges, collected) ->
            incr coverage_pass_checks;
            if covers entries collected then Some ranges else None)
          (Hashtbl.find_all scoped_covered oe.oe_id) in
      (* Every target lies in the wrapped expression. A pass spanning it
         already registered all those IDs, even outside the live slice. *)
      if List.mem [oe.oe_lo, oe.oe_hi] covering then fun _ -> []
      else
        (* Searching all fragments for each target would cost quadratic
           work at a single attachment with alternating dormant lambdas. *)
        let covered = match covering with
          | [] -> fun _ -> false
          | [[lo, hi]] -> fun id -> lo <= id && id <= hi
          | _ ->
            let ids = Hashtbl.create 16 in
            List.iter (List.iter (fun (lo, hi) ->
                for id = lo to hi do
                  incr coverage_pass_checks;
                  Hashtbl.replace ids id ()
                done)) covering;
            Hashtbl.mem ids in
        List.filter (fun h ->
            note_target h;
            if not (is_avail h) then false
            else begin
              if covering <> [] then incr coverage_lookups;
              not (covered h.hole_id)
            end) in
    let captures_result env oe =
      List.exists (fun x ->
          match List.assoc_opt x env with
          | Some (Ov_result (_, Escaped)) -> true
          | _ -> false) oe.oe_fvs in
    let use_result = function
      | Ov_result (h, Escaped) ->
        later_use h;
        (* Once refused, the source no longer distinguishes calls (#597). *)
        Ov_hole None
      | Ov_recur r -> use_recur r; Ov_unknown
      | Ov_bag (_, ids, vs, rest) ->
        (* Retire forwarded results here, before opaque argument checks
           can mistake their later use for an unresolved branch. *)
        let keep = function
          | Ov_result (h, Escaped) -> later_use h; false
          | Ov_recur r -> use_recur r; false
          | _ -> true in
        intern_bag_parts ids (List.filter keep vs) rest
      | Ov_ambiguous (_, vs) as v ->
        List.iter (function
            | Ov_result (h, Escaped) -> later_use h
            | Ov_recur r -> use_recur r
            | _ -> ()) vs;
        v
      | v -> v in
    let only_recurs = function
      | Ov_recur _ -> true
      | Ov_bag (_, [], (_ :: _ as vs), _) ->
        List.for_all (function Ov_recur _ -> true | _ -> false) vs
      | _ -> false in
    (* A recursive result, the function itself, or a closure over either. *)
    let reaching = Hashtbl.create 32 in
    let rec reaches_recur v =
      let id = obs_val_id v in
      match Hashtbl.find_opt reaching id with
      | Some found -> found
      | None ->
        let found = match v with
          | Ov_recur _ -> true
          | Ov_rec_def (rd, {rf_inner = true; _}) -> not rd.rd_written
          | Ov_rec_def (rd, _) -> List.exists reaches_recur rd.rd_cap_vals
          | Ov_cns_rec (_, _, _, _, cur) -> reaches_recur cur
          | Ov_bag (_, _, vs, _) | Ov_ambiguous (_, vs) -> List.exists reaches_recur vs
          | Ov_lam (_, _, _, _, caps, _, _) -> List.exists (fun (_, v) -> reaches_recur v) caps
          | _ -> false in
        Hashtbl.replace reaching id found;
        found in
    let captures_recur env oe =
      List.exists (fun x ->
          Option.fold ~none:false ~some:reaches_recur (List.assoc_opt x env)) oe.oe_fvs in
    (* Functions over a recursive result that something outside their bodies
       constrains. What they return is then used. *)
    let used_functions = ref [] in
    let rec use_functions = function
      | Ov_bag (_, _, vs, _) | Ov_ambiguous (_, vs) -> List.iter use_functions vs
      | Ov_lam _ | Ov_rec_def _ | Ov_cns_rec _ as v when reaches_recur v ->
        used_functions := v :: !used_functions
      | _ -> () in
    let use_recurs = function
      | Ov_recur r -> use_recur r
      | Ov_bag (_, _, vs, _) | Ov_ambiguous (_, vs) ->
        List.iter (function Ov_recur r -> use_recur r | _ -> ()) vs
      | _ -> () in
    let rec walk ~eff_unused ~rel_pos allowed env oe =
      incr visits;
      match oe.oe_kind with
      | Oe_cns _ -> Ov_none, false
      | Oe_hole h ->
        let lo, hi = allowed in
        (* Another guard's result that the branches use has a later use
           there. Inference refuses ordinary holes when it reports the
           complete item. *)
        Option.iter (fun gh ->
            List.iter (fun x ->
                match List.assoc_opt x env with
                | Some (Ov_result (h', _)) when h'.hole_id <> h.hole_id && Option.is_some h'.hole_guard ->
                  later_use h'
                | Some v when obs_val_has_holes v ->
                  detached_uses := (h.hole_id, v) :: !detached_uses
                | _ -> ())
              gh.gh_uses)
          h.hole_guard;
        if lo <= h.hole_id && h.hole_id <= hi then record_reached_hole ~eff_unused ~rel_pos h;
        let scope = if Hashtbl.mem attached h.hole_id then In_spine else Escaped in
        Ov_result (h, scope), false
      | Oe_abort -> Ov_unknown, true
      | Oe_seq (es, ret) ->
        with_tainted_cache ~eff_unused ~rel_pos allowed env oe (fun ~rel_pos allowed ->
            let asserts = ret <> None && List.exists (fun e ->
                match e.oe_kind with Oe_cns _ -> true | _ -> false) es in
            let operands = ref [] in
            let env', branched, second_branched, before_branch, first_branch =
              List.fold_left (fun (env_cur, br, br2, prev, first_br) e ->
                  let v, b = walk ~eff_unused:false ~rel_pos:Pos_consumed allowed env_cur e in
                  (match e.oe_kind with
                   | Oe_arg_scope (_, Seq_discard_scope, _) -> ()
                   | _ -> use_functions v; use_recurs v);
                  if asserts then asserted_vals := v :: !asserted_vals;
                  (match ret, v with
                   | None, (Ov_result _ | Ov_bag _ | Ov_ambiguous _) ->
                     operands := v :: !operands
                   | _ -> ());
                  let prev, first_br, br2 =
                    if br then (prev, first_br, br2 || b)
                    else if b then (prev, Some e, false)
                    else (e :: prev, None, false) in
                  let env_cur = if b then taint_caller_dep env_cur else env_cur in
                  (env_cur, br || b, br2, prev, first_br))
                (env, false, false, [], None) es in
            let tainted_opt = lazy (taint_caller_dep_opt env) in
            let rewalk_earlier elems =
              if elems <> [] then
                match Lazy.force tainted_opt with
                | Some tainted ->
                  List.iter (fun e -> ignore (walk_sub ~eff_unused:false ~rel_pos:Pos_consumed allowed tainted e)) elems
                | None -> () in
            if branched then begin
              let to_rewalk =
                if second_branched then
                  match first_branch with Some e -> e :: before_branch | None -> before_branch
                else before_branch in
              rewalk_earlier to_rewalk
            end;
            (match ret with
             | Some e ->
               let res, b = walk ~eff_unused ~rel_pos allowed env' e in
               if b then begin
                 if not branched then rewalk_earlier es
                 else if not second_branched then
                   Option.iter (fun e1 -> rewalk_earlier [e1]) first_branch
               end;
               res, branched || b
             | None ->
               (* Arithmetic carries its operands to a later consumer. *)
               (match !operands with [] -> Ov_none | [v] -> v | vs -> intern_bag vs), branched))
      | Oe_bag es ->
        with_tainted_cache ~eff_unused:false ~rel_pos:Pos_consumed allowed env oe (fun ~rel_pos:_ allowed ->
            let _, branched, second_branched, before_branch, first_branch, vals =
              List.fold_left (fun (env_cur, br, br2, prev, first_br, acc) e ->
                  let v, b = walk ~eff_unused:false ~rel_pos:Pos_consumed allowed env_cur e in
                  let v = match e.oe_kind with
                    | Oe_arg_scope _ -> use_functions v; use_result v
                    | _ -> v in
                  let prev, first_br, br2 =
                    if br then (prev, first_br, br2 || b)
                    else if b then (prev, Some e, false)
                    else (e :: prev, None, false) in
                  let env_cur = if b then taint_caller_dep env_cur else env_cur in
                  (env_cur, br || b, br2, prev, first_br, v :: acc))
                (env, false, false, [], None, []) es in
            if branched then begin
              let to_rewalk =
                if second_branched then
                  match first_branch with Some e -> e :: before_branch | None -> before_branch
                else before_branch in
              if to_rewalk <> [] then
                match taint_caller_dep_opt env with
                | Some tainted ->
                  List.iter (fun e -> ignore (walk_sub ~eff_unused:false ~rel_pos:Pos_consumed allowed tainted e)) to_rewalk
                | None -> ()
            end;
            intern_bag vals, branched)
      | Oe_var (x, cns_ref_opt) ->
        lookup_var env x cns_ref_opt, false
      | Oe_global_alias (x, _) -> lookup_var env x None, false
      | Oe_lam (_, arms, shadowed_arms) ->
        let v = intern_lam oe.oe_id oe.oe_fvs arms shadowed_arms env in
        if obs_val_has_holes v then Hashtbl.replace built_lams (obs_val_id v) v;
        (* One that reaches a recursive result can constrain it even when it
           is never called. *)
        if has_holes allowed oe || captures_recur env oe then
          deferred_lams := (oe.oe_id, allowed, env, arms, shadowed_arms, eff_unused) :: !deferred_lams;
        v, false
      | Oe_let (whole, other, rhs, body, has_prem, inspects) ->
        let rhs_unused = not has_prem && whole = [] && other = [] in
        let rhs_pos = if rhs_unused then Pos_discarded else Pos_consumed in
        let v, rhs_branched = walk ~eff_unused:rhs_unused ~rel_pos:rhs_pos allowed env rhs in
        if inspects then use_recurs v;
        let env' = bind_obs_env env whole other v in
        if not has_prem then
          let env' = if rhs_branched then taint_caller_dep env' else env' in
          let res, body_branched = walk ~eff_unused ~rel_pos allowed env' body in
          res, rhs_branched || body_branched
        else begin
          List.iter (fun x ->
              match List.assoc_opt x env' with
              | Some cv -> mark_val_holes_unavailable obs_ambiguous_msg allowed cv
              | None -> ())
            body.oe_fvs;
          let body_v = walk_sub ~eff_unused ~rel_pos allowed (taint_caller_dep env') body in
          intern_ambiguous (body_v :: List.filter_map (fun x -> List.assoc_opt x env') body.oe_fvs), true
        end
      | Oe_letrec (x, rhs, body, written) ->
        (* Collection skips recursive bodies. Escape their captures before
           interning, while the recursive knot is still open. *)
        let captures = List.map (fun (y, _, v) -> y, escape v)
            (captured_obs_entries rhs.oe_fvs env) in
        let rd, env_rec = intern_rec_def oe.oe_id captures x rhs written in
        let v_rhs, rhs_branched = walk ~eff_unused:false ~rel_pos:Pos_consumed (intersect allowed (rhs.oe_lo, rhs.oe_hi)) env_rec rhs in
        (* A written type constrains what the definition returns. *)
        if written <> Inferred_scheme then begin
          use_functions v_rhs;
          use_recurs v_rhs
        end;
        if rd.rd_val = Ov_none then rd.rd_val <- v_rhs;
        rd.rd_has_h <- rd.rd_has_h || obs_val_has_holes v_rhs;
        rd.rd_caller_dep <- rd.rd_caller_dep || obs_val_caller_dep v_rhs;
        let env_body = (x, Ov_rec_def (rd, outer_ref)) :: env in
        let env_body = if rhs_branched then taint_caller_dep env_body else env_body in
        let res, body_branched = walk ~eff_unused ~rel_pos allowed env_body body in
        res, rhs_branched || body_branched
      | Oe_attach (direct, per_arm, crossed, inner) ->
        with_tainted_cache ~eff_unused ~rel_pos allowed env oe (fun ~rel_pos allowed ->
            let lo, hi = allowed in
            let is_live h = lo <= h.hole_id && h.hole_id <= hi in
            let is_avail h = is_live h && !(h.hole_obs_unavailable) = None in
            let live_crossed = List.filter is_live crossed in
            List.iter (set_hole_unavailable obs_ambiguous_msg) live_crossed;
            (* Each removal pops one binding, preserving any enclosing pass. *)
            let added_covered = ref [] in
            (* Arm paths select different collections, but all arms share
               one environment and no collection adds coverage for itself. *)
            let run_attach env_for_attach =
              let entries = captured_obs_entries inner.oe_fvs env_for_attach in
              let filter_targets = uncovered oe entries is_avail in
              fun (path, targets) ->
                let targets = filter_targets targets in
                if targets <> [] then begin
                  let env_key = List.map (fun (x, id, _) -> x, id) entries in
                  let single_target = match targets with [h] -> Some h.hole_id | _ -> None in
                  let akey = (oe.oe_id, path, single_target, env_key) in
                  let atoms, arm_requires, past_choice, unavail, visited_attaches =
                    match Hashtbl.find_opt attached_done akey with
                    | Some res -> res
                    | None ->
                      let res = collect_for_hole ~path ~single_target env_for_attach inner in
                      Hashtbl.add attached_done akey res;
                      res in
                  if unavail = None then begin
                    let ranges = lazy (target_ranges targets) in
                    List.iter (fun (inner_id, inner_lo, inner_hi, collected) ->
                        if inner_id <> oe.oe_id then begin
                          let ranges, count = Lazy.force ranges in
                          coverage_pair_checks := !coverage_pair_checks + count;
                          let clipped = intersect_intervals (inner_lo, inner_hi) ranges in
                          if clipped <> [] then begin
                            incr coverage_inserts;
                            Hashtbl.add scoped_covered inner_id (clipped, collected);
                            added_covered := inner_id :: !added_covered
                          end
                        end)
                      visited_attaches;
                  end;
                  List.iter (fun h ->
                      match unavail with
                      | Some msg -> set_hole_unavailable msg h
                      | None ->
                        if past_choice then h.hole_unproved := true;
                        h.hole_requires := atoms @ !(h.hole_requires);
                        h.hole_arm_requires := arm_requires @ !(h.hole_arm_requires))
                    targets
                end in
            Fun.protect
              ~finally:(fun () ->
                  List.iter (fun key ->
                      incr coverage_removes;
                      Hashtbl.remove scoped_covered key)
                    !added_covered)
              (fun () ->
                if direct <> [] then run_attach env ([], direct);
                if per_arm <> [] then
                  List.iter (run_attach (taint_caller_dep env)) per_arm;
                let v, br = walk ~eff_unused ~rel_pos allowed env inner in
                escape v, br))
      | Oe_arg_scope (known_ids, scope_kind, inner) ->
        let inner_unused, inner_pos =
          match scope_kind with
          | Seq_discard_scope -> true, Pos_discarded
          | Ordinary_scope | Seq_tail_scope -> eff_unused, rel_pos in
        let saved = !active_arg_frames in
        let exempt = match scope_kind with
          | Ordinary_scope -> None
          | Seq_discard_scope | Seq_tail_scope -> Some (Hashtbl.create 8) in
        active_arg_frames := (known_ids, Hashtbl.create 8, exempt) :: saved;
        let res, br =
          Fun.protect ~finally:(fun () -> active_arg_frames := saved) (fun () ->
              walk ~eff_unused:inner_unused ~rel_pos:inner_pos allowed env inner) in
        begin match exempt with
        | None -> within_argument known_ids res, br
        | Some ids ->
          (* The frame drops an unused value. A guard whose own result a
             branch returned keeps its report when this frame exempted it. A
             result computed before the sequence never passed this frame's
             check, and a closure built in a branch holds holes that have not
             run (#968). *)
          let exempted = function
            | Ov_result (h, _) -> Hashtbl.mem ids h.hole_id
            | _ -> false in
          (match res with
           | Ov_result _ -> ()  (* A direct result already passed through check_hole_frame. *)
           | Ov_ambiguous (_, vs)
             when inner_unused && List.exists exempted vs ->
             iter_vals_holes allowed (set_hole_unavailable obs_ambiguous_msg)
               (List.filter (fun v -> not (exempted v)) vs)
           | _ ->
             (* A recursive call's result goes on to whatever reads the frame. *)
             iter_val_holes allowed (set_hole_unavailable obs_ambiguous_msg) res);
          let seq_res =
            match res with
            | Ov_exhausted -> Ov_exhausted
            | Ov_none -> Ov_unknown
            | _ when has_seq_eligible && inner_unused -> Ov_unknown
            | _ -> intern_bag [Ov_unknown; res] in
          seq_res, br
        end
      | Oe_app (e1, e2) ->
        let v1, b1 = walk ~eff_unused:false ~rel_pos:Pos_consumed allowed env e1 in
        let env2 = if b1 then taint_caller_dep env else env in
        let v2, b2 = walk ~eff_unused:false ~rel_pos:Pos_consumed allowed env2 e2 in
        if b2 && not b1 then begin
          match taint_caller_dep_opt env with
          | Some tainted -> ignore (walk_sub ~eff_unused:false ~rel_pos:Pos_consumed allowed tainted e1)
          | None -> ()
        end;
        let v1 = if b2 then taint_val_for_branch v1 else v1 in
        let res, b3 =
          match v2 with
          | Ov_result (_, Escaped) when global_without_precondition env e1 <> None ->
            (* A global without a precondition can pass the value on. *)
            intern_bag [Ov_unknown; v2], false
          | _ when only_recurs v2 && global_without_precondition env e1 <> None
                   && polymorphic_argument env e1 ->
            intern_bag [Ov_unknown; v2], false
          | _ ->
            (* The argument has run. An unused value contributes neither a
               later use nor a distinction between cached calls. *)
            let arg =
              if ignores_argument v1 && not (reaches_recur v2) then Ov_none
              else begin
                use_functions v2;
                use_result v2
              end in
            d_apply ~eff_unused ~rel_pos ~immediate_choice:(is_immediate_choice e1)
              allowed v1 arg in
        res, b1 || b2 || b3
    and d_apply ~eff_unused ~rel_pos ~immediate_choice allowed v1 v2 =
      match v1 with
      | Ov_recur ({rr_source = Rs_value (Ov_result _); _} as r) ->
        use_recur r;
        d_apply ~eff_unused ~rel_pos ~immediate_choice allowed Ov_unknown v2
      | Ov_recur {rr_source = Rs_value v; rr_written; _} ->
        let res, br = d_apply ~eff_unused ~rel_pos ~immediate_choice allowed v v2 in
        recursive_result rr_written res, br
      | Ov_recur r ->
        let res, br =
          d_apply ~eff_unused ~rel_pos ~immediate_choice allowed Ov_unknown v2 in
        if r.rr_depth < recur_depth_limit then recur_of (Rs_applied r), br
        else begin
          use_recur r;
          res, br
        end
      | Ov_none | Ov_unknown | Ov_hole _ | Ov_result _ ->
        (match v1 with
         | Ov_result (h, _) -> later_use h
         | _ -> ());
        iter_val_holes allowed (record_reached_hole ~eff_unused:false ~rel_pos:Pos_consumed) v2;
        if obs_val_has_holes v2 then
          mark_val_holes_unavailable obs_ambiguous_msg allowed v2;
        (if v2 = Ov_none then Ov_unknown else intern_bag [Ov_unknown; v2]), false
      | Ov_cns_ref (_, cns_id, params_opt) ->
        iter_val_holes allowed (record_reached_hole ~eff_unused:false ~rel_pos:Pos_consumed) v2;
        if obs_val_has_holes v2 then
          mark_val_holes_unavailable obs_ambiguous_msg allowed v2;
        let next_ref = intern_cns_ref cns_id (step_cns_params params_opt) in
        let res =
          if v2 = Ov_none
             || (next_param_trusted_scalar params_opt
                 && match v2 with
                    | Ov_unknown | Ov_hole _ | Ov_result _ -> true
                    | Ov_bag (_, [], vs, _) | Ov_ambiguous (_, vs) ->
                      (* Arithmetic can combine several covered operands.
                         Keep bags containing callbacks on the opaque path. *)
                      vs <> [] && List.for_all (function
                          | Ov_result (_, In_spine) -> true
                          | _ -> false) vs
                    | _ -> false) then
            next_ref
          else
            let bag = intern_bag [next_ref; v2] in
            if bag = Ov_none then next_ref else bag in
        res, false
      | Ov_rec_def (rd, r) ->
        let res, br =
          d_apply ~eff_unused ~rel_pos ~immediate_choice allowed rd.rd_val v2 in
        let res = if r.rf_passed then mark_caller_dep res else res in
        (if r.rf_inner then recursive_result rd.rd_written res else res), br
      | Ov_cns_rec (_, cns_id, params_opt, rd, cur) ->
        let res, br =
          d_apply ~eff_unused ~rel_pos ~immediate_choice allowed cur v2 in
        let next_params = step_cns_params params_opt in
        let res' = match res with
          | Ov_exhausted | Ov_ambiguous _ | Ov_result _ -> res
          (* A known closure can still take this callee's next argument. *)
          | Ov_recur {rr_source = Rs_value (Ov_lam _ | Ov_rec_def _ | Ov_cns_rec _); _}
            when (match next_params with Some ([], _) -> false | _ -> true) ->
            intern_cns_rec cns_id next_params rd res
          | Ov_recur _ -> res
          | Ov_none ->
            (match next_params with
             | Some (_ :: _, _) -> intern_cns_ref cns_id next_params
             | Some ([], false) -> Ov_unknown
             | Some ([], true) | None -> Ov_none)
          | _ ->
            (match next_params with
             | Some ([], _) -> res
             | _ -> intern_cns_rec cns_id next_params rd res) in
        res', br
      | Ov_bag (_, _, hole_vs, _) as v ->
        List.iter (iter_val_holes allowed (record_reached_hole ~eff_unused:false ~rel_pos:Pos_consumed)) hole_vs;
        iter_val_holes allowed (record_reached_hole ~eff_unused:false ~rel_pos:Pos_consumed) v2;
        List.iter (mark_val_holes_unavailable obs_ambiguous_msg allowed) hole_vs;
        if obs_val_has_holes v2 then
          mark_val_holes_unavailable obs_ambiguous_msg allowed v2;
        intern_bag [v; v2], false
      | Ov_exhausted ->
        mark_val_holes_unavailable obs_exhausted_msg allowed v2;
        Ov_exhausted, false
      | Ov_ambiguous (_, hole_vs) as v ->
        List.iter (mark_val_holes_unavailable obs_ambiguous_msg allowed) hole_vs;
        mark_val_holes_unavailable obs_ambiguous_msg allowed v2;
        v, true
      | Ov_lam (v1_id, lam_oe_id, arms, shadowed_arms, cap_env, v1_has_h, v1_caller_dep) ->
        let v2 = if immediate_choice then v2 else mark_caller_dep v2 in
        let any_holes = v1_has_h || obs_val_has_holes v2 in
        let eff_allowed = if any_holes then allowed else (1, 0) in
        let key = (v1_id, obs_val_id v2, eff_allowed, has_seq_eligible && eff_unused) in
        match Hashtbl.find_opt discover_cache key with
        | Some (res, br, summary_opt) ->
          Option.iter (record_reached_summary ~eff_unused ~rel_pos) summary_opt;
          res, br
        | None ->
          incr d_steps;
          if !d_steps > obs_step_budget then begin
            if any_holes then begin
              mark_val_holes_unavailable obs_exhausted_msg allowed v1;
              mark_val_holes_unavailable obs_exhausted_msg allowed v2
            end;
            Ov_exhausted, false
          end else begin
            let summary_opt =
              if any_holes then begin
                incr next_summary_id;
                Some { rs_id = !next_summary_id; rs_direct = []; rs_children = [] }
              end else None in
            let reentered =
              if any_holes then recur_of (Rs_pending lam_oe_id) else Ov_unknown in
            Hashtbl.replace discover_cache key (reentered, false, summary_opt);
            let saved_collectors = !hole_collectors in
            Option.iter (fun s -> hole_collectors := s :: saved_collectors) summary_opt;
            let body_rel_pos = if summary_opt <> None then Pos_tail else rel_pos in
            let res, br =
              Fun.protect ~finally:(fun () -> hole_collectors := saved_collectors) (fun () ->
                  if is_straight_line_lam arms shadowed_arms then begin
                    let arm = List.hd arms in
                    visit_arm eff_allowed v1_id lam_oe_id cap_env 0 arm;
                    walk ~eff_unused ~rel_pos:body_rel_pos eff_allowed (bind_obs_env cap_env arm.oa_whole arm.oa_other v2) arm.oa_body
                  end else begin
                    (* Cutoff for outer holes at a branch choice: mark any outer
                       hole reachable through captured or argument closures as
                       [Unavailable], except the guards [enter_captured]
                       admits, and taint caller-dependent closures inside
                       conditional arms and guards so a caller that cannot enter
                       that alternative cannot attach its callback requirements to
                       a lexical hole inside it. *)
                    if any_holes then begin
                      let guarding = List.filter
                          (enter_captured obs_ambiguous_msg eff_allowed) (List.map snd cap_env) in
                      let captures_guard env oe =
                        guarding <> [] && List.exists (fun x ->
                            match List.assoc_opt x env with
                            | Some v -> List.memq v guarding
                            | None -> false) oe.oe_fvs in
                      mark_val_holes_unavailable obs_ambiguous_msg eff_allowed v2;
                      let arm_results =
                        List.mapi (fun idx arm ->
                            let env' = bind_obs_env cap_env arm.oa_whole arm.oa_other v2 in
                            if List.exists (fun oe ->
                                has_holes eff_allowed oe || captures_recur env' oe
                                || captures_guard env' oe)
                                (arm_oes arm)
                            then begin
                              visit_arm eff_allowed v1_id lam_oe_id cap_env idx arm;
                              let carries env oe = captures_result env oe || captures_recur env oe in
                              walk_choice_arm ~carries ~captures_guard ~eff_unused ~rel_pos:body_rel_pos eff_allowed env' idx arm
                            end else Ov_none)
                          arms in
                      List.iter (record joined_results lam_oe_id) arm_results;
                      (* An arm that reaches a recursive result or a captured
                         guard was walked, and its own result says whether it
                         returns one. *)
                      let unread = List.filter (fun v ->
                          not (reaches_recur v || List.memq v guarding))
                          (v2 :: List.map snd cap_env) in
                      intern_ambiguous (arm_results @ unread), true
                    end else
                      intern_ambiguous (v2 :: List.map snd cap_env), true
                  end) in
            let res = if v1_caller_dep then mark_caller_dep res else res in
            record walk_results lam_oe_id res;
            Hashtbl.replace discover_cache key (res, br, summary_opt);
            (match summary_opt, !hole_collectors with
             | Some s, top :: _ -> top.rs_children <- (s, rel_pos) :: top.rs_children
             | _ -> ());
            res, br
          end
    and walk_sub ?(carries = captures_result) ?(captures_guard = fun _ _ -> false)
        ~eff_unused ~rel_pos allowed env sub =
      (* A captured guard lies outside the range of [sub]. *)
      if captures_guard env sub then fst (walk ~eff_unused ~rel_pos allowed env sub)
      else if has_holes allowed sub || carries env sub then
        fst (walk ~eff_unused ~rel_pos (intersect allowed (sub.oe_lo, sub.oe_hi)) env sub)
      else Ov_none
    (* The comparisons of a guard constrain their operands. *)
    and walk_guard ?carries ?captures_guard allowed env g =
      use_recurs (walk_sub ?carries ?captures_guard ~eff_unused:false ~rel_pos:Pos_consumed allowed env g)
    and walk_choice_arm ?carries ?captures_guard ~eff_unused ~rel_pos allowed env' idx arm =
      let tainted = lazy (taint_caller_dep env') in
      (match arm.oa_first_guard with
       | Some g ->
         let g_env = if idx = 0 && not arm.oa_has_prem then env' else Lazy.force tainted in
         walk_guard ?carries ?captures_guard allowed g_env g
       | None -> ());
      List.iter (walk_guard ?carries ?captures_guard allowed (Lazy.force tainted)) arm.oa_later_guards;
      walk_sub ?carries ?captures_guard ~eff_unused ~rel_pos allowed (Lazy.force tainted) arm.oa_body in
    (* A returned function can reach the caller through an alias. Defer its
       actual captures, even when its own body has no lexical hole. *)
    let returned = Hashtbl.create 8 in
    let rec defer_returned allowed = function
      | Ov_rec_def (rd, _) when not (Hashtbl.mem returned rd.rd_id) ->
        Hashtbl.add returned rd.rd_id ();
        defer_returned allowed rd.rd_val
      | Ov_cns_rec (_, _, _, _, cur) -> defer_returned allowed cur
      | Ov_lam (id, oid, arms, shadowed, caps, true, _)
          when not (Hashtbl.mem returned id)
               && List.exists (fun (_, v) -> obs_val_has_holes v) caps ->
        Hashtbl.add returned id ();
        deferred_lams := (oid, allowed, caps, arms, shadowed, true) :: !deferred_lams
      | _ -> () in
    (* A captured closure can hold the result, as well as a captured variable. *)
    let carries env oe =
      List.exists (fun x ->
          match List.assoc_opt x env with
          | Some v -> obs_val_has_holes v
          | None -> false) oe.oe_fvs in
    let walk_unapplied_arm ~joined ~eff_unused lam_oe_id straight_line allowed env idx arm =
      let env' = bind_obs_unknown env arm.oa_vars in
      let arm_pos = if eff_unused then Pos_tail else Pos_consumed in
      let res =
        if straight_line then begin
          Option.iter (walk_guard ~carries allowed env') arm.oa_first_guard;
          List.iter (walk_guard ~carries allowed env') arm.oa_later_guards;
          walk_sub ~carries ~eff_unused ~rel_pos:arm_pos allowed env' arm.oa_body
        end else
          walk_choice_arm ~carries ~eff_unused ~rel_pos:arm_pos allowed env' idx arm in
      record walk_results lam_oe_id res;
      if joined then record joined_results lam_oe_id res;
      if eff_unused then defer_returned allowed res in
    let all = 1, max_int in
    defer_returned all (fst (walk ~eff_unused:true ~rel_pos:Pos_tail all [] root));
    while !deferred_lams <> [] do
      let batch = List.rev !deferred_lams in
      deferred_lams := [];
      List.iter (fun (lam_oe_id, allowed, env, arms, shadowed_arms, lam_unused) ->
          let straight_line = is_straight_line_lam arms shadowed_arms in
          let joined = List.compare_length_with (arms @ shadowed_arms) 1 > 0 in
          List.iteri (fun idx arm ->
              if not (Hashtbl.mem visited_arms (lam_oe_id, idx)) then
                walk_unapplied_arm ~joined ~eff_unused:lam_unused lam_oe_id straight_line allowed env idx arm)
            arms;
          List.iter (walk_unapplied_arm ~joined ~eff_unused:lam_unused lam_oe_id false allowed env 1) shadowed_arms)
        batch
    done;
    if Hashtbl.length entered > 0 then begin
      (* Two closures of one lambda can differ in what they capture, so a call
         of one does not stand for the other. A closure passed as an argument
         has an id of its own but the same captures. *)
      let instance lam_oe_id caps idx =
        lam_oe_id, idx, List.map (fun (x, v) -> x, obs_val_id (escape v)) caps in
      let replayed = Hashtbl.create 32 in
      Hashtbl.iter (fun (_, idx) (lam_oe_id, caps) ->
          Hashtbl.replace replayed (instance lam_oe_id caps idx) ()) visited_instances;
      refuse_entered obs_later_use_msg !asserted_vals;
      List.iter (fun (hid, v) -> refuse_entered ~except:hid obs_detached_guard_msg [v])
        !detached_uses;
      Hashtbl.iter (fun _ -> function
          | Ov_lam (_, lam_oe_id, arms, shadowed_arms, caps, _, _) ->
            let refuse_captures arm =
              refuse_entered obs_ambiguous_msg (List.filter_map (fun (x, v) ->
                  if not (List.mem x arm.oa_vars)
                  && List.exists (fun oe -> List.mem x oe.oe_fvs) (arm_oes arm)
                  then Some v else None) caps) in
            List.iteri (fun idx arm ->
                if not (Hashtbl.mem replayed (instance lam_oe_id caps idx)) then refuse_captures arm) arms;
            List.iter refuse_captures shadowed_arms
          | _ -> ()) built_lams
    end;
    Hashtbl.iter (fun hid h ->
        if Hashtbl.mem consumed_reach hid then
          set_hole_unavailable obs_indirect_target_msg h)
      seq_exempted;
    Hashtbl.iter (fun _ -> set_hole_unavailable obs_later_use_msg) later_uses;
    (* [args] counts the arguments a value still takes before the result in
       question. A used result refuses the holes it carries. An applied one
       must be a function, so it refuses them unless it is a known lambda.
       What a pending application returns can depend on the closure and on the
       arguments, so no recorded walk shows it. Only a body that ends in
       lambdas does. *)
    let rec returns_lambda n oe =
      match oe.oe_kind with
      | Oe_lam (_, arms, shadowed) -> n = 1 || arms_return_lambda (n - 1) arms shadowed
      | Oe_let (_, _, _, body, _, _) | Oe_letrec (_, _, body, _)
      | Oe_seq (_, Some body) | Oe_attach (_, _, _, body) -> returns_lambda n body
      | _ -> false
    and arms_return_lambda n arms shadowed =
      List.for_all (fun arm -> returns_lambda n arm.oa_body) (arms @ shadowed) in
    let resolved = Hashtbl.create 8 in
    let rec resolve ~used args v =
      let key = used, args, obs_val_id v in
      if not (Hashtbl.mem resolved key) then begin
        Hashtbl.add resolved key ();
        match v with
        | Ov_recur r -> resolve_recur ~used args r
        | Ov_rec_def (rd, _) -> resolve ~used args rd.rd_val
        | Ov_cns_rec (_, _, _, _, cur) -> resolve ~used args cur
        | Ov_lam (_, _, arms, shadowed, _, _, _)
            when not used && (args = 0 || arms_return_lambda args arms shadowed) -> ()
        | _ ->
          iter_vals_holes ~on_recur:(resolve_recur ~used:true 0) all
            (fun h -> h.hole_recursive_use := true) [escape v]
      end
    and resolve_recur ~used args r =
      if not r.rr_written then
        match r.rr_source with
        | Rs_pending oe_id ->
          List.iter (resolve ~used args)
            (Option.value ~default:[] (Hashtbl.find_opt walk_results oe_id))
        | Rs_value v -> resolve ~used args v
        | Rs_applied r' ->
          (* A function that returns its own applied result would raise the
             count forever. Past the limit, look at the function itself. *)
          resolve_recur ~used (if args < recur_depth_limit then args + 1 else 0) r' in
    let used_returned = Hashtbl.create 8 in
    let rec use_returned v =
      if not (Hashtbl.mem used_returned (obs_val_id v)) then begin
        Hashtbl.add used_returned (obs_val_id v) ();
        match v with
        | Ov_recur r -> use_recur r
        | Ov_rec_def (rd, {rf_inner = true; _}) -> if not rd.rd_written then resolve ~used:true 0 v
        | Ov_rec_def (rd, _) -> use_returned rd.rd_val
        | Ov_cns_rec (_, _, _, _, cur) -> use_returned cur
        | Ov_bag (_, _, vs, _) | Ov_ambiguous (_, vs) -> List.iter use_returned vs
        | Ov_lam (_, oe_id, _, _, _, _, _) ->
          use_results oe_id (Option.value ~default:[] (Hashtbl.find_opt walk_results oe_id))
        | _ -> ()
      end
    and use_results oe_id results =
      let parts = List.concat_map (function
          | Ov_bag (_, _, vs, _) | Ov_ambiguous (_, vs) -> vs
          | v -> [v]) results in
      let direct v = List.exists (fun v' -> obs_val_id v' = obs_val_id v) parts in
      (* A function that returns its own result constrains it by nothing new. *)
      let rec own r =
        match r.rr_source with
        | Rs_pending id -> id = oe_id
        | Rs_applied _ -> false
        | Rs_value v ->
          let own_part = function
            | Ov_recur r -> own r
            | v -> not (obs_val_has_holes v) || direct v in
          match escape v with
          | Ov_bag (_, _, vs, _) | Ov_ambiguous (_, vs) -> List.for_all own_part vs
          | v -> own_part v in
      List.iter (function
          | Ov_recur r when own r -> ()
          | v -> use_returned v) parts in
    List.iter use_returned !used_functions;
    Hashtbl.iter use_results joined_results;
    Hashtbl.iter (fun _ r ->
        if r.rr_used then resolve_recur ~used:true 0 r;
        match r.rr_source with
        | Rs_applied r' -> resolve_recur ~used:false 0 r'
        | _ -> ()) recurs;
    Option.iter (fun f ->
        f { empty_obs_stats with
          obs_visits = !visits;
          obs_coverage_lookups = !coverage_lookups;
          obs_coverage_pass_checks = !coverage_pass_checks;
          obs_coverage_pair_checks = !coverage_pair_checks;
          obs_coverage_inserts = !coverage_inserts;
          obs_coverage_removes = !coverage_removes;
        })
      on_hole_obs
end
