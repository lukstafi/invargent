(** Proposer interface and single strategy driver for InvarGenT (#24).

    A strategy is a value that either proposes a finished candidate answer
    directly or reshapes the item problem for the driver to solve. One driver
    owns the typing environment [gamma], reusable cycle schemes, existential
    package rollback ([all_ex_types], [sigma], [extype_id]), solver mode
    references ({!affine_search}, {!joint_search}, {!guard_choice},
    {!let_reading}, {!function_binding}, {!index_reading}),
    and candidate acceptance through {!Checker}.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** A complete, ready-to-check candidate for one toplevel item. *)
type finished_candidate = {
  bindings : (string * Terms.typ_scheme) list;
  items : Terms.annot_item list;
  reusable_schemes : Terms.typ_scheme list;
}

(** The checker's verdict on a candidate.
    - [Accepted]: all obligations hold.
    - [Accepted_original]: the definition checks but the simplified guards
      are undecided. Commit the original guards.
    - [Refuted exn]: a definite counterexample with complete invariant
      derivation; the driver rolls back and tries the next candidate.
    - [Undecided exn]: the solver ran out of its limit or invariant derivation
      was inconclusive; the driver stops immediately so load cannot steer
      strategy selection (#39). *)
type verdict =
  | Accepted
  | Accepted_original
  | Refuted of exn
  | Undecided of exn

(** Failure recorded by an attempt, carrying its diagnostic solver flags
    and the problem that was last tried. *)
type 'p failure = {
  exn : exn;
  flags : Defs.solver_flags;
  last : 'p;
  refuted : bool;
}

(** Abstract snapshot of existential-package state ([all_ex_types], [sigma],
    [extype_id]). Owned by the driver. *)
type snapshot

(** Save the binding stack of each registered package in [sigma].
    [~include_constructors:true] saves the whole table for a hole
    continuation that can introduce named constructors. *)
val save : ?include_constructors:bool -> unit -> snapshot

(** Restore package registrations, the fresh id and the saved scope of [sigma]. *)
val restore : snapshot -> unit

(** Abstract handle to a tentative answer paired with the state snapshot left
    by the attempt that produced it. *)
type 'a found

val found_value : 'a found -> 'a

(** Abstract witness that a {!finished_candidate} passed the driver's checker
    gate. Only {!Proposer} constructs values of this type, and only {!commit}
    installs them. *)
type checked_candidate

(** Lazy, feedback-driven candidate stream returned by a strategy.
    - [Nothing]: this strategy contributes no change; the outcome so far stands.
    - [Problem (p, k)]: ask the driver to solve [p] in the layers beneath this
      one (from the item's initial snapshot) and feed the result back to [k].
    - [Retry p]: solve [p] beneath this layer, as [Problem] does. Without an
      accepted answer the outcome so far stands, also where the checker cannot
      decide the new answer or the search stops at a limit.
    - [Tentative (p, k)]: like [Problem], but defer the checker gate until the
      strategy filters the candidate and yields [Keep] or [Answer].
    - [Answer a]: propose [a] directly; the driver finishes and checks it.
    - [Keep f]: select an existing handle [f], reinstating its state and
      checking it if it was produced tentatively.
    - [Fail f]: replace the current failure and its diagnostic flags with [f].
    - [Refuse exn]: abort the current item's search with [exn], bypassing
      remaining strategies unless an enclosing layer's [on_escape] converts it. *)
type ('p, 'a) candidates =
  | Nothing
  | Retry of 'p
  | Problem of 'p * (('a found, 'p failure) result -> ('p, 'a) candidates)
  | Tentative of 'p * (('a found, 'p failure) result -> ('p, 'a) candidates)
  | Answer of 'a
  | Answer_or of 'a * ('p failure -> ('p, 'a) candidates)
  | Keep of 'a found
  | Check_or of 'a found * ('p failure -> ('p, 'a) candidates)
  | Fail of 'p failure
  | Refuse of exn

(** When a strategy is consulted. Returning [None] skips the strategy without
    marking its switch reached; returning [Some thunk] consults the driver's
    enabled predicate (marking the switch reached) and forces [thunk] only if
    enabled. [On_refutation] is consulted on a failure when the checker refuted
    some answer to the item, which is then the error to report. *)
type ('p, 'a) ask =
  | Instead of ('p -> (unit -> ('p, 'a) candidates) option)
  | On_failure of ('p -> 'p failure -> (unit -> ('p, 'a) candidates) option)
  | On_refutation of ('p -> (unit -> ('p, 'a) candidates) option)
  | On_answer of ('p -> 'a found -> (unit -> ('p, 'a) candidates) option)

type ('p, 'a) strategy = {
  switch : Strategy.t option;
  ask : ('p, 'a) ask;
}

(** One stratum of strategies. [on_enter], when present, allocates fresh
    observation state for problems entering this layer; [on_escape], when
    present, may convert an escaping exception (such as [Key_refuted] or
    [NumDefs.Guard_search_limit]) into a layer-level failure. *)
type ('p, 'a) layer = {
  strategies : ('p, 'a) strategy list;
  on_enter : ('p -> 'p) option;
  on_escape : ('p -> exn -> 'p failure option) option;
}

val make_layer :
  ?on_enter:('p -> 'p) ->
  ?on_escape:('p -> exn -> 'p failure option) ->
  ('p, 'a) strategy list ->
  ('p, 'a) layer

(** Search modes read by numeric abduction. Only {!with_fits} writes the
    current modes. *)
val affine_search : NumDefs.search_mode ref
val joint_search : NumDefs.search_mode ref
val guard_choice : NumDefs.search_mode ref

(** The sole writer of {!affine_search}, {!joint_search}, and
    {!guard_choice}, always restoring them on return or exception. *)
val with_fits : NumDefs.fits -> (unit -> 'a) -> 'a

(** How [Infer.normalize_with_arms] reads a [let] that it can no longer
    postpone, when the value is a package only through an equal variable. The
    [let] opens the package, except under [Recover], which reads it as an
    ordinary value (#1395). Only {!with_let_reading} writes it. *)
val let_reading : NumDefs.search_mode ref

(** The sole writer of {!let_reading}, always restoring it on return or
    exception. *)
val with_let_reading : NumDefs.search_mode -> (unit -> 'a) -> 'a

(** How [Infer.constr_gen_expr_with_arities] binds a local function. Its [let]
    guards the body with an equation that names the function's type. Under
    [Recover] it has no such guard (#1386), and a function that only branches
    call has its requirements in these branches (#1423), together with the
    functions that it calls (#1470). Only {!with_function_binding} writes it. *)
val function_binding : NumDefs.search_mode ref

(** The sole writer of {!function_binding}, always restoring it on return or
    exception. *)
val with_function_binding : NumDefs.search_mode -> (unit -> 'a) -> 'a

(** How the search reads the rational indices of a converged answer that a
    constructor needs as integers. [Observe] records that there are some, and
    [Recover] resumes the search with them as integers (#1394). Only
    {!with_index_reading} writes it. *)
val index_reading : NumDefs.search_mode ref

(** The sole writer of {!index_reading}, always restoring it on return or
    exception. *)
val with_index_reading : NumDefs.search_mode -> (unit -> 'a) -> 'a

(** Abstract driver owning [gamma], [reusable_cycle_schemes], accepted items,
    strategy selection, and checker session. *)
type driver

val create :
  ?initial_gamma:(string * Terms.typ_scheme) list ->
  ?enabled:(Strategy.t -> bool) ->
  ?accept:(Terms.annot_item list -> verdict) ->
  ?on_commit:(Terms.annot_item list -> unit) ->
  ?report:(Terms.annot_item list -> string -> Terms.typ_scheme -> unit) ->
  unit ->
  driver

(** Continue from the same bindings, with [bindings] added in front, and the
    same reusable cycle schemes, committed items and strategy selection. The fork accepts candidates without checking them.
    Its commits update only the fork and call none of the parent's callbacks.
    The caller still saves and restores global package state. *)
val fork_for_diagnostics :
  ?bindings:(string * Terms.typ_scheme) list -> driver -> driver

(** Build a checker-backed [accept] and [on_commit] pair from a persistent
    {!Checker.session}. *)
val checker_accept : Checker.session -> Terms.annot_item list -> verdict

(** Whether the checker accepts [items] in a program with [declarations]. This
    is for a report on an unfinished program, so nothing is printed or logged.
    [Error] carries the message of a checker that gave no verdict, for instance
    because its solver is missing or has stopped: the report must not pass that
    off as a refusal. *)
val checker_agrees :
  declarations:Terms.annot_item list -> Terms.annot_item list -> (bool, string) result

val gamma : driver -> (string * Terms.typ_scheme) list
val reusable_cycle_schemes : driver -> Terms.typ_scheme list

(** Consult the driver's selection for [s] via {!Strategy.consult}, marking
    [s] reached. *)
val is_enabled : driver -> Strategy.t -> bool

(** Query the driver's selection for [s] without marking [s] reached. Use
    before an applicability check whose [None] branch must leave [s] unreached
    while still letting [-disable] skip the check. *)
val peek_enabled : driver -> Strategy.t -> bool

val results : driver -> (string * Terms.typ_scheme) list * Terms.annot_item list

(** Solve one item through [layers] (innermost first) over [leaf], finishing
    and checking candidates before returning a {!checked_candidate}. Restores
    existential state on failure. *)
val solve :
  driver ->
  finish:('a -> finished_candidate) ->
  leaf:('p -> 'a) ->
  layers:('p, 'a) layer list ->
  'p ->
  checked_candidate

(** Commit a {!checked_candidate} to [driver]: installs its bindings into
    [gamma], records any [reusable_schemes], appends its [items], notifies
    [on_commit], and calls [report]. Nothing outside {!Proposer} can install
    an answer. *)
val commit : driver -> checked_candidate -> unit

(** Solve and immediately commit one item. [selected] sees the winning
    candidate after selection, in its restored state, before the commit;
    a hole's report is resolved there (#432). *)
val item :
  ?selected:(finished_candidate -> unit) ->
  driver ->
  finish:('a -> finished_candidate) ->
  leaf:('p -> 'a) ->
  layers:('p, 'a) layer list ->
  'p ->
  unit
