(** Inferring and normalizing formulas for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)

val annotating_fun : bool ref
val annotating_letin : bool ref
val inform_toplevel : bool ref
val time_toplevel : bool ref
val unavailable_key_msg : string
val different_numbers_msg : string
val clash_msg : string
val hidden_extremum_msg : string

(** An arm of a local function that has copies ([unguarded_functions]), named by
    the numbers of the function and of the arm in it. *)
type arm_copy = {
  arm : int * int;
  by_argument : bool;  (** The argument of the function decides whether the arm runs. *)
  use : copy_use;
}

(** A copy is outside the branches, or in one. There it has the argument of a call,
    or is [Uncalled]. *)
and copy_use = Outside | Called | Uncalled

(** Each disjunct stores a trigger to be called when other disjuncts
    are eliminated during normalization-simplification. *)
type cnstrnt =
| A of Terms.formula
| And of cnstrnt list
| Impl of Terms.formula * cnstrnt
| Or of Defs.var_name *
          (Defs.VarSet.t * cnstrnt * Terms.formula * (unit -> unit)) list *
          cnstrnt
| All of Defs.VarSet.t * cnstrnt
| Ex of Defs.VarSet.t * cnstrnt
| ArmCheck of Defs.loc * arm_copy option
| RigidInhab of Terms.formula * Defs.loc

val cn_and : cnstrnt -> cnstrnt -> cnstrnt

(** Bounded multi-sort satisfiability of a conjunction of atoms.
    Returns [Ok (sep, witness_sort)] when satisfiable (treating numeric row
    limits, nonlinearity stops, and coefficient overflow conservatively as
    satisfiable), or [Error ()] when a contradiction is proved. When
    [bound_base] is false, the initial [NumLogic.satisfiable] pass runs without
    [!GuardBudget.search_max_rows], matching ordinary assertion checking. *)
val check_conjunction_sat :
  ?check_cfalse:bool -> ?bound_base:bool -> Defs.quant_ops -> Terms.formula ->
  (Terms.sep_formula * Defs.sort, unit) result

(** {2 Constraint inference} *)

(** The retry [unguarded_functions] copies the constraints of local functions into
    the branches that call them. A function stays where the program binds it if its
    move makes the constraint more than this many times as large as without any
    move (#1470). *)
val max_growth : int

(** The sum of {!Terms.atom_size} over the atoms of a constraint. *)
val constraint_size : cnstrnt -> int

val freshen_cns_scheme :
  Defs.var_name list * Terms.atom list * Terms.typ list *
  Terms.cns_name * Defs.var_name list ->
  Defs.var_name list * Terms.atom list * Terms.typ list *
  Terms.cns_name * Defs.var_name list
val freshening : Defs.var_name list -> Defs.var_name list * Defs.var_name Defs.VarMap.t
val freshen_val_scheme : Terms.typ_scheme -> Terms.typ_scheme
val constr_gen_pat : Terms.pat -> Terms.typ -> cnstrnt
type envfrag = Defs.VarSet.t * Terms.formula * (string * Terms.typ) list
val typ_to_sch : 'a * Terms.typ -> 'a * Terms.typ_scheme
(** Return a store cell where triggers will put which existentials are
    eliminated by which let-in patterns, and variables to preserve in
    the result (i.e. prevent from being dropped by simplification). *)
val constr_gen_expr :
  (string * Terms.typ_scheme) list ->
  Terms.uexpr -> Terms.typ ->
  (cnstrnt * Terms.iexpr) * (Terms.pat * int option) list ref *
    Defs.var_name list
type program = ((int * Defs.loc) list * Terms.struct_item) list
type solution =
  Defs.quant_ops * Terms.formula *
    (int * (Defs.var_name list * Terms.formula)) list
(** [written] gives an annotated definition's unary predicate, declared
    type, and precondition. [rigid_params] lists universally quantified
    variables of enclosing rigid written schemes (#349). *)
type solver = ?written:(int * Terms.typ * Terms.formula) ->
  ?rigid_params:Defs.VarSet.t ->
  uses_pos_assertions:bool -> new_ex_types:(int * Defs.loc) list ->
  preserve:Defs.VarSet.t -> cnstrnt -> solution
(** Like item inference, assumes the written precondition in the definition body. *)
val infer_prog_mockup :
  program -> (int * Defs.loc) list * Defs.VarSet.t * cnstrnt

(** Exported only for testing purposes. *)
val uses_pos_assertions : bool ref
val recursive_answer :
  ?written:Terms.formula -> ?drop_implied_written:bool ->
  ?unconditional:Defs.VarSet.t ->
  Defs.var_name list -> Defs.loc -> int -> solution ->
  Terms.hvsubst * Terms.subst * Terms.subst * Terms.typ_scheme
val numeric_guard : Terms.formula -> NumDefs.formula
val package_view : Terms.typ_scheme -> Terms.typ list ->
  Defs.var_name list * Terms.formula * Terms.typ list * Terms.cns_name * Terms.typ list ->
  Terms.typ_scheme option

(** The checks of a hole's report that refuse where they lack information
    (#1153). *)
val hides_bound : (int * (Defs.var_name list * Terms.formula)) list -> int -> bool

(** Tests can observe each candidate tried by the guarded domain filter. *)
val solved_index_witnesses :
  typ_sorts:(Terms.cns_name, Defs.sort list) Hashtbl.t ->
  cns_table:(Terms.cns_name,
             Defs.var_name list * Terms.formula * Terms.typ list *
             Terms.cns_name * Terms.typ list) Hashtbl.t ->
  extra_items:Terms.annot_item list ->
  gamma:(string * Terms.typ_scheme) list ->
  elim_extypes:(Terms.pat * int option) list ->
  pkg_ws:(Terms.pat * (Terms.package_witness * Terms.wrefs)) list ->
  scheme:Terms.typ_scheme ->
  e:Terms.texpr ->
  ?tests:Terms.texpr list ->
  ?bound:Terms.pat * (string * Terms.typ_scheme) list * Defs.loc ->
  ?on_guarded_trial:(Defs.var_name -> unit) ->
  unit ->
  Terms.choices

(** Source datatype and constructor declarations converted into the exact
    annotated items used by {!Checker.open_session}. *)
val program_declarations : program -> Terms.annot_item list

(** Case splits use the constructors in scope only when they cover the
    whole family. *)
type cns_decl
type constructor_family =
  | Tuple_family
  | Constructors of cns_decl list
  | Unsplittable of string
val constructors_of :
  committed:Terms.annot_item list -> all_decls:Terms.annot_item list ->
  Terms.cns_name -> constructor_family

(** Problem and answer types exposed to outer proposer plugins such as
    {!Cycles}. *)
type problem
type answer

val problem_source : problem -> (int * Defs.loc) list * Terms.struct_item
val problem_remaining : problem -> program
val problem_gamma : problem -> (string * Terms.typ_scheme) list
val problem_reusable_cycles : problem -> Terms.typ_scheme list

(** Consult the driver's selection for [s], marking [s] reached. *)
val problem_enabled : problem -> Strategy.t -> bool

(** Query the driver's selection for [s] without marking [s] reached. *)
val problem_peek_enabled : problem -> Strategy.t -> bool

(** Whether constructor bounds have already been computed for this program. *)
val problem_value_bounds_computed : problem -> bool

(** Whether rigid written schemes are solved without [χ] predicates (#349). *)
val problem_rigid_without_chi : problem -> bool

val problem_with_contract : (Terms.formula * Terms.typ) option -> problem -> problem

val direct_answer : ?solved:Contract.item_solved -> Proposer.finished_candidate -> answer
val answer_packages : answer -> (int * Defs.loc) list

(** Forcing a tentative recursive scheme can raise a located [NoAnswer]
    before [finish_answer] runs. *)
val answer_scheme : answer -> Terms.typ_scheme option
val finish_answer : answer -> Proposer.finished_candidate

val written_result_is_package : Terms.written_scheme option -> bool
val numeric_admission : Terms.formula -> NumDefs.formula
val export_defs :
  resolve:(Defs.var_name -> Terms.wref) ->
  skip:(Defs.var_name -> bool) ->
  name:(Defs.var_name -> Defs.var_name) ->
  (Defs.var_name * NumLinear.opening_def) list ->
  (Terms.witness list * (Defs.var_name * Terms.wref) list) option
val opening_witnesses :
  premise:Terms.formula ->
  outer:Defs.var_name list ->
  Terms.typ_scheme ->
  Terms.typ list ->
  Defs.loc ->
  (Terms.witness list * (Defs.var_name * Terms.wref) list) option
val identity_witnesses :
  ?enclosing:(Defs.var_name -> Defs.var_name) ->
  Terms.typ_scheme ->
  (Terms.witness list * (Defs.var_name * Terms.wref) list) option

(** The contradiction with which a call in [tests], or else an admitted input,
    shows that a recursive step breaks the bound of the written package.
    Exported for tests, which pass a [witness] to
    {!NumQuery.refuted_package_bound}. *)
val refute_package_step :
  ?witness:(NumDefs.term -> NumDefs.term list -> NumDefs.formula -> Defs.loc ->
            (NumDefs.term * NumDefs.formula) option) ->
  gamma:(string * Terms.typ_scheme) list -> name:string -> scheme:Terms.typ_scheme ->
  body:Terms.uexpr -> Terms.uexpr list -> exn option

val covers_numeric_alias : Terms.typ_scheme -> Terms.typ_scheme -> Defs.loc -> bool
val build_alias_candidate :
  ?witness:(Terms.witness list * (Defs.var_name * Terms.wref) list) ->
  ?reusable:bool ->
  string option -> Terms.pat -> string -> Defs.loc ->
  Terms.typ_scheme option -> Defs.loc -> string -> Terms.typ_scheme ->
  Proposer.finished_candidate

(** Where a constraint holds an atom: asserted under the given premises,
    itself a premise, or one of several alternatives. *)
type position = Asserted of Terms.formula | Premise | Alternative

(** Whether an answer gives the hole's type an index that the constraint
    does not prove (#1211). [binders] gives the premises of patterns with the
    variables that each binds, and [packages] says that the definition
    infers a package, which can hide the types of its contents. [branches] gives
    the types of a match's arms, where inference could also pack each arm by
    itself (#1254). [rigid] holds the indices of written types, which no answer
    picks. What is inside the packages of the type does not count with
    [contents = false]. *)
val picks_index :
  ?binders:(Terms.atom * Defs.VarSet.t) list -> ?packages:bool -> ?rigid:Defs.VarSet.t ->
  ?branches:Terms.typ list ->
  (position * Terms.atom) list -> Terms.subst ->
  given:Terms.formula -> locals:Terms.typ list ->
  ?contents:bool -> Terms.typ -> bool

(** Atoms with a tag and a position, and what the body of each inferred
    definition asserts once more at its calls. The copies hold at most
    [budget] atoms, and [on_limit] receives the predicate and the type of each
    call that they leave out for that. For tests: hole reports use it. *)
val follow_calls :
  ?budget:int -> ?on_limit:(int -> Terms.typ -> unit) ->
  known:int list ->
  bound:(int -> Defs.VarSet.t) ->
  local:(Defs.var_name -> bool) ->
  renamed:(Defs.var_name -> Defs.var_name -> unit) ->
  ('tag * position * Terms.atom) list -> ('tag * position * Terms.atom) list

(** Integer comparisons may show a guarded [assert false] unreachable.
    Arms with other bodies must type-check. [check_excluded locs] may defer
    negative goals at those locations until its final check. Both solvers
    must establish all negative clauses. Written type schemes without [_]
    are checked as rigid contracts by default via [on_written_schemes]
    (default {!Contract.refuse}). Valid rigid definitions are solved without
    [χ] and deliver lightweight [Satisfied] verdicts; failed rigid items run
    a diagnostic-only flexible re-solve to deliver [Contract.check_item]
    diagnostics (still refusing even if [on_written_schemes] returns [()]);
    flexible [_] schemes are omitted on the success path. A program with a
    hole is refused
    unless [on_holes] is given (#432). Then each definition that holds a
    hole passes the reports of its selected candidate, before the commit,
    even if that list is empty. [on_hole_commit] receives the item's
    location after commit, including commits on the private diagnostic
    driver. The result is for reporting only: typing may have dropped a hole in
    code it skips, so the result must not be checked or exported as the
    program. *)
type guard_check_verdict =
  | Guard_checks
  | Guard_fails of string option
  | Guard_check_undecided of string

(** Whether one index serves all branches. The search for it is incomplete, so
    there may be one where it is [Index_not_found]. *)
type guard_index =
  | One_index
  | No_index
  | Index_not_found
  | Index_undecided  (** The solver stopped for another reason. *)

type guard_abduce_result =
  | Guard_abduced of NumDefs.atom list
  | Guard_no_guard_needed
  | Guard_abduce_failed of string
  | Guard_abduce_undecided of string

type guard_branch_input = {
  gb_cn : cnstrnt;
  gb_has_unresolved_local_pred : bool;
}

type guard_solver = {
  gs_abduce :
    guard_vars:Defs.VarSet.t ->
    entry_prem:Terms.formula ->
    ?else_input:guard_branch_input ->
    guard_branch_input ->
    guard_abduce_result;
  gs_check_else_negation :
    comparisons:NumDefs.formula ->
    guard_branch_input ->
    guard_check_verdict;
  gs_check_branch :
    guard_branch_input ->
    guard_check_verdict;
  gs_one_index : guard_branch_input -> guard_index;
  gs_check_instances :
    guard_branch_input ->
    guard_check_verdict;
}

type item_kind =
  | Item_letrec
  | Item_let_var
  | Item_let_pat

(** [diagnostic_retry] holds for every private run of an item: the flexible
    retry after a rigid failure, and the one that confirms that a guard hole
    needs no guard. *)
type item_event =
  | Item_declarations of Terms.annot_item list
  | Item_enter of {
      ordinal : int;
      name : string;
      kind : item_kind;
      loc : Defs.loc;
      has_written : bool;
      has_rigid_written : bool;
      diagnostic_retry : bool;
    }
  | Item_done of {
      ordinal : int;
      name : string;
      diagnostic_retry : bool;
      committed : bool;
      error : string option;
    }

(** [open_guard_inputs] (default [false]) lets the shape pass of a guard hole
    refine every type variable of the hole's locals, written binders and
    pattern witnesses included. Tests set it to show that the branch check
    refuses such a shape by itself (#1039).

    [drop_written item exn] is asked when [exn] refuses a definition with a
    written type. If it holds, the definition is inferred again without that
    type, and inference goes on from there (#990). It is not asked when an
    earlier definition can have used the type: the caller then gets [exn], and
    has to start again. *)
val infer_prog :
  ?check_excluded:(Defs.loc list -> solver) ->
  ?enabled:(Strategy.t -> bool) ->
  ?check:bool ->
  ?accept:(Terms.annot_item list -> Proposer.verdict) ->
  ?on_commit:(Terms.annot_item list -> unit) ->
  ?on_holes:(Holes.report list -> unit) ->
  ?on_hole_commit:(Defs.loc -> unit) ->
  ?on_hole_obs:(HoleObs.obs_stats -> unit) ->
  ?on_item_event:(item_event -> unit) ->
  ?drop_written:(Terms.struct_item -> exn -> bool) ->
  ?guard_solver:guard_solver ->
  ?open_guard_inputs:bool ->
  ?on_written_schemes:(Contract.verdict list -> unit) ->
  ?extra_layers:(problem, answer) Proposer.layer list ->
  solver ->
  program ->
  (string * Terms.typ_scheme) list * Terms.annot_item list

(** Raise [Terms.Contradiction] when the rigid written precondition [phi]
    is unsatisfiable, or [Terms.NoAnswer] when its numeric part cannot be
    witnessed; return its sort separation otherwise. *)
val check_rigid_inhabited : Defs.loc -> Terms.formula -> Terms.sep_formula

(** {2 Normalization} *)
val normalize_expr : Terms.uexpr -> (int * Defs.loc) list * Terms.uexpr
val normalize_program :
  Terms.struct_item list -> ((int * Defs.loc) list * Terms.struct_item) list

type branch = Terms.formula * Terms.formula
type arm_premise = Terms.formula * Terms.formula * Defs.loc
type rigid_inhab = Terms.formula * Terms.formula * Terms.formula * Defs.loc

val prenexize : cnstrnt -> Defs.quant_ops * cnstrnt
val prenexize_with_prefix :
  cnstrnt -> Defs.quant_ops * NumQuery.quant_block list * cnstrnt
(** Each step pairs a local scope ID with the assumptions it introduces.
    Concatenate the formulas in list order to recover the premise. A scope
    encloses another when all its IDs occur there, including steps whose
    assumptions vanished during simplification. *)
type guard_premise = (int * Terms.formula) list

(** Normalize a detached guard-hole branch constraint without running opening
    triggers or dropping [NotEx] atoms, returning both branches and real-code
    arm premises (#432). *)
val normalize_guard_cnstrnt :
  Defs.quant_ops -> cnstrnt ->
  (guard_premise * Terms.formula) list *
  (guard_premise * Terms.formula * Defs.loc) list list
(** Returns a map from existential type to the unary predicate variable
    in which it will appear as result type. *)
val normalize :
  Defs.quant_ops -> cnstrnt -> (int, int) Hashtbl.t * branch list
(** Like {!normalize}, also returning the unsplit entry premises of real-code
    source arms as [(prem, guard_cnj, loc)]. The copies of one arm are in one list,
    and the arm is dead only if all of them are (#1519). When [rigid_inhabs] is supplied,
    also records each local rigid definition's enclosing premises and guard.
    [allow_dead] defaults to [not !Defs.nodeadcode]. For numerically
    unreachable arms it preserves type shapes and discharges index constraints. *)
val normalize_with_arms :
  ?allow_dead:bool -> ?rigid_inhabs:rigid_inhab list ref ->
  ?dead_arm_obl_max:int ref ->
  Defs.quant_ops -> cnstrnt ->
  (int, int) Hashtbl.t * branch list * arm_premise list list

(** Contains information about phantom enumerations,
    i.e. alternatives to a datatype parameter's nullary concrete type
    excluded by an [assert false] pattern-matching branch.
    If the value for an is an empty list, the entry is not a phantom
    enumeration. *)
val phantom_enumeration : (Terms.cns_name, Terms.cns_name list) Hashtbl.t

(** Eliminate shared conclusions. Solve [RetType] constraints. *)
val simplify :
  Defs.VarSet.t ->
  Defs.quant_ops -> branch list -> branch list

(** {2 Postprocessing and printing} *)

val separate_subst :
  ?avoid:Defs.VarSet.t -> ?keep:Defs.VarSet.t -> ?bvs:Defs.VarSet.t ->
  ?keep_uni:bool -> apply:bool ->
  Defs.quant_ops -> Terms.formula ->
  Terms.subst * Terms.formula
val separate_sep_subst :
  ?avoid:Defs.VarSet.t -> ?keep:Defs.VarSet.t -> ?bvs:Defs.VarSet.t ->
  ?keep_uni:bool -> apply:bool ->
  Defs.quant_ops -> Terms.sep_formula ->
  Terms.subst * Terms.sep_formula

val pr_cnstrnt : Format.formatter -> cnstrnt -> unit
val pr_brs : Format.formatter -> branch list -> unit
val pr_rbrs : Format.formatter -> (Terms.formula * Terms.formula) list -> unit
val pr_rbrs3 :
  Format.formatter -> (bool * Terms.formula * Terms.formula) list -> unit
val pr_rbrs4 :
  Format.formatter ->
  (bool * 'a list * Terms.formula * Terms.formula) list -> unit
val pr_rbrs5 :
  Format.formatter ->
  (bool * (int * Terms.typ) list *
     (int * Terms.typ * Terms.typ * Terms.lc) list * Terms.atom list *
     Terms.atom list)
         list -> unit

(** [join_statements limit statements] joins the statements that have one key.
    It drops duplicates, and keeps at most [limit] equations and bounds in all.
    Exported for tests: hole reports use it for what a definition asks in its
    arms. *)
val join_statements :
  int -> ('k * ('eq list * 'bound list)) list -> ('k * ('eq list * 'bound list)) list

val reset_state : unit -> unit
