(** Numeric sort operations for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)

(** [Redundant] means every fit seen so far would leave the inferred
    equations unchanged. *)
type opportunity = NumDefs.opportunity = Unseen | Redundant | Possible

(** Search modes read by numeric abduction. Only {!Proposer.with_fits} writes
    the current modes. *)
type search_mode = NumDefs.search_mode = Ordinary | Observe of opportunity ref | Recover
type fits = NumDefs.fits = {
  affine : search_mode;
  joint : search_mode;
  guard : search_mode;
}
val ordinary_fits : fits
val affine_search : search_mode ref
val joint_search : search_mode ref
val guard_choice : search_mode ref

(** Try four times as many linear combinations (k,-k,1/k,-1/k). *)
val abd_rotations : int ref
(** Keep less than N elements in abduction sums (default <6). *)
val abd_prune_at : int ref
val abd_timeout_count : int ref
(** Candidate work allowed in the first search of one simple abduction. *)
val abd_candidates_count : int ref
(** Rows allowed in one abduction projection or cyclic replay implication. *)
val search_max_rows : int ref
val abd_fail_timeout_count : int ref
(** Allow weakening when pruning integer inequalities with unit slack.
    Default [false]. *)
val strong_int_pruning : bool ref
val passing_ineq_trs : bool ref
(** Do not create subopti atoms of the form [k<=max(C,..)] etc. where
    [C] is a constant (default true). *)
val subopti_of_cst : [`No_sides | `Left_side | `Both_sides] ref
(** Replace variable=constant equations by variable=variable equations
    in initial abduction candidates to promote generality of
    answers. Default [true]. *)
val revert_csts : bool ref
(** How much to penalize an abduction candidate inequality for
    belonging to some formula in the discard list. Default [2]. *)
val discard_penalty : int ref
(** How much to penalize an abduction candidate inequality for
    containing a constant term. Default [4]. *)
val affine_penalty : int ref
(** How much to reward introducing a constraint on so-far
    unconstrained varialbe (or penalize, if negative). Default [2]. *)
val reward_constrn : int ref
(** How much to penalize for complexity; the coefficient $a$ in the
    description of {!complexity_scale}. Default [2.5]. *)
val complexity_penalty : float ref
(** How much to penalize for variables that are not parameters but
    instead instances from use sites of existential types. Default [6]. *)
val nonparam_vars_penalty : int ref
(** Prefer bound coming from outer scope, to inequality between two
    local parameters. Default [false]. *)
val prefer_bound_to_local : bool ref
(** Prefer a bound coming from outer scope, to inequality between two
    outer scope parameters. Default [false]. *)
val prefer_bound_to_outer : bool ref
(** Limit the effect of [prefer_bound_to_local] and
    [prefer_bound_to_outer] to inequalities with a constant 1. This
    corresponds to an upper bound of zero-indexed array/matrix/etc. *)
val only_off_by_1 : bool ref
(** Penalize abductive guess when the supporting argument comes from
    the partial answer, instead of from the current premise. Default [4]. *)
val concl_abd_penalty : int ref
(** Filter out less general abduction candidate atoms (does not
    guarantee overall more general answers). Default [false]. *)
val more_general : bool ref
(** How to scale coefficients when computing complexity: either by
    raising to the given power i.e. [a*k^b], or by linear scaling with
    a jump at the given threshold with the given height
    i.e. [a*k + a*1_{b<=k}]. Default [`LinThres (2, 2.0)]. *)
val complexity_scale : [`LinThres of float * float | `Pow of float] ref
(** Upper bound on the integer weights used to combine each pair of faces
    at a ridge in disjunction elimination. Default [3]. *)
val disjelim_rotations : int ref
(** How many opti atoms: [x = min(a, b)], [x = max(a, b)] in a
    postcondition. *)
val max_opti_postcond : int ref
(** How many subopti atoms: [min(a, b) <= x], [x <= max(a, b)] in a
    postcondition. *)
val max_subopti_postcond : int ref
(* TODO: export more knobs, i.e. global reference variables; also add their
   command-line interfaces in [InvarGenT.main]. *)

(** Propose a scalar key from upper bounds on the payload. The same [key]
    denotes the outer key in [admission] and [required] and the formal
    parameter in [post]. Only terms over [scope] can be exported. *)
val conditional_key :
  scope:Defs.VarSet.t -> key:Defs.var_name -> result:Defs.var_name ->
  admission:NumDefs.formula -> post:NumDefs.formula ->
  bands:NumDefs.formula list -> required:NumDefs.formula ->
  Defs.loc -> Terms.package_witness option

val num_of : Terms.typ -> NumDefs.term
val sort_formula : Terms.formula -> NumDefs.formula
val formula_of_sort : NumDefs.formula -> Terms.formula
val sort_of_assoc :
  (Defs.var_name * (Terms.typ * Defs.loc)) list -> NumDefs.formula
val sort_of_subst : Terms.subst -> NumDefs.formula

type subst = (NumDefs.term * Defs.loc) Defs.VarMap.t

val subst_num_formula : subst -> NumDefs.formula -> NumDefs.formula
val subst_formula : Terms.subst -> NumDefs.formula -> NumDefs.formula

val abd_fail_flag : bool ref
val abd_timeout_flag : bool ref
val abd_candidates_flag : bool ref

(** Restore or clear only the numeric flags. *)
val restore_abd_flags : Defs.solver_flags -> unit
val clear_abd_flags : unit -> unit

(** Merge the earlier numeric flags into the later snapshot. *)
val merge_abd_flags : Defs.solver_flags -> Defs.solver_flags -> Defs.solver_flags

(** Bound a retry of numeric abduction by the shared retry candidate pool,
    defaulting to [min !abd_timeout_count !abd_candidates_count]. Returns
    [None] (and emits a trace limit line when [check] is given) when the
    pool runs out; an already active retry pool is shared without
    replenishing it. *)
val with_retry_budget : ?check:string -> ?limit:int -> (unit -> 'a) -> 'a option
val abd_projection_limit_msg : string
(** The limit a {!Projection_limit} reached: [Expansion] is a polynomial
    expansion past {!NumDefs.max_poly_monomials}, [Rows] is a check's row budget
    ([max_rows], or the guard separator's), and [Enumeration] is a cap on
    candidate bounds or integer points. [Unbounded] is no cap: it marks a
    projection with infinitely many integer points, which no larger cap
    would enumerate. *)
type size_limit = NumDefs.size_limit =
  | Expansion
  | Rows
  | Enumeration
  | Unbounded

(** Reported for a {!Projection_limit} that escapes a definition's search. *)
val solver_size_limit_msg : size_limit -> string
val case_split_limit_msg : string
(** One budget for candidates, projected rows, repeated separator row-cap
    hits and required projection failures across guarded replays. Exhausting
    the work or required-projection limit leaves inference undecided; hitting
    the separator row-cap limit skips further affine separator searches for
    the item without aborting the guarded search. *)
type guard_search_budget = GuardBudget.guard_search_budget
exception Guard_search_limit of string
val guard_search_limit_msg : string
val guard_projection_limit_msg : string
val guard_abduction_work : int ref
val make_guard_search_budget : unit -> guard_search_budget
val with_guard_search_budget : guard_search_budget -> (unit -> 'a) -> 'a
val guard_budget_intervened : guard_search_budget -> bool
val trace_guard_search_budget : guard_search_budget -> unit
type guard_work_kind = NumDefs.guard_work_kind =
  | Guard_separator
  | Guard_validate
  | Guard_candidate
  | Guard_candidate_prep
  | Guard_other_rows
type guard_hooks = GuardBudget.guard_hooks = {
  spend_work : guard_work_kind -> int -> unit;
  separator_limit : unit -> unit;
  separator_skip : unit -> bool;
  projection_exhausted : unit -> unit;
  push_probe : Strategy.t -> unit;
  pop_probe : unit -> unit;
}
val active_guard_hooks : unit -> guard_hooks option
(** For uniformity, return an empty list as introduced
    variables. Raise [Contradiction] if constraints are contradictory
    and [Suspect] if no answer can be found. Raise [NoAnswer] on projection
    exhaustion. Optional cleanup attempts pass [required:false] so they
    can keep the original answer on projection exhaustion.
    Optional [caller_checks] are the
    unsplit positive obligations used to validate a recovered input bound.
    With [round_int], implication checks can use closed integer bounds.
    Inference enables it on a retry after an unresolved goal, bounded by
    {!with_retry_budget}. Every branch
    and guard proposal in that retry must consist of linear atoms over
    integer variables. The gate preserves the search for rational keys
    and package choices involving extrema.
    The leading [bool] of each branch tuple is ignored; every branch is
    enforced on every pass. *)
val abd :
  Defs.quant_ops ->
  bvs:Defs.VarSet.t ->
  xbvs:(int * Defs.VarSet.t) list ->
  ?orig_ren:(Defs.var_name, Defs.var_name) Hashtbl.t ->
  ?b_of_v:(Defs.var_name -> Defs.var_name) ->
  upward_of:(Defs.var_name -> Defs.var_name -> bool) ->
  nonparam_vars:Defs.VarSet.t ->
  ?required:bool ->
  discard:NumDefs.formula list ->
  ?iter_no:int ->
  ?trace_site:string ->
  ?caller_checks:(NumDefs.formula * NumDefs.formula) list ->
  ?round_int:bool ->
  (bool * (int * Terms.hvsubst) list *
     NumDefs.formula * NumDefs.formula) list ->
  Defs.var_name list * NumDefs.formula

(** For uniformity, we return an empty list as introduced variables.
    Raises [Terms.NoAnswer] with {!case_split_limit_msg} if expanding extremum
    cases in a branch exceeds {!search_max_rows}. *)
val disjelim :
  Defs.quant_ops -> ?previous:NumDefs.formula -> target_vs:Defs.VarSet.t -> preserve:Defs.VarSet.t ->
  bvs:Defs.VarSet.t -> param_bvs:Defs.VarSet.t ->
  guess:bool -> initstep:bool ->
  (NumDefs.formula * NumDefs.formula) list ->
  Defs.var_name list * NumDefs.formula * NumDefs.formula *
    NumDefs.formula list

(** Like {!disjelim}, tagging each surviving numeric region with its
    originating input branch index so other sorts can pair their own branch
    facts with each region. Raises [Terms.NoAnswer] with
    {!case_split_limit_msg} if extremum case expansion exceeds
    {!search_max_rows}. *)
val disjelim_indexed :
  Defs.quant_ops -> ?previous:NumDefs.formula -> target_vs:Defs.VarSet.t -> preserve:Defs.VarSet.t ->
  bvs:Defs.VarSet.t -> param_bvs:Defs.VarSet.t ->
  guess:bool -> initstep:bool ->
  (NumDefs.formula * NumDefs.formula) list ->
  Defs.var_name list * NumDefs.formula * NumDefs.formula *
    (int * NumDefs.formula) list

(** Eliminate provided variables from the substitution part of solved
    form and generally simplify the formula, but do not perform
    quantifier elimination -- preserve those variables that are not
    equal to something else. Raises [Terms.NoAnswer] with
    {!case_split_limit_msg} if redundancy pruning exceeds {!search_max_rows}
    when expanding extrema. *)
val simplify :
  Defs.quant_ops ->
  ?keepvs:Defs.VarSet.t -> ?localvs:Defs.VarSet.t -> ?guard:NumDefs.formula ->
  Defs.VarSet.t -> NumDefs.formula -> 
  Defs.var_name list * NumDefs.formula

(** Simplify the local constraints under their guard. In the initial
    supplier generalization, [allow_weakening] also admits consequences of
    the supplied formula. Extrema are checked before accepting a change.
    Raises [Terms.NoAnswer] with {!case_split_limit_msg} if extremum case
    expansion exceeds {!search_max_rows}. *)
val prune_redundant :
  Defs.quant_ops -> ?allow_weakening:bool -> ?localvs:Defs.VarSet.t ->
  ?guard:NumDefs.formula ->
  initstep:bool ->
  NumDefs.formula -> NumDefs.formula

(** Widen aligned postconditions by retaining old atoms implied by the
    new summary. Optional suppliers can also prove an atom over the shared
    interface when every projected branch entails it. An empty list
    disables this branch check. With [recover_caps], a new bound on that
    interface can tighten one arm of a retained bound by a constant.
    Raises [Terms.NoAnswer] with {!case_split_limit_msg} if redundancy
    pruning exceeds {!search_max_rows} when expanding extrema. *)
val converge :
  Defs.quant_ops -> ?recover_caps:bool -> ?localvs:Defs.VarSet.t -> ?guard:NumDefs.formula ->
  ?suppliers:(Defs.VarSet.t * NumDefs.formula list) ->
  initstep:bool ->
  NumDefs.formula -> NumDefs.formula -> NumDefs.formula

type state = NumLogic.state
val empty_state : state
val formula_of_state : state -> NumDefs.formula
val num_to_formula : NumDefs.formula -> Terms.formula
val pr_state : Format.formatter -> state -> unit
(** Alias of {!NumDefs.Projection_limit}. Raised by a check given [max_rows]
    once its derived rows (pairs of opposite bounds combined), nontrivial
    polynomial products, and visited extremum branches exceed that budget. It
    is not a verdict: the formula may be satisfiable or not. A check without
    [max_rows] raises it only when a polynomial expansion exceeds
    {!NumDefs.max_poly_monomials}. The payload names the limit reached. *)
exception Projection_limit of size_limit
(** Raised when an exact, complementing, or enumerating path cannot eliminate
    a variable that still occurs inside a degree >= 2 monomial after linear
    substitution, or when a surviving nonlinear state cannot certify a concrete
    observation. *)
exception Nonlinear_elimination
(** With [round_int], use integrality to tighten all-integer bounds.
    Inference enables it here to refute original guard premises. A
    surviving state can still have no sorted witness. *)
val satisfiable :
  ?max_rows:int -> ?round_int:bool -> ?state:state -> NumDefs.formula -> (exn, state) Aux.choice
val satisfiable_charged :
  charge:(int -> unit) -> ?round_int:bool -> ?state:state -> NumDefs.formula -> (exn, state) Aux.choice
val satisfiable_exn :
  ?max_rows:int -> ?round_int:bool -> ?state:state -> NumDefs.formula -> state
(** Check whether [formula] can still admit a sorted valuation ([Int_sort] in
    [Z], [Num_sort] in [R]) using rounded elimination, integer equality span
    checks, and a bounded cover of integer points over the tightest directly
    bounded integer coordinate. Fails closed to [true] on unbounded coordinates,
    nonlinear terms, or row/point budget exhaustion. *)
val satisfiable_sorted : ?max_rows:int -> ?max_points:int -> NumDefs.formula -> bool
(** Like {!satisfiable_sorted}, sharing [charge] with other checks and returning
    [on_limit] (default [true]) on nonlinear terms or row-budget exhaustion;
    unbounded coordinates and point-budget exhaustion still answer [true]. *)
val satisfiable_sorted_charged :
  charge:(int -> unit) -> ?on_limit:bool -> ?max_points:int -> NumDefs.formula -> bool

(** Use a state computed by {!satisfiable} to match the variable ordering.
    With [round_int = true], elimination may round bounds on integer rows
    to prove implications over integer indices. The default is rational
    elimination. *)
val implies_cnj : ?max_rows:int -> ?round_int:bool -> state -> NumDefs.formula -> bool
val implies_cnj_charged :
  charge:(int -> unit) -> ?round_int:bool -> state -> NumDefs.formula -> bool
(** Row charge bounded by {!search_max_rows} that emits a [TRACE num_limit]
    line on exhaustion without debiting an active guarded-search budget. *)
val traced_row_charge : string -> int -> unit
(** Row charge bounded by {!search_max_rows} and debited to the active
    guarded-search work budget when one is installed. *)
val search_row_charge : string -> int -> unit
(** Existential projection over numeric indices. The result is a disjunction
    of conjunctions. Atoms independent of [vars] retain their original form.
    With [round_int], the result can be tighter and still contains the
    projection over sorted valuations.
    With [exact] (default [true]), raises [Nonlinear_elimination] if an
    eliminated variable still occurs inside a degree >= 2 monomial after
    variable substitution. With [~exact:false], drops rows mentioning such
    variables and returns a necessary consequence. *)
val project_exists :
  ?max_rows:int -> ?round_int:bool -> ?exact:bool ->
  vars:Defs.VarSet.t -> NumDefs.formula -> NumDefs.formula list
(** Sample a constant from a solution that respects the variables' sorts.
    With [integer], the term must also take an integer value. *)
val constant_witness :
  max_rows:int -> integer:bool -> NumDefs.term -> NumDefs.formula -> Defs.loc ->
  NumDefs.term option
(** All integer values in the rational projection of the disjuncts onto the
    term. Raises [Projection_limit] for unbounded or oversized projections. *)
val bounded_integer_points :
  max_rows:int -> max_points:int -> NumDefs.term -> NumDefs.formula list -> Defs.loc ->
  NumDefs.term list
(** Return a linear cell if it is equivalent under [admission] to the
    nonempty projection. No variable in [vars] may occur in the admission.
    Generated rows, case visits, and candidate implication checks draw
    from the same [max_rows] budget. *)
val project_single_cell :
  ?max_rows:int -> vars:Defs.VarSet.t -> admission:NumDefs.formula ->
  NumDefs.formula -> NumDefs.formula option

(** Keep equations and inequalities in their original order. Their terms
    may contain products. *)
val linear_atoms : NumDefs.formula -> NumDefs.formula

(** Disjunctive complement branches of a numeric atom: each branch is a
    conjunction of strict inequalities [hi > lo] built by [positive loc hi lo].
    Covers [Eq], [Leq], [Subopti] ([min(a,b) <= 0]), and all three violation
    branches of [Opti] ([max(a,b) = 0]). *)
val atom_violations :
  (Defs.loc -> NumDefs.term -> NumDefs.term -> 'a) -> NumDefs.atom -> 'a list list

(** Check a numeric value alias after identifying the requested public tuple. *)
val cycle_alias : premise:NumDefs.formula -> hidden:Defs.VarSet.t -> NumDefs.formula -> Defs.loc -> bool
(** A definition of a hidden index: a linear term, or the absolute value
    of one. *)
type opening_def = NumLinear.opening_def = Opening_eq of NumDefs.term | Opening_abs of NumDefs.term
(** The tight opening of the [hidden] indices of a formula under [premise],
    in dependency order, when it satisfies every row on the whole premise.
    Validation settles signs entailed by the premise and caps the number of
    feasible sign cells explored. When [lp_count] is given, each rational LP
    solved increments it. *)
val instance_opening : ?lp_count:int ref -> premise:NumDefs.formula -> hidden:Defs.VarSet.t ->
  NumDefs.formula -> Defs.loc -> (Defs.var_name * opening_def) list option

(** Feasibility of a numeric premise and a finite conjunction of
    admission => postcondition clauses. Use fresh private witnesses for each
    distinct opening. Cells licensing the same opening may share its postcondition. *)
val conditional_satisfiable :
  ?max_rows:int -> NumDefs.formula -> (NumDefs.formula * NumDefs.formula) list -> bool
type common_result = NumQuery.common_result =
  | Covered
  | Uncovered of { exact : bool; none_covered : bool }

(** Search for a free observation satisfying [pre] and
    [forall keys. admission => exists witnesses. post]. [admissions] is a
    union of cells. Nonempty [alternatives] replaces [post] by a disjunction.
    The key and witness sets must be disjoint and fresh for [pre].
    A free observation in [pre] is chosen before the keys. A value among
    the witnesses is chosen separately at each key.

    Integer observations and private witnesses are read from their sorts.
    Projection remains rational, and the integer tuple test can retain
    cells without a sorted point. [exact] records whether the observation
    check avoided an overflow fallback. [none_covered] records the absence
    of a separating key in the projected cells. A definite refusal also
    needs an inhabited premise and exact guarded-hit coverage. *)
val common_result_check :
  ?alternatives:NumDefs.formula list ->
  keys:Defs.VarSet.t -> witnesses:Defs.VarSet.t ->
  admissions:NumDefs.formula list -> post:NumDefs.formula -> NumDefs.formula ->
  common_result

(** The rational feasibility query used by cycle and hidden-extremum search. *)
val common_result_possible :
  keys:Defs.VarSet.t -> witnesses:Defs.VarSet.t ->
  admissions:NumDefs.formula list -> post:NumDefs.formula -> NumDefs.formula -> bool

type quant_block = NumQuery.quant_block =
  | Forall of Defs.VarSet.t
  | Exists of Defs.VarSet.t

(** Validity of [prefix . /\_{i} (admission_i => post_i)] over the rationals.
    [prefix] lists disjoint quantifier blocks from outermost to innermost.
    Every variable in any [admission_i] must be bound by a [Forall] block, and
    every variable in any [post_i] must be bound in [prefix]; otherwise raises
    [Invalid_argument]. Raises [Projection_limit] when the shared [max_rows]
    budget is exhausted. *)
val quantified_clauses_valid :
  ?max_rows:int -> prefix:quant_block list ->
  (NumDefs.formula * NumDefs.formula) list -> bool
(** Incremental check whether |= Q.A. Raises [Contradiction]. Passing
    [cmp_v] reuses a {!make_cmp} order across incremental calls on the same
    quantifier prefix. *)
val holds :
  ?cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  Defs.quant_ops -> Defs.VarSet.t ->
  state -> NumDefs.formula -> state
(** Incremental check whether |= Q.A. Collects implied formulas that
    would not hold if the given parameters were universally quantified.
    Raises [Contradiction]. Passing [cmp_v] reuses a {!make_cmp} order across
    incremental calls on the same quantifier prefix. *)
val abductive_holds :
  ?cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  Defs.quant_ops -> bvs:Defs.VarSet.t ->
  state -> NumDefs.formula -> state * NumDefs.formula
(** Search over [variables] for affine forms that jointly separate [live] from
    the satisfiable [forbidden] cells: every satisfiable forbidden cell makes at
    least one form nonpositive, while each [live] state keeps a point where
    every form is strictly positive. Return the first candidate accepted by
    [accept], or [None] when no [forbidden] guard is satisfiable, when a check
    exceeds the row cap, when the active guarded budget has reached its
    repeated separator row-cap limit, or when no guard is found. May raise
    [Not_found] if [fuel] runs out while building cell cones. *)
val separating_guard :
  variables:Defs.VarSet.t ->
  live:state list ->
  forbidden:(NumDefs.formula * Defs.loc) list ->
  fuel:int ref ->
  accept:(NumDefs.term list -> 'a option) ->
  Defs.loc ->
  'a option
(** Synthesize a guard that excludes the satisfiable branches in [neg_cns]
    while preserving witnesses in [verif_cns]. Drops branches proved
    unsatisfiable up front and returns [[]] immediately when none remain.
    Raises [Terms.NoAnswer] with {!case_split_limit_msg} if redundancy pruning
    of a negative constraint exceeds {!search_max_rows} when expanding extrema. *)
val negation_elim :
  Defs.quant_ops -> bvs:Defs.VarSet.t ->
  verif_cns:state list ->
  (NumDefs.formula * Defs.loc) list ->
  NumDefs.formula
(** Like {!negation_elim}, reusing pre-solved states from the caller's
    liveness check when available instead of solving each guard again.
    Each entry of [verif_cns] pairs the lazy premise state of a verification
    branch with the full state of its premise and conclusions; on tied
    contradiction counts, candidates that kill a branch's premise are
    preferred to those that leave the premise satisfiable while contradicting
    its conclusion, with {!NumDefs.formula_size} as the next tie-break.
    When every direct atom of a forbidden branch still contradicts a live
    state, also streams deduplicated single-variable linear-equation rewrites
    of its inequalities (bounded by {!abd_timeout_count}), adopting a rewrite
    only when it strictly improves [(broken, refuted)]. *)
val negation_elim_pre_solved :
  Defs.quant_ops -> bvs:Defs.VarSet.t ->
  verif_cns:(state Lazy.t * state) list ->
  (NumDefs.formula * Defs.loc * state option) list ->
  NumDefs.formula
type residual_eq_kind = NumLogic.residual_eq_kind =
  | Nonlinear_eq
  | Held_int_eq of Defs.var_name
  | Linear_eq

val separate_subst :
  Defs.quant_ops -> ?no_csts:bool -> ?avoid:Defs.VarSet.t ->
  ?keep:Defs.VarSet.t -> ?keep_uni:bool -> ?bvs:Defs.VarSet.t ->
  apply:bool -> NumDefs.formula ->
  Terms.subst * NumDefs.term Defs.VarMap.t * NumDefs.formula

(** Like {!separate_subst}, and also classifies each residual equation emitted
    from the solved system by the monomial degrees and integer-sort check of
    its normalized row, without rebuilding polynomials. *)
val separate_subst_classified :
  Defs.quant_ops -> ?no_csts:bool -> ?avoid:Defs.VarSet.t ->
  ?keep:Defs.VarSet.t -> ?keep_uni:bool -> ?bvs:Defs.VarSet.t ->
  apply:bool -> NumDefs.formula ->
  Terms.subst * NumDefs.term Defs.VarMap.t * NumDefs.formula *
  (residual_eq_kind * NumDefs.atom) list

(** Build a strict total variable order for one numeric solve from [q.cmp_v],
    ordering rightmost quantifier variables first and breaking ties within a
    block by [within] (a strict total order, default reverse variable name).
    The closure ranks variables on first sight, matches the raw quantifier
    order on every total preorder, preserves every explicit
    [Left_of]/[Right_of] edge of a strict partial order, and breaks cycles
    deterministically. *)
val make_cmp :
  ?within:(Defs.var_name -> Defs.var_name -> int) ->
  Defs.quant_ops -> Defs.var_name -> Defs.var_name -> int

val transitive_cl : Defs.quant_ops -> NumDefs.formula -> NumDefs.formula

(** Eliminate numeric variables outside [protected] that are defined by linear
    equations in a branch premise, returning the constraints that still
    restrict [protected]. *)
val residual_premise_guards :
  protected:Defs.VarSet.t -> NumDefs.formula -> NumDefs.formula

(** Decide whether every step satisfying [guard] and [step] leaves the
    recession cone of [guard] along [params]. When [guard] and [step] are
    jointly satisfiable and no step stays in that cone, Farkas's lemma yields
    a linear ranking functional bounded below on [guard] that decreases by a
    positive constant on each step, refuting any nonempty invariant. *)
val refutes_recursive_step :
  ?max_rows:int ->
  params:(Defs.var_name * Defs.var_name) list ->
  guard:NumDefs.formula ->
  NumDefs.formula ->
  Defs.loc option

(** Internal linear-form and polytope helpers exported for {!Cycles} until
    stage 4 (#25) replaces the numeric solver core. *)
module Linear : sig
  type w = (Defs.var_name * Num.num) list * Num.num * Defs.loc
  type w_subst = w Defs.VarMap.t
  type w_atom = NumLinear.Linear.w_atom =
    | Eq_w of w | Leq_w of w | Opti_w of (w * w) | Subopti_w of (w * w)
  module CombMap = NumLinear.Linear.CombMap
  val state_cmp_v : Defs.var_name -> Defs.var_name -> int
  val compare_comb : (Defs.var_name * Num.num) list -> (Defs.var_name * Num.num) list -> int
  val compare_w : cmp_v:(Defs.var_name -> Defs.var_name -> int) -> w -> w -> int
  val equal_w : cmp_v:(Defs.var_name -> Defs.var_name -> int) -> w -> w -> bool
  val zero_p : w -> bool
  val fvs_w : w -> Defs.VarSet.t
  val norm_w : cmp_v:(Defs.var_name -> Defs.var_name -> int) -> w -> w
  val mult : Num.num -> w -> w
  val sum_w : cmp_v:(Defs.var_name -> Defs.var_name -> int) -> w -> w -> w
  val diff : cmp_v:(Defs.var_name -> Defs.var_name -> int) -> w -> w -> w
  val subst_w : cmp_v:(Defs.var_name -> Defs.var_name -> int) -> w_subst -> w -> w
  val flatten : cmp_v:(Defs.var_name -> Defs.var_name -> int) -> NumDefs.atom -> w_atom
  val split_flatten :
    cmp_v:(Defs.var_name -> Defs.var_name -> int) -> NumDefs.formula ->
    w list * w list * (w * w) list * (w * w) list
  val expand_cst : Num.num -> NumDefs.term
  val expand_w : w -> NumDefs.term
  val expand_atom : bool -> w -> NumDefs.atom
  val implies_cnj_charged :
    charge:(int -> unit) -> ?round_int:bool -> state -> NumDefs.formula -> bool
  val search_row_charge : string -> int -> unit
  val cycle_rows : NumDefs.formula -> w list
  val cycle_point : ?pivot:(unit -> unit) -> w list -> Num.num Defs.VarMap.t option
  val normalize_cycle_row : w -> w
  val cycle_entails : ?pivot:(unit -> unit) -> w list -> Defs.loc -> w -> bool
  val cycle_bound : Defs.var_name -> w -> Num.num * w
  val cycle_abs : Defs.var_name -> Defs.VarSet.t -> w list -> w * w list
  val cycle_coefficient : Defs.var_name -> (Defs.var_name * Num.num) list -> Num.num
  val cycle_fibres : w list -> Defs.VarSet.t -> w list -> w list -> Defs.loc -> bool
  val expand_opening_defs :
    (Defs.var_name * [`Eq of w | `Abs of w]) list -> (Defs.var_name * opening_def) list
  val project_cycle_rows : ?reduce:bool -> Defs.var_name list -> w list -> Defs.loc -> w list
  val project_cycle_domain : ?preserve_int:bool -> Defs.VarSet.t -> NumDefs.formula -> Defs.loc -> w list
end
