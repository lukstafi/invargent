(** Numeric sort operations for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)

(** Retry a failed search with fitted scalar equations. *)
val with_affine_retry : (unit -> 'a) -> 'a
(** Retry a failed declaration with joint equation fits and projected numeric guards. *)
val with_joint_retry : (unit -> 'a) -> 'a
val observe_guard_choices : (unit -> 'a) -> 'a * bool
val with_combined_guards : (unit -> 'a) -> 'a

(** Try four times as many linear combinations (k,-k,1/k,-1/k). *)
val abd_rotations : int ref
(** Start abduction on all branches rather than only non-recursive. *)
val early_num_abduction : bool ref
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
(** Twice as many angles of rotation are tried out for *)
val disjelim_rotations : int ref
(** How many opti atoms: [x = min(a, b)], [x = max(a, b)] in a
    postcondition. *)
val max_opti_postcond : int ref
(** How many subopti atoms: [min(a, b) <= x], [x <= max(a, b)] in a
    postcondition. *)
val max_subopti_postcond : int ref
(* TODO: export more knobs, i.e. global reference variables; also add their
   command-line interfaces in [InvarGenT.main]. *)

(** Propose an integer-affine key at recursive uses of a translated scalar
    interval. The caller must check the proposal against the full program. *)
val fit_interval_call :
  index:Defs.var_name -> key:Defs.var_name -> samples:int list ->
  bands:(int * int) list ->
  package:(Defs.var_name * Defs.var_name * NumDefs.formula) ->
  NumDefs.formula -> Defs.loc -> NumDefs.atom option

(** If a single line fails, [piecewise] also tries minima and maxima of
    lines and piecewise integer interpolation. Extra variables in each
    candidate are local to one call. *)
val fit_interval_calls :
  ?piecewise:bool -> index:Defs.var_name -> key:Defs.var_name -> samples:int list ->
  bands:(int * int) list -> package:(Defs.var_name * Defs.var_name * NumDefs.formula) ->
  NumDefs.formula -> Defs.loc -> NumDefs.formula list

(** Symbolic extrema of admissible keys across any number of exposed input
    indices, for fixed forbidden bands and integer-affine key bounds. *)
val symbolic_interval_calls :
  inputs:Defs.VarSet.t -> key:Defs.var_name -> bands:(int * int) list ->
  package:(Defs.var_name * Defs.var_name * NumDefs.formula) ->
  NumDefs.formula -> Defs.loc -> NumDefs.formula list

(** Select the full guard check when a key occurs on only one side of a
    disjunction or opposing bounds include an exposed admission face. *)
val has_conditional_key_bound : keys:Defs.var_name list -> NumDefs.formula -> bool

(** Propose a scalar key from upper bounds on the payload. The same [key]
    denotes the outer key in [admission] and [required] and the formal
    parameter in [post]. Only terms over [scope] can be exported. *)
val conditional_key :
  scope:Defs.VarSet.t -> key:Defs.var_name -> result:Defs.var_name ->
  admission:NumDefs.formula -> post:NumDefs.formula ->
  bands:NumDefs.formula list -> required:NumDefs.formula ->
  Defs.loc -> Terms.package_witness option

(** Select a legal key by guarded affine cases, allowing the interval's
    lower and upper offsets to depend on observed integer arguments. The graph
    covers the original key domain even if avoidance is impossible. When
    [checks] is supplied, require every written opening to miss those bands
    before returning a proposal. *)
val guarded_interval_call :
  ?checks:(NumDefs.term * NumDefs.term) list ->
  inputs:Defs.VarSet.t -> key:Defs.var_name -> result:Defs.var_name ->
  bands:(NumDefs.term * NumDefs.term) list -> post:NumDefs.formula ->
  NumDefs.formula -> Defs.loc -> NumDefs.formula list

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
(** Call [keep_abd_failure exn] when catching [exn]. It reads the current
    numeric budget flags and returns a function that restores them and
    re-raises [exn]. *)
val keep_abd_failure : exn -> unit -> 'a
val abd_projection_limit_msg : string
(** One budget for candidates, projected rows and required projection
    failures across guarded replays. Exhaustion leaves inference undecided. *)
type guard_search_budget
exception Guard_search_limit of string
val guard_search_limit_msg : string
val guard_projection_limit_msg : string
val guard_abduction_work : int ref
val make_guard_search_budget : unit -> guard_search_budget
val with_guard_search_budget : guard_search_budget -> (unit -> 'a) -> 'a
(** For uniformity, return an empty list as introduced
    variables. Raise [Contradiction] if constraints are contradictory
    and [Suspect] if no answer can be found. Raise [NoAnswer] on projection
    exhaustion. Optional cleanup attempts pass [required:false] so they
    can keep the original answer on projection exhaustion.
    Optional [caller_checks] are the
    unsplit positive obligations used to validate a recovered input bound.
    With [round_int], implication checks can use closed integer bounds.
    Inference enables it on a retry after an unresolved goal. Every branch
    and guard proposal in that retry must consist of linear atoms over
    integer variables. The gate preserves the search for rational keys
    and package choices involving extrema. *)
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

(** For uniformity, we return an empty list as introduced variables. *)
val disjelim :
  Defs.quant_ops -> ?previous:NumDefs.formula -> target_vs:Defs.VarSet.t -> preserve:Defs.VarSet.t ->
  bvs:Defs.VarSet.t -> param_bvs:Defs.VarSet.t ->
  guess:bool -> initstep:bool ->
  (NumDefs.formula * NumDefs.formula) list ->
  Defs.var_name list * NumDefs.formula * NumDefs.formula *
    NumDefs.formula list

(** Eliminate provided variables from the substitution part of solved
    form and generally simplify the formula, but do not perform
    quantifier elimination -- preserve those variables that are not
    equal to something else. *)
val simplify :
  Defs.quant_ops ->
  ?keepvs:Defs.VarSet.t -> ?localvs:Defs.VarSet.t -> ?guard:NumDefs.formula ->
  Defs.VarSet.t -> NumDefs.formula -> 
  Defs.var_name list * NumDefs.formula

(** Simplify the local constraints under their guard. In the initial
    supplier generalization, [allow_weakening] also admits consequences of
    the supplied formula. Extrema are checked before accepting a change. *)
val prune_redundant :
  Defs.quant_ops -> ?allow_weakening:bool -> ?localvs:Defs.VarSet.t ->
  ?guard:NumDefs.formula ->
  initstep:bool ->
  NumDefs.formula -> NumDefs.formula

(** Widen aligned postconditions by retaining old atoms implied by the
    new summary. Optional suppliers can also prove an atom over the shared
    interface when every projected branch entails it. An empty list
    disables this branch check. With [recover_caps], a new bound on that
    interface can tighten one arm of a retained bound by a constant. *)
val converge :
  Defs.quant_ops -> ?recover_caps:bool -> ?localvs:Defs.VarSet.t -> ?guard:NumDefs.formula ->
  ?suppliers:(Defs.VarSet.t * NumDefs.formula list) ->
  initstep:bool ->
  NumDefs.formula -> NumDefs.formula -> NumDefs.formula

type state
val empty_state : state
val formula_of_state : state -> NumDefs.formula
val num_to_formula : NumDefs.formula -> Terms.formula
val pr_state : Format.formatter -> state -> unit
(** Raised by a check given [max_rows] once its projection steps have
    derived more than that many rows, counting every pair of opposite bounds
    they combine. The count covers the check's case split on extrema. It is
    not a verdict: the formula may be satisfiable or not. A check without
    [max_rows] never raises it. *)
exception Projection_limit
(** With [round_int], use integrality to tighten all-integer bounds.
    Inference enables it here to refute original guard premises. A
    surviving state can still have no sorted witness. *)
val satisfiable :
  ?max_rows:int -> ?round_int:bool -> ?state:state -> NumDefs.formula -> (exn, state) Aux.choice
val satisfiable_exn :
  ?max_rows:int -> ?round_int:bool -> ?state:state -> NumDefs.formula -> state
(* States computed by [satisfiable] should be used, to match the variable
   ordering. *)
val implies_cnj : ?max_rows:int -> ?round_int:bool -> state -> NumDefs.formula -> bool
(** Existential projection over rational indices. The result is a disjunction
    of conjunctions. Atoms independent of [vars] retain their original form.
    With [round_int], the result can be tighter and still contains the
    projection over sorted valuations.
    With [charge_cases], extremum branches count against [max_rows]. *)
val project_exists :
  ?max_rows:int -> ?round_int:bool -> ?charge_cases:bool ->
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
    nonempty projection. No variable in [vars] may occur in the admission. *)
val project_single_cell :
  ?max_rows:int -> vars:Defs.VarSet.t -> admission:NumDefs.formula ->
  NumDefs.formula -> NumDefs.formula option
type cycle_domain = Outside_directions | Empty_cycle | Cycle_guard of NumDefs.formula

(** A recursive data value with affine field indices. Project a common
    inductive bound for each live guard direction when its pullbacks fit. *)
val affine_cycle_guard : params:Defs.var_name list -> guard:NumDefs.formula ->
  fields:NumDefs.term list list -> Defs.loc -> cycle_domain

(** Infer the greatest public domain when a finite frontier of necessary word guards closes. *)
val word_cycle_guard : params:Defs.var_name list -> guard:NumDefs.formula ->
  fields:NumDefs.term list list -> Defs.loc -> cycle_domain

(** Replay a direct constructor against the cells of a proposed recursive scheme. *)
val replay_cycle : params:Defs.var_name list -> guard:NumDefs.formula -> fields:NumDefs.term list list ->
  NumDefs.formula -> Defs.loc -> bool
(** Check a numeric value alias after identifying the requested public tuple. *)
val cycle_alias : premise:NumDefs.formula -> hidden:Defs.VarSet.t -> NumDefs.formula -> Defs.loc -> bool
(** A definition of a hidden index: a linear term, or the absolute value
    of one. *)
type opening_def = Opening_eq of NumDefs.term | Opening_abs of NumDefs.term
(** The tight opening of the [hidden] indices of a formula under [premise],
    in dependency order, when it satisfies every row on the whole premise.
    Validation settles signs entailed by the premise and caps the number of
    feasible sign cells explored. When [lp_count] is given, each rational LP
    solved increments it. *)
val instance_opening : ?lp_count:int ref -> premise:NumDefs.formula -> hidden:Defs.VarSet.t ->
  NumDefs.formula -> Defs.loc -> (Defs.var_name * opening_def) list option
(** If a cyclic scheme's domain is a quadratic or planar fold certified for
    [(params, guard, fields)], return the tight-opening definitions of its
    hidden indices in dependency order. *)
val cycle_fold_opening : params:Defs.var_name list -> guard:NumDefs.formula ->
  fields:NumDefs.term list list -> NumDefs.formula -> Defs.loc ->
  (Defs.var_name * opening_def) list option
(** Enlarge a certified cone by exact field preimages until it covers the caller domains. *)
val caller_cycle_guard : params:Defs.var_name list -> guard:NumDefs.formula -> fields:NumDefs.term list list ->
  demands:NumDefs.formula list -> Defs.loc -> NumDefs.formula option
(** Recognize a folded scheme that a plain alias can reuse verbatim. *)
val is_folded_domain : params:Defs.var_name list -> NumDefs.formula -> Defs.loc -> bool
(** Greatest polyhedral domain for a recovered finite planar group or an infinite group at fixed slack. *)
val exact_planar_cycle_guard : params:Defs.var_name list -> guard:NumDefs.formula ->
  fields:NumDefs.term list list -> Defs.loc -> NumDefs.formula option
(** Construct a private folded domain for an expanding planar norm or a quadratic guard orbit. *)
val folded_caller_guard : params:Defs.var_name list -> guard:NumDefs.formula -> fields:NumDefs.term list list ->
  demands:NumDefs.formula list -> Defs.loc -> NumDefs.formula option
(** Private component bounds and field obligations for a checked spectral scheme. *)
val spectral_cycle_guard : params:Defs.var_name list -> guard:NumDefs.formula ->
  fields:NumDefs.term list list -> Defs.loc -> (NumDefs.formula * NumDefs.formula) option
val join_cycle_guards : params:Defs.var_name list -> fields:NumDefs.term list list -> old:NumDefs.formula ->
  guard:NumDefs.formula -> bounds:NumDefs.formula -> future:NumDefs.formula ->
  Defs.loc -> NumDefs.formula option

(** Feasibility of a numeric premise and a finite conjunction of
    admission => postcondition clauses. Use fresh private witnesses for each
    distinct opening. Cells licensing the same opening may share its postcondition. *)
val conditional_satisfiable :
  ?max_rows:int -> NumDefs.formula -> (NumDefs.formula * NumDefs.formula) list -> bool
type common_result =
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

type quant_block =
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
(** Incremental check whether |= Q.A. Raises [Contradiction]. *)
val holds :
  Defs.quant_ops -> Defs.VarSet.t ->
  state -> NumDefs.formula -> state
(** Incremental check whether |= Q.A. Collects implied formulas that
    would not hold if the given parameters were universally quantified.
    Raises [Contradiction]. *)
val abductive_holds :
  Defs.quant_ops -> bvs:Defs.VarSet.t ->
  state -> NumDefs.formula -> state * NumDefs.formula
val negation_elim :
  Defs.quant_ops -> bvs:Defs.VarSet.t ->
  verif_cns:state list ->
  (NumDefs.formula * Defs.loc) list ->
  NumDefs.formula
val separate_subst :
  Defs.quant_ops -> ?no_csts:bool -> ?keep:Defs.VarSet.t ->
  ?bvs:Defs.VarSet.t -> apply:bool -> NumDefs.formula ->
  Terms.subst * NumDefs.term Defs.VarMap.t * NumDefs.formula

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
