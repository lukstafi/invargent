(** Explicit runtime environment and per-invocation context for the native
    numeric sort ({!NumSort}, #349).

    Replaces the top-level mutable settings, dynamically scoped budgets,
    strategy switches, and trace sinks of the legacy numeric solver with
    plain immutable records and per-call state.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** Live numeric tuning knobs reachable from CLI options, tests, or
    [SearchConfig.with_assertion_settings]. Unexported, unmutated internal
    constants stay fixed inside their using modules. *)
type knobs = {
  abd_rotations : int;
  abd_prune_at : int;
  abd_timeout_count : int;
  abd_candidates_count : int;
  search_max_rows : int;
  abd_fail_timeout_count : int;
  disjelim_rotations : int;
  strong_int_pruning : bool;
  subopti_of_cst : [`No_sides | `Left_side | `Both_sides];
  revert_csts : bool;
  discard_penalty : int;
  more_general : bool;
  affine_penalty : int;
  reward_constrn : int;
  complexity_penalty : float;
  nonparam_vars_penalty : int;
  prefer_bound_to_local : bool;
  prefer_bound_to_outer : bool;
  only_off_by_1 : bool;
  concl_abd_penalty : int;
  complexity_scale : [`LinThres of float * float | `Pow of float];
  max_opti_postcond : int;
  max_subopti_postcond : int;
  drop_csts : bool;
  no_num_abduction : bool;
  force_nodeadcode : bool;
}

val default_knobs : knobs

(** Solver-internal strategies consulted by the numeric sort. *)
type strategy =
  | Unsplit_retry
  | Fixed_for_retry
  | Keep_discarded_retry
  | Hidden_witness_bounds
  | Recover_caller
  | Supplier_pass

(** Read-only view of an enclosing guarded-search work budget. *)
type guard_hooks = {
  spend_work : NumDefs.guard_work_kind -> int -> unit;
  separator_limit : unit -> unit;
  separator_skip : unit -> bool;
  projection_exhausted : unit -> unit;
  push_probe : strategy -> unit;
  pop_probe : unit -> unit;
}

type retry_mode = Direct | Const_global | Const_local
type split_mode = Unsplit | Split | Unsplit_fallback

(** Solver call site inside [NumAbdBranches.abd_branches.validate] (R4, #349). *)
type validate_query_kind = Validate_prem | Validate_concl | Validate_live

(** Input of an observed solver call: it adds [eqn] and [ineqn] to the solved
    [state] under [cmp_v]. An observer can repeat the call with another
    reducer or row limit. *)
type solve_input = {
  state : NumLogic.num_solution;
  eqn : NumLogic.w list;
  ineqn : NumLogic.w list;
  cmp_v : Defs.var_name -> Defs.var_name -> int;
}

(** Diagnostic observation of a single solver call inside
    [NumAbdBranches.abd_branches.validate]. [joined] tells that the call was
    [NumLogic.solve_joined], which adds the equations of [input.state] to
    [input.eqn] and not the reverse. *)
type validate_solve = {
  kind : validate_query_kind;
  hit : bool;
  rows : int;
  guarded : bool;
  joined : bool;
  input : solve_input;
}

(** Diagnostic observation in [NumDisjElim], made before it solves the arm
    numbered [branch] under one choice of extrema. The caller keeps only the
    solved rows over [preserved]. [allow_premise_row] is the argument it gives
    the reducer. *)
type region_solve = {
  branch : int;
  preserved : Defs.VarSet.t;
  allow_premise_row : NumLogic.w -> bool;
  input : solve_input;
}

(** Trace events emitted by the native numeric sort and translated by the
    driver outside [invargent_search]. *)
type event =
  | Abd of {
      iter_no : int;
      site : string option;
      retry : retry_mode;
      split : split_mode;
      kept_dead : bool;
      round_int : bool;
      retry_budget : (int * int) option;
    }
  | Limit of { check : string; used : int; limit : int }
  | Retry of { kind : string; used : int; limit : int; exhausted : bool }
  | Neg of {
      iter_no : int;
      site : string option;
      stage : string;
      live : int;
      dead : int;
      kept : NumDefs.formula;
      dropped : NumDefs.formula;
    }
  | Proved of { iter_no : int; site : string option; goals : NumDefs.formula }
  | Witness_order of { source : string; displaced : string }

(** Polymorphic runner for suppressing trace output during diagnostic probes. *)
type quietly = { quietly : 'a. (unit -> 'a) -> 'a }

(** Environment injected into {!NumSort.Make}. *)
type t = {
  knobs : knobs;
  fits : NumDefs.fits;
  guard : guard_hooks option;
  strategy_enabled : strategy -> bool;
  strategy_on : strategy -> bool;
  strategy_mark : strategy -> unit;
  traced : unit -> bool;
  on_event : event -> unit;
  count_charge : int -> unit;
    (** Told of each charge that {!counted_row_charge} accepts. *)
  on_validate : (validate_solve -> unit) option;
  on_region : (region_solve -> unit) option;
  reducer_stats : NumLinear.lp_reduce_stats option;
    (** Where the pending-row reducers add up their counts, if anywhere. *)
  quietly : quietly;
}

val default_env : t

(** Mark [s] as reached and return whether it is enabled, matching [Strategy.on]. *)
val strategy_on : t -> strategy -> bool

(** Mark [s] as reached, matching [Strategy.mark]. *)
val strategy_mark : t -> strategy -> unit

(** Consult a fit mode, recording {!NumDefs.Possible} when in [Observe] mode. *)
val use_fit : NumDefs.search_mode -> bool
val use_affine_fit : t -> bool
val use_joint_fit : t -> bool
val use_guard_fit : t -> bool

(** Row charge bounded by the given limit, which also tells [env.count_charge]
    of each charge. *)
val counted_row_charge : ?on_limit:(int -> unit) -> t -> int -> int -> unit

(** Row charge bounded by [env.knobs.search_max_rows] emitting {!Limit} on
    exhaustion, without debiting an enclosing guard budget. *)
val traced_row_charge : t -> string -> int -> unit

(** Charge [rows] and debit the active guard budget under [kind] (default
    [Guard_other_rows]). *)
val charge_guard_rows :
  t -> ?kind:NumDefs.guard_work_kind -> (int -> unit) -> int -> unit

(** {!traced_row_charge} debited to [Guard_other_rows]. *)
val search_row_charge : t -> string -> int -> unit

(** {!traced_row_charge} debited to [Guard_validate]. *)
val validate_row_charge : t -> string -> int -> unit

(** Raise [Terms.NoAnswer] for a numeric case-split row-limit refusal at [loc]. *)
val raise_case_split_limit : Defs.loc -> 'a

(** Extremum case expansion bounded by [env.knobs.search_max_rows], raising
    [Terms.NoAnswer] with {!NumLogic.case_split_limit_msg} on row-limit
    exhaustion ({!NumDefs.Rows}) and letting other {!NumLogic.Projection_limit}
    causes propagate unchanged. *)
val case_split :
  t -> string ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  intro_cho_ineq:bool ->
  NumLogic.optis -> NumLogic.suboptis -> NumLogic.w_atom list list

(** Implication check bounded by {!search_row_charge}. *)
val search_implies :
  t -> ?round_int:bool -> string ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  cmp_w:(NumLogic.w -> NumLogic.w -> int) ->
  (Defs.var_name -> bool) ->
  NumLogic.w_subst -> NumLogic.ineqs -> NumLogic.optis -> NumLogic.suboptis ->
  NumLogic.w list -> NumLogic.w list -> NumLogic.optis -> NumLogic.suboptis ->
  bool

(** Record [s] as an active applicability probe on the guard budget while
    running [f]. *)
val with_guard_probe : t -> strategy -> (unit -> 'a) -> 'a

(** Per-invocation retry candidate pool. *)
type retry_pool = { limit : int; mutable remaining : int }

exception Retry_exhausted
exception Candidates_exhausted

(** Per-invocation numeric diagnostic flags (R7). *)
type flags = {
  mutable deadcode : bool;
  mutable num_timeout : bool;
  mutable num_candidates : bool;
  mutable num_fail : bool;
}

(** Per-invocation context for numeric abduction. *)
type ctx = {
  env : t;
  nodeadcode : bool;
  under_contract : bool;  (** {!Sort.abd_call} *)
  flags : flags;
  mutable retry : retry_pool option;
}

(** Immutable snapshot of {!type-flags} for retry boundaries. *)
type saved_flags = {
  deadcode : bool;
  num_timeout : bool;
  num_candidates : bool;
  num_fail : bool;
}

val new_ctx : ?under_contract:bool -> nodeadcode:bool -> t -> ctx
val clear_abd_flags : ctx -> unit
val save_flags : ctx -> saved_flags
val restore_flags : ctx -> saved_flags -> unit
val restore_abd_flags : ctx -> saved_flags -> unit
val hit_abd_budget : ctx -> bool
val solver_flags_of_ctx : ctx -> Defs.solver_flags
val retry_pool_usage : ctx -> (int * int) option
val spend_retry_fuel : ctx -> unit

(** Run [f] within a retry pool; shares an already-active pool without
    replenishing it. *)
val with_retry_pool :
  ctx -> kind:string -> ?check:string -> ?limit:int -> (unit -> 'a) -> 'a option

(** Default-limit wrapper over {!with_retry_pool} using
    [min abd_timeout_count abd_candidates_count]. *)
val with_retry_budget :
  ctx -> ?check:string -> ?limit:int -> (unit -> 'a) -> 'a option
