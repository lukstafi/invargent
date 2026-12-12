(** Permanent runtime owners for CLI search tuning parameters, solve-pass
    diagnostics, assertion-mode overrides, and lattice witness controls (#349).

    Legacy modules ([NumS], [OrderS], [LatticeS], [Abduction], [DisjElim],
    [Invariants]) alias these exact reference cells during coexistence so both
    searches, shadow comparison, and existing tests observe one shared state.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

(** {2 Term abduction parameters} *)

val term_abd_timeout : int ref
val term_abd_fail : int ref
val no_alien_prem : bool ref
val guess_eqs_nonvar : bool ref
val prefer_guess : bool ref
val neg_before_abd : bool ref
val num_neg_since : int ref
val term_more_general : bool ref
val richer_answers : bool ref
val no_num_abduction : bool ref
val revert_cst : bool ref

(** {2 Order abduction parameters} *)

val order_abd_timeout : int ref
val order_abd_fail : int ref

(** {2 Disjunction elimination parameters} *)

val more_existential : bool ref
val drop_csts : bool ref

(** {2 Fixpoint loop parameters and solve diagnostics} *)

val early_postcond_abd : bool ref
val iterations_timeout : int ref
val pure_lattice_budget_bypass : bool ref
val use_prior_discards : bool ref
val same_with_assertions : bool ref
val neg_constrns : bool ref
val disj_step : int array
val last_solve_pass : int ref

(** {2 Numeric abduction and generalization parameters} *)

val num_abd_rotations : int ref
val num_abd_prune_at : int ref
val num_abd_candidates_count : int ref
val num_abd_fail_timeout_count : int ref
val disjelim_rotations : int ref
val strong_int_pruning : bool ref
val passing_ineq_trs : bool ref
val subopti_of_cst : [`No_sides | `Left_side | `Both_sides] ref
val revert_csts : bool ref
val discard_penalty : int ref
val num_more_general : bool ref
val affine_penalty : int ref
val reward_constrn : int ref
val complexity_penalty : float ref
val nonparam_vars_penalty : int ref
val prefer_bound_to_local : bool ref
val prefer_bound_to_outer : bool ref
val only_off_by_1 : bool ref
val concl_abd_penalty : int ref
val complexity_scale : [`LinThres of float * float | `Pow of float] ref
val max_opti_postcond : int ref
val max_subopti_postcond : int ref

(** Temporarily adjust {!reward_constrn} and {!prefer_bound_to_local} when a
    definition carries positive assertions and {!same_with_assertions} is
    false, always restoring them on return or exception. *)
val with_assertion_settings : uses_pos_assertions:bool -> (unit -> 'a) -> 'a

(** {2 Lattice witness controls} *)

val witness_pool_limit : int ref
val witness_search_steps : int ref
val last_witness_pool_size : int ref

(** Configured wrapper around {!LatticeLogic.find_witness} that honors
    {!witness_pool_limit} and {!witness_search_steps}, updates
    {!last_witness_pool_size} (including resetting it to [0] on early return),
    and defaults [poset] to {!LatticeDefs.current_lattice}. *)
val find_lattice_witness :
  ?poset:LatticeDefs.poset ->
  premise:LatticeDefs.formula ->
  scope:Defs.VarSet.t ->
  hidden:Defs.var_name list ->
  LatticeDefs.formula ->
  (Defs.var_name * LatticeDefs.term) list option
