(** Permanent runtime owners for CLI search tuning parameters, solve-pass
    diagnostics, assertion-mode overrides, and lattice witness controls (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

(* Term abduction parameters *)
let term_abd_timeout = ref 700
let term_abd_fail = ref 10
let no_alien_prem = ref true
let guess_eqs_nonvar = ref true
let prefer_guess = ref false
let neg_before_abd = ref true
let num_neg_since = ref 1
let term_more_general = ref false
let richer_answers = ref false
let no_num_abduction = ref false
let revert_cst = ref true

(* Order abduction parameters *)
let order_abd_timeout = ref 1000
let order_abd_fail = ref 10

(* Disjunction elimination parameters *)
let more_existential = ref false
let drop_csts = ref true

(* Fixpoint loop parameters and solve diagnostics *)
let early_postcond_abd = ref true
let iterations_timeout = ref 11
let pure_lattice_budget_bypass = ref true
let use_prior_discards = ref true
let same_with_assertions = ref false
let neg_constrns = ref true
let disj_step = [|1; 1; 2; 3; 4; 8|]
let convergence_step = ref None
let last_solve_pass = ref (-1)

(* Numeric abduction and generalization parameters *)
let num_abd_rotations = ref 3
let num_abd_prune_at = ref 6
let num_abd_candidates_count = ref 100_000
let num_abd_fail_timeout_count = ref 20
let disjelim_rotations = ref 3
let strong_int_pruning = ref false
let passing_ineq_trs = ref false
let subopti_of_cst = ref `No_sides
let revert_csts = ref true
let discard_penalty = ref 2
let num_more_general = ref false
let affine_penalty = ref 3
let reward_constrn = ref 2
let complexity_penalty = ref 2.5
let nonparam_vars_penalty = ref 6
let prefer_bound_to_local = ref false
let prefer_bound_to_outer = ref false
let only_off_by_1 = ref false
let concl_abd_penalty = ref 4
let complexity_scale = ref (`LinThres (2.0, 2.0))
let max_opti_postcond = ref 5
let max_subopti_postcond = ref 5

let with_assertion_settings ~uses_pos_assertions run =
  if not uses_pos_assertions || !same_with_assertions then run () else
  let reward = !reward_constrn and prefer = !prefer_bound_to_local in
  let restore () =
    reward_constrn := reward;
    prefer_bound_to_local := prefer in
  reward_constrn := -1;
  prefer_bound_to_local := true;
  Fun.protect ~finally:restore run

(* Lattice witness controls *)
let witness_pool_limit = ref LatticeLogic.default_witness_pool_limit
let witness_search_steps = ref LatticeLogic.default_witness_search_steps
let last_witness_pool_size = ref 0

let find_lattice_witness ?(poset = LatticeDefs.current_lattice ())
    ~premise ~scope ~hidden req =
  LatticeLogic.find_witness
    ~pool_limit:!witness_pool_limit
    ~search_steps:!witness_search_steps
    ~on_pool_size:(fun n -> last_witness_pool_size := n)
    poset ~premise ~scope ~hidden req
