(* Each fixture case is constructed by [InvarGenTTest] and listed by
   [CheckProgramFlags]. Put corpus-affecting options here alongside the
   program name. The suite supplies descriptions and callbacks.

   A program whose row in [bench/programs.tsv] says [-auto] lists here the
   settings that win, from [bench/auto_settings.tsv], so its case runs one
   search. The FFT controls list them too: a refuted answer makes [-auto] try
   other settings, which would hide the refutation an exact control expects. *)

type fixture = {
  program : string;
  case_name : string;
  todo_reason : string option;
  test_annot : bool;
  full_annot : bool;
  drop_assert_false : bool option;
  richer_answers : bool option;
  more_general_num : bool option;
  prefer_guess : bool option;
  ty_abd_timeout : int option;
  prefer_bound_to_local : bool option;
  prefer_bound_to_outer : bool option;
  only_off_by_1 : bool option;
  same_with_assertions : bool option;
  reward_constrn : int option;
  abd_rotations : int option;
  num_abd_timeout : int option;
  num_abd_fail_timeout : int option;
  nodeadcode : bool option;
  iterations_timeout : int option;
}

let fixture ?case_name ?todo_reason ?(test_annot=false) ?(full_annot=test_annot)
    ?drop_assert_false ?richer_answers ?more_general_num ?prefer_guess
    ?ty_abd_timeout ?prefer_bound_to_local ?prefer_bound_to_outer ?only_off_by_1
    ?same_with_assertions ?reward_constrn ?abd_rotations ?num_abd_timeout
    ?num_abd_fail_timeout ?nodeadcode ?iterations_timeout program =
  {program; case_name = Option.value ~default:program case_name; todo_reason;
   test_annot; full_annot; drop_assert_false; richer_answers; more_general_num;
   prefer_guess; ty_abd_timeout; prefer_bound_to_local; prefer_bound_to_outer;
   only_off_by_1; same_with_assertions; reward_constrn; abd_rotations;
   num_abd_timeout; num_abd_fail_timeout; nodeadcode; iterations_timeout}

(** Fixture targets that the checker of #16 refutes, each with the filed
    issue recording the finding. Their outputs are compared with the
    targets as for any other fixture, and each must stay rejected, so that
    fixing the finding also updates this list.

    Most fixtures fail only on definite verdicts. When the solver runs out of
    its limit on an obligation, the tool rejects the program, but how far
    the solver gets depends on the machine and its load, so here the
    undecided obligation is reported and the fixture passes (#39). This
    holds for a listed fixture outside [must_decide]. A listed fixture
    that the checker accepts still fails. *)
let expected_rejections : (string * string) list = [
  (* An exact divisor needs an integral witness at every call. These
     exact-division controls pass arguments that can be odd. *)
  "liquid_bsearch_simpler_exact", "#147";
  "liquid_bsearch_exact", "#147";
  "liquid_bsearch_harder_exact", "#147";
  "liquid_bsearch2_simpler_exact", "#147";
  "liquid_bsearch2_exact", "#147";
  "liquid_bsearch2_harder1_exact", "#147";
  "liquid_bsearch2_harder2_exact", "#147";
  "liquid_bsearch2_harder3_exact", "#147";
  "liquid_bsearch2_harder4_exact", "#147";
  "liquid_fft_simpler_exact", "#147";
  "liquid_fft_exact", "#147";
  "liquid_fft_tests_exact", "#147";
  "liquid_fft_full_exact", "#147";
  "liquid_fft_full_asserted_exact", "#147";
]

(** These quantified fixtures require a definite verdict. The checker uses
    the solver's resource limit alone so runner load cannot change that
    verdict. *)
let must_decide = [
  "affine_quarters";
  "moving_interval_guard"; "moving_native_menu"; "matrix_flatten"; "lattice_guard";
  "punctured_two_keys"; "switched_result_band"; "private_result_key";
  "tied_result_keys"; "scaled_result_key"; "opposite_result_bands";
  "interior_result_key"; "guarded_client_key"; "fractional_guard_result";
  "avl_tree_merge3_annotated"; "binary_plus_harder_annotated";
  "non_pointwise_fd_comp_harder_annotated";
  "liquid_bsearch2_harder4"; "liquid_bsearch2_harder4_exact";
  "liquid_bsearch2_harder4_annotated";
  "liquid_simplex_step_3_annotated"; "liquid_simplex_step_4_annotated";
  "liquid_gauss_rowMax_annotated"; "liquid_gauss_harder_annotated";
  "liquid_bsearch2_harder4_annotated_inplace"; "liquid_simplex_step_4_annotated_inplace";
  "liquid_gauss_harder_annotated_inplace";
  "separate_subst_min_int";
  "disjelim_min_int_rhs";
  "disjelim_min_int_monomial";
]

let fixtures = [
  fixture ~test_annot:true ~nodeadcode:false "only_guarded_arm";
  fixture "joint_affine_abduction";
  fixture "broader_guard";
  fixture "constructor_value_view";
  fixture ~full_annot:true "constructor_value_bounds";
  fixture ~full_annot:true "affine_cyclic_values";
  fixture ~full_annot:true "spectral_cyclic_value";
  fixture ~full_annot:true "fixed_orbit";
  fixture ~full_annot:true "caller_cyclic_value";
  fixture ~full_annot:true "folded_cyclic_value";
  fixture ~full_annot:true "inferred_folded_cycle";
  fixture ~full_annot:true "weighted_prefix_cycle";
  fixture ~full_annot:true "word_guard_cycle";
  fixture ~full_annot:true "folded_quadratic_cycle";
  fixture "local_let_assert_false";
  fixture ~case_name:"local_let_assert_false_annotated" ~full_annot:true "local_let_assert_false";
  fixture "occurs_check_refutation";
  fixture ~case_name:"occurs_check_refutation_annotated" ~full_annot:true "occurs_check_refutation";
  fixture ~full_annot:true "compare_term_indices";
  fixture "choice_arms";
  fixture "equal_triple";
  fixture "separating_pair";
  fixture "extremum_split_live";
  fixture "kept_discarded_retry";
  fixture "symbolic_floor_hint";
  fixture "exported_min_precondition";
  fixture "written_precondition";
  fixture "written_precondition_linear";
  fixture "pattern_written_precondition";
  fixture ~nodeadcode:false "separate_precondition";
  fixture "exported_max_precondition";
  fixture ~iterations_timeout:24 "capped_pair";
  fixture "simple_eval";
  fixture "eval";
  fixture "simple_when";
  fixture "equal1_wrong";
  fixture "equal_test";
  fixture "equal_assert";
  fixture "capped_climb";
  fixture "moving_cap_interval";
  fixture "unit_floor_shift";
  fixture "moving_floor_calls";
  fixture "moving_floor_rising_test";
  fixture "reflected_floor";
  fixture "skew_floor";
  fixture "tagged_floor";
  fixture "signed_tag";
  fixture "redundant_supplier";
  fixture "tighter_supplier";
  fixture "crossing_caps";
  fixture "impossible_maximum";
  fixture "unreachable_payload";
  fixture ~nodeadcode:false "opaque_guard";
  fixture "guard_contract";
  fixture ~nodeadcode:false "guard_kills_sibling_arm";
  fixture ~nodeadcode:false "guard_overflow";
  fixture ~nodeadcode:false "local_guard_helper";
  fixture "local_guard_pair";
  fixture "local_packed_guards";
  fixture ~test_annot:true "packed_closure";
  fixture "observed_tag";
  fixture "scaled_coordinate";
  fixture "translated_coordinate";
  fixture "interior_interval";
  fixture "guarded_interval_bands";
  fixture "state_dependent_interval";
  fixture "public_interval_bound";
  fixture "four_state_interval";
  fixture "variable_width_interval";
  fixture "moving_interval_guard";
  fixture "punctured_two_keys";
  fixture "switched_result_band";
  fixture "private_result_key";
  fixture "tied_result_keys";
  fixture "fractional_guard_result";
  fixture "shared_result_allowance";
  fixture "shared_result_allowance_2";
  fixture "affine_quarters";
  fixture "moving_native_menu";
  fixture "joint_native_guard";
  fixture "oblique_guard";
  fixture "coherent_negative_guards";
  fixture "lattice_guard";
  fixture "limit_result_keys";
  fixture "scaled_result_key";
  fixture "opposite_result_bands";
  fixture "interior_result_key";
  fixture "guarded_client_key";
  fixture "observed_coordinate";
  fixture "state_coordinate";
  fixture "guarded_payload";
  fixture "ordered_calls";
  fixture "function_alias";
  fixture "callback_input";
  fixture "written_callback";
  fixture "marked_calls";
  fixture "packed_payload";
  fixture "affine_tag";
  fixture "crossing_caps_annotated";
  fixture "double_rate_supplier";
  fixture "moving_floor";
  fixture "split_shifted_climb";
  fixture "shifted_capped_climb";
  fixture "max_capped_climb";
  fixture "binary_plus";
  fixture
    ~todo_reason:"#207: no limit (cost only); unannotated passes via fixed_for_retry (see bench/results/results.csv) and is skipped for CI time; binary_plus_harder_annotated checks with the written type"
    "binary_plus_harder";
  fixture "binary_plus_harder_annotated";
  fixture "flatten_pairs";
  fixture "flatten_pairs_invariant";
  fixture "flatten_quadrs";
  fixture ~ty_abd_timeout:3000 ~abd_rotations:4 "flatten_septs";
  fixture "equational_reas";
  fixture "filter";
  fixture "filter_map";
  fixture "binary_upper_bound";
  fixture "ex_config_pc";
  fixture "mutual_simple_recursion_eval";
  fixture "binomial_heap_nonrec";
  fixture "mutual_recursion_eval";
  fixture "toplevel_pattern_hidden";
  fixture ~case_name:"simple_eval_annotated" ~test_annot:true "simple_eval";
  fixture ~case_name:"eval_annotated" ~test_annot:true "eval";
  fixture ~case_name:"equational_reas_annotated" ~test_annot:true "equational_reas";
  fixture ~test_annot:true "mutual_recursion_eval_docs";
  fixture ~test_annot:true "concat_strings";
  fixture "list_head";
  fixture
    ~todo_reason:"beyond current negation handling for term constraints"
    "pointwise_head";
  fixture "pointwise_refine";
  fixture "pointwise_rbtree_rotate";
  fixture "pointwise_zip2_simpler1";
  fixture "pointwise_zip2_simpler2";
  fixture "pointwise_zip2_simpler3";
  fixture "pointwise_zip2_simpler4";
  fixture "pointwise_zip2";
  fixture "pointwise_avl_rotl";
  fixture "pointwise_avl_ins";
  fixture "pointwise_extract0";
  fixture "pointwise_extract1";
  fixture "pointwise_extract2";
  fixture "pointwise_extract";
  fixture "pointwise_run_state";
  fixture "non_outsidein_rx";
  fixture "non_pointwise_split";
  fixture "non_pointwise_avl_small_rec";
  fixture "non_pointwise_avl_small";
  fixture "non_pointwise_avl";
  fixture "avl_delmin_simpler";
  fixture "non_pointwise_avl_delmin_modified";
  fixture "non_pointwise_avl_delmin";
  fixture "non_pointwise_avl_delmin2";
  fixture "non_pointwise_fd_comp";
  fixture "non_pointwise_fd_comp2";
  fixture
    ~todo_reason:"#207 (search): unannotated specializes c = b without expanding fd2; non_pointwise_fd_comp_harder_annotated checks with the written type"
    "non_pointwise_fd_comp_harder";
  fixture "non_pointwise_fd_comp_harder_annotated";
  fixture ~prefer_guess:true "non_pointwise_zip1_simpler";
  fixture ~prefer_guess:true "non_pointwise_zip1_simpler2";
  fixture ~prefer_guess:true "non_pointwise_zip1_modified";
  fixture "non_pointwise_zip1";
  fixture ~prefer_guess:true "non_pointwise_leq";
  fixture "non_pointwise_run_state";
  fixture "non_pointwise_run_state2";
  fixture "avl_tree";
  fixture "avl_tree_invariant";
  fixture "avl_tree_merge3_annotated";
  (* Regression fixtures of [SearchSolveTest], kept out of the evaluated
     corpus. They are listed so that a parity run covers them: a search change
     has stopped both from converging while every other example agreed. *)
  fixture "avl_tree--rotr-simple";
  fixture "avl_tree--rotl-simple";
  fixture "binomial_heap";
  fixture "binomial_heap_merge";
  fixture "binomial_heap_merge_unannotated";
  fixture "liquid_dotprod_simpler";
  fixture "liquid_dotprod";
  fixture "liquid_bcopy_simpler";
  fixture "liquid_bcopy";
  fixture "liquid_bsearch_simpler";
  fixture "liquid_bsearch_simpler_exact";
  fixture "liquid_bsearch";
  fixture "liquid_bsearch_exact";
  fixture "liquid_bsearch_harder";
  fixture "liquid_bsearch_harder_exact";
  fixture "liquid_bsearch2_simpler";
  fixture "liquid_bsearch2_simpler_exact";
  fixture "liquid_bsearch2_simpler2";
  fixture "liquid_bsearch2";
  fixture "liquid_bsearch2_exact";
  fixture "liquid_bsearch2_harder1";
  fixture "liquid_bsearch2_harder1_exact";
  fixture "liquid_bsearch2_harder2";
  fixture "liquid_bsearch2_harder2_exact";
  fixture ~test_annot:true "liquid_bsearch2_harder3";
  fixture ~test_annot:true "liquid_bsearch2_harder3_exact";
  fixture "liquid_bsearch2_harder4";
  fixture "liquid_bsearch2_harder4_exact";
  fixture "liquid_bsearch2_harder4_annotated";
  fixture "liquid_bsearch2_harder4_annotated_inplace";
  fixture "liquid_queen_simpler";
  fixture "liquid_queen";
  fixture "liquid_isort_simpler1";
  fixture "liquid_isort_simpler2";
  fixture "liquid_isort_simpler3";
  fixture "liquid_isort_simpler";
  fixture "liquid_isort";
  fixture "liquid_isort_harder";
  fixture "liquid_vecswap_simpler";
  fixture "liquid_vecswap";
  fixture "liquid_isort_full";
  fixture "liquid_tower_showposts";
  fixture "liquid_tower_simpler";
  fixture "liquid_tower_asserted";
  fixture "liquid_tower";
  fixture ~prefer_bound_to_local:true ~only_off_by_1:true "liquid_tower_harder";
  fixture "liquid_matmult";
  fixture "liquid_heapsort_heapify_simpler";
  fixture "liquid_heapsort_heapify_simpler2";
  fixture "liquid_heapsort_heapify_simpler3";
  fixture "liquid_heapsort_heapify";
  fixture "liquid_heapsort_heapsort_simpler";
  fixture "liquid_heapsort_heapsort";
  fixture "liquid_heapsort";
  fixture "liquid_heapsort_exact";
  fixture "liquid_simplex_step_2";
  fixture "liquid_simplex_step_2a";
  fixture
    ~todo_reason:"#207 (search): unannotated drops enter_var postcondition to ∃n. Integer n; suggested .gadti.target precondition is too weak for the base return (checking it strengthens it), while liquid_simplex_step_3_annotated checks step 4's enter_var contract as written"
    "liquid_simplex_step_3";
  fixture "liquid_simplex_step_3_annotated";
  fixture ~prefer_bound_to_local:true ~only_off_by_1:true "liquid_simplex_step_3a";
  fixture
    ~todo_reason:"#207, #249, #339 (search): unannotated does not converge within the iteration budget across pass 8 retries; with typed depart_var and init_ratio, liquid_simplex_step_4_annotated (hoisted) and liquid_simplex_step_4_annotated_inplace (local) check while the same hoisted unannotated program fails"
    "liquid_simplex_step_4";
  fixture "liquid_simplex_step_4_annotated";
  fixture "liquid_simplex_step_4_annotated_inplace";
  fixture "liquid_simplex_step_4a";
  fixture "liquid_simplex_step_5a";
  fixture "liquid_simplex_step_6a_1";
  fixture "liquid_simplex_step_6_2";
  fixture ~prefer_bound_to_local:true "liquid_simplex_step_6a_2";
  fixture "liquid_simplex_step_6_3";
  fixture "liquid_simplex_step_6a_3";
  fixture "liquid_simplex_step_6a";
  fixture "liquid_simplex_step_7a";
  fixture ~test_annot:true "liquid_simplex";
  fixture "liquid_simplex_harder";
  fixture "liquid_gauss_rowSwap";
  fixture "liquid_gauss_rowElim";
  fixture
    ~todo_reason:"#207 (search): unannotated drops rowMax postcondition to ∃n. Integer n even with efunction alone; liquid_gauss_rowMax_annotated adds efunction and the written type and checks"
    "liquid_gauss_rowMax";
  fixture "liquid_gauss_rowMax_annotated";
  fixture "liquid_gauss_rowMax_2";
  fixture "liquid_gauss_simpler";
  fixture "liquid_gauss_simpler_asserted";
  fixture "liquid_gauss";
  fixture "liquid_gauss2";
  fixture "liquid_gauss_asserted";
  fixture "liquid_gauss_harder_asserted";
  fixture
    ~todo_reason:"#207 (search and grammar): typing gauss alone still fails to converge without a type for the local let rec rowMax; liquid_gauss_harder_annotated hoists and types rowMax, liquid_gauss_harder_annotated_inplace types it where it is defined, and both check"
    "liquid_gauss_harder";
  fixture "liquid_gauss_harder_annotated";
  fixture "liquid_gauss_harder_annotated_inplace";
  fixture "liquid_fft_ffor";
  (* Without [-same_with_assertions], the [_exact] and [_existential_floor]
     controls of [liquid_fft_simpler] and [liquid_fft_full_asserted] spend
     the 8,192-row budget in [abd_branches.validate] (#752). Each exact
     control then fails inference, and each existential one did not finish
     in 600 s. *)
  fixture ~same_with_assertions:true "liquid_fft_simpler";
  fixture ~same_with_assertions:true "liquid_fft_simpler_existential_floor";
  fixture ~same_with_assertions:true "liquid_fft_simpler_exact";
  fixture "liquid_fft";
  fixture "liquid_fft_existential_floor";
  fixture "liquid_fft_exact";
  fixture "liquid_fft_tests";
  fixture "liquid_fft_tests_existential_floor";
  fixture "liquid_fft_tests_exact";
  fixture "liquid_fft_full";
  fixture "liquid_fft_full_existential_floor";
  fixture "liquid_fft_full_exact";
  (* These controls need the flag as well; see [liquid_fft_simpler]. *)
  fixture ~same_with_assertions:true "liquid_fft_full_asserted";
  fixture ~same_with_assertions:true "liquid_fft_full_asserted_existential_floor";
  fixture ~same_with_assertions:true "liquid_fft_full_asserted_exact";
  fixture ~test_annot:true ~drop_assert_false:false "issue2";
  fixture ~test_annot:true "compact_array";
  fixture "eval_alt_syntax";
  fixture "matrix_flatten";
  fixture "transitive_cl_bounds";
  fixture "transitive_cl_tighter";
  fixture "separate_subst_min_int";
  fixture "disjelim_min_int_rhs";
  fixture "disjelim_min_int_monomial";
  fixture "order_relay";
  fixture "order_security";
  fixture "order_existential";
  fixture "order_mixed";
  fixture "lattice_effects";
  fixture "lattice_security";
  fixture "lattice_mixed";
]
