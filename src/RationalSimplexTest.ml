(** Tests and separator-projection comparison for {!RationalSimplex} (#953, #29).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

open OUnit
open Defs
open Num
open NumDefs
open NumLogic
open Invargent_search

let numeric_formula s =
  SearchWiring.Native_num_sort.sort_formula
    (Parser.formula Lexer.token (Lexing.from_string s))

let cycle_rows_of s = NumLinear.Linear.cycle_rows (numeric_formula s)

let single_leq_of s =
  match cycle_rows_of s with
  | [r] -> r
  | _ -> assert_failure ("expected single inequality row: " ^ s)

let assert_satisfies msg pt rows =
  List.iter (fun r ->
      let v = RationalSimplex.eval_w pt r in
      assert_bool
        (Printf.sprintf "%s: point violated row (eval = %s > 0)"
           msg (string_of_num v))
        (v <=/ !/0))
    rows

let assert_violates msg pt row =
  let v = RationalSimplex.eval_w pt row in
  assert_bool
    (Printf.sprintf "%s: witness did not strictly violate row (eval = %s <= 0)"
       msg (string_of_num v))
    (v >/ !/0)

(* ---- Separator-projection capture from live fixtures without modifying search ---- *)

type captured_proj = {
  proj_index : int;
  private_vars : VarSet.t;
  public_vars : VarSet.t;
  dependent : NumDefs.formula;
}

exception Found_stop of captured_proj

(* Mirrors NumLogic.affine_validity's Farkas-dual construction so the test can
   replay the exact [solve] call with alternative reducers. *)
let build_affine_validity_dual ~fresh loc columns constant eqs bounds =
  let add_row nonnegative (private_vars, cols, constant, signs) (vs, c, _ as w) =
    if w_has_nonlinear w then raise Not_found;
    let u = fresh () in
    let cols = List.fold_left (fun map (m, k) ->
        match m with
        | V [v] ->
          let xs, b = try VarMap.find v map with Not_found -> [], !/0 in
          VarMap.add v ((u, minus_num k) :: xs, b) map
        | _ -> raise Not_found) cols vs in
    let signs =
      if nonnegative then Leq (Cst (0, 1), Lin (1, 1, u), loc) :: signs
      else signs in
    VarSet.add u private_vars, cols, (u, minus_num c) :: constant, signs in
  let initial = VarSet.empty, columns, constant, [] in
  let private_vars, cols, constant, signs =
    List.fold_left (add_row true)
      (List.fold_left (add_row false) initial (unsubst eqs))
      (unsolve bounds) in
  let row (xs, b) =
    expand_w (norm_w ~cmp_v:compare
                (List.map (fun (v, k) -> Coord.of_var v, k) xs, b, loc)) in
  let zero = Cst (0, 1) in
  let dual =
    VarMap.fold (fun _ col facts -> Eq (row col, zero, loc) :: facts)
      cols (Leq (row (constant, !/0), zero, loc) :: signs) in
  private_vars, dual

let count_solve ?reduce_pending ?limit ~vars dependent =
  let cmp_v x y =
    match VarSet.mem x vars, VarSet.mem y vars with
    | true, false -> -1
    | false, true -> 1
    | _ -> compare x y in
  let cmp_w = order_rows cmp_v in
  let used = ref 0 in
  let refused = ref 0 in
  let charge n =
    match limit with
    | None -> used := !used + n
    | Some lim ->
      if !used + n > lim then (
        refused := n;
        raise (Projection_limit Rows))
      else used := !used + n in
  try
    let sol =
      solve ~charge ?reduce_pending ~cnj:dependent ~cmp_v ~cmp_w (fun _ -> false) in
    `Ok (!used, sol)
  with Projection_limit Rows ->
    `Limit (!used, !refused)

let project_visible ~vars (eqs, bounds, _, _) =
  let visible m _ = not (mon_has_any vars m) in
  expand_eqineqs (MonMap.filter visible eqs) (MonMap.filter visible bounds)

(* Independent SMT verification of [(exists private_vars. dependent) <=> proj]
   over Real arithmetic using the checker's solver (z3 qsat/qe portfolio). *)
let assert_smt_projection_equiv name ~private_vars ~dependent ~proj =
  let smt_conj = function
    | [] -> "true"
    | [a] -> Smt.num_atom a
    | atoms -> "(and " ^ String.concat " " (List.map Smt.num_atom atoms) ^ ")" in
  let all_vars = VarSet.union (fvs_formula dependent) (fvs_formula proj) in
  let pub_vars = VarSet.elements (VarSet.diff all_vars private_vars) in
  let priv_vars = VarSet.elements private_vars in
  let solver =
    Smt.start !Checker.solver_command ~rlimit:!Checker.rlimit
      ~timeout_ms:!Checker.timeout_ms in
  Fun.protect ~finally:(fun () -> Smt.close solver) (fun () ->
      List.iter (fun v ->
          Smt.declare solver
            (Printf.sprintf "(declare-const %s %s)" (Smt.var_sym v) (Smt.smt_sort (var_sort v))))
        pub_vars;
      let exists_dep =
        if priv_vars = [] then smt_conj dependent
        else
          let binders =
            String.concat " "
              (List.map (fun v ->
                   Printf.sprintf "(%s %s)" (Smt.var_sym v) (Smt.smt_sort (var_sort v)))
                 priv_vars) in
          Printf.sprintf "(exists (%s) %s)" binders (smt_conj dependent) in
      let proj_smt = smt_conj proj in
      let check_unsat label a b =
        Smt.push solver;
        Smt.declare solver ("(assert " ^ a ^ ")");
        Smt.declare solver ("(assert (not " ^ b ^ "))");
        let ans = Smt.check ~quantified:true solver in
        Smt.pop solver;
        match ans with
        | Smt.Unsat -> ()
        | Smt.Sat ->
          assert_failure (Printf.sprintf "%s SMT %s refuted (sat)" name label)
        | Smt.Unknown r ->
          assert_failure
            (Printf.sprintf "%s SMT %s undecided (%s)"
               name label (Smt.format_unknown_reason r)) in
      check_unsat "forward ((exists priv. dep) => proj)" exists_dep proj_smt;
      check_unsat "reverse (proj => exists priv. dep)" proj_smt exists_dep)

let capture_first_separator_stop fixture_name =
  let fixture_path = TestFixtures.example_path fixture_name ^ ".gadt" in
  let saved_file = !Defs.current_file_name in
  Fun.protect
    ~finally:(fun () -> Defs.current_file_name := saved_file)
    (fun () ->
       Terms.reset_state ();
       Infer.reset_state ();
       Defs.current_file_name := fixture_path;
       let ic = open_in fixture_path in
       let parsed =
         Fun.protect ~finally:(fun () -> close_in ic) (fun () ->
             InvarGenT.parse (Lexing.from_channel ic)) in
       let normalized = Infer.normalize_program parsed in
       let module Capture_num : Sort.S = struct
         include SearchWiring.Native_num_sort

         let abd ~settings q call ~discard ~negatives brs =
           if negatives <> [] then (
             let env = SearchWiring.num_env () in
             let verif_brs_num =
               List.filter (fun (_, chi_pos, _, _) -> chi_pos = []) brs in
             let concluded_under ?(strict = false) prem =
               Aux.concat_map
                 (fun (_, _, prem2, concl2) ->
                    if NumDefs.subformula prem2 prem &&
                       (not strict || not (NumDefs.subformula prem prem2))
                    then concl2 else [])
                 verif_brs_num in
             let live_states = Aux.map_some (fun (_, _, prem, _) ->
                 match NumLogic.satisfiable (prem @ concluded_under prem) with
                 | Aux.Right st -> Some st
                 | Aux.Left _ -> None) verif_brs_num in
             let neg_keep_vs = VarSet.union call.Sort.bvs call.Sort.rigid_params in
             let premise_bounds (g : formula Sort.negative) =
               let premise = NumDefs.formula_inter g.premise g.cell in
               let bounds =
                 List.filter (function NumDefs.Leq _ -> true | _ -> false) premise in
               if VarSet.subset (NumDefs.fvs_formula bounds) neg_keep_vs then bounds
               else
                 let enclosing = concluded_under ~strict:true g.premise in
                 let bindings = List.filter (function
                     | NumDefs.Eq _ as a ->
                       not (VarSet.subset (NumDefs.fvs_atom a) neg_keep_vs)
                     | _ -> false)
                     (premise @ NumDefs.formula_inter enclosing g.cell) in
                 try
                   let _, sb, _ =
                     NumSubst.separate_subst q ~keep:neg_keep_vs ~apply:false bindings in
                   List.map (NumDefs.nsubst_atom sb) bounds
                 with
                 | NumLogic.Projection_limit _ | Terms.Contradiction _ -> bounds
                 | Failure msg when msg = "int_of_big_int" -> bounds in
             let num_neg_cns = Aux.map_some (fun (g : formula Sort.negative) ->
                 let elimvs = VarSet.diff (NumDefs.fvs_formula g.cell) neg_keep_vs in
                 let premise = premise_bounds g in
                 let last =
                   VarSet.inter neg_keep_vs
                     (NumDefs.fvs_formula (g.premise @ premise)) in
                 let simplify last = snd (NumPrune.simplify env q ~last elimvs g.cell) in
                 try
                   let guard =
                     try simplify last with
                     | Failure msg
                       when msg = "int_of_big_int" && not (VarSet.is_empty last) ->
                       simplify VarSet.empty in
                   Some ({g with premise}, guard)
                 with Terms.Contradiction _ -> None) negatives in
             let sorted_live cnj =
               NumLogic.satisfiable_sorted ~max_rows:env.knobs.search_max_rows cnj in
             let live_neg = Aux.map_some (fun (g, guard) ->
                 match NumLogic.satisfiable guard with
                 | Aux.Right st when sorted_live g.Sort.cell ->
                   Some ({g with Sort.cell = guard}, st)
                 | _ -> None) num_neg_cns in
             let forbidden_states = List.map snd live_neg in
             let nonparam_uni v = q.uni_v v && not (VarSet.mem v call.Sort.bvs) in
             let cmp_v =
               let base_cmp = NumLogic.make_cmp q in
               fun v1 v2 ->
                 let c1 = nonparam_uni v1 and c2 = nonparam_uni v2 in
                 if c1 = c2 then base_cmp v1 v2 else if c1 then -1 else 1 in
             let cmp_w = order_rows cmp_v in
             let is_rigid_uni v =
               nonparam_uni v && VarSet.mem v call.Sort.rigid_params in
             let foreign_uni v =
               nonparam_uni v && not (VarSet.mem v call.Sort.rigid_params) in
             let rigid_anchored vs =
               not (VarSet.exists is_rigid_uni vs)
               || VarSet.exists (fun w ->
                      (VarSet.mem w call.Sort.bvs || not (q.uni_v w))
                      && VarSet.for_all (fun u ->
                             not (is_rigid_uni u)
                             || (q.cmp_v u w = Left_of && call.Sort.upward_of u w)) vs)
                    vs in
             let cand_scope_ok d =
               List.for_all (fun a ->
                   let vs = fvs_atom a in
                   not (VarSet.exists foreign_uni vs) && rigid_anchored vs) d in
             let revert cnj =
               let rev_sb, _, _, _ = solve ~cnj ~cmp_v ~cmp_w q.uni_v in
               MonMap.fold (fun m w acc ->
                   match m with
                   | V [v] when foreign_uni v -> VarMap.add v (expand_w w) acc
                   | V [v] when is_rigid_uni v
                                && not (VarSet.exists nonparam_uni (fvs_w w)) ->
                     VarMap.add v (expand_w w) acc
                   | _ -> acc) rev_sb VarMap.empty in
             let kept = VarSet.union call.Sort.bvs call.Sort.rigid_params in
             let premise_bound = function
               | Leq _ as a when VarSet.subset (fvs_atom a) kept ->
                 (try match flatten ~cmp_v a with
                    | Leq_w ((_ :: _, _, _) as w) -> expand_atom_opt false w
                    | _ -> None
                  with Projection_limit _ -> None)
               | _ -> None in
             let public = List.map (fun (Sort.{cell = cnj; premise; loc}, _) ->
                 let cnj = List.map (nsubst_atom (revert cnj)) cnj in
                 let is_guard_atom a =
                   let vs = fvs_atom a in
                   VarSet.exists foreign_uni vs || not (rigid_anchored vs) in
                 let guard_cnj, cnj = List.partition is_guard_atom cnj in
                 let atoms = NumPrune.prune_redund env ~cmp_v ~cmp_w guard_cnj cnj in
                 let missing = List.filter (fun a ->
                     cand_scope_ok [a] && not (List.exists (eq_atom a) atoms))
                     (List.filter_map premise_bound premise) in
                 atoms @ missing, loc) live_neg in
             let variables = Defs.vars_of_map (fun (cnj, _) -> fvs_formula cnj) public in
             let loc =
               List.fold_left (fun lc (g, _) -> loc_union lc g.Sort.loc) dummy_loc live_neg in
             let proj_index = ref 0 in
             let try_subset subset_vars =
               let fresh = Terms.fresh_num_var in
               let normal = VarSet.fold (fun v cols -> VarMap.add v (fresh ()) cols)
                   subset_vars VarMap.empty in
               let offset = fresh () in
               let columns = VarMap.map (fun a -> [a, !/1], !/0) normal in
               let check_states states =
                 List.iter (fun state ->
                     let collect eqs bounds =
                       incr proj_index;
                       let private_vars, dual =
                         build_affine_validity_dual ~fresh loc columns
                           [offset, !/1] eqs bounds in
                       let _, dependent = List.partition (fun atom ->
                           VarSet.is_empty (VarSet.inter private_vars (fvs_atom atom)))
                           dual in
                       (match count_solve ~limit:NumNeg.separating_guard_max_rows
                                ~vars:private_vars dependent with
                        | `Limit _ ->
                          let public_vars =
                            VarSet.diff (fvs_formula dependent) private_vars in
                          raise (Found_stop {
                              proj_index = !proj_index;
                              private_vars;
                              public_vars;
                              dependent;
                            })
                        | `Ok _ -> ());
                       false in
                     ignore (state_has_case
                               ~charge:(row_charge (Some NumNeg.separating_guard_max_rows))
                               collect state))
                   states in
               check_states forbidden_states;
               check_states live_states in
             if VarSet.cardinal variables <= NumNeg.separating_guard_max_variables then
               try_subset variables
             else
               let vs = VarSet.elements variables in
               let n_vs = List.length vs in
               let rec search_subsets k chosen rem_len = function
                 | _ when k = 0 -> try_subset chosen
                 | _ when rem_len < k -> ()
                 | [] -> ()
                 | v :: rest ->
                   search_subsets (k - 1) (VarSet.add v chosen) (rem_len - 1) rest;
                   if rem_len - 1 >= k then search_subsets k chosen (rem_len - 1) rest in
               for k = 1 to NumNeg.separating_guard_max_variables do
                 search_subsets k VarSet.empty n_vs vs
               done);
           SearchWiring.Native_num_sort.abd ~settings q call ~discard ~negatives brs
       end in
       let module Capture_sorts = struct
         let sorts : Sort.packed list = [
           Sort.Sort (module Capture_num);
           Sort.Sort (module SearchWiring.Native_order_sort);
           Sort.Sort (module SearchWiring.Native_lattice_sort);
         ]
       end in
       let module Capture_host =
         TermHost.Make (Capture_sorts) (SearchWiring.Phantom_family) in
       let module Capture_search = Search.Make (Capture_sorts) (Capture_host) in
       let solver ?written ?rigid_params ~uses_pos_assertions ~new_ex_types ~preserve cn =
         let q_ops, _, cn = Infer.prenexize_with_prefix cn in
         let rigid_inhabs = ref [] in
         let exty_res_of_chi, pre_brs, arms =
           Infer.normalize_with_arms ~rigid_inhabs q_ops cn in
         let brs = Infer.simplify preserve q_ops pre_brs in
         let settings = SearchWiring.settings_of_globals () in
         SearchConfig.with_assertion_settings ~uses_pos_assertions (fun () ->
             let session =
               Capture_search.prepare ~settings ~check_only:[] ~arms ?written
                 ?rigid_params ~rigid_inhabs:!rigid_inhabs q_ops new_ex_types
                 exty_res_of_chi brs in
             ignore (Capture_search.run session ());
             assert_failure ("search finished without hitting separator limit on " ^ fixture_name)) in
       try
         ignore (InvarGenT.infer ~check:false ~solver normalized);
         assert_failure ("no separator stop captured for " ^ fixture_name)
       with Found_stop cap -> cap)

let tests = "RationalSimplex" >::: [
    "feasibility, negative coordinates, fractions, and unnormalized rows" >:: (fun () ->
        (* Empty and tautological systems are feasible. *)
        assert_bool "empty system feasible" (Option.is_some (RationalSimplex.feasible []));
        let taut = [], !/(-3), dummy_loc in
        assert_bool "tautology feasible" (Option.is_some (RationalSimplex.feasible [taut]));
        let contra = [], !/1, dummy_loc in
        assert_bool "constant contradiction infeasible"
          (Option.is_none (RationalSimplex.feasible [contra]));
        (* Unnormalized rows that cancel to a constant. *)
        let vx = VNam (Num_sort, "x") in
        let cancel_sat = [vx, !/1; vx, !/(-1)], !/0, dummy_loc in
        let cancel_unsat = [vx, !/1; vx, !/(-1)], !/1, dummy_loc in
        assert_bool "unnormalized 0 <= 0 feasible"
          (Option.is_some (RationalSimplex.feasible [cancel_sat]));
        assert_bool "unnormalized 1 <= 0 infeasible"
          (Option.is_none (RationalSimplex.feasible [cancel_unsat]));
        (* Negative-coordinate feasible region requiring Phase I and x_neg shift. *)
        let neg_rows = cycle_rows_of "x ≤ -5 ∧ y ≤ -3 ∧ -10 ≤ x + y" in
        (match RationalSimplex.feasible neg_rows with
         | None -> assert_failure "expected feasible negative-coordinate region"
         | Some pt -> assert_satisfies "negative region" pt neg_rows);
        (* Fractional rational system requiring Phase I. *)
        let frac_rows =
          cycle_rows_of "(1/3) x + (1/2) y ≤ -(5/6) ∧ -(2/3) ≤ x ∧ -(5/2) ≤ y" in
        (match RationalSimplex.feasible frac_rows with
         | None -> assert_failure "expected feasible fractional system"
         | Some pt -> assert_satisfies "fractional region" pt frac_rows);
        (* Multi-row infeasible system (Farkas contradiction). *)
        let unsat_rows =
          cycle_rows_of "x + y ≤ 2 ∧ -x ≤ -2 ∧ -y ≤ -1" in
        assert_bool "multi-row Farkas contradiction infeasible"
          (Option.is_none (RationalSimplex.feasible unsat_rows));
        (* Tight equality point: Phase I may finish with z0 degenerate at 0. *)
        let eq_rows = cycle_rows_of "x = 7/3 ∧ y = -(4/5) ∧ x + y ≤ 2" in
        (match RationalSimplex.feasible eq_rows with
         | None -> assert_failure "expected tight equality point feasible"
         | Some pt ->
           assert_satisfies "tight equality point" pt eq_rows;
           let vy = VNam (Num_sort, "y") in
           assert_bool "x = 7/3" (VarMap.find vx pt =/ (!/7 // !/3));
           assert_bool "y = -4/5" (VarMap.find vy pt =/ (!/(-4) // !/5))));

    "Beale cycling LP and degenerate cones terminate under Bland's rule" >:: (fun () ->
        (* Beale (1955): cycles indefinitely under Dantzig's rule from x = 0,
           with optimum 5/4 at (1, 0, 1, 0). *)
        let beale_rows =
          cycle_rows_of
            "(1/4) x1 + -8 x2 + -x3 + 9 x4 ≤ 0 ∧ \
             (1/2) x1 + -12 x2 + (-1/2) x3 + 3 x4 ≤ 0 ∧ \
             x3 ≤ 1 ∧ 0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ x3 ∧ 0 ≤ x4" in
        let budget = ref 200 in
        let stats = RationalSimplex.make_stats () in
        let dict =
          match RationalSimplex.feasible_dict ~budget ~stats beale_rows with
          | Some d -> d
          | None -> assert_failure "Beale LP must be feasible" in
        let obj_le_0 = single_leq_of "(3/4) x1 + -20 x2 + (1/2) x3 + -6 x4 ≤ 0" in
        (match RationalSimplex.entails_counterexample_dict ~budget ~stats dict obj_le_0 with
         | None -> assert_failure "Beale objective can exceed 0"
         | Some pt ->
           assert_satisfies "Beale counterexample" pt beale_rows;
           assert_violates "Beale counterexample" pt obj_le_0);
        let obj_le_opt =
          single_leq_of "(3/4) x1 + -20 x2 + (1/2) x3 + -6 x4 ≤ 5/4" in
        assert_bool "Beale objective is bounded above by 5/4"
          (RationalSimplex.entails_counterexample_dict ~budget ~stats dict obj_le_opt = None);
        assert_bool "Beale solved well inside 200 dense pivot units"
          (stats.dense_pivot_work > 0 && stats.dense_pivot_work <= 200);
        (* Objective bit-growth accounting: large rational objective updates bit maxima. *)
        let bit_stats = RationalSimplex.make_stats () in
        let simple = cycle_rows_of "0 ≤ x1 ∧ x1 ≤ 1" in
        let simple_dict =
          match RationalSimplex.feasible_dict ~stats:bit_stats simple with
          | Some d -> d
          | None -> assert_failure "simple interval must be feasible" in
        let big_num = Big_int.power_int_positive_int 2 80 in
        let big_den = Big_int.add_int_big_int 1 (Big_int.power_int_positive_int 2 60) in
        let big_coef =
          Num.num_of_ratio (Ratio.create_ratio big_num big_den) in
        (* Objective violated at the initial vertex (x1 = 0) exits in zero
           pivots, exercising objective initialization bit tracking directly. *)
        let big_obj = [VNam (Num_sort, "x1"), big_coef], big_coef, dummy_loc in
        assert_bool "positive big objective violated at x1 = 0"
          (Option.is_some
             (RationalSimplex.entails_counterexample_dict ~stats:bit_stats simple_dict big_obj));
        assert_equal ~printer:string_of_int 0 bit_stats.phase2_pivots;
        assert_bool "objective numerator bits recorded" (bit_stats.max_num_bits >= 81);
        assert_bool "objective denominator bits recorded" (bit_stats.max_den_bits >= 61));

    "entailment and counterexample witnesses agree with Seidel" >:: (fun () ->
        let prems = cycle_rows_of "w1 ≤ y ∧ w2 ≤ y ∧ 0 ≤ y ∧ y ≤ 4" in
        let dict =
          match RationalSimplex.feasible_dict prems with
          | Some d -> d
          | None -> assert_failure "premises must be feasible" in
        (* Conical entailment. *)
        let entailed = single_leq_of "w1 + w2 ≤ 2 y" in
        assert_bool "simplex proves conical entailment"
          (RationalSimplex.entails_counterexample_dict dict entailed = None);
        assert_bool "Seidel agrees on conical entailment"
          (NumLinear.Linear.cycle_entails prems dummy_loc entailed);
        (* Non-entailed bounded counterexample. *)
        let not_entailed = single_leq_of "w1 + w2 ≤ y" in
        (match RationalSimplex.entails_counterexample_dict dict not_entailed with
         | None -> assert_failure "w1 + w2 <= y is not entailed"
         | Some pt ->
           assert_satisfies "bounded witness" pt prems;
           assert_violates "bounded witness" pt not_entailed);
        assert_bool "Seidel agrees on non-entailment"
          (not (NumLinear.Linear.cycle_entails prems dummy_loc not_entailed));
        (* Unbounded ray counterexample (-w1 can grow arbitrarily). *)
        let ray_row = single_leq_of "-w1 ≤ 100" in
        (match RationalSimplex.entails_counterexample_dict dict ray_row with
         | None -> assert_failure "-w1 <= 100 is not entailed"
         | Some pt ->
           assert_satisfies "unbounded ray witness" pt prems;
           assert_violates "unbounded ray witness" pt ray_row);
        (* Candidate mentioning a variable absent from premises. *)
        let extra_var_row = single_leq_of "w1 + z ≤ y" in
        (match RationalSimplex.entails_counterexample_dict dict extra_var_row with
         | None -> assert_failure "unconstrained variable z prevents entailment"
         | Some pt ->
           assert_satisfies "extra-variable witness" pt prems;
           assert_violates "extra-variable witness" pt extra_var_row);
        (* Infeasible premises entail any row vacuously. *)
        let unsat_prems = cycle_rows_of "x ≤ 0 ∧ 1 ≤ x" in
        assert_bool "infeasible premises entail vacuously"
          (RationalSimplex.entails unsat_prems (single_leq_of "y ≤ -10")));

    "pending-row reducer soundness, boundaries, strict budget, and fresh IDs" >:: (fun () ->
        let v name = VNam (Num_sort, name) in
        let vx = v "x" and vy = v "y" and vw1 = v "w1" and vw2 = v "w2"
        and vz1 = v "z1" and vz2 = v "z2" and vz3 = v "z3" in
        let rank_of = function
          | a when a = vx -> 0
          | a when a = vy -> 1
          | a when a = vw1 -> 2
          | a when a = vw2 -> 3
          | a when a = vz1 -> 4
          | a when a = vz2 -> 5
          | a when a = vz3 -> 6
          | _ -> 7 in
        let cmp_v a b =
          let c = compare (rank_of a) (rank_of b) in
          if c <> 0 then c else compare a b in
        let cmp_m = cmp_mon cmp_v in
        let cmp_w = order_rows cmp_v in
        let rows_of s =
          let _, leqs, _, _ = split_flatten ~cmp_v (numeric_formula s) in
          List.sort cmp_w leqs in
        let mk_reducer ?(mode = NumLinear.Lp_with_ineqs) ?(pivot_budget = 10_000)
            ?allow_premise_row ?stats () =
          RationalSimplex.make_pending_reducer ~mode ~pivot_budget
            ?allow_premise_row ?stats () in
        (* Conical drop vs scale-only retention. *)
        let cand = rows_of "w1 + w2 ≤ 2 y" in
        let prems = rows_of "w1 ≤ y ∧ w2 ≤ y" in
        let new_s, _ =
          (mk_reducer ~mode:NumLinear.Scale_only ()) ~cmp_m MonMap.empty cand prems in
        assert_equal ~printer:string_of_int 1 (List.length new_s);
        List.iter (fun mode ->
            let stats = RationalSimplex.make_stats () in
            let r = mk_reducer ~mode ~stats () in
            let new', old' = r ~cmp_m MonMap.empty cand prems in
            assert_equal ~printer:string_of_int 0 (List.length new');
            assert_equal ~printer:string_of_int 2 (List.length old');
            assert_equal ~printer:string_of_int 1 stats.lp_dropped_new)
          [NumLinear.Lp_pending; NumLinear.Lp_with_ineqs];
        (* Stratification: bounds stored under x < y must not prune y <= z1. *)
        let _, ineqs_xy, _, _ =
          solve ~cnj:(numeric_formula "y ≤ x ∧ x ≤ z1") ~cmp_v ~cmp_w (fun _ -> false) in
        let ineqs_only_x = MonMap.filter (fun m _ -> m = Coord.of_var vx) ineqs_xy in
        let new_yz, _ =
          (mk_reducer ()) ~cmp_m ineqs_only_x (rows_of "y ≤ z1") [] in
        assert_equal ~printer:string_of_int 1 (List.length new_yz);
        (* allow_premise_row and can_expand_w guardrails. *)
        let vp = v "w3" in
        let allow_no_p w = not (VarSet.mem vp (fvs_w w)) in
        let cmp_hxp a b =
          let r = function
            | u when u = vx -> 0 | u when u = vy -> 1 | u when u = vp -> 2 | _ -> 3 in
          let c = compare (r a) (r b) in
          if c <> 0 then c else compare a b in
        let cmp_m_hxp = cmp_mon cmp_hxp and cmp_w_hxp = order_rows cmp_hxp in
        let rows_hxp s =
          let _, leqs, _, _ = split_flatten ~cmp_v:cmp_hxp (numeric_formula s) in
          List.sort cmp_w_hxp leqs in
        let _, ineqs_hxp, _, _ =
          solve ~cnj:(numeric_formula "2 w3 ≤ x ∧ x ≤ w3")
            ~cmp_v:cmp_hxp ~cmp_w:cmp_w_hxp (fun _ -> false) in
        let ineqs_only_h = MonMap.filter (fun m _ -> m = Coord.of_var vx) ineqs_hxp in
        let kept_h0, _ =
          (mk_reducer ~allow_premise_row:allow_no_p ())
            ~cmp_m:cmp_m_hxp ineqs_only_h (rows_hxp "x ≤ 0") [] in
        assert_equal ~printer:string_of_int 1 (List.length kept_h0);
        let pruned_h0, _ =
          (mk_reducer ()) ~cmp_m:cmp_m_hxp ineqs_only_h (rows_hxp "x ≤ 0") [] in
        assert_equal ~printer:string_of_int 0 (List.length pruned_h0);
        let huge = Num.num_of_int max_int in
        let huge_sq = Num.(huge */ huge) in
        let unexportable_row =
          [Coord.of_var vx, !/1; Coord.of_var vz1, Num.(!/(-1) // huge_sq)],
          !/0, dummy_loc in
        assert_bool "constructed premise is unexportable"
          (not (can_expand_w unexportable_row));
        let kept_x0, _ =
          (mk_reducer ()) ~cmp_m MonMap.empty (rows_of "x ≤ 0")
            (unexportable_row :: rows_of "z1 ≤ 0") in
        assert_equal ~printer:string_of_int 1 (List.length kept_x0);
        (* Back-pruning, implicit equalities, and contradiction preservation. *)
        let new_bp, old_bp =
          (mk_reducer ()) ~cmp_m MonMap.empty prems cand in
        assert_equal ~printer:string_of_int 2 (List.length new_bp);
        assert_equal ~printer:string_of_int 0 (List.length old_bp);
        let eqs_lp, _, _, _ =
          solve ~reduce_pending:(mk_reducer ())
            ~cnj:(numeric_formula "x ≤ y ∧ y ≤ z1 ∧ z1 ≤ x")
            ~cmp_v ~cmp_w (fun _ -> false) in
        assert_equal ~printer:string_of_int 2 (MonMap.cardinal eqs_lp);
        assert_bool "contradiction still raised"
          (try ignore (solve ~reduce_pending:(mk_reducer ())
                         ~cnj:(numeric_formula "w1 ≤ y ∧ w2 ≤ y ∧ 2 y + 1 ≤ w1 + w2")
                         ~cmp_v ~cmp_w (fun _ -> false)); false
           with Terms.Contradiction _ -> true);
        (* Strict dense pivot-work budget enforcement and bypass after exhaustion. *)
        let low_stats = RationalSimplex.make_stats () in
        let r_low = mk_reducer ~pivot_budget:1 ~stats:low_stats () in
        let new_low, _ = r_low ~cmp_m MonMap.empty cand prems in
        assert_equal ~printer:string_of_int 1 (List.length new_low);
        assert_bool "exhaustion recorded" (low_stats.budget_exhausted > 0);
        assert_bool "dense_pivot_work never exceeds pivot_budget"
          (low_stats.dense_pivot_work <= 1);
        assert_bool "pivot_row_ops never exceeds dense_pivot_work"
          (low_stats.pivot_row_ops <= low_stats.dense_pivot_work);
        let calls_after = low_stats.calls in
        let new_low2, _ = r_low ~cmp_m MonMap.empty cand prems in
        assert_equal ~printer:string_of_int 1 (List.length new_low2);
        assert_equal ~printer:string_of_int calls_after low_stats.calls;
        (* Tight row-limit negative control: baseline fails at lp_rows, simplex passes. *)
        let cnj =
          numeric_formula
            "w1 + w2 ≤ 2 x ∧ x ≤ y ∧ w1 ≤ y ∧ w2 ≤ y ∧ y ≤ z1 ∧ y ≤ z2 ∧ y ≤ z3" in
        let run_count ?reduce_pending ?limit () =
          let used = ref 0 in
          let charge = match limit with
            | None -> fun n -> used := !used + n
            | Some lim ->
              let ch = row_charge (Some lim) in
              fun n -> used := !used + n; ch n in
          let sol = solve ~charge ?reduce_pending ~cnj ~cmp_v ~cmp_w (fun _ -> false) in
          !used, sol in
        let base_rows, base_sol = run_count () in
        List.iter (fun mode ->
            let lp_rows, lp_sol = run_count ~reduce_pending:(mk_reducer ~mode ()) () in
            assert_bool "simplex reduces derived rows" (lp_rows < base_rows);
            assert_raises (Projection_limit Rows) (fun () ->
                ignore (run_count ~limit:lp_rows ()));
            ignore (run_count ~reduce_pending:(mk_reducer ~mode ()) ~limit:lp_rows ());
            let f_base = ans_to_num_formula base_sol
            and f_lp = ans_to_num_formula lp_sol in
            assert_bool "baseline implies simplex"
              (implies_cnj (satisfiable_exn f_base) f_lp);
            assert_bool "simplex implies baseline"
              (implies_cnj (satisfiable_exn f_lp) f_base))
          [NumLinear.Lp_pending; NumLinear.Lp_with_ineqs];
        (* Nonlinear passthrough and zero fresh-ID consumption. *)
        let new_nl, old_nl =
          (mk_reducer ()) ~cmp_m MonMap.empty (rows_of "x * y ≤ 0") (rows_of "x ≤ 0 ∧ y ≤ 0") in
        assert_equal ~printer:string_of_int 1 (List.length new_nl);
        assert_equal ~printer:string_of_int 2 (List.length old_nl);
        let before = Terms.preserving_fresh_ids (fun () -> Terms.fresh_num_var ()) in
        ignore ((mk_reducer ()) ~cmp_m MonMap.empty cand prems);
        let after = Terms.preserving_fresh_ids (fun () -> Terms.fresh_num_var ()) in
        assert_equal before after);

    "#953: separator projection comparison on unused_result_key and both controls" >:: (fun () ->
        let check_control name ~exp_proj_idx ~exp_base_1000 ~exp_base_refused
            ~exp_base_8192 ~exp_seidel_p_rows ~exp_seidel_p_pivots
            ~exp_seidel_s_rows ~exp_seidel_s_pivots ~exp_seidel_s_exhaust
            ~exp_simp_rows ~exp_simp_p_dense ~exp_simp_p_ops
            ~exp_simp_s_dense ~exp_simp_s_ops =
          let cap = capture_first_separator_stop name in
          assert_equal ~msg:(name ^ " proj_index") ~printer:string_of_int
            exp_proj_idx cap.proj_index;
          (match count_solve ~limit:1000 ~vars:cap.private_vars cap.dependent with
           | `Limit (u, r) ->
             assert_equal ~msg:(name ^ " base@1000") ~printer:string_of_int exp_base_1000 u;
             assert_equal ~msg:(name ^ " base@1000 refused") ~printer:string_of_int
               exp_base_refused r
           | `Ok (u, _) ->
             assert_failure (Printf.sprintf "%s expected limit@1000, got %d" name u));
          let ref_proj =
            match count_solve ~limit:8192 ~vars:cap.private_vars cap.dependent with
            | `Ok (u, sol) ->
              assert_equal ~msg:(name ^ " base@8192") ~printer:string_of_int exp_base_8192 u;
              project_visible ~vars:cap.private_vars sol
            | `Limit (u, r) ->
              assert_failure (Printf.sprintf "%s expected ok@8192, got %d+%d" name u r) in
          (* Seidel reference in both modes at 200k. *)
          let sp_stats = NumLinear.make_lp_reduce_stats () in
          let sp_red =
            NumLinear.make_pending_reducer ~mode:NumLinear.Lp_pending
              ~pivot_budget:200_000 ~min_batch:4 ~stats:sp_stats () in
          (match count_solve ~reduce_pending:sp_red ~limit:1000
                   ~vars:cap.private_vars cap.dependent with
           | `Ok (u, _) ->
             assert_equal ~msg:(name ^ " Seidel Pending rows") ~printer:string_of_int
               exp_seidel_p_rows u;
             assert_equal ~msg:(name ^ " Seidel Pending pivots") ~printer:string_of_int
               exp_seidel_p_pivots sp_stats.pivots;
             assert_equal ~msg:(name ^ " Seidel Pending exhaust") ~printer:string_of_int
               0 sp_stats.budget_exhausted
           | `Limit _ -> assert_failure (name ^ " Seidel Pending should finish@200k"));
          let ss_stats = NumLinear.make_lp_reduce_stats () in
          let ss_red =
            NumLinear.make_pending_reducer ~mode:NumLinear.Lp_with_ineqs
              ~pivot_budget:200_000 ~min_batch:4 ~stats:ss_stats () in
          (match count_solve ~reduce_pending:ss_red ~limit:1000
                   ~vars:cap.private_vars cap.dependent with
           | `Ok (u, _) ->
             assert_equal ~msg:(name ^ " Seidel Stored rows") ~printer:string_of_int
               exp_seidel_s_rows u;
             assert_equal ~msg:(name ^ " Seidel Stored pivots") ~printer:string_of_int
               exp_seidel_s_pivots ss_stats.pivots;
             assert_equal ~msg:(name ^ " Seidel Stored exhaust@200k") ~printer:string_of_int
               exp_seidel_s_exhaust ss_stats.budget_exhausted
           | `Limit (u, r) ->
             assert_failure
               (Printf.sprintf "%s Seidel Stored@200k unexpectedly hit limit %d+%d" name u r));
          (* Rational simplex in both modes at 200k dense pivot-work budget. *)
          List.iter (fun (mode_name, mode, exp_dense, exp_ops, seidel_pivots) ->
              let stats = RationalSimplex.make_stats () in
              let red =
                RationalSimplex.make_pending_reducer ~mode ~pivot_budget:200_000
                  ~min_batch:4 ~stats () in
              match count_solve ~reduce_pending:red ~limit:1000
                      ~vars:cap.private_vars cap.dependent with
              | `Limit (u, r) ->
                assert_failure
                  (Printf.sprintf "%s Simplex %s@200k hit limit %d+%d" name mode_name u r)
              | `Ok (u, sol) ->
                assert_equal ~msg:(name ^ " Simplex " ^ mode_name ^ " rows")
                  ~printer:string_of_int exp_simp_rows u;
                assert_equal ~msg:(name ^ " Simplex " ^ mode_name ^ " exhaust")
                  ~printer:string_of_int 0 stats.budget_exhausted;
                assert_equal ~msg:(name ^ " Simplex " ^ mode_name ^ " dense_pivot_work")
                  ~printer:string_of_int exp_dense stats.dense_pivot_work;
                assert_equal ~msg:(name ^ " Simplex " ^ mode_name ^ " pivot_row_ops")
                  ~printer:string_of_int exp_ops stats.pivot_row_ops;
                (* Equal-accounting comparison: dense simplex work vs dense Seidel work. *)
                assert_bool (name ^ " Simplex " ^ mode_name ^ " beats Seidel on dense pivot work")
                  (stats.dense_pivot_work < seidel_pivots);
                let proj = project_visible ~vars:cap.private_vars sol in
                assert_bool (name ^ " unreduced => simplex " ^ mode_name)
                  (implies_cnj (satisfiable_exn ref_proj) proj);
                assert_bool (name ^ " simplex " ^ mode_name ^ " => unreduced")
                  (implies_cnj (satisfiable_exn proj) ref_proj))
            ["Pending", NumLinear.Lp_pending, exp_simp_p_dense, exp_simp_p_ops,
             exp_seidel_p_pivots;
             "Stored", NumLinear.Lp_with_ineqs, exp_simp_s_dense, exp_simp_s_ops,
             exp_seidel_s_pivots] in
        (* Control 1: narrowed_result_band *)
        check_control "narrowed_result_band"
          ~exp_proj_idx:1 ~exp_base_1000:1000 ~exp_base_refused:1 ~exp_base_8192:1081
          ~exp_seidel_p_rows:95 ~exp_seidel_p_pivots:144_587
          ~exp_seidel_s_rows:149 ~exp_seidel_s_pivots:200_000 ~exp_seidel_s_exhaust:1
          ~exp_simp_rows:95 ~exp_simp_p_dense:49_498 ~exp_simp_p_ops:37_777
          ~exp_simp_s_dense:59_080 ~exp_simp_s_ops:45_531;
        (* Control 2: separated_result_keys *)
        check_control "separated_result_keys"
          ~exp_proj_idx:3 ~exp_base_1000:665 ~exp_base_refused:386 ~exp_base_8192:2755
          ~exp_seidel_p_rows:74 ~exp_seidel_p_pivots:77_361
          ~exp_seidel_s_rows:74 ~exp_seidel_s_pivots:91_347 ~exp_seidel_s_exhaust:0
          ~exp_simp_rows:74 ~exp_simp_p_dense:25_752 ~exp_simp_p_ops:18_965
          ~exp_simp_s_dense:28_559 ~exp_simp_s_ops:21_344;
        (* Target: unused_result_key *)
        let cap = capture_first_separator_stop "unused_result_key" in
        assert_equal ~msg:"unused_result_key proj_index" ~printer:string_of_int
          18 cap.proj_index;
        (match count_solve ~limit:1000 ~vars:cap.private_vars cap.dependent with
         | `Limit (u, r) ->
           assert_equal ~printer:string_of_int 975 u;
           assert_equal ~printer:string_of_int 59 r
         | `Ok _ -> assert_failure "unused_result_key must exceed 1000 rows unreduced");
        (* Negative controls: both Seidel modes exhaust 200k and hit the 1000-row cap. *)
        List.iter (fun (mode_name, mode) ->
            let s_stats = NumLinear.make_lp_reduce_stats () in
            let s_red =
              NumLinear.make_pending_reducer ~mode ~pivot_budget:200_000
                ~min_batch:4 ~stats:s_stats () in
            match count_solve ~reduce_pending:s_red ~limit:1000
                    ~vars:cap.private_vars cap.dependent with
            | `Limit (u, r) ->
              assert_equal ~msg:("unused_result_key Seidel " ^ mode_name ^ "@200k rows")
                ~printer:string_of_int 987 u;
              assert_equal ~msg:("unused_result_key Seidel " ^ mode_name ^ "@200k refused")
                ~printer:string_of_int 50 r;
              assert_equal ~msg:("unused_result_key Seidel " ^ mode_name ^ "@200k pivots")
                ~printer:string_of_int 200_000 s_stats.pivots;
              assert_equal ~msg:("unused_result_key Seidel " ^ mode_name ^ "@200k exhaust")
                ~printer:string_of_int 1 s_stats.budget_exhausted
            | `Ok _ ->
              assert_failure ("Seidel " ^ mode_name ^ "@200k must fail unused_result_key"))
          ["Pending", NumLinear.Lp_pending; "Stored", NumLinear.Lp_with_ineqs];
        (* Rational Simplex completes unused_result_key well inside the 1M dense
           budget (where both Seidel modes exhaust 1M and still fail at 833+268). *)
        let simp_p_stats = RationalSimplex.make_stats () in
        let simp_p_red =
          RationalSimplex.make_pending_reducer ~mode:NumLinear.Lp_pending
            ~pivot_budget:1_000_000 ~min_batch:4 ~stats:simp_p_stats () in
        let sol_p, proj_p =
          match count_solve ~reduce_pending:simp_p_red ~limit:1000
                  ~vars:cap.private_vars cap.dependent with
          | `Ok (u, sol) ->
            assert_equal ~msg:"unused_result_key Simplex Pending@1M rows"
              ~printer:string_of_int 197 u;
            assert_equal ~msg:"unused_result_key Simplex Pending@1M exhaust"
              ~printer:string_of_int 0 simp_p_stats.budget_exhausted;
            assert_equal ~msg:"unused_result_key Simplex Pending@1M pivots"
              ~printer:string_of_int 9_062
              (simp_p_stats.phase1_pivots + simp_p_stats.phase2_pivots);
            assert_equal ~msg:"unused_result_key Simplex Pending@1M dense_pivot_work"
              ~printer:string_of_int 227_688 simp_p_stats.dense_pivot_work;
            assert_equal ~msg:"unused_result_key Simplex Pending@1M pivot_row_ops"
              ~printer:string_of_int 191_206 simp_p_stats.pivot_row_ops;
            sol, project_visible ~vars:cap.private_vars sol
          | `Limit (u, r) ->
            assert_failure
              (Printf.sprintf "Simplex Pending@1M hit limit %d+%d" u r) in
        let simp_s_stats = RationalSimplex.make_stats () in
        let simp_s_red =
          RationalSimplex.make_pending_reducer ~mode:NumLinear.Lp_with_ineqs
            ~pivot_budget:1_000_000 ~min_batch:4 ~stats:simp_s_stats () in
        let sol_s, proj_s =
          match count_solve ~reduce_pending:simp_s_red ~limit:1000
                  ~vars:cap.private_vars cap.dependent with
          | `Ok (u, sol) ->
            assert_equal ~msg:"unused_result_key Simplex Stored@1M rows"
              ~printer:string_of_int 197 u;
            assert_equal ~msg:"unused_result_key Simplex Stored@1M exhaust"
              ~printer:string_of_int 0 simp_s_stats.budget_exhausted;
            assert_equal ~msg:"unused_result_key Simplex Stored@1M pivots"
              ~printer:string_of_int 9_965
              (simp_s_stats.phase1_pivots + simp_s_stats.phase2_pivots);
            assert_equal ~msg:"unused_result_key Simplex Stored@1M dense_pivot_work"
              ~printer:string_of_int 277_198 simp_s_stats.dense_pivot_work;
            assert_equal ~msg:"unused_result_key Simplex Stored@1M pivot_row_ops"
              ~printer:string_of_int 232_790 simp_s_stats.pivot_row_ops;
            sol, project_visible ~vars:cap.private_vars sol
          | `Limit (u, r) ->
            assert_failure
              (Printf.sprintf "Simplex Stored@1M hit limit %d+%d" u r) in
        assert_equal ~msg:"projected cone has 4 atoms" ~printer:string_of_int
          4 (List.length proj_p);
        assert_bool "Simplex Pending => Stored on unused_result_key"
          (implies_cnj (satisfiable_exn proj_p) proj_s);
        assert_bool "Simplex Stored => Pending on unused_result_key"
          (implies_cnj (satisfiable_exn proj_s) proj_p);
        (* Independent bidirectional exactness verification on unused_result_key:
           (1) Full pre-projection states entail every original dependent row
               (ensuring no necessary constraint was dropped).
           (2) Z3 proves both directions of [(exists priv. dep) <=> proj_p]. *)
        let dep_rows = NumLinear.Linear.cycle_rows cap.dependent in
        List.iter (fun (label, sol) ->
            let full_rows = NumLinear.Linear.cycle_rows (ans_to_num_formula sol) in
            let full_dict =
              match RationalSimplex.feasible_dict full_rows with
              | Some d -> d
              | None -> assert_failure (label ^ " full reduced state must be feasible") in
            List.iter (fun row ->
                assert_bool (label ^ " full reduced state entails original dual row")
                  (RationalSimplex.entails_counterexample_dict full_dict row = None))
              dep_rows)
          ["Pending", sol_p; "Stored", sol_s];
        assert_smt_projection_equiv "unused_result_key"
          ~private_vars:cap.private_vars ~dependent:cap.dependent ~proj:proj_p);
  ]
