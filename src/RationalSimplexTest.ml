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

(* The dual that [affine_validity] projects, so the test can replay the exact
   [solve] call with alternative reducers. *)
let build_affine_validity_dual = affine_validity_dual

(* Run [solve_with] under a row [limit], telling the rows it charged from the
   batch the limit refused. [used] also keeps the count for a caller that
   catches a contradiction. *)
let count_rows ?(used = ref 0) ?limit solve_with =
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
    let sol = solve_with charge in
    `Ok (!used, sol)
  with Projection_limit Rows ->
    `Limit (!used, !refused)

let count_solve ?reduce_pending ?limit ~vars dependent =
  let cmp_v x y =
    match VarSet.mem x vars, VarSet.mem y vars with
    | true, false -> -1
    | false, true -> 1
    | _ -> compare x y in
  let cmp_w = order_rows cmp_v in
  count_rows ?limit (fun charge ->
      solve ~charge ?reduce_pending ~cnj:dependent ~cmp_v ~cmp_w (fun _ -> false))

let project_visible ~vars (eqs, bounds, _, _) =
  let visible m _ = not (mon_has_any vars m) in
  expand_eqineqs (MonMap.filter visible eqs) (MonMap.filter visible bounds)

(* Rename [vars] to rational variables. [solve] eliminates over the rationals,
   and integer variables would let z3 accept a step that only rounding
   justifies. *)
let rational_renaming vars =
  varmap_of_assoc
    (List.mapi (fun i v -> v, VNam (Num_sort, "r" ^ string_of_int i))
       (VarSet.elements vars))

let with_smt_over vars k =
  let solver =
    Smt.start !Checker.solver_command ~rlimit:!Checker.rlimit
      ~timeout_ms:!Checker.timeout_ms in
  Fun.protect ~finally:(fun () -> Smt.close solver) (fun () ->
      List.iter (Smt.declare_const solver) (VarSet.elements vars);
      k solver)

(* An equivalence also holds between two contradictory formulas, so an answer
   counted as satisfiable needs a model of its input. *)
let assert_smt_satisfiable name formula =
  let rational = rational_renaming (fvs_formula formula) in
  let formula = List.map (NumDefs.hvsubst_atom rational) formula in
  with_smt_over (fvs_formula formula) (fun solver ->
      Smt.assert_ solver (Smt.conj (List.map Smt.num_atom formula));
      match Smt.check ~quantified:false solver with
      | Smt.Sat -> ()
      | Smt.Unsat -> assert_failure (name ^ " SMT input refuted (unsat)")
      | Smt.Unknown r ->
        assert_failure (Printf.sprintf "%s SMT input undecided (%s)" name
                          (Smt.format_unknown_reason r)))

(* Independent SMT verification of [(exists private_vars. dependent) <=> proj]
   over Real arithmetic using the checker's solver and SMT constructors. *)
let assert_smt_projection_equiv name ~private_vars ~dependent ~proj =
  let smt_num_conj atoms = Smt.conj (List.map Smt.num_atom atoms) in
  let rational =
    rational_renaming
      (VarSet.union private_vars
         (VarSet.union (fvs_formula dependent) (fvs_formula proj))) in
  let dependent = List.map (NumDefs.hvsubst_atom rational) dependent
  and proj = List.map (NumDefs.hvsubst_atom rational) proj
  and private_vars = VarSet.map (fun v -> VarMap.find v rational) private_vars in
  let all_vars = VarSet.union (fvs_formula dependent) (fvs_formula proj) in
  let priv_vars = VarSet.elements private_vars in
  with_smt_over (VarSet.diff all_vars private_vars) (fun solver ->
      let exists_dep = Smt.exists priv_vars (smt_num_conj dependent) in
      let proj_smt = smt_num_conj proj in
      let check_unsat label a b =
        Smt.push solver;
        Smt.assert_ solver a;
        Smt.assert_ solver ("(not " ^ b ^ ")");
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

(* Infer [fixture_name] with [Num] as its numeric sort. [Num] stops the search
   by raising. An item it lets finish gets its answer from the ordinary
   solver, whose retries this one search leaves out. *)
let search_with (module Num : Sort.S) fixture_name =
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
       let module Capture_sorts = struct
         let sorts : Sort.packed list = [
           Sort.Sort (module Num);
           Sort.Sort (module SearchWiring.Native_order_sort);
           Sort.Sort (module SearchWiring.Native_lattice_sort);
         ]
       end in
       let module Capture_host =
         TermHost.Make (Capture_sorts) (SearchWiring.Phantom_family) in
       let module Capture_search = Search.Make (Capture_sorts) (Capture_host) in
       (* Restoring the counter leaves the ordinary solver the variable
          numbering, and so the row order, of a run without this search. *)
       let observe ?written ?rigid_params ~uses_pos_assertions ~new_ex_types
           ~preserve cn =
         Terms.preserving_fresh_ids (fun () ->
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
                 ignore (Capture_search.run session ()))) in
       let solver ?written ?rigid_params ~uses_pos_assertions ~new_ex_types ~preserve cn =
         observe ?written ?rigid_params ~uses_pos_assertions ~new_ex_types ~preserve cn;
         InvarGenT.solver ?written ?rigid_params ~uses_pos_assertions
           ~new_ex_types ~preserve cn in
       ignore (InvarGenT.infer ~check:false ~solver normalized))

let capture_first_separator_stop fixture_name =
  let module Capture_num : Sort.S = struct
    include SearchWiring.Native_num_sort

    let abd ~settings q call ~discard ~negatives brs =
      if negatives <> [] then (
        let env = SearchWiring.num_env () in
        let verif_brs_num = brs in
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
            | Coefficient_overflow _ -> bounds in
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
                | Coefficient_overflow _
                  when not (VarSet.is_empty last) ->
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
  try
    search_with (module Capture_num) fixture_name;
    assert_failure ("no separator stop captured for " ^ fixture_name)
  with Found_stop cap -> cap

(* ---- Stops with nonzero constants (#1055) ---- *)

exception Captured

(* Search [fixture_name] with an observer added to the numeric sort's
   environment. The observer raises [Captured] once it has its stops. *)
let observe_search ~observer fixture_name =
  let module Observed =
    NumSort.Make (NumLogic) (struct
      let env () = observer (SearchWiring.num_env ())
    end) in
  try
    search_with (module Observed) fixture_name;
    assert_failure ("the search never reached the stops of " ^ fixture_name)
  with Captured -> ()

(* The choices of the heap's sixth arm in pass 2 of [merge], in the order the
   search visits them. That arm is the first to be numbered 5. *)
let capture_heap_choices count =
  let stops = ref [] in
  observe_search "binomial_heap_merge_unannotated" ~observer:(fun env ->
      { env with on_region = Some (fun (r : NumEnv.region_solve) ->
            if r.branch = 5 then (
              stops := r :: !stops;
              if List.length !stops = count then raise Captured)) });
  List.rev !stops

(* The first [count] validation solves that exceed the default row limit. *)
let capture_validation_stops fixture_name count =
  let stops = ref [] in
  observe_search fixture_name ~observer:(fun env ->
      { env with on_validate = Some (fun (v : NumEnv.validate_solve) ->
            if not v.hit && v.rows > env.knobs.search_max_rows then (
              stops := v.input :: !stops;
              if List.length !stops = count then raise Captured)) });
  List.rev !stops

let replay ?used ?reduce_pending (input : NumEnv.solve_input) =
  let eqs, ineqs, optis, suboptis = input.state in
  count_rows ?used ~limit:8192 (fun charge ->
      solve ~charge ?reduce_pending ~eqs ~ineqs ~optis ~suboptis
        ~eqn:input.eqn ~ineqn:input.ineqn ~cmp_v:input.cmp_v
        ~cmp_w:(order_rows input.cmp_v) (fun _ -> false))

let input_formula (input : NumEnv.solve_input) =
  formula_of_state input.state
  @ List.map (expand_atom true) input.eqn
  @ List.map (expand_atom false) input.ineqn

let show_rows = function
  | `Ok (used, _) -> string_of_int used
  | `Limit (used, refused) -> Printf.sprintf "%d+%d refused" used refused

let show_seidel result (st : NumLinear.lp_reduce_stats) =
  Printf.sprintf "%s rows, %d work%s" (show_rows result) st.pivots
    (if st.budget_exhausted > 0 then ", out of fuel" else "")

(* Bits are the peak numerator and denominator lengths. The last figure is the
   largest tableau, constraint rows by variables. *)
let show_simplex result (st : RationalSimplex.stats) =
  Printf.sprintf
    "%s rows, phase I %d in %d runs, phase II %d, %d dense, %d sparse, \
     %d/%d bits, %dx%d%s"
    (show_rows result) st.phase1_pivots st.phase1_runs st.phase2_pivots
    st.reduce.pivots st.pivot_row_ops st.max_num_bits st.max_den_bits
    st.max_active_rows st.max_active_vars
    (if st.reduce.budget_exhausted > 0 then ", out of fuel" else "")

(* The search's own fuel and batch size in [NumDisjElim]. *)
let seidel_reducer ?(fuel = 200_000) ?allow_premise_row ~stats mode =
  NumLinear.make_pending_reducer ~mode ~pivot_budget:fuel ~min_batch:4
    ?allow_premise_row ~stats ()

let simplex_reducer ?(fuel = 200_000) ?allow_premise_row ~stats mode =
  RationalSimplex.make_pending_reducer ~mode ~pivot_budget:fuel ~min_batch:4
    ?allow_premise_row ~stats ()

(* Compare the counts of one stop with those recorded. [replays] lists a
   reducer mode, its fuel, and what Seidel and simplex do with them. Z3 proves
   every finished simplex answer equivalent to the solver call's own input.
   Where the caller drops all but the [preserved] variables, it also proves
   that the rows kept are the exact projection. *)
let check_stop name ?allow_premise_row ?preserved input ~unreduced replays =
  let same label expected actual =
    assert_equal ~msg:(name ^ " " ^ label) ~printer:Fun.id expected actual in
  same "unreduced" unreduced (show_rows (replay input));
  let given = input_formula input in
  assert_smt_satisfiable name given;
  List.iter (fun (mode, fuel, seidel, simplex) ->
      let label = Printf.sprintf "%s with %d fuel"
          (if mode = NumLinear.Lp_pending then "pending" else "stored") fuel in
      let stats = NumLinear.make_lp_reduce_stats () in
      let reduce_pending = seidel_reducer ~fuel ?allow_premise_row ~stats mode in
      same (label ^ ", Seidel") seidel
        (show_seidel (replay ~reduce_pending input) stats);
      let stats = RationalSimplex.make_stats () in
      let reduce_pending = simplex_reducer ~fuel ?allow_premise_row ~stats mode in
      let result = replay ~reduce_pending input in
      same (label ^ ", simplex") simplex (show_simplex result stats);
      match result with
      | `Limit _ -> ()
      | `Ok (_, (eqs, ineqs, _, _ as solved)) ->
        let name = name ^ " " ^ label in
        assert_smt_projection_equiv name ~private_vars:VarSet.empty
          ~dependent:given ~proj:(formula_of_state solved);
        Option.iter (fun preserved ->
            let kept m _ = mon_all_in preserved m in
            assert_smt_projection_equiv (name ^ " over preserved variables")
              ~private_vars:(VarSet.diff (fvs_formula given) preserved)
              ~dependent:given
              ~proj:(expand_eqineqs (MonMap.filter kept eqs)
                       (MonMap.filter kept ineqs)))
          preserved)
    replays

let check_validation_stops fixture_name expected =
  skip_if (Sys.getenv_opt "INVARGENT_SIMPLEX_STOPS" <> Some "1")
    "minutes of search; set INVARGENT_SIMPLEX_STOPS=1 to replay these stops";
  List.iteri (fun i (input, (unreduced, replays)) ->
      check_stop (Printf.sprintf "%s stop %d" fixture_name (i + 1)) input
        ~unreduced replays)
    (List.combine
       (capture_validation_stops fixture_name (List.length expected)) expected)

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
          (stats.reduce.pivots > 0 && stats.reduce.pivots <= 200);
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
            assert_equal ~printer:string_of_int 1 stats.reduce.lp_dropped_new)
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
        assert_bool "exhaustion recorded" (low_stats.reduce.budget_exhausted > 0);
        assert_bool "dense_pivot_work never exceeds pivot_budget"
          (low_stats.reduce.pivots <= 1);
        assert_bool "pivot_row_ops never exceeds dense_pivot_work"
          (low_stats.pivot_row_ops <= low_stats.reduce.pivots);
        let calls_after = low_stats.reduce.calls in
        let new_low2, _ = r_low ~cmp_m MonMap.empty cand prems in
        assert_equal ~printer:string_of_int 1 (List.length new_low2);
        assert_equal ~printer:string_of_int calls_after low_stats.reduce.calls;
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
        let assert_seidel_replay label ~mode ~pivot_budget ~vars dependent expected =
          let st = NumLinear.make_lp_reduce_stats () in
          let red =
            NumLinear.make_pending_reducer ~mode ~pivot_budget ~min_batch:4 ~stats:st () in
          match count_solve ~reduce_pending:red ~limit:1000 ~vars dependent, expected with
          | `Ok (u, _), `Ok (exp_u, exp_pivots, exp_exhaust) ->
            assert_equal ~msg:(label ^ " rows") ~printer:string_of_int exp_u u;
            assert_equal ~msg:(label ^ " pivots") ~printer:string_of_int exp_pivots st.pivots;
            assert_equal ~msg:(label ^ " exhaust") ~printer:string_of_int
              exp_exhaust st.budget_exhausted
          | `Limit (u, r), `Limit (exp_u, exp_r, exp_pivots, exp_exhaust) ->
            assert_equal ~msg:(label ^ " rows") ~printer:string_of_int exp_u u;
            assert_equal ~msg:(label ^ " refused") ~printer:string_of_int exp_r r;
            assert_equal ~msg:(label ^ " pivots") ~printer:string_of_int exp_pivots st.pivots;
            assert_equal ~msg:(label ^ " exhaust") ~printer:string_of_int
              exp_exhaust st.budget_exhausted
          | `Ok (u, _), `Limit _ ->
            assert_failure (Printf.sprintf "%s unexpectedly succeeded in %d rows" label u)
          | `Limit (u, r), `Ok _ ->
            assert_failure (Printf.sprintf "%s unexpectedly hit limit %d+%d" label u r) in
        let run_simplex_replay label ~mode ~pivot_budget ~vars dependent expected =
          let st = RationalSimplex.make_stats () in
          let red =
            RationalSimplex.make_pending_reducer ~mode ~pivot_budget ~min_batch:4 ~stats:st () in
          match count_solve ~reduce_pending:red ~limit:1000 ~vars dependent, expected with
          | `Ok (u, sol), `Ok (exp_u, exp_pivots, exp_dense, exp_ops, exp_exhaust) ->
            assert_equal ~msg:(label ^ " rows") ~printer:string_of_int exp_u u;
            assert_equal ~msg:(label ^ " exhaust") ~printer:string_of_int
              exp_exhaust st.reduce.budget_exhausted;
            assert_equal ~msg:(label ^ " pivots") ~printer:string_of_int
              exp_pivots (st.phase1_pivots + st.phase2_pivots);
            assert_equal ~msg:(label ^ " dense_pivot_work") ~printer:string_of_int
              exp_dense st.reduce.pivots;
            assert_equal ~msg:(label ^ " pivot_row_ops") ~printer:string_of_int
              exp_ops st.pivot_row_ops;
            Some (sol, st)
          | `Limit (u, r), `Limit (exp_u, exp_r, exp_dense, exp_ops, exp_exhaust) ->
            assert_equal ~msg:(label ^ " rows") ~printer:string_of_int exp_u u;
            assert_equal ~msg:(label ^ " refused") ~printer:string_of_int exp_r r;
            assert_equal ~msg:(label ^ " exhaust") ~printer:string_of_int
              exp_exhaust st.reduce.budget_exhausted;
            assert_equal ~msg:(label ^ " dense_pivot_work") ~printer:string_of_int
              exp_dense st.reduce.pivots;
            assert_equal ~msg:(label ^ " pivot_row_ops") ~printer:string_of_int
              exp_ops st.pivot_row_ops;
            None
          | `Ok (u, _), `Limit _ ->
            assert_failure (Printf.sprintf "%s unexpectedly succeeded in %d rows" label u)
          | `Limit (u, r), `Ok _ ->
            assert_failure (Printf.sprintf "%s unexpectedly hit limit %d+%d" label u r) in
        let check_control name ~exp_proj_idx ~exp_base_1000 ~exp_base_refused
            ~exp_base_8192 ~exp_seidel_p_rows ~exp_seidel_p_pivots
            ~exp_seidel_s_200k ~exp_seidel_s_equal_pivots
            ~exp_simp_rows ~exp_simp_p ~exp_simp_s =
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
          (* Seidel reference in both modes at 200k, plus equal-row Stored run when 200k exhausts. *)
          assert_seidel_replay (name ^ " Seidel Pending@200k")
            ~mode:NumLinear.Lp_pending ~pivot_budget:200_000
            ~vars:cap.private_vars cap.dependent
            (`Ok (exp_seidel_p_rows, exp_seidel_p_pivots, 0));
          assert_seidel_replay (name ^ " Seidel Stored@200k")
            ~mode:NumLinear.Lp_with_ineqs ~pivot_budget:200_000
            ~vars:cap.private_vars cap.dependent exp_seidel_s_200k;
          (match exp_seidel_s_200k with
           | `Ok (_, _, 0) -> ()
           | _ ->
             assert_seidel_replay (name ^ " Seidel Stored@1M (equal-row)")
               ~mode:NumLinear.Lp_with_ineqs ~pivot_budget:1_000_000
               ~vars:cap.private_vars cap.dependent
               (`Ok (exp_simp_rows, exp_seidel_s_equal_pivots, 0)));
          (* Rational simplex in both modes at 200k dense pivot-work budget. *)
          List.iter (fun (mode_name, mode, (exp_piv, exp_dense, exp_ops), seidel_equal_pivots) ->
              match run_simplex_replay (name ^ " Simplex " ^ mode_name ^ "@200k")
                      ~mode ~pivot_budget:200_000 ~vars:cap.private_vars cap.dependent
                      (`Ok (exp_simp_rows, exp_piv, exp_dense, exp_ops, 0)) with
              | None -> assert_failure "unreachable"
              | Some (sol, stats) ->
                (* Equal-accounting, equal-row comparison: dense simplex vs dense Seidel. *)
                assert_bool
                  (name ^ " Simplex " ^ mode_name ^ " beats equal-row Seidel on dense pivot work")
                  (stats.reduce.pivots < seidel_equal_pivots);
                let proj = project_visible ~vars:cap.private_vars sol in
                assert_bool (name ^ " unreduced => simplex " ^ mode_name)
                  (implies_cnj (satisfiable_exn ref_proj) proj);
                assert_bool (name ^ " simplex " ^ mode_name ^ " => unreduced")
                  (implies_cnj (satisfiable_exn proj) ref_proj))
            ["Pending", NumLinear.Lp_pending, exp_simp_p, exp_seidel_p_pivots;
             "Stored", NumLinear.Lp_with_ineqs, exp_simp_s, exp_seidel_s_equal_pivots] in
        (* Control 1: narrowed_result_band *)
        check_control "narrowed_result_band"
          ~exp_proj_idx:1 ~exp_base_1000:1000 ~exp_base_refused:1 ~exp_base_8192:1081
          ~exp_seidel_p_rows:95 ~exp_seidel_p_pivots:144_587
          ~exp_seidel_s_200k:(`Ok (149, 200_000, 1))
          ~exp_seidel_s_equal_pivots:232_251
          ~exp_simp_rows:95 ~exp_simp_p:(3_639, 49_498, 37_777)
          ~exp_simp_s:(4_040, 59_080, 45_531);
        (* Control 2: separated_result_keys *)
        check_control "separated_result_keys"
          ~exp_proj_idx:3 ~exp_base_1000:665 ~exp_base_refused:386 ~exp_base_8192:2755
          ~exp_seidel_p_rows:74 ~exp_seidel_p_pivots:77_361
          ~exp_seidel_s_200k:(`Ok (74, 91_347, 0))
          ~exp_seidel_s_equal_pivots:91_347
          ~exp_simp_rows:74 ~exp_simp_p:(1_807, 25_752, 18_965)
          ~exp_simp_s:(1_909, 28_559, 21_344);
        (* Target: unused_result_key *)
        let cap = capture_first_separator_stop "unused_result_key" in
        assert_equal ~msg:"unused_result_key proj_index" ~printer:string_of_int
          18 cap.proj_index;
        (match count_solve ~limit:1000 ~vars:cap.private_vars cap.dependent with
         | `Limit (u, r) ->
           assert_equal ~printer:string_of_int 975 u;
           assert_equal ~printer:string_of_int 59 r
         | `Ok _ -> assert_failure "unused_result_key must exceed 1000 rows unreduced");
        (* Negative controls: both Seidel modes exhaust 200k and 1M and still hit 1000 rows. *)
        List.iter (fun (mode_name, mode, exp_1m_pivots) ->
            assert_seidel_replay ("unused_result_key Seidel " ^ mode_name ^ "@200k")
              ~mode ~pivot_budget:200_000 ~vars:cap.private_vars cap.dependent
              (`Limit (987, 50, 200_000, 1));
            assert_seidel_replay ("unused_result_key Seidel " ^ mode_name ^ "@1M")
              ~mode ~pivot_budget:1_000_000 ~vars:cap.private_vars cap.dependent
              (`Limit (833, 268, exp_1m_pivots, 1)))
          ["Pending", NumLinear.Lp_pending, 1_000_000;
           "Stored", NumLinear.Lp_with_ineqs, 1_000_004];
        (* Matched 200k dense budget: both Simplex modes exhaust 200k on unused_result_key. *)
        ignore (run_simplex_replay "unused_result_key Simplex Pending@200k"
                  ~mode:NumLinear.Lp_pending ~pivot_budget:200_000
                  ~vars:cap.private_vars cap.dependent
                  (`Limit (880, 132, 199_999, 168_224, 1)));
        ignore (run_simplex_replay "unused_result_key Simplex Stored@200k"
                  ~mode:NumLinear.Lp_with_ineqs ~pivot_budget:200_000
                  ~vars:cap.private_vars cap.dependent
                  (`Limit (948, 89, 199_974, 167_567, 1)));
        (* Matched 1M dense budget: both Simplex modes complete in 197 rows with 0 exhaustions. *)
        let sol_p, proj_p =
          match run_simplex_replay "unused_result_key Simplex Pending@1M"
                  ~mode:NumLinear.Lp_pending ~pivot_budget:1_000_000
                  ~vars:cap.private_vars cap.dependent
                  (`Ok (197, 9_062, 227_688, 191_206, 0)) with
          | Some (sol, _) -> sol, project_visible ~vars:cap.private_vars sol
          | None -> assert_failure "unreachable" in
        let sol_s, proj_s =
          match run_simplex_replay "unused_result_key Simplex Stored@1M"
                  ~mode:NumLinear.Lp_with_ineqs ~pivot_budget:1_000_000
                  ~vars:cap.private_vars cap.dependent
                  (`Ok (197, 9_965, 277_198, 232_790, 0)) with
          | Some (sol, _) -> sol, project_visible ~vars:cap.private_vars sol
          | None -> assert_failure "unreachable" in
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

    "#1055: the projection check reads integer variables as rationals" >:: (fun () ->
        let x = VNam (Int_sort, "x") in
        let below k = [NumDefs.Leq (Lin (1, 1, x), k, dummy_loc)] in
        let check dependent proj =
          assert_smt_projection_equiv "x below 0 or 1/2"
            ~private_vars:VarSet.empty ~dependent ~proj in
        check (below (Cst (0, 1))) (below (Cst (0, 1)));
        assert_raises
          (OUnitTest.OUnit_failure
             "x below 0 or 1/2 SMT reverse (proj => exists priv. dep) refuted (sat)")
          (fun () -> check (below (Cst (0, 1))) (below (Cst (1, 2)))));

    "#1055: heap branch 6 choices 2 and 35 pivot in Phase I" >:: (fun () ->
        let choices = capture_heap_choices 35 in
        let check n =
          let r = List.nth choices (n - 1) in
          check_stop (Printf.sprintf "heap choice %d" n)
            ~allow_premise_row:r.NumEnv.allow_premise_row ~preserved:r.preserved
            r.input in
        check 2 ~unreduced:"8160+35 refused" [
          NumLinear.Lp_pending, 200_000,
          "143 rows, 18944 work",
          "143 rows, phase I 323 in 156 runs, phase II 387, 11897 dense, \
           8525 sparse, 4/3 bits, 31x7";
          NumLinear.Lp_with_ineqs, 200_000,
          "100 rows, 7183 work",
          "100 rows, phase I 179 in 31 runs, phase II 74, 4664 dense, \
           3327 sparse, 3/2 bits, 45x8"];
        check 35 ~unreduced:"8152+41 refused" [
          NumLinear.Lp_pending, 200_000,
          "8190+7 refused rows, 200002 work, out of fuel",
          "8190+7 refused rows, phase I 2564 in 526 runs, phase II 3295, \
           199984 dense, 152276 sparse, 6/4 bits, 47x7, out of fuel";
          NumLinear.Lp_pending, 1_000_000,
          "8188+7 refused rows, 1000000 work, out of fuel",
          "754 rows, phase I 7061 in 1485 runs, phase II 9497, 555906 dense, \
           432760 sparse, 7/6 bits, 48x7";
          NumLinear.Lp_with_ineqs, 200_000,
          "126 rows, 27948 work",
          "126 rows, phase I 355 in 49 runs, phase II 188, 11311 dense, \
           8170 sparse, 4/3 bits, 47x8"]);

    "#29: infeasible premises refute the solver call within the base's rows" >:: (fun () ->
        (* Names sort in elimination order. *)
        let cmp_v = compare in
        let cmp_w = order_rows cmp_v and cmp_m = cmp_mon cmp_v in
        let row s =
          let _, leqs, _, _ = split_flatten ~cmp_v (numeric_formula s) in
          match leqs with [w] -> w | _ -> assert_failure ("not one row: " ^ s) in
        let rows_of = List.map row in
        let premises = rows_of ["y ≤ z1"; "z1 + 1 ≤ y"; "z2 ≤ 3"; "x ≤ z2"] in
        (* The rows a solve without the early stop charges before it fails. Each
           call has a costlier contradiction that a stop could leave it with. *)
        let refuted = [
          2, ["y ≤ w"; "w ≤ 5"; "x ≤ 0"; "1 ≤ x"; "1 ≤ y"; "y ≤ z"; "z ≤ 0"];
          2, ["y ≤ w"; "w ≤ 0"; "1 ≤ y"; "y ≤ z"; "z ≤ 0"];
          4, ["y ≤ w"; "w ≤ 5"; "1 ≤ y"; "y ≤ z"; "y ≤ 2 z"; "y ≤ 3 z"; "z ≤ 0"];
          5, ["y ≤ w"; "w ≤ 5"; "1 ≤ y"; "y ≤ z"; "z ≤ z1"; "z ≤ 2 z1";
              "z ≤ 3 z1"; "z1 ≤ 0"]] in
        let check name reducer stops =
          let added, pending =
            reducer () ~cmp_m MonMap.empty (rows_of ["z1 + z2 ≤ 2 y"]) premises in
          assert_bool (name ^ " returns the refuted batch")
            ((added, pending) = NumLinear.refuted_batch);
          assert_equal ~msg:(name ^ " stops") ~printer:string_of_int 1 (stops ());
          List.iteri (fun i (limit, rows) ->
              let name = Printf.sprintf "%s, call %d" name (i + 1) in
              let before = stops () in
              (match solve ~charge:(row_charge (Some limit))
                       ~reduce_pending:(reducer ()) ~ineqn:(rows_of rows)
                       ~cmp_v ~cmp_w (fun _ -> false) with
               | _ -> assert_failure (name ^ " lost the contradiction")
               | exception Terms.Contradiction _ -> ()
               | exception Projection_limit Rows ->
                 assert_failure (name ^ " ran out of rows"));
              assert_equal ~msg:(name ^ " stops") ~printer:string_of_int
                (before + 1) (stops ()))
            refuted in
        let stats = NumLinear.make_lp_reduce_stats () in
        check "Seidel" (fun () -> seidel_reducer ~stats NumLinear.Lp_with_ineqs)
          (fun () -> stats.infeasible_stops);
        let stats = RationalSimplex.make_stats () in
        check "simplex" (fun () -> simplex_reducer ~stats NumLinear.Lp_with_ineqs)
          (fun () -> stats.reduce.infeasible_stops));

    "#29: a stronger premise drops a row without an LP query" >:: (fun () ->
        let cmp_v = compare in
        let cmp_m = cmp_mon cmp_v in
        let row s =
          let _, leqs, _, _ = split_flatten ~cmp_v (numeric_formula s) in
          List.hd leqs in
        (* The duplicate check remembers only rows that may be premises, so it
           misses a weak row that comes before the stronger one. *)
        let weak = row "x ≤ 3" and strong = row "x ≤ 2" in
        let allow_premise_row w = w != weak in
        let mode = NumLinear.Lp_with_ineqs and pivot_budget = 1_000 in
        let check name (reducer : NumLogic.proj_reducer)
            (stats : NumLinear.lp_reduce_stats) =
          let added, pending = reducer ~cmp_m MonMap.empty [weak; strong] [] in
          assert_bool (name ^ " keeps the stronger row alone")
            ((added, pending) = ([strong], []));
          assert_equal ~msg:(name ^ " LP drops") ~printer:string_of_int
            1 stats.lp_dropped_new;
          assert_equal ~msg:(name ^ " LP queries") ~printer:string_of_int
            0 stats.lp_queries in
        let stats = NumLinear.make_lp_reduce_stats () in
        check "Seidel" (NumLinear.make_pending_reducer ~mode ~pivot_budget
                          ~allow_premise_row ~stats ()) stats;
        let stats = RationalSimplex.make_stats () in
        check "simplex" (RationalSimplex.make_pending_reducer ~mode ~pivot_budget
                           ~allow_premise_row ~stats ()) stats.reduce);

    "#29: both reducers stop at infeasible premises on heap branch 6" >:: (fun () ->
        let replayed = List.mapi (fun i (r : NumEnv.region_solve) ->
            let name = Printf.sprintf "heap choice %d" (i + 1) in
            let allow_premise_row = r.allow_premise_row in
            let run reduce_pending =
              let used = ref 0 in
              match replay ~used ~reduce_pending r.input with
              | result -> Some result, !used
              | exception Terms.Contradiction _ -> None, !used in
            let seidel = NumLinear.make_lp_reduce_stats () in
            let simplex = RationalSimplex.make_stats () in
            let by_seidel, seidel_rows =
              run (seidel_reducer ~allow_premise_row ~stats:seidel
                     NumLinear.Lp_with_ineqs)
            and by_simplex, simplex_rows =
              run (simplex_reducer ~allow_premise_row ~stats:simplex
                     NumLinear.Lp_with_ineqs) in
            let show = Option.fold ~none:"contradiction" ~some:show_rows in
            assert_equal ~msg:name ~printer:Fun.id (show by_seidel) (show by_simplex);
            let proj = match by_simplex with
              | Some (`Ok (_, solved)) -> formula_of_state solved
              | Some (`Limit _) -> assert_failure (name ^ " hit the row limit")
              | None -> [NumDefs.Leq (Cst (1, 1), Cst (0, 1), dummy_loc)] in
            let given = input_formula r.input in
            assert_smt_projection_equiv name ~private_vars:VarSet.empty
              ~dependent:given ~proj;
            let live = by_simplex <> None in
            if live then assert_smt_satisfiable name given;
            live, (seidel, seidel_rows), (simplex, simplex_rows))
            (capture_heap_choices 64) in
        let totals live =
          let choices = List.filter (fun (l, _, _) -> l = live) replayed in
          let sum f = List.fold_left (fun n choice -> n + f choice) 0 choices in
          Printf.sprintf
            "%d choices, Seidel %d rows, %d work, %d out of fuel, %d stopped, \
             simplex %d rows, %d dense, %d out of fuel, %d stopped, \
             phase I %d in %d runs, phase II %d"
            (List.length choices)
            (sum (fun (_, (_, rows), _) -> rows))
            (sum (fun (_, (s, _), _) -> s.NumLinear.pivots))
            (sum (fun (_, (s, _), _) -> s.NumLinear.budget_exhausted))
            (sum (fun (_, (s, _), _) -> s.NumLinear.infeasible_stops))
            (sum (fun (_, _, (_, rows)) -> rows))
            (sum (fun (_, _, (x, _)) -> x.RationalSimplex.reduce.pivots))
            (sum (fun (_, _, (x, _)) -> x.RationalSimplex.reduce.budget_exhausted))
            (sum (fun (_, _, (x, _)) -> x.RationalSimplex.reduce.infeasible_stops))
            (sum (fun (_, _, (x, _)) -> x.RationalSimplex.phase1_pivots))
            (sum (fun (_, _, (x, _)) -> x.RationalSimplex.phase1_runs))
            (sum (fun (_, _, (x, _)) -> x.RationalSimplex.phase2_pivots)) in
        assert_equal ~printer:Fun.id
          "28 choices, Seidel 2019 rows, 542706 work, 0 out of fuel, 0 stopped, \
           simplex 2019 rows, 200904 dense, 0 out of fuel, 0 stopped, \
           phase I 8433 in 1189 runs, phase II 2145" (totals true);
        assert_equal ~printer:Fun.id
          "36 choices, Seidel 1123 rows, 161763 work, 0 out of fuel, 22 stopped, \
           simplex 675 rows, 31791 dense, 0 out of fuel, 33 stopped, \
           phase I 1518 in 177 runs, phase II 155" (totals false));

    "#1055: validation stops of the exact FFT control" >:: (fun () ->
        check_validation_stops "liquid_fft_full_asserted_exact" [
          ("8067+176 refused", [
              NumLinear.Lp_pending, 200_000,
              "194 rows, 25705 work",
              "194 rows, phase I 626 in 211 runs, phase II 925, 22188 dense, \
               17366 sparse, 8/7 bits, 22x8";
              NumLinear.Lp_with_ineqs, 200_000,
              "40 rows, 12543 work",
              "40 rows, phase I 179 in 33 runs, phase II 91, 8260 dense, \
               6525 sparse, 6/5 bits, 53x16"]);
          ("8159+60 refused", [
              NumLinear.Lp_pending, 200_000,
              "337 rows, 147673 work",
              "337 rows, phase I 1617 in 576 runs, phase II 2750, 74280 dense, \
               61110 sparse, 10/9 bits, 37x11";
              NumLinear.Lp_with_ineqs, 200_000,
              "54 rows, 9045 work",
              "54 rows, phase I 80 in 16 runs, phase II 147, 11961 dense, \
               8891 sparse, 6/7 bits, 72x29"])]);

    "#1055: validation stops of the existential FFT control" >:: (fun () ->
        check_validation_stops "liquid_fft_full_asserted_existential_floor" [
          ("8180+21 refused", [
              NumLinear.Lp_pending, 200_000,
              "1234 rows, 200001 work, out of fuel",
              "216 rows, phase I 1427 in 484 runs, phase II 2559, 67149 dense, \
               55398 sparse, 10/10 bits, 44x14";
              NumLinear.Lp_with_ineqs, 200_000,
              "141 rows, 190496 work",
              "141 rows, phase I 575 in 144 runs, phase II 693, 50635 dense, \
               35565 sparse, 8/9 bits, 70x25"]);
          ("7618+714 refused", [
              NumLinear.Lp_pending, 200_000,
              "303 rows, 106335 work",
              "303 rows, phase I 1272 in 471 runs, phase II 1731, 48314 dense, \
               41314 sparse, 9/10 bits, 26x10";
              NumLinear.Lp_with_ineqs, 200_000,
              "33 rows, 5736 work",
              "33 rows, phase I 235 in 20 runs, phase II 12, 9230 dense, \
               8257 sparse, 7/7 bits, 47x22"])]);
  ]
