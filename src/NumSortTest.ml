(** Tests for the native numeric sort ({!Invargent_search.NumSort}),
    environment ({!Invargent_search.NumEnv}), substitution ({!Invargent_search.NumSubst}),
    pruning ({!Invargent_search.NumPrune}), and {!NumDefs.is_integral_atom} (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open OUnit
open Defs
open NumDefs
open Invargent_search

module N = SearchWiring.Native_num_sort

let loc = dummy_loc
let at k = { dummy_loc with
             beg_pos = { Lexing.dummy_pos with pos_cnum = k };
             end_pos = { Lexing.dummy_pos with pos_cnum = k + 1 } }

let iv name = VNam (Int_sort, name)
let rv name = VNam (Num_sort, name)
let vterm v = Lin (1, 1, v)

let parse_num_formula str =
  let lexbuf = Lexing.from_string str in
  let phi = Parser.formula Lexer.token lexbuf in
  NumLogic.sort_formula phi

let q_of_order ~unis order =
  let rank v = Option.value ~default:max_int (List.assoc_opt v order) in
  {
    empty_q with
    uni_v = (fun v -> List.mem v unis);
    cmp_v = (fun a b ->
        if a = b then Same_quant
        else
          let ra = rank a and rb = rank b in
          if ra < rb then Left_of
          else if ra > rb then Right_of
          else Same_quant);
  }

let formula_str f = Terms.pr_to_str NumDefs.pr_formula f
let state_str st =
  Terms.pr_to_str NumLogic.pr_state st ^ "|" ^ formula_str (NumLogic.formula_of_state st)

let subst_str sb =
  VarMap.bindings sb
  |> List.map (fun (v, (t, lc)) ->
      Printf.sprintf "%s:=%s@%s" (var_str v) (Terms.pr_to_str Terms.pr_ty t)
        (Terms.pr_to_str pr_loc lc))
  |> String.concat ";"

let assert_same_formula msg f1 f2 =
  assert_equal ~msg ~printer:formula_str f1 f2

let assert_equiv msg f1 f2 =
  assert_bool (msg ^ ": f1 => f2")
    (NumLogic.implies_cnj (NumLogic.satisfiable_exn f1) f2);
  assert_bool (msg ^ ": f2 => f1")
    (NumLogic.implies_cnj (NumLogic.satisfiable_exn f2) f1)

let core_tests =
  let i = iv "i" and j = iv "j" in
  [
    "sort_formula, of_homogeneous, and project conversions stay distinct" >:: (fun () ->
      let a_num = Leq (vterm i, vterm j, at 1) in
      let eq_num = Terms.Eqty (Terms.TVar i, Terms.TVar j, at 2) in
      let eq_ty = Terms.Eqty (Terms.TVar (VNam (Type_sort, "a")),
                              Terms.TVar (VNam (Type_sort, "b")), at 3) in
      let mixed = [Terms.A (Terms.Num_atom a_num); eq_num; eq_ty] in
      assert_same_formula "sort_formula keeps only boxed Num_atom"
        [a_num] (N.sort_formula mixed);
      assert_same_formula "project keeps boxed atoms and numeric Eqty in encounter order"
        [a_num; Eq (vterm i, vterm j, at 2)] (N.project mixed);
      assert_same_formula "of_homogeneous converts homogeneous numeric formulas"
        [a_num; Eq (vterm i, vterm j, at 2)]
        (N.of_homogeneous [Terms.A (Terms.Num_atom a_num); eq_num]);
      let crashed =
        try ignore (N.of_homogeneous mixed); false
        with Assert_failure _ -> true in
      assert_bool "of_homogeneous must assert on mixed formulas" crashed);
  ]

let r3_min_int_tests =
  let i = iv "i" and j = iv "j" and k = iv "k" in
  let vi = vterm i and vj = vterm j and vk = vterm k in
  let offset = string_of_int min_int in
  let bound = Lin (min_int, 1, j) and moved = Lin (min_int, 1, k) in
  let negate_j = nsubst_atom (VarMap.singleton j (Lin (-1, 1, k))) in
  [
    "R3: native separate_subst retains min_int equations when solved RHS exceeds max_int" >:: (fun () ->
      List.iter (fun (source, keep) ->
          let input = parse_num_formula source in
          List.iter (fun apply ->
              let sb_n, res_n = N.separate_subst empty_q ~bvs:(vars_of_list [i; j]) ~keep ~apply input in
              assert_bool "equation stays out of substitution" (VarMap.is_empty sb_n);
              assert_equal ~printer:string_of_int 1 (List.length res_n);
              assert_equiv source res_n input)
            [false; true])
        ["i + " ^ offset ^ " = j", VarSet.singleton j;
         "j*k + " ^ offset ^ " = i", VarSet.empty]);

    "R3: native separate_subst repivots through oversized intermediate coefficients" >:: (fun () ->
      let c = max_int - max_int mod 3 in
      let input = parse_num_formula
          (Printf.sprintf "z1 = x + -y + -w + -%d ∧ z2 = y + -2 x ∧ z3 = w + -y" c) in
      let bvs = vars_of_list (List.map rv ["z1"; "z2"; "z3"]) in
      let sb_n, res_n = N.separate_subst empty_q ~bvs ~apply:true input in
      assert_equal ~printer:string_of_int 3 (VarMap.cardinal sb_n);
      assert_equal ~printer:string_of_int 0 (List.length res_n);
      TestFixtures.assert_subst_equiv "repivoted substitution" input sb_n res_n);

    "R3: native transitive_cl preserves min_int signs without wraparound" >:: (fun () ->
      let cases = [
        [Leq (Add [vi; Cst (min_int, 1)], vj, loc)];
        [Leq (vi, Add [vj; Cst (min_int, 1)], loc)];
        [Leq (Add [vi; Cst (max_int, 1)], vj, loc); Leq (Add [vj; Cst (1, 1)], vk, loc)];
        [Leq (vi, Add [vj; Cst (max_int, 1)], loc); Leq (vj, Add [vk; Cst (1, 1)], loc)];
        [Eq (Add [vi; Cst (min_int, 1)], vj, loc)];
        [Eq (Add [vj; Cst (min_int, 1)], vi, loc)];
        [Leq (Add [vi; Cst (min_int, 3)], vj, loc)];
        [Leq (vi, Add [vj; Cst (min_int, 3)], loc)];
      ] in
      List.iteri (fun idx inp ->
          let out_n = N.transitive_cl empty_q inp in
          assert_equiv (Printf.sprintf "tcl min_int %d" idx) inp out_n)
        cases);

    "#768: native solved_form moves a sign-reversed min_int across the inequality" >:: (fun () ->
      let source = "j = -k ∧ i ≤ " ^ offset ^ " j" in
      let input = parse_num_formula source in
      let sb, rem = N.solved_form empty_q ~keep:(VarSet.singleton k)
          ~bvs:(vars_of_list [i; j; k]) input in
      assert_equal ~printer:formula_str [Eq (vj, Lin (-1, 1, k), loc)]
        (replace_loc loc (NumLogic.sort_of_subst sb));
      assert_equal ~printer:formula_str [Leq (Add [vi; moved], Cst (0, 1), loc)]
        (replace_loc loc rem);
      TestFixtures.assert_subst_equiv source input sb rem);

    "#768: nsubst_atom moves a sign-reversed min_int from the right" >:: (fun () ->
      let lc = at 17 in
      assert_equal (Leq (Add [vi; moved], Cst (0, 1), lc)) (negate_j (Leq (vi, bound, lc))));

    "#768: nsubst_atom moves a sign-reversed min_int from the left" >:: (fun () ->
      let lc = at 19 in
      assert_equal (Leq (Cst (0, 1), Add [vi; moved], lc)) (negate_j (Leq (bound, vi, lc))));

    "#768: nsubst_atom moves only the overflowing summand of an equation" >:: (fun () ->
      let subst = nsubst_atom (VarMap.singleton j (Add [Lin (-1, 1, k); Cst (1, 1)])) in
      assert_equal (Eq (Add [vi; moved], Cst (min_int, 1), loc))
        (subst (Eq (vi, bound, loc))));

    "#768: nsubst_atom moves a product only for an odd number of sign reversals" >:: (fun () ->
      let x = vterm (rv "x") in
      let subst factors = negate_j (Leq (vi, Mul factors, loc)) in
      assert_equal (Leq (Add [vi; Mul [moved; x]], Cst (0, 1), loc))
        (subst [bound; x]);
      assert_equal (Leq (vi, Mul [moved; moved], loc))
        (subst [bound; bound]);
      assert_equal (Leq (vi, Mul [diff vi moved; x], loc))
        (subst [Add [vi; bound]; x]));

    "#768: nsubst_atom preserves coefficient overflow diagnostics" >:: (fun () ->
      List.iter (fun scale ->
          TestFixtures.assert_overflow (fun () ->
              nsubst_atom (VarMap.singleton j (Lin (scale, 1, k)))
                (Leq (vi, bound, loc))))
        [2; -2];
      List.iter (fun atom ->
          TestFixtures.assert_overflow (fun () -> negate_j atom))
        [Opti (vi, bound, loc); Subopti (vi, bound, loc)]);

    "#789: a required equation retains a doubled coefficient outside the substitution" >:: (fun () ->
      let l = iv "l" in
      let input = parse_num_formula ("l = 2 k ∧ k = " ^ string_of_int max_int ^ " i") in
      let bvs = vars_of_list [i; k; l] in
      let check (sb, rem) =
        assert_bool "the doubled coefficient stays in the residual" (not (VarMap.mem l sb));
        TestFixtures.assert_subst_equiv "doubled coefficient" input sb rem in
      check (N.solved_form empty_q ~keep:VarSet.empty ~bvs input);
      check (N.separate_subst empty_q ~keep:VarSet.empty ~apply:true input));

    "#664: solved_form limits oversized rows and disjelim preserves min_int answers" >:: (fun () ->
      let l = iv "l" and m = iv "m" and n = iv "n" in
      let min_s = string_of_int min_int and max_s = string_of_int max_int in
      let check_disj label ~target_vs ~preserve ~param_bvs source =
        let br = parse_num_formula source in
        let bvs = VarSet.union target_vs param_bvs in
        match N.disjelim empty_q ~previous:[] ~target_vs ~preserve ~bvs ~param_bvs
                ~guess:false ~initstep:false [[], br; [], br] with
        | Error (exn, _) ->
          assert_failure (label ^ ": disjelim failed: " ^ Printexc.to_string exn)
        | Ok (_, _, ans, regions) ->
          assert_equal ~msg:(label ^ ": projected region count")
            ~printer:string_of_int 2 (List.length regions);
          assert_equiv (label ^ ": disjelim answer") br ans in
      let ijk = vars_of_list [i; j; k] in
      let ijkl = vars_of_list [i; j; k; l] in
      check_disj "monomial overflow j = 2 k ∧ i <= min_int * j"
        ~target_vs:ijk ~preserve:ijk ~param_bvs:VarSet.empty
        ("j = 2 k ∧ i ≤ " ^ min_s ^ " j");
      check_disj "constant overflow j = k + 2 ∧ i <= min_int * j"
        ~target_vs:ijk ~preserve:ijk ~param_bvs:VarSet.empty
        ("j = k + 2 ∧ i ≤ " ^ min_s ^ " j");
      check_disj "sign reversal j = -k ∧ i <= min_int * j"
        ~target_vs:(vars_of_list [i; j]) ~preserve:ijk
        ~param_bvs:(VarSet.singleton k)
        ("j = -k ∧ i ≤ " ^ min_s ^ " j");
      check_disj "residual equation overflow j = 2 k ∧ l + min_int * j = min_int * i"
        ~target_vs:ijkl ~preserve:ijkl ~param_bvs:VarSet.empty
        ("j = 2 k ∧ l + " ^ min_s ^ " j = " ^ min_s ^ " i");
      (* Three maximal summands exceed the two available in a residual. *)
      let assert_solved_overflow label bvs source =
        let inp = parse_num_formula source in
        match N.solved_form empty_q ~keep:VarSet.empty ~bvs inp with
        | _ -> assert_failure (label ^ ": expected coefficient overflow in solved_form")
        | exception Coefficient_overflow _ -> () in
      let check_residual source =
        let inp = parse_num_formula source in
        let check (sb, rem) =
          (* [no_csts] can publish an alias between equal constants. *)
          assert_bool "only aliases enter the substitution"
            (VarMap.for_all (fun _ (t,_) ->
                 match NumLogic.num_of t with Lin (1,1,_) -> true | _ -> false) sb);
          assert_bool "the constant stays in the residual" (rem <> []);
          TestFixtures.assert_subst_equiv source inp sb rem in
        check (N.solved_form empty_q ~keep:VarSet.empty ~bvs:(fvs_formula inp) inp);
        check (N.separate_subst empty_q ~keep:VarSet.empty ~apply:true inp) in
      List.iter check_residual
        ["1/2 = " ^ min_s ^ " x";
         "2/3 = " ^ min_s ^ " y ∧ y = x";
         "y = x ∧ 1/2 ≤ " ^ min_s ^ " x ∧ " ^ min_s ^ " x ≤ 1/2"];
      assert_solved_overflow "unrelated oversized integer l = 3 k ∧ k = max_int * i"
        (vars_of_list [i; k; l]) ("l = 3 k ∧ k = " ^ max_s ^ " i");
      let bvs_ext = vars_of_list [i; j; k; l; m; n] in
      assert_solved_overflow "undirected Opti min|max(l, m)"
        bvs_ext ("j = 2 k ∧ i ≤ " ^ min_s ^ " j ∧ l = m + n ∧ min|max(l, m)");
      assert_solved_overflow "undirected Subopti min||max(l, m)"
        bvs_ext ("j = 2 k ∧ i ≤ " ^ min_s ^ " j ∧ l = m + n ∧ min||max(l, m)");
      let assert_sep_overflow label source =
        let inp = parse_num_formula source in
        match N.separate_subst empty_q ~keep:VarSet.empty ~apply:true inp with
        | _ -> assert_failure (label ^ ": expected coefficient overflow")
        | exception Coefficient_overflow _ -> () in
      assert_sep_overflow "unrelated oversized integer l = 3 k ∧ k = max_int * i"
        ("l = 3 k ∧ k = " ^ max_s ^ " i"));

    "#959: native separate_subst, solved_form, and disjelim handle fractional min_int equations" >:: (fun () ->
      let min_s = string_of_int min_int and max_s = string_of_int max_int in
      let x = rv "x" and y = rv "y" in
      let xy = vars_of_list [x; y] in
      let check_sep source =
        let inp = parse_num_formula source in
        let check (sb, rem) = TestFixtures.assert_subst_equiv source inp sb rem in
        check (N.solved_form empty_q ~keep:VarSet.empty ~bvs:(fvs_formula inp) inp);
        List.iter (fun apply ->
            check (N.separate_subst empty_q ~keep:VarSet.empty ~apply inp);
            check (N.separate_subst empty_q ~keep:xy ~apply inp))
          [false; true] in
      List.iter check_sep
        ["z = x - y ∧ 1/2 = " ^ min_s ^ " z";
         "z = x - y ∧ 1/2 ≤ " ^ min_s ^ " z ∧ " ^ min_s ^ " z ≤ 1/2";
         "z = 2 x - 2 y ∧ 1/2 = " ^ min_s ^ " z";
         "z = 2 x - 2 y ∧ 1/2 ≤ " ^ min_s ^ " z ∧ " ^ min_s ^ " z ≤ 1/2";
         (* #1030: a cycle of three bounds binds [z] as an equation does. *)
         "z ≤ w ∧ w ≤ 2 x - 2 y ∧ 2 x - 2 y ≤ z ∧ 1/2 = " ^ min_s ^ " z"];
      (* An unpublishable fractional reconstruction raises the overflow in
         both separation modes and in disjelim, for [Search] to locate. *)
      let blocked =
        parse_num_formula ("z = 2 x - 2 y ∧ 1/" ^ max_s ^ " = " ^ min_s ^ " z") in
      List.iter (fun apply ->
          TestFixtures.assert_overflow
            (fun () -> ignore (N.separate_subst empty_q ~keep:xy ~apply blocked)))
        [false; true];
      let guard = parse_num_formula "0 ≤ y" and opp = parse_num_formula "y ≤ 0" in
      TestFixtures.assert_overflow (fun () ->
          ignore (N.disjelim empty_q ~previous:[] ~target_vs:xy ~preserve:xy ~bvs:xy ~param_bvs:xy
                    ~guess:false ~initstep:false [[], blocked @ guard; [], blocked @ opp])));

    "#959: negative-premise simplification ignores blocked fractional overflow in dead cell" >:: (fun () ->
      let min_s = string_of_int min_int and max_s = string_of_int max_int in
      let settings = SearchWiring.settings_of_globals () in
      let bvs = VarSet.empty in
      let q = { empty_q with uni_v = (fun _ -> false) } in
      let dead_neg =
        parse_num_formula
          ("z = 2 x - 2 y ∧ 1/" ^ max_s ^ " = " ^ min_s ^ " z ∧ 0 ≤ x ∧ x ≤ -1") in
      let call = {
        Sort.bvs; rigid_params = VarSet.empty; under_contract = false; xbvs = [];
        orig_ren = Hashtbl.create 4; b_of_v = (fun v -> v);
        upward_of = (fun _ _ -> false);
        nonparam_vars = VarSet.empty; allow_fractional = (fun _ -> false);
        round = 0; trace_site = "test"; recover_caller = false;
        dissociate = false; neg_before_abd = true; settle_types = Fun.id; any_negatives = true;
      } in
      let brs = [true, [], parse_num_formula "0 ≤ i", parse_num_formula "0 ≤ i"] in
      let negatives = [Sort.{ cell = dead_neg; premise = dead_neg; loc }] in
      match N.abd ~settings q call ~discard:[] ~negatives brs with
      | Ok ((_, ans), _) -> assert_equal [] ans
      | Error (exn, _) ->
        assert_failure ("expected dead negative cell to be discarded, got " ^ Printexc.to_string exn));
  ]

let r6_integrality_tests =
  let n = iv "n" and x = rv "x" in
  [
    "R6: NumDefs.is_integral_atom handles normalized sums, mixed sorts, extrema, and expansion limits" >:: (fun () ->
      let unnorm_int = Eq (Add [Lin (1, 2, n); Lin (1, 2, n)], Cst (1, 1), loc) in
      assert_bool "unnormalized 1/2 n + 1/2 n = 1 is integral"
        (NumDefs.is_integral_atom unnorm_int);
      let frac_int = Eq (Lin (1, 2, n), Cst (1, 1), loc) in
      assert_bool "1/2 n = 1 is not integral"
        (not (NumDefs.is_integral_atom frac_int));
      let mixed_sort = Leq (Lin (1, 1, x), Lin (1, 1, n), loc) in
      assert_bool "unit-coefficient Num_sort row x <= n is not integral under integer_poly"
        (not (NumDefs.is_integral_atom mixed_sort));
      assert_bool "Opti is not integral"
        (not (NumDefs.is_integral_atom (Opti (Lin (1, 1, n), Cst (0, 1), loc))));
      assert_bool "Subopti is not integral"
        (not (NumDefs.is_integral_atom (Subopti (Lin (1, 1, n), Cst (0, 1), loc))));
      (* Oversized 65x65 product fails closed to false without raising. *)
      let xs = List.init 65 (fun k -> Lin (1, 1, rv (Printf.sprintf "x%d" k))) in
      let ys = List.init 65 (fun k -> Lin (1, 1, rv (Printf.sprintf "y%d" k))) in
      let big_prod = Mul [Add xs; Add ys] in
      let big_atom = Eq (Lin (1, 1, rv "z"), big_prod, loc) in
      assert_bool "65x65 expansion limit fails closed to false"
        (not (NumDefs.is_integral_atom big_atom)));
  ]

let wrapper_and_routing_tests =
  let i = iv "i" and j = iv "j" in
  [
    "satisfiable_sorted returns false on rational contradiction under tight search_max_rows" >:: (fun () ->
      let events = ref [] in
      let tight_env max_rows () = {
        NumEnv.default_env with
        knobs = { NumEnv.default_knobs with search_max_rows = max_rows };
        on_event = (fun ev -> events := ev :: !events);
      } in
      let module Tight_zero = NumSort.Make (NumLogic) (struct let env = tight_env 0 end) in
      let module Tight_one = NumSort.Make (NumLogic) (struct let env = tight_env 1 end) in
      (* Rational contradiction: 0 <= i /\ i <= -1. Under max_rows=0, the bounded
         sorted check exhausts its row cap and falls back to true, so returning
         false requires the unbounded rational precheck. *)
      let unsat = [Leq (Cst (0, 1), vterm i, loc); Leq (vterm i, Cst (-1, 1), loc)] in
      assert_bool "bounded satisfiable_sorted with max_rows=0 falls back to true"
        (NumLogic.satisfiable_sorted ~max_rows:0 unsat);
      assert_bool "rational precheck catches contradiction despite max_rows=0"
        (not (Tight_zero.satisfiable_sorted unsat));
      (* Labelled satisfiable with search_max_rows=1 hitting row cap returns
         Aux.Left Sort.Charge_limit and emits Limit event. *)
      let many_pairs =
        [Leq (Cst (0, 1), vterm i, loc); Leq (Cst (1, 1), vterm i, loc);
         Leq (vterm i, vterm j, loc); Leq (vterm i, Add [vterm j; Cst (1, 1)], loc);
         Leq (vterm j, Cst (5, 1), loc)] in
      (match Tight_one.satisfiable ~charge_label:"test.arm" many_pairs with
       | Aux.Left Sort.Charge_limit -> ()
       | Aux.Left exn ->
         assert_failure ("expected Sort.Charge_limit, got " ^ Printexc.to_string exn)
       | Aux.Right _ ->
         assert_failure "expected row cap to trip with search_max_rows=1");
      assert_bool "Limit event emitted for test.arm"
        (List.exists (function
             | NumEnv.Limit { check = "test.arm"; limit = 1; _ } -> true
             | _ -> false) !events));

    "Prim : Sort.NUM routes uncharged satisfiable, satisfiable_sorted, and implies_cnj" >:: (fun () ->
      let sat_calls = ref 0 and impl_calls = ref 0 in
      let module Counting_prim : Sort.NUM
        with type state = NumLogic.state
         and type size_limit = NumDefs.size_limit = struct
        type state = NumLogic.state
        let empty_state = NumLogic.empty_state
        type size_limit = NumDefs.size_limit
        exception Projection_limit = NumLogic.Projection_limit
        exception Nonlinear_elimination = NumLogic.Nonlinear_elimination
        let satisfiable ?max_rows ?round_int ?state f =
          incr sat_calls;
          NumLogic.satisfiable ?max_rows ?round_int ?state f
        let implies_cnj ?max_rows ?round_int st f =
          incr impl_calls;
          NumLogic.implies_cnj ?max_rows ?round_int st f
        let project_exists = NumLogic.project_exists
      end in
      let module Routed = NumSort.Make (Counting_prim) (struct
          let env () = NumEnv.default_env
        end) in
      let f = parse_num_formula "0 <= i ∧ i <= j" in
      let st = match Routed.satisfiable f with
        | Aux.Right s -> s
        | Aux.Left _ -> assert_failure "expected sat" in
      assert_equal ~printer:string_of_int 1 !sat_calls;
      assert_bool "implies_cnj holds" (Routed.implies_cnj st (parse_num_formula "0 <= j"));
      assert_equal ~printer:string_of_int 1 !impl_calls;
      assert_bool "satisfiable_sorted holds" (Routed.satisfiable_sorted f);
      assert_equal ~printer:string_of_int 2 !sat_calls;
      (* Uncharged negation_elim decisions (scoring, exclusion, fractional margin)
         also route through Prim.satisfiable and Prim.implies_cnj. *)
      let sat_before = !sat_calls and impl_before = !impl_calls in
      let live_half = [NumLogic.satisfiable_exn (parse_num_formula "2 i = 1")] in
      let neg_res =
        Routed.negation_elim empty_q ~bvs:VarSet.empty ~upward_of:(fun _ _ -> false)
          ~verif_cns:live_half [parse_num_formula "i <= 0", loc] in
      assert_bool "Routed.negation_elim synthesized guard preserving 2i = 1" (neg_res <> []);
      assert_bool "Routed.negation_elim called Prim.satisfiable" (!sat_calls > sat_before);
      assert_bool "Routed.negation_elim called Prim.implies_cnj" (!impl_calls > impl_before);
      (* Uncharged abd decisions (negative filtering, subopti trimming, revalidation)
         also route through Prim.satisfiable and Prim.implies_cnj. *)
      let sat_before_abd = !sat_calls and impl_before_abd = !impl_calls in
      let call : Sort.abd_call = {
        bvs = vars_of_list [i];
        rigid_params = VarSet.empty; under_contract = false;
        xbvs = [];
        orig_ren = Hashtbl.create 0;
        b_of_v = Fun.id;
        upward_of = (fun _ _ -> false);
        nonparam_vars = VarSet.empty;
        allow_fractional = (fun _ -> false);
        round = 2;
        trace_site = "test";
        recover_caller = false;
        dissociate = false;
        any_negatives = true;
        neg_before_abd = true; settle_types = Fun.id;
      } in
      let settings = SearchWiring.settings_of_globals () in
      (match Routed.abd ~settings empty_q call ~discard:[]
               ~negatives:[Sort.{cell = parse_num_formula "i <= 0"; premise = []; loc}]
               [true, [], parse_num_formula "1 <= i", parse_num_formula "1 <= i"] with
       | Ok _ -> ()
       | Error (e, _) -> assert_failure ("Routed.abd failed: " ^ Printexc.to_string e));
      assert_bool "Routed.abd called Prim.satisfiable" (!sat_calls > sat_before_abd);
      assert_bool "Routed.abd called Prim.implies_cnj" (!impl_calls > impl_before_abd));

    "independent make_cmp_with_clone preserves partial order" >:: (fun () ->
      let a = iv "i" and b = iv "j" and c = iv "k" in
      (* Acyclic partial order [k Left_of i] with incomparable [j] and "i" < "j" < "k":
         arrival orders [i; j; k] and [j; k; i] give opposite comparisons for (i, j). *)
      let q_po = {
        empty_q with
        cmp_v = (fun x y ->
            if x = y then Same_quant
            else if x = c && y = a then Left_of
            else if x = a && y = c then Right_of
            else Same_quant);
      } in
      let cmp1, clone = NumLogic.make_cmp_with_clone q_po in
      let cmp2 = clone () in
      ignore (List.sort cmp1 [a; b; c]);
      ignore (List.sort cmp2 [b; c; a]);
      assert_bool "independent arrival orders diverge on incomparable pair (i, j)"
        (cmp1 a b * cmp2 a b < 0);
      let cmp3 = clone () in
      assert_equal ~printer:string_of_int (cmp1 a b) (cmp3 a b));

    "#1363: a projection keeps its own variable out of the search's order" >:: (fun () ->
      let open NumLogic in
      let i = iv "i" and j = iv "j" and k = iv "k" and h = iv "h" in
      (* The search's order remembers each variable that it compares. *)
      let cmp_v x y =
        List.iter (fun v ->
            assert_bool (var_str v ^ " reaches the order") (List.mem v [i; j; k; h])) [x; y];
        compare x y in
      let env = NumEnv.default_env in
      (* The row [x <= y]. *)
      let leq x y =
        let one = Num.num_of_int 1 in
        norm_w ~cmp_v ([Coord.of_var x, one; Coord.of_var y, Num.minus_num one],
                       Num.num_of_int 0, dummy_loc) in
      let same = List.equal (equal_w ~cmp_v) in
      assert_bool "j <= h follows from i <= h and j <= i"
        (same [leq j i] (NumCands.projected_goal_bounds env ~cmp_v ~hidden:((=) h)
                           ~eqn:[] ~ineqn:[leq i h] (leq j h)));
      let bounds = NumCands.projected_goal_bounds env ~cmp_v ~hidden:((=) h)
          ~eqn:[] ~ineqn:[leq i h; leq k h] (leq j h) in
      assert_equal ~msg:"one bound from each premise" ~printer:string_of_int 2 (List.length bounds);
      List.iter (fun row ->
          assert_bool "j <= h follows from k <= h and j <= k too"
            (List.exists (equal_w ~cmp_v row) bounds)) [leq j i; leq j k];
      let tried = ref [] in
      ignore (NumCands.try_projected_subopti env ~spend_first:ignore ~cmp_v
                ~qcmp_v:(fun _ _ -> Same_quant) ~uni_v:((=) h) ~bvs:VarSet.empty
                ~eqs_acc0:MonMap.empty ~d_eqn':[] ~d_ineqn':[leq i h]
                ~try_trans_a:(fun a -> tried := a :: !tried) (leq j h, leq k h));
      List.iter (fun row ->
          assert_bool "one of j <= h and k <= h follows from either row"
            (List.exists (function Leq_w w -> equal_w ~cmp_v row w | _ -> false) !tried))
        [leq j i; leq k i]);

    "knob plumbing: non-default strong_int_pruning and drop_csts" >:: (fun () ->
      let guard = parse_num_formula "0 ≤ j ∧ j ≤ 1 ∧ 0 ≤ k ∧ k ≤ 1 ∧ 0 ≤ n ∧ n ≤ 1" in
      let goal = parse_num_formula "n = max(j, k)" in
      let rat_guard = parse_num_formula "0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1" in
      let rat_goal = parse_num_formula "x = max(y, z)" in
      let saved_sip = !SearchConfig.strong_int_pruning in
      Fun.protect ~finally:(fun () -> SearchConfig.strong_int_pruning := saved_sip) (fun () ->
          SearchConfig.strong_int_pruning := false;
          let r_off = N.prune_redundant empty_q ~guard ~initstep:true goal in
          assert_bool "strong_int_pruning=false keeps integer extremum equality"
            (r_off <> []);
          SearchConfig.strong_int_pruning := true;
          let r_on = N.prune_redundant empty_q ~guard ~initstep:true goal in
          assert_equal ~msg:"strong_int_pruning=true prunes integer extremum equality within unit margin"
            ~printer:(Terms.pr_to_str NumDefs.pr_formula) [] r_on;
          let r_rat = N.prune_redundant empty_q ~guard:rat_guard ~initstep:true rat_goal in
          assert_bool "strong_int_pruning=true still keeps rational extremum equality"
            (r_rat <> []));
      let f_cst = parse_num_formula "i = 0 ∧ i <= j" in
      let saved_dc = !SearchConfig.drop_csts in
      Fun.protect ~finally:(fun () -> SearchConfig.drop_csts := saved_dc) (fun () ->
          SearchConfig.drop_csts := false;
          let sb_n, _ = N.solved_form empty_q ~keep:VarSet.empty ~bvs:(VarSet.singleton i) f_cst in
          assert_bool "drop_csts=false retains constant binding i := 0" (VarMap.mem i sb_n);
          SearchConfig.drop_csts := true;
          let sb_drop, _ = N.solved_form empty_q ~keep:VarSet.empty ~bvs:(VarSet.singleton i) f_cst in
          assert_bool "drop_csts=true drops constant binding i := 0" (not (VarMap.mem i sb_drop))));

    "converge marks supplier_pass reached and does not consult the selection" >:: (fun () ->
      let k = iv "k" in
      let arm1 = Add [Lin (1, 1, k); Cst (-1, 1)] in
      let c1 = [Subopti (arm1, Add [Lin (1, 1, i); Cst (1, 1)], dummy_loc)] in
      let c2 = [Subopti (arm1, Add [Lin (1, 1, i); Cst (2, 1)], dummy_loc)] in
      let suppliers = vars_of_list [i; k], [c2] in
      let calls = ref 0 in
      let _res_n, reached_n =
        Strategy.with_selection
          (fun s -> incr calls; s.name <> Strategy.supplier_pass.name)
          (fun () ->
              Strategy.preserving_reached (fun () ->
                  N.converge empty_q ~recover_caps:true ~suppliers ~initstep:false c1 c2)) in
      assert_equal ~printer:string_of_int 0 !calls;
      assert_bool "native marks supplier_pass reached despite disabled selection"
        (List.exists (fun (s : Strategy.t) -> s.name = Strategy.supplier_pass.name) reached_n));

    "NumEnv.with_retry_pool emits Limit before Retry and runs finally once on observer error" >:: (fun () ->
      let log = ref [] in
      let ctx_ref = ref None in
      let env = {
        NumEnv.default_env with
        on_event = (fun ev ->
            let pool = Option.bind !ctx_ref NumEnv.retry_pool_usage in
            log := (ev, pool) :: !log);
      } in
      let ctx = NumEnv.new_ctx ~nodeadcode:false env in
      ctx_ref := Some ctx;
      let res =
        NumEnv.with_retry_pool ctx ~kind:"rounded" ~check:"abd.rounded_retry" ~limit:0
          (fun () -> NumEnv.spend_retry_fuel ctx) in
      assert_bool "zero-fuel pool returns None on exhaustion" (res = None);
      assert_bool "retry pool cleared after exhaustion" (NumEnv.retry_pool_usage ctx = None);
      (match List.rev !log with
       | [NumEnv.Limit { check = "abd.rounded_retry"; used = 0; limit = 0 }, Some (0, 0);
          NumEnv.Retry { kind = "rounded"; used = 0; limit = 0; exhausted = true }, None] -> ()
       | _ -> assert_failure "expected Limit (with active pool) followed by Retry (with cleared pool)");
      let exception Observer_boom in
      let retry_calls = ref 0 in
      let env2 = {
        NumEnv.default_env with
        on_event = (function
            | NumEnv.Retry _ -> incr retry_calls; raise Observer_boom
            | _ -> ());
      } in
      let ctx2 = NumEnv.new_ctx ~nodeadcode:false env2 in
      let raised =
        try
          ignore (NumEnv.with_retry_pool ctx2 ~kind:"rounded" ~limit:1 (fun () -> ()));
          false
        with Fun.Finally_raised Observer_boom -> true in
      assert_bool "observer exception propagates" raised;
      assert_equal ~printer:string_of_int 1 !retry_calls;
      assert_bool "retry pool cleared after observer error" (NumEnv.retry_pool_usage ctx2 = None));

    "Trace.with_tee keeps a self-clearing sink disabled and restores a healthy sink" >:: (fun () ->
      let saved_sink = !Trace.sink in
      let saved_search = !Trace.trace_search in
      Fun.protect
        ~finally:(fun () ->
            Trace.sink := saved_sink;
            Trace.trace_search := saved_search)
        (fun () ->
            (* 1. Self-clearing sink stays disabled after with_tee returns. *)
            let orig_seen = ref [] in
            let tee_seen = ref [] in
            Trace.trace_search := true;
            Trace.sink := Some (fun line ->
                orig_seen := line :: !orig_seen;
                Trace.sink := None);
            Trace.with_tee (fun line -> tee_seen := line :: !tee_seen) (fun () ->
                Trace.emit "first";
                Trace.emit "second");
            assert_bool "self-clearing sink stays disabled" (not (Trace.enabled ()));
            Trace.emit "after";
            assert_equal ["first"] (List.rev !orig_seen);
            assert_equal ["first"] (List.rev !tee_seen);
            (* 2. Healthy sink is restored after with_tee returns. *)
            let orig2 = ref [] in
            let tee2 = ref [] in
            Trace.sink := Some (fun line -> orig2 := line :: !orig2);
            Trace.with_tee (fun line -> tee2 := line :: !tee2) (fun () ->
                Trace.emit "inside");
            assert_bool "healthy sink stays enabled" (Trace.enabled ());
            Trace.emit "outside";
            assert_equal ["inside"; "outside"] (List.rev !orig2);
            assert_equal ["inside"] (List.rev !tee2)));
  ]

let c2_disjelim_and_neg_tests =
  let i = iv "i" and j = iv "j" and k = iv "k" in
  let pr_disj = function
    | Ok (avs, abd, cnj, brs) ->
      Printf.sprintf "Ok([%s]|%s|%s|[%s])"
        (String.concat "," (List.map var_str avs))
        (formula_str abd) (formula_str cnj)
        (String.concat ";" (List.map (fun (idx, f) ->
             Printf.sprintf "%d:%s" idx (formula_str f)) brs))
    | Error (e, _) -> "Error:" ^ Printexc.to_string e in
  let disjelim_ok label = function
    | Ok (_, _, ans, _) -> ans
    | Error (e, _) -> assert_failure (label ^ " failed: " ^ Printexc.to_string e) in
  [
    "#601: disjelim keeps the bound from an Opti with a zero arm" >:: (fun () ->
      let n = iv "n" in
      let bvs = vars_of_list [k; n] in
      let zero = Cst (0, 1) and t = diff (vterm k) (vterm n) in
      let bound = Leq (vterm k, vterm n, at 1) in
      let remainder f = snd (N.solved_form empty_q ~keep:VarSet.empty ~bvs f) in
      let join atom =
        let branches = [[], [atom]; [], [replace_loc_atom (at 2) atom]] in
        match N.disjelim empty_q ~target_vs:bvs ~preserve:bvs ~bvs
                ~param_bvs:VarSet.empty ~guess:false ~initstep:false branches with
        | Error (e, _) -> raise e
        | Ok (_, _, ans, _) -> remainder ans in
      let opti = Opti (zero, t, at 1) and sub = Subopti (zero, t, at 1) in
      assert_equiv "both branches imply k ≤ n" [bound] (join opti);
      assert_same_formula "min (0, k - n) ≤ 0" [] (join sub);
      (* The numeric join can already produce a Leq. Exercise the final
         simplification with the original extrema as well. *)
      assert_same_formula "max (0, k - n) = 0" [bound] (remainder [opti]);
      assert_same_formula "right arm vanishes under i = j" [bound]
        (remainder [Eq (vterm i, vterm j, loc); Opti (t, diff (vterm i) (vterm j), at 1)]);
      assert_same_formula "Subopti adds no bound" [] (remainder [sub]));

    "c2: disjelim affine fit modes (Observe and Recover)" >:: (fun () ->
      let q = q_of_order ~unis:[] [i, 0; j, 1; k, 2] in
      let preserve = vars_of_list [i; j; k] in
      let aff_brs = [
        [], parse_num_formula "i = 0 ∧ j = k ∧ 0 <= k";
        [], parse_num_formula "i = k ∧ j = 0 ∧ 0 <= k";
      ] in
      let saved_aff = !Proposer.affine_search in
      Fun.protect ~finally:(fun () -> Proposer.affine_search := saved_aff) (fun () ->
          let obs_n = ref NumDefs.Unseen in
          Proposer.affine_search := NumDefs.Observe obs_n;
          ignore (disjelim_ok "Observe"
                    (N.disjelim q ~target_vs:(vars_of_list [i; j]) ~preserve ~bvs:preserve
                       ~param_bvs:(VarSet.singleton k) ~guess:false ~initstep:false aff_brs));
          assert_bool "Observe saw affine opportunity" (!obs_n = NumDefs.Possible);
          Proposer.affine_search := NumDefs.Ordinary;
          (* Ratio 5:7 exceeds disjelim_rotations=3, so Ordinary misses 7i + 5j <= 35
             while Recover synthesizes it via aggregate_result_caps. *)
          let simplex_brs = [
            [], parse_num_formula "0 <= i ∧ i <= 5 ∧ j = 0";
            [], parse_num_formula "i = 0 ∧ 0 <= j ∧ j <= 7";
          ] in
          let cap = parse_num_formula "7 i + 5 j <= 35" in
          let ord_ans =
            disjelim_ok "Ordinary"
              (Terms.preserving_fresh_ids (fun () ->
                   N.disjelim q ~target_vs:(vars_of_list [i; j]) ~preserve:(vars_of_list [i; j])
                     ~bvs:(vars_of_list [i; j]) ~param_bvs:VarSet.empty ~guess:false
                     ~initstep:false simplex_brs)) in
          Proposer.affine_search := NumDefs.Recover;
          let rec_ans =
            disjelim_ok "Recover"
              (Terms.preserving_fresh_ids (fun () ->
                   N.disjelim q ~target_vs:(vars_of_list [i; j]) ~preserve:(vars_of_list [i; j])
                     ~bvs:(vars_of_list [i; j]) ~param_bvs:VarSet.empty ~guess:false
                     ~initstep:false simplex_brs)) in
          assert_bool "Ordinary mode does not imply 7i + 5j <= 35"
            (not (NumLogic.implies_cnj (NumLogic.satisfiable_exn ord_ans) cap));
          assert_bool
            ("Recover mode implies 7i + 5j <= 35; got " ^
             Terms.pr_to_str NumDefs.pr_formula rec_ans)
            (NumLogic.implies_cnj (NumLogic.satisfiable_exn rec_ans) cap)));

    "#1306: disjelim counts the rows of the premises and of the shared caps" >:: (fun () ->
      let q = q_of_order ~unis:[] [i, 0; j, 1; k, 2] in
      let result = vars_of_list [i; j] in
      let counted affine brs =
        let count = ref 0 in
        let env = { NumEnv.default_env with
                    fits = { NumEnv.default_env.fits with affine };
                    count_charge = (fun n -> count := !count + n) } in
        ignore (NumDisjElim.disjelim_indexed env q ~target_vs:result ~preserve:result
                  ~bvs:result ~param_bvs:VarSet.empty ~guess:false ~initstep:false
                  (List.map (fun (prem, br) -> prem, parse_num_formula br) brs));
        !count in
      let printer = string_of_int in
      let points premise = [premise, "i = 0 ∧ j = 0"; [], "i = 1 ∧ j = 1"] in
      assert_equal ~msg:"no rows" ~printer 0 (counted NumDefs.Ordinary (points []));
      assert_equal ~msg:"a premise" ~printer 1
        (counted NumDefs.Ordinary (points (parse_num_formula "0 <= k ∧ k <= 5")));
      let simplex = [[], "0 <= i ∧ i <= 5 ∧ j = 0"; [], "i = 0 ∧ 0 <= j ∧ j <= 7"] in
      (* Six of them are in the caps' own projections. *)
      assert_equal ~msg:"the caps of two results" ~printer 46
        (counted NumDefs.Recover simplex - counted NumDefs.Ordinary simplex));

    "c2: disjelim knob plumbing (disjelim_rotations, max_opti_postcond, max_subopti_postcond, subopti_of_cst)" >:: (fun () ->
      let has_opti = List.exists (function Opti _ -> true | _ -> false) in
      let has_subopti = List.exists (function Subopti _ -> true | _ -> false) in
      let q = q_of_order ~unis:[] [i, 0; j, 1; k, 2] in
      let preserve = vars_of_list [i; j; k] in
      let two_brs = [
        [], parse_num_formula "i = j ∧ k <= j ∧ 0 <= k";
        [], parse_num_formula "i = k ∧ j <= k ∧ 0 <= j";
      ] in
      let sub_brs = [
        [], parse_num_formula "i <= j ∧ 0 <= j ∧ 0 <= k";
        [], parse_num_formula "i <= k ∧ 0 <= j ∧ 0 <= k";
      ] in
      let saved_rot = !SearchConfig.disjelim_rotations
      and saved_opti = !SearchConfig.max_opti_postcond
      and saved_sub = !SearchConfig.max_subopti_postcond
      and saved_cst = !SearchConfig.subopti_of_cst in
      Fun.protect
        ~finally:(fun () ->
            SearchConfig.disjelim_rotations := saved_rot;
            SearchConfig.max_opti_postcond := saved_opti;
            SearchConfig.max_subopti_postcond := saved_sub;
            SearchConfig.subopti_of_cst := saved_cst)
        (fun () ->
            let run label brs =
              disjelim_ok label
                (N.disjelim q ~target_vs:(VarSet.singleton i) ~preserve ~bvs:preserve
                   ~param_bvs:(vars_of_list [j; k]) ~guess:false ~initstep:false brs) in
            SearchConfig.max_opti_postcond := 0;
            SearchConfig.max_subopti_postcond := 0;
            let zero_opti = run "max_opti=0" two_brs in
            SearchConfig.max_opti_postcond := 4;
            let with_opti = run "max_opti=4" two_brs in
            assert_bool "max_opti_postcond=0 emits no Opti" (not (has_opti zero_opti));
            assert_bool "max_opti_postcond=4 emits Opti" (has_opti with_opti);
            SearchConfig.max_opti_postcond := 0;
            SearchConfig.max_subopti_postcond := 0;
            let zero_sub = run "max_subopti=0" sub_brs in
            SearchConfig.max_subopti_postcond := 4;
            SearchConfig.subopti_of_cst := `Both_sides;
            let with_sub = run "max_subopti=4" sub_brs in
            assert_bool "max_subopti_postcond=0 emits no Subopti" (not (has_subopti zero_sub));
            assert_bool "max_subopti_postcond=4 emits Subopti" (has_subopti with_sub);
            let cst_brs = [
              [], parse_num_formula "i <= 5 ∧ 0 <= j";
              [], parse_num_formula "i <= j ∧ 0 <= j";
            ] in
            SearchConfig.subopti_of_cst := `Both_sides;
            let cst_both = run "subopti_of_cst=Both_sides" cst_brs in
            SearchConfig.subopti_of_cst := `No_sides;
            let cst_none = run "subopti_of_cst=No_sides" cst_brs in
            assert_bool "subopti_of_cst=Both_sides emits constant-arm Subopti" (has_subopti cst_both);
            assert_bool "subopti_of_cst=No_sides drops constant-arm Subopti" (not (has_subopti cst_none));
            (* Slope 2:1 diagonal (2 i + j <= 2) needs disjelim_rotations >= 2. *)
            let rot_brs = [
              [], parse_num_formula "0 <= i ∧ i <= 1 ∧ j = 0";
              [], parse_num_formula "i = 0 ∧ 0 <= j ∧ j <= 2";
            ] in
            let diag = parse_num_formula "2 i + j <= 2" in
            let run_rot r =
              SearchConfig.disjelim_rotations := r;
              disjelim_ok (Printf.sprintf "disjelim_rotations=%d" r)
                (N.disjelim q ~target_vs:(vars_of_list [i; j]) ~preserve:(vars_of_list [i; j])
                   ~bvs:(vars_of_list [i; j]) ~param_bvs:VarSet.empty ~guess:false ~initstep:false rot_brs) in
            let rot1 = run_rot 1 and rot2 = run_rot 2 in
            assert_bool "disjelim_rotations=1 misses 2 i + j <= 2"
              (not (NumLogic.implies_cnj (NumLogic.satisfiable_exn rot1) diag));
            assert_bool
              ("disjelim_rotations=2 derives 2 i + j <= 2; got " ^
               Terms.pr_to_str NumDefs.pr_formula rot2)
              (NumLogic.implies_cnj (NumLogic.satisfiable_exn rot2) diag)));

    "#1110: a result keeps its maximum bound under a contract" >:: (fun () ->
      let n = iv "n" and m = iv "m" and l = iv "l" in
      (* [n] sorts before [k], so a row over both is scaled to [n]. *)
      let q = q_of_order ~unis:[] [m, 0; k, 1; l, 2; n, 3; j, 4; i, 5] in
      let answer ?(contract = vars_of_list [n; k; m])
          ?(target_vs = VarSet.singleton i) brs =
        disjelim_ok "contract"
          (N.disjelim q ~target_vs
             ~preserve:(vars_of_list [i; j; k; l; m; n])
             ~bvs:(VarSet.diff (vars_of_list [i; j; k; l; m; n]) contract)
             ~param_bvs:(vars_of_list [n; k; m]) ~guess:false ~initstep:false
             (List.map (fun br -> [], parse_num_formula br) brs)) in
      let count bound ans = List.length (List.filter (function
          | Subopti _ as a -> formula_str [a] = bound
          | _ -> false) ans) in
      let expect bound ans =
        assert_equal ~msg:("times " ^ bound ^ " is in " ^ formula_str ans)
          ~printer:string_of_int 1 (count bound ans) in
      let doubled = [ "i = n ∧ 0 <= n"; "i = 2 n + 1 ∧ 0 <= n ∧ 2 n + 2 <= k" ] in
      expect "i≤max (n, k + -1)" (answer doubled);
      (* Inference keeps its own spelling of the faces. *)
      assert_equal ~msg:"no contract" ~printer:string_of_int 0
        (count "i≤max (n, k + -1)" (answer ~contract:VarSet.empty doubled));
      expect "i≤max (j, (1/2) k)" (answer [ "i = j"; "i <= n ∧ 2 n <= k" ]);
      expect "i≤max (j, (2/3) k)" (answer [ "i = j"; "0 <= i ∧ 3 i <= 2 k" ]);
      expect "i≤max (j, (1/3) k + (-1/3))"
        (answer [ "i = j"; "3 i <= 2 n + 1 ∧ 2 n + 2 <= k" ]);
      (* The chain can remove the contract's variable. *)
      let contract = VarSet.singleton m in
      expect "i≤max (n, (1/3) k + (-1/3))"
        (answer ~contract [ "i = n"; "3 i <= 2 m + 1 ∧ 2 m + 2 <= k" ]);
      expect "i≤max (n, k)"
        (answer ~contract [ "i = n"; "3 i <= 2 m ∧ 2 m <= 3 k" ]);
      (* [i] sorts first, and the bound is on [j]. *)
      expect "j≤max (m, 2 i + k)"
        (answer ~target_vs:(vars_of_list [i; j])
           [ "j = m"; "j <= n ∧ n <= 2 i + k" ]);
      (* One half-space can have two scales: within a supplier, or between
         two of them in either order. *)
      let answer ?contract = answer ?contract ~target_vs:(vars_of_list [i; j]) in
      expect "j≤max ((2/3) n, k)" (answer [ "3 j <= 2 n"; "3 j <= i ∧ i <= 3 k" ]);
      let third = "j≤max (n, (1/3) k + (-1/3))" in
      let cleared = "3 j <= 2 m + 1 ∧ 2 m + 2 <= k" in
      expect third (answer [ "j = n"; cleared; "3 j <= i ∧ i + 2 <= k" ]);
      expect third (answer [ "j = n"; cleared; "j <= i ∧ 3 i + 1 <= k" ]);
      expect third (answer [ "j = n"; "j <= i ∧ 3 i + 1 <= k"; cleared ]);
      (* The tighter offset wins, whichever scale has it. *)
      expect third (answer [ "j = n"; cleared ^ " ∧ j <= i ∧ 3 i <= k" ]);
      assert_equal ~msg:"no contract, one scale" ~printer:string_of_int 0
        (count "j≤max (n, (1/3) k + (-2/3))"
           (answer ~contract:VarSet.empty [ "j = n"; "3 j <= i ∧ i + 2 <= k" ]));
      let saved = !SearchConfig.max_subopti_postcond in
      Fun.protect ~finally:(fun () -> SearchConfig.max_subopti_postcond := saved)
        (fun () ->
           SearchConfig.max_subopti_postcond := 1;
           (* [max (l - 1, k - 1)] follows, and sorts first. *)
           expect "i≤max (j, k + -1)"
             (answer [ "i = j ∧ j + 1 <= l"; "i + 1 <= k ∧ j + 1 <= l" ])));

    "c2: NumNeg respects guard budget hooks" >:: (fun () ->
      let q = q_of_order ~unis:[] [i, 0; j, 1] in
      let sat s = NumLogic.satisfiable_exn (parse_num_formula s) in
      let live = [sat "i = 1 ∧ j = 0"; sat "i = 0 ∧ j = 1"] in
      let forbidden = [parse_num_formula "i <= 0 ∧ j <= 0", loc] in
      (* Guard hook with separator_skip=true short-circuits separating_guard with zero work. *)
      let spent = ref 0 in
      let skip_env = {
        NumEnv.default_env with
        guard = Some {
            spend_work = (fun _ n -> spent := !spent + n);
            separator_limit = ignore;
            separator_skip = (fun () -> true);
            projection_exhausted = ignore;
            push_probe = ignore;
            pop_probe = ignore;
          };
      } in
      assert_equal ~msg:"separator_skip=true returns None" None
        (NumNeg.separating_guard skip_env ~variables:(vars_of_list [i; j])
           ~live ~forbidden ~fuel:(ref 100) ~accept:(fun f -> Some f) loc);
      assert_equal ~printer:string_of_int 0 !spent;
      (* A separator's own row limit does not hide its rows from an enclosing
         count (#1249). *)
      let counted = ref 0 in
      let count_env = {
        skip_env with
        guard = Option.map (fun (hooks : NumEnv.guard_hooks) ->
            { hooks with separator_skip = (fun () -> false) }) skip_env.guard;
        count_charge = (fun n -> counted := !counted + n);
      } in
      ignore (NumNeg.separating_guard count_env ~variables:(vars_of_list [i; j])
                ~live ~forbidden ~fuel:(ref 100) ~accept:(fun f -> Some f) loc);
      assert_bool "a separator derives rows" (!counted > 0);
      assert_equal ~printer:string_of_int !spent !counted;
      (* Active guard budget records a positive separator debit. *)
      let budget = GuardBudget.make_guard_search_budget () in
      let res_n, trace_n =
        Terms.preserving_fresh_ids (fun () ->
            Trace.capture ~search:true ~answers:false (fun () ->
                let r = GuardBudget.with_guard_search_budget budget (fun () ->
                    N.negation_elim q ~bvs:VarSet.empty
                      ~upward_of:(fun _ _ -> false) ~verif_cns:live forbidden) in
                GuardBudget.trace_guard_search_budget budget;
                r)) in
      assert_bool "guard-budgeted negation_elim returned a separating guard" (res_n <> []);
      let extract_separator lines =
        List.find_map (fun line ->
            let prefix = "separator=" in
            let plen = String.length prefix in
            let rec scan idx =
              if idx + plen > String.length line then None
              else if String.sub line idx plen = prefix then
                let start = idx + plen in
                let stop =
                  match String.index_from_opt line start ' ' with
                  | Some j -> j
                  | None -> String.length line in
                int_of_string_opt (String.sub line start (stop - start))
              else scan (idx + 1) in
            scan 0) lines in
      match extract_separator trace_n with
      | Some n when n > 0 -> ()
      | Some n -> assert_failure (Printf.sprintf "expected positive separator debit, got %d" n)
      | None -> assert_failure ("missing separator= field in trace: " ^ String.concat " | " trace_n));

    "c2: CLI budget boundaries for disjelim (search_max_rows 13 vs 14) and negation_elim (abd_timeout_count)" >:: (fun () ->
      (* 1. Three independent Opti atoms need 2^(3+1)-2 = 14 case-split visits:
         refused at search_max_rows=13, accepted retaining x0 <= 5 at 14. *)
      let x0 = iv "x0" in
      let optis3 =
        List.init 3 (fun idx ->
            let y = Lin (1, 1, iv (Printf.sprintf "y%d" idx)) in
            Opti (y, Add [y; Lin (-1, 1, iv (Printf.sprintf "x%d" idx))], loc)) in
      let br = Leq (Lin (1, 1, x0), Cst (5, 1), loc) :: optis3 in
      let target = VarSet.singleton x0 in
      let saved_rows = !GuardBudget.search_max_rows in
      Fun.protect ~finally:(fun () -> GuardBudget.search_max_rows := saved_rows) (fun () ->
          GuardBudget.search_max_rows := 13;
          let run_n () =
            N.disjelim empty_q ~target_vs:target ~preserve:target ~bvs:target
              ~param_bvs:VarSet.empty ~guess:false ~initstep:false [[], br] in
          (match run_n () with
           | Error (Terms.NoAnswer (Num_sort, mn, _, _), _) ->
             assert_equal ~printer:(fun s -> s) NumLogic.case_split_limit_msg mn
           | rn ->
             assert_failure
               (Printf.sprintf "expected case-split refusal at search_max_rows=13; n=%s"
                  (pr_disj rn)));
          GuardBudget.search_max_rows := 14;
          match run_n () with
          | Ok (_, _, ans, _) ->
            assert_bool "disjelim retains x0 <= 5 at search_max_rows=14"
              (NumLogic.implies_cnj (NumLogic.satisfiable_exn ans)
                 [Leq (Lin (1, 1, x0), Cst (5, 1), loc)])
          | Error (e, _) ->
            assert_failure ("expected Ok at search_max_rows=14, got " ^ Printexc.to_string e));
      (* 2. Fractional-gap negation_elim under abd_timeout_count=0 vs sufficient fuel. *)
      let q = q_of_order ~unis:[] [i, 0] in
      let live = [NumLogic.satisfiable_exn (parse_num_formula "2 i = 1")] in
      let forbidden = [parse_num_formula "i <= 0", loc] in
      let saved_to = !GuardBudget.abd_timeout_count in
      Fun.protect ~finally:(fun () -> GuardBudget.abd_timeout_count := saved_to) (fun () ->
          GuardBudget.abd_timeout_count := 0;
          let rn0 =
            Terms.preserving_fresh_ids (fun () ->
                N.negation_elim q ~bvs:VarSet.empty ~upward_of:(fun _ _ -> false)
                  ~verif_cns:live forbidden) in
          assert_bool "zero fuel fails to preserve live 2i = 1"
            (not (Aux.is_right (NumLogic.satisfiable ~state:(List.hd live) rn0)));
          GuardBudget.abd_timeout_count := saved_to;
          let rn_ok =
            Terms.preserving_fresh_ids (fun () ->
                N.negation_elim q ~bvs:VarSet.empty ~upward_of:(fun _ _ -> false)
                  ~verif_cns:live forbidden) in
          assert_bool "sufficient fuel preserves live 2i = 1"
            (Aux.is_right (NumLogic.satisfiable ~state:(List.hd live) rn_ok))));
  ]

(* Compile-time proof that the installed native numeric sort satisfies [Sort.S]. *)
module _ : Sort.S = SearchWiring.Native_num_sort

let mk_abd_call ?(bvs = VarSet.empty) ?(rigid_params = VarSet.empty) ?(xbvs = []) ?(upward_of = fun _ _ -> false)
    ?(nonparam_vars = VarSet.empty) ?(allow_fractional = fun _ -> false)
    ?(round = 2) ?(trace_site = "test") ?(recover_caller = false)
    ?(dissociate = false) ?(any_negatives = false) ?(neg_before_abd = true) ()
  : Sort.abd_call =
  {
    bvs;
    rigid_params;
    under_contract = not (VarSet.is_empty rigid_params);
    xbvs;
    orig_ren = Hashtbl.create 0;
    b_of_v = Fun.id;
    upward_of;
    nonparam_vars;
    allow_fractional;
    round;
    trace_site;
    recover_caller;
    dissociate;
    any_negatives;
    neg_before_abd; settle_types = Fun.id;
  }

let run_installed_num_abd ~settings q call ~discard ~negatives brs =
  match List.find_opt (fun (Sort.Sort (module S)) -> S.sort = Num_sort)
          SearchWiring.native_sorts with
  | None -> assert_failure "no numeric sort installed in SearchWiring.native_sorts"
  | Some (Sort.Sort (module S)) ->
    let to_s f = S.sort_formula (NumLogic.formula_of_sort f) in
    let discard = List.map to_s discard in
    let negatives = List.map (fun Sort.{cell; premise; loc} ->
        Sort.{cell = to_s cell; premise = to_s premise; loc}) negatives in
    let brs =
      List.map (fun (nr, chi, prem, concl) -> nr, chi, to_s prem, to_s concl) brs in
    match S.abd ~settings q call ~discard ~negatives brs with
    | Ok ((vs, f), flags) ->
      Ok ((vs, NumLogic.sort_formula (S.formula_of_sort f)), flags)
    | Error _ as err -> err

let c3_abd_tests =
  let i = iv "i" and j = iv "j" and k = iv "k"
  and n = iv "n" and m = iv "m" and x = iv "x" in
  let make_bvs_q ~bvs ~unis =
    {
      empty_q with
      uni_v = (fun v -> List.mem v unis);
      cmp_v = (fun a b ->
          if a = b then Same_quant
          else match VarSet.mem a bvs, VarSet.mem b bvs with
            | true, true -> Same_params
            | true, false -> Left_of
            | false, true -> Right_of
            | false, false -> Same_quant);
    } in
  let run_n ~settings q call ~discard ~negatives brs =
    Terms.preserving_fresh_ids (fun () ->
        N.abd ~settings q call ~discard ~negatives brs) in
  (* The parameter [k] of a precondition is to be at most [m], which does not
     enclose it. [j] is universal, and it encloses [m]. *)
  let outer_witness_tests =
    let settings = SearchWiring.settings_of_globals () in
    let bvs = vars_of_list [k] in
    let abd ?(kind = Problem.Pred.Invariant) ?(k_block = 2) ?(encloses_k = true) ?(others = [])
        ?(negatives = []) prem =
      let q = q_of_order ~unis:[j; k] [j, 0; m, 1; k, k_block] in
      let upward_of u v = u = j && (v = m || v = k && encloses_k) in
      run_n ~settings q (mk_abd_call ~bvs ~xbvs:[Problem.Pred.make ~kind 1, bvs] ~upward_of ())
        ~discard:[] ~negatives ((true, [], prem, parse_num_formula "k ≤ m") :: others) in
    let around = parse_num_formula "0 ≤ j" in
    let finds msg = function
      | Ok ((_, ans), _) ->
        assert_equal ~msg ~cmp:NumDefs.subformula (parse_num_formula "k ≤ m") ans
      | Error (exn, _) -> assert_failure (msg ^ ": " ^ Printexc.to_string exn)
    and fails msg = function
      | Error (Terms.NoAnswer (Num_sort, why, _, _), _) ->
        assert_equal ~msg ~printer:Fun.id NumSort.abduction_failed_msg why
      | Error (exn, _) -> assert_failure (msg ^ ": " ^ Printexc.to_string exn)
      | Ok ((_, ans), _) ->
        assert_failure (msg ^ ": " ^ formula_str ans) in
    [
      "#1241: a precondition mentions an outer witness only in its scope" >:: (fun () ->
        finds "no universal" (abd []);
        finds "a universal around both" (abd around);
        fails "a universal around the witness alone" (abd ~encloses_k:false around);
        fails "a universal of a branch without a goal"
          (abd ~encloses_k:false ~others:[true, [], around, []] []);
        (* The search first tries to exclude the cell by [6 ≤ k]. *)
        let excluded = Sort.{ cell = parse_num_formula "k ≤ 5"; premise = []; loc = dummy_loc } in
        fails "a universal of a negative cell"
          (abd ~encloses_k:false ~negatives:[{ excluded with premise = around }] []);
        finds "a cell that no answer excludes"
          (abd ~negatives:[excluded] (parse_num_formula "m ≤ 3"));
        fails "a witness of the same block" (abd ~k_block:1 []);
        fails "a parameter of a postcondition" (abd ~kind:Postcondition []));
    ] in
  let c3_605_tests =
    let bvs = vars_of_list [m; n; i] in
    let q = make_bvs_q ~bvs ~unis:[] in
    let settings = { (SearchWiring.settings_of_globals ()) with nodeadcode = false } in
    let call = mk_abd_call ~bvs ~dissociate:true ~any_negatives:true () in
    let f = parse_num_formula in
    let mk_negatives specs =
      List.map (fun s -> let cell = f s in Sort.{cell; premise = cell; loc}) specs in
    [
      "c3: negative picks must be consistent together (#605)" >:: (fun () ->
        let negatives = mk_negatives ["1≤n ∧ 1≤m"; "n≤0"; "1≤i"] in
        (* At [0≤n] the first joint choice admits n = 1/2 only. The next
           choice preserves an integer instance of the second arm. *)
        List.iter (fun other ->
            let brs = [true, [], f "1≤n ∧ 1≤i", f "1≤m";
                       true, [], f other, f "m≤0"] in
            match run_n ~settings q call ~discard:[] ~negatives brs with
            | Ok ((_, ans), _) ->
              assert_equiv (other ^ ": " ^ formula_str ans) ans (f "m≤0 ∧ 1≤n ∧ i≤0")
            | Error (exn, _) -> raise exn) ["1≤n ∧ i≤0"; "0≤n ∧ i≤0"]);
      "c3: retry smaller gaps for an integer witness on the same side (#605)" >:: (fun () ->
        let brs = [true, [], f "1≤n ∧ 1≤i", f "1≤m";
                   true, [], f "0≤n ∧ 2 n≤3 ∧ i≤0", f "m≤0"] in
        (* A unit gap above 1/2 leaves only n = 3/2 in the second arm.
           Halving it admits n = 1. Above 3/4 the gap must shrink further. *)
        List.iter (fun lower ->
            let negatives = mk_negatives ["1≤n ∧ 1≤m"; lower; "1≤i"] in
            match run_n ~settings q call ~discard:[] ~negatives brs with
            | Ok ((_, ans), _) ->
              let msg = lower ^ ": " ^ formula_str ans in
              assert_bool (msg ^ " lost the integer witness")
                (Aux.is_right (NumLogic.satisfiable (ans @ f "n=1 ∧ m=0 ∧ i=0")));
              List.iter (fun g ->
                  assert_bool (msg ^ " admits " ^ formula_str g.Sort.cell)
                    (not (Aux.is_right (NumLogic.satisfiable (ans @ g.cell))))) negatives
            | Error (exn, _) -> raise exn) ["2 n≤1"; "4 n≤3"; "3 n≤2"; "5 n≤4"]);
    ] in
  outer_witness_tests @ c3_605_tests @ [
    "c3: a tautological premise cannot supply a negative guard (#605)" >:: (fun () ->
      let bvs = VarSet.singleton n in
      let q = make_bvs_q ~bvs ~unis:[] in
      let settings = SearchWiring.settings_of_globals () in
      let call = mk_abd_call ~bvs ~dissociate:true ~any_negatives:true () in
      let cell = parse_num_formula "n≤n+1 ∧ 1≤n" in
      match run_n ~settings q call ~discard:[] ~negatives:[Sort.{cell; premise = cell; loc}] [] with
      | Ok ((_, ans), _) -> assert_equiv (formula_str ans) ans (parse_num_formula "n≤0")
      | Error (exn, _) -> raise exn);
    "c3: two lowered premise bounds survive a sibling equality (#605)" >:: (fun () ->
      let bvs = vars_of_list [m; n] in
      let q = make_bvs_q ~bvs ~unis:[] in
      let settings = { (SearchWiring.settings_of_globals ()) with nodeadcode = false } in
      let call = mk_abd_call ~bvs ~dissociate:true ~any_negatives:true () in
      let f = parse_num_formula in
      let bindings = f "l1=1 ∧ k1=n ∧ l2=1 ∧ k2=m" in
      let brs = [true, [], f "1≤n", f "m=n";
                 true, [], f "n≤0", f "m=1"] in
      let premise = f "l1≤k1 ∧ l2≤k2" in
      let cell = bindings @ premise @ f "m=n" in
      let check premise brs =
        match run_n ~settings q call ~discard:[] ~negatives:[Sort.{cell; premise; loc}] brs with
        | Ok ((_, ans), _) -> assert_equiv (formula_str ans) ans (f "n≤0")
        | Error (exn, _) -> raise exn in
      check premise ((true, [], [], bindings) :: brs);
      check (bindings @ premise) brs);
    "c3: negative pivots can exceed source coefficients (#605)" >:: (fun () ->
      let bvs = vars_of_list [m; n; i] in
      let q = make_bvs_q ~bvs ~unis:[] in
      let settings = SearchWiring.settings_of_globals () in
      let call = mk_abd_call ~bvs ~dissociate:true ~any_negatives:true () in
      let premise = parse_num_formula "1≤n" in
      let cell = premise @ parse_num_formula "i=3000000000 n ∧ m=3000000000 i" in
      match run_n ~settings q call ~discard:[] ~negatives:[Sort.{cell; premise; loc}] [] with
      | Ok ((_, ans), _) ->
        assert_bool (formula_str ans) (Aux.is_right (NumLogic.satisfiable ans));
        assert_bool "must exclude the original cell"
          (not (Aux.is_right (NumLogic.satisfiable (ans @ cell))))
      | Error (exn, _) -> raise exn);
    "c3: negative pivots keep the premise parameter (#605)" >:: (fun () ->
      let settings = { (SearchWiring.settings_of_globals ()) with nodeadcode = false } in
      let bvs = vars_of_list [m; n] in
      let q = make_bvs_q ~bvs ~unis:[] in
      let check input output =
        let premise = parse_num_formula ("1 ≤ " ^ input)
        and equality = parse_num_formula (output ^ " = " ^ input)
        and other = parse_num_formula (input ^ " ≤ 0")
        and result = parse_num_formula (output ^ " = 1") in
        let brs = [true, [], premise, equality; true, [], other, result] in
        let last = fvs_formula premise in
        List.iter (fun cell ->
            let _, guard = NumPrune.simplify (SearchWiring.num_env ()) q
                ~last VarSet.empty cell in
            assert_bool ("lost the premise in " ^ formula_str guard)
              (List.exists (function
                   | Leq _ as a -> VarSet.equal (fvs_atom a) last
                   | _ -> false) guard);
            List.iter (fun neg_before_abd ->
                let call = mk_abd_call ~bvs ~dissociate:true ~any_negatives:true
                    ~neg_before_abd () in
                match run_n ~settings q call ~discard:[] ~negatives:[Sort.{cell; premise; loc}] brs with
                | Ok ((_, ans), _) -> assert_equiv (formula_str ans) ans other
                | Error (exn, _) -> raise exn) [true; false])
          [premise @ equality; equality @ premise];
        let premise = premise @ parse_num_formula ("1 ≤ " ^ output) in
        let cell = equality @ premise in
        let call = mk_abd_call ~bvs ~dissociate:true ~any_negatives:true () in
        match run_n ~settings q call ~discard:[] ~negatives:[Sort.{cell; premise; loc}] brs with
        | Ok ((_, ans), _) -> assert_equiv ("both protected: " ^ formula_str ans) ans other
        | Error (exn, _) -> raise exn in
      check "n" "m";
      check "m" "n");
    "c3: native abd across linear, retries, negatives, discards, and refusal" >:: (fun () ->
      let settings = SearchWiring.settings_of_globals () in
      let bvs = vars_of_list [n; m; i; j] in
      let q = make_bvs_q ~bvs ~unis:[k] in
      let assert_ok label ?(call = mk_abd_call ~bvs ()) ?(discard = []) ?(negatives = []) brs =
        match run_n ~settings q call ~discard ~negatives brs with
        | Ok ((_, ans), _) -> ans
        | Error (e, _) -> assert_failure (label ^ ": expected Ok, got " ^ Printexc.to_string e) in
      (* 1. Simple linear abduction. *)
      let ans_lin =
        assert_ok "linear bound"
          [true, [], parse_num_formula "0 <= n", parse_num_formula "n <= m"] in
      assert_bool "linear bound implies n <= m under 0 <= n"
        (NumLogic.implies_cnj (NumLogic.satisfiable_exn (parse_num_formula "0 <= n" @ ans_lin))
           (parse_num_formula "n <= m"));
      (* 2. Discarded answer forces weaker/alternative candidate. *)
      let ans_disc =
        assert_ok "with discard"
          ~discard:[parse_num_formula "n <= 0"]
          [true, [], parse_num_formula "0 <= n ∧ n <= m", parse_num_formula "n <= 5"] in
      assert_bool "discarded answer avoids n <= 0"
        (not (NumLogic.implies_cnj (NumLogic.satisfiable_exn ans_disc)
                (parse_num_formula "n <= 0")));
      (* 3. Negative guard synthesis (neg_before_abd=true and false). *)
      let neg_call ~neg_before_abd =
        mk_abd_call ~bvs:(vars_of_list [n]) ~any_negatives:true ~neg_before_abd () in
      let neg_brs = [true, [], parse_num_formula "1 <= n", parse_num_formula "1 <= n"] in
      let negs = [Sort.{cell = parse_num_formula "n <= 0"; premise = []; loc}] in
      List.iter (fun neg_before_abd ->
          let ans =
            assert_ok (Printf.sprintf "neg_before_abd=%b" neg_before_abd)
              ~call:(neg_call ~neg_before_abd) ~negatives:negs neg_brs in
          assert_bool "negative synthesis excludes n <= 0"
            (not (Aux.is_right (NumLogic.satisfiable (ans @ parse_num_formula "n <= 0")))))
        [true; false];
      (* 4. Dissociate skips positive abduction while keeping negative synthesis. *)
      let ans_dissoc =
        assert_ok "dissociate=true"
          ~call:(mk_abd_call ~bvs:(vars_of_list [n]) ~dissociate:true ~any_negatives:true ~neg_before_abd:true ())
          ~negatives:negs neg_brs in
      assert_bool "dissociate still excludes n <= 0"
        (not (Aux.is_right (NumLogic.satisfiable (ans_dissoc @ parse_num_formula "n <= 0"))));
      (* 5. Integer-only goal discharged by prove_integer_goals + abd.rounded_retry. *)
      let q_int = make_bvs_q ~bvs:(vars_of_list [n]) ~unis:[k] in
      let call_int = mk_abd_call ~bvs:(vars_of_list [n]) () in
      (match run_n ~settings q_int call_int ~discard:[] ~negatives:[]
               [true, [], parse_num_formula "2 k <= 1 ∧ 0 <= k", parse_num_formula "k <= 0"] with
       | Ok ((_, []), _) -> ()
       | Ok ((_, ans), _) ->
         assert_failure ("integer goal discharge: expected [], got " ^ formula_str ans)
       | Error (e, _) ->
         assert_failure ("integer goal discharge failed: " ^ Printexc.to_string e));
      (* 6. Unsatisfiable refusal (Suspect -> NoAnswer). *)
      match run_n ~settings q_int call_int ~discard:[] ~negatives:[]
              [true, [], parse_num_formula "0 <= n", parse_num_formula "k <= 0 ∧ 1 <= k"] with
      | Error (Terms.NoAnswer (Num_sort, _, _, _), _) -> ()
      | _ -> assert_failure "expected NoAnswer(Num_sort) on unsat refusal");

    "c3: R1 numeric joint stop reports sort=Num_sort through installed SearchWiring.native_sorts" >:: (fun () ->
      let stops = ref [] in
      let settings = {
        (SearchWiring.settings_of_globals ()) with
        on_joint_stop = (fun s -> stops := s :: !stops);
      } in
      let q = make_bvs_q ~bvs:(vars_of_list [n]) ~unis:[k] in
      let call = mk_abd_call ~bvs:(vars_of_list [n]) () in
      let brs = [
        true, [], parse_num_formula "0 <= n", parse_num_formula "k <= 0 ∧ 1 <= k";
      ] in
      (match run_installed_num_abd ~settings q call ~discard:[] ~negatives:[] brs with
       | Error (Terms.NoAnswer (Num_sort, _, _, _), _) -> ()
       | _ -> assert_failure "expected numeric refusal");
      assert_bool "on_joint_stop observed at least one Num_sort stop"
        (List.exists (fun (s : JointAbd.stop) -> s.sort = Num_sort) !stops);
      (* Through SearchWiring.settings_of_globals, Trace emits TRACE joint sort=num. *)
      let (), lines =
        Trace.capture ~search:true ~answers:false (fun () ->
            ignore (run_installed_num_abd ~settings:(SearchWiring.settings_of_globals ())
                      q call ~discard:[] ~negatives:[] brs)) in
      assert_bool "TRACE joint sort=num emitted on numeric joint stop"
        (List.exists (String.starts_with ~prefix:"TRACE joint sort=num ") lines));

    "#1249: the end of a confirmation's budget escapes a probe" >:: (fun () ->
      let q = make_bvs_q ~bvs:(vars_of_list [n]) ~unis:[k] in
      let call = mk_abd_call ~bvs:(vars_of_list [n]) () in
      (* No answer fits the second branch, so the search discards the first
         one's and then probes the second. That probe charges last. *)
      let brs = [
        true, [], parse_num_formula "0 <= k", parse_num_formula "n <= k";
        true, [], parse_num_formula "0 <= n", parse_num_formula "k <= 0 ∧ 1 <= k";
      ] in
      let solve () = run_installed_num_abd q call ~discard:[] ~negatives:[] brs
          ~settings:(SearchWiring.settings_of_globals ()) in
      let charged ?limit () =
        let result, lines = Trace.capture (fun () -> GuardBudget.counting_charges ?limit solve) in
        if limit = None then
          assert_bool "the search probes the branch"
            (List.exists (String.ends_with ~suffix:" probe=resolved") lines);
        result, List.find_map (fun line ->
            try Scanf.sscanf line "TRACE guard_confirmation charges=%d" Option.some
            with Scanf.Scan_failure _ | Failure _ | End_of_file -> None) lines in
      let result, used = charged () in
      (match result with
       | Some (Error (Terms.NoAnswer (Num_sort, _, _, _), _)) -> ()
       | _ -> assert_failure "expected numeric refusal");
      let used = Option.get used in
      for limit = 0 to used - 1 do
        let result, charged = charged ~limit () in
        assert_bool (Printf.sprintf "%d of %d" limit used)
          (result = None && Option.get charged <= limit)
      done);

    "c3: JointAbd ?probe_unsolvable matrix" >:: (fun () ->
      let run_matrix ~probe_unsolvable =
        let exception Stop in
        let signals = ref [] and stops = ref [] in
        let attempt ~discard:_ ~validation:_ acc br =
          if br = 1 then JointAbd.Solved (acc + 1, ())
          else JointAbd.Out_of_budget in
        let refused =
          try
            ignore (JointAbd.run ~probe_unsolvable ~sort:Num_sort ~limit:0
                      ~observe:(fun s -> stops := s :: !stops)
                      ~note:(fun s -> signals := s :: !signals)
                      ~taut:(fun acc -> acc = 0)
                      ~cut:(fun acc -> acc)
                      ~attempt
                      ~refuse:(fun _ -> Stop)
                      ~discard:[] ~validation:() 0 [1; 2]);
            false
          with Stop -> true in
        assert_bool "expected refusal" refused;
        List.rev !signals, List.hd !stops in
      (* 1. Custom probe returns true -> Resolved + Timeout_cleared. *)
      let sigs1, stop1 = run_matrix ~probe_unsolvable:(fun _ -> true) in
      assert_equal JointAbd.Resolved stop1.probe;
      assert_bool "Timeout_cleared signaled" (List.mem JointAbd.Timeout_cleared sigs1);
      assert_bool "Failed not signaled" (not (List.mem JointAbd.Failed sigs1));
      (* 2. Custom probe returns false -> Inconclusive + Failed. *)
      let sigs2, stop2 = run_matrix ~probe_unsolvable:(fun _ -> false) in
      assert_equal JointAbd.Inconclusive stop2.probe;
      assert_bool "Failed signaled" (List.mem JointAbd.Failed sigs2);
      (* 3. A limit of the numeric solver in probe_unsolvable -> Inconclusive. *)
      List.iter (fun limit ->
          let sigs3, stop3 = run_matrix ~probe_unsolvable:(fun _ -> raise limit) in
          assert_equal ~msg:(Printexc.to_string limit) JointAbd.Inconclusive stop3.probe;
          assert_bool "Failed signaled" (List.mem JointAbd.Failed sigs3))
        [NumDefs.Projection_limit NumDefs.Rows; NumDefs.Projection_limit NumDefs.Expansion;
         NumDefs.Coefficient_overflow Defs.dummy_loc];
      (* 4. Every other exception escapes probe_unsolvable: the end of a budget
         or of the time (#1249), and a bug (#1293). *)
      List.iter (fun other ->
          let escaped =
            try
              ignore (run_matrix ~probe_unsolvable:(fun _ -> raise other));
              false
            with exn when exn = other -> true in
          assert_bool (Printexc.to_string other ^ " escapes probe_unsolvable") escaped)
        [Out_of_memory; NumDefs.Confirmation_limit; Defs.Attempt_timeout;
         Fun.Finally_raised Defs.Attempt_timeout; NumDefs.Guard_search_limit "limit";
         Not_found; Failure "boom"]);

    "#607: reusing the premise preserves liveness under a forced equality" >:: (fun () ->
      let settings = { (SearchWiring.settings_of_globals ()) with nodeadcode = true } in
      let bvs = VarSet.singleton n in
      let q = make_bvs_q ~bvs ~unis:[m; i; k; iv "i1"; iv "i2"; iv "i3"] in
      let check rigid_params =
        let call = mk_abd_call ~bvs ~rigid_params () in
        (* Visit the shorter branch first so only validation can catch
           the later answer killing it. *)
        let brs = [
          true, [], parse_num_formula "0 <= i ∧ 0 <= k ∧ 0 <= i1 ∧ 0 <= i2 ∧ 0 <= i3",
            parse_num_formula "n + 1 <= 0";
          true, [], parse_num_formula "0 = max(n, m + -1) ∧ m = 0", parse_num_formula "0 <= m";
        ] in
        match run_n ~settings q call ~discard:[] ~negatives:[] brs with
        | Error (Terms.NoAnswer (Num_sort, msg, _, _), flags)
          when msg = NumSort.abduction_failed_msg ->
          assert_bool "the refusal reports a dead branch" flags.deadcode
        | Error (e, _) -> assert_failure (Printexc.to_string e)
        | Ok _ -> assert_failure "n <= -1 kills the premise forcing n = 0" in
      check VarSet.empty;
      check (VarSet.singleton j));

    "#1110: the trial of a redundant equation costs no candidate work" >:: (fun () ->
      let saved_cands = !SearchConfig.num_abd_candidates_count in
      let check ~limit ~discard prem concl answer =
        Fun.protect ~finally:(fun () -> SearchConfig.num_abd_candidates_count := saved_cands) (fun () ->
            SearchConfig.num_abd_candidates_count := limit;
            let settings = SearchWiring.settings_of_globals () in
            let bvs = vars_of_list [n; j; k; i] in
            let q = make_bvs_q ~bvs ~unis:[m] in
            List.iter (fun rigid_params ->
                let call = mk_abd_call ~bvs ~rigid_params () in
                match run_n ~settings q call ~discard ~negatives:[]
                        [true, [], parse_num_formula prem, parse_num_formula concl] with
                | Ok ((_, ans), _) ->
                  assert_equal ~printer:Fun.id answer (formula_str ans)
                | Error (e, _) -> assert_failure (Printexc.to_string e))
              [VarSet.empty; VarSet.singleton m]) in
      (* The live arm of each extremum proves its equation. *)
      check ~limit:0 ~discard:[] "0 = max(n, m) ∧ m <= -1" "n = 0" "";
      (* The trials run out of work while they prepare a rotation, which the
         search without them needs to avoid the discarded answer. *)
      check ~limit:4 ~discard:[parse_num_formula "k = i"]
        "0 = max(n, m) ∧ 1 = max(j, m) ∧ m <= -1" "n = 0 ∧ j = 1 ∧ k = i" "i + 1 = j + k + n");

    "#1110: a check that runs out of rows suggests no dead code" >:: (fun () ->
      let saved_rows = !GuardBudget.search_max_rows in
      let settings = { (SearchWiring.settings_of_globals ()) with nodeadcode = true } in
      let q = make_bvs_q ~bvs:VarSet.empty ~unis:[n] in
      let call = mk_abd_call ~rigid_params:(VarSet.singleton n) () in
      let brs = [true, [], parse_num_formula "n <= 0",
                 parse_num_formula "1 <= n ∧ n <= 2"] in
      (* One row proves the contradiction, and another one shows the conclusion
         to hold by itself. None is left to look for a parameter to blame. *)
      List.iter (fun rows ->
          Fun.protect ~finally:(fun () -> GuardBudget.search_max_rows := saved_rows) (fun () ->
              GuardBudget.search_max_rows := rows;
              match run_n ~settings q call ~discard:[] ~negatives:[] brs with
              | Error (Terms.Contradiction (Num_sort, msg, _, _), flags) ->
                assert_equal ~printer:Fun.id NumLogic.contradictory_arm_msg msg;
                assert_bool (Printf.sprintf "dead code suggested with %d rows" rows)
                  (not flags.deadcode)
              | Error (e, _) -> assert_failure (Printexc.to_string e)
              | Ok _ -> assert_failure "no answer meets the conclusion"))
        [1; 2; 3; saved_rows]);

    "#1106: the rigid-precondition probe re-sorts its candidates" >::: (
      let i = iv "i" and j = iv "j" and k = iv "k" and m = iv "m" in
      (* Only [k] and [i] are comparable, so an order places [i] and [j] as it
         meets them. The branch meets [k] first. The probe reads only the
         premises over rigid parameters, and there it meets [i] first. *)
      let q = {
        empty_q with
        cmp_v = (fun x y ->
            if x = k && y = i then Left_of
            else if x = i && y = k then Right_of
            else Same_quant);
        uni_v = (fun _ -> true);
      } in
      (* Neither goal follows from its premise, and there is no parameter to
         constrain. *)
      let refuses name prem goal = name >:: (fun () ->
          let call = mk_abd_call ~rigid_params:(vars_of_list [i; j; m]) () in
          match N.abd ~settings:(SearchWiring.settings_of_globals ()) q call
                  ~discard:[] ~negatives:[]
                  [true, [], parse_num_formula prem, parse_num_formula goal] with
          | Error (Terms.NoAnswer (Num_sort, _, _, _), _) -> ()
          | Error (e, _) -> assert_failure (Printexc.to_string e)
          | Ok _ -> assert_failure "expected a refusal") in
      [refuses "projection" "k ≤ j ∧ i ≤ j ∧ m ≤ i + j" "m = i + j";
       refuses "substitution" "k ≤ j ∧ i ≤ j ∧ m = j" "m ≤ i + j"]);

    "c3: #383 real seeded-probe control through Native_num_sort.abd" >:: (fun () ->
      (* Dead extremum arm keeps sibling live under nodeadcode; zero fail budget
         stops main search; seeded probe finds branch solvable and keeps num_fail set. *)
      let saved_fail_timeout = !SearchConfig.num_abd_fail_timeout_count
      and saved_nodead = !Defs.nodeadcode in
      Fun.protect ~finally:(fun () ->
          SearchConfig.num_abd_fail_timeout_count := saved_fail_timeout;
          Defs.nodeadcode := saved_nodead) (fun () ->
          SearchConfig.num_abd_fail_timeout_count := 0;
          Defs.nodeadcode := true;
          let bvs = vars_of_list [x; k; i; j] in
          let q = make_bvs_q ~bvs ~unis:[] in
          let call = mk_abd_call ~bvs () in
          let settings = { (SearchWiring.settings_of_globals ()) with nodeadcode = true } in
          let br prem concl =
            true, [],
            (if prem = "" then [] else parse_num_formula prem),
            parse_num_formula concl in
          let brs = [
            br "" "x = k";
            br "min(k, 5 + -i) <= 0" "i <= 0";
            br "i <= 9" "1 <= x";
            br "j <= 0" "j <= i";
          ] in
          match run_n ~settings q call ~discard:[] ~negatives:[] brs with
          | Error (Terms.NoAnswer (Num_sort, _, _, _), flags) ->
            assert_bool "#383: solvable failing branch keeps num_fail set" flags.num_fail
          | _ -> assert_failure "#383: expected NoAnswer(Num_sort) with num_fail=true"));

    "c3: #472 real guard-budget probe control through Native_num_sort.abd" >:: (fun () ->
      let bvs = vars_of_list [n; k] in
      let q = make_bvs_q ~bvs ~unis:[m] in
      let call = mk_abd_call ~bvs () in
      let settings = SearchWiring.settings_of_globals () in
      let probe_brs = [
        true, [], [], parse_num_formula "0 <= k ∧ k <= n ∧ n <= 10";
        true, [], parse_num_formula "0 <= n", parse_num_formula "m <= 0 ∧ 1 <= m";
      ] in
      let second_brs = [
        true, [], parse_num_formula "0 <= n", parse_num_formula "n <= 5";
      ] in
      let run_probe () =
        match N.abd ~settings q call ~discard:[] ~negatives:[] probe_brs with
        | Error (Terms.NoAnswer (Num_sort, _, _, _), _) -> ()
        | _ -> assert_failure "#472: probe_brs must fail with NoAnswer(Num_sort)" in
      let run_second () =
        match N.abd ~settings q call ~discard:[] ~negatives:[] second_brs with
        | Ok _ -> ()
        | Error (e, _) -> assert_failure ("#472: second_brs failed: " ^ Printexc.to_string e) in
      let measure f =
        let budget = GuardBudget.make_guard_search_budget () in
        let (), lines = Trace.capture (fun () ->
            GuardBudget.with_guard_search_budget budget f;
            GuardBudget.trace_guard_search_budget budget) in
        let line = List.find (String.starts_with ~prefix:"TRACE guard_work ") lines in
        Scanf.sscanf line "TRACE guard_work used=%d limit=%d" (fun used _ -> used) in
      let w_probe, probe_reached =
        TestFixtures.reached_during (fun () -> measure run_probe) in
      let w_probe_disabled =
        Strategy.without ["fixed_for_retry"] (fun () -> measure run_probe) in
      assert_bool "#472: failed fixed_for_retry probe charges strictly more guard work"
        (w_probe > w_probe_disabled);
      assert_bool "#472: failed probe without budget stop leaves fixed_for_retry unreached"
        (not (List.memq Strategy.fixed_for_retry probe_reached));
      let w_second = Strategy.without [] (fun () -> measure run_second) in
      assert_bool "#472: second_brs charges positive guard work" (w_second > 0);
      let combined_limit = max w_probe w_second in
      let saved_work = !GuardBudget.guard_abduction_work in
      GuardBudget.guard_abduction_work := combined_limit;
      Fun.protect ~finally:(fun () -> GuardBudget.guard_abduction_work := saved_work) (fun () ->
          let shared = GuardBudget.make_guard_search_budget () in
          let hit_limit, reached_shared =
            TestFixtures.reached_during (fun () ->
                try
                  GuardBudget.with_guard_search_budget shared (fun () ->
                      run_probe ();
                      run_second ());
                  false
                with NumDefs.Guard_search_limit _ -> true) in
          assert_bool "#472: running both on shared budget hits Guard_search_limit" hit_limit;
          assert_bool "#472: shared budget records intervention"
            (GuardBudget.guard_budget_intervened shared);
          assert_bool "#472: contributing probe marked reached on shared budget stop"
            (List.memq Strategy.fixed_for_retry reached_shared)));

    "c3: R6 normalized integrality in installed SearchWiring.native_sorts and SearchChecks.allow_fractional" >:: (fun () ->
      let q = make_bvs_q ~bvs:VarSet.empty ~unis:[n] in
      let call = mk_abd_call ~bvs:VarSet.empty ~allow_fractional:(fun _ -> false) () in
      let settings = SearchWiring.settings_of_globals () in
      let r_num = rv "r" in
      let r_atom = Leq (Cst (0, 1), Lin (1, 1, r_num), loc) in
      let half_n = Lin (1, 2, n) in
      let two_n_unnorm = Add [Add [half_n; half_n]; Add [half_n; half_n]] in
      let prem = [
        Leq (two_n_unnorm, Cst (1, 1), loc);
        Leq (Cst (0, 1), Lin (1, 1, n), loc);
        r_atom;
      ] in
      let concl = [Leq (Lin (1, 1, n), Cst (0, 1), loc)] in
      let brs = [true, [], prem, concl] in
      let res_n, trace_n =
        Trace.capture ~search:true ~answers:false (fun () ->
            run_installed_num_abd ~settings q call ~discard:[] ~negatives:[] brs) in
      (match res_n with
       | Ok ((_, []), _) -> ()
       | Ok ((_, ans), _) ->
         assert_failure ("R6: expected discharged empty answer, got " ^
                         Terms.pr_to_str NumDefs.pr_formula ans)
       | Error (e, _) ->
         assert_failure ("R6: expected Ok([], _), got Error " ^ Printexc.to_string e));
      assert_bool "R6: installed numeric sort emitted TRACE num_proved"
        (List.exists (String.starts_with ~prefix:"TRACE num_proved ") trace_n);
      let x_num = rv "x_r" in
      let mixed_atom = Leq (Lin (1, 1, x_num), Lin (1, 1, n), loc) in
      assert_bool "mixed-sort atom is not integral" (not (NumDefs.is_integral_atom mixed_atom));
      let raw_br : Problem.raw_branch = {
        is_nonrec = true;
        prem = [Terms.A (Terms.Num_atom mixed_atom)];
        concl = [];
      } in
      let allow = SearchChecks.allow_fractional [raw_br] in
      assert_bool "SearchChecks.allow_fractional whitelists written mixed-sort atom"
        (allow mixed_atom));

    "c3: R7 per-invocation flag isolation and settings.nodeadcode ownership" >:: (fun () ->
      let saved_flags = Defs.save_solver_flags ()
      and saved_nodead = !Defs.nodeadcode
      and saved_cands = !SearchConfig.num_abd_candidates_count in
      Fun.protect ~finally:(fun () ->
          Defs.restore_solver_flags saved_flags;
          Defs.nodeadcode := saved_nodead;
          SearchConfig.num_abd_candidates_count := saved_cands) (fun () ->
          Defs.clear_solver_flags ();
          SearchConfig.num_abd_candidates_count := 0;
          let bvs = vars_of_list [n; m] in
          let q = make_bvs_q ~bvs ~unis:[k] in
          let call = mk_abd_call ~bvs () in
          let settings = SearchWiring.settings_of_globals () in
          (match N.abd ~settings q call ~discard:[] ~negatives:[]
                   [true, [], parse_num_formula "0 <= n", parse_num_formula "n <= m"] with
           | Error (_, flags) ->
             assert_bool "returned flags record num_candidates" flags.num_candidates
           | Ok _ -> assert_failure "expected refusal with abd_candidates_count=0");
          assert_equal ~msg:"global Defs.solver_flags stayed clear after native abd"
            Defs.empty_solver_flags (Defs.save_solver_flags ());
          SearchConfig.num_abd_candidates_count := saved_cands;
          (match N.abd ~settings q call ~discard:[] ~negatives:[] [] with
           | Ok ((_, []), flags) ->
             assert_equal ~msg:"empty call flags clear" Defs.empty_solver_flags flags
           | _ -> assert_failure "expected Ok([], empty_flags) on empty branches");
          (match N.abd ~settings q call ~discard:[] ~negatives:[]
                   [true, [], parse_num_formula "0 <= n", parse_num_formula "n <= m"] with
           | Ok (_, flags) ->
             assert_equal ~msg:"clean call flags clear" Defs.empty_solver_flags flags
           | Error (e, _) -> assert_failure ("expected Ok on clean call: " ^ Printexc.to_string e));
          Defs.nodeadcode := false;
          let dead_brs = [
            true, [], parse_num_formula "n <= 0 ∧ 1 <= n", parse_num_formula "n = 0";
          ] in
          let settings_nd = { settings with nodeadcode = true } in
          (match N.abd ~settings:settings_nd q call ~discard:[] ~negatives:[] dead_brs with
           | Error (Terms.Contradiction _, flags) ->
             assert_bool "settings.nodeadcode=true rejects dead premise with deadcode=true"
               flags.deadcode
           | _ -> assert_failure "expected Contradiction when settings.nodeadcode=true");
          assert_bool "Defs.deadcode_flag stayed false" (not !Defs.deadcode_flag);
          Defs.nodeadcode := true;
          let settings_allow = { settings with nodeadcode = false } in
          match N.abd ~settings:settings_allow q call ~discard:[] ~negatives:[] dead_brs with
          | Ok ((_, []), flags) ->
            assert_bool "settings.nodeadcode=false accepts dead premise with deadcode=false"
              (not flags.deadcode)
          | _ -> assert_failure "expected Ok when settings.nodeadcode=false"));

    "c3: CLI knob plumbing for native abd" >:: (fun () ->
      let bvs = vars_of_list [n; m; i; j] in
      let q = make_bvs_q ~bvs ~unis:[k] in
      let call = mk_abd_call ~bvs () in
      let settings = SearchWiring.settings_of_globals () in
      let saved_no_abd = !SearchConfig.no_num_abduction in
      Fun.protect ~finally:(fun () -> SearchConfig.no_num_abduction := saved_no_abd) (fun () ->
          SearchConfig.no_num_abduction := true;
          let brs = [true, [], parse_num_formula "0 <= n", parse_num_formula "n <= m"] in
          match run_n ~settings q call ~discard:[] ~negatives:[] brs with
          | Ok ((_, []), _) -> ()
          | _ -> assert_failure "no_num_abduction=true must return empty formula");
      let saved_cands = !SearchConfig.num_abd_candidates_count in
      Fun.protect ~finally:(fun () -> SearchConfig.num_abd_candidates_count := saved_cands) (fun () ->
          SearchConfig.num_abd_candidates_count := 0;
          let brs = [true, [], parse_num_formula "0 <= n", parse_num_formula "n <= m"] in
          match run_n ~settings q call ~discard:[] ~negatives:[] brs with
          | Error (_, fl) -> assert_bool "abd_candidates_count=0 sets num_candidates" fl.num_candidates
          | Ok _ -> assert_failure "expected refusal at abd_candidates_count=0");
      let saved_to = !GuardBudget.abd_timeout_count in
      Fun.protect ~finally:(fun () -> GuardBudget.abd_timeout_count := saved_to) (fun () ->
          GuardBudget.abd_timeout_count := 0;
          let brs = [true, [], parse_num_formula "0 <= n", parse_num_formula "n <= m"] in
          match run_n ~settings q call ~discard:[] ~negatives:[] brs with
          | Error (_, fl) -> assert_bool "abd_timeout_count=0 sets num_timeout" fl.num_timeout
          | Ok _ -> assert_failure "expected refusal at abd_timeout_count=0");
      let saved_rot = !SearchConfig.num_abd_rotations
      and saved_prune = !SearchConfig.num_abd_prune_at
      and saved_rew = !SearchConfig.reward_constrn
      and saved_aff = !SearchConfig.affine_penalty
      and saved_comp = !SearchConfig.complexity_penalty
      and saved_scale = !SearchConfig.complexity_scale
      and saved_mg = !SearchConfig.num_more_general
      and saved_rev = !SearchConfig.revert_csts
      and saved_pbl = !SearchConfig.prefer_bound_to_local
      and saved_pbo = !SearchConfig.prefer_bound_to_outer
      and saved_o1 = !SearchConfig.only_off_by_1
      and saved_cap = !SearchConfig.concl_abd_penalty
      and saved_dp = !SearchConfig.discard_penalty
      and saved_npv = !SearchConfig.nonparam_vars_penalty in
      Fun.protect ~finally:(fun () ->
          SearchConfig.num_abd_rotations := saved_rot;
          SearchConfig.num_abd_prune_at := saved_prune;
          SearchConfig.reward_constrn := saved_rew;
          SearchConfig.affine_penalty := saved_aff;
          SearchConfig.complexity_penalty := saved_comp;
          SearchConfig.complexity_scale := saved_scale;
          SearchConfig.num_more_general := saved_mg;
          SearchConfig.revert_csts := saved_rev;
          SearchConfig.prefer_bound_to_local := saved_pbl;
          SearchConfig.prefer_bound_to_outer := saved_pbo;
          SearchConfig.only_off_by_1 := saved_o1;
          SearchConfig.concl_abd_penalty := saved_cap;
          SearchConfig.discard_penalty := saved_dp;
          SearchConfig.nonparam_vars_penalty := saved_npv) (fun () ->
          let bvs_rot = vars_of_list [n; m] in
          let q_rot = make_bvs_q ~bvs:bvs_rot ~unis:[] in
          let call_rot = mk_abd_call ~bvs:bvs_rot () in
          let brs_rot = [true, [], parse_num_formula "n = 0", parse_num_formula "m = 0"] in
          let disc_rot = [parse_num_formula "m = 0"] in
          SearchConfig.num_abd_rotations := 0;
          let rn0 = run_n ~settings q_rot call_rot ~discard:disc_rot ~negatives:[] brs_rot in
          assert_bool "abd_rotations=0 refuses rotated answer" (Result.is_error rn0);
          SearchConfig.num_abd_rotations := 2;
          let rn2 = run_n ~settings q_rot call_rot ~discard:disc_rot ~negatives:[] brs_rot in
          assert_bool "abd_rotations=2 finds rotated answer" (Result.is_ok rn2);
          SearchConfig.num_abd_prune_at := 1;
          let rnp = run_n ~settings q_rot call_rot ~discard:disc_rot ~negatives:[] brs_rot in
          assert_bool "abd_prune_at=1 prunes 1-var rotation" (Result.is_error rnp);
          SearchConfig.num_abd_prune_at := 2;
          let rnp2 = run_n ~settings q_rot call_rot ~discard:disc_rot ~negatives:[] brs_rot in
          assert_bool "abd_prune_at=2 keeps 1-var rotation" (Result.is_ok rnp2);
          SearchConfig.num_abd_prune_at := saved_prune;
          let brs_score = [
            true, [], parse_num_formula "m <= 5 ∧ 0 <= m", parse_num_formula "n <= 5";
          ] in
          SearchConfig.affine_penalty := 100;
          let rn_hi = run_n ~settings q call ~discard:[] ~negatives:[] brs_score in
          SearchConfig.affine_penalty := -100;
          let rn_lo = run_n ~settings q call ~discard:[] ~negatives:[] brs_score in
          assert_bool "affine_penalty changes chosen bound" (rn_hi <> rn_lo);
          SearchConfig.affine_penalty := saved_aff;
          SearchConfig.reward_constrn := -5;
          SearchConfig.complexity_penalty := 4.0;
          SearchConfig.complexity_scale := `Pow 2.0;
          SearchConfig.num_more_general := true;
          SearchConfig.revert_csts := false;
          SearchConfig.prefer_bound_to_local := true;
          SearchConfig.prefer_bound_to_outer := true;
          SearchConfig.only_off_by_1 := true;
          SearchConfig.concl_abd_penalty := 12;
          SearchConfig.discard_penalty := 10;
          SearchConfig.nonparam_vars_penalty := 12;
          let brs_pref = [
            true, [], parse_num_formula "0 <= n ∧ n <= m ∧ m <= i", parse_num_formula "n <= i";
            true, [], parse_num_formula "j = 0 ∧ m = 0", parse_num_formula "n = 0 ∧ i = 0";
          ] in
          let rn_p =
            run_n ~settings q
              (mk_abd_call ~bvs ~nonparam_vars:(VarSet.singleton m)
                 ~upward_of:(fun a b -> a = n && b = i) ())
              ~discard:[parse_num_formula "n <= m"] ~negatives:[] brs_pref in
          assert_bool "non-default scoring/preference knobs solve cleanly" (Result.is_ok rn_p)));
  ]

type r4_counts = {
  mutable prem_total : int;
  mutable prem_hits : int;
  mutable concl_total : int;
  mutable concl_hits : int;
  mutable live_total : int;
  mutable live_hits : int;
  mutable guarded_total : int;
  mutable guarded_hits : int;
  mutable hit_rows_pos : int;
  mutable validate_limits : (int * int) list;
  mutable cutoff_tripped : bool;
  mutable misses_after_cutoff : int;
  mutable hits_after_cutoff : int;
}

let fresh_r4_counts () = {
  prem_total = 0; prem_hits = 0;
  concl_total = 0; concl_hits = 0;
  live_total = 0; live_hits = 0;
  guarded_total = 0; guarded_hits = 0;
  hit_rows_pos = 0;
  validate_limits = [];
  cutoff_tripped = false;
  misses_after_cutoff = 0;
  hits_after_cutoff = 0;
}

let run_observed_abd ~settings q call ~discard ~negatives brs =
  let counts = fresh_r4_counts () in
  let call_hits = ref 0 in
  let call_misses = ref 0 in
  let call_cutoff = ref false in
  let module Observed = NumSort.Make (NumLogic) (struct
      let env () =
        let base = SearchWiring.num_env () in
        let on_event ev =
          (match ev with
           | NumEnv.Abd _ ->
             call_hits := 0;
             call_misses := 0;
             call_cutoff := false
           | NumEnv.Limit { check = "abd_branches.validate"; used; limit } ->
             counts.validate_limits <- (used, limit) :: counts.validate_limits
           | _ -> ());
          base.on_event ev in
        let on_validate ({ NumEnv.kind; hit; rows; guarded; _ } : NumEnv.validate_solve) =
          if guarded then (
            counts.guarded_total <- counts.guarded_total + 1;
            if hit then counts.guarded_hits <- counts.guarded_hits + 1)
          else (
            if hit && rows > 0 then
              counts.hit_rows_pos <- counts.hit_rows_pos + 1;
            if !call_cutoff then (
              if hit then counts.hits_after_cutoff <- counts.hits_after_cutoff + 1
              else counts.misses_after_cutoff <- counts.misses_after_cutoff + 1)
            else (
              if hit then incr call_hits
              else (
                incr call_misses;
                if !call_misses >= 1024 &&
                   !call_hits * 10 < !call_hits + !call_misses then (
                  call_cutoff := true;
                  counts.cutoff_tripped <- true)));
            match kind with
            | NumEnv.Validate_prem ->
              counts.prem_total <- counts.prem_total + 1;
              if hit then counts.prem_hits <- counts.prem_hits + 1
            | NumEnv.Validate_concl ->
              counts.concl_total <- counts.concl_total + 1;
              if hit then counts.concl_hits <- counts.concl_hits + 1
            | NumEnv.Validate_live ->
              counts.live_total <- counts.live_total + 1;
              if hit then counts.live_hits <- counts.live_hits + 1) in
        { base with NumEnv.on_event; on_validate = Some on_validate }
    end) in
  let res = Observed.abd ~settings q call ~discard ~negatives brs in
  res, counts

let c4_validate_memo_tests =
  let make_q_unis ~unis =
    let is_uni v = VarSet.mem v unis in
    {
      empty_q with
      uni_v = is_uni;
      cmp_v = (fun a b ->
          if a = b then Same_quant
          else match is_uni a, is_uni b with
            | false, false -> Same_params
            | false, true -> Left_of
            | true, false -> Right_of
            | true, true -> Same_quant);
    } in
  let br_of (prem, concl) =
    true, [],
    (if prem = "" then [] else parse_num_formula prem),
    parse_num_formula concl in
  let run_brs_observed ~settings ~unis pairs =
    let brs = List.map br_of pairs in
    let qc = {
      empty_q with
      cmp_v = (fun _ _ -> Same_params);
      uni_v = (fun v -> VarSet.mem v unis);
    } in
    let bvs =
      List.fold_left (fun acc (_, _, _, c) ->
          VarSet.union acc (VarSet.diff (fvs_formula c) unis))
        VarSet.empty brs in
    let call = mk_abd_call ~bvs () in
    Terms.preserving_fresh_ids (fun () ->
        run_observed_abd ~settings qc call ~discard:[] ~negatives:[] brs) in
  let run_case ~settings ~unis ?(discard = []) pairs =
    let brs = List.map br_of pairs in
    let all_vs =
      List.fold_left (fun acc (_, _, p, c) ->
          VarSet.union acc (VarSet.union (fvs_formula p) (fvs_formula c)))
        VarSet.empty brs in
    let bvs = VarSet.diff all_vs unis in
    let q = make_q_unis ~unis in
    let call = mk_abd_call ~bvs () in
    Terms.preserving_fresh_ids (fun () ->
        run_observed_abd ~settings q call ~discard ~negatives:[] brs) in
  let ans_of_ok label = function
    | Ok ((_, ans), _) -> ans
    | Error (e, _) -> assert_failure (label ^ ": expected Ok, got " ^ Printexc.to_string e) in
  [
    "#1106: an exception in one probe of a branch leaves the next probe to decide" >:: (fun () ->
      (* The last branch asks for x ≤ 0 against 1 ≤ x. With no failures
         allowed, the search stops there and probes the branch, first alone
         and then seeded with x = k. Either probe finds it unsolvable. *)
      let brs = List.map br_of ["", "x = k"; "", "1 <= x"; "i <= 9", "x <= 0"] in
      let bvs = List.fold_left (fun acc (_, _, _, c) ->
          VarSet.union acc (fvs_formula c)) VarSet.empty brs in
      let q = { empty_q with cmp_v = (fun _ _ -> Same_params); uni_v = (fun _ -> false) } in
      let run fault =
        let probes = ref 0 and inside = ref false and stops = ref [] in
        let module Probed = NumSort.Make (NumLogic) (struct
            let env () = {
              (SearchWiring.num_env ()) with
              NumEnv.quietly = { quietly = fun f ->
                  incr probes;
                  inside := true;
                  Fun.protect ~finally:(fun () -> inside := false) f };
              on_validate = Some (fun _ ->
                  if !inside && !probes = 1 then Option.iter raise fault);
            }
          end) in
        let settings = {
          (SearchWiring.settings_of_globals ()) with
          nodeadcode = true;
          on_joint_stop = (fun stop -> stops := stop.JointAbd.probe :: !stops);
        } in
        let res = Terms.preserving_fresh_ids (fun () ->
            Probed.abd ~settings q (mk_abd_call ~bvs ()) ~discard:[] ~negatives:[] brs) in
        let num_fail = match res with
          | Error (_, flags) -> flags.num_fail
          | Ok _ -> assert_failure "expected the zero fail budget to stop abduction" in
        !probes, !stops, num_fail in
      let saved = !SearchConfig.num_abd_fail_timeout_count in
      Fun.protect ~finally:(fun () -> SearchConfig.num_abd_fail_timeout_count := saved)
        (fun () ->
           SearchConfig.num_abd_fail_timeout_count := 0;
           assert_equal ~msg:"the first probe decides" (1, [JointAbd.Resolved], false)
             (run None);
           assert_equal ~msg:"the seeded probe decides after an overflow"
             (2, [JointAbd.Resolved], false)
             (run (Some (NumDefs.Coefficient_overflow Defs.dummy_loc)));
           List.iter (fun fault ->
               assert_bool (Printexc.to_string fault ^ " escapes the probe")
                 (match run (Some fault) with
                  | exception exn -> exn = fault
                  | _ -> false))
             [Defs.Attempt_timeout; Not_found]));

    "#1110: validation under a contract starts from the larger state" >:: (fun () ->
      let rigid_params = fvs_formula (parse_num_formula "0 <= n") in
      let bvs = fvs_formula (parse_num_formula "0 <= i + j + l + m") in
      let q = make_q_unis ~unis:(fvs_formula (parse_num_formula "k + k1 <= k2")) in
      let settings = { (SearchWiring.settings_of_globals ()) with nodeadcode = true } in
      let observe brs =
        let seen = ref [] in
        let module Observed = NumSort.Make (NumLogic) (struct
            let env () = {
              (SearchWiring.num_env ()) with
              NumEnv.on_validate = Some (fun v -> seen := v :: !seen) }
          end) in
        let res = Terms.preserving_fresh_ids (fun () ->
            Observed.abd ~settings q (mk_abd_call ~bvs ~rigid_params ())
              ~discard:[] ~negatives:[] brs) in
        ignore (ans_of_ok "abduction under a contract" res);
        (* Whether each query solved has more equations than its state *)
        List.filter_map (fun { NumEnv.kind; hit; joined; input = { state = eqs, _, _, _; eqn; _ }; _ } ->
            if hit || kind = NumEnv.Validate_concl then None
            else Some (kind, List.length eqn > NumLogic.MonMap.cardinal eqs, joined)) !seen in
      (* The candidate binds one variable per branch, so it soon has more
         equations than a premise. The requirements of the last two branches
         share no variable with it, so there only the premise is checked. *)
      let brs last = List.map br_of [
          "0 <= n", "i = n";
          "1 <= n", "j = n + 1";
          "2 <= n ∧ k = n", "l = k + 2";
          "3 <= n", "m = n + 3";
          "0 <= n ∧ i <= n + 1 ∧ k1 = 3 ∧ k2 = 4", "0 <= k1"] @ [last] in
      let linear = observe (brs (br_of ("0 <= n ∧ i <= n + 1 ∧ 3 <= k2", "0 <= k2"))) in
      List.iter (fun (_, larger, joined) ->
          assert_equal ~printer:string_of_bool larger joined) linear;
      assert_bool "no smaller candidate"
        (List.exists (fun (_, larger, _) -> not larger) linear);
      List.iter (fun (kind, label) ->
          assert_bool (label ^ ": no larger candidate")
            (List.exists (fun (kind', _, joined) -> kind' = kind && joined) linear))
        [NumEnv.Validate_prem, "premise"; NumEnv.Validate_live, "liveness"];
      (* Joining may charge other rows for a product, so no query with one
         is joined. The other branches still are. *)
      let k2 = Lin (1, 1, VNam (Num_sort, "k2")) in
      let last joinable =
        let square = if joinable then k2 else Mul [k2; k2] in
        let prem = parse_num_formula "0 <= n ∧ i <= n + 1 ∧ 3 <= k2"
                   @ NumLogic.sort_formula [A (Num_atom (Leq (k2, square, dummy_loc)))] in
        true, [], prem, parse_num_formula "0 <= k2" in
      let live joinable = List.filter_map (fun (kind, larger, joined) ->
          if kind = NumEnv.Validate_live && larger then Some joined else None)
          (observe (brs (last joinable))) in
      assert_bool "a linear premise is joined" (List.mem true (live true));
      let nonlinear = live false in
      assert_bool "no query with a product" (nonlinear <> []);
      assert_bool "a premise with a product is not joined" (not (List.mem true nonlinear)));

    "c4: R4 validate memo records prem/concl/live hits on full #361 matrix" >:: (fun () ->
      let settings = { (SearchWiring.settings_of_globals ()) with nodeadcode = true } in
      let saved_nd = !Defs.nodeadcode in
      Fun.protect ~finally:(fun () -> Defs.nodeadcode := saved_nd) (fun () ->
          Defs.nodeadcode := true;
          List.iter (fun (c : NumLogicTest.validate_case_361) ->
              let unis = fvs_formula (parse_num_formula c.unis_str) in
              List.iter (fun (label, pairs) ->
                  let rn, counts = run_brs_observed ~settings ~unis pairs in
                  assert_bool ("#331 " ^ label ^ " must fail") (Result.is_error rn);
                  if c.check_cache_hits then (
                    assert_bool ("#331 " ^ label ^ " hits prem cache") (counts.prem_hits > 0);
                    assert_bool ("#331 " ^ label ^ " hits concl cache") (counts.concl_hits > 0)))
                c.refusal_cases;
              let rn_ok, _ = run_brs_observed ~settings ~unis c.ok_branches in
              let ok_ans = ans_of_ok ("#331 " ^ c.ok_label) rn_ok in
              assert_bool c.live_label
                (Aux.is_right (NumLogic.satisfiable
                                 (ok_ans @ parse_num_formula c.live_witness)));
              Option.iter (fun (msg, formula) ->
                  assert_bool msg
                    (NumLogic.implies_cnj (NumLogic.satisfiable_exn ok_ans)
                       (parse_num_formula formula)))
                c.implied_check)
            NumLogicTest.cases_361;
          let live_unis = fvs_formula (parse_num_formula "0<=j1 ∧ 0<=j2 ∧ 0<=j3 ∧ 0<=j5") in
          let _rn_lv, c_lv = run_case ~settings ~unis:live_unis [
              "", "1 <= max(n, m)";
              "m <= 0", "1 <= n";
              "0 <= n ∧ n <= 5", "0 <= j5";
              "0 <= j1 ∧ 0 <= j2 ∧ 0 <= j3", "0 = max(n, k)";
            ] in
          assert_bool
            (Printf.sprintf "multi-branch Validate_live hits live cache (total=%d hits=%d)"
               c_lv.live_total c_lv.live_hits)
            (c_lv.live_hits > 0)));

    "c4: R4 validate memo bypasses caching under active guard budget" >:: (fun () ->
      let settings = { (SearchWiring.settings_of_globals ()) with nodeadcode = true } in
      let saved_nd = !Defs.nodeadcode in
      Fun.protect ~finally:(fun () -> Defs.nodeadcode := saved_nd) (fun () ->
          Defs.nodeadcode := true;
          let pat_opt_unis = fvs_formula (parse_num_formula "0<=n_pat ∧ 0<=j1 ∧ 0<=j2 ∧ 0<=j3") in
          let brs = List.map br_of [
              "", "1 <= max(n, m)";
              "m <= 0 ∧ n_pat = n", "1 <= n_pat";
              "0 <= j1 ∧ 0 <= j2 ∧ 0 <= j3", "0 = max(n, k)";
            ] in
          let all_vs =
            List.fold_left (fun acc (_, _, p, c) ->
                VarSet.union acc (VarSet.union (fvs_formula p) (fvs_formula c)))
              VarSet.empty brs in
          let bvs = VarSet.diff all_vs pat_opt_unis in
          let q = make_q_unis ~unis:pat_opt_unis in
          let call = mk_abd_call ~bvs () in
          let measure f =
            let budget = GuardBudget.make_guard_search_budget () in
            let res_ref = ref None in
            let (), lines = Trace.capture (fun () ->
                GuardBudget.with_guard_search_budget budget (fun () -> res_ref := Some (f ()));
                GuardBudget.trace_guard_search_budget budget) in
            let line = List.find (String.starts_with ~prefix:"TRACE guard_work ") lines in
            let used = Scanf.sscanf line "TRACE guard_work used=%d limit=%d" (fun u _ -> u) in
            Option.get !res_ref, used in
          let (_rn, counts), w_n =
            measure (fun () ->
                Terms.preserving_fresh_ids (fun () ->
                    run_observed_abd ~settings q call ~discard:[] ~negatives:[] brs)) in
          assert_bool "guarded R4 charges positive guard work" (w_n > 0);
          assert_bool "guarded R4 observes guarded validate solves" (counts.guarded_total > 0);
          assert_equal ~msg:"guarded R4 performs zero cache hits" ~printer:string_of_int
            0 counts.guarded_hits));

    "c4: R4 validate memo replays cached row charges and matches row-budget controls" >:: (fun () ->
      let settings = { (SearchWiring.settings_of_globals ()) with nodeadcode = true } in
      let saved_nd = !Defs.nodeadcode
      and saved_rows = !GuardBudget.search_max_rows
      and saved_ft = !SearchConfig.num_abd_fail_timeout_count in
      Fun.protect ~finally:(fun () ->
          Defs.nodeadcode := saved_nd;
          GuardBudget.search_max_rows := saved_rows;
          SearchConfig.num_abd_fail_timeout_count := saved_ft) (fun () ->
          Defs.nodeadcode := true;
          GuardBudget.search_max_rows := 2;
          let rn_lim, c_lim = run_case ~settings ~unis:VarSet.empty [
              "", "j<=0 ∧ -j<=2";
              "-k<=2", "i+j+1<=2 ∧ 0<=-k ∧ j<=1";
            ] in
          assert_bool "row limit stops numeric candidate validation" (Result.is_error rn_lim);
          assert_bool "abd_branches.validate limit fires at (2, 2)"
            (List.mem (2, 2) c_lim.validate_limits);
          let split_branch =
            true, [], parse_num_formula "0=min(i, 1 + -i) ∧ 0<=j", parse_num_formula "i<=j" in
          let kd_branches = [
            split_branch;
            split_branch;
            true, [], parse_num_formula "0<=i ∧ i<=2", parse_num_formula "j<=0";
            true, [], parse_num_formula "k<=i ∧ m<=i ∧ l<=i", parse_num_formula "j<=0";
          ] in
          let kd_public = vars_of_list (List.map iv ["i"; "j"; "k"; "m"; "l"]) in
          let kd_q = { empty_q with cmp_v = (fun _ _ -> Same_params) } in
          let kd_call = mk_abd_call ~bvs:kd_public () in
          let kd_settings = { (SearchWiring.settings_of_globals ()) with nodeadcode = false } in
          Defs.nodeadcode := false;
          let run_kd disabled =
            Strategy.without disabled (fun () ->
                GuardBudget.search_max_rows := 2;
                let (rn, c_kd), lines_n = Trace.capture (fun () ->
                    Terms.preserving_fresh_ids (fun () ->
                        run_observed_abd ~settings:kd_settings kd_q kd_call
                          ~discard:[] ~negatives:[] kd_branches)) in
                let msg = match rn with
                  | Error (Terms.Contradiction (Num_sort, msg, _, _), _) -> msg
                  | _ -> assert_failure "kept-dead retry expected Contradiction(Num_sort)" in
                msg, lines_n, c_kd) in
          let first_msg, first_lines, c_first = run_kd ["keep_discarded_retry"] in
          assert_bool first_msg (String.starts_with ~prefix:"A branch discarded as dead code" first_msg);
          assert_bool ("pass 1 hit abd_branches.validate row limit:\n" ^ String.concat "\n" first_lines)
            (c_first.validate_limits = [] &&
             not (List.exists (String.starts_with ~prefix:"TRACE num_limit check=abd_branches.validate ")
                    first_lines));
          let retried_msg, retried_lines, c_kd = run_kd [] in
          assert_equal ~printer:Fun.id first_msg retried_msg;
          assert_bool "kept-dead retry hits abd_branches.validate limit (2, 2)"
            (List.mem (2, 2) c_kd.validate_limits &&
             List.exists (fun l ->
                 String.starts_with ~prefix:"TRACE num_limit check=abd_branches.validate used=2 limit=2" l)
               retried_lines);
          GuardBudget.search_max_rows := saved_rows;
          let rn_kd_ok, _ =
            Terms.preserving_fresh_ids (fun () ->
                run_observed_abd ~settings:kd_settings kd_q kd_call ~discard:[] ~negatives:[] kd_branches) in
          let kd_ans = ans_of_ok "kept-dead retry default budget" rn_kd_ok in
          assert_bool "kept-dead retry default budget implies i<=j /\\ j<=0"
            (NumLogic.implies_cnj (NumLogic.satisfiable_exn kd_ans)
               (parse_num_formula "i<=j ∧ j<=0"));
          Defs.nodeadcode := true;
          SearchConfig.num_abd_fail_timeout_count := 0;
          let replay_brs = [
            "", "x = k";
            "0 <= j ∧ j <= 2 ∧ -m <= 2",
            "m + j <= 4 ∧ -j <= 1 ∧ 0 <= max(m + j + -10, j + -m + 2)";
            "i <= 9", "1 <= x";
            "0 <= n", "k <= 0 ∧ 0 <= m";
          ] in
          let replay_unis = fvs_formula (parse_num_formula "0 <= n") in
          GuardBudget.search_max_rows := 20;
          let _rn_rep, c_rep = run_case ~settings ~unis:replay_unis replay_brs in
          assert_bool
            (Printf.sprintf "replay test exercises positive-row cache hits (got %d, prem=%d/%d concl=%d/%d)"
               c_rep.hit_rows_pos c_rep.prem_hits c_rep.prem_total c_rep.concl_hits c_rep.concl_total)
            (c_rep.hit_rows_pos > 0);
          GuardBudget.search_max_rows := 6;
          let rn_l, c_l = run_case ~settings ~unis:replay_unis replay_brs in
          assert_bool "seeded_validate row limit 6 exercises positive-row cache hit"
            (c_l.hit_rows_pos > 0);
          match rn_l with
          | Error (Terms.NoAnswer (Num_sort, _, _, _), fl) ->
            assert_bool "seeded_validate row limit 6 preserves num_fail=true via replayed charge"
              fl.num_fail
          | _ ->
            assert_failure "seeded_validate row limit 6 expected NoAnswer(Num_sort) with num_fail=true"));

    "c4: R4 validate memo disables past warmup on high-miss workload" >:: (fun () ->
      let settings = { (SearchWiring.settings_of_globals ()) with nodeadcode = false } in
      let saved_nd = !Defs.nodeadcode
      and saved_cands = !SearchConfig.num_abd_candidates_count
      and saved_to = !GuardBudget.abd_timeout_count in
      Fun.protect ~finally:(fun () ->
          Defs.nodeadcode := saved_nd;
          SearchConfig.num_abd_candidates_count := saved_cands;
          GuardBudget.abd_timeout_count := saved_to) (fun () ->
          Defs.nodeadcode := false;
          SearchConfig.num_abd_candidates_count := 5000;
          GuardBudget.abd_timeout_count := 5000;
          let unis = fvs_formula (parse_num_formula "0 <= i ∧ 0 <= j ∧ 0 <= k ∧ 0 <= l ∧ 0 <= m1") in
          let sum_all =
            "i1 + j1 + j2 + j3 + j4 + j5 + k1 + k2 + k3 + k4 + k5 + l1 + l2 + l3 + l4 + l5" in
          let passing =
            List.init 10 (fun idx ->
                let c = -10 - idx in
                Printf.sprintf "%d <= i1" c, Printf.sprintf "%d <= %s" c sum_all) in
          let _rn, c = run_case ~settings ~unis (
              ("i1 <= i ∧ " ^
               "j1 <= j ∧ j2 <= j ∧ j3 <= j ∧ j4 <= j ∧ j5 <= j ∧ " ^
               "k1 <= k ∧ k2 <= k ∧ k3 <= k ∧ k4 <= k ∧ k5 <= k ∧ " ^
               "l1 <= l ∧ l2 <= l ∧ l3 <= l ∧ l4 <= l ∧ l5 <= l",
               "1 <= i ∧ 0 <= j ∧ 0 <= k ∧ 0 <= l")
              :: passing
              @ ["0 <= m1", "i1 <= 0"]) in
          assert_bool "high-miss workload tripped adaptive cutoff" c.cutoff_tripped;
          assert_bool
            (Printf.sprintf "subsequent lookups after cutoff ran and missed (misses=%d, hits=%d)"
               c.misses_after_cutoff c.hits_after_cutoff)
            (c.misses_after_cutoff > 0 && c.hits_after_cutoff = 0)));

    "#545: NumEnv.case_split and NumSort.abd preserve non-Rows Projection_limit causes" >:: (fun () ->
      (* 1. NumEnv.case_split converts Rows exhaustion into case_split_limit_msg,
            while letting Expansion, Enumeration, and Unbounded propagate with
            their cause intact. *)
      let w_var name = [NumLogic.Coord.of_var (iv name), Num.num_of_int 1], Num.num_of_int 0, loc in
      let optis = [w_var "a", w_var "b"; w_var "c", w_var "d"] in
      let tight_env = {
        NumEnv.default_env with
        knobs = { NumEnv.default_knobs with search_max_rows = 1 };
      } in
      (match NumEnv.case_split tight_env "test.rows" ~cmp_v:compare
               ~intro_cho_ineq:true optis [] with
       | _ -> assert_failure "expected case_split to refuse Rows exhaustion"
       | exception Terms.NoAnswer (Num_sort, msg, None, _) ->
         assert_equal ~printer:Fun.id NumLogic.case_split_limit_msg msg
       | exception exn ->
         assert_failure ("expected NoAnswer(case_split_limit_msg), got " ^ Printexc.to_string exn));
      List.iter (fun cause ->
          let cmp_raise _ _ = raise (NumLogic.Projection_limit cause) in
          match NumEnv.case_split NumEnv.default_env "test.cause"
                  ~cmp_v:cmp_raise ~intro_cho_ineq:true optis [] with
          | _ ->
            assert_failure ("case_split must propagate " ^ NumDefs.solver_size_limit_msg cause)
          | exception NumLogic.Projection_limit got ->
            assert_equal ~printer:NumDefs.solver_size_limit_msg cause got
          | exception exn ->
            assert_failure
              (Printf.sprintf "case_split must propagate Projection_limit(%s), got %s"
                 (NumDefs.solver_size_limit_msg cause) (Printexc.to_string exn)))
        [NumDefs.Expansion; NumDefs.Enumeration; NumDefs.Unbounded];
      (* 2. NumSort.abd still converts Rows exhaustion into abd_projection_limit_msg
            and debits projection_exhausted, while propagating Expansion (on a real
            nested product) without converting it or debiting projection_exhausted. *)
      let exhausted = ref 0 in
      let guard = Some {
          NumEnv.spend_work = (fun _ _ -> ());
          separator_limit = ignore;
          separator_skip = (fun () -> false);
          projection_exhausted = (fun () -> incr exhausted);
          push_probe = ignore;
          pop_probe = ignore;
        } in
      let make_sort max_rows =
        let env = {
          NumEnv.default_env with
          knobs = { NumEnv.default_knobs with search_max_rows = max_rows };
          guard;
        } in
        (module NumSort.Make (NumLogic) (struct let env () = env end) : Sort.S
          with type atom = NumDefs.atom) in
      let settings = SearchWiring.settings_of_globals () in
      let (module Tight_sort) = make_sort 1 in
      let rows_brs =
        let optis3 =
          List.init 3 (fun idx ->
              let y = Lin (1, 1, iv (Printf.sprintf "y%d" idx)) in
              Opti (y, Add [y; Lin (-1, 1, iv (Printf.sprintf "x%d" idx))], loc)) in
        [false, [], optis3, [Leq (Cst (0, 1), Lin (1, 1, iv "x0"), loc)]] in
      exhausted := 0;
      let rows_call = mk_abd_call ~bvs:(VarSet.singleton (iv "x0")) () in
      (match Tight_sort.abd ~settings empty_q rows_call ~discard:[] ~negatives:[] rows_brs with
       | Error (Terms.NoAnswer (Num_sort, msg, None, _), _) ->
         assert_equal ~printer:Fun.id NumLogic.abd_projection_limit_msg msg;
         assert_bool "Rows exhaustion in required abd must debit projection_exhausted"
           (!exhausted > 0)
       | Ok _ -> assert_failure "expected Rows exhaustion in abd"
       | Error (exn, _) ->
         assert_failure ("expected abd_projection_limit_msg, got " ^ Printexc.to_string exn));
      let (module Normal_sort) = make_sort 8_192 in
      let xs = List.init 65 (fun i -> Lin (1, 1, VNam (Num_sort, Printf.sprintf "x%d" i)))
      and ys = List.init 65 (fun j -> Lin (1, 1, VNam (Num_sort, Printf.sprintf "y%d" j))) in
      let prod65 = Mul [Add xs; Add ys] in
      let nested = Mul [Add (prod65 :: xs); Add ys] in
      let exp_brs = [false, [], [], [Leq (Cst (0, 1), nested, loc)]] in
      let exp_bvs = NumDefs.fvs_term nested in
      let exp_call = mk_abd_call ~bvs:exp_bvs () in
      exhausted := 0;
      match Normal_sort.abd ~settings empty_q exp_call ~discard:[] ~negatives:[] exp_brs with
      | exception NumLogic.Projection_limit NumDefs.Expansion ->
        assert_equal ~msg:"Expansion must not debit projection_exhausted"
          ~printer:string_of_int 0 !exhausted
      | Ok _ -> assert_failure "expected Expansion propagation from abd"
      | Error (exn, _) ->
        assert_failure ("expected Projection_limit Expansion to propagate, got Error("
                        ^ Printexc.to_string exn ^ ")")
      | exception exn ->
        assert_failure ("expected Projection_limit Expansion, got " ^ Printexc.to_string exn));
  ]

let forced_clash_tests = [
    "#1159: a contradiction names only calls shown to be needed" >:: (fun () ->
      let call k = at_guard_use (at k) (at (1000 + k)) in
      let v = vterm (iv "v") and x = vterm (iv "x") and y = vterm (iv "y") in
      let num n = Cst (n, 1) in
      let below n = [Leq (y, num 5, loc); Leq (x, num n, loc)] in
      let harmless = List.init 30 (fun i ->
          Leq (num 0, vterm (iv (Printf.sprintf "z%d" i)), call (100 + i))) in
      (* Call 1 makes the premises hold, and calls 2 and 3 disagree on [v]. *)
      let brs ~value = [
        [], [Eq (x, num value, at 50); Leq (y, num 5, call 1)];
        below 5, harmless @ [Leq (num 0, v, call 2)];
        below 5, [Leq (v, x, call 3)]] in
      let found ?checks value =
        Option.map guard_calls (N.forced_clash ?checks (brs ~value)) in
      let calls ks = List.concat_map (fun k -> guard_calls (call k)) ks in
      assert_equal ~msg:"all needed calls" (Some (calls [1; 2; 3])) (found (-1));
      assert_equal ~msg:"no contradiction" None (found 1);
      assert_equal ~msg:"premises not forced" None (found 6);
      (* Enough checks to trim the calls also find the contradiction. *)
      let outcomes = List.init 301 (fun checks ->
          match found ~checks (-1) with
          | None -> `Undecided
          | Some [] -> `Unnamed
          | Some named ->
            assert_equal ~msg:(Printf.sprintf "calls after %d checks" checks)
              (calls [1; 2; 3]) named;
            `Named) in
      assert_equal ~msg:"each outcome in turn" [`Undecided; `Unnamed; `Named]
        (List.fold_right (fun o os -> match os with
             | o' :: _ when o = o' -> os
             | _ -> o :: os) outcomes []);
      match N.forced_clash ~checks:4 (brs ~value:(-1)) with
      | None -> assert_failure "the contradiction takes four checks at most"
      | Some where ->
        assert_equal ~msg:"the source is still shown" ~printer:string_of_int 1
          where.beg_pos.Lexing.pos_cnum);

    "#1478: a contradiction has the places that it needs, and no others" >:: (fun () ->
      let v = vterm (iv "v") and x = vterm (iv "x") in
      let brs value = [
        [], [Eq (v, Cst (1, 1), at 10)];
        [], [Eq (x, Cst (5, 1), at 20); Eq (v, Cst (value, 1), at 30);
             Leq (Cst (0, 1), x, at_guard_use (at 40) (at 50))]] in
      let found = Option.map (fun loc -> match loc.clash with
          | None -> []
          | Some {needed; _} -> List.map (fun (p, _) -> p.Lexing.pos_cnum) needed) in
      let places ?checks value =
        found (N.forced_clash ?checks (brs value)) in
      let printer = function
        | None -> "none"
        | Some ps -> "at " ^ String.concat ", " (List.map string_of_int ps) in
      assert_equal ~printer (Some [10; 30]) (places 2);
      assert_equal ~printer None (places 1);
      (* The location names a call by its guard. *)
      let guarded = [[], [Eq (v, Cst (1, 1), at 10)];
                     [], [Eq (v, Cst (2, 1), at_guard_use (at 40) (at 50))]] in
      assert_equal ~printer (Some [10]) (found (N.forced_clash guarded));
      let outcomes = List.init 20 (fun checks -> places ~checks 2) in
      assert_bool "no place without the proof that it is needed"
        (List.for_all (fun o -> List.mem o [None; Some []; Some [10; 30]]) outcomes
         && List.mem (Some []) outcomes));

    "#1478: a contradiction without a place has no location" >:: (fun () ->
      let x = vterm (iv "x") and v = vterm (iv "v") and num n = Cst (n, 1) in
      let brs lc = [[], [Leq (x, num 0, lc)]; [Leq (x, num 0, lc)], [Leq (num 0, v, lc)];
                    [Leq (x, num 0, lc)], [Leq (v, num (-1), lc)]] in
      let same_premise lc = [[], [Eq (v, num 1, lc)]; [], [Eq (v, num 1, lc)];
                             [], [Eq (v, num 2, lc)]; [], [Eq (v, num 2, lc)]] in
      let bvs = VarSet.of_list [iv "x"; iv "v"] in
      let settings = SearchWiring.settings_of_globals () in
      let printer lc = Format.asprintf "%a, clash %b" pr_loc_long lc (lc.clash <> None) in
      List.iter (fun brs ->
          let refused_at lc =
            match N.abd ~settings empty_q (mk_abd_call ~bvs ()) ~discard:[] ~negatives:[]
                    (List.map (fun (prem, concl) -> true, [], prem, concl) (brs lc)) with
            | Error (Terms.(Contradiction (_, _, _, lc) | NoAnswer (_, _, _, lc) | Suspect (_, lc)), _) -> lc
            | Error (e, _) -> raise e
            | Ok _ -> assert_failure "an answer" in
          List.iter (fun checks ->
              match N.forced_clash ?checks (brs loc) with
              | None -> ()
              | Some lc -> assert_equal ~printer loc lc) (None :: List.init 30 Option.some);
          assert_bool "the contradiction is found" (N.forced_clash (brs loc) <> None);
          assert_equal ~printer loc (refused_at loc);
          assert_bool "the place is kept" ((refused_at (at 10)).clash <> None))
        [brs; same_premise]);

    "#1202: a contradiction can use the premise of an arm that has to be live" >:: (fun () ->
      let call k = at_guard_use (at k) (at (1000 + k)) in
      let calls ks = List.concat_map (fun k -> guard_calls (call k)) ks in
      let num n = Cst (n, 1) and var x = vterm (iv x) in
      let index = var "i" and n = var "n" and m = var "m" in
      let printer = function
        | None -> "none"
        | Some calls -> string_of_int (List.length calls) ^ " calls" in
      let clash ?arms_live ?params ?(uni = ["n"; "m"]) ?(after = ["n"; "m"]) brs =
        let is_in names v = List.exists (fun x -> iv x = v) names in
        let q = { empty_q with
                  uni_v = is_in uni;
                  cmp_v = (fun v w -> match is_in after v, is_in after w with
                      | false, true -> Left_of
                      | true, false -> Right_of
                      | _ -> Same_quant) } in
        Option.map guard_calls (N.forced_clash ?arms_live ?params ~q brs) in
      let need_nat = Leq (num 0, var "v", call 1) and need_neg = Leq (var "v", num (-1), call 2) in
      (* [Zero] at [i = n = 0], and [Twice] at [i = m] with [2 m = 0]. *)
      let zero = [Eq (index, n, loc); Eq (num 0, n, loc)]
      and twice = [Eq (index, m, loc); Eq (Lin (2, 1, iv "m"), num 0, loc)] in
      let gates = [zero, [need_nat]; twice, [need_neg]] in
      let check msg expected found = assert_equal ~msg ~printer expected found in
      check "an answer can exclude the index 0" None (clash gates);
      check "both calls" (Some (calls [1; 2])) (clash ~arms_live:true gates);
      check "an answer can restrict a parameter" None
        (clash ~arms_live:true ~params:(VarSet.of_list [iv "n"; iv "m"]) gates);
      check "an existential index" None (clash ~arms_live:true ~uni:[] gates);
      check "an index that the value's index can depend on" None
        (clash ~arms_live:true ~after:[] ~uni:["n"; "m"] gates);
      check "different indices" None (clash ~arms_live:true [zero, [need_nat];
        [Eq (index, m, loc); Eq (m, num 1, loc)], [need_neg]]);
      (* [i] can depend on [n], so [n] cannot be the [m] that is [i]. *)
      let q = q_of_order ~unis:[iv "n"; iv "m"] [iv "n", 0; iv "i", 1; iv "m", 2] in
      let next = Eq (index, Add [n; num 1], loc) in
      check "an index chosen after one that depends on it" None
        (Option.map guard_calls (N.forced_clash ~q
           [[], [next]; [Eq (m, index, loc); Eq (n, m, loc)], [Eq (index, n, call 1)]]));
      (* An index that is bound already keeps its value. *)
      check "one index in two arms" None
        (clash [[], [Eq (index, num 0, loc); Eq (var "j", num 1, loc)];
                [Eq (index, n, loc)], [need_nat];
                [Eq (var "j", n, loc)], [need_neg]]);
      check "the index of each arm" (Some (calls [1; 2]))
        (clash [[], [Eq (index, num 0, loc); Eq (var "j", num 1, loc)];
                [Eq (index, n, loc)], [need_nat];
                [Eq (var "j", m, loc)], [need_neg]]);
      (* The first two arms contradict the third one's premise, so it can be dead. *)
      let zero_or_less = Leq (index, num 0, loc) in
      check "an arm set aside" None
        (clash ~arms_live:true [[], [Leq (num 1, index, loc)];
                                [zero_or_less], [need_nat]; [zero_or_less], [need_neg]]));

    "#1202: no answer keeps every arm live where a live arm's contradiction is shown" >:: (fun () ->
      let x = vterm (iv "x") and v = vterm (iv "v") and num n = Cst (n, 1) in
      let premises = [[Leq (x, num 0, loc)]; [Leq (num 0, x, loc)]; [Eq (x, num 0, loc)];
                      [Leq (num 1, x, loc)]]
      and conclusions = [Leq (num 0, v, loc); Leq (v, num (-1), loc); Leq (v, x, loc);
                         Leq (num 1, x, loc)] in
      let arms = List.concat_map (fun prem ->
          List.map (fun concl -> prem, [concl]) conclusions) premises in
      let settings = { (SearchWiring.settings_of_globals ()) with nodeadcode = true } in
      let bvs = VarSet.of_list [iv "x"; iv "v"] in
      let shown = ref 0 and answered = ref 0 in
      let check brs =
        let clash = N.forced_clash ~arms_live:true brs <> None in
        if clash then incr shown;
        match N.abd ~settings empty_q (mk_abd_call ~bvs ()) ~discard:[] ~negatives:[]
                (List.map (fun (prem, concl) -> true, [], prem, concl) brs) with
        | Ok _ ->
          incr answered;
          assert_bool ("an answer exists:\n" ^ String.concat "\n" (List.map (fun (prem, concl) ->
              formula_str prem ^ " => " ^ formula_str concl) brs))
            (not clash)
        | Error _ -> () in
      List.iteri (fun i a -> List.iteri (fun j b ->
          if i < j then
            List.iter (fun known -> check (([], known) :: [a; b]))
              (List.map (fun concl -> [concl]) (Leq (x, num 0, loc) :: conclusions))) arms) arms;
      assert_bool "contradictions were shown" (!shown > 0);
      assert_bool "answers were found" (!answered > 0));

    "#1202: a refusal that blames no limit is one at a larger limit too" >:: (fun () ->
      let n = vterm (iv "n") and v = vterm (iv "v") and num k = Cst (k, 1) in
      let bounds t = [Leq (num 0, t, loc); Leq (num 1, t, loc); Leq (t, num 0, loc);
                      Leq (t, num (-1), loc)] in
      let bvs = VarSet.of_list [iv "n"; iv "v"] in
      let settings = { (SearchWiring.settings_of_globals ()) with nodeadcode = true } in
      let saved = !GuardBudget.abd_timeout_count in
      let outcome steps cell brs =
        Fun.protect ~finally:(fun () -> GuardBudget.abd_timeout_count := saved) (fun () ->
            GuardBudget.abd_timeout_count := steps;
            N.abd ~settings empty_q (mk_abd_call ~bvs ()) ~discard:[]
              ~negatives:[Sort.{cell; premise = cell; loc}]
              (List.map (fun (prem, concl) -> true, [], prem, concl) brs)) in
      let refused = ref 0 and limited = ref 0 in
      let check cell brs =
        match outcome 1 cell brs with
        | Ok _ -> ()
        | Error (_, flags) when flags.num_timeout || flags.num_candidates || flags.num_fail ->
          incr limited
        | Error _ ->
          incr refused;
          assert_bool ("an answer exists where " ^ formula_str cell ^ " is excluded:\n" ^
                       String.concat "\n" (List.map (fun (prem, concl) ->
                           formula_str prem ^ " => " ^ formula_str concl) brs))
            (match outcome saved cell brs with
             | Error _ -> true
             (* As a last resort the search leaves the cell reachable. *)
             | Ok ((_, ans), _) -> Aux.is_right (NumLogic.satisfiable (ans @ cell))) in
      List.iter (fun cell ->
          List.iter (fun prem ->
              List.iter (fun concl ->
                  check [cell] [[prem], [concl]];
                  List.iter (fun other -> check [cell] [[prem], [concl]; [], [other]]) (bounds v))
                (bounds n @ bounds v))
            (bounds n)) (bounds n);
      assert_bool "refusals that blame no limit" (!refused > 0);
      assert_bool "refusals that blame a limit" (!limited > 0));

    "#1110: the checks that word a refusal share one allowance of rows" >:: (fun () ->
      let n = iv "n" in
      let call k = at_guard_use (at k) (at (1000 + k)) in
      let harmless = List.init 5 (fun i -> Leq (vterm n, Cst (i + 1, 1), call (i + 2))) in
      let brs = [true, [], [Leq (vterm n, Cst (0, 1), loc)],
                 Leq (Cst (1, 1), vterm n, call 1) :: harmless] in
      let settings = { (SearchWiring.settings_of_globals ()) with nodeadcode = true } in
      let saved_rows = !GuardBudget.search_max_rows in
      let outcome rows =
        Fun.protect ~finally:(fun () -> GuardBudget.search_max_rows := saved_rows) (fun () ->
            GuardBudget.search_max_rows := rows;
            match N.abd ~settings { empty_q with uni_v = (fun _ -> true) }
                    (mk_abd_call ~rigid_params:(VarSet.singleton n) ())
                    ~discard:[] ~negatives:[] brs with
            | Error (Terms.Contradiction (_, msg, _, where), _)
              when msg = NumLogic.contradictory_arm_msg ->
              if guard_calls where = guard_calls (call 1) then `First_call
              else (assert_equal ~printer:string_of_int 6 (List.length (guard_calls where));
                    `Whole_arm)
            | _ -> `Not_tested) in
      let outcomes = List.init 100 outcome in
      (* The rows that prove the contradiction do not suffice to try each call. *)
      assert_equal ~msg:"each outcome in turn" [`Not_tested; `Whole_arm; `First_call]
        (List.fold_right (fun o os -> match os with
             | o' :: _ when o = o' -> os
             | _ -> o :: os) outcomes []));

    "#1202: a clash is shown where the search blames no location" >:: (fun () ->
      let x = iv "x" in
      let first = at_guard_use (at 1) (at 1001)
      and second = at_guard_use (at 2) (at 1002) in
      let saved = !SearchConfig.num_abd_fail_timeout_count in
      Fun.protect ~finally:(fun () -> SearchConfig.num_abd_fail_timeout_count := saved)
        (fun () ->
           SearchConfig.num_abd_fail_timeout_count := 0;
           match N.abd ~settings:(SearchWiring.settings_of_globals ())
                   { empty_q with uni_v = (fun _ -> true) } (mk_abd_call ())
                   ~discard:[] ~negatives:[]
                   [true, [], [], [Leq (Cst (0, 1), vterm x, first)];
                    true, [], [], [Leq (vterm x, Cst (-1, 1), second)]] with
           | Error (Terms.NoAnswer (Num_sort, _, _, loc), _) ->
             (* [Search] looks for another location when it finds this one. *)
             assert_bool "the search sees no location" (same_loc loc dummy_loc);
             assert_equal ~msg:"both calls are shown"
               (Some (guard_calls first @ guard_calls second))
               (Option.map guard_calls loc.shown)
           | Error (e, _) -> assert_failure (Printexc.to_string e)
           | Ok _ -> assert_failure "the two calls contradict each other"));
  ]

let tests =
  "NumSort" >::: (
    forced_clash_tests @
    core_tests @
    r3_min_int_tests @
    r6_integrality_tests @
    wrapper_and_routing_tests @
    c2_disjelim_and_neg_tests @
    c3_abd_tests @
    c4_validate_memo_tests
  )
