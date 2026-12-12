(** Tests for the native numeric sort ({!Invargent_search.NumSort}),
    environment ({!Invargent_search.NumEnv}), substitution ({!Invargent_search.NumSubst}),
    pruning ({!Invargent_search.NumPrune}), and {!NumDefs.is_integral_atom} (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open OUnit
open Defs
open NumDefs
open Invargent_search

module N = SearchAdapters.Native_num_sort
module O = SearchAdapters.Num_sort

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

let seeded_formulas seed count =
  let rng = Random.State.make [| seed |] in
  let vars = [| iv "i"; iv "j"; iv "k"; iv "n"; rv "x"; rv "y" |] in
  let rand_term () =
    let n = 1 + Random.State.int rng 3 in
    let rec build acc k =
      if k = 0 then acc
      else
        let c = Random.State.int rng 7 - 3 in
        let t =
          if Random.State.int rng 4 = 0 then Cst (c, 1)
          else Lin ((if c = 0 then 1 else c), 1, vars.(Random.State.int rng (Array.length vars))) in
        build (t :: acc) (k - 1) in
    match build [] n with
    | [t] -> t
    | ts -> Add ts in
  List.init count (fun idx ->
      let m = 1 + Random.State.int rng 4 in
      List.init m (fun j ->
          let lc = at (idx * 10 + j) in
          let t1 = rand_term () and t2 = rand_term () in
          match Random.State.int rng 5 with
          | 0 -> Eq (t1, t2, lc)
          | 1 | 2 | 3 -> Leq (t1, t2, lc)
          | _ -> Subopti (t1, t2, lc)))

let differential_core_tests =
  let i = iv "i" and j = iv "j" and k = iv "k" and n = iv "n"
  and x = rv "x" and y = rv "y" in
  let q_strict = q_of_order ~unis:[i; n; x] [i, 0; j, 1; k, 2; n, 3; x, 4; y, 5] in
  let all_bvs = vars_of_list [i; j; k; n; x; y] in
  [
    "satisfiable, satisfiable_sorted, and implies_cnj agree on seeded formulas" >:: (fun () ->
      let formulas = seeded_formulas 34901 60 in
      List.iteri (fun idx f ->
          let label = Printf.sprintf "case %d" idx in
          (match N.satisfiable f, O.satisfiable f with
           | Aux.Right s1, Aux.Right s2 ->
             assert_equal ~msg:label ~printer:(fun s -> s) (state_str s1) (state_str s2);
             let goal = List.hd f in
             assert_equal ~msg:(label ^ " implies") ~printer:string_of_bool
               (O.implies_cnj s2 [goal]) (N.implies_cnj s1 [goal])
           | Aux.Left _, Aux.Left _ -> ()
           | _ -> assert_failure (label ^ ": satisfiable outcome diverged"));
          assert_equal ~msg:(label ^ " sat_sorted") ~printer:string_of_bool
            (O.satisfiable_sorted f) (N.satisfiable_sorted f))
        formulas);

    "holds and abductive_holds agree with independent comparators" >:: (fun () ->
      let formulas = [
        parse_num_formula "i <= j ∧ j <= k";
        parse_num_formula "n = i + 1 ∧ i <= k";
        parse_num_formula "x <= y ∧ 2 i <= n";
        parse_num_formula "i <= n ∧ n <= j ∧ j <= k";
      ] in
      let avs = vars_of_list [i; n] in
      let bvs = vars_of_list [i; n; x] in
      List.iteri (fun idx f ->
          let label = Printf.sprintf "holds case %d" idx in
          let c1 = NumLogic.make_cmp q_strict and c2 = NumLogic.make_cmp q_strict in
          let r_n = try Ok (N.holds ~cmp_v:c1 q_strict avs N.empty_state f) with e -> Error e in
          let r_o = try Ok (O.holds ~cmp_v:c2 q_strict avs O.empty_state f) with e -> Error e in
          (match r_n, r_o with
           | Ok s1, Ok s2 -> assert_equal ~msg:label ~printer:(fun s -> s) (state_str s1) (state_str s2)
           | Error (Terms.Contradiction _), Error (Terms.Contradiction _) -> ()
           | _ -> assert_failure (label ^ ": holds outcome diverged"));
          let c3 = NumLogic.make_cmp q_strict and c4 = NumLogic.make_cmp q_strict in
          let a_n = try Ok (N.abductive_holds ~cmp_v:c3 q_strict ~bvs N.empty_state f) with e -> Error e in
          let a_o = try Ok (O.abductive_holds ~cmp_v:c4 q_strict ~bvs O.empty_state f) with e -> Error e in
          match a_n, a_o with
          | Ok (s1, m1), Ok (s2, m2) ->
            assert_equal ~msg:(label ^ " abd state") ~printer:(fun s -> s) (state_str s1) (state_str s2);
            assert_same_formula (label ^ " abd more") m2 m1
          | Error (Terms.Contradiction _), Error (Terms.Contradiction _) -> ()
          | _ -> assert_failure (label ^ ": abductive_holds outcome diverged"))
        formulas);

    "separate_subst, solved_form, simplify, prune_redundant, converge agree differentially" >:: (fun () ->
      let cases = [
        parse_num_formula "i = j + 1 ∧ j <= k ∧ 0 <= k";
        parse_num_formula "2 y = n ∧ i = n ∧ y <= 2";
        parse_num_formula "i <= j ∧ j <= k ∧ i <= k + 5";
        parse_num_formula "k = max (i, j) ∧ i <= k ∧ 0 <= i";
        parse_num_formula "i <= max (j, k) ∧ j <= n ∧ k <= n";
      ] in
      let keep = vars_of_list [k] in
      let elimvs = vars_of_list [j] in
      List.iteri (fun idx f ->
          let label = Printf.sprintf "op case %d" idx in
          List.iter (fun apply ->
              List.iter (fun no_csts ->
                  let sb1, rem1 = N.separate_subst q_strict ~no_csts ~keep ~bvs:all_bvs ~apply f in
                  let sb2, rem2 = O.separate_subst q_strict ~no_csts ~keep ~bvs:all_bvs ~apply f in
                  assert_equal ~msg:(label ^ " sep sb") ~printer:(fun s -> s) (subst_str sb2) (subst_str sb1);
                  assert_same_formula (label ^ " sep rem") rem2 rem1)
                [false; true])
            [false; true];
          let ssb1, srem1 = N.solved_form q_strict ~keep ~bvs:all_bvs f in
          let ssb2, srem2 = O.solved_form q_strict ~keep ~bvs:all_bvs f in
          assert_equal ~msg:(label ^ " solved sb") ~printer:(fun s -> s) (subst_str ssb2) (subst_str ssb1);
          assert_same_formula (label ^ " solved rem") srem2 srem1;
          let vs1, sf1 = N.simplify q_strict ~keepvs:keep elimvs f in
          let vs2, sf2 = O.simplify q_strict ~keepvs:keep elimvs f in
          assert_equal ~msg:(label ^ " simplify vs") vs2 vs1;
          assert_same_formula (label ^ " simplify ans") sf2 sf1;
          List.iter (fun initstep ->
              let pr1 = N.prune_redundant q_strict ~initstep f in
              let pr2 = O.prune_redundant q_strict ~initstep f in
              assert_same_formula (label ^ " prune") pr2 pr1)
            [false; true])
        cases;
      let c1 = parse_num_formula "0 <= i ∧ i <= j ∧ i <= max (n, k + 2)" in
      let c2 = parse_num_formula "0 <= i ∧ i <= max (n, k + 1)" in
      let interface = vars_of_list [i; n; k] in
      let suppliers = interface, [parse_num_formula "0 <= i ∧ i <= k + 1"] in
      List.iter (fun recover_caps ->
          let r1, reached1 = Strategy.preserving_reached (fun () ->
              N.converge q_strict ~recover_caps ~suppliers ~initstep:false c1 c2) in
          let r2, reached2 = Strategy.preserving_reached (fun () ->
              O.converge q_strict ~recover_caps ~suppliers ~initstep:false c1 c2) in
          assert_same_formula "converge" r2 r1;
          assert_equal ~msg:"converge reached"
            (List.map (fun (s : Strategy.t) -> s.name) reached2)
            (List.map (fun (s : Strategy.t) -> s.name) reached1))
        [false; true]);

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
      assert_same_formula "project agrees with Num_sort.project"
        (O.project mixed) (N.project mixed);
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
  [
    "R3: native separate_subst retains min_int equations when solved RHS exceeds max_int" >:: (fun () ->
      List.iter (fun (source, keep) ->
          let input = parse_num_formula source in
          List.iter (fun apply ->
              let sb_n, res_n = N.separate_subst empty_q ~bvs:(vars_of_list [i; j]) ~keep ~apply input in
              let sb_o, res_o = O.separate_subst empty_q ~bvs:(vars_of_list [i; j]) ~keep ~apply input in
              assert_bool "equation stays out of substitution" (VarMap.is_empty sb_n);
              assert_equal ~printer:string_of_int 1 (List.length res_n);
              assert_equiv source res_n input;
              assert_equal ~printer:(fun s -> s) (subst_str sb_o) (subst_str sb_n);
              assert_same_formula source res_o res_n)
            [false; true])
        ["i + " ^ offset ^ " = j", VarSet.singleton j;
         "j*k + " ^ offset ^ " = i", VarSet.empty]);

    "R3: native separate_subst repivots through oversized intermediate coefficients" >:: (fun () ->
      let c = max_int - max_int mod 3 in
      let input = parse_num_formula
          (Printf.sprintf "z1 = x + -y + -w + -%d ∧ z2 = y + -2 x ∧ z3 = w + -y" c) in
      let bvs = vars_of_list (List.map rv ["z1"; "z2"; "z3"]) in
      let sb_n, res_n = N.separate_subst empty_q ~bvs ~apply:true input in
      let sb_o, res_o = O.separate_subst empty_q ~bvs ~apply:true input in
      assert_equal ~printer:string_of_int 3 (VarMap.cardinal sb_n);
      assert_equal ~printer:string_of_int 0 (List.length res_n);
      assert_equal ~printer:(fun s -> s) (subst_str sb_o) (subst_str sb_n);
      assert_same_formula "oversized repivot" res_o res_n);

    "R3: native transitive_cl preserves min_int signs and matches NumS" >:: (fun () ->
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
          let out_o = NumS.transitive_cl empty_q inp in
          assert_same_formula (Printf.sprintf "tcl min_int %d" idx) out_o out_n)
        cases);
  ]

let r6_integrality_tests =
  let n = iv "n" and x = rv "x" in
  [
    "R6: NumDefs.is_integral_atom handles normalized sums, mixed sorts, extrema, and expansion limits" >:: (fun () ->
      let unnorm_int = Eq (Add [Lin (1, 2, n); Lin (1, 2, n)], Cst (1, 1), loc) in
      assert_bool "unnormalized 1/2 n + 1/2 n = 1 is integral"
        (NumDefs.is_integral_atom unnorm_int);
      assert_bool "legacy syntactic check rejects the same unnormalized sum"
        (not (Abduction.is_integral_num_atom unnorm_int));
      let frac_int = Eq (Lin (1, 2, n), Cst (1, 1), loc) in
      assert_bool "1/2 n = 1 is not integral"
        (not (NumDefs.is_integral_atom frac_int));
      let mixed_sort = Leq (Lin (1, 1, x), Lin (1, 1, n), loc) in
      assert_bool "unit-coefficient Num_sort row x <= n is not integral under integer_poly"
        (not (NumDefs.is_integral_atom mixed_sort));
      assert_bool "legacy syntactic check accepted unit-coefficient Num_sort row"
        (Abduction.is_integral_num_atom mixed_sort);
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
        rigid_params = VarSet.empty;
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
        neg_before_abd = true;
      } in
      let settings = SearchAdapters.settings_of_globals () in
      (match Routed.abd ~settings empty_q call ~discard:[]
               ~negatives:[parse_num_formula "i <= 0", loc]
               [true, [], parse_num_formula "1 <= i", parse_num_formula "1 <= i"] with
       | Ok _ -> ()
       | Error (e, _) -> assert_failure ("Routed.abd failed: " ^ Printexc.to_string e));
      assert_bool "Routed.abd called Prim.satisfiable" (!sat_calls > sat_before_abd);
      assert_bool "Routed.abd called Prim.implies_cnj" (!impl_calls > impl_before_abd));

    "independent make_cmp_with_clone and whole Sorts.split agree on partial order" >:: (fun () ->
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
      assert_equal ~printer:string_of_int (cmp1 a b) (cmp3 a b);
      (* Compare whole Sorts.split across holds + successive abductive_holds calls
         from independent quantifier environments. *)
      let module S_native = Invargent_search.Sorts.Make (struct
          let sorts = [Sort.Sort (module SearchAdapters.Shadow_num_sort)]
        end) in
      let module S_oracle = Invargent_search.Sorts.Make (struct
          let sorts = [Sort.Sort (module SearchAdapters.Num_sort)]
        end) in
      let b_pred = VNam (Type_sort, "b_split") in
      let mk_q () =
        let q, _ = Invargent_search.Quantifier.create q_po in
        q.negbs <- [b_pred];
        Hashtbl.add q.b_vs b_pred (vars_of_list [a; b]);
        Hashtbl.add q.b_qvs b_pred [a; b];
        q.add_bchi b_pred 1 ~posi:false ~chiK:false;
        q in
      let ans0 =
        List.map (fun atom -> Terms.A (Terms.Num_atom atom))
          (parse_num_formula "0 <= k ∧ i <= k ∧ k <= j") in
      let bvs = vars_of_list [a; b; c] in
      let res_n = S_native.split false ~avs:[a; b; c] ans0 ~bvs (mk_q ()) in
      let res_o = S_oracle.split false ~avs:[a; b; c] ans0 ~bvs (mk_q ()) in
      let pr_split (r, d, ps) =
        Terms.pr_to_str Terms.pr_formula r ^ "||" ^ Terms.pr_to_str Terms.pr_formula d ^ "||" ^
        String.concat ";" (List.map (fun (v, (vs, f)) ->
            var_str v ^ ":" ^ String.concat "," (List.map var_str vs) ^
            ":" ^ Terms.pr_to_str Terms.pr_formula f) ps) in
      assert_equal ~printer:(fun s -> s) (pr_split res_o) (pr_split res_n));

    "knob plumbing: non-default strong_int_pruning and drop_csts match oracle" >:: (fun () ->
      let f_prune = parse_num_formula "0 <= 2 i + -1 ∧ 0 <= i" in
      let saved_sip = !NumS.strong_int_pruning in
      Fun.protect ~finally:(fun () -> NumS.strong_int_pruning := saved_sip) (fun () ->
          NumS.strong_int_pruning := true;
          let r_n = N.prune_redundant empty_q ~initstep:false f_prune in
          let r_o = O.prune_redundant empty_q ~initstep:false f_prune in
          assert_same_formula "strong_int_pruning=true" r_o r_n);
      let f_cst = parse_num_formula "i = 0 ∧ i <= j" in
      let saved_dc = !DisjElim.drop_csts in
      Fun.protect ~finally:(fun () -> DisjElim.drop_csts := saved_dc) (fun () ->
          DisjElim.drop_csts := false;
          let sb_n, rem_n = N.solved_form empty_q ~keep:VarSet.empty ~bvs:(VarSet.singleton i) f_cst in
          let sb_o, rem_o = O.solved_form empty_q ~keep:VarSet.empty ~bvs:(VarSet.singleton i) f_cst in
          assert_equal ~printer:(fun s -> s) (subst_str sb_o) (subst_str sb_n);
          assert_same_formula "drop_csts=false" rem_o rem_n;
          assert_bool "drop_csts=false retains constant binding i := 0" (VarMap.mem i sb_n)));

    "converge marks supplier_pass reached and consults selection once" >:: (fun () ->
      let k = iv "k" in
      let arm1 = Add [Lin (1, 1, k); Cst (-1, 1)] in
      let c1 = [Subopti (arm1, Add [Lin (1, 1, i); Cst (1, 1)], dummy_loc)] in
      let c2 = [Subopti (arm1, Add [Lin (1, 1, i); Cst (2, 1)], dummy_loc)] in
      let suppliers = vars_of_list [i; k], [c2] in
      let run_with_counter f =
        let calls = ref 0 in
        let res, reached =
          Strategy.with_selection
            (fun s -> incr calls; s.name <> Strategy.supplier_pass.name)
            (fun () -> Strategy.preserving_reached f) in
        res, reached, !calls in
      let res_n, reached_n, calls_n =
        run_with_counter (fun () ->
            N.converge empty_q ~recover_caps:true ~suppliers ~initstep:false c1 c2) in
      let res_o, reached_o, calls_o =
        run_with_counter (fun () ->
            O.converge empty_q ~recover_caps:true ~suppliers ~initstep:false c1 c2) in
      assert_same_formula "converge narrowed cap matches oracle" res_o res_n;
      assert_equal ~printer:string_of_int 1 calls_n;
      assert_equal ~printer:string_of_int 1 calls_o;
      assert_bool "native marks supplier_pass reached despite disabled selection"
        (List.exists (fun (s : Strategy.t) -> s.name = Strategy.supplier_pass.name) reached_n);
      assert_bool "oracle marks supplier_pass reached despite disabled selection"
        (List.exists (fun (s : Strategy.t) -> s.name = Strategy.supplier_pass.name) reached_o));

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

    "shadow comparator survives rank mutation, large coefficients, and catches residual/location diffs" >:: (fun () ->
      let module H = SearchAdapters.Shadow_num_sort in
      let a = iv "i" and b = iv "j" in
      let q_po = {
        empty_q with
        cmp_v = (fun x y ->
            if x = y then Same_quant
            else if x = a && y = b then Left_of
            else if x = b && y = a then Right_of
            else Same_quant);
      } in
      let cmp_v = H.make_cmp q_po in
      let st1 = H.holds ?cmp_v q_po VarSet.empty H.empty_state (parse_num_formula "i <= k") in
      let _st2, _more =
        H.abductive_holds ?cmp_v q_po ~bvs:(vars_of_list [a; b]) st1
          (parse_num_formula "k <= j") in
      let big_f = [
        Eq (Lin (1, 1, i), Cst (max_int, 1), dummy_loc);
        Eq (Lin (1, 1, j), Add [Lin (1, 1, i); Cst (max_int, 1)], dummy_loc);
      ] in
      let big_st = match H.satisfiable big_f with
        | Aux.Right st -> st
        | Aux.Left e ->
          assert_failure ("expected sat for large exact sum: " ^ Printexc.to_string e) in
      (* Exact state comparison runs even when INVARGENT_NUM_SHADOW is unset. *)
      SearchAdapters.check_shadow_state big_st big_st;
      (* Residual comparison must distinguish Opti vs identically printed Leq
         and distinct locations. *)
      let loc1 = { dummy_loc with beg_pos = { dummy_loc.beg_pos with pos_lnum = 10 } } in
      let loc2 = { dummy_loc with beg_pos = { dummy_loc.beg_pos with pos_lnum = 20 } } in
      let opti_atom = Opti (Cst (0, 1), Lin (1, 1, i), loc1) in
      let leq_atom = Leq (Lin (1, 1, i), Cst (0, 1), loc1) in
      let leq_loc2 = Leq (Lin (1, 1, i), Cst (0, 1), loc2) in
      assert_equal ~printer:(fun s -> s)
        (Terms.pr_to_str NumDefs.pr_atom leq_atom) (Terms.pr_to_str NumDefs.pr_atom opti_atom);
      assert_equal ~printer:(fun s -> s)
        (Terms.pr_to_str NumDefs.pr_atom leq_atom) (Terms.pr_to_str NumDefs.pr_atom leq_loc2);
      let raises_failure f =
        try f (); false with Failure _ -> true in
      assert_bool "Opti vs identically printed Leq reports mismatch"
        (raises_failure (fun () -> SearchAdapters.check_shadow_formula [opti_atom] [leq_atom]));
      assert_bool "identical Leq at distinct locations reports mismatch"
        (raises_failure (fun () -> SearchAdapters.check_shadow_formula [leq_atom] [leq_loc2])));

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
  let i = iv "i" and j = iv "j" and k = iv "k" and l = iv "l"
  and n = iv "n" and m = iv "m" in
  let pr_disj = function
    | Ok (avs, abd, cnj, brs) ->
      Printf.sprintf "Ok([%s]|%s|%s|[%s])"
        (String.concat "," (List.map var_str avs))
        (formula_str abd) (formula_str cnj)
        (String.concat ";" (List.map (fun (idx, f) ->
             Printf.sprintf "%d:%s" idx (formula_str f)) brs))
    | Error (e, _) -> "Error:" ^ Printexc.to_string e in
  let assert_same_disj msg r_o r_n =
    assert_equal ~msg ~printer:pr_disj r_o r_n in
  [
    "c2: disjelim agrees with oracle across single, dead-middle, repeated-region, and opti/subopti shapes" >:: (fun () ->
      let q = q_of_order ~unis:[] [i, 0; j, 1; k, 2; n, 3] in
      let preserve = vars_of_list [i; j; k] in
      let check label ?previous ~target_vs ~preserve ~bvs ~param_bvs ~guess ~initstep brs =
        let r_o =
          Terms.preserving_fresh_ids (fun () ->
              O.disjelim q ?previous ~target_vs ~preserve ~bvs ~param_bvs ~guess ~initstep brs) in
        let r_n =
          Terms.preserving_fresh_ids (fun () ->
              N.disjelim q ?previous ~target_vs ~preserve ~bvs ~param_bvs ~guess ~initstep brs) in
        assert_same_disj label r_o r_n in
      (* Single branch. *)
      check "single branch"
        ~target_vs:(VarSet.singleton i) ~preserve ~bvs:preserve ~param_bvs:(VarSet.singleton j)
        ~guess:false ~initstep:true
        [[], parse_num_formula "0 <= j ∧ i = j + 1"];
      (* Dead middle branch (index 1 unsatisfiable -> regions carry indices 0 and 2). *)
      let dead_brs = [
        [], parse_num_formula "0 <= j ∧ i = j";
        [], parse_num_formula "0 <= j ∧ j <= -1 ∧ i = 0";
        [], parse_num_formula "0 <= k ∧ i = k";
      ] in
      check "dead middle branch"
        ~target_vs:(VarSet.singleton i) ~preserve ~bvs:preserve ~param_bvs:(vars_of_list [j; k])
        ~guess:false ~initstep:false dead_brs;
      (* Repeated regions: one branch with an extremum splits into two regions with index 0. *)
      let opti_brs = [
        [], [Leq (Cst (0, 1), vterm j, loc); Leq (Cst (0, 1), vterm k, loc);
             Subopti (Add [vterm i; Lin (-1, 1, j)], Add [vterm i; Lin (-1, 1, k)], loc)];
        [], parse_num_formula "0 <= j ∧ 0 <= k ∧ i <= j";
      ] in
      check "repeated regions with subopti"
        ~target_vs:(VarSet.singleton i) ~preserve ~bvs:preserve ~param_bvs:(vars_of_list [j; k])
        ~guess:true ~initstep:false opti_brs;
      (* Previous threshold transfer. *)
      let prev = [Subopti (Add [vterm i; Cst (-5, 1)], Add [vterm i; Lin (-1, 1, j)], loc)] in
      check "previous threshold transfer" ~previous:prev
        ~target_vs:(VarSet.singleton i) ~preserve ~bvs:preserve ~param_bvs:(VarSet.singleton j)
        ~guess:false ~initstep:false
        [[], parse_num_formula "i <= 5"; [], parse_num_formula "i <= j"];
      (* Affine fit modes: Observe (verifying Observe ref transitions match) and Recover. *)
      let aff_brs = [
        [], parse_num_formula "i = 0 ∧ j = k ∧ 0 <= k";
        [], parse_num_formula "i = k ∧ j = 0 ∧ 0 <= k";
      ] in
      let saved_aff = !NumS.affine_search in
      Fun.protect ~finally:(fun () -> NumS.affine_search := saved_aff) (fun () ->
          let obs_o = ref NumDefs.Unseen and obs_n = ref NumDefs.Unseen in
          NumS.affine_search := NumDefs.Observe obs_o;
          let r_o =
            Terms.preserving_fresh_ids (fun () ->
                O.disjelim q ~target_vs:(vars_of_list [i; j]) ~preserve ~bvs:preserve
                  ~param_bvs:(VarSet.singleton k) ~guess:false ~initstep:false aff_brs) in
          NumS.affine_search := NumDefs.Observe obs_n;
          let r_n =
            Terms.preserving_fresh_ids (fun () ->
                N.disjelim q ~target_vs:(vars_of_list [i; j]) ~preserve ~bvs:preserve
                  ~param_bvs:(VarSet.singleton k) ~guess:false ~initstep:false aff_brs) in
          assert_same_disj "Observe mode affine_search" r_o r_n;
          assert_equal ~msg:"Observe ref transition matches" !obs_o !obs_n;
          assert_bool "Observe saw affine opportunity" (!obs_n = NumDefs.Possible);
          NumS.affine_search := NumDefs.Ordinary;
          (* Ratio 5:7 exceeds disjelim_rotations=3, so Ordinary misses 7i + 5j <= 35
             while Recover synthesizes it via aggregate_result_caps. *)
          let simplex_brs = [
            [], parse_num_formula "0 <= i ∧ i <= 5 ∧ j = 0";
            [], parse_num_formula "i = 0 ∧ 0 <= j ∧ j <= 7";
          ] in
          let ord_r =
            Terms.preserving_fresh_ids (fun () ->
                N.disjelim q ~target_vs:(vars_of_list [i; j]) ~preserve:(vars_of_list [i; j])
                  ~bvs:(vars_of_list [i; j]) ~param_bvs:VarSet.empty ~guess:false
                  ~initstep:false simplex_brs) in
          check "Ordinary mode without aggregate_result_caps"
            ~target_vs:(vars_of_list [i; j]) ~preserve:(vars_of_list [i; j])
            ~bvs:(vars_of_list [i; j]) ~param_bvs:VarSet.empty ~guess:false
            ~initstep:false simplex_brs;
          NumS.affine_search := NumDefs.Recover;
          let rec_r =
            Terms.preserving_fresh_ids (fun () ->
                N.disjelim q ~target_vs:(vars_of_list [i; j]) ~preserve:(vars_of_list [i; j])
                  ~bvs:(vars_of_list [i; j]) ~param_bvs:VarSet.empty ~guess:false
                  ~initstep:false simplex_brs) in
          check "Recover mode aggregate_result_caps"
            ~target_vs:(vars_of_list [i; j]) ~preserve:(vars_of_list [i; j])
            ~bvs:(vars_of_list [i; j]) ~param_bvs:VarSet.empty ~guess:false
            ~initstep:false simplex_brs;
          assert_bool "Recover emits aggregate cap missing in Ordinary mode"
            (pr_disj ord_r <> pr_disj rec_r)));

    "c2: disjelim knob plumbing (disjelim_rotations, max_opti_postcond, max_subopti_postcond, subopti_of_cst)" >:: (fun () ->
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
      let saved_rot = !NumS.disjelim_rotations
      and saved_opti = !NumS.max_opti_postcond
      and saved_sub = !NumS.max_subopti_postcond
      and saved_cst = !NumS.subopti_of_cst in
      Fun.protect
        ~finally:(fun () ->
            NumS.disjelim_rotations := saved_rot;
            NumS.max_opti_postcond := saved_opti;
            NumS.max_subopti_postcond := saved_sub;
            NumS.subopti_of_cst := saved_cst)
        (fun () ->
            let run brs =
              let r_o =
                O.disjelim q ~target_vs:(VarSet.singleton i) ~preserve ~bvs:preserve
                  ~param_bvs:(vars_of_list [j; k]) ~guess:false ~initstep:false brs in
              let r_n =
                N.disjelim q ~target_vs:(VarSet.singleton i) ~preserve ~bvs:preserve
                  ~param_bvs:(vars_of_list [j; k]) ~guess:false ~initstep:false brs in
              assert_same_disj "disjelim knob plumbing" r_o r_n;
              r_n in
            NumS.max_opti_postcond := 0;
            NumS.max_subopti_postcond := 0;
            let zero_opti = run two_brs in
            NumS.max_opti_postcond := 4;
            let with_opti = run two_brs in
            assert_bool "max_opti_postcond=0 drops Opti vs 4"
              (pr_disj zero_opti <> pr_disj with_opti);
            NumS.max_opti_postcond := 0;
            NumS.max_subopti_postcond := 0;
            let zero_sub = run sub_brs in
            NumS.max_subopti_postcond := 4;
            NumS.subopti_of_cst := `Both_sides;
            let with_sub = run sub_brs in
            assert_bool "max_subopti_postcond=0 drops Subopti vs 4"
              (pr_disj zero_sub <> pr_disj with_sub);
            let cst_brs = [
              [], parse_num_formula "i <= 5 ∧ 0 <= j";
              [], parse_num_formula "i <= j ∧ 0 <= j";
            ] in
            NumS.subopti_of_cst := `Both_sides;
            let cst_both = run cst_brs in
            NumS.subopti_of_cst := `No_sides;
            let cst_none = run cst_brs in
            assert_bool "subopti_of_cst=No_sides drops constant-arm Subopti vs Both_sides"
              (pr_disj cst_both <> pr_disj cst_none);
            NumS.disjelim_rotations := 1;
            let rot_brs = [
              [], parse_num_formula "0 <= i ∧ i <= 2 ∧ 0 <= j ∧ j <= 1";
              [], parse_num_formula "2 <= i ∧ i <= 4 ∧ 1 <= j ∧ j <= 3";
            ] in
            let r_o =
              O.disjelim q ~target_vs:(vars_of_list [i; j]) ~preserve:(vars_of_list [i; j])
                ~bvs:(vars_of_list [i; j]) ~param_bvs:VarSet.empty ~guess:false ~initstep:false rot_brs in
            let r_n =
              N.disjelim q ~target_vs:(vars_of_list [i; j]) ~preserve:(vars_of_list [i; j])
                ~bvs:(vars_of_list [i; j]) ~param_bvs:VarSet.empty ~guess:false ~initstep:false rot_brs in
            assert_same_disj "disjelim_rotations=1" r_o r_n));

    "c2: direct differential NumNeg (negation_elim, negation_elim_pre_solved, separating_guard)" >:: (fun () ->
      let q = q_of_order ~unis:[] [i, 0; j, 1; k, 2; l, 3; n, 4; m, 5] in
      let sat s = NumLogic.satisfiable_exn (parse_num_formula s) in
      let check_neg label required forbidden =
        let live = List.map sat required in
        let bad = List.map (fun s -> parse_num_formula s, loc) forbidden in
        let r_o =
          Terms.preserving_fresh_ids (fun () ->
              O.negation_elim q ~bvs:VarSet.empty ~upward_of:(fun _ _ -> false)
                ~verif_cns:live bad) in
        let r_n =
          Terms.preserving_fresh_ids (fun () ->
              N.negation_elim q ~bvs:VarSet.empty ~upward_of:(fun _ _ -> false)
                ~verif_cns:live bad) in
        assert_same_formula label r_o r_n in
      check_neg "unit gap" ["0 <= i ∧ i <= 1"] ["i <= 0"; "1 <= i"];
      check_neg "fractional gap" ["2 i = 1"; "4 i = 3"] ["i = 0"; "i = 1"];
      check_neg "multi-cell overlap" ["i + j = 0"] ["i <= 0 ∧ j <= 0"; "i <= 0"];
      check_neg "two-cell affine" ["i = 1 ∧ j = 0"; "i = 0 ∧ j = 1"] ["i <= 0 ∧ j <= 0"];
      check_neg "two forbidden cells" ["i = 1 ∧ j = 0"; "i = 0 ∧ j = 1"] ["i <= 0 ∧ j <= 0"; "1 <= i ∧ 1 <= j"];
      check_neg "4-var sparse subset" ["i = 1 ∧ j = 0 ∧ k = 0 ∧ l = 0"; "i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 0"]
        ["i <= 0 ∧ j <= 0 ∧ k <= 0 ∧ l <= 0"];
      check_neg "opposite quadrants" ["i = 0 ∧ j <= 0"; "i <= 0 ∧ j = 0"] ["0 <= i ∧ 0 <= j"];
      check_neg "oblique separation" ["i = 3 ∧ j = -4"; "i = -2 ∧ j = 3"] ["i <= 0 ∧ j <= 0"];
      check_neg "extremum min|max" ["2 i = -1 ∧ 3 j = -1"] ["min|max(i,j)"];
      check_neg "extremum min||max" ["3 i = 1 ∧ 4 j = 1"] ["min||max(i,j)"];
      check_neg "unsat forbidden" ["i = 2"] ["i <= 0 ∧ 1 <= i"];
      check_neg "mixed sat/unsat" ["i = 2 ∧ j = 0"] ["0 <= i ∧ i <= 1 ∧ min(i+1, 2 + -i) <= 0"; "1 <= j"];
      (* Direct negation_elim_pre_solved (#323 premise-killing vs conclusion-refuting). *)
      let bvs = vars_of_list [n; m] in
      let prem1 = sat "1 <= n" and full1 = sat "1 <= n ∧ m = n"
      and prem2 = sat "n <= 0" and full2 = sat "n <= 0 ∧ m = 1" in
      let verif_pairs = [Lazy.from_val prem1, full1; Lazy.from_val prem2, full2] in
      List.iter (fun (label, bad_s, pre) ->
          let bad = parse_num_formula bad_s in
          let st_opt = if pre then Some (NumLogic.satisfiable_exn bad) else None in
          let r_o =
            Terms.preserving_fresh_ids (fun () ->
                NumS.negation_elim_pre_solved q ~bvs ~verif_cns:verif_pairs [bad, loc, st_opt]) in
          let r_n =
            Terms.preserving_fresh_ids (fun () ->
                NumNeg.negation_elim_pre_solved (SearchAdapters.num_env ()) q ~bvs
                  ~verif_cns:verif_pairs [bad, loc, st_opt]) in
          assert_same_formula ("pre_solved: " ^ label) r_o r_n)
        ["eq before guard", "m = n ∧ 1 <= n", false;
         "guard before eq", "1 <= n ∧ m = n", true;
         "rewritten onto m", "m = n ∧ 1 <= m", false];
      (* Direct separating_guard against NumS.separating_guard. *)
      let variables = vars_of_list [i; j] in
      let live = [sat "i = 1 ∧ j = 0"; sat "i = 0 ∧ j = 1"] in
      let forbidden = [parse_num_formula "i <= 0 ∧ j <= 0", loc] in
      let accept forms = Some forms in
      let g_o =
        Terms.preserving_fresh_ids (fun () ->
            NumS.separating_guard ~variables ~live ~forbidden ~fuel:(ref 100) ~accept loc) in
      let g_n =
        Terms.preserving_fresh_ids (fun () ->
            NumNeg.separating_guard (SearchAdapters.num_env ())
              ~variables ~live ~forbidden ~fuel:(ref 100) ~accept loc) in
      assert_equal ~msg:"separating_guard matches NumS" g_o g_n;
      assert_bool "separating_guard synthesized a nonempty guard" (g_n <> None));

    "c2: NumNeg respects guard budget hooks and skips shadow double-charging" >:: (fun () ->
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
      (* Active guard budget: compare Shadow_num_sort.negation_elim against oracle
         O.negation_elim on fresh budgets and assert a positive separator debit so
         both missed and doubled debits are caught. *)
      let run_with_budget f =
        let budget = NumS.make_guard_search_budget () in
        let res, lines =
          Terms.preserving_fresh_ids (fun () ->
              Trace.capture ~search:true ~answers:false (fun () ->
                  let r = NumS.with_guard_search_budget budget f in
                  NumS.trace_guard_search_budget budget;
                  r)) in
        let strip_t s =
          match String.rindex_opt s ' ' with
          | Some idx -> String.sub s 0 idx
          | None -> s in
        res, List.map strip_t lines in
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
      let res_o, trace_o =
        run_with_budget (fun () ->
            O.negation_elim q ~bvs:VarSet.empty
              ~upward_of:(fun _ _ -> false) ~verif_cns:live forbidden) in
      let res_h, trace_h =
        run_with_budget (fun () ->
            SearchAdapters.Shadow_num_sort.negation_elim q ~bvs:VarSet.empty
              ~upward_of:(fun _ _ -> false) ~verif_cns:live forbidden) in
      assert_same_formula "guard-budgeted negation_elim matches oracle" res_o res_h;
      (match extract_separator trace_h with
       | Some n when n > 0 -> ()
       | Some n -> assert_failure (Printf.sprintf "expected positive separator debit, got %d" n)
       | None -> assert_failure ("missing separator= field in trace: " ^ String.concat " | " trace_h));
      assert_equal ~msg:"guard-budgeted hybrid trace matches oracle (no missed or doubled debit)"
        ~printer:(String.concat " | ") trace_o trace_h);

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
      let saved_rows = !NumS.search_max_rows in
      Fun.protect ~finally:(fun () -> NumS.search_max_rows := saved_rows) (fun () ->
          NumS.search_max_rows := 13;
          let run_o () =
            O.disjelim empty_q ~target_vs:target ~preserve:target ~bvs:target
              ~param_bvs:VarSet.empty ~guess:false ~initstep:false [[], br] in
          let run_n () =
            N.disjelim empty_q ~target_vs:target ~preserve:target ~bvs:target
              ~param_bvs:VarSet.empty ~guess:false ~initstep:false [[], br] in
          (match run_o (), run_n () with
           | Error (Terms.NoAnswer (Num_sort, mo, _, _), _),
             Error (Terms.NoAnswer (Num_sort, mn, _, _), _) ->
             assert_equal ~printer:(fun s -> s) NumLogic.case_split_limit_msg mo;
             assert_equal ~printer:(fun s -> s) mo mn
           | ro, rn ->
             assert_failure
               (Printf.sprintf "expected case-split refusal at search_max_rows=13; o=%s n=%s"
                  (pr_disj ro) (pr_disj rn)));
          NumS.search_max_rows := 14;
          let ro14 = run_o () and rn14 = run_n () in
          assert_same_disj "disjelim at search_max_rows=14 matches oracle" ro14 rn14;
          match rn14 with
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
      let saved_to = !NumS.abd_timeout_count in
      Fun.protect ~finally:(fun () -> NumS.abd_timeout_count := saved_to) (fun () ->
          NumS.abd_timeout_count := 0;
          let ro0 =
            Terms.preserving_fresh_ids (fun () ->
                O.negation_elim q ~bvs:VarSet.empty ~upward_of:(fun _ _ -> false)
                  ~verif_cns:live forbidden) in
          let rn0 =
            Terms.preserving_fresh_ids (fun () ->
                N.negation_elim q ~bvs:VarSet.empty ~upward_of:(fun _ _ -> false)
                  ~verif_cns:live forbidden) in
          assert_same_formula "negation_elim at abd_timeout_count=0 matches oracle" ro0 rn0;
          assert_bool "zero fuel fails to preserve live 2i = 1"
            (not (Aux.is_right (NumLogic.satisfiable ~state:(List.hd live) rn0)));
          NumS.abd_timeout_count := saved_to;
          let ro_ok =
            Terms.preserving_fresh_ids (fun () ->
                O.negation_elim q ~bvs:VarSet.empty ~upward_of:(fun _ _ -> false)
                  ~verif_cns:live forbidden) in
          let rn_ok =
            Terms.preserving_fresh_ids (fun () ->
                N.negation_elim q ~bvs:VarSet.empty ~upward_of:(fun _ _ -> false)
                  ~verif_cns:live forbidden) in
          assert_same_formula "negation_elim at sufficient fuel matches oracle" ro_ok rn_ok;
          assert_bool "sufficient fuel preserves live 2i = 1"
            (Aux.is_right (NumLogic.satisfiable ~state:(List.hd live) rn_ok))));
  ]

(* Compile-time proof that the installed native numeric sort satisfies [Sort.S]. *)
module _ : Sort.S = SearchAdapters.Native_num_sort

let mk_abd_call ?(bvs = VarSet.empty) ?(rigid_params = VarSet.empty) ?(xbvs = []) ?(upward_of = fun _ _ -> false)
    ?(nonparam_vars = VarSet.empty) ?(allow_fractional = fun _ -> false)
    ?(round = 2) ?(trace_site = "test") ?(recover_caller = false)
    ?(dissociate = false) ?(any_negatives = false) ?(neg_before_abd = true) ()
  : Sort.abd_call =
  {
    bvs;
    rigid_params;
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
    neg_before_abd;
  }

let assert_same_abd label ro rn =
  let pp = function
    | Ok ((vs, f), fl) ->
      Printf.sprintf "Ok([%s]|%s)@{dead=%b,nt=%b,nc=%b,nf=%b}"
        (String.concat "," (List.map var_str vs))
        (Terms.pr_to_str NumDefs.pr_formula f)
        fl.Defs.deadcode fl.num_timeout fl.num_candidates fl.num_fail
    | Error (e, fl) ->
      Printf.sprintf "Error(%s)@{dead=%b,nt=%b,nc=%b,nf=%b}"
        (Printexc.to_string e)
        fl.Defs.deadcode fl.num_timeout fl.num_candidates fl.num_fail in
  match ro, rn with
  | Ok ((vo, fo), flo), Ok ((vn, fn), fln) ->
    assert_equal ~msg:(label ^ ": vars") vo vn;
    assert_same_formula (label ^ ": formula") fo fn;
    assert_equal ~msg:(label ^ ": flags") ~printer:(fun _ -> pp ro ^ " vs " ^ pp rn) flo fln
  | Error (eo, flo), Error (en, fln) ->
    assert_equal ~msg:(label ^ ": exn") ~printer:(fun s -> s)
      (Printexc.to_string eo) (Printexc.to_string en);
    assert_equal ~msg:(label ^ ": flags") ~printer:(fun _ -> pp ro ^ " vs " ^ pp rn) flo fln
  | _ ->
    assert_failure (Printf.sprintf "%s:\n  oracle: %s\n  native: %s" label (pp ro) (pp rn))

let run_installed_num_abd ~settings q call ~discard ~negatives brs =
  match List.find_opt (fun (Sort.Sort (module S)) -> S.sort = Num_sort)
          SearchAdapters.sorts with
  | None -> assert_failure "no numeric sort installed in SearchAdapters.sorts"
  | Some (Sort.Sort (module S)) ->
    let to_s f = S.sort_formula (NumLogic.formula_of_sort f) in
    let discard = List.map to_s discard in
    let negatives = List.map (fun (f, lc) -> to_s f, lc) negatives in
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
  let run_both ~settings q call ~discard ~negatives brs =
    let ro =
      Terms.preserving_fresh_ids (fun () ->
          O.abd ~settings q call ~discard ~negatives brs) in
    let rn =
      Terms.preserving_fresh_ids (fun () ->
          N.abd ~settings q call ~discard ~negatives brs) in
    ro, rn in
  [
    "c3: differential native abd vs oracle across linear, retries, negatives, and discards" >:: (fun () ->
      let settings = SearchAdapters.settings_of_globals () in
      let bvs = vars_of_list [n; m; i; j] in
      let q = make_bvs_q ~bvs ~unis:[k] in
      let check label ?(call = mk_abd_call ~bvs ()) ?(discard = []) ?(negatives = []) brs =
        let ro, rn = run_both ~settings q call ~discard ~negatives brs in
        assert_same_abd label ro rn in
      (* 1. Simple linear abduction. *)
      check "linear bound"
        [true, [], parse_num_formula "0 <= n", parse_num_formula "n <= m"];
      (* 2. Discarded answer forces weaker/alternative candidate. *)
      check "with discard"
        ~discard:[parse_num_formula "n <= 0"]
        [true, [], parse_num_formula "0 <= n ∧ n <= m", parse_num_formula "n <= 5"];
      (* 3. Negative guard synthesis (neg_before_abd=true and false). *)
      let neg_call ~neg_before_abd =
        mk_abd_call ~bvs:(vars_of_list [n]) ~any_negatives:true ~neg_before_abd () in
      let neg_brs = [true, [], parse_num_formula "1 <= n", parse_num_formula "1 <= n"] in
      let negs = [parse_num_formula "n <= 0", loc] in
      check "neg_before_abd=true" ~call:(neg_call ~neg_before_abd:true) ~negatives:negs neg_brs;
      check "neg_before_abd=false" ~call:(neg_call ~neg_before_abd:false) ~negatives:negs neg_brs;
      (* 4. Dissociate skips positive abduction while keeping negative synthesis. *)
      check "dissociate=true"
        ~call:(mk_abd_call ~bvs:(vars_of_list [n]) ~dissociate:true ~any_negatives:true ~neg_before_abd:true ())
        ~negatives:negs neg_brs;
      (* 5. Integer-only goal discharged by prove_integer_goals + abd.rounded_retry. *)
      let q_int = make_bvs_q ~bvs:(vars_of_list [n]) ~unis:[k] in
      let call_int = mk_abd_call ~bvs:(vars_of_list [n]) () in
      let ro_r, rn_r =
        run_both ~settings q_int call_int ~discard:[] ~negatives:[]
          [true, [], parse_num_formula "2 k <= 1 ∧ 0 <= k", parse_num_formula "k <= 0"] in
      assert_same_abd "integer goal discharge" ro_r rn_r;
      (* 6. Unsatisfiable refusal (Suspect -> NoAnswer). *)
      let ro_fail, rn_fail =
        run_both ~settings q_int call_int ~discard:[] ~negatives:[]
          [true, [], parse_num_formula "0 <= n", parse_num_formula "k <= 0 ∧ 1 <= k"] in
      assert_same_abd "unsat refusal" ro_fail rn_fail;
      (match rn_fail with
       | Error (Terms.NoAnswer (Num_sort, _, _, _), _) -> ()
       | _ -> assert_failure "expected NoAnswer(Num_sort) on unsat refusal"));

    "c3: R1 numeric joint stop reports sort=Num_sort through installed SearchAdapters.sorts" >:: (fun () ->
      let stops = ref [] in
      let settings = {
        (SearchAdapters.settings_of_globals ()) with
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
      (* Through SearchAdapters.settings_of_globals, Trace emits TRACE joint sort=num. *)
      let (), lines =
        Trace.capture ~search:true ~answers:false (fun () ->
            ignore (run_installed_num_abd ~settings:(SearchAdapters.settings_of_globals ())
                      q call ~discard:[] ~negatives:[] brs)) in
      assert_bool "TRACE joint sort=num emitted on numeric joint stop"
        (List.exists (String.starts_with ~prefix:"TRACE joint sort=num ") lines);
      (* Negative control: legacy Num_sort.abd never emits TRACE joint sort=num. *)
      let (), legacy_lines =
        Trace.capture ~search:true ~answers:false (fun () ->
            ignore (O.abd ~settings:(SearchAdapters.settings_of_globals ())
                      q call ~discard:[] ~negatives:[] brs)) in
      assert_bool "legacy oracle never emits TRACE joint sort=num"
        (not (List.exists (String.starts_with ~prefix:"TRACE joint sort=num ") legacy_lines)));

    "c3: JointAbd ?probe_unsolvable matrix and 300 seeded differential scripts against Joint" >:: (fun () ->
      (* Scripted probe matrix for ?probe_unsolvable. *)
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
      (* 3. Non-fatal exception in probe_unsolvable is caught -> Inconclusive. *)
      let _, stop3 = run_matrix ~probe_unsolvable:(fun _ -> failwith "boom") in
      assert_equal JointAbd.Inconclusive stop3.probe;
      (* 4. Fatal Out_of_memory escapes probe_unsolvable. *)
      let escaped =
        try
          ignore (run_matrix ~probe_unsolvable:(fun _ -> raise Out_of_memory));
          false
        with Out_of_memory -> true in
      assert_bool "Out_of_memory escapes probe_unsolvable" escaped;
      (* 300 seeded scripts differentially comparing JointAbd ?probe_unsolvable
         against Joint.JointAbduction with probe_br and probe_acc. *)
      let rng = Random.State.make [| 349; 20261211 |] in
      let next_int n = Random.State.int rng n in
      let module P = struct
        type accu = int
        type args = (int * int * int) list -> int -> int -> [`Ok of int | `Fail | `Budget | `Dead]
        type answer = int
        type discarded = int
        type branch = int
        type br_state = unit
        type validation = (VarSet.t * br_state) list
        let abd_fail_timeout = ref 2
        let abd_fail_flag = ref false
        let abd_simple step ~discard ~validation ~validate:_ ~neg_validate:_ acc br =
          match step (List.map (fun d -> d, acc, br) discard) acc br with
          | `Ok acc' -> Some (acc', validation)
          | `Fail -> None
          | `Dead -> Defs.deadcode_flag := true; None
          | `Budget -> Defs.num_abd_timeout_flag := true; None
        let extract_ans acc = acc
        let discard_ans acc = acc
        let concl_of_br _ = []
        let is_taut acc = acc = 0
        let pr_branch _ _ = ()
        let pr_ans _ _ = ()
      end in
      let module OldJ = Joint.JointAbduction (P) in
      let saved_flags = Defs.save_solver_flags () in
      Fun.protect ~finally:(fun () -> Defs.restore_solver_flags saved_flags) (fun () ->
          for trial = 0 to 299 do
            let n_brs = 1 + next_int 4 in
            let limit = next_int 4 in
            let branches = List.init n_brs (fun idx -> idx + 1) in
            (* Deterministic branch-transition table indexed by (has_discard, acc_mod, br). *)
            let table = Hashtbl.create 32 in
            let outcome_of disc_len acc br =
              let key = (disc_len > 0), acc mod 5, br in
              match Hashtbl.find_opt table key with
              | Some v -> v
              | None ->
                let v = match next_int 5 with
                  | 0 | 1 -> `Ok (acc + br)
                  | 2 -> `Fail
                  | 3 -> `Budget
                  | _ -> `Dead in
                Hashtbl.add table key v;
                v in
            let probe_br b = if b mod 2 = 0 then b + 10 else b in
            let seed_acc = 1 + next_int 3 in
            let has_seed = next_int 2 = 0 in
            let step discard acc br = outcome_of (List.length discard) acc br in
            (* Run old Joint.JointAbduction. *)
            Defs.clear_solver_flags ();
            P.abd_fail_timeout := limit;
            P.abd_fail_flag := false;
            let probe_acc =
              if not has_seed then None
              else Some (fun b -> if b >= 10 then Some (seed_acc, fun _ _ -> ()) else None) in
            let old_res =
              try
                let a =
                  OldJ.abd ~probe_br ?probe_acc step ~discard:[] []
                    ~validate:(fun _ _ -> ()) ~neg_validate:(fun _ -> 0) 0 branches in
                Ok (a, !P.abd_fail_flag, !Defs.num_abd_timeout_flag, !Defs.deadcode_flag)
              with Terms.Suspect _ ->
                Error (!P.abd_fail_flag, !Defs.num_abd_timeout_flag, !Defs.deadcode_flag) in
            (* Run JointAbd.run with numeric-style 3-attempt probe_unsolvable. *)
            let nt = ref false and nf = ref false and dead = ref false in
            let unsolvable_from acc b =
              match step [] acc b with
              | `Fail -> true
              | `Dead -> dead := true; true
              | `Budget | `Ok _ -> false in
            let probe_unsolvable b =
              let b' = probe_br b in
              unsolvable_from 0 b ||
              (b' <> b && unsolvable_from 0 b') ||
              (has_seed && b' >= 10 && unsolvable_from seed_acc b') in
            let new_res =
              try
                let a =
                  JointAbd.run ~probe_unsolvable ~sort:Num_sort ~limit
                    ~observe:ignore
                    ~note:(function
                        | JointAbd.Timeout -> nt := true
                        | JointAbd.Timeout_cleared -> nt := false
                        | JointAbd.Failed -> nf := true)
                    ~taut:(fun acc -> acc = 0)
                    ~cut:(fun acc -> acc)
                    ~attempt:(fun ~discard ~validation acc br ->
                        match step (List.map (fun d -> d, acc, br) discard) acc br with
                        | `Ok acc' -> JointAbd.Solved (acc', validation)
                        | `Fail -> JointAbd.Unsolved
                        | `Dead -> dead := true; JointAbd.Unsolved
                        | `Budget -> JointAbd.Out_of_budget)
                    ~refuse:(fun _ -> Terms.Suspect ([], dummy_loc))
                    ~discard:[] ~validation:[] 0 branches in
                Ok (a, !nf, !nt, !dead)
              with Terms.Suspect _ ->
                Error (!nf, !nt, !dead) in
            assert_equal
              ~msg:(Printf.sprintf "seeded JointAbd trial %d matches Joint.JointAbduction" trial)
              old_res new_res
          done));

    "c3: #383 real seeded-probe control through Native_num_sort.abd" >:: (fun () ->
      (* Port of NumSTest #383: dead extremum arm keeps sibling live under
         nodeadcode; zero fail budget stops main search; seeded probe finds
         branch solvable and keeps num_fail set. *)
      let saved_fail_timeout = !NumS.abd_fail_timeout_count
      and saved_nodead = !Defs.nodeadcode in
      Fun.protect ~finally:(fun () ->
          NumS.abd_fail_timeout_count := saved_fail_timeout;
          Defs.nodeadcode := saved_nodead) (fun () ->
          NumS.abd_fail_timeout_count := 0;
          Defs.nodeadcode := true;
          let bvs = vars_of_list [x; k; i; j] in
          let q = make_bvs_q ~bvs ~unis:[] in
          let call = mk_abd_call ~bvs () in
          let settings = { (SearchAdapters.settings_of_globals ()) with nodeadcode = true } in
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
          let ro, rn = run_both ~settings q call ~discard:[] ~negatives:[] brs in
          assert_same_abd "#383 seeded probe matches oracle" ro rn;
          match rn with
          | Error (Terms.NoAnswer (Num_sort, _, _, _), flags) ->
            assert_bool "#383: solvable failing branch keeps num_fail set" flags.num_fail
          | _ -> assert_failure "#383: expected NoAnswer(Num_sort) with num_fail=true"));

    "c3: #472 real guard-budget probe control and shadow guard-budget parity through Native_num_sort.abd" >:: (fun () ->
      let bvs = vars_of_list [n; k] in
      let q = make_bvs_q ~bvs ~unis:[m] in
      let call = mk_abd_call ~bvs () in
      let settings = SearchAdapters.settings_of_globals () in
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
        let budget = NumS.make_guard_search_budget () in
        let (), lines = Trace.capture (fun () ->
            NumS.with_guard_search_budget budget f;
            NumS.trace_guard_search_budget budget) in
        let line = List.find (String.starts_with ~prefix:"TRACE guard_work ") lines in
        Scanf.sscanf line "TRACE guard_work used=%d limit=%d" (fun used _ -> used) in
      let w_probe, probe_reached =
        Strategy.without [] (fun () ->
            let w = measure run_probe in
            w, Strategy.reached ()) in
      let w_probe_disabled =
        Strategy.without ["fixed_for_retry"] (fun () -> measure run_probe) in
      assert_bool "#472: failed fixed_for_retry probe charges strictly more guard work"
        (w_probe > w_probe_disabled);
      assert_bool "#472: failed probe without budget stop leaves fixed_for_retry unreached"
        (not (List.memq Strategy.fixed_for_retry probe_reached));
      let w_second = Strategy.without [] (fun () -> measure run_second) in
      assert_bool "#472: second_brs charges positive guard work" (w_second > 0);
      let combined_limit = max w_probe w_second in
      let saved_work = !NumS.guard_abduction_work in
      NumS.guard_abduction_work := combined_limit;
      Fun.protect ~finally:(fun () -> NumS.guard_abduction_work := saved_work) (fun () ->
          let shared = NumS.make_guard_search_budget () in
          let hit_limit, reached_shared =
            Strategy.without [] (fun () ->
                let hit =
                  try
                    NumS.with_guard_search_budget shared (fun () ->
                        run_probe ();
                        run_second ());
                    false
                  with NumS.Guard_search_limit _ -> true in
                hit, Strategy.reached ()) in
          assert_bool "#472: running both on shared budget hits Guard_search_limit" hit_limit;
          assert_bool "#472: shared budget records intervention"
            (NumS.guard_budget_intervened shared);
          assert_bool "#472: contributing probe marked reached on shared budget stop"
            (List.memq Strategy.fixed_for_retry reached_shared));
      (* Shadow wrapper skips double-charging under active guard budget and matches
         oracle O.abd's exact guard work debit. *)
      let w_oracle =
        Strategy.without [] (fun () ->
            measure (fun () ->
                ignore (O.abd ~settings q call ~discard:[] ~negatives:[] probe_brs))) in
      let w_shadow =
        Strategy.without [] (fun () ->
            measure (fun () ->
                ignore (SearchAdapters.Shadow_num_sort.abd
                          ~settings q call ~discard:[] ~negatives:[] probe_brs))) in
      assert_equal ~msg:"Shadow_num_sort.abd charges exact same guard work as oracle"
        ~printer:string_of_int w_oracle w_shadow);

    "c3: R6 normalized integrality in installed SearchAdapters.sorts and Legacy.allow_fractional" >:: (fun () ->
      let q = make_bvs_q ~bvs:VarSet.empty ~unis:[n] in
      let call = mk_abd_call ~bvs:VarSet.empty ~allow_fractional:(fun _ -> false) () in
      let settings = SearchAdapters.settings_of_globals () in
      (* (1/2 n + 1/2 n) + (1/2 n + 1/2 n) <= 1 simplifies to 2n <= 1, which
         rationally admits n = 1/2 but over Int_sort proves n <= 0 via round_int.
         Adding [0 <= r] over a Num_sort variable keeps [integer_linear_problem]
         false so [abd.rounded_retry] cannot mask [prove_integer_goals]:
         Native [prove_integer_goals] uses [NumDefs.is_integral_atom] (true),
         discharges [n <= 0], emits [TRACE num_proved], and returns [[]].
         Legacy [Abduction.is_integral_num_atom] rejects the 1/2 coefficients,
         so [O.abd] cannot discharge [n <= 0] and fails (n is universal outside bvs). *)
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
      (* Negative control: legacy Num_sort.abd rejects unnormalized 1/2 coefficients. *)
      let res_o, trace_o =
        Trace.capture ~search:true ~answers:false (fun () ->
            O.abd ~settings q call ~discard:[] ~negatives:[] brs) in
      (match res_o with
       | Error (Terms.NoAnswer (Num_sort, _, _, _), _) -> ()
       | Ok ((_, ans), _) ->
         assert_failure ("R6 negative control: expected legacy Num_sort.abd to fail, got " ^
                         Terms.pr_to_str NumDefs.pr_formula ans)
       | Error (e, _) ->
         assert_failure ("R6 negative control: unexpected exn " ^ Printexc.to_string e));
      assert_bool "R6 negative control: legacy abd did not emit TRACE num_proved"
        (not (List.exists (String.starts_with ~prefix:"TRACE num_proved ") trace_o));
      (* Shadow wrapper reaches its oracle when only the written [0 <= r] atom
         is whitelisted (so [has_r6_mixed_sort_diff] is false while the
         unnormalized integer premise still requires [oracle_call] alignment). *)
      let shadow_call =
        mk_abd_call ~bvs:VarSet.empty
          ~allow_fractional:(fun a -> NumDefs.eq_atom a r_atom) () in
      (match SearchAdapters.Shadow_num_sort.abd ~settings q shadow_call
               ~discard:[] ~negatives:[] brs with
       | Ok ((_, []), _) -> ()
       | Ok ((_, ans), _) ->
         assert_failure ("R6 shadow: expected empty answer, got " ^
                         Terms.pr_to_str NumDefs.pr_formula ans)
       | Error (e, _) ->
         assert_failure ("R6 shadow: expected Ok([], _), got Error " ^ Printexc.to_string e));
      (* Mixed-sort atom [x_num <= n] is non-integral under NumDefs.is_integral_atom:
         rejected as an integer-entailment hypothesis when allow_fractional=false,
         but whitelisted by SearchAdapters.Legacy.allow_fractional when written. *)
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
      and saved_cands = !NumS.abd_candidates_count in
      Fun.protect ~finally:(fun () ->
          Defs.restore_solver_flags saved_flags;
          Defs.nodeadcode := saved_nodead;
          NumS.abd_candidates_count := saved_cands) (fun () ->
          Defs.clear_solver_flags ();
          NumS.abd_candidates_count := 0;
          let bvs = vars_of_list [n; m] in
          let q = make_bvs_q ~bvs ~unis:[k] in
          let call = mk_abd_call ~bvs () in
          let settings = SearchAdapters.settings_of_globals () in
          (* 1. Failing call hits num_candidates in returned flags while leaving
             global Defs.*_flag untouched. *)
          (match N.abd ~settings q call ~discard:[] ~negatives:[]
                   [true, [], parse_num_formula "0 <= n", parse_num_formula "n <= m"] with
           | Error (_, flags) ->
             assert_bool "returned flags record num_candidates" flags.num_candidates
           | Ok _ -> assert_failure "expected refusal with abd_candidates_count=0");
          assert_equal ~msg:"global Defs.solver_flags stayed clear after native abd"
            Defs.empty_solver_flags (Defs.save_solver_flags ());
          (* 2. Subsequent empty call and clean call return all-false flags. *)
          NumS.abd_candidates_count := saved_cands;
          (match N.abd ~settings q call ~discard:[] ~negatives:[] [] with
           | Ok ((_, []), flags) ->
             assert_equal ~msg:"empty call flags clear" Defs.empty_solver_flags flags
           | _ -> assert_failure "expected Ok([], empty_flags) on empty branches");
          (match N.abd ~settings q call ~discard:[] ~negatives:[]
                   [true, [], parse_num_formula "0 <= n", parse_num_formula "n <= m"] with
           | Ok (_, flags) ->
             assert_equal ~msg:"clean call flags clear" Defs.empty_solver_flags flags
           | Error (e, _) -> assert_failure ("expected Ok on clean call: " ^ Printexc.to_string e));
          (* 3. settings.nodeadcode governs Native_num_sort.abd regardless of !Defs.nodeadcode. *)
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
          (match N.abd ~settings:settings_allow q call ~discard:[] ~negatives:[] dead_brs with
           | Ok ((_, []), flags) ->
             assert_bool "settings.nodeadcode=false accepts dead premise with deadcode=false"
               (not flags.deadcode)
           | _ -> assert_failure "expected Ok when settings.nodeadcode=false");
          (* Shadow wrapper applies caller's settings.nodeadcode to its oracle too
             and restores Defs.nodeadcode afterward. *)
          (match SearchAdapters.Shadow_num_sort.abd
                   ~settings:settings_allow q call ~discard:[] ~negatives:[] dead_brs with
           | Ok ((_, []), flags) ->
             assert_bool "shadow with settings.nodeadcode=false stays clean" (not flags.deadcode)
           | _ -> assert_failure "expected Ok from Shadow_num_sort.abd when settings.nodeadcode=false");
          assert_bool "Defs.nodeadcode restored to true after shadow abd" !Defs.nodeadcode));

    "c3: CLI knob plumbing for native abd" >:: (fun () ->
      let bvs = vars_of_list [n; m; i; j] in
      let q = make_bvs_q ~bvs ~unis:[k] in
      let call = mk_abd_call ~bvs () in
      let settings = SearchAdapters.settings_of_globals () in
      (* 1. no_num_abduction suppresses positive abduction and matches oracle. *)
      let saved_no_abd = !Abduction.no_num_abduction in
      Fun.protect ~finally:(fun () -> Abduction.no_num_abduction := saved_no_abd) (fun () ->
          Abduction.no_num_abduction := true;
          let brs = [true, [], parse_num_formula "0 <= n", parse_num_formula "n <= m"] in
          let ro, rn = run_both ~settings q call ~discard:[] ~negatives:[] brs in
          assert_same_abd "no_num_abduction=true" ro rn;
          match rn with
          | Ok ((_, []), _) -> ()
          | _ -> assert_failure "no_num_abduction=true must return empty formula");
      (* 2. abd_candidates_count=0 trips num_candidates; default succeeds. *)
      let saved_cands = !NumS.abd_candidates_count in
      Fun.protect ~finally:(fun () -> NumS.abd_candidates_count := saved_cands) (fun () ->
          NumS.abd_candidates_count := 0;
          let brs = [true, [], parse_num_formula "0 <= n", parse_num_formula "n <= m"] in
          let ro, rn = run_both ~settings q call ~discard:[] ~negatives:[] brs in
          assert_same_abd "abd_candidates_count=0" ro rn;
          match rn with
          | Error (_, fl) -> assert_bool "abd_candidates_count=0 sets num_candidates" fl.num_candidates
          | Ok _ -> assert_failure "expected refusal at abd_candidates_count=0");
      (* 3. abd_timeout_count=0 trips num_timeout; default succeeds. *)
      let saved_to = !NumS.abd_timeout_count in
      Fun.protect ~finally:(fun () -> NumS.abd_timeout_count := saved_to) (fun () ->
          NumS.abd_timeout_count := 0;
          let brs = [true, [], parse_num_formula "0 <= n", parse_num_formula "n <= m"] in
          let ro, rn = run_both ~settings q call ~discard:[] ~negatives:[] brs in
          assert_same_abd "abd_timeout_count=0" ro rn;
          match rn with
          | Error (_, fl) -> assert_bool "abd_timeout_count=0 sets num_timeout" fl.num_timeout
          | Ok _ -> assert_failure "expected refusal at abd_timeout_count=0");
      (* 4. Scoring/rotation/prune/revert knobs plumbed through NumEnv match oracle. *)
      let saved_rot = !NumS.abd_rotations
      and saved_prune = !NumS.abd_prune_at
      and saved_rew = !NumS.reward_constrn
      and saved_aff = !NumS.affine_penalty
      and saved_comp = !NumS.complexity_penalty
      and saved_scale = !NumS.complexity_scale
      and saved_mg = !NumS.more_general
      and saved_rev = !NumS.revert_csts
      and saved_pbl = !NumS.prefer_bound_to_local
      and saved_pbo = !NumS.prefer_bound_to_outer
      and saved_o1 = !NumS.only_off_by_1
      and saved_cap = !NumS.concl_abd_penalty
      and saved_dp = !NumS.discard_penalty
      and saved_npv = !NumS.nonparam_vars_penalty in
      Fun.protect ~finally:(fun () ->
          NumS.abd_rotations := saved_rot;
          NumS.abd_prune_at := saved_prune;
          NumS.reward_constrn := saved_rew;
          NumS.affine_penalty := saved_aff;
          NumS.complexity_penalty := saved_comp;
          NumS.complexity_scale := saved_scale;
          NumS.more_general := saved_mg;
          NumS.revert_csts := saved_rev;
          NumS.prefer_bound_to_local := saved_pbl;
          NumS.prefer_bound_to_outer := saved_pbo;
          NumS.only_off_by_1 := saved_o1;
          NumS.concl_abd_penalty := saved_cap;
          NumS.discard_penalty := saved_dp;
          NumS.nonparam_vars_penalty := saved_npv) (fun () ->
          (* abd_rotations=0 skips equation rotations on k = n => m = 0 (with discard m = 0). *)
          let bvs_rot = vars_of_list [n; m] in
          let q_rot = make_bvs_q ~bvs:bvs_rot ~unis:[] in
          let call_rot = mk_abd_call ~bvs:bvs_rot () in
          let brs_rot = [true, [], parse_num_formula "n = 0", parse_num_formula "m = 0"] in
          let disc_rot = [parse_num_formula "m = 0"] in
          NumS.abd_rotations := 0;
          let ro0, rn0 = run_both ~settings q_rot call_rot ~discard:disc_rot ~negatives:[] brs_rot in
          assert_same_abd "abd_rotations=0" ro0 rn0;
          assert_bool "abd_rotations=0 refuses rotated answer" (Result.is_error rn0);
          NumS.abd_rotations := 2;
          let ro2, rn2 = run_both ~settings q_rot call_rot ~discard:disc_rot ~negatives:[] brs_rot in
          assert_same_abd "abd_rotations=2" ro2 rn2;
          assert_bool "abd_rotations=2 finds rotated answer" (Result.is_ok rn2);
          (* abd_prune_at=1 prunes 1-var transform n=0 (needs < 1 -> rejected vs < 2 -> accepted). *)
          NumS.abd_prune_at := 1;
          let rop, rnp = run_both ~settings q_rot call_rot ~discard:disc_rot ~negatives:[] brs_rot in
          assert_same_abd "abd_prune_at=1" rop rnp;
          assert_bool "abd_prune_at=1 prunes 1-var rotation" (Result.is_error rnp);
          NumS.abd_prune_at := 2;
          let rop2, rnp2 = run_both ~settings q_rot call_rot ~discard:disc_rot ~negatives:[] brs_rot in
          assert_same_abd "abd_prune_at=2" rop2 rnp2;
          assert_bool "abd_prune_at=2 keeps 1-var rotation" (Result.is_ok rnp2);
          NumS.abd_prune_at := saved_prune;
          (* affine_penalty flips tie-break between constant bound n <= 0 and relational bound n <= m
             under premise m <= 0 and goal n <= 0 (or m = 0). *)
          let brs_score = [
            true, [], parse_num_formula "m <= 5 ∧ 0 <= m", parse_num_formula "n <= 5";
          ] in
          NumS.affine_penalty := 100;
          let ro_hi, rn_hi = run_both ~settings q call ~discard:[] ~negatives:[] brs_score in
          assert_same_abd "affine_penalty=100" ro_hi rn_hi;
          NumS.affine_penalty := -100;
          let ro_lo, rn_lo = run_both ~settings q call ~discard:[] ~negatives:[] brs_score in
          assert_same_abd "affine_penalty=-100" ro_lo rn_lo;
          assert_bool "affine_penalty changes chosen bound" (rn_hi <> rn_lo);
          NumS.affine_penalty := saved_aff;
          (* Non-default scoring/preference flags agree between native and oracle. *)
          NumS.reward_constrn := -5;
          NumS.complexity_penalty := 4.0;
          NumS.complexity_scale := `Pow 2.0;
          NumS.more_general := true;
          NumS.revert_csts := false;
          NumS.prefer_bound_to_local := true;
          NumS.prefer_bound_to_outer := true;
          NumS.only_off_by_1 := true;
          NumS.concl_abd_penalty := 12;
          NumS.discard_penalty := 10;
          NumS.nonparam_vars_penalty := 12;
          let brs_pref = [
            true, [], parse_num_formula "0 <= n ∧ n <= m ∧ m <= i", parse_num_formula "n <= i";
            true, [], parse_num_formula "j = 0 ∧ m = 0", parse_num_formula "n = 0 ∧ i = 0";
          ] in
          let ro_p, rn_p =
            run_both ~settings q
              (mk_abd_call ~bvs ~nonparam_vars:(VarSet.singleton m)
                 ~upward_of:(fun a b -> a = n && b = i) ())
              ~discard:[parse_num_formula "n <= m"] ~negatives:[] brs_pref in
          assert_same_abd "non-default scoring/preference knobs" ro_p rn_p));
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
        let base = SearchAdapters.num_env () in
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
        let on_validate ({ NumEnv.kind; hit; rows; guarded } : NumEnv.validate_solve) =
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
  (* Matches NumSTest.run_brs quantifier ordering (Same_params) and bound
     variables (conclusion variables minus universals) so the #361 controls
     exercise the exact same problem instances on oracle and native. *)
  let run_brs_pair ~settings ~unis pairs =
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
    let ro =
      Terms.preserving_fresh_ids (fun () ->
          O.abd ~settings qc call ~discard:[] ~negatives:[] brs) in
    let rn, counts =
      Terms.preserving_fresh_ids (fun () ->
          run_observed_abd ~settings qc call ~discard:[] ~negatives:[] brs) in
    ro, rn, counts in
  let run_case ~settings ~unis ?(discard = []) pairs =
    let brs = List.map br_of pairs in
    let all_vs =
      List.fold_left (fun acc (_, _, p, c) ->
          VarSet.union acc (VarSet.union (fvs_formula p) (fvs_formula c)))
        VarSet.empty brs in
    let bvs = VarSet.diff all_vs unis in
    let q = make_q_unis ~unis in
    let call = mk_abd_call ~bvs () in
    let ro =
      Terms.preserving_fresh_ids (fun () ->
          O.abd ~settings q call ~discard ~negatives:[] brs) in
    let rn, counts =
      Terms.preserving_fresh_ids (fun () ->
          run_observed_abd ~settings q call ~discard ~negatives:[] brs) in
    ro, rn, counts in
  let ans_of_ok label = function
    | Ok ((_, ans), _) -> ans
    | Error (e, _) -> assert_failure (label ^ ": expected Ok, got " ^ Printexc.to_string e) in
  [
    "c4: R4 validate memo records prem/concl/live hits and matches oracle on full #361 matrix" >:: (fun () ->
      let settings = { (SearchAdapters.settings_of_globals ()) with nodeadcode = true } in
      let saved_nd = !Defs.nodeadcode in
      Fun.protect ~finally:(fun () -> Defs.nodeadcode := saved_nd) (fun () ->
          Defs.nodeadcode := true;
          (* 1. Pattern-bound d_eqs Opti_w refusal + accepted neighbour (#331/#361). *)
          let pat_opt_unis = fvs_formula (parse_num_formula "0<=n_pat ∧ 0<=j1 ∧ 0<=j2 ∧ 0<=j3") in
          let ro1, rn1, c1 = run_brs_pair ~settings ~unis:pat_opt_unis [
              "", "1 <= max(n, m)";
              "m <= 0 ∧ n_pat = n", "1 <= n_pat";
              "0 <= j1 ∧ 0 <= j2 ∧ 0 <= j3", "0 = max(n, k)";
            ] in
          assert_same_abd "#331 pattern-bound Opti_w refusal" ro1 rn1;
          assert_bool "#331 pattern-bound Opti_w must fail" (Result.is_error rn1);
          assert_bool "#331 pattern-bound Opti_w hits prem cache" (c1.prem_hits > 0);
          assert_bool "#331 pattern-bound Opti_w hits concl cache" (c1.concl_hits > 0);
          let ro1_ok, rn1_ok, _ = run_brs_pair ~settings ~unis:pat_opt_unis [
              "", "1 <= max(n, m)";
              "m <= 0 ∧ n_pat = n", "1 <= n_pat";
              "0 <= j1 ∧ 0 <= j2 ∧ 0 <= j3", "0 = max(n + -1, k)";
            ] in
          assert_same_abd "#331 pattern-bound Opti_w neighbour" ro1_ok rn1_ok;
          let pat_opt_ok = ans_of_ok "#331 pattern-bound Opti_w neighbour" rn1_ok in
          assert_bool "pattern-bound Opti_w neighbour keeps B live (n=1 /\\ m=0 /\\ k=0)"
            (Aux.is_right (NumLogic.satisfiable (pat_opt_ok @ parse_num_formula "n = 1 ∧ m = 0 ∧ k = 0")));
          assert_bool "pattern-bound Opti_w neighbour implies both extrema"
            (NumLogic.implies_cnj (NumLogic.satisfiable_exn pat_opt_ok)
               (parse_num_formula "1 <= max(n, m) ∧ 0 = max(n + -1, k)"));
          (* 2. Pattern-bound d_eqs Subopti_w refusal + accepted neighbour (#331/#361). *)
          let pat_sub_unis = fvs_formula (parse_num_formula "0<=n_pat ∧ 0<=m1 ∧ 0<=m2 ∧ 0<=m3 ∧ 0<=m4") in
          let ro2, rn2, c2 = run_brs_pair ~settings ~unis:pat_sub_unis [
              "", "min(i, k) <= 0 ∧ 0 <= k";
              "1 <= i ∧ n_pat = k", "n_pat <= 0";
              "0 <= m1 ∧ 0 <= m2 ∧ 0 <= m3 ∧ 0 <= m4", "min(1 + -k, i) <= 0";
            ] in
          assert_same_abd "#331 pattern-bound Subopti_w refusal" ro2 rn2;
          assert_bool "#331 pattern-bound Subopti_w must fail" (Result.is_error rn2);
          assert_bool "#331 pattern-bound Subopti_w hits prem/concl cache"
            (c2.prem_hits > 0 && c2.concl_hits > 0);
          let ro2_ok, rn2_ok, _ = run_brs_pair ~settings ~unis:pat_sub_unis [
              "", "min(i, k) <= 0 ∧ 0 <= k";
              "1 <= i ∧ n_pat = k", "n_pat <= 0";
              "0 <= m1 ∧ 0 <= m2 ∧ 0 <= m3 ∧ 0 <= m4", "min(-k, i) <= 0";
            ] in
          assert_same_abd "#331 pattern-bound Subopti_w neighbour" ro2_ok rn2_ok;
          let pat_sub_ok = ans_of_ok "#331 pattern-bound Subopti_w neighbour" rn2_ok in
          assert_bool "pattern-bound Subopti_w neighbour keeps B live (i=1 /\\ k=0)"
            (Aux.is_right (NumLogic.satisfiable (pat_sub_ok @ parse_num_formula "i = 1 ∧ k = 0")));
          assert_bool "pattern-bound Subopti_w neighbour implies both extrema"
            (NumLogic.implies_cnj (NumLogic.satisfiable_exn pat_sub_ok)
               (parse_num_formula "min(i, k) <= 0 ∧ 0 <= k ∧ min(-k, i) <= 0"));
          (* 3. Candidate alias in eqs: both directions (B=n1,A=n2 and B=n2,A=n1),
             both Opti_w and linear conclusions, plus accepted neighbour (#331/#361). *)
          let alias2_unis = fvs_formula (parse_num_formula "0<=j1 ∧ 0<=j2") in
          let check_alias_dir label b_var a_var =
            let ro_o, rn_o, _ = run_brs_pair ~settings ~unis:alias2_unis [
                "", "n1 = n2";
                "", "1 <= max(" ^ b_var ^ ", m)";
                "m <= 0", "1 <= " ^ b_var;
                "0 <= j1 ∧ 0 <= j2", "0 = max(" ^ a_var ^ ", k)";
              ] in
            assert_same_abd (label ^ " Opti_w") ro_o rn_o;
            assert_bool (label ^ " Opti_w must fail") (Result.is_error rn_o);
            let ro_l, rn_l, _ = run_brs_pair ~settings ~unis:alias2_unis [
                "", "n1 = n2";
                "", "1 <= max(" ^ b_var ^ ", m)";
                "m <= 0", "1 <= " ^ b_var;
                "0 <= j1 ∧ 0 <= j2", a_var ^ " <= 0";
              ] in
            assert_same_abd (label ^ " linear") ro_l rn_l;
            assert_bool (label ^ " linear must fail") (Result.is_error rn_l) in
          check_alias_dir "#331 eqs alias (B=n1, A=n2)" "n1" "n2";
          check_alias_dir "#331 eqs alias (B=n2, A=n1)" "n2" "n1";
          let ro3_ok, rn3_ok, _ = run_brs_pair ~settings ~unis:alias2_unis [
              "", "n1 = n2";
              "", "1 <= max(n1, m)";
              "m <= 0", "1 <= n1";
              "0 <= j1 ∧ 0 <= j2", "0 = max(n2 + -1, k)";
            ] in
          assert_same_abd "#331 eqs alias neighbour" ro3_ok rn3_ok;
          let alias_ok = ans_of_ok "#331 eqs alias neighbour" rn3_ok in
          assert_bool "eqs alias neighbour keeps B live (n1=1 /\\ n2=1 /\\ m=0 /\\ k=0)"
            (Aux.is_right (NumLogic.satisfiable
                             (alias_ok @ parse_num_formula "n1 = 1 ∧ n2 = 1 ∧ m = 0 ∧ k = 0")));
          (* 4. Constant-collapse alias: both directions + accepted neighbour (#331/#361). *)
          let alias3_unis = fvs_formula (parse_num_formula "0<=j1 ∧ 0<=j2 ∧ 0<=j3") in
          let check_collapse label b_var a_var =
            let ro_c, rn_c, _ = run_brs_pair ~settings ~unis:alias3_unis [
                "", "n1 = n2";
                "", "1 <= max(" ^ b_var ^ " + k, m)";
                "m <= 0 ∧ k <= 0", "1 <= " ^ b_var;
                "0 <= j1 ∧ 0 <= j2 ∧ 0 <= j3", a_var ^ " = 0";
              ] in
            assert_same_abd label ro_c rn_c;
            assert_bool (label ^ " must fail") (Result.is_error rn_c) in
          check_collapse "#331 constant-collapse alias (B=n1, A=n2)" "n1" "n2";
          check_collapse "#331 constant-collapse alias (B=n2, A=n1)" "n2" "n1";
          let ro4_ok, rn4_ok, _ = run_brs_pair ~settings ~unis:alias3_unis [
              "", "n1 = n2";
              "", "1 <= max(n2 + k, m)";
              "m <= 0 ∧ k <= 0", "1 <= n2";
              "0 <= j1 ∧ 0 <= j2 ∧ 0 <= j3", "n1 = 1";
            ] in
          assert_same_abd "#331 constant-collapse neighbour" ro4_ok rn4_ok;
          let collapse_ok = ans_of_ok "#331 constant-collapse neighbour" rn4_ok in
          assert_bool "constant-collapse neighbour keeps B live (n1=1 /\\ n2=1 /\\ m=0 /\\ k=0)"
            (Aux.is_right (NumLogic.satisfiable
                             (collapse_ok @ parse_num_formula "n1 = 1 ∧ n2 = 1 ∧ m = 0 ∧ k = 0")));
          (* 5. Alternating eqs -> d_eqs -> eqs chain refusal + accepted neighbour (#331/#361). *)
          let ro5, rn5, _ = run_brs_pair ~settings ~unis:alias3_unis [
              "", "n1 = n2 ∧ n3 = n4";
              "", "1 <= max(n4, m)";
              "m <= 0 ∧ n2 = n3", "1 <= n4";
              "0 <= j1 ∧ 0 <= j2 ∧ 0 <= j3", "n1 <= 0";
            ] in
          assert_same_abd "#331 alternating chain refusal" ro5 rn5;
          assert_bool "#331 alternating chain must fail" (Result.is_error rn5);
          let ro5_ok, rn5_ok, _ = run_brs_pair ~settings ~unis:alias3_unis [
              "", "n1 = n2 ∧ n3 = n4";
              "", "1 <= max(n4, m)";
              "m <= 0 ∧ n2 = n3", "1 <= n4";
              "0 <= j1 ∧ 0 <= j2 ∧ 0 <= j3", "n1 <= 1";
            ] in
          assert_same_abd "#331 alternating chain neighbour" ro5_ok rn5_ok;
          let chain_ok = ans_of_ok "#331 alternating chain neighbour" rn5_ok in
          assert_bool "alternating chain neighbour keeps B live (n1=n2=n3=n4=1 /\\ m=0)"
            (Aux.is_right (NumLogic.satisfiable
                             (chain_ok @ parse_num_formula "n1 = 1 ∧ n2 = 1 ∧ n3 = 1 ∧ n4 = 1 ∧ m = 0")));
          (* 6. Multi-branch liveness hits Validate_live cache (untouched branch
             whose premise shares variables with repeated candidate states). *)
          let live_unis = fvs_formula (parse_num_formula "0<=j1 ∧ 0<=j2 ∧ 0<=j3 ∧ 0<=j5") in
          let ro_lv, rn_lv, c_lv = run_case ~settings ~unis:live_unis [
              "", "1 <= max(n, m)";
              "m <= 0", "1 <= n";
              "0 <= n ∧ n <= 5", "0 <= j5";
              "0 <= j1 ∧ 0 <= j2 ∧ 0 <= j3", "0 = max(n, k)";
            ] in
          assert_same_abd "multi-branch Validate_live parity" ro_lv rn_lv;
          assert_bool
            (Printf.sprintf "multi-branch Validate_live hits live cache (total=%d hits=%d)"
               c_lv.live_total c_lv.live_hits)
            (c_lv.live_hits > 0)));

    "c4: R4 validate memo bypasses caching under active guard budget" >:: (fun () ->
      let settings = { (SearchAdapters.settings_of_globals ()) with nodeadcode = true } in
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
            let budget = NumS.make_guard_search_budget () in
            let res_ref = ref None in
            let (), lines = Trace.capture (fun () ->
                NumS.with_guard_search_budget budget (fun () -> res_ref := Some (f ()));
                NumS.trace_guard_search_budget budget) in
            let line = List.find (String.starts_with ~prefix:"TRACE guard_work ") lines in
            let used = Scanf.sscanf line "TRACE guard_work used=%d limit=%d" (fun u _ -> u) in
            Option.get !res_ref, used in
          let ro, w_o =
            measure (fun () ->
                Terms.preserving_fresh_ids (fun () ->
                    O.abd ~settings q call ~discard:[] ~negatives:[] brs)) in
          let (rn, counts), w_n =
            measure (fun () ->
                Terms.preserving_fresh_ids (fun () ->
                    run_observed_abd ~settings q call ~discard:[] ~negatives:[] brs)) in
          assert_same_abd "guarded R4 matches oracle" ro rn;
          assert_equal ~msg:"guarded R4 charges exact same guard work as oracle"
            ~printer:string_of_int w_o w_n;
          assert_bool "guarded R4 observes guarded validate solves" (counts.guarded_total > 0);
          assert_equal ~msg:"guarded R4 performs zero cache hits" ~printer:string_of_int
            0 counts.guarded_hits));

    "c4: R4 validate memo replays cached row charges and matches row-budget controls" >:: (fun () ->
      let settings = { (SearchAdapters.settings_of_globals ()) with nodeadcode = true } in
      let saved_nd = !Defs.nodeadcode
      and saved_rows = !NumS.search_max_rows
      and saved_ft = !NumS.abd_fail_timeout_count in
      Fun.protect ~finally:(fun () ->
          Defs.nodeadcode := saved_nd;
          NumS.search_max_rows := saved_rows;
          NumS.abd_fail_timeout_count := saved_ft) (fun () ->
          Defs.nodeadcode := true;
          (* 1. Port of NumSTest 'row limit stops numeric candidate validation'. *)
          NumS.search_max_rows := 2;
          let ro_lim, rn_lim, c_lim = run_case ~settings ~unis:VarSet.empty [
              "", "j<=0 ∧ -j<=2";
              "-k<=2", "i+j+1<=2 ∧ 0<=-k ∧ j<=1";
            ] in
          assert_same_abd "row limit stops numeric candidate validation" ro_lim rn_lim;
          assert_bool "abd_branches.validate limit fires at (2, 2)"
            (List.mem (2, 2) c_lim.validate_limits);
          (* 2. Port of NumSTest 'row limit in a kept-dead retry preserves the
             first rejection' (NumSTest.ml:3130-3160) through Native_num_sort.abd. *)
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
          let kd_settings = { (SearchAdapters.settings_of_globals ()) with nodeadcode = false } in
          Defs.nodeadcode := false;
          let run_kd disabled =
            Strategy.without disabled (fun () ->
                NumS.search_max_rows := 2;
                let ro, lines_o = Trace.capture (fun () ->
                    Terms.preserving_fresh_ids (fun () ->
                        O.abd ~settings:kd_settings kd_q kd_call
                          ~discard:[] ~negatives:[] kd_branches)) in
                let (rn, c_kd), lines_n = Trace.capture (fun () ->
                    Terms.preserving_fresh_ids (fun () ->
                        run_observed_abd ~settings:kd_settings kd_q kd_call
                          ~discard:[] ~negatives:[] kd_branches)) in
                assert_same_abd ("kept-dead retry (" ^ String.concat "," disabled ^ ")") ro rn;
                let msg = match rn with
                  | Error (Terms.Contradiction (Num_sort, msg, _, _), _) -> msg
                  | _ -> assert_failure "kept-dead retry expected Contradiction(Num_sort)" in
                msg, lines_o, lines_n, c_kd) in
          let first_msg, _, first_lines, c_first = run_kd ["keep_discarded_retry"] in
          assert_bool first_msg (String.starts_with ~prefix:"A branch discarded as dead code" first_msg);
          assert_bool ("pass 1 hit abd_branches.validate row limit:\n" ^ String.concat "\n" first_lines)
            (c_first.validate_limits = [] &&
             not (List.exists (String.starts_with ~prefix:"TRACE num_limit check=abd_branches.validate ")
                    first_lines));
          let retried_msg, _, retried_lines, c_kd = run_kd [] in
          assert_equal ~printer:Fun.id first_msg retried_msg;
          assert_bool "kept-dead retry hits abd_branches.validate limit (2, 2)"
            (List.mem (2, 2) c_kd.validate_limits &&
             List.exists (fun l ->
                 String.starts_with ~prefix:"TRACE num_limit check=abd_branches.validate used=2 limit=2" l)
               retried_lines);
          NumS.search_max_rows := saved_rows;
          let ro_kd_ok =
            Terms.preserving_fresh_ids (fun () ->
                O.abd ~settings:kd_settings kd_q kd_call ~discard:[] ~negatives:[] kd_branches) in
          let rn_kd_ok, _ =
            Terms.preserving_fresh_ids (fun () ->
                run_observed_abd ~settings:kd_settings kd_q kd_call ~discard:[] ~negatives:[] kd_branches) in
          assert_same_abd "kept-dead retry default budget matches oracle" ro_kd_ok rn_kd_ok;
          let kd_ans = ans_of_ok "kept-dead retry default budget" rn_kd_ok in
          assert_bool "kept-dead retry default budget implies i<=j /\\ j<=0"
            (NumLogic.implies_cnj (NumLogic.satisfiable_exn kd_ans)
               (parse_num_formula "i<=j ∧ j<=0"));
          Defs.nodeadcode := true;
          (* 3. Cached Valid_ok with rows > 0 replayed into seeded_validate's
             require_case on the same row charge: main search solves branch 0
             (x = k), tries candidate (k <= 0 /\ 0 <= m) on branch 1, validates
             branch 2 (caching a positive-row Valid_ok whose state carries an
             extremum), then fails on branch 3 (1 <= x). With fail budget 0,
             probe_unsolvable runs seeded_validate on branch 1 from x = k,
             hitting the cached entry on branch 2 and running require_case on
             the same row charge. At search_max_rows = 6, replaying the cached
             rows makes require_case trip Projection_limit and preserves
             num_fail = true (skipping replay flips num_fail to false). *)
          NumS.abd_fail_timeout_count := 0;
          let replay_brs = [
            "", "x = k";
            "0 <= j ∧ j <= 2 ∧ -m <= 2",
            "m + j <= 4 ∧ -j <= 1 ∧ 0 <= max(m + j + -10, j + -m + 2)";
            "i <= 9", "1 <= x";
            "0 <= n", "k <= 0 ∧ 0 <= m";
          ] in
          let replay_unis = fvs_formula (parse_num_formula "0 <= n") in
          NumS.search_max_rows := 20;
          let ro_rep, rn_rep, c_rep = run_case ~settings ~unis:replay_unis replay_brs in
          assert_same_abd "cached row charge replay under seeded_validate (limit=20)" ro_rep rn_rep;
          assert_bool
            (Printf.sprintf "replay test exercises positive-row cache hits (got %d, prem=%d/%d concl=%d/%d)"
               c_rep.hit_rows_pos c_rep.prem_hits c_rep.prem_total c_rep.concl_hits c_rep.concl_total)
            (c_rep.hit_rows_pos > 0);
          for lim = 1 to 12 do
            NumS.search_max_rows := lim;
            let ro_l, rn_l, c_l = run_case ~settings ~unis:replay_unis replay_brs in
            assert_same_abd (Printf.sprintf "seeded_validate row limit %d" lim) ro_l rn_l;
            if lim = 6 then (
              assert_bool "seeded_validate row limit 6 exercises positive-row cache hit"
                (c_l.hit_rows_pos > 0);
              match rn_l with
              | Error (Terms.NoAnswer (Num_sort, _, _, _), fl) ->
                assert_bool "seeded_validate row limit 6 preserves num_fail=true via replayed charge"
                  fl.num_fail
              | _ ->
                assert_failure "seeded_validate row limit 6 expected NoAnswer(Num_sort) with num_fail=true")
          done));

    "c4: R4 validate memo disables past warmup on high-miss workload" >:: (fun () ->
      let settings = { (SearchAdapters.settings_of_globals ()) with nodeadcode = false } in
      let saved_nd = !Defs.nodeadcode
      and saved_cands = !NumS.abd_candidates_count
      and saved_to = !NumS.abd_timeout_count in
      Fun.protect ~finally:(fun () ->
          Defs.nodeadcode := saved_nd;
          NumS.abd_candidates_count := saved_cands;
          NumS.abd_timeout_count := saved_to) (fun () ->
          Defs.nodeadcode := false;
          NumS.abd_candidates_count := 5000;
          NumS.abd_timeout_count := 5000;
          (* Branch 0 requires 1 <= i (only via i1) and 0 <= j,k,l (each with
             5 choices in bvs -> 5^3 = 125 distinct candidates, all containing
             1 <= i1). Ten passing branches run before the rejecting branch
             (i1 <= 0), generating > 1024 distinct misses and < 10% hits,
             tripping the adaptive cutoff; probe_unsolvable then re-validates
             earlier candidates in the same abd_branches call, which must all
             miss because the cache was disabled and cleared. *)
          let unis = fvs_formula (parse_num_formula "0 <= i ∧ 0 <= j ∧ 0 <= k ∧ 0 <= l ∧ 0 <= m1") in
          let sum_all =
            "i1 + j1 + j2 + j3 + j4 + j5 + k1 + k2 + k3 + k4 + k5 + l1 + l2 + l3 + l4 + l5" in
          let passing =
            List.init 10 (fun idx ->
                let c = -10 - idx in
                Printf.sprintf "%d <= i1" c, Printf.sprintf "%d <= %s" c sum_all) in
          let ro, rn, c = run_case ~settings ~unis (
              ("i1 <= i ∧ " ^
               "j1 <= j ∧ j2 <= j ∧ j3 <= j ∧ j4 <= j ∧ j5 <= j ∧ " ^
               "k1 <= k ∧ k2 <= k ∧ k3 <= k ∧ k4 <= k ∧ k5 <= k ∧ " ^
               "l1 <= l ∧ l2 <= l ∧ l3 <= l ∧ l4 <= l ∧ l5 <= l",
               "1 <= i ∧ 0 <= j ∧ 0 <= k ∧ 0 <= l")
              :: passing
              @ ["0 <= m1", "i1 <= 0"]) in
          assert_same_abd "high-miss adaptive cutoff matches oracle" ro rn;
          assert_bool "high-miss workload tripped adaptive cutoff" c.cutoff_tripped;
          assert_bool
            (Printf.sprintf "subsequent lookups after cutoff ran and missed (misses=%d, hits=%d)"
               c.misses_after_cutoff c.hits_after_cutoff)
            (c.misses_after_cutoff > 0 && c.hits_after_cutoff = 0)));

    "#545: NumEnv.case_split and NumSort.abd preserve non-Rows Projection_limit causes" >:: (fun () ->
      (* 1. NumEnv.case_split converts Rows exhaustion into case_split_limit_msg,
            while letting Expansion, Enumeration, and Unbounded propagate with
            their cause intact. *)
      let w_var name = [[iv name], Num.num_of_int 1], Num.num_of_int 0, loc in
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
            65x65 product) without converting it or debiting projection_exhausted. *)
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
      let settings = SearchAdapters.settings_of_globals () in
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
      let exp_brs = [false, [], [], [Leq (Cst (0, 1), prod65, loc)]] in
      let exp_bvs = NumDefs.fvs_term prod65 in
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

let tests =
  "NumSort" >::: (
    differential_core_tests @
    r3_min_int_tests @
    r6_integrality_tests @
    wrapper_and_routing_tests @
    c2_disjelim_and_neg_tests @
    c3_abd_tests @
    c4_validate_memo_tests
  )
