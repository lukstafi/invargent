(** Tests for the native numeric sort ({!Invargent_search.NumSort}),
    environment ({!Invargent_search.NumEnv}), substitution ({!Invargent_search.NumSubst}),
    pruning ({!Invargent_search.NumPrune}), and {!NumDefs.is_integral_atom} (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open OUnit
open Defs
open NumDefs
open Invargent_search

module N = SearchAdapters.Native_num_core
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
      let module Tight_zero = NumSort.Make_core (NumLogic) (struct let env = tight_env 0 end) in
      let module Tight_one = NumSort.Make_core (NumLogic) (struct let env = tight_env 1 end) in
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
      let module Routed = NumSort.Make_core (Counting_prim) (struct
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
      assert_equal ~printer:string_of_int 2 !sat_calls);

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
          let sorts = [Sort.Sort (module SearchAdapters.Hybrid_num_sort)]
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
      let module H = SearchAdapters.Hybrid_num_sort in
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

let tests =
  "NumSort" >::: (
    differential_core_tests @
    r3_min_int_tests @
    r6_integrality_tests @
    wrapper_and_routing_tests
  )
