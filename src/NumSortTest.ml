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
      assert_bool "Routed.negation_elim called Prim.implies_cnj" (!impl_calls > impl_before));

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
      (* Active guard budget: compare Hybrid_num_sort.negation_elim against oracle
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
            SearchAdapters.Hybrid_num_sort.negation_elim q ~bvs:VarSet.empty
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

let tests =
  "NumSort" >::: (
    differential_core_tests @
    r3_min_int_tests @
    r6_integrality_tests @
    wrapper_and_routing_tests @
    c2_disjelim_and_neg_tests
  )
