(** Tests for the lattice sort ({!Invargent_search.LatticeSort}),
    shared quantifier scope ({!Invargent_search.QuantScope}), and shared
    equality orientation ({!LatticeLogic.collapse_atoms}) (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open OUnit
open Defs
open LatticeDefs
open Invargent_search

module N = LatticeSort.Make (struct let poset = LatticeDefs.current_lattice end)

let loc = dummy_loc
let v name = VNam (Lattice_sort, name)
let lv name = LVar (v name)
let c name = Const name
let join a b = Join (a, b)
let meet a b = Meet (a, b)
let leq a b = Leq (a, b, loc)
let eq a b = Eq (a, b, loc)

let at k = { dummy_loc with
             beg_pos = { Lexing.dummy_pos with pos_cnum = k };
             end_pos = { Lexing.dummy_pos with pos_cnum = k + 1 } }

let poset_exn chains =
  match build_poset chains with
  | Ok p -> p
  | Error msg -> assert_failure ("build_poset failed: " ^ msg)

let extend_exn prev chains =
  match extend_poset prev chains with
  | Ok p -> p
  | Error msg -> assert_failure ("extend_poset failed: " ^ msg)

let make_q ?(upward_of = fun _ _ -> false) ~cmp_v ~uni_v () =
  { cmp_v; uni_v; same_as = (fun _ _ -> ()); upward_of;
    b_renaming = (fun _ -> VarMap.empty) }

let pr_formula f = Format.asprintf "%a" LatticeDefs.pr_formula f
let pr_loc lc = Printf.sprintf "%d..%d" lc.beg_pos.pos_cnum lc.end_pos.pos_cnum

let describe_exn = function
  | Terms.Contradiction (s, m, _, lc) ->
    Printf.sprintf "Contradiction(%s, %s, %s)" (sort_str s) m (pr_loc lc)
  | Terms.NoAnswer (s, m, _, lc) ->
    Printf.sprintf "NoAnswer(%s, %s, %s)" (sort_str s) m (pr_loc lc)
  | Terms.Suspect (_, lc) -> Printf.sprintf "Suspect(%s)" (pr_loc lc)
  | exn -> raise exn

let pr_flags (f : solver_flags) =
  Printf.sprintf
    "{deadcode=%b; term_to=%b; term_fail=%b; num_to=%b; num_cand=%b; \
     num_fail=%b; order_to=%b; order_fail=%b; iter_to=%b; unfin_post=%b}"
    f.deadcode f.term_timeout f.term_fail f.num_timeout f.num_candidates
    f.num_fail f.order_timeout f.order_fail f.iter_timeout f.unfinished_postcond

let pr_ownership = function
  | QuantScope.Unchecked -> "Unchecked"
  | Permitted -> "Permitted"
  | Refused -> "Refused"

let posets = lazy [
  "empty", empty_poset;
  "single", poset_exn [["A"]];
  "chain", poset_exn [["Low"; "Mid"; "High"]];
  "antichain", poset_exn [["A"]; ["B"]; ["C"]];
  "diamond", poset_exn [["Lo"; "A"; "Hi"]; ["Lo"; "B"; "Hi"]];
  "relay", poset_exn [["Dev"; "Lead"]; ["Dev"; "Sre"]; ["Ops"; "Lead"]; ["Ops"; "Sre"]];
]

let vars = [v "e1"; v "e2"; v "e3"]

let rank x =
  let rec go i = function [] -> 99 | y :: ys -> if x = y then i else go (i + 1) ys in
  go 0 vars

let strict_cmp a b =
  let ra = rank a and rb = rank b in
  if ra < rb then Left_of else if ra > rb then Right_of
  else Same_quant

let pick rng l = List.nth l (Random.State.int rng (List.length l))

let rec gen_term rng base depth =
  if depth <= 0 || Random.State.int rng 2 = 0 then pick rng base
  else
    let a = gen_term rng base (depth - 1) and b = gen_term rng base (depth - 1) in
    if Random.State.bool rng then join a b else meet a b

let gen_atom rng base ~depth k =
  let u = gen_term rng base depth and w = gen_term rng base depth in
  if Random.State.int rng 5 = 0 then Eq (u, w, at k) else Leq (u, w, at k)

let gen_formula rng base ~counter ~depth ~max_len =
  List.init (Random.State.int rng (max_len + 1)) (fun _ ->
      incr counter; gen_atom rng base ~depth (10 * !counter))

(* Reuse the brute-force T_DL(P) SAT and entailment oracles from LatticeLogicTest. *)
let brute_force_sat = LatticeLogicTest.brute_force_sat
let brute_force_implies = LatticeLogicTest.brute_force_implies

let call ?(dissociate = false) ?(upward_of = fun _ _ -> false) bvs : Sort.abd_call = {
  bvs; rigid_params = VarSet.empty; xbvs = []; orig_ren = Hashtbl.create 1; b_of_v = Fun.id; upward_of;
  nonparam_vars = VarSet.empty; allow_fractional = (fun _ -> false); round = 2;
  trace_site = "test"; recover_caller = false; dissociate; neg_before_abd = true;
  any_negatives = false;
}

let run_native q c brs =
  match N.abd ~settings:Settings.default q c ~discard:[] ~negatives:[] brs with
  | Ok ((_, ans), flags) ->
    assert_equal ~printer:pr_flags empty_solver_flags flags;
    ans
  | Error (exn, _) -> assert_failure ("native abd failed: " ^ describe_exn exn)

let make_local_q outer locals =
  let is_local x = List.mem x locals in
  make_q
    ~uni_v:(fun x -> x = outer)
    ~upward_of:(fun a b -> a = outer && is_local b)
    ~cmp_v:(fun a b ->
        if a = b then Same_quant
        else if a = outer && is_local b then Left_of
        else if is_local a && b = outer then Right_of
        else Same_quant) ()

let check_atomic_guard ?(chains = [["A"]; ["B"]]) ?(prior = []) prem concl expected =
  let poset = poset_exn chains in
  let e20 = VId (Lattice_sort, 20) in
  let q = make_local_q e20 [v "f"; v "h"] and bvs = VarSet.singleton e20 in
  LatticeDefs.with_lattice poset (fun () ->
      let ans = run_native q (call ~upward_of:q.upward_of bvs)
          [(true, [], [], prior); (true, [], prem, concl)] in
      let st = LatticeLogic.satisfiable_exn poset (ans @ prem) in
      assert_bool ("answer must solve " ^ pr_formula concl ^ ", got " ^ pr_formula ans)
        (LatticeLogic.implies_cnj poset st concl);
      let _, more = N.abductive_holds q ~bvs N.empty_state ans in
      assert_bool
        (Printf.sprintf "answer %s projects to [%s], expected [%s]"
           (pr_formula ans) (pr_formula more) (pr_formula expected))
        (LatticeLogic.equiv_formula poset more expected))

let tie_q tie ~unis ~bridge =
  make_q ~uni_v:(fun x -> List.mem x unis)
    ~cmp_v:(fun a b ->
        if a = b then Same_quant
        else if a = bridge then Right_of
        else if b = bridge then Left_of
        else tie) ()

let name_orders = ["owned first", ("e_a", "e_b"); "owned last", ("e_b", "e_a")]

let tie_case tie f =
  List.iter (fun (order, (owned, foreign)) ->
      let owned = v owned and foreign = v foreign and bridge = v "e_z" in
      let q = tie_q tie ~unis:[owned; foreign] ~bridge in
      let lower = Leq (LVar foreign, LVar bridge, at 10)
      and upper = Leq (LVar bridge, LVar owned, at 20) in
      f ~order ~q ~owned ~foreign ~bridge ~lower ~upper)
    name_orders

let ties = ["Same_quant", Same_quant; "Same_params", Same_params]

let installed_lattice () =
  match List.find_opt (fun (Sort.Sort (module S)) -> S.sort = Lattice_sort)
          SearchWiring.native_sorts with
  | Some s -> s
  | None -> assert_failure "no lattice sort installed in SearchWiring.native_sorts"

let tests = "LatticeSort" >::: [

  "lattice sort SAT and implication match brute-force T_DL(P) oracle on generated inputs" >:: (fun () ->
      let rng = Random.State.make [| 349; 2026; 1211 |] in
      List.iter (fun (name, poset) ->
          LatticeDefs.with_lattice poset (fun () ->
              let consts = Bot :: Top :: List.map c (poset_elements poset) in
              let base = List.map (fun x -> LVar x) vars @ consts in
              let counter = ref 0 in
              for _ = 1 to 25 do
                let cnj = gen_formula rng base ~counter ~depth:2 ~max_len:4 in
                let ctx what = Printf.sprintf "%s on %s: %s" what name (pr_formula cnj) in
                let sat_n = N.satisfiable cnj in
                assert_equal ~msg:(ctx "satisfiable vs brute force") (brute_force_sat poset cnj)
                  (Aux.is_right sat_n);
                (match sat_n with
                 | Aux.Right st_n ->
                   List.iter (fun a ->
                       assert_equal ~msg:(ctx ("implies vs brute force " ^ pr_formula [a]))
                         (brute_force_implies poset cnj a) (N.implies_cnj st_n [a]))
                     (gen_formula rng base ~counter ~depth:2 ~max_len:3)
                 | Aux.Left _ -> ())
              done))
        (Lazy.force posets));

  "native lattice sort handles open-world semantics, projection, orientation, and dead branches" >:: (fun () ->
      (* Open-world negative facts and Relay satisfiability. *)
      let p_single = poset_exn [["A"]] in
      LatticeDefs.with_lattice p_single (fun () ->
          assert_bool "Top <= A sat under lattice A" (Aux.is_right (N.satisfiable [leq Top (c "A")]));
          assert_bool "Top <= A not entailed from empty" (not (N.implies_cnj N.empty_state [leq Top (c "A")]));
          assert_bool "A <= Bot unsat" (not (Aux.is_right (N.satisfiable [leq (c "A") Bot]))));
      let p_ab = poset_exn [["A"]; ["B"]; ["C"]] in
      LatticeDefs.with_lattice p_ab (fun () ->
          assert_bool "A <= B join C unsat"
            (not (Aux.is_right (N.satisfiable [leq (c "A") (join (c "B") (c "C"))])));
          assert_bool "A meet B <= Bot sat"
            (Aux.is_right (N.satisfiable [leq (meet (c "A") (c "B")) Bot])));
      let p_sub = extend_exn p_ab [["Sub"; "A"]; ["Sub"; "B"]] in
      LatticeDefs.with_lattice p_sub (fun () ->
          assert_bool "A meet B <= Bot unsat after Sub <= A, B"
            (not (Aux.is_right (N.satisfiable [leq (meet (c "A") (c "B")) Bot]))));
      let relay = poset_exn [["Dev"; "Lead"]; ["Dev"; "Sre"]; ["Ops"; "Lead"]; ["Ops"; "Sre"]] in
      LatticeDefs.with_lattice relay (fun () ->
          assert_bool "Relay premise sat in distributive lattice"
            (Aux.is_right (N.satisfiable [
                 leq (c "Dev") (lv "e"); leq (c "Ops") (lv "e");
                 leq (lv "e") (c "Lead"); leq (lv "e") (c "Sre")])));

      (* Exact projection vs consequence extraction on complement. *)
      let comp = [leq (meet (lv "e") (lv "h")) Bot; leq Top (join (lv "e") (lv "h"))] in
      let surv, proj = LatticeLogic.project_exists p_ab ~vars:(VarSet.singleton (v "h")) comp in
      assert_equal ~msg:"complement variable h survives exact projection" [v "h"] surv;
      assert_bool "projected complement keeps h" (VarSet.mem (v "h") (fvs_formula proj));
      let cons = LatticeLogic.project_consequences p_ab ~vars:(VarSet.singleton (v "h")) comp in
      assert_bool "consequence extraction eliminates h" (not (VarSet.mem (v "h") (fvs_formula cons)));

      (* Pin shared [LatticeLogic.collapse_atoms] equality orientation under
         constants, [bvs], [uni_v], [cmp_v], and compound terms. *)
      let e_bvs = v "e_z" and e_uni = v "e_a" and e_ex = v "e_0"
      and e_left = v "e_y" and e_right = v "e_b" in
      let q_ori = make_q
          ~uni_v:(fun x -> x = e_bvs || x = e_uni || x = e_left || x = e_right)
          ~cmp_v:(fun a b ->
              if a = b then Same_quant
              else if a = e_left && b = e_right then Left_of
              else if a = e_right && b = e_left then Right_of
              else if a = e_ex && b = e_uni then Left_of
              else if a = e_uni && b = e_ex then Right_of
              else if a = e_uni && b = e_bvs then Left_of
              else if a = e_bvs && b = e_uni then Right_of
              else Same_quant) () in
      let orient ?bvs a =
        LatticeLogic.collapse_atoms ?bvs ~q:q_ori p_single [a] in
      assert_equal ~msg:"constant prints left of bvs var" ~printer:pr_formula
        [eq (c "A") (LVar e_bvs)]
        (orient ~bvs:(VarSet.singleton e_bvs) (eq (LVar e_bvs) (c "A")));
      assert_equal ~msg:"bvs var prints left of non-bvs universal" ~printer:pr_formula
        [eq (LVar e_bvs) (LVar e_uni)]
        (orient ~bvs:(VarSet.singleton e_bvs) (eq (LVar e_uni) (LVar e_bvs)));
      assert_equal ~msg:"universal prints left of existential" ~printer:pr_formula
        [eq (LVar e_uni) (LVar e_ex)]
        (orient (eq (LVar e_ex) (LVar e_uni)));
      assert_equal ~msg:"Left_of prints left of Right_of at same rank" ~printer:pr_formula
        [eq (LVar e_left) (LVar e_right)]
        (orient (eq (LVar e_right) (LVar e_left)));
      let e_tie_a = v "e_ta" and e_tie_b = v "e_tb" in
      assert_equal ~msg:"Same_quant tie breaks by variable name" ~printer:pr_formula
        [eq (LVar e_tie_a) (LVar e_tie_b)]
        (orient (eq (LVar e_tie_b) (LVar e_tie_a)));

      (* separate_subst ~apply:false preserves compound equalities. *)
      LatticeDefs.with_lattice empty_poset (fun () ->
          let e = v "e" and f = v "f" and g = v "g" and h = v "h" in
          let q = make_q ~cmp_v:strict_cmp ~uni_v:(fun _ -> false) () in
          let cnj = [eq (LVar e) (LVar f); eq (LVar f) (join (LVar g) (LVar h))] in
          let sb_n, rem_n = N.separate_subst q ~apply:false cnj in
          let sb_eqs = LatticeLogic.sort_of_subst sb_n in
          assert_bool "separate_subst preserves equivalence with original"
            (LatticeLogic.equiv_formula empty_poset (sb_eqs @ rem_n) cnj));

      (* disjelim join/meet bounds, dead middle branch preserving indices,
         and live branch with empty projection. *)
      let p_rwe = poset_exn [["Read"]; ["Write"]; ["Exn"]] in
      LatticeDefs.with_lattice p_rwe (fun () ->
          let e = v "e" and f = v "f" in
          let q = make_q ~uni_v:(fun x -> x = e)
              ~cmp_v:(fun a b -> if a = b then Same_quant else if a = e then Left_of else Right_of) () in
          let bvs = VarSet.singleton e in
          let run_dis brs =
            match N.disjelim q ~target_vs:bvs ~preserve:bvs ~bvs:VarSet.empty
                    ~param_bvs:VarSet.empty ~guess:false ~initstep:false brs with
            | Ok (_, _, ans_n, reg_n) -> ans_n, reg_n
            | Error (exn, _) -> assert_failure ("disjelim unexpectedly failed: " ^ describe_exn exn) in
          let ans_u, _ = run_dis [([], [leq (LVar e) (c "Read")]); ([], [leq (LVar e) (c "Write")])] in
          let st_u = LatticeLogic.satisfiable_exn p_rwe ans_u in
          assert_bool "join upper bound"
            (LatticeLogic.implies_atom p_rwe st_u (leq (LVar e) (join (c "Read") (c "Write"))));
          let ans_l, _ = run_dis [([], [leq (c "Read") (LVar e)]); ([], [leq (c "Write") (LVar e)])] in
          let st_l = LatticeLogic.satisfiable_exn p_rwe ans_l in
          assert_bool "meet lower bound"
            (LatticeLogic.implies_atom p_rwe st_l (leq (meet (c "Read") (c "Write")) (LVar e)));
          let _, regs_dead = run_dis [
              ([], [leq (LVar e) (c "Read")]);
              ([leq Top Bot], [leq (LVar e) (c "Write")]);
              ([], [leq (LVar f) (c "Exn")]);
            ] in
          assert_equal ~msg:"dead middle branch preserves region indices 0 and 2"
            [0; 2] (List.map fst regs_dead);
          assert_equal ~msg:"live branch 2 has empty projection onto {e}"
            [] (List.assoc 2 regs_dead));

      (* negation_elim: maximal exclusion (Net <= e) and Stage 2 joint exclusion (e meet f = Bot). *)
      let p_io = poset_exn [["IO"]; ["Exn"]; ["Net"]] in
      LatticeDefs.with_lattice p_io (fun () ->
          let e = v "e" and f = v "f" in
          let q = make_q ~uni_v:(fun x -> x = e || x = f)
              ~cmp_v:(fun a b -> if a = b then Same_quant else if a = e then Left_of else Right_of) () in
          let neg_n = N.negation_elim q ~bvs:(VarSet.singleton e)
              ~upward_of:(fun _ _ -> true) ~verif_cns:[N.empty_state]
              [([leq (c "Net") (LVar e)], loc)] in
          let st_neg = LatticeLogic.satisfiable_exn p_io neg_n in
          assert_bool "implies e <= IO join Exn"
            (LatticeLogic.implies_atom p_io st_neg (leq (LVar e) (join (c "IO") (c "Exn"))));
          (* Widening keeps common bound and joined upper bound. *)
          let c1 = [leq (c "IO") (LVar e); leq (LVar e) (join (c "IO") (c "Exn"))] in
          let c2 = [leq (c "IO") (LVar e); leq (LVar e) (join (c "IO") (c "Net"))] in
          let w_n = N.converge q ~initstep:false c1 c2 in
          let st_w = LatticeLogic.satisfiable_exn p_io w_n in
          assert_bool "joined upper bound kept"
            (LatticeLogic.implies_atom p_io st_w
               (leq (LVar e) (join (join (c "IO") (c "Exn")) (c "Net")))));
      LatticeDefs.with_lattice p_single (fun () ->
          let e = v "e" and f = v "f" in
          let q = make_q ~uni_v:(fun _ -> false)
              ~cmp_v:(fun a b -> if a = b then Same_quant else if a = e then Left_of else Right_of) () in
          let verif_f = [eq (LVar e) (c "A"); eq (LVar f) (c "A")] in
          let vst_n = match N.satisfiable verif_f with Aux.Right s -> s | Aux.Left e -> raise e in
          let guard = [eq (meet (LVar e) (LVar f)) Bot] in
          let excl_n = N.negation_elim q ~bvs:(VarSet.of_list [e; f])
              ~upward_of:(fun _ _ -> true) ~verif_cns:[vst_n] [(guard, loc)] in
          assert_bool "joint exclusion equivalent to A <= e /\\ A <= f"
            (LatticeLogic.equiv_formula p_single excl_n
               [leq (c "A") (LVar e); leq (c "A") (LVar f)]));

      (* abd: equality-preserving rewrite and parameter vs nonparam_vars preference. *)
      let p2 = poset_exn [["A"]; ["B"]] in
      LatticeDefs.with_lattice p2 (fun () ->
          let e1 = v "e1" and e2 = v "e2" and e2_loc = v "e2_loc" and f_np = v "f_np" in
          let order = [e1; e2; f_np; e2_loc] in
          let rk x =
            let rec go i = function [] -> 99 | y :: ys -> if x = y then i else go (i + 1) ys in
            go 0 order in
          let q = make_q ~uni_v:(fun x -> x = e1 || x = e2 || x = f_np)
              ~upward_of:(fun _ _ -> true)
              ~cmp_v:(fun a b ->
                  let ra = rk a and rb = rk b in
                  if ra < rb then Left_of else if ra > rb then Right_of else Same_quant) () in
          let bvs = VarSet.of_list [e1; e2; f_np] in
          let check_abd nonparam brs =
            let c = { (call ~upward_of:q.upward_of bvs) with nonparam_vars = nonparam } in
            match N.abd ~settings:Settings.default q c ~discard:[] ~negatives:[] brs with
            | Ok ((_, fn), fln) ->
              assert_equal ~printer:pr_flags empty_solver_flags fln;
              fn
            | Error (exn, _) -> assert_failure ("expected abd to succeed: " ^ describe_exn exn) in
          let ans_rot = check_abd VarSet.empty
              [(true, [], [leq (c "A") (LVar e1); eq (LVar e2_loc) (LVar e2)],
                [leq (c "A") (LVar e2_loc)])] in
          assert_bool "abduced A <= e2" (List.exists (eq_atom (leq (c "A") (LVar e2))) ans_rot);
          let ans_np = check_abd (VarSet.singleton f_np)
              [(true, [], [eq (LVar e2_loc) (LVar f_np); eq (LVar e2_loc) (LVar e2)],
                [leq (c "A") (LVar e2_loc)])] in
          assert_bool "abduced parameter bound A <= e2"
            (List.exists (eq_atom (leq (c "A") (LVar e2))) ans_np);
          assert_bool "avoided nonparam bound A <= f_np"
            (not (List.exists (eq_atom (leq (c "A") (LVar f_np))) ans_np))));

  "#385: every maximal universal decides, in either name order" >:: (fun () ->
      (* Direct [QuantScope.ownership] tests for [Unchecked], [Permitted], [Refused]. *)
      let ex = v "e_ex" and u1 = v "e_u1" and u2 = v "e_u2" in
      let q_ex = make_q ~uni_v:(fun x -> x = u1 || x = u2)
          ~cmp_v:(fun a b ->
              if a = b then Same_quant
              else if a = ex then Right_of
              else if b = ex then Left_of
              else Same_quant) () in
      assert_equal ~msg:"existential alone is Unchecked" ~printer:pr_ownership
        QuantScope.Unchecked (QuantScope.ownership q_ex ~permitted:VarSet.empty (VarSet.singleton ex));
      assert_equal ~msg:"universal shielded by later existential is Unchecked" ~printer:pr_ownership
        QuantScope.Unchecked (QuantScope.ownership q_ex ~permitted:VarSet.empty (VarSet.of_list [u1; ex]));
      assert_equal ~msg:"tied universals with one foreign is Refused" ~printer:pr_ownership
        QuantScope.Refused (QuantScope.ownership q_ex ~permitted:(VarSet.singleton u1) (VarSet.of_list [u1; u2]));
      assert_equal ~msg:"tied universals with both permitted is Permitted" ~printer:pr_ownership
        QuantScope.Permitted (QuantScope.ownership q_ex ~permitted:(VarSet.of_list [u1; u2]) (VarSet.of_list [u1; u2]));

      LatticeDefs.with_lattice (poset_exn [["A"]]) (fun () ->
          let ex_early = v "e_early" and u = v "e_u" and ex_late = v "e_late" in
          let q_early = make_q ~uni_v:(fun x -> x = u)
              ~cmp_v:(fun a b ->
                  let rk = function
                    | x when x = ex_early -> 0
                    | x when x = u -> 1
                    | _ -> 2 in
                  let ra = rk a and rb = rk b in
                  if ra < rb then Left_of else if ra > rb then Right_of else Same_quant) () in
          let early_atom = Leq (LVar ex_early, c "A", at 1) in
          let late_atom = Leq (LVar u, LVar ex_late, at 2) in
          let st, more = N.abductive_holds q_early ~bvs:(VarSet.singleton u) N.empty_state
              [early_atom; late_atom] in
          assert_equal ~msg:"Unchecked earlier existential atom is not collected"
            ~printer:pr_formula [] more;
          assert_bool "Unchecked earlier existential atom stays in the state"
            (N.implies_cnj st [early_atom]));

      LatticeDefs.with_lattice empty_poset (fun () ->
          let refused f = match f () with
            | _ -> false
            | exception Terms.Contradiction (Lattice_sort, "Lattice quantifier violation", _, _) -> true in
          List.iter (fun (tie_name, tie) ->
              tie_case tie (fun ~order ~q ~owned ~foreign ~bridge:_ ~lower ~upper ->
                  let ctx what = Printf.sprintf "%s, %s, %s" tie_name order what in
                  let only_owned = VarSet.singleton owned
                  and both = VarSet.of_list [owned; foreign] in
                  assert_bool (ctx "candidate refused with only owned allowed")
                    (N.validate_candidate q ~bvs:only_owned [lower; upper] = None);
                  assert_bool (ctx "candidate accepted with both allowed")
                    (N.validate_candidate q ~bvs:both [lower; upper] <> None);
                  assert_bool (ctx "lower edge alone is legal")
                    (N.validate_candidate q ~bvs:only_owned [lower] <> None);
                  assert_bool (ctx "upper edge alone is legal")
                    (N.validate_candidate q ~bvs:only_owned [upper] <> None);
                  assert_bool (ctx "holds refuses with only owned allowed")
                    (refused (fun () -> N.holds q only_owned N.empty_state [lower; upper]));
                  assert_bool (ctx "holds accepts with both allowed")
                    (not (refused (fun () -> N.holds q both N.empty_state [lower; upper])));
                  assert_bool (ctx "abductive_holds refuses with only owned allowed")
                    (refused (fun () -> N.abductive_holds q ~bvs:only_owned N.empty_state [lower; upper]));
                  let _, more = N.abductive_holds q ~bvs:both N.empty_state [lower; upper] in
                  assert_equal ~msg:(ctx "abductive_holds collects derived edge once")
                    ~printer:pr_formula [Leq (LVar foreign, LVar owned, loc_union (at 10) (at 20))] more;
                  let st, more = N.abductive_holds q ~bvs:VarSet.empty N.empty_state [lower] in
                  assert_equal ~msg:(ctx "lower alone collects nothing") ~printer:pr_formula [] more;
                  assert_bool (ctx "lower alone stays in state") (N.implies_cnj st [lower]));

              let owned = v "e_a" and foreign = v "e_b" and other = v "e_c" and bridge = v "e_z" in
              let q3 = tie_q tie ~unis:[owned; foreign; other] ~bridge in
              let c_lower = Leq (LVar foreign, LVar bridge, at 30)
              and c_upper = Leq (LVar bridge, join (LVar owned) (LVar other), at 40) in
              let no_foreign = VarSet.of_list [owned; other]
              and no_other = VarSet.of_list [owned; foreign]
              and all_three = VarSet.of_list [owned; foreign; other] in
              let ctx3 what = Printf.sprintf "%s, 3-var join, %s" tie_name what in
              assert_bool (ctx3 "validate refuses when foreign alone is missing")
                (N.validate_candidate q3 ~bvs:no_foreign [c_lower; c_upper] = None);
              assert_bool (ctx3 "validate refuses when other alone is missing")
                (N.validate_candidate q3 ~bvs:no_other [c_lower; c_upper] = None);
              assert_bool (ctx3 "validate accepts when all three are permitted")
                (N.validate_candidate q3 ~bvs:all_three [c_lower; c_upper] <> None);
              assert_bool (ctx3 "holds refuses when foreign alone is missing")
                (refused (fun () -> N.holds q3 no_foreign N.empty_state [c_lower; c_upper]));
              assert_bool (ctx3 "holds refuses when other alone is missing")
                (refused (fun () -> N.holds q3 no_other N.empty_state [c_lower; c_upper]));
              assert_bool (ctx3 "holds accepts when all three are permitted")
                (not (refused (fun () -> N.holds q3 all_three N.empty_state [c_lower; c_upper])));
              assert_bool (ctx3 "abductive_holds refuses when foreign alone is missing")
                (refused (fun () -> N.abductive_holds q3 ~bvs:no_foreign N.empty_state [c_lower; c_upper]));
              assert_bool (ctx3 "abductive_holds refuses when other alone is missing")
                (refused (fun () -> N.abductive_holds q3 ~bvs:no_other N.empty_state [c_lower; c_upper]));
              let _, more3 = N.abductive_holds q3 ~bvs:all_three N.empty_state [c_lower; c_upper] in
              assert_equal ~msg:(ctx3 "abductive_holds collects compound derived bound")
                ~printer:pr_formula
                [Leq (LVar foreign, join (LVar owned) (LVar other), loc_union (at 30) (at 40))]
                more3)
            ties));

  "the installed lattice sort reports its stop and keeps diagnostics clean" >:: (fun () ->
      let p = poset_exn [["A"]; ["B"]] in
      LatticeDefs.with_lattice p (fun () ->
          let e = v "e" in
          let q = make_q ~uni_v:(fun _ -> false) ~upward_of:(fun _ _ -> true)
              ~cmp_v:(fun _ _ -> Same_quant) () in
          let bvs = VarSet.singleton e in
          let Sort.Sort (module S) = installed_lattice () in
          let solvable_br =
            [(true, [], S.sort_formula (N.formula_of_sort []),
              S.sort_formula (N.formula_of_sort [leq (c "A") (LVar e)]))] in
          let unsolvable_br =
            [(true, [], S.sort_formula (N.formula_of_sort []),
              S.sort_formula (N.formula_of_sort [leq (c "A") (c "B")]))] in
          let empty_br = [(true, [], S.sort_formula [], S.sort_formula [])] in
          (match S.abd ~settings:Settings.default q (call ~upward_of:q.upward_of bvs)
                   ~discard:[] ~negatives:[] solvable_br with
           | Ok (_, flags) ->
             assert_equal ~msg:"solvable flags" ~printer:pr_flags empty_solver_flags flags
           | Error (exn, _) -> assert_failure (describe_exn exn));
          let stops = ref [] in
          let settings = { Settings.default with on_joint_stop = (fun s -> stops := s :: !stops) } in
          (match S.abd ~settings q (call ~upward_of:q.upward_of bvs)
                   ~discard:[] ~negatives:[] unsolvable_br with
           | Error (Terms.NoAnswer (Lattice_sort, "lattice abduction failed", None, _), flags) ->
             assert_equal ~msg:"refusal flags" ~printer:pr_flags empty_solver_flags flags
           | Error (exn, _) -> assert_failure ("unexpected refusal: " ^ describe_exn exn)
           | Ok _ -> assert_failure "expected lattice abduction refusal");
          (match !stops with
           | [s] ->
             assert_equal ~msg:"stop sort" Lattice_sort s.sort;
             assert_equal ~msg:"stop limit" ~printer:string_of_int max_int s.limit
           | l -> assert_failure (Printf.sprintf "expected one joint stop, got %d" (List.length l)));
          stops := [];
          List.iter (fun brs ->
              match S.abd ~settings q (call ~upward_of:q.upward_of bvs)
                      ~discard:[] ~negatives:[] brs with
              | Ok (_, flags) ->
                assert_equal ~printer:pr_flags empty_solver_flags flags
              | Error (exn, _) -> assert_failure (describe_exn exn))
            [empty_br; solvable_br];
          assert_equal ~msg:"no stop on empty or solvable follow-ups" 0 (List.length !stops)));

  "#595: atomic equality classes are independent of edge order" >:: (fun () ->
      let p = poset_exn [["A"]; ["B"]] in
      let collapse ?bvs ?guard f =
        LatticeLogic.collapse_atoms ?bvs ~canonical_eqs:true p ?guard f in
      let a = eq (c "A") (lv "e1") and b = eq (c "A") (lv "e2")
      and link = eq (lv "e1") (lv "e2") in
      List.iter (fun input ->
          assert_equal ~printer:pr_formula [a; b] (collapse input))
        [[a; b]; [b; link]; [link; a];
         [a; b; link]; [a; link; b]; [b; a; link]; [b; link; a];
         [link; a; b]; [link; b; a]];
      let bound = leq (lv "e3") (lv "e2") in
      let input = [link; b; bound] in
      let result = collapse ~guard:[a] input in
      assert_bool (pr_formula result) (LatticeLogic.equiv_formula p ~guard:[a] input result);
      assert_equal ~msg:"drop the guarded equation and keep the original bound"
        ~printer:pr_formula (List.sort compare [b; bound]) (List.sort compare result);
      let bvs = VarSet.singleton (v "e3") in
      assert_equal ~msg:"the preferred variable represents the whole class"
        ~printer:pr_formula [eq (lv "e3") (lv "e1"); eq (lv "e3") (lv "e2")]
        (collapse ~bvs [link; bound; leq (lv "e2") (lv "e3")]));

  "#595: atomic cycles and their chords give the same equations" >:: (fun () ->
      let p = poset_exn [["A"]; ["B"]] in
      let a = c "A" and x = lv "e1" and y = lv "e2" in
      let cycle = [leq a x; leq x y; leq y a] in
      List.iter (fun input ->
          assert_equal ~printer:pr_formula [eq a x; eq a y]
            (LatticeLogic.collapse_atoms ~canonical_eqs:true p input))
        [cycle; leq x a :: cycle; leq a y :: cycle; leq y x :: cycle]);

  "#595: extremum classes retain their one-way bounds" >:: (fun () ->
      let collapse = LatticeLogic.collapse_atoms ~canonical_eqs:true (poset_exn [["A"]]) in
      let x = lv "e1" and y = lv "e2" in
      List.iter (fun (extreme, expected) ->
          let triangle = [eq extreme x; eq extreme y; eq x y] in
          List.iter (fun input ->
              assert_equal ~printer:pr_formula expected (collapse input))
            [triangle; List.rev triangle; [eq x y; eq extreme y]])
        [Bot, [leq x Bot; leq y Bot]; Top, [leq Top x; leq Top y]];
      let ground = [leq Top (c "A")] in
      assert_equal ~printer:pr_formula ground (collapse ground));

  "#595: local filtering retains both links through the local variable" >:: (fun () ->
      let p = poset_exn [["A"]] in
      let q = make_q ~uni_v:(fun _ -> true) ~cmp_v:strict_cmp () in
      let localvs = VarSet.singleton (v "e2") in
      let input = [eq (lv "e2") (c "A"); eq (lv "e2") (lv "e1")] in
      LatticeDefs.with_lattice p (fun () ->
          let _, result = N.simplify q ~localvs VarSet.empty input in
          assert_bool (pr_formula result) (LatticeLogic.equiv_formula p input result)));

  "#595: incremental ownership sees the new link between permitted variables" >:: (fun () ->
      let q = make_q ~uni_v:(fun _ -> true) ~cmp_v:(fun _ _ -> Same_quant) () in
      let bvs = VarSet.of_list [v "e2"; v "e3"] in
      let added = [eq (lv "e2") (lv "e3")] in
      LatticeDefs.with_lattice empty_poset (fun () ->
          let state = match N.satisfiable [eq (lv "e1") (lv "e2")] with
            | Aux.Right st -> st | Aux.Left exn -> raise exn in
          let _, more = N.abductive_holds q ~bvs state added in
          assert_equal ~printer:pr_formula added more));

  "#595: simplifying a constant equality class is idempotent" >:: (fun () ->
      let module MS = Sorts.Make (SearchWiring.Native_sorts) in
      let q = make_q ~uni_v:(fun _ -> true) ~cmp_v:strict_cmp () in
      let simplify ans = snd (MS.simplify q ~bvs:VarSet.empty ans) in
      LatticeDefs.with_lattice (poset_exn [["A"]; ["B"]]) (fun () ->
          List.iter (fun constant ->
              let atoms = [eq constant (lv "e2"); eq constant (lv "e1")] in
              let vs, first = simplify ([], LatticeLogic.formula_of_sort atoms) in
              let _, second = simplify (VarSet.elements vs, first) in
              assert_bool ("successive preconditions differ for " ^ pr_formula atoms)
                (Terms.subformula first second && Terms.subformula second first))
            [c "A"; Bot; Top]));

  "#595: seeded collapse_atoms sweep preserves meaning under guards" >:: (fun () ->
      let rng = Random.State.make [| 595; 2026; 1214 |] in
      let q = make_q ~uni_v:(fun _ -> true) ~cmp_v:strict_cmp () in
      let saw_extrema = ref false and saw_compound = ref false in
      let rec term_has_ext = function
        | Bot | Top -> true
        | LVar _ | Const _ -> false
        | Join (a, b) | Meet (a, b) -> term_has_ext a || term_has_ext b in
      let is_compound = function Join _ | Meet _ -> true | _ -> false in
      let note_shapes atoms =
        List.iter (function
            | Leq (a, b, _) | Eq (a, b, _) ->
              if term_has_ext a || term_has_ext b then saw_extrema := true;
              if is_compound a || is_compound b then saw_compound := true)
          atoms in
      List.iter (fun (name, poset) ->
          let consts = Bot :: Top :: List.map c (poset_elements poset) in
          let base = List.map (fun x -> LVar x) vars @ consts in
          let counter = ref 0 in
          for _ = 1 to 25 do
            let input = gen_formula rng base ~counter ~depth:2 ~max_len:5 in
            let guard =
              if Random.State.bool rng then []
              else gen_formula rng base ~counter ~depth:2 ~max_len:3 in
            let bvs =
              List.fold_left (fun acc x ->
                  if Random.State.bool rng then VarSet.add x acc else acc)
                VarSet.empty vars in
            note_shapes input;
            let collapsed =
              LatticeLogic.collapse_atoms ~q ~bvs ~canonical_eqs:true
                ~guard poset input in
            let msg = Printf.sprintf "%s guard=[%s] input=[%s] -> [%s]"
                name (pr_formula guard) (pr_formula input) (pr_formula collapsed) in
            assert_bool ("collapse_atoms changed meaning: " ^ msg)
              (LatticeLogic.equiv_formula poset ~guard input collapsed);
            let again =
              LatticeLogic.collapse_atoms ~q ~bvs ~canonical_eqs:true
                ~guard poset collapsed in
            assert_bool ("second collapse_atoms changed meaning: " ^ msg)
              (LatticeLogic.equiv_formula poset ~guard collapsed again)
          done)
        (Lazy.force posets);
      assert_bool "seeded sweep must exercise Bot/Top extrema" !saw_extrema;
      assert_bool "seeded sweep must exercise compound join/meet bounds" !saw_compound);

  "installed finite_equiv tracks the active lattice poset dynamically" >:: (fun () ->
      let module MS = Sorts.Make (SearchWiring.Native_sorts) in
      let e = v "e" in
      let leq_a = Terms.A (Terms.Lattice_atom (leq (LVar e) (c "A"))) in
      let leq_b = Terms.A (Terms.Lattice_atom (leq (LVar e) (c "B"))) in
      let p_chain = poset_exn [["A"; "B"]] in
      let p_incomp = poset_exn [["A"]; ["B"]] in
      LatticeDefs.with_lattice p_chain (fun () ->
          assert_bool "under A <= B, [e <= A] and [e <= A; e <= B] are equivalent"
            (not (MS.has_new_finite_discard ~sort:Lattice_sort
                    ~prev:[[leq_a]] ~next:[[leq_a; leq_b]])));
      LatticeDefs.with_lattice p_incomp (fun () ->
          assert_bool "under incomparable A, B, [e <= A; e <= B] is a fresh discard"
            (MS.has_new_finite_discard ~sort:Lattice_sort
               ~prev:[[leq_a]] ~next:[[leq_a; leq_b]])));

  "incremental holds and abductive_holds use the active lattice after declaration extension" >:: (fun () ->
      let e = v "e" in
      let q = make_q ~uni_v:(fun _ -> false) ~cmp_v:(fun _ _ -> Same_quant) () in
      let st_n = LatticeDefs.with_lattice empty_poset (fun () ->
          N.holds q VarSet.empty N.empty_state [leq (LVar e) Bot]) in
      let p_ext = poset_exn [["A"]] in
      LatticeDefs.with_lattice p_ext (fun () ->
          let is_contra f = match f () with
            | _ -> false
            | exception Terms.Contradiction (Lattice_sort, _, _, _) -> true in
          assert_bool "native holds rejects A <= e <= Bot under extended lattice A"
            (is_contra (fun () -> N.holds q VarSet.empty st_n [leq (c "A") (LVar e)]));
          assert_bool "native abductive_holds rejects A <= e <= Bot under extended lattice A"
            (is_contra (fun () -> N.abductive_holds q ~bvs:VarSet.empty st_n [leq (c "A") (LVar e)])));
      let q_uni = make_q ~uni_v:(fun x -> x = e) ~cmp_v:(fun _ _ -> Same_quant) () in
      let p_a = poset_exn [["A"]] in
      let p_ab = extend_exn p_a [["A"; "B"]] in
      let st_upper_n = LatticeDefs.with_lattice p_a (fun () ->
          N.holds q_uni (VarSet.singleton e) N.empty_state [leq (LVar e) (c "A")]) in
      let red_upper = [leq (LVar e) (c "B"); leq (meet (LVar e) (c "B")) (c "A")] in
      LatticeDefs.with_lattice p_ab (fun () ->
          ignore (N.holds q_uni VarSet.empty st_upper_n red_upper);
          let _, m_n = N.abductive_holds q_uni ~bvs:VarSet.empty st_upper_n red_upper in
          assert_equal ~msg:"upper redundant bound collects nothing" ~printer:pr_formula [] m_n);
      let p_ba = extend_exn p_a [["B"; "A"]] in
      let st_lower_n = LatticeDefs.with_lattice p_a (fun () ->
          N.holds q_uni (VarSet.singleton e) N.empty_state [leq (c "A") (LVar e)]) in
      let red_lower = [leq (c "B") (LVar e); leq (c "A") (join (LVar e) (c "B"))] in
      LatticeDefs.with_lattice p_ba (fun () ->
          ignore (N.holds q_uni VarSet.empty st_lower_n red_lower);
          let _, m_n = N.abductive_holds q_uni ~bvs:VarSet.empty st_lower_n red_lower in
          assert_equal ~msg:"lower redundant bound collects nothing" ~printer:pr_formula [] m_n));

  "#541: native abduction preserves pure-bound local existential joins and meets" >:: (fun () ->
      let p_ab = poset_exn [["A"; "Top"]; ["B"; "Top"]] in
      let p_abc = poset_exn [["A"; "C"]; ["B"; "C"]] in
      let e = v "e" and f = v "f" and p = v "e_p" and qv = v "e_q" and u_for = v "e_u" in
      let q_ef = make_q
          ~uni_v:(fun x -> x = e)
          ~upward_of:(fun a b -> a = e && b = f)
          ~cmp_v:(fun a b ->
              if a = b then Same_quant
              else if a = e && b = f then Left_of
              else if a = f && b = e then Right_of
              else Same_quant) () in
      let bvs_e = VarSet.singleton e in
      let call_e = call ~upward_of:q_ef.upward_of bvs_e in
      let check_entails poset prem concl ans =
        let st = LatticeLogic.satisfiable_exn poset (ans @ prem) in
        assert_bool
          (Printf.sprintf "ans (%s) @ prem must entail concl (%s)"
             (pr_formula ans) (pr_formula concl))
          (LatticeLogic.implies_cnj poset st concl) in
      LatticeDefs.with_lattice p_ab (fun () ->
          let caller_join = [eq (LVar e) (c "A"); eq (LVar f) (join (c "A") (c "B"))] in
          let prem1 = [leq (c "A") (LVar e); leq (LVar e) (LVar f)] in
          let concl1 = [leq (c "B") (LVar f)] in
          let ans1_n = run_native q_ef call_e [(true, [], prem1, concl1)] in
          check_entails p_ab prem1 concl1 ans1_n;
          assert_bool ("native answer must admit e = A, f = A join B; got: " ^ pr_formula ans1_n)
            (Aux.is_right (N.satisfiable (ans1_n @ caller_join)));
          let _, more1 = N.abductive_holds q_ef ~bvs:bvs_e N.empty_state ans1_n in
          assert_equal ~msg:"no consequence on e from B <= f" ~printer:pr_formula [] more1;

          let prem_j = [leq (c "A") (LVar e)] in
          let concl_j = [leq (LVar e) (LVar f); leq (c "B") (LVar f)] in
          let ans_j_n = run_native q_ef call_e [(true, [], prem_j, concl_j)] in
          check_entails p_ab prem_j concl_j ans_j_n;
          assert_bool ("joint native answer must admit e = A, f = A join B; got: " ^ pr_formula ans_j_n)
            (Aux.is_right (N.satisfiable (ans_j_n @ caller_join)));
          let _, more_j = N.abductive_holds q_ef ~bvs:bvs_e N.empty_state ans_j_n in
          assert_equal ~msg:"projecting f leaves no constraint on e" ~printer:pr_formula [] more_j;

          let concl_rev = [leq (c "B") (LVar f); leq (LVar e) (LVar f)] in
          let ans_rev_n = run_native q_ef call_e [(true, [], [], concl_rev)] in
          check_entails p_ab [] concl_rev ans_rev_n;
          assert_bool ("reversed native answer admits e = A, f = A join B; got: " ^ pr_formula ans_rev_n)
            (Aux.is_right (N.satisfiable (ans_rev_n @ caller_join)));

          let caller_meet = [eq (LVar e) (c "A"); eq (LVar f) (meet (c "A") (c "B"))] in
          let prem_m = [leq (LVar e) (c "A")] in
          let concl_m = [leq (LVar f) (LVar e); leq (LVar f) (c "B")] in
          let ans_m_n = run_native q_ef call_e [(true, [], prem_m, concl_m)] in
          check_entails p_ab prem_m concl_m ans_m_n;
          assert_bool ("meet native answer admits e = A, f = A meet B; got: " ^ pr_formula ans_m_n)
            (Aux.is_right (N.satisfiable (ans_m_n @ caller_meet)));

          let q_np = make_q ~uni_v:(fun x -> x = qv || x = p) ~upward_of:(fun _ _ -> true)
              ~cmp_v:(fun a b ->
                  if a = b then Same_quant
                  else if a = qv && b = p then Left_of
                  else if a = p && b = qv then Right_of
                  else Same_quant) () in
          let call_np = {
            (call ~upward_of:q_np.upward_of (VarSet.of_list [qv; p])) with
            nonparam_vars = VarSet.singleton p;
          } in
          let br_np = [(true, [], [leq (LVar qv) (LVar p)], [leq (c "B") (LVar p)])] in
          let ans_np_n = run_native q_np call_np br_np in
          assert_bool ("expected parameter bound B <= q; got: " ^ pr_formula ans_np_n)
            (List.exists (eq_atom (leq (c "B") (LVar qv))) ans_np_n);

          let e2 = v "e2" in
          let q_comp = make_q
              ~uni_v:(fun x -> x = e || x = e2)
              ~upward_of:(fun a b -> (a = e || a = e2) && b = f)
              ~cmp_v:(fun a b ->
                  if a = b then Same_quant
                  else if (a = e || a = e2) && b = f then Left_of
                  else if a = f && (b = e || b = e2) then Right_of
                  else Same_quant) () in
          let call_comp = call ~upward_of:q_comp.upward_of bvs_e in
          let comp_br = [(
            true, [],
            [leq (c "A") (LVar e); leq (LVar e) (LVar f);
             leq (meet (LVar e2) (LVar f)) Bot; leq Top (join (LVar e2) (LVar f))],
            [leq (c "B") (LVar f)]
          )] in
          let ans_comp_n = run_native q_comp call_comp comp_br in
          assert_bool ("complement mixed bounds must fall back to B <= e; got: " ^ pr_formula ans_comp_n)
            (List.exists (eq_atom (leq (c "B") (LVar e))) ans_comp_n);

          let q_unscoped = make_q
              ~uni_v:(fun x -> x = e || x = u_for)
              ~upward_of:(fun a b -> a = e && b = f)
              ~cmp_v:(fun a b ->
                  if a = b then Same_quant
                  else if (a = e || a = u_for) && b = f then Left_of
                  else if a = f && (b = e || b = u_for) then Right_of
                  else Same_quant) () in
          let call_unscoped = call ~upward_of:q_unscoped.upward_of bvs_e in
          let unscoped_br = [(
            true, [],
            [leq (c "A") (LVar e); leq (LVar e) (LVar f); leq (LVar u_for) (LVar f)],
            [leq (c "B") (LVar f)]
          )] in
          let ans_unsc_n = run_native q_unscoped call_unscoped unscoped_br in
          assert_bool ("out-of-scope universal must fall back to B <= e; got: " ^ pr_formula ans_unsc_n)
            (List.exists (eq_atom (leq (c "B") (LVar e))) ans_unsc_n);

          let q_for = make_q ~uni_v:(fun x -> x = e || x = u_for) ~upward_of:(fun _ _ -> true)
              ~cmp_v:(fun a b ->
                  if a = b then Same_quant
                  else if a = e && b = u_for then Left_of
                  else if a = u_for && b = e then Right_of
                  else Same_quant) () in
          let ans_for = run_native q_for (call ~upward_of:q_for.upward_of bvs_e)
              [(true, [], [leq (LVar e) (LVar u_for)], [leq (c "B") (LVar u_for)])] in
          assert_bool ("foreign universal still requires B <= e; got: " ^ pr_formula ans_for)
            (List.exists (eq_atom (leq (c "B") (LVar e))) ans_for));

      LatticeDefs.with_lattice p_abc (fun () ->
          let prem_c = [leq (c "A") (LVar e)] in
          let concl_c = [leq (LVar e) (LVar f); leq (c "B") (LVar f); leq (LVar f) (c "C")] in
          let ans_c = run_native q_ef call_e [(true, [], prem_c, concl_c)] in
          check_entails p_abc prem_c concl_c ans_c;
          assert_bool ("upper-bounded join admits e = A, f = A join B; got: " ^ pr_formula ans_c)
            (Aux.is_right (N.satisfiable (ans_c @ [eq (LVar e) (c "A"); eq (LVar f) (join (c "A") (c "B"))])));
          let _, more_c = N.abductive_holds q_ef ~bvs:bvs_e N.empty_state ans_c in
          assert_bool ("projecting f yields e <= C; got: " ^ pr_formula more_c)
            (LatticeLogic.equiv_formula p_abc more_c [leq (LVar e) (c "C")])));

  "#760: an upper premise on a local witness preserves the outer join guard" >:: (fun () ->
      let e = LVar (VId (Lattice_sort, 20)) and f = lv "f" and h = lv "h" in
      let upper = join (c "A") e and goal = leq (c "B") f in
      let guard = leq (c "B") upper in
      check_atomic_guard [leq f upper] [goal] [guard];
      check_atomic_guard [leq e f; leq f upper] [goal] [guard];
      check_atomic_guard [leq e f; leq h upper] [goal; leq f h] [guard];
      check_atomic_guard [leq e f; leq f upper; guard] [goal] [];
      check_atomic_guard [leq f upper; leq (c "B") h; leq h upper] [goal] [];
      check_atomic_guard ~prior:[leq (c "B") h] [leq f upper; leq h upper] [goal] [guard];
      check_atomic_guard ~chains:[["A"; "C"]; ["B"; "C"]]
        [leq e f; leq f (c "C")] [goal] []);

  "#760: a lower premise on a local witness preserves the outer meet guard" >:: (fun () ->
      let e = LVar (VId (Lattice_sort, 20)) and f = lv "f" and h = lv "h" in
      let lower = meet (c "A") e and goal = leq f (c "B") in
      let guard = leq lower (c "B") in
      check_atomic_guard [leq lower f] [goal] [guard];
      check_atomic_guard [leq f e; leq lower f] [goal] [guard];
      check_atomic_guard [leq f e; leq lower h] [goal; leq h f] [guard];
      check_atomic_guard [leq f e; leq lower f; guard] [goal] [];
      check_atomic_guard [leq lower f; leq lower h; leq h (c "B")] [goal] [];
      check_atomic_guard ~prior:[leq h (c "B")] [leq lower f; leq lower h] [goal] [guard];
      check_atomic_guard ~chains:[["C"; "A"]; ["C"; "B"]]
        [leq f e; leq (c "C") f] [goal] []);

  "#760: an inexpressible foreign guard reports the local goal" >:: (fun () ->
      let poset = poset_exn [["B"]] in
      let u = v "e_u" and f = v "f" in
      let q = make_local_q u [f] in
      let prem = [Leq (LVar f, LVar u, at 10)] in
      let goal = [Leq (c "B", LVar f, at 20)] in
      let brs = [true, [], prem, goal] in
      LatticeDefs.with_lattice poset (fun () ->
          let foreign = call ~upward_of:q.upward_of VarSet.empty in
          (match N.abd ~settings:Settings.default q foreign ~discard:[] ~negatives:[] brs with
           | Error (Terms.NoAnswer (Lattice_sort, "lattice abduction failed", None, lc), _) ->
             assert_equal ~printer:pr_loc (at 20) lc
           | Error (exn, _) -> assert_failure (describe_exn exn)
           | Ok ((_, ans), _) -> assert_failure ("lost the foreign guard in " ^ pr_formula ans));
          let bvs = VarSet.singleton u in
          let ans = run_native q (call ~upward_of:q.upward_of bvs) brs in
          let _, more = N.abductive_holds q ~bvs N.empty_state ans in
          assert_bool "the same guard is expressible when u is owned"
            (LatticeLogic.equiv_formula poset more [leq (c "B") (LVar u)])));

  "#657: compound local existentials" >::: (
      let p_ab = poset_exn [["A"; "Top"]; ["B"; "Top"]] in
      let e20 = VId (Lattice_sort, 20) in
      let bvs = VarSet.singleton e20 in
      let make_local_q = make_local_q e20 in
      let run_local q brs =
        run_native q (call ~upward_of:q.upward_of bvs) brs in
      let case name f = name >:: (fun () -> LatticeDefs.with_lattice p_ab f) in
      let f = v "f" and g = v "g" and h = v "h" and u_for = v "e_u" in
      let q_for = make_q
          ~uni_v:(fun x -> x = e20 || x = u_for)
          ~upward_of:(fun a b -> (a = e20 || a = u_for) && b = f)
          ~cmp_v:(fun a b ->
              if a = b then Same_quant
              else if (a = e20 || a = u_for) && b = f then Left_of
              else if a = f && (b = e20 || b = u_for) then Right_of
              else Same_quant) () in
      let q_nested_for = make_q
          ~uni_v:(fun x -> x = e20 || x = u_for)
          ~upward_of:(fun a b -> (a = e20 || a = u_for) && (b = f || b = g))
          ~cmp_v:(fun a b ->
              if a = b then Same_quant
              else if (a = e20 || a = u_for) && (b = f || b = g) then Left_of
              else if (a = f || a = g) && (b = e20 || b = u_for) then Right_of
              else Same_quant) () in
      let rank_gf x =
        if x = e20 then 0
        else if x = g then 1
        else if x = u_for then 2
        else if x = f then 3
        else 4 in
      let q_gf = make_q
          ~uni_v:(fun x -> x = e20 || x = u_for)
          ~upward_of:(fun a b -> rank_gf a < rank_gf b && (a = e20 || a = u_for))
          ~cmp_v:(fun a b ->
              let ra = rank_gf a and rb = rank_gf b in
              if ra < rb then Left_of else if ra > rb then Right_of else Same_quant) () in
      let q_f = make_local_q [f] in
      let q_fgh = make_local_q [f; g; h] in
      let q_fh = make_local_q [f; h] in
      [
        case "join with one upper bound in either orientation" (fun () ->
          List.iter (fun (n1, n2, rev_eq) ->
              let v1 = v n1 and v2 = v n2 in
              let q = make_local_q [v1; v2] in
              let join_eq =
                if rev_eq then eq (join (LVar v2) (LVar v1)) (LVar e20)
                else eq (LVar e20) (join (LVar v1) (LVar v2)) in
              let orig = [join_eq; leq (LVar v1) (c "A")] in
              let brs = [
                (true, [], [], [join_eq]);
                (true, [], [join_eq], [leq (LVar v1) (c "A")]);
              ] in
              let ans = run_local q brs in
              assert_bool
                (Printf.sprintf "join (%s,%s,rev=%b): answer must stay equivalent; got %s"
                   n1 n2 rev_eq (pr_formula ans))
                (LatticeLogic.equiv_formula p_ab ans orig);
              let sb, _ = N.separate_subst q ~bvs ~apply:false ans in
              assert_bool
                (Printf.sprintf "join (%s,%s): neither operand substituted" n1 n2)
                (not (VarMap.mem v1 sb) && not (VarMap.mem v2 sb));
              let _, more = N.abductive_holds q ~bvs N.empty_state ans in
              assert_equal ~msg:(Printf.sprintf "join (%s,%s): empty guard" n1 n2)
                ~printer:pr_formula [] more;
              let surv, proj =
                LatticeLogic.project_exists p_ab ~vars:(VarSet.of_list [v1; v2]) ans in
              assert_equal ~msg:"no surviving existential" [] surv;
              assert_equal ~msg:"empty projected guard" ~printer:pr_formula [] proj)
            [("e1", "g1", false); ("h1", "g1", false); ("e1", "g1", true); ("h1", "g1", true)]);

        case "meet with one lower bound" (fun () ->
          List.iter (fun (n1, n2) ->
              let v1 = v n1 and v2 = v n2 in
              let q = make_local_q [v1; v2] in
              let meet_eq = eq (LVar e20) (meet (LVar v1) (LVar v2)) in
              let orig = [meet_eq; leq (c "A") (LVar v1)] in
              let brs = [
                (true, [], [], [meet_eq]);
                (true, [], [meet_eq], [leq (c "A") (LVar v1)]);
              ] in
              let ans = run_local q brs in
              assert_bool
                (Printf.sprintf "meet (%s,%s): answer must stay equivalent; got %s"
                   n1 n2 (pr_formula ans))
                (LatticeLogic.equiv_formula p_ab ans orig);
              let sb, _ = N.separate_subst q ~bvs ~apply:false ans in
              assert_bool
                (Printf.sprintf "meet (%s,%s): neither operand substituted" n1 n2)
                (not (VarMap.mem v1 sb) && not (VarMap.mem v2 sb));
              let _, more = N.abductive_holds q ~bvs N.empty_state ans in
              assert_equal ~msg:(Printf.sprintf "meet (%s,%s): empty guard" n1 n2)
                ~printer:pr_formula [] more;
              let surv, proj =
                LatticeLogic.project_exists p_ab ~vars:(VarSet.of_list [v1; v2]) ans in
              assert_equal ~msg:"no surviving meet existential" [] surv;
              assert_equal ~msg:"empty projected meet guard" ~printer:pr_formula [] proj)
            [("e1", "g1"); ("h1", "g1")]);

        case "join with both operands bounded" (fun () ->
          List.iter (fun (n1, n2, rhs2, expected) ->
              let v1 = v n1 and v2 = v n2 in
              let q = make_local_q [v1; v2] in
              let join_eq = eq (LVar e20) (join (LVar v1) (LVar v2)) in
              let brs = [
                (true, [], [], [join_eq]);
                (true, [], [join_eq], [leq (LVar v1) (c "A"); leq (LVar v2) rhs2]);
              ] in
              let ans = run_local q brs in
              let _, more = N.abductive_holds q ~bvs N.empty_state ans in
              assert_bool
                (Printf.sprintf "both-bounded (%s,%s): expected %s, got %s"
                   n1 n2 (pr_formula expected) (pr_formula more))
                (LatticeLogic.equiv_formula p_ab more expected))
            [("e1", "g1", c "A", [leq (LVar e20) (c "A")]);
             ("h1", "g1", c "A", [leq (LVar e20) (c "A")]);
             ("e1", "g1", c "B", [leq (LVar e20) (join (c "A") (c "B"))]);
             ("h1", "g1", c "B", [leq (LVar e20) (join (c "A") (c "B"))])]);

        case "join with a constant preserves both bounds" (fun () ->
          let e1 = v "e1" in
          let q_c = make_local_q [e1] in
          let join_c = eq (LVar e20) (join (LVar e1) (c "A")) in
          let ans_c = run_local q_c [
              (true, [], [], [join_c]);
              (true, [], [join_c], [leq (LVar e1) (c "B")]);
            ] in
          let _, more_c = N.abductive_holds q_c ~bvs N.empty_state ans_c in
          assert_bool ("join-with-const: got " ^ pr_formula more_c)
            (LatticeLogic.equiv_formula p_ab more_c
               [leq (c "A") (LVar e20); leq (LVar e20) (join (c "A") (c "B"))]));

        case "nested constant bounds survive operand renaming" (fun () ->
          List.iter (fun (n1, n2) ->
              let v1 = v n1 and v2 = v n2 in
              let q = make_local_q [v1; v2] in
              let join_eq =
                eq (LVar e20) (join (meet (LVar v1) (c "B")) (meet (LVar v2) (c "B"))) in
              let ans_j = run_local q [
                  (true, [], [], [join_eq]);
                  (true, [], [join_eq], [leq (LVar v1) (c "A")]);
                ] in
              let _, more_j = N.abductive_holds q ~bvs N.empty_state ans_j in
              assert_bool
                (Printf.sprintf "nested-const join (%s,%s): expected e20 <= B, got %s"
                   n1 n2 (pr_formula more_j))
                (LatticeLogic.equiv_formula p_ab more_j [leq (LVar e20) (c "B")]);
              let meet_eq =
                eq (meet (join (LVar v1) (c "B")) (join (LVar v2) (c "B"))) (LVar e20) in
              let ans_m = run_local q [
                  (true, [], [], [meet_eq]);
                  (true, [], [meet_eq], [leq (c "A") (LVar v1)]);
                ] in
              let _, more_m = N.abductive_holds q ~bvs N.empty_state ans_m in
              assert_bool
                (Printf.sprintf "nested-const meet (%s,%s): expected B <= e20, got %s"
                   n1 n2 (pr_formula more_m))
                (LatticeLogic.equiv_formula p_ab more_m [leq (c "B") (LVar e20)]))
            [("e1", "g1"); ("h1", "g1")]);

        case "nested parameter bound survives operand renaming" (fun () ->
          let e21 = VId (Lattice_sort, 21) in
          let bvs_pair = VarSet.of_list [e20; e21] in
          List.iter (fun (n1, n2) ->
              let v1 = v n1 and v2 = v n2 in
              let is_local x = x = v1 || x = v2 in
              let q = make_q
                  ~uni_v:(fun x -> x = e20 || x = e21)
                  ~upward_of:(fun a b -> (a = e20 || a = e21) && is_local b)
                  ~cmp_v:(fun a b ->
                      if a = b then Same_quant
                      else if (a = e20 || a = e21) && is_local b then Left_of
                      else if is_local a && (b = e20 || b = e21) then Right_of
                      else if (a = e20 || a = e21) && (b = e20 || b = e21) then Same_params
                      else Same_quant) () in
              let join_eq =
                eq (LVar e20) (join (meet (LVar v1) (LVar e21)) (meet (LVar v2) (LVar e21))) in
              let ans = run_native q (call ~upward_of:q.upward_of bvs_pair) [
                  (true, [], [], [join_eq]);
                  (true, [], [join_eq], [leq (LVar v1) (c "A")]);
                ] in
              let _, more = N.abductive_holds q ~bvs:bvs_pair N.empty_state ans in
              assert_bool
                (Printf.sprintf "nested-param join (%s,%s): expected e20 <= e21, got %s"
                   n1 n2 (pr_formula more))
                (LatticeLogic.equiv_formula p_ab more [leq (LVar e20) (LVar e21)]))
            [("e1", "g1"); ("h1", "g1")]);

        case "nested local operands leave no guard" (fun () ->
          List.iter (fun (n1, n2, n3, n4) ->
              let v1 = v n1 and v2 = v n2 and v3 = v n3 and v4 = v n4 in
              let q = make_local_q [v1; v2; v3; v4] in
              let nested_eq =
                eq (LVar e20) (join (meet (LVar v1) (LVar v2)) (meet (LVar v3) (LVar v4))) in
              let ans = run_local q [
                  (true, [], [], [nested_eq]);
                  (true, [], [nested_eq], [leq (LVar v1) (c "A")]);
                ] in
              let _, more = N.abductive_holds q ~bvs N.empty_state ans in
              assert_equal ~msg:(Printf.sprintf "nested (%s,%s,%s,%s): empty guard" n1 n2 n3 n4)
                ~printer:pr_formula [] more)
            [("e1", "f1", "g1", "h1"); ("h1", "f1", "g1", "e1")]);

        case "a later existential witnesses the compound" (fun () ->
          (* Distinct existential blocks (forall e20. exists v1. forall u. exists v2):
             earlier v1 need not depend on later v2 as long as v2 witnesses the
             compound and v1 carries no foreign restriction. *)
          List.iter (fun (n1, n2) ->
              let v1 = v n1 and v2 = v n2 and u_mid = v "e_mid" in
              let rank_blk x =
                if x = e20 then 0
                else if x = v1 then 1
                else if x = u_mid then 2
                else if x = v2 then 3
                else 4 in
              let q_blk = make_q
                  ~uni_v:(fun x -> x = e20 || x = u_mid)
                  ~upward_of:(fun a b -> rank_blk a < rank_blk b && (a = e20 || a = u_mid))
                  ~cmp_v:(fun a b ->
                      let ra = rank_blk a and rb = rank_blk b in
                      if ra < rb then Left_of
                      else if ra > rb then Right_of
                      else Same_quant) () in
              let join_eq = eq (LVar e20) (join (LVar v1) (LVar v2)) in
              let ans_j = run_local q_blk [
                  (true, [], [], [join_eq]);
                  (true, [], [join_eq], [leq (LVar v1) (c "A")]);
                ] in
              let _, more_j = N.abductive_holds q_blk ~bvs N.empty_state ans_j in
              assert_equal ~msg:(Printf.sprintf "distinct-block join (%s,%s): empty guard" n1 n2)
                ~printer:pr_formula [] more_j;
              let meet_eq = eq (LVar e20) (meet (LVar v1) (LVar v2)) in
              let ans_m = run_local q_blk [
                  (true, [], [], [meet_eq]);
                  (true, [], [meet_eq], [leq (c "A") (LVar v1)]);
                ] in
              let _, more_m = N.abductive_holds q_blk ~bvs N.empty_state ans_m in
              assert_equal ~msg:(Printf.sprintf "distinct-block meet (%s,%s): empty guard" n1 n2)
                ~printer:pr_formula [] more_m)
            [("e1", "g1"); ("h1", "g1")]);

        case "an earlier sibling can refer to a later local" (fun () ->
          (* Distinct existential blocks (forall e20. exists g1, f. forall u. exists v, w):
             earlier siblings g1/f may have explicit or equality-derived bounds
             referencing later local w without vetoing promotion through v. *)
          List.iter (fun (n1, n2) ->
              let v1 = v n1 and g1 = v n2 and f_earl = v "f_earl"
              and u_mid = v "e_mid" and w_lat = v "e_w" in
              let rank_blk x =
                if x = e20 then 0
                else if x = g1 || x = f_earl then 1
                else if x = u_mid then 2
                else if x = v1 || x = w_lat then 3
                else 4 in
              let q_blk2 = make_q
                  ~uni_v:(fun x -> x = e20 || x = u_mid)
                  ~upward_of:(fun a b -> rank_blk a < rank_blk b && (a = e20 || a = u_mid))
                  ~cmp_v:(fun a b ->
                      let ra = rank_blk a and rb = rank_blk b in
                      if ra < rb then Left_of
                      else if ra > rb then Right_of
                      else Same_quant) () in
              (* Explicit local bound g1 <= w (join) and w <= g1 (meet) in the
                 conclusion (premise-free under the narrowed #657 boundary;
                 branch premises that constrain a compound operand deliberately
                 stay on ranked fallback). *)
              let join_eq = eq (LVar e20) (join (LVar v1) (LVar g1)) in
              let ans_ej = run_local q_blk2 [
                  (true, [], [], [join_eq; leq (LVar g1) (LVar w_lat)]);
                  (true, [], [join_eq], [leq (LVar v1) (c "A")]);
                ] in
              let _, more_ej = N.abductive_holds q_blk2 ~bvs N.empty_state ans_ej in
              assert_equal ~msg:(Printf.sprintf "distinct-block explicit join (%s,%s): empty guard" n1 n2)
                ~printer:pr_formula [] more_ej;
              let meet_eq = eq (meet (LVar v1) (LVar g1)) (LVar e20) in
              let ans_em = run_local q_blk2 [
                  (true, [], [], [meet_eq; leq (LVar w_lat) (LVar g1)]);
                  (true, [], [meet_eq], [leq (c "A") (LVar v1)]);
                ] in
              let _, more_em = N.abductive_holds q_blk2 ~bvs N.empty_state ans_em in
              assert_equal ~msg:(Printf.sprintf "distinct-block explicit meet (%s,%s): empty guard" n1 n2)
                ~printer:pr_formula [] more_em;
              (* Bound from the equality itself: v ⊔ g1 ⊔ (f ⊓ w) and v ⊓ g1 ⊓ (f ⊔ w). *)
              let eq_j = eq (LVar e20) (join (join (LVar v1) (LVar g1)) (meet (LVar f_earl) (LVar w_lat))) in
              let ans_qj = run_local q_blk2 [
                  (true, [], [], [eq_j]);
                  (true, [], [eq_j], [leq (LVar v1) (c "A")]);
                ] in
              let _, more_qj = N.abductive_holds q_blk2 ~bvs N.empty_state ans_qj in
              assert_equal ~msg:(Printf.sprintf "distinct-block eq-bound join (%s,%s): empty guard" n1 n2)
                ~printer:pr_formula [] more_qj;
              let eq_m = eq (meet (meet (LVar v1) (LVar g1)) (join (LVar f_earl) (LVar w_lat))) (LVar e20) in
              let ans_qm = run_local q_blk2 [
                  (true, [], [], [eq_m]);
                  (true, [], [eq_m], [leq (c "A") (LVar v1)]);
                ] in
              let _, more_qm = N.abductive_holds q_blk2 ~bvs N.empty_state ans_qm in
              assert_equal ~msg:(Printf.sprintf "distinct-block eq-bound meet (%s,%s): empty guard" n1 n2)
                ~printer:pr_formula [] more_qm)
            [("e1", "g1"); ("h1", "g1")]);

        case "foreign upper bound in a join" (fun () ->
          let ans_upper = run_local q_for
              [(true, [], [leq (LVar f) (LVar u_for)],
                [leq (c "B") (join (LVar f) (LVar e20))])] in
          assert_bool ("foreign upper bound must fall back to B <= e20; got: " ^ pr_formula ans_upper)
            (List.exists (eq_atom (leq (c "B") (LVar e20))) ans_upper));

        case "foreign complement in a join" (fun () ->
          let ans_comp = run_local q_for
              [(true, [],
                [leq (meet (LVar u_for) (LVar f)) Bot; leq Top (join (LVar u_for) (LVar f))],
                [leq (c "B") (join (LVar f) (LVar e20))])] in
          assert_bool ("foreign complement must fall back to B <= e20; got: " ^ pr_formula ans_comp)
            (List.exists (eq_atom (leq (c "B") (LVar e20))) ans_comp));

        case "foreign lower bound in a meet" (fun () ->
          let ans_lower = run_local q_for
              [(true, [], [leq (LVar u_for) (LVar f)],
                [leq (meet (LVar f) (LVar e20)) (c "B")])] in
          assert_bool ("foreign lower bound on meet must fall back to e20 <= B; got: " ^ pr_formula ans_lower)
            (List.exists (eq_atom (leq (LVar e20) (c "B"))) ans_lower));

        case "foreign universal inside a meet" (fun () ->
          let ans_direct_for = run_local q_for
              [(true, [], [],
                [leq (c "B") (join (meet (LVar f) (LVar u_for)) (LVar e20))])] in
          assert_bool ("foreign universal inside meet must fall back to B <= e20; got: "
                       ^ pr_formula ans_direct_for)
            (List.exists (eq_atom (leq (c "B") (LVar e20))) ans_direct_for));

        case "foreign bound on a nested meet" (fun () ->
          let ans_nested_join = run_local q_nested_for
              [(true, [], [leq (LVar g) (LVar u_for)],
                [leq (c "B") (join (meet (LVar f) (LVar g)) (LVar e20))])] in
          assert_bool ("nested foreign-bounded meet in join must fall back to B <= e20; got: "
                       ^ pr_formula ans_nested_join)
            (List.exists (eq_atom (leq (c "B") (LVar e20))) ans_nested_join));

        case "foreign bound on a nested join" (fun () ->
          let ans_nested_meet = run_local q_nested_for
              [(true, [], [leq (LVar u_for) (LVar g)],
                [leq (meet (join (LVar f) (LVar g)) (LVar e20)) (c "B")])] in
          assert_bool ("nested foreign-bounded join in meet must fall back to e20 <= B; got: "
                       ^ pr_formula ans_nested_meet)
            (List.exists (eq_atom (leq (LVar e20) (c "B"))) ans_nested_meet));

        case "distributive join preserves fallback" (fun () ->
          let ans_dist_join = run_local q_nested_for
              [(true, [], [leq (LVar g) (LVar u_for)],
                [leq (c "B") (join (meet (LVar f) (join (LVar g) (LVar e20))) (LVar e20))])] in
          assert_bool ("distributive nested foreign-bounded join must fall back to B <= e20; got: "
                       ^ pr_formula ans_dist_join)
            (List.exists (eq_atom (leq (c "B") (LVar e20))) ans_dist_join));

        case "distributive meet preserves fallback" (fun () ->
          let ans_dist_meet = run_local q_nested_for
              [(true, [], [leq (LVar u_for) (LVar g)],
                [leq (meet (join (LVar f) (meet (LVar g) (LVar e20))) (LVar e20)) (c "B")])] in
          assert_bool ("distributive nested foreign-bounded meet must fall back to e20 <= B; got: "
                       ^ pr_formula ans_dist_meet)
            (List.exists (eq_atom (leq (LVar e20) (c "B"))) ans_dist_meet));

        case "bounded sibling in a join" (fun () ->
          (* An in-scope bound on an eligible sibling prevents it from attaining
             Top/Bot and absorbing a foreign-restricted partner. *)
          let ans_bounded_join = run_local q_nested_for
              [(true, [], [leq (LVar f) (LVar e20); leq (LVar g) (LVar u_for)],
                [leq (c "B") (join (meet (join (LVar f) (LVar g)) (c "B")) (LVar e20))])] in
          assert_bool ("bounded eligible sibling in join must fall back to B <= e20; got: "
                       ^ pr_formula ans_bounded_join)
            (List.exists (eq_atom (leq (c "B") (LVar e20))) ans_bounded_join));

        case "bounded sibling in a meet" (fun () ->
          let ans_bounded_meet = run_local q_nested_for
              [(true, [], [leq (LVar e20) (LVar f); leq (LVar u_for) (LVar g)],
                [leq (meet (join (meet (LVar f) (LVar g)) (c "B")) (LVar e20)) (c "B")])] in
          assert_bool ("bounded eligible sibling in meet must fall back to e20 <= B; got: "
                       ^ pr_formula ans_bounded_meet)
            (List.exists (eq_atom (leq (LVar e20) (c "B"))) ans_bounded_meet));

        case "premise bounds the join witness" (fun () ->
          (* Premise-bounded witness and earlier-sibling controls: when an in-scope
             premise bound forces a non-local guard that projecting [ans] alone
             would drop, fall back to the parameter bound. *)
          let ans_prem_wit_j = run_local q_f
              [(true, [], [leq (LVar f) (c "A")],
                [leq (c "B") (join (meet (LVar f) (c "B")) (LVar e20))])] in
          assert_bool ("premise-bounded witness in join must fall back to B <= e20; got: "
                       ^ pr_formula ans_prem_wit_j)
            (List.exists (eq_atom (leq (c "B") (LVar e20))) ans_prem_wit_j));

        case "premise bounds the meet witness" (fun () ->
          let ans_prem_wit_m = run_local q_f
              [(true, [], [leq (c "A") (LVar f)],
                [leq (meet (join (LVar f) (c "B")) (LVar e20)) (c "B")])] in
          assert_bool ("premise-bounded witness in meet must fall back to e20 <= B; got: "
                       ^ pr_formula ans_prem_wit_m)
            (List.exists (eq_atom (leq (LVar e20) (c "B"))) ans_prem_wit_m));

        case "premise bounds an earlier join operand" (fun () ->
          let ans_prem_sib_j = run_local q_gf
              [(true, [], [leq (LVar g) (c "A")],
                [leq (c "B") (join (meet (LVar f) (LVar g)) (LVar e20))])] in
          assert_bool ("premise-bounded earlier sibling in join must fall back to B <= e20; got: "
                       ^ pr_formula ans_prem_sib_j)
            (List.exists (eq_atom (leq (c "B") (LVar e20))) ans_prem_sib_j));

        case "premise bounds an earlier meet operand" (fun () ->
          let ans_prem_sib_m = run_local q_gf
              [(true, [], [leq (c "A") (LVar g)],
                [leq (meet (join (LVar f) (LVar g)) (LVar e20)) (c "B")])] in
          assert_bool ("premise-bounded earlier sibling in meet must fall back to e20 <= B; got: "
                       ^ pr_formula ans_prem_sib_m)
            (List.exists (eq_atom (leq (LVar e20) (c "B"))) ans_prem_sib_m));

        case "premise equality cannot replace the join guard" (fun () ->
          let t_join = join (meet (meet (LVar f) (LVar g)) (c "A")) (LVar e20) in
          let ans_prem_eq_j = run_local q_fgh
              [(true, [], [eq (LVar h) t_join], [leq (c "B") t_join])] in
          assert_bool ("premise-equivalent join must fall back to B <= e20; got: "
                       ^ pr_formula ans_prem_eq_j)
            (List.exists (eq_atom (leq (c "B") (LVar e20))) ans_prem_eq_j));

        case "premise equality cannot replace the meet guard" (fun () ->
          let t_meet = meet (join (join (LVar f) (LVar g)) (c "A")) (LVar e20) in
          let ans_prem_eq_m = run_local q_fgh
              [(true, [], [eq (LVar h) t_meet], [leq t_meet (c "B")])] in
          assert_bool ("premise-equivalent meet must fall back to e20 <= B; got: "
                       ^ pr_formula ans_prem_eq_m)
            (List.exists (eq_atom (leq (LVar e20) (c "B"))) ans_prem_eq_m));

        case "later bound on a join operand" (fun () ->
          (* Later conclusion bound interacting with a premise: an operand
             constrained in prem stays on ranked fallback so a later goal
             cannot invalidate an earlier projection. *)
          let ans_later_j = run_local q_nested_for
              [(true, [], [leq (LVar f) (join (LVar g) (LVar u_for))],
                [leq (c "B") (join (LVar f) (LVar e20)); leq (LVar g) (LVar e20)])] in
          assert_bool ("later-bound premise join must fall back to B <= e20; got: "
                       ^ pr_formula ans_later_j)
            (List.exists (eq_atom (leq (c "B") (LVar e20))) ans_later_j));

        case "later bound on a meet operand" (fun () ->
          let ans_later_m = run_local q_nested_for
              [(true, [], [leq (meet (LVar g) (LVar u_for)) (LVar f)],
                [leq (meet (LVar f) (LVar e20)) (c "B"); leq (LVar e20) (LVar g)])] in
          assert_bool ("later-bound premise meet must fall back to e20 <= B; got: "
                       ^ pr_formula ans_later_m)
            (List.exists (eq_atom (leq (LVar e20) (c "B"))) ans_later_m));

        case "indirect premise link in a join" (fun () ->
          let ans_indir_j = run_local q_fh
              [(true, [], [leq (LVar h) (c "A")],
                [leq (c "B") (join (meet (LVar f) (c "B")) (LVar e20));
                 leq (LVar f) (LVar h)])] in
          assert_bool ("indirect premise-linked join must fall back to B <= e20; got: "
                       ^ pr_formula ans_indir_j)
            (List.exists (eq_atom (leq (c "B") (LVar e20))) ans_indir_j));

        case "indirect premise link in a meet" (fun () ->
          let ans_indir_m = run_local q_fh
              [(true, [], [leq (c "A") (LVar h)],
                [leq (meet (join (LVar f) (c "B")) (LVar e20)) (c "B");
                 leq (LVar h) (LVar f)])] in
          assert_bool ("indirect premise-linked meet must fall back to e20 <= B; got: "
                       ^ pr_formula ans_indir_m)
            (List.exists (eq_atom (leq (LVar e20) (c "B"))) ans_indir_m));
      ]);
]
