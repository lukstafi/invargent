(** Tests for the new library's lattice sort ({!Invargent_search.LatticeSort}),
    shared quantifier scope ({!Invargent_search.QuantScope}), and shared
    equality orientation ({!LatticeLogic.collapse_atoms}) (#349).

    The native sort is compared with the old one behind the same signature
    ({!SearchAdapters.Lattice_sort}) on generated and hand-written inputs. The
    one intended difference, the #385 check of every maximal universal, has
    its own tests, as do {!LatticeLogic.collapse_atoms}'s equality orientation,
    dynamic {!Sort.S.finite_equiv}, and driver installation routing.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open OUnit
open Defs
open LatticeDefs
open Invargent_search

module N = LatticeSort.Make (struct let poset = LatticeDefs.current_lattice end)
module O = SearchAdapters.Lattice_sort

let loc = dummy_loc
let v name = VNam (Lattice_sort, name)
let lv name = LVar (v name)
let c name = Const name
let join a b = Join (a, b)
let meet a b = Meet (a, b)
let leq a b = Leq (a, b, loc)
let eq a b = Eq (a, b, loc)

(* A distinct location per generated atom, so location handling is compared
   too. *)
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

let outcome f = match f () with
  | x -> Ok x
  | exception ((Terms.Contradiction _ | Terms.NoAnswer _ | Terms.Suspect _) as exn) ->
    Error (describe_exn exn)

let pr_outcome pr = function
  | Ok x -> "Ok " ^ pr x
  | Error e -> "Error " ^ e

let pr_flags (f : solver_flags) =
  Printf.sprintf
    "{deadcode=%b; term_to=%b; term_fail=%b; num_to=%b; num_cand=%b; \
     num_fail=%b; order_to=%b; order_fail=%b; iter_to=%b; unfin_post=%b}"
    f.deadcode f.term_timeout f.term_fail f.num_timeout f.num_candidates
    f.num_fail f.order_timeout f.order_fail f.iter_timeout f.unfinished_postcond

let pr_bindings bindings =
  String.concat "; " (List.map (fun (x, (t, lc)) ->
      Format.asprintf "%s:=%a@%s" (var_str x) Terms.pr_ty t (pr_loc lc))
      bindings)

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

(* Strict untied quantifier prefix: e1 < e2 < e3. *)
let rank x =
  let rec go i = function [] -> 99 | y :: ys -> if x = y then i else go (i + 1) ys in
  go 0 vars

let strict_cmp a b =
  let ra = rank a and rb = rank b in
  if ra < rb then Left_of else if ra > rb then Right_of
  else Same_quant

let pick rng l = List.nth l (Random.State.int rng (List.length l))
let subset rng l = List.filter (fun _ -> Random.State.bool rng) l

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

(* Reuse the brute-force T_DL(P) SAT and entailment oracles from LatticeSTest. *)
let brute_force_sat = LatticeSTest.brute_force_sat
let brute_force_implies = LatticeSTest.brute_force_implies

let call ?(dissociate = false) ?(upward_of = fun _ _ -> false) bvs : Sort.abd_call = {
  bvs; rigid_params = VarSet.empty; xbvs = []; orig_ren = Hashtbl.create 1; b_of_v = Fun.id; upward_of;
  nonparam_vars = VarSet.empty; allow_fractional = (fun _ -> false); round = 2;
  trace_site = "test"; recover_caller = false; dissociate; neg_before_abd = true;
  any_negatives = false;
}

let agree ~msg ~printer native old =
  assert_equal ~msg ~printer old native

(* Every Sort.S operation of the two implementations on one generated input. *)
let compare_operations rng poset_name poset =
  let consts = Bot :: Top :: List.map c (poset_elements poset) in
  let base = List.map (fun x -> LVar x) vars @ consts in
  let counter = ref 0 in
  let formula ?(depth = 2) max_len = gen_formula rng base ~counter ~depth ~max_len in
  let unis = subset rng vars in
  let q = make_q ~cmp_v:strict_cmp ~uni_v:(fun x -> List.mem x unis)
      ~upward_of:(if Random.State.bool rng then fun _ _ -> true else fun _ _ -> false) () in
  let cnj = formula 4 in
  let ctx what = Printf.sprintf "%s on %s: %s" what poset_name (pr_formula cnj) in
  (* Satisfiability and implication, against both the adapter and the brute-force oracle. *)
  let sat_n = N.satisfiable cnj and sat_o = O.satisfiable cnj in
  agree ~msg:(ctx "satisfiable") ~printer:string_of_bool
    (Aux.is_right sat_n) (Aux.is_right sat_o);
  assert_equal ~msg:(ctx "satisfiable vs brute force") (brute_force_sat poset cnj)
    (Aux.is_right sat_n);
  (match sat_n, sat_o with
   | Aux.Right st_n, Aux.Right st_o ->
     List.iter (fun a ->
         let imp_n = N.implies_cnj st_n [a] and imp_o = O.implies_cnj st_o [a] in
         agree ~msg:(ctx ("implies_cnj " ^ pr_formula [a])) ~printer:string_of_bool imp_n imp_o;
         assert_equal ~msg:(ctx ("implies vs brute force " ^ pr_formula [a]))
           (brute_force_implies poset cnj a) imp_n)
       (formula 3)
   | Aux.Left e_n, Aux.Left e_o ->
     agree ~msg:(ctx "satisfiable failure") ~printer:Fun.id (describe_exn e_n) (describe_exn e_o)
   | _ -> ());
  (* Semantic equivalence through finite_equiv. *)
  let other = formula 3 in
  let eq_n = Option.get N.finite_equiv and eq_o = Option.get O.finite_equiv in
  agree ~msg:(ctx "finite_equiv") ~printer:string_of_bool (eq_n cnj other) (eq_o cnj other);
  (* Quantifier-scoped checks, comparing each step's outcome and probed state
     before invoking the second step so a second-step refusal cannot hide a
     first-step discrepancy. *)
  let half1, half2 = List.partition (fun _ -> Random.State.bool rng) cnj in
  let avs = VarSet.of_list (subset rng vars) in
  let probe_atoms = cnj @ formula ~depth:1 2 in
  let pr_step_probes ps = String.concat "," (List.map string_of_bool ps) in
  let probe_n st = List.map (fun a -> N.implies_cnj st [a]) probe_atoms
  and probe_o st = List.map (fun a -> O.implies_cnj st [a]) probe_atoms in
  let h1_n = outcome (fun () -> N.holds q avs N.empty_state half1)
  and h1_o = outcome (fun () -> O.holds q avs O.empty_state half1) in
  agree ~msg:(ctx "holds step 1") ~printer:(pr_outcome pr_step_probes)
    (Result.map probe_n h1_n) (Result.map probe_o h1_o);
  (match h1_n, h1_o with
   | Ok st1_n, Ok st1_o ->
     let h2_n = outcome (fun () -> probe_n (N.holds q avs st1_n half2))
     and h2_o = outcome (fun () -> probe_o (O.holds q avs st1_o half2)) in
     agree ~msg:(ctx "holds step 2") ~printer:(pr_outcome pr_step_probes) h2_n h2_o
   | _ -> ());
  let bvs = VarSet.of_list (subset rng vars) in
  let pr_ab_step (m, ps) = pr_formula m ^ " / " ^ pr_step_probes ps in
  let ab1_n = outcome (fun () -> N.abductive_holds q ~bvs N.empty_state half1)
  and ab1_o = outcome (fun () -> O.abductive_holds q ~bvs O.empty_state half1) in
  agree ~msg:(ctx "abductive_holds step 1") ~printer:(pr_outcome pr_ab_step)
    (Result.map (fun (st, m) -> m, probe_n st) ab1_n)
    (Result.map (fun (st, m) -> m, probe_o st) ab1_o);
  (match ab1_n, ab1_o with
   | Ok (st1_n, _), Ok (st1_o, _) ->
     let ab2_n = outcome (fun () ->
         let st2, m2 = N.abductive_holds q ~bvs st1_n half2 in m2, probe_n st2)
     and ab2_o = outcome (fun () ->
         let st2, m2 = O.abductive_holds q ~bvs st1_o half2 in m2, probe_o st2) in
     agree ~msg:(ctx "abductive_holds step 2") ~printer:(pr_outcome pr_ab_step) ab2_n ab2_o
   | _ -> ());
  (* Substitution separation under every option combination. *)
  let pr_sep (sb, rem) = pr_bindings sb ^ " | " ^ pr_formula rem in
  let norm (sb, rem) = VarMap.bindings sb, rem in
  List.iter (fun avoid -> List.iter (fun keep_uni -> List.iter (fun no_csts ->
      List.iter (fun keep -> List.iter (fun bvs -> List.iter (fun apply ->
          agree ~msg:(ctx "separate_subst") ~printer:pr_sep
            (norm (N.separate_subst q ~avoid ~keep_uni ~no_csts ~keep ~bvs ~apply cnj))
            (norm (O.separate_subst q ~avoid ~keep_uni ~no_csts ~keep ~bvs ~apply cnj)))
          [false; true])
          [VarSet.empty; VarSet.singleton (v "e3")])
          [VarSet.empty; VarSet.singleton (v "e2")])
        [false; true]) [false; true])
    [VarSet.empty; VarSet.singleton (v "e1")];
  let keep = VarSet.of_list (subset rng vars) and sbvs = VarSet.of_list (subset rng vars) in
  agree ~msg:(ctx "solved_form") ~printer:pr_sep
    (norm (N.solved_form q ~keep ~bvs:sbvs cnj)) (norm (O.solved_form q ~keep ~bvs:sbvs cnj));
  (* Projection from a mixed formula with lattice-sorted [Eqty]. *)
  let mixed =
    Terms.Eqty (Terms.TVar (v "e1"), Terms.TVar (v "e2"), at 7)
    :: Terms.Eqty (Terms.TVar (VNam (Type_sort, "t")), Terms.TCons (Terms.CNam "Int", []), at 8)
    :: N.formula_of_sort cnj in
  agree ~msg:(ctx "project") ~printer:pr_formula (N.project mixed) (O.project mixed);
  agree ~msg:(ctx "sort_formula") ~printer:pr_formula (N.sort_formula mixed) (O.sort_formula mixed);
  (* Simplification, pruning, and widening, with and without a guard. *)
  let guard = if Random.State.bool rng then None else Some (formula ~depth:1 2) in
  let localvs = if Random.State.bool rng then None else Some (VarSet.of_list (subset rng vars)) in
  let keepvs = if Random.State.bool rng then None else Some (VarSet.of_list (subset rng vars)) in
  let elimvs = VarSet.of_list (subset rng vars) in
  agree ~msg:(ctx "simplify") ~printer:(pr_outcome (fun (surv, f) ->
      String.concat "," (List.map var_str surv) ^ " | " ^ pr_formula f))
    (outcome (fun () -> N.simplify q ?keepvs ?localvs ?guard elimvs cnj))
    (outcome (fun () -> O.simplify q ?keepvs ?localvs ?guard elimvs cnj));
  let initstep = Random.State.bool rng in
  agree ~msg:(ctx "prune_redundant") ~printer:pr_formula
    (N.prune_redundant q ?localvs ?guard ~initstep cnj)
    (O.prune_redundant q ?localvs ?guard ~initstep cnj);
  let newer = formula ~depth:1 3 in
  agree ~msg:(ctx "converge") ~printer:pr_formula
    (N.converge q ?localvs ?guard ~initstep cnj newer)
    (O.converge q ?localvs ?guard ~initstep cnj newer);
  (* Negation elimination over verification states of either side. *)
  let verif = List.filter (fun f -> brute_force_sat poset f)
      [formula ~depth:1 2; formula ~depth:1 2] in
  let states sat = List.filter_map (fun f ->
      match sat f with Aux.Right st -> Some st | Aux.Left _ -> None) verif in
  let guards = List.init (Random.State.int rng 2) (fun i ->
      formula ~depth:1 2, at (1000 + i)) in
  let nbvs = VarSet.of_list (subset rng vars) in
  agree ~msg:(ctx "negation_elim") ~printer:pr_formula
    (N.negation_elim q ~bvs:nbvs ~upward_of:q.upward_of
       ~verif_cns:(states (fun f -> N.satisfiable f)) guards)
    (O.negation_elim q ~bvs:nbvs ~upward_of:q.upward_of
       ~verif_cns:(states (fun f -> O.satisfiable f)) guards);
  (* Abduction on small bounded inputs (lattice abduction has no step cap). *)
  let brs = List.init (1 + Random.State.int rng 2) (fun _ ->
      true, [], formula ~depth:1 2, formula ~depth:1 1) in
  let discard = if Random.State.int rng 4 = 0 then [formula ~depth:1 1] else [] in
  let negatives = if Random.State.int rng 4 = 0 then [formula ~depth:1 1, at 2000] else [] in
  let acall = call ~upward_of:q.upward_of (VarSet.of_list (subset rng vars)) in
  let pr_abd = function
    | Ok ((_, f), flags) -> "Ok " ^ pr_formula f ^ " " ^ pr_flags flags
    | Error (e, flags) -> "Error " ^ e ^ " " ^ pr_flags flags in
  let abd_result = function
    | Ok ans -> Ok ans
    | Error (exn, flags) -> Error (describe_exn exn, flags) in
  agree ~msg:(ctx "abd") ~printer:pr_abd
    (abd_result (N.abd ~settings:Settings.default q acall ~discard ~negatives brs))
    (abd_result (O.abd ~settings:Settings.default q acall ~discard ~negatives brs));
  (* Generalization, keeping each live branch's original index. *)
  let dbrs = List.init (1 + Random.State.int rng 3) (fun _ ->
      formula ~depth:1 2, formula ~depth:1 2) in
  let target_vs = VarSet.of_list (subset rng vars) in
  let preserve = VarSet.union target_vs (VarSet.of_list (subset rng vars)) in
  let pr_dis = pr_outcome (fun (_, _, f, regions) ->
      pr_formula f ^ " regions " ^ String.concat ", " (List.map (fun (i, r) ->
          string_of_int i ^ ":" ^ pr_formula r) regions)) in
  let dis_result r = Result.map_error (fun (exn, _) -> describe_exn exn) r in
  agree ~msg:(ctx "disjelim") ~printer:pr_dis
    (dis_result (N.disjelim q ~target_vs ~preserve ~bvs:VarSet.empty ~param_bvs:VarSet.empty
                   ~guess:false ~initstep:false dbrs))
    (dis_result (O.disjelim q ~target_vs ~preserve ~bvs:VarSet.empty ~param_bvs:VarSet.empty
                   ~guess:false ~initstep:false dbrs))

(* #385 helpers: tied universals with an existential bridge strictly to their right. *)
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
          SearchAdapters.sorts with
  | Some s -> s
  | None -> assert_failure "no lattice sort installed in SearchAdapters.sorts"

let tests = "LatticeSort" >::: [

  "native lattice sort agrees with the old one on generated inputs" >:: (fun () ->
      let rng = Random.State.make [| 349; 2026; 1211 |] in
      List.iter (fun (name, poset) ->
          LatticeDefs.with_lattice poset (fun () ->
              for _ = 1 to 25 do compare_operations rng name poset done))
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
          let sb_o, rem_o = O.separate_subst q ~apply:false cnj in
          agree ~msg:"compound separate_subst sb" ~printer:pr_bindings
            (VarMap.bindings sb_n) (VarMap.bindings sb_o);
          agree ~msg:"compound separate_subst rem" ~printer:pr_formula rem_n rem_o);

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
                    ~param_bvs:VarSet.empty ~guess:false ~initstep:false brs,
                  O.disjelim q ~target_vs:bvs ~preserve:bvs ~bvs:VarSet.empty
                    ~param_bvs:VarSet.empty ~guess:false ~initstep:false brs with
            | Ok (_, _, ans_n, reg_n), Ok (_, _, ans_o, reg_o) ->
              agree ~msg:"disjelim ans" ~printer:pr_formula ans_n ans_o;
              assert_equal ~msg:"disjelim regions" reg_o reg_n;
              ans_n, reg_n
            | _ -> assert_failure "disjelim unexpectedly failed" in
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
          let neg_o = O.negation_elim q ~bvs:(VarSet.singleton e)
              ~upward_of:(fun _ _ -> true) ~verif_cns:[O.empty_state]
              [([leq (c "Net") (LVar e)], loc)] in
          agree ~msg:"Net <= e exclusion" ~printer:pr_formula neg_n neg_o;
          let st_neg = LatticeLogic.satisfiable_exn p_io neg_n in
          assert_bool "implies e <= IO join Exn"
            (LatticeLogic.implies_atom p_io st_neg (leq (LVar e) (join (c "IO") (c "Exn"))));
          (* Widening keeps common bound and joined upper bound. *)
          let c1 = [leq (c "IO") (LVar e); leq (LVar e) (join (c "IO") (c "Exn"))] in
          let c2 = [leq (c "IO") (LVar e); leq (LVar e) (join (c "IO") (c "Net"))] in
          let w_n = N.converge q ~initstep:false c1 c2 in
          let w_o = O.converge q ~initstep:false c1 c2 in
          agree ~msg:"converge widening" ~printer:pr_formula w_n w_o;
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
          let vst_o = match O.satisfiable verif_f with Aux.Right s -> s | Aux.Left e -> raise e in
          let guard = [eq (meet (LVar e) (LVar f)) Bot] in
          let excl_n = N.negation_elim q ~bvs:(VarSet.of_list [e; f])
              ~upward_of:(fun _ _ -> true) ~verif_cns:[vst_n] [(guard, loc)] in
          let excl_o = O.negation_elim q ~bvs:(VarSet.of_list [e; f])
              ~upward_of:(fun _ _ -> true) ~verif_cns:[vst_o] [(guard, loc)] in
          agree ~msg:"joint exclusion e meet f = Bot" ~printer:pr_formula excl_n excl_o;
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
            match N.abd ~settings:Settings.default q c ~discard:[] ~negatives:[] brs,
                  O.abd ~settings:Settings.default q c ~discard:[] ~negatives:[] brs with
            | Ok ((_, fn), fln), Ok ((_, fo), flo) ->
              agree ~msg:"abd answer" ~printer:pr_formula fn fo;
              assert_equal ~printer:pr_flags flo fln;
              fn
            | _ -> assert_failure "expected abd to succeed" in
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

      (* Direct [abductive_holds] test that passes an [Unchecked] existential
         atom through [quantifier_consequences] and [QuantScope.ownership]:
         [ex_early Left_of u Left_of ex_late], so eliminating [ex_late] leaves
         [ex_early <= A] in [proj] for universal [u]. *)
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
          (* 2-variable tie under Same_quant and Same_params, both name orders. *)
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

              (* 3-variable compound consequence: [foreign <= bridge] and
                 [bridge <= owned join other] derive [foreign <= owned join other],
                 refused when either [foreign] or [other] alone is foreign. *)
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
            ties;

          (* The old lattice adapter decides the Same_quant tie by name: it
             accepts in exactly one name order. *)
          let old_accepts = List.map (fun (_, (owned, foreign)) ->
              let owned = v owned and foreign = v foreign and bridge = v "e_z" in
              let q = tie_q Same_quant ~unis:[owned; foreign] ~bridge in
              match O.abductive_holds q ~bvs:(VarSet.singleton owned) O.empty_state
                      [Leq (LVar foreign, LVar bridge, at 10); Leq (LVar bridge, LVar owned, at 20)] with
              | _ -> true
              | exception Terms.Contradiction _ -> false) name_orders in
          assert_equal ~msg:"old lattice sort accepts in one name order only"
            ~printer:(fun l -> String.concat "," (List.map string_of_bool l))
            [true; false] old_accepts));

  "the installed lattice sort is the native one, reports its stop, and keeps diagnostics clean" >:: (fun () ->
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
          let saved_states = !LatticeS.last_abd_semantic_states
          and saved_fail = !LatticeS.abd_fail_flag in
          Fun.protect
            ~finally:(fun () ->
                LatticeS.last_abd_semantic_states := saved_states;
                LatticeS.abd_fail_flag := saved_fail)
            (fun () ->
               (* Solvable routing: native sort does not touch [LatticeS.last_abd_semantic_states],
                  whereas the adapter overwrites it. *)
               LatticeS.last_abd_semantic_states := -1;
               (match S.abd ~settings:Settings.default q (call ~upward_of:q.upward_of bvs)
                        ~discard:[] ~negatives:[] solvable_br with
                | Ok (_, flags) ->
                  assert_equal ~msg:"solvable flags" ~printer:pr_flags empty_solver_flags flags;
                  assert_equal ~msg:"native sort leaves LatticeS.last_abd_semantic_states untouched"
                    ~printer:string_of_int (-1) !LatticeS.last_abd_semantic_states
                | Error (exn, _) -> assert_failure (describe_exn exn));
               (* Refusal wiring: installed native sort calls [settings.on_joint_stop]
                  with [Lattice_sort] and [limit = max_int], returns [empty_solver_flags],
                  and leaves [!LatticeS.abd_fail_flag] untouched. *)
               LatticeS.abd_fail_flag := true;
               let stops = ref [] in
               let settings = { Settings.default with on_joint_stop = (fun s -> stops := s :: !stops) } in
               (match S.abd ~settings q (call ~upward_of:q.upward_of bvs)
                        ~discard:[] ~negatives:[] unsolvable_br with
                | Error (Terms.NoAnswer (Lattice_sort, "lattice abduction failed", None, _), flags) ->
                  assert_equal ~msg:"refusal flags" ~printer:pr_flags empty_solver_flags flags
                | Error (exn, _) -> assert_failure ("unexpected refusal: " ^ describe_exn exn)
                | Ok _ -> assert_failure "expected lattice abduction refusal");
               assert_bool "native refusal does not mutate LatticeS.abd_fail_flag" !LatticeS.abd_fail_flag;
               (match !stops with
                | [s] ->
                  assert_equal ~msg:"stop sort" Lattice_sort s.sort;
                  assert_equal ~msg:"stop limit" ~printer:string_of_int max_int s.limit
                | l -> assert_failure (Printf.sprintf "expected one joint stop, got %d" (List.length l)));
               (* Clean follow-up: empty-goal and solvable calls report no stop and clean flags. *)
               stops := [];
               List.iter (fun brs ->
                   match S.abd ~settings q (call ~upward_of:q.upward_of bvs)
                           ~discard:[] ~negatives:[] brs with
                   | Ok (_, flags) ->
                     assert_equal ~printer:pr_flags empty_solver_flags flags
                   | Error (exn, _) -> assert_failure (describe_exn exn))
                 [empty_br; solvable_br];
               assert_equal ~msg:"no stop on empty or solvable follow-ups" 0 (List.length !stops);
               (* Control: the uninstalled adapter overwrites [last_abd_semantic_states]. *)
               LatticeS.last_abd_semantic_states := -1;
               ignore (O.abd ~settings:Settings.default q (call ~upward_of:q.upward_of bvs)
                         ~discard:[] ~negatives:[]
                         [(true, [], [], [leq (c "A") (LVar e)])]);
               assert_bool "adapter updates LatticeS.last_abd_semantic_states"
                 (!LatticeS.last_abd_semantic_states >= 1))));

  "installed finite_equiv tracks the active lattice poset dynamically" >:: (fun () ->
      let module MS = Sorts.Make (struct let sorts = SearchAdapters.sorts end) in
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
      let st_n, st_o = LatticeDefs.with_lattice empty_poset (fun () ->
          N.holds q VarSet.empty N.empty_state [leq (LVar e) Bot],
          O.holds q VarSet.empty O.empty_state [leq (LVar e) Bot]) in
      let p_ext = poset_exn [["A"]] in
      LatticeDefs.with_lattice p_ext (fun () ->
          let is_contra f = match f () with
            | _ -> false
            | exception Terms.Contradiction (Lattice_sort, _, _, _) -> true in
          assert_bool "native holds rejects A <= e <= Bot under extended lattice A"
            (is_contra (fun () -> N.holds q VarSet.empty st_n [leq (c "A") (LVar e)]));
          assert_bool "adapter holds rejects A <= e <= Bot under extended lattice A"
            (is_contra (fun () -> O.holds q VarSet.empty st_o [leq (c "A") (LVar e)]));
          assert_bool "native abductive_holds rejects A <= e <= Bot under extended lattice A"
            (is_contra (fun () -> N.abductive_holds q ~bvs:VarSet.empty st_n [leq (c "A") (LVar e)]));
          assert_bool "adapter abductive_holds rejects A <= e <= Bot under extended lattice A"
            (is_contra (fun () -> O.abductive_holds q ~bvs:VarSet.empty st_o [leq (c "A") (LVar e)])));
      (* Redundant bounds implied only under the extended order must still be
         recognized as already entailed by the incoming state, not flagged as
         new quantifier violations (both upper and dual lower forms). *)
      let q_uni = make_q ~uni_v:(fun x -> x = e) ~cmp_v:(fun _ _ -> Same_quant) () in
      let p_a = poset_exn [["A"]] in
      let p_ab = extend_exn p_a [["A"; "B"]] in
      let st_upper_n, st_upper_o = LatticeDefs.with_lattice p_a (fun () ->
          N.holds q_uni (VarSet.singleton e) N.empty_state [leq (LVar e) (c "A")],
          O.holds q_uni (VarSet.singleton e) O.empty_state [leq (LVar e) (c "A")]) in
      let red_upper = [leq (LVar e) (c "B"); leq (meet (LVar e) (c "B")) (c "A")] in
      LatticeDefs.with_lattice p_ab (fun () ->
          ignore (N.holds q_uni VarSet.empty st_upper_n red_upper);
          ignore (O.holds q_uni VarSet.empty st_upper_o red_upper);
          let _, m_n = N.abductive_holds q_uni ~bvs:VarSet.empty st_upper_n red_upper in
          let _, m_o = O.abductive_holds q_uni ~bvs:VarSet.empty st_upper_o red_upper in
          assert_equal ~msg:"upper redundant bound collects nothing (native)" ~printer:pr_formula [] m_n;
          assert_equal ~msg:"upper redundant bound collects nothing (adapter)" ~printer:pr_formula [] m_o);
      let p_ba = extend_exn p_a [["B"; "A"]] in
      let st_lower_n, st_lower_o = LatticeDefs.with_lattice p_a (fun () ->
          N.holds q_uni (VarSet.singleton e) N.empty_state [leq (c "A") (LVar e)],
          O.holds q_uni (VarSet.singleton e) O.empty_state [leq (c "A") (LVar e)]) in
      let red_lower = [leq (c "B") (LVar e); leq (c "A") (join (LVar e) (c "B"))] in
      LatticeDefs.with_lattice p_ba (fun () ->
          ignore (N.holds q_uni VarSet.empty st_lower_n red_lower);
          ignore (O.holds q_uni VarSet.empty st_lower_o red_lower);
          let _, m_n = N.abductive_holds q_uni ~bvs:VarSet.empty st_lower_n red_lower in
          let _, m_o = O.abductive_holds q_uni ~bvs:VarSet.empty st_lower_o red_lower in
          assert_equal ~msg:"lower redundant bound collects nothing (native)" ~printer:pr_formula [] m_n;
          assert_equal ~msg:"lower redundant bound collects nothing (adapter)" ~printer:pr_formula [] m_o));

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
      let run_native q c brs =
        match N.abd ~settings:Settings.default q c ~discard:[] ~negatives:[] brs with
        | Ok ((_, ans), flags) ->
          assert_equal ~printer:pr_flags empty_solver_flags flags;
          ans
        | Error (exn, _) -> assert_failure ("native abd failed: " ^ describe_exn exn) in
      let run_old q c brs =
        match O.abd ~settings:Settings.default q c ~discard:[] ~negatives:[] brs with
        | Ok ((_, ans), _) -> ans
        | Error (exn, _) -> assert_failure ("old abd failed: " ^ describe_exn exn) in
      let check_entails poset prem concl ans =
        let st = LatticeLogic.satisfiable_exn poset (ans @ prem) in
        assert_bool
          (Printf.sprintf "ans (%s) @ prem must entail concl (%s)"
             (pr_formula ans) (pr_formula concl))
          (LatticeLogic.implies_cnj poset st concl) in
      LatticeDefs.with_lattice p_ab (fun () ->
          let caller_join = [eq (LVar e) (c "A"); eq (LVar f) (join (c "A") (c "B"))] in
          (* Single-step case: prem = [A <= e; e <= f], concl = [B <= f]. *)
          let prem1 = [leq (c "A") (LVar e); leq (LVar e) (LVar f)] in
          let concl1 = [leq (c "B") (LVar f)] in
          let ans1_n = run_native q_ef call_e [(true, [], prem1, concl1)] in
          let ans1_o = run_old q_ef call_e [(true, [], prem1, concl1)] in
          check_entails p_ab prem1 concl1 ans1_n;
          assert_bool ("native answer must admit e = A, f = A join B; got: " ^ pr_formula ans1_n)
            (Aux.is_right (N.satisfiable (ans1_n @ caller_join)));
          assert_bool ("old answer over-strengthens and rejects e = A; got: " ^ pr_formula ans1_o)
            (not (Aux.is_right (N.satisfiable (ans1_o @ caller_join))));
          let _, more1 = N.abductive_holds q_ef ~bvs:bvs_e N.empty_state ans1_n in
          assert_equal ~msg:"no consequence on e from B <= f" ~printer:pr_formula [] more1;

          (* Joint local-join case: prem = [A <= e], concl = [e <= f; B <= f]. *)
          let prem_j = [leq (c "A") (LVar e)] in
          let concl_j = [leq (LVar e) (LVar f); leq (c "B") (LVar f)] in
          let ans_j_n = run_native q_ef call_e [(true, [], prem_j, concl_j)] in
          let ans_j_o = run_old q_ef call_e [(true, [], prem_j, concl_j)] in
          check_entails p_ab prem_j concl_j ans_j_n;
          assert_bool ("joint native answer must admit e = A, f = A join B; got: " ^ pr_formula ans_j_n)
            (Aux.is_right (N.satisfiable (ans_j_n @ caller_join)));
          assert_bool ("joint old answer over-strengthens to B <= e; got: " ^ pr_formula ans_j_o)
            (not (Aux.is_right (N.satisfiable (ans_j_o @ caller_join))));
          let _, more_j = N.abductive_holds q_ef ~bvs:bvs_e N.empty_state ans_j_n in
          assert_equal ~msg:"projecting f leaves no constraint on e" ~printer:pr_formula [] more_j;

          (* Reversed goal order: concl = [B <= f; e <= f] must not abduce e <= B. *)
          let concl_rev = [leq (c "B") (LVar f); leq (LVar e) (LVar f)] in
          let ans_rev_n = run_native q_ef call_e [(true, [], [], concl_rev)] in
          let ans_rev_o = run_old q_ef call_e [(true, [], [], concl_rev)] in
          check_entails p_ab [] concl_rev ans_rev_n;
          assert_bool ("reversed native answer admits e = A, f = A join B; got: " ^ pr_formula ans_rev_n)
            (Aux.is_right (N.satisfiable (ans_rev_n @ caller_join)));
          assert_bool ("reversed old answer over-strengthens to e <= B; got: " ^ pr_formula ans_rev_o)
            (not (Aux.is_right (N.satisfiable (ans_rev_o @ caller_join))));

          (* Dual meet: prem = [e <= A], concl = [f <= e; f <= B] must admit e = A, f = A meet B. *)
          let caller_meet = [eq (LVar e) (c "A"); eq (LVar f) (meet (c "A") (c "B"))] in
          let prem_m = [leq (LVar e) (c "A")] in
          let concl_m = [leq (LVar f) (LVar e); leq (LVar f) (c "B")] in
          let ans_m_n = run_native q_ef call_e [(true, [], prem_m, concl_m)] in
          let ans_m_o = run_old q_ef call_e [(true, [], prem_m, concl_m)] in
          check_entails p_ab prem_m concl_m ans_m_n;
          assert_bool ("meet native answer admits e = A, f = A meet B; got: " ^ pr_formula ans_m_n)
            (Aux.is_right (N.satisfiable (ans_m_n @ caller_meet)));
          assert_bool ("meet old answer over-strengthens; got: " ^ pr_formula ans_m_o)
            (not (Aux.is_right (N.satisfiable (ans_m_o @ caller_meet))));

          (* Boundary control 1: bvs-only nonparam_vars goal keeps B <= q over B <= p. *)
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
          let ans_np_o = run_old q_np call_np br_np in
          agree ~msg:"bvs-only nonparam_vars jump stays identical to old search"
            ~printer:pr_formula ans_np_n ans_np_o;
          assert_bool ("expected parameter bound B <= q; got: " ^ pr_formula ans_np_n)
            (List.exists (eq_atom (leq (c "B") (LVar qv))) ans_np_n);

          (* Boundary control 2: mixed/complement bounds in prem leave B <= f
             unentailed and ineligible for promotion, so N.abd falls back to
             B <= e just like O.abd. *)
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
          let ans_comp_o = run_old q_comp call_comp comp_br in
          agree ~msg:"complement mixed bounds fall back identically to old search"
            ~printer:pr_formula ans_comp_n ans_comp_o;
          assert_bool ("complement mixed bounds must fall back to B <= e; got: " ^ pr_formula ans_comp_n)
            (List.exists (eq_atom (leq (c "B") (LVar e))) ans_comp_n);

          (* Boundary control 3: an earlier universal outside lexical scope
             (upward_of u f = false) disqualifies promotion, falling back to B <= e. *)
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
          let ans_unsc_o = run_old q_unscoped call_unscoped unscoped_br in
          agree ~msg:"out-of-scope universal disqualifies promotion"
            ~printer:pr_formula ans_unsc_n ans_unsc_o;
          assert_bool ("out-of-scope universal must fall back to B <= e; got: " ^ pr_formula ans_unsc_n)
            (List.exists (eq_atom (leq (c "B") (LVar e))) ans_unsc_n);

          (* Boundary control 4: foreign universal in premise still jumps to B <= e. *)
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

      (* Upper-bounded join: e <= f, B <= f, f <= C (with A <= C, B <= C) projects to e <= C. *)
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
]
