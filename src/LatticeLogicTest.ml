(** Distributive lattice sort operations tests for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2026
*)
open OUnit

open Aux
open Defs
open LatticeDefs
open Invargent_search

module N = SearchWiring.Native_lattice_sort

let empty_state = LatticeLogic.empty_state
let satisfiable ?(poset = current_lattice ()) ?state f =
  LatticeLogic.satisfiable poset ?state f
let satisfiable_exn ?(poset = current_lattice ()) ?state f =
  LatticeLogic.satisfiable_exn poset ?state f
let implies_atom ?(poset = current_lattice ()) st a =
  LatticeLogic.implies_atom poset st a
let implies_cnj ?(poset = current_lattice ()) st f =
  LatticeLogic.implies_cnj poset st f
let equiv_formula ?(poset = current_lattice ()) ?guard f1 f2 =
  LatticeLogic.equiv_formula poset ?guard f1 f2
let project_exists ?(poset = current_lattice ()) ~vars f =
  LatticeLogic.project_exists poset ~vars f
let project_consequences ?(poset = current_lattice ()) ~vars f =
  LatticeLogic.project_consequences poset ~vars f
let separate_subst q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply f =
  LatticeLogic.separate_subst (current_lattice ()) q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply f
let n_sat_exn f =
  match N.satisfiable f with Right st -> st | Left exn -> raise exn

let holds q avs st f = N.holds q avs st f
let negation_elim q ~bvs ~upward_of ~verif_cns negs =
  N.negation_elim q ~bvs ~upward_of ~verif_cns negs
let disjelim q ~target_vs ~preserve ~initstep brs =
  match N.disjelim q ~target_vs ~preserve ~bvs:VarSet.empty ~param_bvs:VarSet.empty
          ~guess:false ~initstep brs with
  | Ok r -> r
  | Error (exn, _) -> raise exn
let converge q ~initstep c1 c2 = N.converge q ~initstep c1 c2
let find_witness = SearchConfig.find_lattice_witness
let witness_pool_limit = SearchConfig.witness_pool_limit
let last_witness_pool_size = SearchConfig.last_witness_pool_size
let implies_projected ?(poset = current_lattice ()) ~keep_vars st1 st2 =
  LatticeLogic.implies_projected poset ~keep_vars st1 st2
let specializes_rigid ?(poset = current_lattice ()) ~is_rigid ~can_elim st1 cnj st2 =
  LatticeLogic.specializes_rigid poset ~is_rigid ~can_elim st1 cnj st2

let run_abd ?settings q ~bvs ~xbvs ~upward_of ~nonparam_vars ~discard brs =
  let settings = Option.value settings ~default:(SearchWiring.settings_of_globals ()) in
  let call : Sort.abd_call = {
    bvs;
    rigid_params = VarSet.empty; under_contract = false;
    xbvs = List.map (fun (id, vs) -> Problem.Pred.make ~kind:Invariant id, vs) xbvs;
    orig_ren = Hashtbl.create 4;
    b_of_v = Fun.id;
    upward_of;
    nonparam_vars;
    allow_fractional = (fun _ -> false);
    round = 0;
    trace_site = "main";
    recover_caller = false;
    dissociate = false;
    any_negatives = false;
    neg_before_abd = false; settle_types = Fun.id;
  } in
  let brs = List.map (fun (is_nonrec, chi_pos, prem, concl) ->
      is_nonrec, List.map (fun (id, ren) -> Problem.Pred.make ~kind:Invariant id, ren) chi_pos,
      prem, concl) brs in
  N.abd ~settings q call ~discard ~negatives:[] brs

let abd ?settings q ~bvs ~xbvs ~upward_of ~nonparam_vars ~discard brs =
  match run_abd ?settings q ~bvs ~xbvs ~upward_of ~nonparam_vars ~discard brs with
  | Ok (ans, _) -> ans
  | Error (exn, _) -> raise exn

let loc = dummy_loc
(* A location distinguished by its character offset alone. *)
let point i =
  let pos = {Lexing.dummy_pos with pos_cnum = i} in
  make_loc pos pos
let v name = VNam (Lattice_sort, name)
let lv name = LVar (v name)
let c name = Const name
let join a b = Join (a, b)
let meet a b = Meet (a, b)
let leq a b = Leq (a, b, loc)
let eq a b = Eq (a, b, loc)

let cmp_v _ _ = Same_quant
let make_q ?(cmp_v = cmp_v) ?(uni_v = fun _ -> false) () =
  { cmp_v; uni_v; same_as = (fun _ _ -> ()); checkpoint = (fun () () -> ());
    upward_of = (fun _ _ -> false); b_renaming = (fun _ -> VarMap.empty) }

let poset_exn chains =
  match build_poset chains with
  | Ok p -> p
  | Error msg -> assert_failure ("build_poset failed: " ^ msg)

let extend_exn prev chains =
  match extend_poset prev chains with
  | Ok p -> p
  | Error msg -> assert_failure ("extend_poset failed: " ^ msg)

(* Brute-force finite-model oracle for T_DL(P) (D + N):
   - A valuation assigns each variable a Boolean at a world w.
   - For SAT: every principal up-set world v_{>= a} (a in C), or the single
     world v_empty when C = empty, must admit a Boolean assignment satisfying
     all atoms of [cnj].
   - For entailment [prem |= goal]: every up-set world U of P (satisfying
     D(P): a <= b and a in U => b in U) and every Boolean assignment to
     variables satisfying [prem] at U must also satisfy [goal] at U. *)
let eval_world world env t =
  let rec go = function
    | Bot -> false
    | Top -> true
    | Const s -> world s
    | LVar x -> Hashtbl.find env x
    | Join (a, b) -> go a || go b
    | Meet (a, b) -> go a && go b in
  go t

let check_atom_world world env = function
  | Leq (a, b, _) -> (not (eval_world world env a)) || eval_world world env b
  | Eq (a, b, _) -> eval_world world env a = eval_world world env b

let check_formula_world world env cnj =
  List.for_all (check_atom_world world env) cnj

let world_has_model world vars cnj =
  let env = Hashtbl.create 8 in
  let rec assign = function
    | [] -> check_formula_world world env cnj
    | x :: rest ->
      Hashtbl.replace env x false;
      if assign rest then true
      else (
        Hashtbl.replace env x true;
        assign rest) in
  assign vars

let brute_force_sat poset cnj =
  let vars = VarSet.elements (fvs_formula cnj) in
  let elems = poset_elements poset in
  if elems = [] then
    world_has_model (fun _ -> false) vars cnj
  else
    List.for_all (fun a ->
        let world s = poset_leq_term poset (Const a) (Const s) in
        world_has_model world vars cnj) elems

let all_upsets poset =
  let elems = Array.of_list (poset_elements poset) in
  let k = Array.length elems in
  let worlds = ref [] in
  let bits = Array.make k false in
  let rec enum i =
    if i = k then (
      let ok = ref true in
      for a = 0 to k - 1 do
        if bits.(a) then
          for b = 0 to k - 1 do
            if poset_leq_id poset (a + 1) (b + 1) && not bits.(b) then
              ok := false
          done
      done;
      if !ok then (
        let snap = Array.copy bits in
        let world s =
          match poset_const_id poset s with
          | Some id -> snap.(id - 1)
          | None -> false in
        worlds := world :: !worlds))
    else (
      bits.(i) <- false;
      enum (i + 1);
      bits.(i) <- true;
      enum (i + 1)) in
  enum 0;
  !worlds

let brute_force_implies poset prem goal =
  let vars = VarSet.elements (VarSet.union (fvs_formula prem) (fvs_atom goal)) in
  let worlds = all_upsets poset in
  let env = Hashtbl.create 8 in
  List.for_all (fun world ->
      let rec assign = function
        | [] ->
          (not (check_formula_world world env prem))
          || check_atom_world world env goal
        | x :: rest ->
          Hashtbl.replace env x false;
          if not (assign rest) then false
          else (
            Hashtbl.replace env x true;
            assign rest) in
      assign vars) worlds

let tests = "LatticeLogic" >::: [

  "incremental poset validation and monotonicity" >:: (fun () ->
    let p0 = poset_exn [["A"]; ["B"]] in
    assert_bool "A declared" (poset_mem p0 "A");
    assert_bool "B declared" (poset_mem p0 "B");
    assert_bool "A and B incomparable"
      (not (poset_leq_term p0 (c "A") (c "B"))
       && not (poset_leq_term p0 (c "B") (c "A")));

    (* Disjoint extension is allowed. *)
    let p1 = extend_exn p0 [["C"; "D"]] in
    assert_bool "C <= D" (poset_leq_term p1 (c "C") (c "D"));
    assert_bool "A still declared" (poset_mem p1 "A");

    (* Repeated existing relation and self-edge are allowed. *)
    let p2 = extend_exn p1 [["C"; "D"]; ["A"; "A"]] in
    assert_bool "C <= D preserved" (poset_leq_term p2 (c "C") (c "D"));

    (* Fresh lower bound below two earlier incomparable constants is allowed. *)
    let p_sub = extend_exn p0 [["Sub"; "A"]; ["Sub"; "B"]] in
    assert_bool "Sub <= A" (poset_leq_term p_sub (c "Sub") (c "A"));
    assert_bool "Sub <= B" (poset_leq_term p_sub (c "Sub") (c "B"));
    assert_bool "A and B stay incomparable"
      (not (poset_leq_term p_sub (c "A") (c "B"))
       && not (poset_leq_term p_sub (c "B") (c "A")));

    (* Direct relation between earlier constants is rejected. *)
    (match extend_poset p0 [["A"; "B"]] with
     | Ok _ -> assert_failure "direct relation between earlier constants should be rejected"
     | Error _ -> ());

    (* Transitive bridge through a fresh constant is rejected. *)
    (match extend_poset p0 [["A"; "Mid"; "B"]] with
     | Ok _ -> assert_failure "transitive bridge between earlier constants should be rejected"
     | Error _ -> ());

    (* Cycle in initial or extended declaration is rejected. *)
    (match build_poset [["X"; "Y"]; ["Y"; "Z"]; ["Z"; "X"]] with
     | Ok _ -> assert_failure "cycle should be rejected"
     | Error _ -> ());
    (match extend_poset p1 [["D"; "C"]] with
     | Ok _ -> assert_failure "cycle across extension should be rejected"
     | Error _ -> ()));

  "negative facts, top/meet open-world semantics, and Relay satisfiability" >:: (fun () ->
    let p_single = poset_exn [["A"]] in
    (* Under [lattice A], [Top <= A] is satisfiable in P({A}) yet NOT entailed from true. *)
    assert_bool "Top <= A satisfiable under lattice A"
      (is_right (satisfiable ~poset:p_single [leq Top (c "A")]));
    assert_bool "Top <= A not entailed from true"
      (not (implies_atom ~poset:p_single empty_state (leq Top (c "A"))));
    assert_bool "A <= Bot unsatisfiable"
      (not (is_right (satisfiable ~poset:p_single [leq (c "A") Bot])));

    let p_ab = poset_exn [["A"]; ["B"]; ["C"]] in
    assert_bool "A <= B unsatisfiable"
      (not (is_right (satisfiable ~poset:p_ab [leq (c "A") (c "B")])));
    assert_bool "A <= B join C unsatisfiable (negative join fact)"
      (not (is_right (satisfiable ~poset:p_ab [leq (c "A") (join (c "B") (c "C"))])));
    (* A meet B <= Bot is satisfiable when no declared constant is below both,
       yet not entailed from true. *)
    assert_bool "A meet B <= Bot satisfiable"
      (is_right (satisfiable ~poset:p_ab [leq (meet (c "A") (c "B")) Bot]));
    assert_bool "A meet B <= Bot not entailed from true"
      (not (implies_atom ~poset:p_ab empty_state (leq (meet (c "A") (c "B")) Bot)));
    (* Adding [Sub <= A, Sub <= B] makes [A meet B <= Bot] unsatisfiable. *)
    let p_sub = extend_exn p_ab [["Sub"; "A"]; ["Sub"; "B"]] in
    assert_bool "A meet B <= Bot unsatisfiable after Sub <= A, Sub <= B"
      (not (is_right (satisfiable ~poset:p_sub [leq (meet (c "A") (c "B")) Bot])));

    (* Relay bowtie: Dev, Ops <= Lead, Sre has witness Dev join Ops. *)
    let relay = poset_exn [["Dev"; "Lead"]; ["Dev"; "Sre"]; ["Ops"; "Lead"]; ["Ops"; "Sre"]] in
    let relay_prem = [
      leq (c "Dev") (lv "e"); leq (c "Ops") (lv "e");
      leq (lv "e") (c "Lead"); leq (lv "e") (c "Sre");
    ] in
    assert_bool "Relay premise is satisfiable in distributive lattice"
      (is_right (satisfiable ~poset:relay relay_prem));
    with_lattice relay (fun () ->
        match find_witness ~poset:relay ~premise:[] ~scope:VarSet.empty
                ~hidden:[v "e"] relay_prem with
        | None -> assert_failure "expected lattice witness for Relay"
        | Some ws ->
          let w = List.assoc (v "e") ws in
          let sb = VarMap.singleton (v "e") (w, loc) in
          let inst = List.map (lsubst_atom sb) relay_prem in
          assert_bool "Relay witness satisfies premise"
            (implies_cnj ~poset:relay empty_state inst)));

  "exact SAT and implication match brute-force T_DL(P) oracle" >:: (fun () ->
    let posets = [
      empty_poset;
      poset_exn [["A"]];
      poset_exn [["Low"; "Mid"; "High"]];
      poset_exn [["A"]; ["B"]; ["C"]];
      poset_exn [["Lo"; "A"; "Hi"]; ["Lo"; "B"; "Hi"]];
      poset_exn [["Dev"; "Lead"]; ["Dev"; "Sre"]; ["Ops"; "Lead"]; ["Ops"; "Sre"]];
    ] in
    let rng = Random.State.make [| 26; 2026; 1208 |] in
    List.iter (fun poset ->
        let consts = Bot :: Top :: List.map c (poset_elements poset) in
        let vars = [lv "e"; lv "f"; lv "g"] in
        let atoms_pool = Array.of_list (vars @ consts) in
        let m = Array.length atoms_pool in
        let rec gen_term depth =
          if depth <= 0 || Random.State.int rng 2 = 0 then
            atoms_pool.(Random.State.int rng m)
          else
            let a = gen_term (depth - 1) and b = gen_term (depth - 1) in
            if Random.State.bool rng then join a b else meet a b in
        for _ = 1 to 60 do
          let k = 1 + Random.State.int rng 5 in
          let cnj = List.init k (fun _ ->
              let u = gen_term 2 and w = gen_term 2 in
              if Random.State.int rng 5 = 0 then eq u w else leq u w) in
          let expected_sat = brute_force_sat poset cnj in
          let actual_sat = is_right (satisfiable ~poset cnj) in
          assert_equal ~msg:"SAT vs brute-force T_DL(P)" expected_sat actual_sat;
          if actual_sat then (
            let st = satisfiable_exn ~poset cnj in
            let goal =
              let u = gen_term 2 and w = gen_term 2 in
              if Random.State.int rng 4 = 0 then eq u w else leq u w in
            let expected_imp = brute_force_implies poset cnj goal in
            let actual_imp = implies_atom ~poset st goal in
            assert_equal ~msg:"implication vs brute-force T_DL(P)" expected_imp actual_imp)
        done) posets);

  "exact project_exists vs project_consequences on pure bounds and complement" >:: (fun () ->
    let p = poset_exn [["A"]; ["B"]; ["C"]] in
    (* Pure bounds: a1 <= z, a2 <= z, z <= b eliminates z exactly. *)
    let cnj_pure = [
      leq (lv "e1") (lv "g"); leq (lv "e2") (lv "g"); leq (lv "g") (lv "f");
    ] in
    let surviving, projected = project_exists ~poset:p ~vars:(VarSet.singleton (v "g")) cnj_pure in
    assert_equal [] surviving;
    let st_proj = satisfiable_exn ~poset:p projected in
    assert_bool "e1 <= f implied" (implies_atom ~poset:p st_proj (leq (lv "e1") (lv "f")));
    assert_bool "e2 <= f implied" (implies_atom ~poset:p st_proj (leq (lv "e2") (lv "f")));

    (* Complement existential [exists h. e meet h <= Bot /\ Top <= e join h]:
       Not eliminable as a quantifier-free conjunction over distributive lattices! *)
    let comp = [
      leq (meet (lv "e") (lv "h")) Bot;
      leq Top (join (lv "e") (lv "h"));
    ] in
    let surv_c, proj_c = project_exists ~poset:p ~vars:(VarSet.singleton (v "h")) comp in
    assert_equal ~msg:"complement binder h must survive exact projection" [v "h"] surv_c;
    assert_bool "projected complement keeps h constraints"
      (VarSet.mem (v "h") (fvs_formula proj_c));
    let cons_c = project_consequences ~poset:p ~vars:(VarSet.singleton (v "h")) comp in
    assert_bool "consequence extraction eliminates h"
      (not (VarSet.mem (v "h") (fvs_formula cons_c)));
    assert_bool "no non-tautological consequence on e alone"
      (implies_cnj ~poset:p empty_state cons_c);
    (* No lattice-term witness exists for complement over universal e. *)
    assert_equal None
      (find_witness ~poset:p ~premise:[] ~scope:(VarSet.singleton (v "e"))
         ~hidden:[v "h"] comp));

  "diamond chain keeps one edge per resolved pair" >:: (fun () ->
    let p = poset_exn [] in
    (* Number the two arms before their common exit, in elimination order. *)
    let node i = v (Printf.sprintf "e%02d" i) in
    let term i = LVar (node i) in
    let diamonds = List.init 8 (fun i -> 3 * i) in
    let cnj = List.concat_map (fun i ->
        let arm j = [leq (term i) (term j); leq (term j) (term (i+3))] in
        arm (i+1) @ arm (i+2)) diamonds in
    let edges = ref (LatticeLogic.decompose_formula p cnj) in
    let eliminate i =
      let free, lowers, uppers = LatticeLogic.split_edges_on_var p (node i) !edges in
      edges := LatticeLogic.resolve_var_edges p free lowers uppers in
    let counts = List.map (fun i ->
        if i > 0 then eliminate i;
        eliminate (i+1);
        eliminate (i+2);
        List.length !edges) diamonds in
    (* One edge spans the prefix. Each untouched diamond has four edges. *)
    assert_equal ~printer:(fun ns -> String.concat ", " (List.map string_of_int ns))
      [29; 25; 21; 17; 13; 9; 5; 1] counts;
    let vars = VarSet.of_list (List.init 23 (fun i -> node (i+1))) in
    let expected = [leq (term 0) (term 24)] in
    assert_equal ([], expected) (project_exists ~poset:p ~vars cnj);
    assert_equal expected (project_consequences ~poset:p ~vars cnj));

  "diamond projection combines both arms and the direct edge's locations" >:: (fun () ->
    let p = poset_exn [] in
    let a = lv "e" and b = lv "f" in
    let arm z i =
      [Leq (a, z, point i); Leq (z, b, point (i+1))] in
    let direct = at_guard_use (point 6) (point 3) in
    let cnj = Leq (a, b, direct) :: (arm (lv "g") 1 @ arm (lv "h") 4) in
    let vars = VarSet.of_list [v "g"; v "h"] in
    let expected = [Leq (a, b, loc_union direct (loc_union (point 1) (point 5)))] in
    assert_equal ([], expected) (project_exists ~poset:p ~vars cnj);
    assert_equal expected (project_consequences ~poset:p ~vars cnj));

  "resolvents keep their order and merge a duplicate untouched edge" >:: (fun () ->
    let p = poset_exn [] in
    let z = v "z" in
    let a1 = lv "a1" and a2 = lv "a2" and b1 = lv "b1" and b2 = lv "b2" in
    let c = lv "c" and d = lv "d" in
    let cnj = [
      Leq (a1, LVar z, point 1); Leq (a2, LVar z, point 2);
      Leq (LVar z, b1, point 3); Leq (LVar z, b2, point 4);
      Leq (a1, b2, point 5); Leq (c, d, point 6);
    ] in
    let free, lowers, uppers =
      LatticeLogic.split_edges_on_var p z (LatticeLogic.decompose_formula p cnj) in
    let span i j = loc_union (point i) (point j) in
    (* Greedy pruning reads this order: the last lower bound first, each
       with the last upper bound first, then the untouched edges. The
       untouched copy of a1 ≤ b2 keeps the resolvent's place and adds its
       location. *)
    assert_equal
      [a2, b2, span 2 4; a2, b1, span 2 3;
       a1, b2, loc_union (span 1 4) (point 5); a1, b1, span 1 3;
       c, d, point 6]
      (LatticeLogic.resolve_var_edges p free lowers uppers));

  "disjelim join upper bound and meet lower bound" >:: (fun () ->
    let p = poset_exn [["Read"]; ["Write"]; ["Exn"]] in
    with_lattice p @@ fun () ->
    let q = make_q ~uni_v:(fun x -> x = v "e") () in
    let bvs = VarSet.singleton (v "e") in
    (* Join upper bound: (e <= Read) \/ (e <= Write) => e <= Read join Write,
       strictly stronger than Read join Write join Exn. *)
    let _, _, res_upper, _ = disjelim q ~target_vs:bvs ~preserve:bvs ~initstep:false [
        ([], [leq (lv "e") (c "Read")]);
        ([], [leq (lv "e") (c "Write")]);
      ] in
    let st_u = satisfiable_exn ~poset:p res_upper in
    assert_bool "disjelim entails e <= Read join Write"
      (implies_atom ~poset:p st_u (leq (lv "e") (join (c "Read") (c "Write"))));
    let st_bigger = satisfiable_exn ~poset:p
        [leq (lv "e") (join (join (c "Read") (c "Write")) (c "Exn"))] in
    assert_bool "strictly tighter than Read join Write join Exn"
      (not (implies_cnj ~poset:p st_bigger res_upper));

    (* Meet lower bound: (Read <= e) \/ (Write <= e) => Read meet Write <= e,
       strictly stronger than Bot <= e. *)
    let _, _, res_lower, _ = disjelim q ~target_vs:bvs ~preserve:bvs ~initstep:false [
        ([], [leq (c "Read") (lv "e")]);
        ([], [leq (c "Write") (lv "e")]);
      ] in
    let st_l = satisfiable_exn ~poset:p res_lower in
    assert_bool "disjelim entails Read meet Write <= e"
      (implies_atom ~poset:p st_l (leq (meet (c "Read") (c "Write")) (lv "e")));
    assert_bool "strictly stronger than Bot <= e"
      (not (implies_cnj ~poset:p empty_state res_lower)));

  "abduction reports clear flags when no branch has a goal" >:: (fun () ->
    let q = make_q () in
    match run_abd q ~bvs:VarSet.empty ~xbvs:[] ~upward_of:q.upward_of
            ~nonparam_vars:VarSet.empty ~discard:[] [(true, [], [], [])] with
    | Ok (ans, flags) ->
      assert_equal ([], []) ans;
      assert_bool "abduction failure flag is clear" (not flags.order_fail)
    | Error (exn, _) -> assert_failure ("unexpected error: " ^ Printexc.to_string exn));

  "negation_elim, abduction semantic dedup, separate_subst, holds, and converge" >:: (fun () ->
    let p = poset_exn [["IO"]; ["Exn"]; ["Net"]] in
    with_lattice p @@ fun () ->
    let e = v "e" and f = v "f" and e1 = v "e1" in
    let q = make_q ~uni_v:(fun x -> x = e || x = f) () in
    (* negation_elim: negating Net <= e yields maximal exclusion e <= IO join Exn. *)
    let neg_res = negation_elim q ~bvs:(VarSet.singleton e)
        ~upward_of:(fun _ _ -> true) ~verif_cns:[N.empty_state]
        [([leq (c "Net") (LVar e)], loc)] in
    assert_bool "negation_elim produces non-empty guard" (neg_res <> []);
    let st_neg = satisfiable_exn ~poset:p neg_res in
    assert_bool "guard implies e <= IO join Exn"
      (implies_atom ~poset:p st_neg (leq (LVar e) (join (c "IO") (c "Exn"))));
    assert_bool "guard contradicts Net <= e"
      (not (is_right (satisfiable ~poset:p ~state:st_neg [leq (c "Net") (LVar e)])));

    (* Abduction with semantically equivalent discard / premise terms. *)
    let bvs = VarSet.of_list [e; f] in
    let _, ans = abd q ~bvs ~xbvs:[] ~upward_of:(fun _ _ -> true)
        ~nonparam_vars:VarSet.empty ~discard:[]
        [(true, [], [], [
            leq (join (c "IO") (c "Exn")) (LVar e1);
            eq (LVar e1) (LVar e);
            leq (LVar e) (LVar f);
          ])] in
    assert_bool "abduction returns non-empty answer" (ans <> []);
    let st_best = satisfiable_exn ~poset:p ans in
    assert_bool "abduced answer entails IO join Exn <= e"
      (implies_atom ~poset:p st_best (leq (join (c "IO") (c "Exn")) (LVar e)));
    assert_bool "abduced answer entails e <= f"
      (implies_atom ~poset:p st_best (leq (LVar e) (LVar f)));

    (* separate_subst respects avoid and no_csts. *)
    let q_ord = make_q
        ~cmp_v:(fun a b ->
            if a = b then Same_quant
            else if a = e && b = e1 then Left_of
            else if a = e1 && b = e then Right_of
            else Same_quant)
        ~uni_v:(fun x -> x = e) () in
    let _, lsb, res =
      separate_subst q_ord ~avoid:(VarSet.singleton e) ~apply:true
        [eq (LVar e) (LVar e1); leq (c "IO") (LVar e1)] in
    assert_equal (Some (LVar e)) (VarMap.find_opt e1 lsb);
    assert_bool "IO <= e in residual" (List.exists (eq_atom (leq (c "IO") (LVar e))) res);

    (* Quantifier violation in holds. *)
    let st = holds q_ord VarSet.empty N.empty_state [eq (LVar e1) (LVar e)] in
    (try
       ignore (holds q_ord VarSet.empty st [leq (c "IO") (LVar e1)]);
       assert_failure "expected quantifier violation"
     with Terms.Contradiction (Lattice_sort, _, _, _) -> ());

    (* Monotone widening in converge keeps only atoms entailed by both states
       plus joined upper bounds. *)
    let c1 = [leq (c "IO") (LVar e); leq (LVar e) (join (c "IO") (c "Exn"))] in
    let c2 = [leq (c "IO") (LVar e); leq (LVar e) (join (c "IO") (c "Net"))] in
    let widened = converge q_ord ~initstep:false c1 c2 in
    let st_w = satisfiable_exn ~poset:p widened in
    assert_bool "common bound IO <= e kept"
      (implies_atom ~poset:p st_w (leq (c "IO") (LVar e)));
    assert_bool "joined upper bound e <= IO join Exn join Net kept"
      (implies_atom ~poset:p st_w (leq (LVar e) (join (join (c "IO") (c "Exn")) (c "Net"))));
    assert_bool "non-common upper bound e <= IO join Exn dropped"
      (not (implies_atom ~poset:p st_w (leq (LVar e) (join (c "IO") (c "Exn"))))));

  "normalize_term retains representative for mutually absorbing operands" >:: (fun () ->
    let p = empty_poset in
    let e = v "e" and f = v "f" and g = v "g" in
    (* Meet case: x = g ⊔ ((e ⊔ f) ⊓ (f ⊔ g)) and y = f ⊔ g satisfy
       synt_leq x y and synt_leq y x while normalizing to distinct ASTs. *)
    let y = join (LVar f) (LVar g) in
    let x = join (LVar g) (meet (join (LVar e) (LVar f)) y) in
    let show_t = Format.asprintf "%a" pr_term in
    let norm_m = normalize_term ~poset:p (meet x y) in
    assert_equal ~printer:show_t (normalize_term ~poset:p y) norm_m;
    (match satisfiable ~poset:p [eq (meet x y) Bot] with
     | Aux.Right _ -> ()
     | Aux.Left _ -> assert_failure "Meet (x, y) = Bot must be satisfiable");
    (* Dual join case: x' = g ⊓ ((e ⊓ f) ⊔ (f ⊓ g)) and y' = f ⊓ g. *)
    let y' = meet (LVar f) (LVar g) in
    let x' = meet (LVar g) (join (meet (LVar e) (LVar f)) y') in
    let norm_j = normalize_term ~poset:p (join x' y') in
    assert_equal ~printer:show_t (normalize_term ~poset:p y') norm_j;
    (match satisfiable ~poset:p [eq (join x' y') Top] with
     | Aux.Right _ -> ()
     | Aux.Left _ -> assert_failure "Join (x', y') = Top must be satisfiable"));

  "separate_subst with apply:false preserves compound equalities not encoded by lsb" >:: (fun () ->
    let p = empty_poset in
    set_lattice p;
    let e = v "e" and f = v "f" and g = v "g" and h = v "h" in
    let q = make_q () in
    let cnj = [eq (LVar e) (LVar f); eq (LVar f) (join (LVar g) (LVar h))] in
    let _, lsb, res = separate_subst q ~apply:false cnj in
    assert_equal (Some (LVar e)) (VarMap.find_opt f lsb);
    let lsb_loc = VarMap.map (fun t -> t, dummy_loc) lsb in
    let sb_eqs = VarMap.fold (fun x t acc -> eq (LVar x) t :: acc) lsb [] in
    assert_bool "sb_eqs @ residual must stay equivalent to original cnj"
      (equiv_formula ~poset:p (sb_eqs @ res) cnj);
    let applied_res = List.map (lsubst_atom lsb_loc) res in
    let st_res = satisfiable_exn ~poset:p applied_res in
    assert_bool "substituted residual must still entail e = g join h"
      (implies_atom ~poset:p st_res (eq (LVar e) (join (LVar g) (LVar h)))));

  "find_witness synthesizes 3-generator join and multi-layer closure witnesses" >:: (fun () ->
    let p = poset_exn [
        ["A"; "U"]; ["A"; "V"]; ["A"; "W"];
        ["B"; "U"]; ["B"; "V"]; ["B"; "W"];
        ["C"; "U"]; ["C"; "V"]; ["C"; "W"];
        ["X"];
      ] in
    set_lattice p;
    let h = v "h" in
    let req = [
      leq (c "A") (join (c "X") (LVar h));
      leq (c "B") (join (c "X") (LVar h));
      leq (c "C") (join (c "X") (LVar h));
      leq (meet (c "X") (LVar h)) (c "U");
      leq (meet (c "X") (LVar h)) (c "V");
      leq (meet (c "X") (LVar h)) (c "W");
    ] in
    (match find_witness ~premise:[] ~scope:VarSet.empty ~hidden:[h] req with
     | None -> assert_failure "expected 3-generator witness for h"
     | Some [(h', t)] ->
       assert_equal h h';
       let lsb = VarMap.singleton h (t, dummy_loc) in
       let st = satisfiable_exn ~poset:p [] in
       assert_bool "synthesized witness must satisfy all 6 mixed bounds"
         (implies_cnj ~poset:p st (List.map (lsubst_atom lsb) req))
     | Some _ -> assert_failure "expected single witness binding");
    (* Coupled 2-variable witness that bypasses try_direct_witness (both h1 and h2
       appear in every lower bound) and does not mention A ⊔ B ⊔ C in req2, so
       Step 2 must synthesize a 3-generator join via multi-layer closure. *)
    let p2 = poset_exn [
        ["A"; "U"]; ["A"; "V"]; ["B"; "U"]; ["B"; "V"]; ["C"; "U"]; ["C"; "V"];
        ["D"]; ["X"];
      ] in
    set_lattice p2;
    let h1 = v "h1" and h2 = v "h2" in
    let req2 = [
      leq (c "A") (join (join (LVar h1) (LVar h2)) (c "X"));
      leq (c "B") (join (join (LVar h1) (LVar h2)) (c "X"));
      leq (c "C") (join (join (LVar h1) (LVar h2)) (c "X"));
      leq (c "D") (join (join (LVar h1) (LVar h2)) (c "X"));
      leq (meet (c "X") (LVar h1)) (c "U");
      leq (meet (c "X") (LVar h1)) (c "V");
      leq (LVar h2) (c "D");
    ] in
    match find_witness ~premise:[] ~scope:VarSet.empty ~hidden:[h1; h2] req2 with
    | None -> assert_failure "expected coupled multi-layer closure witness (A ⊔ B ⊔ C, D)"
    | Some bindings ->
      let lsb = List.fold_left (fun m (x, t) -> VarMap.add x (t, dummy_loc) m)
          VarMap.empty bindings in
      let st = satisfiable_exn ~poset:p2 [] in
      assert_bool "coupled closure witness satisfies req2"
        (implies_cnj ~poset:p2 st (List.map (lsubst_atom lsb) req2)));

  "negation_elim finds joint multi-bound exclusions for guards like e meet f = Bot" >:: (fun () ->
    let p = poset_exn [["A"]] in
    set_lattice p;
    let e = v "e" and f = v "f" in
    let q = make_q () in
    let bvs = VarSet.of_list [e; f] in
    let verif_st = satisfiable_exn ~poset:p [eq (LVar e) (c "A"); eq (LVar f) (c "A")] in
    let verif_n = n_sat_exn [eq (LVar e) (c "A"); eq (LVar f) (c "A")] in
    let guard = [eq (meet (LVar e) (LVar f)) Bot] in
    let excl = negation_elim q ~bvs ~upward_of:(fun _ _ -> true)
        ~verif_cns:[verif_n] [(guard, dummy_loc)] in
    assert_bool "expected non-empty joint exclusion" (excl <> []);
    assert_bool "exclusion must contradict e meet f = Bot"
      (not (Aux.is_right (satisfiable ~poset:p (excl @ guard))));
    assert_bool "exclusion must preserve verif_st (e = f = A)"
      (Aux.is_right (satisfiable ~poset:p ~state:verif_st excl));
    let expected = [leq (c "A") (LVar e); leq (c "A") (LVar f)] in
    assert_bool "joint exclusion should be A <= e /\\ A <= f (not over-strengthened)"
      (equiv_formula ~poset:p excl expected));

  "find_witness exits immediately on unsat reqs and respects witness_pool_limit on 6+ generators" >:: (fun () ->
    let p6 = poset_exn [["A"]; ["B"]; ["C"]; ["D"]; ["E"]; ["F"]] in
    set_lattice p6;
    let h = v "h" and h1 = v "h1" and h2 = v "h2" and e = v "e" in
    (* 1. Unary unsatisfiable requirement on 6 incomparable constants: early SAT exit, 0 pool terms. *)
    assert_equal None
      (find_witness ~poset:p6 ~premise:[] ~scope:VarSet.empty ~hidden:[h]
         [leq (c "A") (LVar h); leq (LVar h) (c "B")]);
    assert_equal ~printer:string_of_int 0 !last_witness_pool_size;
    (* 2. Two-variable unsatisfiable requirement on 6 constants: early SAT exit, 0 pool terms. *)
    assert_equal None
      (find_witness ~poset:p6 ~premise:[] ~scope:VarSet.empty ~hidden:[h1; h2]
         [leq (meet (LVar h1) (LVar h2)) Bot; leq (c "A") (LVar h1); leq (c "A") (LVar h2)]);
    assert_equal ~printer:string_of_int 0 !last_witness_pool_size;
    (* 3. Satisfiable-yet-unwitnessable Boolean complement on 6 constants + scope var e
       (7 free generators): closure hits witness_pool_limit and returns None cleanly. *)
    assert_equal None
      (find_witness ~poset:p6 ~premise:[] ~scope:(VarSet.singleton e) ~hidden:[h]
         [leq Top (join (LVar e) (LVar h)); leq (meet (LVar e) (LVar h)) Bot]);
    assert_equal ~printer:string_of_int !witness_pool_limit !last_witness_pool_size);

  "abduction prefers parameter variables over nonparam_vars and equality-preserving bounds over strict jumps" >:: (fun () ->
    let p = poset_exn [["A"]; ["B"]] in
    with_lattice p @@ fun () ->
    let e1 = v "e1" and e2 = v "e2" and e2_loc = v "e2_loc" and f_np = v "f_np" in
    let q = make_q ~uni_v:(fun x -> x = e1 || x = e2 || x = f_np) () in
    let bvs = VarSet.of_list [e1; e2; f_np] in
    (* Equality-preserving rewrite [A <= e2] beats strict jump [e1 <= e2]. *)
    let _, ans_rot = abd q ~bvs ~xbvs:[] ~upward_of:(fun _ _ -> true)
        ~nonparam_vars:VarSet.empty ~discard:[]
        [(true, [], [leq (c "A") (LVar e1); eq (LVar e2_loc) (LVar e2)],
          [leq (c "A") (LVar e2_loc)])] in
    assert_bool "abduced A <= e2" (List.exists (eq_atom (leq (c "A") (LVar e2))) ans_rot);
    assert_bool "did not over-strengthen to e1 <= e2"
      (not (List.exists (eq_atom (leq (LVar e1) (LVar e2))) ans_rot));
    (* Parameter variable [e2] beats [nonparam_vars] variable [f_np] when both are
       equal to [e2_loc] in the premise. *)
    let _, ans_np = abd q ~bvs ~xbvs:[] ~upward_of:(fun _ _ -> true)
        ~nonparam_vars:(VarSet.singleton f_np) ~discard:[]
        [(true, [], [eq (LVar e2_loc) (LVar f_np); eq (LVar e2_loc) (LVar e2)],
          [leq (c "A") (LVar e2_loc)])] in
    assert_bool "abduced parameter bound A <= e2"
      (List.exists (eq_atom (leq (c "A") (LVar e2))) ans_np);
    assert_bool "avoided nonparam bound A <= f_np"
      (not (List.exists (eq_atom (leq (c "A") (LVar f_np))) ans_np)));

  "implies_projected and specializes_rigid handle fresh vars and complements" >:: (fun () ->
    let p = poset_exn [["P"; "Q"]] in
    with_lattice p @@ fun () ->
    let e1 = v "e1" and e2 = v "e2" and e_rig = v "e_rig"
    and e_app = v "e_app" and f_app = v "f_app" in
    let st1 = satisfiable_exn [leq (LVar e1) (c "P")] in
    let st_eq = satisfiable_exn ~state:st1
        [eq (LVar e1) (LVar e2); leq (LVar e2) (c "P")] in
    let st_str = satisfiable_exn ~state:st1
        [eq (LVar e1) (LVar e2); eq (LVar e2) Bot] in
    let st_comp = satisfiable_exn ~state:st1
        [eq (meet (LVar e1) (LVar e2)) Bot; eq (join (LVar e1) (LVar e2)) Top] in
    assert_bool "equivalent projected bound is implied"
      (implies_projected ~keep_vars:(VarSet.singleton e1) st1 st_eq);
    assert_bool "strictly stronger projected bound is not implied"
      (not (implies_projected ~keep_vars:(VarSet.singleton e1) st1 st_str));
    assert_bool "uneliminable complement stays conservative"
      (not (implies_projected ~keep_vars:(VarSet.singleton e1) st1 st_comp));
    let is_rigid x = x = e_rig in
    let can_elim r w = r = e_rig && (w = e_app || w = f_app) in
    let cnj_poly = [eq (LVar e_rig) (LVar e_app)] in
    let st_poly = satisfiable_exn cnj_poly in
    let cnj_spec = [eq (LVar e_rig) (LVar e_app); leq (LVar e_app) (c "P")] in
    let st_spec = satisfiable_exn cnj_spec in
    let cnj_need_comp =
      [eq (LVar e_rig) (LVar e_app);
       eq (meet (LVar e_app) (LVar f_app)) Bot;
       eq (join (LVar e_app) (LVar f_app)) Top] in
    let st_need_comp = satisfiable_exn cnj_need_comp in
    assert_bool "eliminating local app var does not specialize rigid witness"
      (not (specializes_rigid ~is_rigid ~can_elim empty_state cnj_poly st_poly));
    assert_bool "pinned app var stays rejected as witness escape"
      (specializes_rigid ~is_rigid ~can_elim:(fun _ _ -> false)
         empty_state cnj_poly st_poly);
    assert_bool "constraining local app var still specializes rigid witness"
      (specializes_rigid ~is_rigid ~can_elim empty_state cnj_spec st_spec);
    assert_bool "uneliminable complement requirement still specializes rigid witness"
      (specializes_rigid ~is_rigid ~can_elim empty_state cnj_need_comp st_need_comp);
    let st_alias = satisfiable_exn [eq (LVar e_rig) (LVar e1)] in
    let cnj_via_rig = [leq (LVar e_rig) (c "P")] in
    let st_via_rig = satisfiable_exn ~state:st_alias cnj_via_rig in
    let cnj_via_vis = [leq (LVar e1) (c "P")] in
    let st_via_vis = satisfiable_exn ~state:st_alias cnj_via_vis in
    assert_bool "alias-derived bound cannot justify specializing rigid witness"
      (specializes_rigid ~is_rigid ~can_elim st_alias cnj_via_rig st_via_rig);
    assert_bool "explicit non-rigid bound justifies derived bound on rigid witness"
      (not (specializes_rigid ~is_rigid ~can_elim st_alias cnj_via_vis st_via_vis));
    (* Retained alias specialization (PR #572 thread 4896788003): when
       projection substitutes e_app := e1, the resulting e1 <= P is still
       caught through the retained alias e1 = e_rig. *)
    let st_ret_alias = satisfiable_exn
        [eq (LVar e_app) (LVar e1); eq (LVar e_app) (LVar e_rig)] in
    let cnj_ret_alias = [leq (LVar e_app) (c "P"); eq (LVar e_rig) (LVar e_app)] in
    let st_ret_alias_ext = satisfiable_exn ~state:st_ret_alias cnj_ret_alias in
    assert_bool "retained alias catches rigid specialization after projection"
      (specializes_rigid ~is_rigid ~can_elim st_ret_alias cnj_ret_alias
         st_ret_alias_ext);
    (* Incoming complement witness f_rig justifies calling need_comp on e_rig,
       and repeated complement premises project cleanly via find_witness. *)
    let f_rig = v "f_rig" in
    let st_comp_prem = satisfiable_exn
        [eq (meet (LVar e_rig) (LVar f_rig)) Bot;
         eq (join (LVar e_rig) (LVar f_rig)) Top] in
    let st_comp_ext = satisfiable_exn ~state:st_comp_prem cnj_need_comp in
    let is_rigid_comp x = x = e_rig || x = f_rig in
    let can_elim_comp _ w = w = e_app || w = f_app in
    assert_bool "incoming complement witness justifies callee complement obligation"
      (not (specializes_rigid ~is_rigid:is_rigid_comp ~can_elim:can_elim_comp
              st_comp_prem cnj_need_comp st_comp_ext));
    assert_bool "repeated complement premise projects via incoming witness"
      (implies_projected ~keep_vars:(VarSet.of_list [e_rig; f_rig])
         st_comp_prem st_comp_ext);
    (* Complement obligation on visible e1 (e_rig <= e1) is independent of
       e_rig, while requiring a complement of e_rig itself stays rejected. *)
    let st_le_vis = satisfiable_exn [leq (LVar e_rig) (LVar e1)] in
    let cnj_comp_vis =
      [eq (LVar e1) (LVar e_app);
       eq (meet (LVar e_app) (LVar f_app)) Bot;
       eq (join (LVar e_app) (LVar f_app)) Top] in
    let st_le_vis_ok = satisfiable_exn ~state:st_le_vis cnj_comp_vis in
    let st_le_vis_bad = satisfiable_exn ~state:st_le_vis cnj_need_comp in
    assert_bool "independent complement on visible index does not specialize rigid witness"
      (not (specializes_rigid ~is_rigid ~can_elim st_le_vis cnj_comp_vis st_le_vis_ok));
    assert_bool "subsequent no-op step preserves previously admitted visible complement witness"
      (not (specializes_rigid ~is_rigid ~can_elim
              st_le_vis_ok [leq (LVar e_rig) (LVar e1)] st_le_vis_ok));
    (* Shared complement witness: e_rig /\ f_app <= P follows from e_rig <= e1
       and e1 /\ f_app = Bot, while e_rig \/ f_app = Top stays rejected. *)
    let e_app2 = v "e_app2" and f_app2 = v "f_app2" in
    let can_elim_ext _ w = w = e_app || w = f_app || w = e_app2 || w = f_app2 in
    let cnj_shared_ok =
      [eq (LVar e1) (LVar e_app);
       eq (meet (LVar e_app) (LVar f_app)) Bot;
       eq (join (LVar e_app) (LVar f_app)) Top;
       eq (LVar e_rig) (LVar e_app2);
       leq (meet (LVar e_app2) (LVar f_app)) (c "P")] in
    let st_shared_ok = satisfiable_exn ~state:st_le_vis cnj_shared_ok in
    let cnj_shared_bad =
      [eq (LVar e1) (LVar e_app);
       eq (meet (LVar e_app) (LVar f_app)) Bot;
       eq (join (LVar e_app) (LVar f_app)) Top;
       eq (LVar e_rig) (LVar e_app2);
       eq (join (LVar e_app2) (LVar f_app)) Top] in
    let st_shared_bad = satisfiable_exn ~state:st_le_vis cnj_shared_bad in
    assert_bool "shared complement witness justifies e_rig /\\ f_app <= P"
      (not (specializes_rigid ~is_rigid ~can_elim:can_elim_ext
              st_le_vis cnj_shared_ok st_shared_ok));
    assert_bool "shared complement witness still rejects e_rig \\/ f_app = Top"
      (specializes_rigid ~is_rigid ~can_elim:can_elim_ext
         st_le_vis cnj_shared_bad st_shared_bad);
    (* Reuse across body steps: st_le_vis_ok supplies e1 as complement of
       f_app, so calling need_comp on f_app in a later step succeeds. *)
    let cnj_reuse =
      [eq (LVar f_app) (LVar e_app2);
       eq (meet (LVar e_app2) (LVar f_app2)) Bot;
       eq (join (LVar e_app2) (LVar f_app2)) Top] in
    let st_reuse = satisfiable_exn ~state:st_le_vis_ok cnj_reuse in
    assert_bool "reusing returned complement across body steps is witnessed by e1"
      (not (specializes_rigid ~is_rigid ~can_elim:can_elim_ext
              st_le_vis_ok cnj_reuse st_reuse));
    assert_bool "complement on rigid witness under e_rig <= e1 stays rejected"
      (specializes_rigid ~is_rigid ~can_elim st_le_vis cnj_need_comp st_le_vis_bad);
    (* Prior st1 local alias: a copy of visible e1 (or visible join e1 \/ e2)
       keeps visibility across steps while a copy of rigid e_rig stays rejected. *)
    let e_copy = v "e_copy" in
    let can_elim_copy _ w =
      w = e_copy || w = e_app || w = f_app || w = e_app2 || w = f_app2 in
    let st_copy_vis = satisfiable_exn
        [leq (LVar e_rig) (LVar e1); eq (LVar e_copy) (LVar e1)] in
    let st_copy_join = satisfiable_exn
        [leq (LVar e_rig) (LVar e1); eq (LVar e_copy) (join (LVar e1) (LVar e2))] in
    let st_copy_rig = satisfiable_exn
        [leq (LVar e_rig) (LVar e1); eq (LVar e_copy) (LVar e_rig)] in
    let cnj_comp_copy =
      [eq (LVar e_copy) (LVar e_app);
       eq (meet (LVar e_app) (LVar f_app)) Bot;
       eq (join (LVar e_app) (LVar f_app)) Top] in
    let st_copy_vis_ext = satisfiable_exn ~state:st_copy_vis cnj_comp_copy in
    let st_copy_join_ext = satisfiable_exn ~state:st_copy_join cnj_comp_copy in
    let st_copy_rig_ext = satisfiable_exn ~state:st_copy_rig cnj_comp_copy in
    assert_bool "prior local copy of visible index keeps visibility across steps"
      (not (specializes_rigid ~is_rigid ~can_elim:can_elim_copy
              st_copy_vis cnj_comp_copy st_copy_vis_ext));
    assert_bool "prior local copy of visible join keeps visibility across steps"
      (not (specializes_rigid ~is_rigid ~can_elim:can_elim_copy
              st_copy_join cnj_comp_copy st_copy_join_ext));
    assert_bool "prior local copy of rigid witness stays rejected across steps"
      (specializes_rigid ~is_rigid ~can_elim:can_elim_copy
         st_copy_rig cnj_comp_copy st_copy_rig_ext);
    (* Unrelated prior local variable (PR #572 thread 4897295582) and
       rigid-equated fresh variable (thread 4897295575). *)
    let st_unrel = satisfiable_exn
        [leq (LVar e_rig) (LVar e1); leq (LVar e_app) (c "P")] in
    let cnj_unrel = [eq (LVar e_app) Bot] in
    let st_unrel_ext = satisfiable_exn ~state:st_unrel cnj_unrel in
    assert_bool "refining unrelated prior local does not specialize rigid witness"
      (not (specializes_rigid ~is_rigid ~can_elim st_unrel cnj_unrel st_unrel_ext));
    let cnj_prov_eq =
      [eq (LVar e_rig) (LVar e_app); eq (LVar e1) (LVar e_app);
       leq (LVar e_app) (c "P")] in
    let st_prov_eq = satisfiable_exn ~state:st_alias cnj_prov_eq in
    assert_bool "consequence derived via rigid-equated fresh var stays rejected"
      (specializes_rigid ~is_rigid ~can_elim st_alias cnj_prov_eq st_prov_eq));

  "#598: specializes_rigid across lattice bounds" >::: (
    let poset = poset_exn [["P"; "Q"]] in
    let e = lv "e" and f = lv "f" and g = lv "g" in
    let a = lv "e_app" and b = lv "f_app" in
    let is_rigid x = x = v "e" in
    let can_elim _ x = x <> v "f" && not (is_rigid x) in
    let case name premise req expected =
      name >:: (fun () ->
        let st1 = satisfiable_exn ~poset premise in
        let st2 = satisfiable_exn ~poset ~state:st1 req in
        assert_equal ~printer:string_of_bool expected
          (specializes_rigid ~poset ~is_rigid ~can_elim st1 req st2)) in
    let visible = [leq e f; leq f g] and hidden = [leq e f; leq e g] in
    let comp = [eq g a; eq (meet a b) Bot; eq (join a b) Top] in
    let use_p = [eq g a; leq a (c "P")] in
    [
      case "complement above a visible bound" visible comp false;
      case "complement above a hidden bound" hidden comp true;
      case "visible interval" (leq g (c "Q") :: visible) use_p false;
      case "hidden interval" (leq e (c "Q") :: leq g (c "Q") :: hidden) use_p true;
      case "a visible alias of a rigid cannot shield a local"
        [eq e f; leq f g] use_p true;
      case "a visible operand does not hide a rigid operand"
        [leq (meet e f) g] use_p true;
    ]);

  "#349: LatticeLogic.find_witness and SearchConfig.find_lattice_witness controls" >:: (fun () ->
    let p6 = poset_exn [["A"]; ["B"]; ["C"]; ["D"]; ["E"]; ["F"]] in
    let e = v "e" and h = v "h" in
    (* Direct LatticeLogic.find_witness respects explicit pool_limit and callback. *)
    let reported = ref (-1) in
    assert_equal None
      (LatticeLogic.find_witness ~pool_limit:12 ~search_steps:64
         ~on_pool_size:(fun n -> reported := n)
         p6 ~premise:[] ~scope:(VarSet.singleton e) ~hidden:[h]
         [leq Top (join (LVar e) (LVar h)); leq (meet (LVar e) (LVar h)) Bot]);
    assert_equal ~printer:string_of_int 12 !reported;
    (* SearchConfig.find_lattice_witness honors witness_pool_limit and resets
       last_witness_pool_size to 0 on early unsatisfiable return. *)
    let saved_limit = !SearchConfig.witness_pool_limit
    and saved_size = !SearchConfig.last_witness_pool_size in
    Fun.protect ~finally:(fun () ->
        SearchConfig.witness_pool_limit := saved_limit;
        SearchConfig.last_witness_pool_size := saved_size) (fun () ->
        SearchConfig.witness_pool_limit := 16;
        assert_equal None
          (SearchConfig.find_lattice_witness ~poset:p6 ~premise:[]
             ~scope:(VarSet.singleton e) ~hidden:[h]
             [leq Top (join (LVar e) (LVar h)); leq (meet (LVar e) (LVar h)) Bot]);
        assert_equal ~printer:string_of_int 16 !SearchConfig.last_witness_pool_size;
        (* Early unsat resets last_witness_pool_size from 16 back to 0. *)
        assert_equal None
          (SearchConfig.find_lattice_witness ~poset:p6 ~premise:[]
             ~scope:VarSet.empty ~hidden:[h]
             [leq (c "A") (LVar h); leq (LVar h) (c "B")]);
        assert_equal ~printer:string_of_int 0 !SearchConfig.last_witness_pool_size));
]
