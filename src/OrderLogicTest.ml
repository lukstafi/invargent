(** Order sort operations tests for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013-2026
*)
open OUnit

open Aux
open Defs
open OrderDefs
open Invargent_search

module N = SearchWiring.Native_order_sort

let empty_state = OrderLogic.empty_state
let satisfiable ?(poset = current_order ()) ?search ?state f =
  OrderLogic.satisfiable poset ?search ?state f
let satisfiable_exn ?(poset = current_order ()) ?search ?state f =
  OrderLogic.satisfiable_exn poset ?search ?state f
let implies_cnj ?(poset = current_order ()) st f =
  OrderLogic.implies_cnj poset st f
let has_finite_model = OrderLogic.has_finite_model
let separate_subst q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply f =
  OrderLogic.separate_subst (current_order ()) q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply f
let n_sat_exn f =
  match N.satisfiable f with Right st -> st | Left exn -> raise exn

let holds q avs st f = N.holds q avs st f
let abductive_holds q ~bvs st f = N.abductive_holds q ~bvs st f
let negation_elim q ~bvs ~upward_of ~verif_cns negs =
  N.negation_elim q ~bvs ~upward_of ~verif_cns negs
let disjelim q ~target_vs ~preserve ~initstep brs =
  match N.disjelim q ~target_vs ~preserve ~bvs:VarSet.empty ~param_bvs:VarSet.empty
          ~guess:false ~initstep brs with
  | Ok r -> r
  | Error (exn, _) -> raise exn
let converge q ~initstep c1 c2 = N.converge q ~initstep c1 c2
let find_witness ?(poset = current_order ()) ~premise ~scope ~hidden req =
  OrderLogic.find_witness poset ~premise ~scope ~hidden req
let implies_projected = OrderLogic.implies_projected
let specializes_rigid = OrderLogic.specializes_rigid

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
let v name = VNam (Order_sort, name)
let ov name = OVar (v name)
let c name = Const name
let leq a b = Leq (a, b, loc)
let eq a b = Eq (a, b, loc)

let cmp_v _ _ = Same_quant
let make_q ?(cmp_v = cmp_v) ?(uni_v = fun _ -> false) () =
  { cmp_v; uni_v; same_as = (fun _ _ -> ()); checkpoint = (fun () () -> ());
    upward_of = (fun _ _ -> false); b_renaming = (fun _ -> VarMap.empty) }

let q = make_q ~uni_v:(fun x -> x = v "ox" || x = v "oy") ()

let poset_exn chains =
  match build_poset chains with
  | Ok p -> p
  | Error msg -> assert_failure ("build_poset failed: " ^ msg)

(* Brute-force finite-domain oracle for small constraints. *)
let brute_force_sat poset cnj =
  let vars = VarSet.elements (fvs_formula cnj) in
  let n = poset_size poset in
  let env = Hashtbl.create 8 in
  let eval = function
    | Bot -> 0
    | Top -> n - 1
    | Const s ->
      (match poset_const_id poset s with Some id -> id | None -> assert false)
    | OVar x -> Hashtbl.find env x in
  let check () =
    List.for_all (function
        | Leq (a, b, _) -> poset_leq_id poset (eval a) (eval b)
        | Eq (a, b, _) -> eval a = eval b) cnj in
  let rec assign = function
    | [] -> check ()
    | x :: rest ->
      let rec try_id i =
        if i >= n then false
        else (
          Hashtbl.replace env x i;
          if assign rest then true else try_id (i + 1)) in
      try_id 0 in
  assign vars

let tests = "OrderLogic" >::: [

  "poset construction, validation, and lattice detection" >:: (fun () ->
    let diamond = poset_exn [["Lo"; "A"; "Hi"]; ["Lo"; "B"; "Hi"]] in
    assert_bool "diamond is a lattice" (poset_is_lattice diamond);
    assert_bool "Lo <= Hi by transitivity" (poset_leq_term diamond (c "Lo") (c "Hi"));
    assert_bool "A and B incomparable"
      (not (poset_leq_term diamond (c "A") (c "B")) &&
       not (poset_leq_term diamond (c "B") (c "A")));
    assert_bool "Bot <= every element" (poset_leq_term diamond Bot (c "Lo"));
    assert_bool "every element <= Top" (poset_leq_term diamond (c "Hi") Top);

    let iso = poset_exn [["Solo"]; ["A"; "B"]; ["A"; "B"]] in
    assert_bool "isolated element declared" (poset_mem iso "Solo");
    assert_bool "repeated edges accepted" (poset_leq_term iso (c "A") (c "B"));

    let relay = poset_exn [["A"; "C"]; ["A"; "D"]; ["B"; "C"]; ["B"; "D"]] in
    assert_bool "bowtie is not a lattice" (not (poset_is_lattice relay));

    (match build_poset [["A"; "B"]; ["B"; "C"]; ["C"; "A"]] with
     | Ok _ -> assert_failure "cycle should be rejected"
     | Error _ -> ());

    (* Repeated self-edge [A <= A] is reflexive, not a cycle between distinct names. *)
    let self = poset_exn [["A"; "A"]] in
    assert_bool "self-edge keeps element" (poset_mem self "A"));

  "OrderClosure reachability, locations, and projection" >:: (fun () ->
    let p = poset_exn [["Lo"; "Mid"; "Hi"]] in
    let loc1 = { dummy_loc with
                 beg_pos = { Lexing.dummy_pos with pos_lnum = 1; pos_cnum = 10 };
                 end_pos = { Lexing.dummy_pos with pos_lnum = 1; pos_cnum = 15 } } in
    let loc2 = { dummy_loc with
                 beg_pos = { Lexing.dummy_pos with pos_lnum = 2; pos_cnum = 20 };
                 end_pos = { Lexing.dummy_pos with pos_lnum = 2; pos_cnum = 25 } } in
    let module Cl = OrderClosure.Make (struct
      type t = OrderDefs.term
      type poset = OrderDefs.poset
      let compare = Stdlib.compare
      let bot = OrderDefs.Bot
      let top = OrderDefs.Top
      let is_const = OrderDefs.poset_term_const_id
      let const_leq = OrderDefs.poset_leq_id
      let const_of_id = OrderDefs.poset_term_of_id
      let const_count = OrderDefs.poset_size
      let describe t = Format.asprintf "%a" OrderDefs.pr_term t
    end) in
    let st = match Cl.close p [(ov "o1", ov "q", loc1); (ov "q", ov "p1", loc2)] with
      | Ok st -> st
      | Error (msg, _) -> assert_failure msg in
    assert_bool "transitivity implies o1 <= p1" (Cl.implies_leq st (ov "o1") (ov "p1"));
    assert_bool "reverse not implied" (not (Cl.implies_leq st (ov "p1") (ov "o1")));
    let path_loc = Cl.edge_loc st (ov "o1") (ov "p1") in
    assert_equal 1 path_loc.beg_pos.Lexing.pos_lnum;
    assert_equal 2 path_loc.end_pos.Lexing.pos_lnum;

    (* Non-tautological variable elimination: o1, o2 <= q <= p1, p2 *)
    let st2 = match Cl.close p [
        (ov "o1", ov "q", loc); (ov "o2", ov "q", loc);
        (ov "q", ov "p1", loc); (ov "q", ov "p2", loc)] with
      | Ok st -> st
      | Error (msg, _) -> assert_failure msg in
    let eqs, leqs = Cl.project ~keep:(fun t -> t <> ov "q") st2 in
    assert_equal [] eqs;
    let pairs = List.map (fun (a, b, _) -> a, b) leqs in
    List.iter (fun pair ->
        assert_bool "cross-inequality preserved" (List.mem pair pairs))
      [(ov "o1", ov "p1"); (ov "o1", ov "p2"); (ov "o2", ov "p1"); (ov "o2", ov "p2")];
    assert_bool "reverse not generated" (not (List.mem (ov "p1", ov "o1") pairs));

    (* Cycle between distinct constants is rejected. *)
    match Cl.close p [(c "Hi", ov "o", loc); (ov "o", c "Lo", loc)] with
    | Ok _ -> assert_failure "Hi <= o <= Lo should contradict"
    | Error _ -> ());

  "Relay gap: closure-only misses contradiction, finite search catches it" >:: (fun () ->
    let relay = poset_exn [["A"; "C"]; ["A"; "D"]; ["B"; "C"]; ["B"; "D"]] in
    let shared = poset_exn [["A"; "M"; "C"]; ["A"; "M"; "D"]; ["B"; "M"; "C"]; ["B"; "M"; "D"]] in
    let cnj = [leq (c "A") (ov "o"); leq (c "B") (ov "o");
               leq (ov "o") (c "C"); leq (ov "o") (c "D")] in
    assert_bool "closure-only accepts Relay premise"
      (is_right (satisfiable ~poset:relay ~search:false cnj));
    assert_bool "finite search rejects Relay premise"
      (not (is_right (satisfiable ~poset:relay cnj)));
    assert_bool "Shared twin is satisfiable"
      (is_right (satisfiable ~poset:shared cnj)));

  "exact finite-domain SAT matches brute-force oracle on generated constraints" >:: (fun () ->
    let posets = [
      poset_exn [["A"; "C"]; ["A"; "D"]; ["B"; "C"]; ["B"; "D"]];
      poset_exn [["A"; "C"]; ["A"; "D"]; ["B"; "C"]; ["B"; "E"]; ["F"; "D"]; ["F"; "E"]];
      poset_exn [["Lo"; "A"; "Hi"]; ["Lo"; "B"; "Hi"]];
      poset_exn [["X"; "Y"]; ["Z"]];
    ] in
    let rng = Random.State.make [| 28; 2026; 1207 |] in
    List.iter (fun poset ->
        let consts = List.init (poset_size poset) (poset_term_of_id poset) in
        let vars = [ov "o1"; ov "o2"; ov "o3"] in
        let terms = Array.of_list (vars @ consts) in
        let m = Array.length terms in
        for _ = 1 to 60 do
          let k = 1 + Random.State.int rng 7 in
          let cnj = List.init k (fun _ ->
              let u = terms.(Random.State.int rng m) in
              let w = terms.(Random.State.int rng m) in
              if Random.State.int rng 5 = 0 then eq u w else leq u w) in
          let expected = brute_force_sat poset cnj in
          let actual_default = is_right (satisfiable ~poset cnj) in
          let actual_forced = has_finite_model ~force_search:true poset cnj in
          assert_equal ~msg:"SAT vs brute-force" expected actual_default;
          assert_equal ~msg:"forced search vs brute-force" expected actual_forced
        done) posets);

  "diamond closure-incompleteness: implies_cnj stays with closure" >:: (fun () ->
    let diamond = poset_exn [["Lo"; "A"; "Hi"]; ["Lo"; "B"; "Hi"]] in
    let prem = [leq (c "Lo") (ov "o"); leq (ov "o") (c "A"); leq (ov "o") (c "B")] in
    (* Every finite-domain assignment maps [o] to [Lo], yet closure does not derive [o <= Lo]. *)
    assert_bool "premise is satisfiable" (is_right (satisfiable ~poset:diamond prem));
    let st = satisfiable_exn ~poset:diamond prem in
    assert_bool "closure implies Lo <= o" (implies_cnj ~poset:diamond st [leq (c "Lo") (ov "o")]);
    assert_bool "closure declines o <= Lo" (not (implies_cnj ~poset:diamond st [leq (ov "o") (c "Lo")]));
    assert_bool "closure declines o = Lo" (not (implies_cnj ~poset:diamond st [eq (ov "o") (c "Lo")])));

  "separate_subst respects avoid, keep, keep_uni, and no_csts" >:: (fun () ->
    let p = poset_exn [["Low"; "High"]] in
    with_order p @@ fun () ->
    let q_ord = make_q
        ~cmp_v:(fun a b ->
            if a = b then Same_quant
            else if a = v "o1" && b = v "o2" then Left_of
            else if a = v "o2" && b = v "o1" then Right_of
            else Same_quant)
        ~uni_v:(fun x -> x = v "o1") () in
    (* When o1 is avoided/universal and o2 is existential, orient o2 -> o1. *)
    let _, osb, res =
      separate_subst q_ord ~avoid:(VarSet.singleton (v "o1")) ~apply:true
        [eq (ov "o1") (ov "o2"); leq (c "Low") (ov "o2")] in
    assert_equal (Some (ov "o1")) (VarMap.find_opt (v "o2") osb);
    assert_equal None (VarMap.find_opt (v "o1") osb);
    assert_bool "Low <= o1 in residual" (List.exists (eq_atom (leq (c "Low") (ov "o1"))) res);

    (* When both variables are avoided, equality stays in residual. *)
    let _, osb2, res2 =
      separate_subst q_ord ~avoid:(VarSet.of_list [v "o1"; v "o2"]) ~apply:false
        [eq (ov "o1") (ov "o2")] in
    assert_bool "no substitution when both avoided" (VarMap.is_empty osb2);
    assert_bool "forbidden equality retained" (List.exists (eq_atom (eq (ov "o1") (ov "o2"))) res2);

    (* With no_csts=true, o2 = Low stays in residual instead of substituting Low. *)
    let _, osb3, res3 =
      separate_subst q_ord ~no_csts:true ~apply:true [eq (ov "o2") (c "Low")] in
    assert_bool "no constant substitution with no_csts" (VarMap.is_empty osb3);
    assert_bool "constant equation retained" (List.exists (eq_atom (eq (ov "o2") (c "Low"))) res3));

  "holds and abductive_holds enforce quantifier order and extract bvs atoms" >:: (fun () ->
    let p = poset_exn [["Low"; "Mid"; "High"]] in
    with_order p @@ fun () ->
    let o = v "o" and o1 = v "o1" in
    let q_ord = make_q
        ~cmp_v:(fun a b ->
            if a = b then Same_quant
            else if a = o && b = o1 then Left_of
            else if a = o1 && b = o then Right_of
            else Same_quant)
        ~uni_v:(fun x -> x = o) () in
    (* Quantifier violation: o1 = o and Mid <= o1 constrains universal o not in avs. *)
    let st = holds q_ord VarSet.empty N.empty_state [eq (OVar o1) (OVar o)] in
    (try
       ignore (holds q_ord VarSet.empty st [leq (c "Mid") (OVar o1)]);
       assert_failure "expected quantifier violation"
     with Terms.Contradiction (Order_sort, _, _, _) -> ());
    (* abductive_holds extracts Mid <= o when o is in bvs. *)
    let st_a, more1 = abductive_holds q_ord ~bvs:(VarSet.singleton o) N.empty_state
        [eq (OVar o1) (OVar o)] in
    assert_equal [] more1;
    let _, more2 = abductive_holds q_ord ~bvs:(VarSet.singleton o) st_a
        [leq (c "Mid") (OVar o1)] in
    assert_bool "extracted Mid <= o" (List.exists (eq_atom (leq (c "Mid") (OVar o))) more2));

  "abduction reports clear flags when no branch has a goal" >:: (fun () ->
    match run_abd q ~bvs:VarSet.empty ~xbvs:[] ~upward_of:q.upward_of
            ~nonparam_vars:VarSet.empty ~discard:[] [(true, [], [], [])] with
    | Ok (ans, flags) ->
      assert_equal ([], []) ans;
      assert_equal ~msg:"abduction timeout and failure flags"
        ~printer:(fun (timeout, fail) -> Printf.sprintf "(%b, %b)" timeout fail)
        (false, false) (flags.order_timeout, flags.order_fail)
    | Error (exn, _) -> assert_failure ("unexpected error: " ^ Printexc.to_string exn));

  "abduction reports the timeout flag that its own call set" >:: (fun () ->
    with_order (poset_exn [["Low"; "Mid"; "High"]]) @@ fun () ->
    let o = v "o" in
    let q_ord = make_q ~uni_v:(fun x -> x = o) () in
    (* With no candidate step allowed, the first candidate for [o ≤ Mid]
       exceeds the budget. *)
    let settings = { (SearchWiring.settings_of_globals ()) with Settings.order_abd_steps = 0 } in
    match run_abd ~settings q_ord ~bvs:(VarSet.singleton o) ~xbvs:[] ~upward_of:q_ord.upward_of
            ~nonparam_vars:VarSet.empty ~discard:[]
            [(true, [], [], [leq (OVar o) (c "Mid")])] with
    | Ok _ -> assert_failure "expected refusal when the candidate-step budget is zero"
    | Error (Terms.NoAnswer (Order_sort, _, _, _), flags) ->
      assert_bool "abduction timeout flag after the refusal" flags.order_timeout
    | Error (exn, _) ->
      assert_failure ("unexpected refusal: " ^ Printexc.to_string exn));

  "abduction, negation_elim, disjelim, converge, and find_witness" >:: (fun () ->
    let p = poset_exn [
        ["Public"; "Internal"; "Secret"; "HighA"];
        ["Secret"; "HighB"];
        ["Internal"; "Audit"; "HighA"];
        ["Audit"; "HighB"]] in
    with_order p @@ fun () ->
    let o = v "o" and o1 = v "o1" and p_var = v "p" and p1 = v "p1" in
    let q_ord = make_q ~uni_v:(fun x -> x = o || x = p_var) () in
    let bvs = VarSet.of_list [o; p_var] in
    (* Abduction across local equalities prefers bvs relation o <= p. *)
    let _, ans = abd q_ord ~bvs ~xbvs:[] ~upward_of:(fun _ _ -> true)
        ~nonparam_vars:VarSet.empty ~discard:[]
        [(true, [], [], [leq (OVar o1) (OVar p1); eq (OVar o1) (OVar o); eq (OVar p1) (OVar p_var)])] in
    assert_bool "abduced o <= p" (List.exists (eq_atom (leq (OVar o) (OVar p_var))) ans);

    (* Negation elimination excluding Secret and Audit yields o <= Internal. *)
    let verif = [n_sat_exn [eq (OVar o) (c "Public")];
                 n_sat_exn [eq (OVar o) (c "Internal")]] in
    let neg_ans = negation_elim q_ord ~bvs:(VarSet.singleton o)
        ~upward_of:(fun _ _ -> true) ~verif_cns:verif
        [([eq (OVar o) (c "Secret")], loc); ([eq (OVar o) (c "Audit")], loc)] in
    assert_bool "neg_elim excludes Secret and Audit"
      (not (is_right (satisfiable (eq (OVar o) (c "Secret") :: neg_ans))) &&
       not (is_right (satisfiable (eq (OVar o) (c "Audit") :: neg_ans))));
    assert_bool "neg_elim admits Internal"
      (is_right (satisfiable (eq (OVar o) (c "Internal") :: neg_ans)));

    (* DisjElim over Secret and Audit preserves Internal <= o, o <= HighA, o <= HighB,
       independently of branch order. *)
    let target = VarSet.singleton o in
    let _, _, d1, _ = disjelim q_ord ~target_vs:target ~preserve:target ~initstep:true
        [([], [eq (OVar o) (c "Secret")]); ([], [eq (OVar o) (c "Audit")])] in
    let _, _, d2, _ = disjelim q_ord ~target_vs:target ~preserve:target ~initstep:true
        [([], [eq (OVar o) (c "Audit")]); ([], [eq (OVar o) (c "Secret")])] in
    let st1 = satisfiable_exn d1 and st2 = satisfiable_exn d2 in
    assert_bool "d1 implies Internal <= o" (implies_cnj st1 [leq (c "Internal") (OVar o)]);
    assert_bool "d1 implies o <= HighA" (implies_cnj st1 [leq (OVar o) (c "HighA")]);
    assert_bool "d1 implies o <= HighB" (implies_cnj st1 [leq (OVar o) (c "HighB")]);
    assert_bool "branch-order equivalent" (implies_cnj st1 d2 && implies_cnj st2 d1);

    (* Convergence keeps only facts implied by new_cnj. *)
    let conv = converge q_ord ~initstep:false
        [leq (c "Internal") (OVar o); leq (c "Secret") (OVar o)]
        [leq (c "Internal") (OVar o)] in
    assert_bool "converge keeps Internal <= o" (List.exists (eq_atom (leq (c "Internal") (OVar o))) conv);
    assert_bool "converge drops Secret <= o" (not (List.exists (eq_atom (leq (c "Secret") (OVar o))) conv));

    (* find_witness finds a constant witness when one exists, and returns None on
       the finite-chain Between interpolation case where no single term works. *)
    let chain = poset_exn [["Low"; "Mid"; "High"]] in
    let w_ok = find_witness ~poset:chain ~premise:[] ~scope:VarSet.empty ~hidden:[o]
        [leq (c "Low") (OVar o)] in
    assert_bool "constant witness found" (w_ok <> None);
    let w_none = find_witness ~poset:chain
        ~premise:[leq (ov "o") (c "High"); leq (c "Low") (ov "p"); leq (ov "o") (ov "p")]
        ~scope:(VarSet.of_list [v "o"; v "p"]) ~hidden:[v "q"]
        [leq (c "Low") (ov "q"); leq (ov "o") (ov "q");
         leq (ov "q") (ov "p"); leq (ov "q") (c "High")] in
    assert_equal None w_none;

    (* 16 hidden variables constrained by High <= pi finish immediately via pruning. *)
    let many_vars = List.init 16 (fun i -> v ("p" ^ string_of_int i)) in
    let many_req = List.map (fun h -> leq (c "High") (OVar h)) many_vars in
    (match find_witness ~poset:chain ~premise:[] ~scope:VarSet.empty ~hidden:many_vars many_req with
     | Some defs ->
       assert_equal 16 (List.length defs);
       List.iter (fun (_, t) ->
           assert_bool "each witness satisfies High <= t" (poset_leq_term chain (c "High") t)) defs
     | None -> assert_failure "expected witness for 16-variable High <= pi constraint"));

  "OrderClosure.rank_goal_candidates and OrderSort.abd prefer equality-preserving bounds over strict jumps" >:: (fun () ->
    let p = poset_exn [["A"]; ["B"]] in
    let o1 = v "o1" and o2 = v "o2" and o2_loc = v "o2_loc" in
    let bvs = VarSet.of_list [o1; o2] in
    let module Cl = OrderClosure.Make (struct
      type t = OrderDefs.term
      type poset = OrderDefs.poset
      let compare = Stdlib.compare
      let bot = OrderDefs.Bot
      let top = OrderDefs.Top
      let is_const = OrderDefs.poset_term_const_id
      let const_leq = OrderDefs.poset_leq_id
      let const_of_id = OrderDefs.poset_term_of_id
      let const_count = OrderDefs.poset_size
      let describe t = Format.asprintf "%a" OrderDefs.pr_term t
    end) in
    (* Premise: A <= o1 and o2_loc = o2. Goal: A <= o2_loc.
       Both (A, o2) and (o1, o2) derive the goal; (A, o2) preserves equality on both
       endpoints (strict_jumps = 0), while (o1, o2) jumps strictly from A to o1. *)
    let prem_cl = match Cl.close p [
        (c "A", OVar o1, loc);
        (OVar o2_loc, OVar o2, loc);
        (OVar o2, OVar o2_loc, loc);
      ] with
      | Ok st -> st
      | Error (msg, _) -> assert_failure msg in
    let n_consts = poset_size p in
    let const_terms = List.init n_consts (poset_term_of_id p) in
    let upper_checks = ref 0 and lower_checks = ref 0 in
    let implies_leq u w =
      if u = OVar o1 && w = c "A" then incr upper_checks;
      if u = OVar o2_loc && w = OVar o2 then incr lower_checks;
      Cl.implies_leq prem_cl u w in
    let ranked =
      OrderClosure.rank_goal_candidates
        ~uni_v:(fun x -> VarSet.mem x bvs) ~bvs ~nonparam_vars:VarSet.empty ~fvs:fvs_term
        ~is_ext:(function Bot | Top -> true | _ -> false)
        ~term_size
        ~consts_above:(fun _ -> 1) ~consts_below:(fun _ -> 1)
        ~exact_weak_bonus:(n_consts + 1)
        ~implies_leq
        ~scope_ok:(fun _ _ -> true)
        ~is_taut:(fun u w -> taut_atom ~poset:p (leq u w))
        ~pool:(Cl.nodes prem_cl @ [OVar o1; OVar o2] @ const_terms)
        (c "A", OVar o2_loc) in
    (match ranked with
     | (u, w) :: _ ->
       assert_equal ~msg:"top-ranked candidate must be A <= o2 (strict_jumps = 0)"
         (c "A", OVar o2) (u, w)
     | [] -> assert_failure "expected non-empty ranked candidates");
    assert_equal ~msg:"upper jump scored once" ~printer:string_of_int 1 !upper_checks;
    assert_equal ~msg:"lower jump scored once" ~printer:string_of_int 1 !lower_checks;
    (* End-to-end [OrderSort.abd] on the same rotating-call branch shape. *)
    with_order p @@ fun () ->
    let q_ord = make_q ~uni_v:(fun x -> x = o1 || x = o2) () in
    let _, ans = abd q_ord ~bvs ~xbvs:[] ~upward_of:(fun _ _ -> true)
        ~nonparam_vars:VarSet.empty ~discard:[]
        [(true, [], [leq (c "A") (OVar o1); eq (OVar o2_loc) (OVar o2)],
          [leq (c "A") (OVar o2_loc)])] in
    assert_bool "abduced A <= o2" (List.exists (eq_atom (leq (c "A") (OVar o2))) ans);
    assert_bool "did not over-strengthen to o1 <= o2"
      (not (List.exists (eq_atom (leq (OVar o1) (OVar o2))) ans));
    (* Fewer existentials outside bvs still beat strict_jumps: for local goal
       x <= y with premise x <= o1 (o1 in bvs), o1 <= y (nb=1, strict_jumps=1)
       ranks ahead of x <= y (nb=2, strict_jumps=0). *)
    let ox = v "ox" and oy = v "oy" in
    let prem_nb = match Cl.close p [(OVar ox, OVar o1, loc)] with
      | Ok st -> st
      | Error (msg, _) -> assert_failure msg in
    let ranked_nb ~uni_v ~bvs goal =
      OrderClosure.rank_goal_candidates
        ~uni_v ~bvs ~nonparam_vars:VarSet.empty ~fvs:fvs_term
        ~is_ext:(function Bot | Top -> true | _ -> false)
        ~term_size
        ~consts_above:(fun _ -> 1) ~consts_below:(fun _ -> 1)
        ~exact_weak_bonus:(n_consts + 1)
        ~implies_leq:(Cl.implies_leq prem_nb)
        ~scope_ok:(fun _ _ -> true)
        ~is_taut:(fun u w -> taut_atom ~poset:p (leq u w))
        ~pool:(Cl.nodes prem_nb @ [OVar o1; OVar ox; OVar oy] @ const_terms)
        goal in
    let first msg expected = function
      | cand :: _ -> assert_equal ~msg expected cand
      | [] -> assert_failure "expected non-empty ranked candidates" in
    first "fewer non-bvs existentials (o1 <= oy) must beat strict_jumps (ox <= oy)"
      (OVar o1, OVar oy)
      (ranked_nb ~uni_v:(fun x -> x = o1) ~bvs:(VarSet.singleton o1) (OVar ox, OVar oy));
    (* The index x, opened around a local function, bounds its parameter y. The
       invariant can name x, so the bound beats the jump to the parameter o1 of
       the enclosing function (#1389). *)
    first "an equal bound by an outside universal (ox <= oy) must beat strict_jumps (o1 <= oy)"
      (OVar ox, OVar oy)
      (ranked_nb ~uni_v:(fun _ -> true) ~bvs:(VarSet.of_list [o1; oy]) (OVar ox, OVar oy)));

  "#318: OrderSort.abd rejects quantifier-violating candidates on foreign universals" >:: (fun () ->
    let p = poset_exn [["Low"; "Mid"; "High"]] in
    with_order p @@ fun () ->
    let o_param = v "o0" and o_pkg = v "o1" and o_call = v "o2" in
    let order_rank x =
      if x = o_param then 0
      else if x = o_pkg then 1
      else if x = o_call then 2
      else 3 in
    let cmp_order a b =
      let ra = order_rank a and rb = order_rank b in
      if ra < rb then Left_of
      else if ra > rb then Right_of
      else Same_quant in
    let q_pkg = make_q ~cmp_v:cmp_order ~uni_v:(fun x -> x = o_pkg) () in
    let prem = [leq (c "Low") (OVar o_pkg); leq (OVar o_pkg) (c "High")] in
    (* Opened-package call: o_pkg is universal (not in bvs), o_call is
       existential to its right. An answer through High <= o_call would bound
       o_pkg, so only the equality is left. *)
    let _, ans = abd q_pkg ~bvs:VarSet.empty ~xbvs:[] ~upward_of:(fun _ _ -> true)
        ~nonparam_vars:VarSet.empty ~discard:[]
        [(true, [], prem, [eq (OVar o_pkg) (OVar o_call)])] in
    let st = holds q_pkg VarSet.empty N.empty_state ans in
    assert_bool "abduced answer entails o_pkg = o_call"
      (N.implies_cnj st [eq (OVar o_pkg) (OVar o_call)]);

    (* The same equality, one inequality from each branch. *)
    let _, ans_two = abd q_pkg ~bvs:VarSet.empty ~xbvs:[] ~upward_of:(fun _ _ -> true)
        ~nonparam_vars:VarSet.empty ~discard:[]
        [(true, [], prem, [leq (OVar o_pkg) (OVar o_call)]);
         (true, [], prem, [leq (OVar o_call) (OVar o_pkg)])] in
    let st_two = holds q_pkg VarSet.empty N.empty_state ans_two in
    assert_bool "two-branch answer entails o_pkg = o_call"
      (N.implies_cnj st_two [eq (OVar o_pkg) (OVar o_call)]);

    (* Two-branch backtracking: with x <= o_pkg, the jump High <= o_call is the
       first answer to x <= o_call. The second branch then derives
       High <= o_pkg, so the search has to retry the first. *)
    let x = v "x" in
    let first = true, [], leq (OVar x) (OVar o_pkg) :: prem, [leq (OVar x) (OVar o_call)]
    and second = true, [], prem, [leq (OVar o_call) (OVar o_pkg)] in
    let answer brs =
      holds q_pkg VarSet.empty N.empty_state
        (snd (abd q_pkg ~bvs:VarSet.empty ~xbvs:[] ~upward_of:(fun _ _ -> true)
                ~nonparam_vars:VarSet.empty ~discard:[] brs)) in
    let jump = [leq (c "High") (OVar o_call)] in
    assert_bool "the first branch alone jumps to High" (N.implies_cnj (answer [first]) jump);
    let both = answer [first; second] in
    assert_bool "the second branch rules the jump out" (not (N.implies_cnj both jump));
    assert_bool "the retry takes o_pkg <= o_call"
      (N.implies_cnj both [eq (OVar o_pkg) (OVar o_call)]);

    (* Negative control: requiring High <= o_call alongside o_pkg = o_call
       cannot be solved without constraining foreign universal o_pkg. *)
    (match run_abd q_pkg ~bvs:VarSet.empty ~xbvs:[] ~upward_of:(fun _ _ -> true)
             ~nonparam_vars:VarSet.empty ~discard:[]
             [(true, [], prem, [eq (OVar o_pkg) (OVar o_call); leq (c "High") (OVar o_call)])] with
     | Error (Terms.NoAnswer (Order_sort, _, _, _), _) -> ()
     | Ok _ -> assert_failure "expected refusal when only quantifier-violating answers exist"
     | Error (exn, _) -> assert_failure ("unexpected refusal: " ^ Printexc.to_string exn));

    (* Interaction with bvs: o_param in bvs sits left of foreign universal
       o_pkg, so o_param <= o_pkg is rejected while o_param <= Low is allowed. *)
    let q_param = make_q ~cmp_v:cmp_order ~uni_v:(fun x -> x = o_param || x = o_pkg) () in
    let bvs = VarSet.singleton o_param in
    let _, ans_param = abd q_param ~bvs ~xbvs:[] ~upward_of:(fun _ _ -> true)
        ~nonparam_vars:VarSet.empty ~discard:[]
        [(true, [], prem, [eq (OVar o_pkg) (OVar o_call); leq (OVar o_param) (OVar o_call)])] in
    let st_param = holds q_param bvs N.empty_state ans_param in
    assert_bool "abduced o_param <= Low"
      (N.implies_cnj st_param [leq (OVar o_param) (c "Low")]);
    assert_bool "does not constrain o_pkg without premise"
      (not (N.implies_cnj st_param [leq (OVar o_param) (OVar o_pkg)])));

  "implies_projected and specializes_rigid handle fresh vars and non-lattice crowns" >:: (fun () ->
    let p = poset_exn [["Low"; "Mid"; "High"]] in
    with_order p @@ fun () ->
    let o1 = v "o1" and o2 = v "o2" and o_rig = v "o_rig" and o_app = v "o_app" in
    let st1 = satisfiable_exn [leq (OVar o1) (c "Mid")] in
    let st_eq = satisfiable_exn ~state:st1
        [eq (OVar o1) (OVar o2); leq (OVar o2) (c "Mid")] in
    let st_str = satisfiable_exn ~state:st1
        [eq (OVar o1) (OVar o2); leq (OVar o2) (c "Low")] in
    assert_bool "equivalent projected bound is implied"
      (implies_projected ~keep_vars:(VarSet.singleton o1) st1 st_eq);
    assert_bool "strictly stronger projected bound is not implied"
      (not (implies_projected ~keep_vars:(VarSet.singleton o1) st1 st_str));
    let is_rigid x = x = o_rig in
    let can_elim r w = r = o_rig && w = o_app in
    let cnj_poly = [eq (OVar o_rig) (OVar o_app)] in
    let st_poly = satisfiable_exn cnj_poly in
    let cnj_spec = [eq (OVar o_rig) (OVar o_app); leq (OVar o_app) (c "Mid")] in
    let st_spec = satisfiable_exn cnj_spec in
    assert_bool "eliminating local app var does not specialize rigid witness"
      (not (specializes_rigid ~is_rigid ~can_elim empty_state cnj_poly st_poly));
    assert_bool "pinned app var stays rejected as witness escape"
      (specializes_rigid ~is_rigid ~can_elim:(fun _ _ -> false)
         empty_state cnj_poly st_poly);
    assert_bool "constraining local app var still specializes rigid witness"
      (specializes_rigid ~is_rigid ~can_elim empty_state cnj_spec st_spec);
    (* Derived alias bound on visible o1 must not justify specializing rigid
       o_rig when only o_rig <= Mid was requested, whereas an explicit o1 <= Mid
       obligation may justify the derived bound on o_rig. *)
    let st_alias = satisfiable_exn [eq (OVar o_rig) (OVar o1)] in
    let cnj_via_rig = [leq (OVar o_rig) (c "Mid")] in
    let st_via_rig = satisfiable_exn ~state:st_alias cnj_via_rig in
    let cnj_via_vis = [leq (OVar o1) (c "Mid")] in
    let st_via_vis = satisfiable_exn ~state:st_alias cnj_via_vis in
    assert_bool "alias-derived bound cannot justify specializing rigid witness"
      (specializes_rigid ~is_rigid ~can_elim st_alias cnj_via_rig st_via_rig);
    assert_bool "explicit non-rigid bound justifies derived bound on rigid witness"
      (not (specializes_rigid ~is_rigid ~can_elim st_alias cnj_via_vis st_via_vis));

    (* Non-lattice crown poset: equated var, dominating-bound var, and
       jointly witnessable multi-variable premises project cleanly while a
       genuine unwitnessed crown stays conservative. *)
    let crown = poset_exn [["P"; "R"]; ["P"; "S"]; ["Q"; "R"]; ["Q"; "S"]] in
    with_order crown @@ fun () ->
    let o3 = v "o3" and p_rig = v "p_rig" and p_app = v "p_app" in
    let st_c1 = satisfiable_exn [leq (OVar o1) (c "R"); leq (OVar o1) (c "S")] in
    let st_c_eq = satisfiable_exn ~state:st_c1
        [eq (OVar o1) (OVar o2); leq (OVar o2) (c "R"); leq (OVar o2) (c "S")] in
    let st_c_dom = satisfiable_exn ~state:st_c1
        [leq (OVar o1) (OVar o2); leq (OVar o2) (c "R"); leq (OVar o2) (c "S")] in
    let st_c_mid = satisfiable_exn ~state:st_c1
        [leq (OVar o1) (OVar o2); leq (c "Q") (OVar o2);
         leq (OVar o2) (c "R"); leq (OVar o2) (c "S")] in
    assert_bool "equated var projects on non-lattice poset"
      (implies_projected ~keep_vars:(VarSet.singleton o1) st_c1 st_c_eq);
    assert_bool "dominating single lower bound projects on non-lattice poset"
      (implies_projected ~keep_vars:(VarSet.singleton o1) st_c1 st_c_dom);
    assert_bool "genuine crown stays conservative on non-lattice poset"
      (not (implies_projected ~keep_vars:(VarSet.singleton o1) st_c1 st_c_mid));
    (* Joint witness choice: o1 <= Q admits o2 = R, o3 = Top even though
       max_lb(o3) = S is incomparable with R. *)
    let st_q = satisfiable_exn [leq (OVar o1) (c "Q")] in
    let st_q_pq = satisfiable_exn ~state:st_q
        [leq (OVar o1) (OVar o2); leq (c "P") (OVar o2); leq (OVar o2) (c "R");
         leq (OVar o2) (OVar o3); leq (c "S") (OVar o3)] in
    assert_bool "joint witness (R, Top) projects on crown poset"
      (implies_projected ~keep_vars:(VarSet.singleton o1) st_q st_q_pq);
    (* Incoming crown witness p_rig justifies calling crown on o_rig, whereas
       the same call without p_rig stays rejected. *)
    let st_crown_prem = satisfiable_exn
        [leq (OVar o_rig) (OVar p_rig); leq (c "Q") (OVar p_rig);
         leq (OVar p_rig) (c "R"); leq (OVar p_rig) (c "S")] in
    let cnj_crown =
      [eq (OVar o_rig) (OVar o_app); leq (OVar o_app) (OVar p_app);
       leq (c "Q") (OVar p_app); leq (OVar p_app) (c "R");
       leq (OVar p_app) (c "S")] in
    let st_crown_ext = satisfiable_exn ~state:st_crown_prem cnj_crown in
    let is_rigid_crown x = x = o_rig || x = p_rig in
    let can_elim_crown _ w = w = o_app || w = p_app in
    assert_bool "incoming crown witness justifies callee crown obligation"
      (not (specializes_rigid ~is_rigid:is_rigid_crown ~can_elim:can_elim_crown
              st_crown_prem cnj_crown st_crown_ext));
    let st_no_witness = satisfiable_exn
        [leq (OVar o_rig) (c "R"); leq (OVar o_rig) (c "S")] in
    let st_no_witness_ext = satisfiable_exn ~state:st_no_witness cnj_crown in
    assert_bool "missing crown witness still rejects callee crown obligation"
      (specializes_rigid ~is_rigid:is_rigid_crown ~can_elim:can_elim_crown
         st_no_witness cnj_crown st_no_witness_ext);
    (* Crown obligation on visible o1 (o_rig <= o1) is independent of o_rig,
       while the same crown obligation on o_rig stays rejected. *)
    let st_le_vis = satisfiable_exn [leq (OVar o_rig) (OVar o1)] in
    let cnj_crown_vis =
      [eq (OVar o1) (OVar o_app); leq (OVar o_app) (OVar p_app);
       leq (c "Q") (OVar p_app); leq (OVar p_app) (c "R");
       leq (OVar p_app) (c "S")] in
    let st_le_vis_ok = satisfiable_exn ~state:st_le_vis cnj_crown_vis in
    let st_le_vis_bad = satisfiable_exn ~state:st_le_vis cnj_crown in
    assert_bool "independent crown obligation on visible index does not specialize rigid witness"
      (not (specializes_rigid ~is_rigid ~can_elim:can_elim_crown
              st_le_vis cnj_crown_vis st_le_vis_ok));
    assert_bool "subsequent no-op step preserves previously admitted visible crown witness"
      (not (specializes_rigid ~is_rigid ~can_elim:can_elim_crown
              st_le_vis_ok [leq (OVar o_rig) (OVar o1)] st_le_vis_ok));
    (* Shared crown witness: o_rig <= p_app follows from o_rig <= o1 <= p_app,
       while flipping to p_app <= o_rig stays rejected. *)
    let o_app2 = v "o_app2" in
    let can_elim_shared _ w = w = o_app || w = o_app2 || w = p_app in
    let cnj_shared_ok =
      [eq (OVar o1) (OVar o_app); leq (OVar o_app) (OVar p_app);
       leq (c "Q") (OVar p_app); leq (OVar p_app) (c "R");
       leq (OVar p_app) (c "S"); eq (OVar o_rig) (OVar o_app2);
       leq (OVar o_app2) (OVar p_app)] in
    let st_shared_ok = satisfiable_exn ~state:st_le_vis cnj_shared_ok in
    let cnj_shared_bad =
      [eq (OVar o1) (OVar o_app); leq (OVar o_app) (OVar p_app);
       leq (c "Q") (OVar p_app); leq (OVar p_app) (c "R");
       leq (OVar p_app) (c "S"); eq (OVar o_rig) (OVar o_app2);
       leq (OVar p_app) (OVar o_app2)] in
    let st_shared_bad = satisfiable_exn ~state:st_le_vis cnj_shared_bad in
    assert_bool "shared crown witness on visible index justifies o_rig <= p_app"
      (not (specializes_rigid ~is_rigid ~can_elim:can_elim_shared
              st_le_vis cnj_shared_ok st_shared_ok));
    assert_bool "shared crown witness still rejects p_app <= o_rig"
      (specializes_rigid ~is_rigid ~can_elim:can_elim_shared
         st_le_vis cnj_shared_bad st_shared_bad);
    assert_bool "crown obligation on rigid witness under o_rig <= o1 stays rejected"
      (specializes_rigid ~is_rigid ~can_elim:can_elim_crown
         st_le_vis cnj_crown st_le_vis_bad);
    (* Prior st1 local alias: a copy of visible o1 stays visible across steps
       while a copy of rigid o_rig stays rejected. *)
    let o_copy = v "o_copy" in
    let can_elim_copy _ w =
      w = o_copy || w = o_app || w = o_app2 || w = p_app in
    let st_copy_vis = satisfiable_exn
        [leq (OVar o_rig) (OVar o1); eq (OVar o_copy) (OVar o1)] in
    let st_copy_rig = satisfiable_exn
        [leq (OVar o_rig) (OVar o1); eq (OVar o_copy) (OVar o_rig)] in
    let cnj_crown_copy =
      [eq (OVar o_copy) (OVar o_app); leq (OVar o_app) (OVar p_app);
       leq (c "Q") (OVar p_app); leq (OVar p_app) (c "R");
       leq (OVar p_app) (c "S")] in
    let st_copy_vis_ext = satisfiable_exn ~state:st_copy_vis cnj_crown_copy in
    let st_copy_rig_ext = satisfiable_exn ~state:st_copy_rig cnj_crown_copy in
    assert_bool "prior local copy of visible index keeps visibility across steps"
      (not (specializes_rigid ~is_rigid ~can_elim:can_elim_copy
              st_copy_vis cnj_crown_copy st_copy_vis_ext));
    assert_bool "prior local copy of rigid witness stays rejected across steps"
      (specializes_rigid ~is_rigid ~can_elim:can_elim_copy
         st_copy_rig cnj_crown_copy st_copy_rig_ext);
    (* Exact closure projection on a chain (lattice order poset):
       1. Witness depending on hidden inputs (w = max(o_rig, P) under o_rig <= p_rig).
       2. Fixed witness once a visible obligation is imposed (p <= w, o_rig <= w, w <= Q). *)
    let chain = poset_exn [["P"; "Q"]] in
    with_order chain @@ fun () ->
    let w_app = v "w_app" in
    let is_rigid_both x = x = o_rig || x = p_rig in
    let can_elim_chain _ w = w = o_app || w = p_app || w = w_app in
    let st_chain_ok = satisfiable_exn
        [leq (OVar o_rig) (OVar p_rig); leq (OVar o_rig) (c "Q");
         leq (c "P") (OVar p_rig)] in
    let st_chain_missing = satisfiable_exn
        [leq (OVar o_rig) (c "Q"); leq (c "P") (OVar p_rig)] in
    let cnj_chain_hidden =
      [eq (OVar o_rig) (OVar o_app); eq (OVar p_rig) (OVar p_app);
       leq (OVar o_app) (OVar w_app); leq (c "P") (OVar w_app);
       leq (OVar w_app) (OVar p_app); leq (OVar w_app) (c "Q")] in
    let st_chain_ok_ext = satisfiable_exn ~state:st_chain_ok cnj_chain_hidden in
    let st_chain_missing_ext =
      satisfiable_exn ~state:st_chain_missing cnj_chain_hidden in
    assert_bool "chain closure projection admits witness depending on hidden inputs"
      (not (specializes_rigid ~is_rigid:is_rigid_both ~can_elim:can_elim_chain
              st_chain_ok cnj_chain_hidden st_chain_ok_ext));
    assert_bool "chain closure projection rejects when o <= p premise is missing"
      (specializes_rigid ~is_rigid:is_rigid_both ~can_elim:can_elim_chain
         st_chain_missing cnj_chain_hidden st_chain_missing_ext);
    let st_chain_vis = satisfiable_exn [leq (OVar o_rig) (c "Q")] in
    let cnj_chain_vis =
      [eq (OVar o_rig) (OVar o_app); eq (OVar o1) (OVar p_app);
       leq (OVar p_app) (OVar w_app); leq (OVar o_app) (OVar w_app);
       leq (OVar w_app) (c "Q")] in
    let st_chain_vis_ext = satisfiable_exn ~state:st_chain_vis cnj_chain_vis in
    let st_chain_vis_bad = satisfiable_exn cnj_chain_vis in
    assert_bool "chain closure projection admits fixed witness once visible obligation holds"
      (not (specializes_rigid ~is_rigid ~can_elim:can_elim_chain
              st_chain_vis cnj_chain_vis st_chain_vis_ext));
    assert_bool "chain closure projection rejects when hidden o <= Q premise is missing"
      (specializes_rigid ~is_rigid ~can_elim:can_elim_chain
         empty_state cnj_chain_vis st_chain_vis_bad);
    (* Provenance preservation (PR #572 thread 4897295575): a visible consequence
       derived through a rigid-equated fresh variable or through a rigid witness
       cannot justify specializing that rigid witness. *)
    let st_alias_pq = satisfiable_exn [eq (OVar o_rig) (OVar o1)] in
    let cnj_prov_eq =
      [eq (OVar o_rig) (OVar o_app); leq (OVar o1) (OVar o_app);
       leq (OVar o_app) (c "P")] in
    let st_prov_eq = satisfiable_exn ~state:st_alias_pq cnj_prov_eq in
    assert_bool "consequence derived via rigid-equated fresh var stays rejected"
      (specializes_rigid ~is_rigid ~can_elim:can_elim_chain
         st_alias_pq cnj_prov_eq st_prov_eq);
    let cnj_prov_thru =
      [leq (OVar o1) (OVar o_app); leq (OVar o_app) (OVar o_rig);
       leq (OVar o_rig) (OVar p_app); leq (OVar p_app) (c "P")] in
    let st_prov_thru = satisfiable_exn ~state:st_alias_pq cnj_prov_thru in
    assert_bool "consequence routed through rigid witness stays rejected"
      (specializes_rigid ~is_rigid ~can_elim:can_elim_chain
         st_alias_pq cnj_prov_thru st_prov_thru);
    (* Unrelated prior local variable (PR #572 thread 4897295582): refining a
       prior local disconnected from rigid witnesses does not specialize them. *)
    let st_unrel = satisfiable_exn
        [leq (OVar o_rig) (OVar o1); leq (OVar o_app) (c "P")] in
    let cnj_unrel = [eq (OVar o_app) Bot] in
    let st_unrel_ext = satisfiable_exn ~state:st_unrel cnj_unrel in
    assert_bool "refining unrelated prior local does not specialize rigid witness"
      (not (specializes_rigid ~is_rigid ~can_elim:can_elim_chain
              st_unrel cnj_unrel st_unrel_ext)));

  "#598: specializes_rigid across order bounds" >::: (
    let chain = poset_exn [["P"; "Q"]] in
    let crown = poset_exn [["P"; "R"]; ["P"; "S"]; ["Q"; "R"]; ["Q"; "S"]] in
    let o = ov "o" and p = ov "p" and q = ov "q" and w = ov "w" in
    let a = ov "o_app" and b = ov "p_app" in
    let is_rigid x = x = v "o" in
    let can_elim _ x = x <> v "p" && not (is_rigid x) in
    let case name poset premise req expected =
      name >:: (fun () ->
        let st1 = satisfiable_exn ~poset premise in
        let st2 = satisfiable_exn ~poset ~state:st1 req in
        assert_equal ~printer:string_of_bool expected
          (specializes_rigid ~poset ~is_rigid ~can_elim st1 req st2)) in
    let visible = [leq o p; leq p q] and hidden = [leq o p; leq o q] in
    let use t = [eq q a; leq a (c t)] in
    let need_crown = [eq q a; leq a w; leq (c "Q") w; leq w (c "R"); leq w (c "S")] in
    let shared = [eq o a; eq p b; leq b w; leq a w; leq w (c "R")] in
    [
      case "visible lower bound" chain visible (use "Q") false;
      case "hidden lower bound" chain hidden (use "P") true;
      case "visible alias of a rigid cannot justify a shortcut" chain
        [eq o p; leq o q] (use "P") true;
      case "visible interval" chain (leq q (c "Q") :: visible) (use "P") false;
      case "hidden interval" chain (leq o (c "Q") :: leq q (c "Q") :: hidden)
        (use "P") true;
      case "crown above a visible lower bound" crown visible need_crown false;
      case "crown above a hidden lower bound" crown hidden need_crown true;
      (* At o = Q there is no w above P and Q and below both R and S. *)
      case "hidden dependency through two lower bounds" crown
        [leq o w; leq q w; leq w (c "R"); leq w (c "S")] [leq (c "P") q] true;
      case "R witnesses both lower bounds" crown [leq o (c "R")] shared false;
      case "R does not bound the hidden input" crown [] shared true;
    ]);

  "#349: OrderLogic.find_witness and project_exists direct pinning" >:: (fun () ->
    let chain = poset_exn [["Low"; "Mid"; "High"]] in
    let a = v "a" and h1 = v "h1" and h2 = v "h2" in
    (* Multi-variable witness returns assignments in the supplied [hidden] order
       even when [h2] has a smaller domain than [h1], and substituting both
       terms makes the premise entail the requirements. *)
    let premise = [leq (c "Low") (OVar a)] in
    let req = [leq (OVar h1) (OVar h2); eq (OVar h2) (c "Mid")] in
    let scope = VarSet.singleton a in
    let wit = OrderLogic.find_witness chain ~premise ~scope ~hidden:[h1; h2] req in
    (match wit with
     | Some [(w1, t1); (w2, t2)] ->
       assert_equal h1 w1;
       assert_equal h2 w2;
       assert_equal (c "Mid") t2;
       assert_bool "h1 witness stays within scope"
         (VarSet.subset (fvs_term t1) scope);
       let sb =
         VarMap.add w1 (t1, dummy_loc) (VarMap.singleton w2 (t2, dummy_loc)) in
       let inst = List.map (osubst_atom sb) req in
       let prem_st = OrderLogic.satisfiable_exn chain premise in
       assert_bool "premise entails substituted witness requirements"
         (OrderLogic.implies_cnj chain prem_st inst)
     | _ -> assert_failure "expected two-variable witness in supplied hidden order");
    (* Bowtie poset: closure is consistent, but no single element lies between
       {A, B} and {C, D}, so finite-model witness search rejects it. *)
    let bowtie = poset_exn [["A"; "C"]; ["A"; "D"]; ["B"; "C"]; ["B"; "D"]] in
    assert_equal None
      (OrderLogic.find_witness bowtie ~premise:[] ~scope:VarSet.empty ~hidden:[h1]
         [leq (c "A") (OVar h1); leq (c "B") (OVar h1);
          leq (OVar h1) (c "C"); leq (OVar h1) (c "D")]);
    (* Direct project_exists eliminates hidden variable h1 and is equivalent to
       a <= High in both directions. *)
    let expected = [leq (OVar a) (c "High")] in
    let proj = OrderLogic.project_exists chain ~vars:(VarSet.singleton h1)
        [leq (OVar a) (OVar h1); leq (OVar h1) (c "High")] in
    assert_bool "projection drops h1"
      (not (VarSet.mem h1 (fvs_formula proj)));
    let st_proj = OrderLogic.satisfiable_exn chain proj in
    let st_exp = OrderLogic.satisfiable_exn chain expected in
    assert_bool "projection entails a <= High"
      (OrderLogic.implies_cnj chain st_proj expected);
    assert_bool "a <= High entails projection"
      (OrderLogic.implies_cnj chain st_exp proj));

]
