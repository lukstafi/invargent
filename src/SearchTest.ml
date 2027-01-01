(** Unit and integration tests for the search library ({!Invargent_search}),
    runtime wiring ({!SearchWiring}), and replay driver ({!SearchReplays}).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open OUnit
open Invargent_search

(* Shared mock host stubs for Search.Make unit tests so any
   Sort.HOST interface change edits one place. *)
module Empty_sorts = struct
  let sorts = []
end

module Make_mock_host (D : sig
    type discard
    val no_discard : discard
    val is_empty_discard : discard -> bool
  end) = struct
  type discard = D.discard
  let no_discard = D.no_discard
  let is_empty_discard = D.is_empty_discard
  let cut _ _ _ = None
  let sort_discards _ _ = []
  let abd ~settings:_ ~sort_negatives:_ ~call_inputs:_ _ _ ~discard:_ _ _ =
    Ok ((Defs.VarSet.empty, Defs.VarMap.empty, ([], [])), Defs.empty_solver_flags)
  let disjelim ~settings:_ _ ?previous_type:_ ~previous:_ ~bvs:_ ~param_bvs:_
      ~up_of_anchor:_ ~do_num:_ ~guess:_ ~initstep:_ ?keep_indices:_ ~residuum:_ _ =
    Ok (false, [], ([], []), [])
end

module Default_int_host = Make_mock_host (struct
    type discard = int
    let no_discard = 0
    let is_empty_discard d = d = 0
  end)

module Default_unit_host = Make_mock_host (struct
    type discard = unit
    let no_discard = ()
    let is_empty_discard () = true
  end)

(* Reference model of [Invariants.ml:2230-2233, 2323-2325, 2419-2421, 2513-2515,
   2681-2682, 2692, 2902, 3048, 3053, 3088] using pass numbers and [disj_step],
   to verify that [Phase.facts] and [Phase.next] match the old schedule under
   both quiet and restarting event sequences. *)
type old_model_state = {
  iter_no : int;
  jump_at : int;
  initstep : bool;
  fallback_postcond : bool;
  supplier_pass : int option;
}

let model_initial ~widen_after = {
  iter_no = 0;
  jump_at = widen_after;
  initstep = true;
  fallback_postcond = false;
  supplier_pass = None;
}

let model_step_facts ~disj_step ~sort_negatives_after m =
  let iter_no = m.iter_no in
  let jump_at =
    if m.fallback_postcond && iter_no > m.jump_at then
      if iter_no > (max_int - 1) / 2 then max_int else 2 * iter_no + 1
    else m.jump_at in
  let old_initstep = m.initstep in
  let initstep = m.fallback_postcond || iter_no < disj_step.(2) in
  let is_restart = m.fallback_postcond in
  let check_only = initstep || old_initstep || iter_no < jump_at in
  let widen = not check_only in
  let facts : Phase.facts = {
    dissociate = iter_no <= 0;
    sort_negatives = iter_no >= sort_negatives_after;
    postconditions = iter_no >= disj_step.(0);
    num_postconditions = iter_no >= disj_step.(1);
    initial = initstep;
    after_initial = old_initstep;
    drop_crossparams = (iter_no = 2);
    check_negatives = iter_no > 1;
    forcing = iter_no >= disj_step.(3);
    guess = iter_no < disj_step.(4);
    widen;
    recover_caps = widen && (m.supplier_pass = Some iter_no);
    can_try_supplier = (m.supplier_pass = None && iter_no >= jump_at && not initstep);
    check_recursive_guards = (iter_no = 1);
    is_prologue_keep_sol = (iter_no = 1);
    is_restart;
  } in
  facts, { m with jump_at; initstep; fallback_postcond = false }

let model_advance m ~postcond_restarted ~request_supplier =
  let supplier_pass =
    if m.supplier_pass = None && request_supplier then Some (m.iter_no + 1)
    else m.supplier_pass in
  { m with
    iter_no = m.iter_no + 1;
    fallback_postcond = postcond_restarted;
    supplier_pass }

let phase_events : Phase.events = {
  input_atoms = 0; output_atoms = 0;
  ready_to_widen = false;
  postcond_restarted = false;
  request_supplier = false;
  pure_finite_progress = false;
  prologue_finished = false;
}

let advance_phase settings ph ev = Option.map (fun tr -> tr.Phase.next_phase) (Phase.next settings ph ev)

let advance_to settings pass =
  let rec go ph =
    if ph.Phase.elapsed = pass then ph
    else go (Option.get (advance_phase settings ph phase_events)) in
  go (Phase.initial settings)

let assert_phase_matches_model ~label ~settings ~disj_step events_seq =
  let rec go step_idx ph m = function
    | [] -> ()
    | (postcond_restarted, request_supplier) :: rest ->
      let expected, m' = model_step_facts ~disj_step ~sort_negatives_after:settings.Settings.sort_negatives_after m in
      let actual = Phase.facts ph in
      assert_equal
        ~msg:(Printf.sprintf "%s at round %d" label step_idx)
        expected actual;
      let req = request_supplier && expected.can_try_supplier in
      let ev = { phase_events with postcond_restarted; request_supplier = req } in
      match advance_phase settings ph ev with
      | None ->
        assert_equal
          ~msg:(Printf.sprintf "%s expected exhaustion at budget=%d" label settings.budget)
          settings.budget step_idx
      | Some ph' ->
        let m'' = model_advance m' ~postcond_restarted ~request_supplier:req in
        go (step_idx + 1) ph' m'' rest in
  go 0 (Phase.initial settings) (model_initial ~widen_after:disj_step.(5))
    events_seq

let infer_source_with ?settings ?(check = true) src =
  Terms.reset_state ();
  Infer.reset_state ();
  let prog = InvarGenT.parse (Lexing.from_string src) in
  let check_excluded check_only =
    InvarGenT.solve_checked_with ?settings check_only in
  let solver = check_excluded [] in
  InvarGenT.infer_parsed (InvarGenT.infer ~check_excluded ~solver ~check) prog

let input_file path =
  In_channel.with_open_text path In_channel.input_all

let signature_tokens text =
  let buf = Lexing.from_string text in
  let rec read acc = match Lexer.token buf with
    | Parser.EOF -> List.rev acc
    | tok -> read (tok :: acc) in
  read []

let run_new_search_fixture name () =
  Terms.reset_state ();
  Infer.reset_state ();
  let file = TestFixtures.example_path name in
  let copy = Filename.temp_file ("invargent_new_" ^ name ^ "_") ".gadt" in
  let base = Filename.chop_suffix copy ".gadt" in
  let cleanup () =
    List.iter (fun ext ->
        let p = base ^ ext in
        if Sys.file_exists p then Sys.remove p)
      [".gadt"; ".gadti"; ".ml"; ".mli"; ".cmi"; ".cmo"] in
  Fun.protect ~finally:cleanup (fun () ->
      Out_channel.with_open_bin copy (fun ch ->
          output_string ch (input_file (file ^ ".gadt")));
      let verif_res =
        InvarGenT.process_file
          ~do_sig:true ~do_ml:true ~verif_ml:true (base ^ ".gadt") in
      assert_bool ("OCaml verification failed for " ^ name)
        (verif_res = None || verif_res = Some 0);
      let expected = input_file (file ^ ".gadti.target") in
      let actual = input_file (base ^ ".gadti") in
      assert_equal ~msg:("signature mismatch for " ^ name)
        ~cmp:(fun a b -> signature_tokens a = signature_tokens b)
        ~printer:Fun.id expected actual)

let split_with sorts op ~owner ~params =
  let module MS = Sorts.Make (struct let sorts = sorts end) in
  let q, _ = Quantifier.create op in
  q.add_bchi owner 0 ~posi:false ~chiK:false;
  q.add_b_vs_of owner params;
  let bvs = q.get_recbvs () in
  bvs, fun ans ->
    let residuum, _, sol = MS.split false ~avs:[] ans ~bvs q in
    residuum, List.assoc owner sol

(* The installed native sorts. *)
let split_installed_invariant = split_with SearchWiring.native_sorts

(* [expected] gives the refusal's location with the owned variable named
   first, then with the foreign one first, as functions of the two edges'
   locations. *)
let check_universal_ownership_tie ?(expected = fun lower upper -> Defs.loc_union lower upper, lower)
    split_invariant sort leq =
  let open Defs in
  let span first last =
    let pos n = { Lexing.dummy_pos with pos_cnum = n } in
    make_loc (pos first) (pos last) in
  let lower_loc = span 10 11 and upper_loc = span 20 21 in
  let check_names owned foreign expected_loc =
    let root = VNam (Type_sort, "root") and owner = VNam (Type_sort, "a") in
    let bridge = VNam (sort, "bridge") in
    let setup ?encloses () =
      let all v body = Infer.All (VarSet.singleton v, body) in
      let invariant = all owner (Ex (VarSet.singleton bridge, A [])) in
      let op, _ = Infer.prenexize
          (Infer.Ex (VarSet.singleton root,
                     match encloses with
                     | Some `Same_block -> all foreign invariant
                     | Some `Earlier_block ->
                       let between = VNam (Type_sort, "between") in
                       all foreign (Ex (VarSet.singleton between, invariant))
                     | None -> And [all foreign (A []); invariant])) in
      let bvs, split =
        split_invariant op ~owner ~params:(VarMap.singleton owned owned) in
      assert_equal (if encloses = Some `Earlier_block then Right_of else Same_quant)
        (op.cmp_v owned foreign);
      assert_bool "only the predicate parameter belongs to bvs"
        (op.uni_v owned && op.uni_v foreign
         && VarSet.mem owned bvs && not (VarSet.mem foreign bvs));
      split in
    let lower = leq foreign bridge lower_loc and upper = leq bridge owned upper_loc in
    ignore (setup () [upper]);
    (* An index opened around the predicate may bound its parameter (#1290). The
       predicate takes the bound that the two edges give, and the edges stay with
       the bridge. It does not matter if the index shares the block of the
       parameter, as that of a match arm does (#1356). *)
    let shown = Terms.pr_to_str Terms.pr_formula in
    let same = assert_equal ~printer:shown
        ~cmp:(fun a b -> Terms.(subformula a b && subformula b a)) in
    List.iter (fun encloses ->
        let residuum, (vs, answer) = setup ~encloses () [lower; upper] in
        assert_equal [] vs;
        same [leq foreign owned dummy_loc] answer;
        same [lower; upper] residuum)
      [`Same_block; `Earlier_block];
    let msg = String.capitalize_ascii (sort_str sort) ^ " quantifier violation" in
    let split = setup () in
    match split [lower; upper] with
    | _ -> assert_failure ("expected " ^ msg)
    | exception Terms.NoAnswer (s, m, None, lc) when s = sort && m = msg ->
      assert_equal ~printer:(fun lc ->
          Printf.sprintf "%d..%d" lc.beg_pos.pos_cnum lc.end_pos.pos_cnum)
        expected_loc lc in
  let first = VNam (sort, "first") and second = VNam (sort, "second") in
  (* With the owned variable first, the derived bound returns to the residual.
     With the foreign variable first, Split moves the upper bound into the
     predicate and the lower bound now constrains a universal parameter. *)
  let owned_first, foreign_first = expected lower_loc upper_loc in
  check_names first second owned_first;
  check_names second first foreign_first

(* Split an answer in the scope of an invariant whose parameter is [owned]. The
   index [around] encloses the invariant, from the parameter's own block if
   [same_block]. [sibling] comes as early in the prefix, and [inside] is opened
   below the invariant. *)
let split_opened ~same_block ~around ~owned ~sibling ~inside atoms =
  let open Defs in
  let owner = VNam (Type_sort, "a") and local = VNam (Type_sort, "local") in
  let all v body = Infer.All (VarSet.singleton v, body)
  and ex v body = Infer.Ex (VarSet.singleton v, body) in
  let invariant = all owner (ex local (all inside (A []))) in
  let op, _ = Infer.prenexize
      (And [all sibling (A []);
            all around (if same_block then invariant
                        else ex (VNam (Type_sort, "between")) invariant)]) in
  let _, split =
    split_installed_invariant op ~owner ~params:(VarMap.singleton owned owned) in
  let scope = if same_block then Same_quant else Left_of in
  List.iter (fun v -> assert_equal ~printer:var_scope_str scope (op.cmp_v v owned))
    [around; sibling];
  split atoms

let split_tie_tests ?order_expected ?lattice_expected name split_invariant =
  ("#385: " ^ name) >::: [
    "order rejects a mixed universal tie" >:: (fun () ->
        OrderDefs.with_order OrderDefs.empty_poset (fun () ->
            check_universal_ownership_tie ?expected:order_expected
              split_invariant Defs.Order_sort (fun u v lc ->
                Terms.A (Order_atom (OrderDefs.Leq (OVar u, OVar v, lc))))));
    "lattice rejects a mixed universal tie" >:: (fun () ->
        LatticeDefs.with_lattice LatticeDefs.empty_poset (fun () ->
            check_universal_ownership_tie ?expected:lattice_expected
              split_invariant Defs.Lattice_sort (fun u v lc ->
                Terms.A (Lattice_atom (LatticeDefs.Leq (LVar u, LVar v, lc))))));
  ]

let host_call ~bvs ~has_guards : Sort.abd_call = {
  bvs; rigid_params = Defs.VarSet.empty; under_contract = false; xbvs = []; orig_ren = Hashtbl.create 1; b_of_v = Fun.id;
  upward_of = (fun _ _ -> false); nonparam_vars = Defs.VarSet.empty;
  allow_fractional = (fun _ -> false); round = 2; trace_site = "test";
  recover_caller = false; dissociate = false; neg_before_abd = true; settle_types = Fun.id; any_negatives = has_guards;
}

let host_branch prem concl : Problem.abd_branch =
  { is_nonrec = true; chi_pos = []; prem; concl }

(* A prefix [∃place_a ∀place_k ∃place_m], in which [move_m] gives [place_m] the
   place of [place_a] (#1285). *)
let place_a = Defs.VNam (Type_sort, "place_a")
let place_k = Defs.VNam (Int_sort, "place_k")
let place_m = Defs.VNam (Int_sort, "place_m")

let place_order v w =
  let order v = List.find_index ((=) v) [place_a; place_k; place_m] in
  match order v, order w with
  | Some i, Some j when i < j -> Defs.Left_of
  | Some i, Some j when i > j -> Defs.Right_of
  | _ -> Defs.Same_quant

let move_m (call : Sort.abd_call) =
  ignore (call.settle_types (Defs.VarMap.singleton place_a
    (Terms.TCons (Terms.integertype, [TVar place_m]), Defs.dummy_loc)))

let tests = "Search" >::: [
  "term host uses its own candidate budget" >:: (fun () ->
      let open Defs in
      let open Terms in
      let var = VNam (Type_sort, "ta") in
      let bvs = VarSet.singleton var in
      let goal = Eqty (TVar var, ty_unit, dummy_loc) in
      let run steps = SearchWiring.Host.abd
          ~settings:{ Settings.default with term_abd_steps = steps }
          ~sort_negatives:true ~call_inputs:[]
          empty_q (host_call ~bvs ~has_guards:false) ~discard:SearchWiring.Host.no_discard
          [host_branch [] [goal]] [] in
      let outer = save_solver_flags () and budget = !SearchConfig.term_abd_timeout in
      Fun.protect ~finally:(fun () -> restore_solver_flags outer; SearchConfig.term_abd_timeout := budget)
        (fun () ->
           SearchConfig.term_abd_timeout := 0;
           (match run 700 with
            | Ok ((_, _, (_, answer)), flags) ->
              assert_bool "fresh budget" (not flags.term_timeout);
              assert_equal [goal] answer
            | Error (exn, _) -> raise exn);
           SearchConfig.term_abd_timeout := 700;
           match run 0 with
           | Error (NoAnswer (Type_sort, "term abduction failed", _, _), flags) ->
             assert_bool "new term budget" flags.term_timeout
           | _ -> assert_failure "expected new term budget to fail"));

  "term host clears its timeout when the failure probe resolves" >:: (fun () ->
      (* With no step budget and no failed attempt to spare, [timed_out]
         runs out of budget and is set aside, and the loop stops at the next
         failing branch. [refused] contradicts its own premise, so the probe
         refuses it cleanly from the empty answer: the refusal does not come
         from the budget, and the timeout is cleared. When the stopping
         branch is [timed_out] again, the probe is inconclusive: the timeout
         stays and the failure is reported. *)
      let open Defs in
      let open Terms in
      let ta = VNam (Type_sort, "ta") and tb = VNam (Type_sort, "tb") in
      let timed_out = host_branch [] [Eqty (TVar ta, ty_unit, dummy_loc)] in
      let refused = host_branch [Eqty (TVar tb, TCons (CNam "Int", []), dummy_loc)]
          [Eqty (TVar tb, ty_unit, dummy_loc)] in
      let flags brs =
        match SearchWiring.Host.abd
                ~settings:{ Settings.default with term_abd_steps = 0; term_abd_fails = 0 }
                ~sort_negatives:true ~call_inputs:[] empty_q
                (host_call ~bvs:(VarSet.singleton ta) ~has_guards:false)
                ~discard:SearchWiring.Host.no_discard brs [] with
        | Error (NoAnswer (Type_sort, "term abduction failed", _, _), flags) ->
          flags.term_timeout, flags.term_fail
        | Error (exn, _) -> raise exn
        | Ok _ -> assert_failure "expected the term stage to refuse" in
      let pr (timeout, fail) = Printf.sprintf "term_timeout=%b term_fail=%b" timeout fail in
      assert_equal ~msg:"resolved probe" ~printer:pr (false, false)
        (flags [timed_out; refused; timed_out]);
      assert_equal ~msg:"inconclusive probe" ~printer:pr (true, true)
        (flags [timed_out; timed_out; timed_out]));

  "term host checks premise liveness on the correct side of the conclusion" >:: (fun () ->
      let open Defs in
      let open Terms in
      let run prem concl = SearchWiring.Host.abd ~settings:Settings.default
          ~sort_negatives:true ~call_inputs:[]
          empty_q (host_call ~bvs:VarSet.empty ~has_guards:false)
          ~discard:SearchWiring.Host.no_discard [host_branch prem concl] [] in
      let num = A (Num_atom (NumDefs.Leq (NumDefs.Cst (1,1), NumDefs.Cst (0,1), dummy_loc))) in
      let ord = A (Order_atom (OrderDefs.Leq (OrderDefs.Top, OrderDefs.Bot, dummy_loc))) in
      let impossible = Eqty (ty_unit, ty_string, dummy_loc) in
      (match run [num] [] with
       | Ok ((_, _, ([], [])), flags) -> assert_bool "silent numeric filter" (not flags.deadcode)
       | _ -> assert_failure "expected empty answer");
      (match run [num] [impossible] with
       | Error (Contradiction (Type_sort, _, _, _), flags) -> assert_bool "conclusion" (not flags.deadcode)
       | _ -> assert_failure "the host must solve the conclusion before the numeric check");
      match run [ord] [impossible] with
      | Error (Contradiction (Order_sort, _, _, _), flags) -> assert_bool "order premise" flags.deadcode
      | _ -> assert_failure "the order premise should be blamed first");

  "numeric stage failure preserves an earlier successful term stage timeout" >:: (fun () ->
      let open Defs in
      let open Terms in
      let module Stop = struct
        include SearchWiring.Native_num_sort
        let abd ~settings:_ _ _ ~discard:_ ~negatives:_ _ =
          Error (NoAnswer (Num_sort, "stop", None, dummy_loc),
                 {empty_solver_flags with num_candidates = true})
      end in
      let module H = TermHost.Make (struct let sorts = [Sort.Sort (module Stop)] end)
          (struct let phantom_family _ = [] end) in
      let eq name = Eqty (TVar (VNam (Type_sort, name)), ty_unit, dummy_loc) in
      let a = eq "ta" and b = eq "tb" in
      (* One step solves either equation. The joint search sets the pair aside,
         learns an equation on the second branch, then revisits the pair. *)
      let run brs = H.abd ~settings:{ Settings.default with term_abd_steps = 1 }
          ~sort_negatives:true ~call_inputs:[] empty_q (host_call ~bvs:VarSet.empty ~has_guards:false)
          ~discard:H.no_discard brs [] in
      let flags brs = match run brs with
        | Error (NoAnswer (Num_sort, "stop", _, _), flags) -> flags
        | _ -> assert_failure "expected to reach numeric abduction" in
      let both = flags [host_branch [] [a;b]; host_branch [] [a]] in
      assert_bool "both stage diagnostics" (both.term_timeout && both.num_candidates);
      assert_bool "clean term stage" (not (flags [host_branch [] [a]]).term_timeout));

  "negative guards are offered to the sorts that can still exclude them" >:: (fun () ->
      let open Defs in
      let open Terms in
      let n = NumDefs.Lin (1,1,VNam (Int_sort, "n")) and zero = NumDefs.Cst (0,1) in
      let positive = NumDefs.Leq (NumDefs.Cst (1,1), n, dummy_loc) in
      let excluded = NumDefs.Leq (n, zero, dummy_loc) in
      let ord = OrderDefs.Leq (OrderDefs.Bot, OrderDefs.Top, dummy_loc) in
      let seen_num = ref [] and seen_order = ref [] and mixed_checks = ref 0 in
      let module N = struct
        include SearchWiring.Native_num_sort
        let satisfiable ?charge_label ?state f =
          if f = [positive; excluded] then incr mixed_checks;
          SearchWiring.Native_num_sort.satisfiable ?charge_label ?state f
        let abd ~settings:_ _ _ ~discard:_ ~negatives _ =
          seen_num := negatives; Ok (([], [positive]), empty_solver_flags)
      end in
      let module O = struct
        include SearchWiring.Native_order_sort
        let abd ~settings:_ _ _ ~discard:_ ~negatives _ =
          seen_order := negatives; Ok (([], []), empty_solver_flags)
      end in
      let module H = TermHost.Make (struct let sorts = [Sort.Sort (module N); Sort.Sort (module O)] end)
          (struct let phantom_family _ = [] end) in
      let guards_of pairs =
        List.map (fun (cell, loc) -> Sort.{cell; premise = cell; loc}) pairs in
      let guards = guards_of [[], dummy_loc; [A (Num_atom excluded)], dummy_loc; [A (Order_atom ord)], dummy_loc;
                    [A (Order_atom ord); A (Num_atom excluded)], dummy_loc] in
      (match H.abd ~settings:Settings.default ~sort_negatives:true ~call_inputs:[] empty_q
               (host_call ~bvs:VarSet.empty ~has_guards:true) ~discard:H.no_discard [] guards with
       | Ok ((_, _, (_, [A (Num_atom found)])), _) -> assert_equal positive found
       | _ -> assert_failure "expected the first sort's answer");
      assert_equal (guards_of [[], dummy_loc; [excluded], dummy_loc; [excluded], dummy_loc]) !seen_num;
      assert_equal ~msg:"only the mixed guard has a later consumer" 1 !mixed_checks;
      assert_equal (guards_of [[ord], dummy_loc]) !seen_order);

  "mixed and all-dead disjunctions drop dead arms" >:: (fun () ->
      let open Defs in
      let open Terms in
      let payload n =
        Eqty (TVar delta, TCons (integertype, [num (NumDefs.Cst (n,1))]), dummy_loc) in
      let dead = A (Lattice_atom (LatticeDefs.Leq (LatticeDefs.Top, LatticeDefs.Bot, dummy_loc))) in
      let numeric_dead = A (Num_atom (NumDefs.Leq (NumDefs.Cst (1,1), NumDefs.Cst (0,1), dummy_loc))) in
      let run brs =
        preserving_fresh_ids (fun () ->
            SearchWiring.Host.disjelim ~settings:Settings.default empty_q ~previous:[]
              ~bvs:VarSet.empty ~param_bvs:VarSet.empty ~up_of_anchor:(fun _ -> true)
              ~do_num:true ~guess:true ~initstep:true ~residuum:[] brs) in
      (match run [[dead], [payload 1]; [], [payload 2]] with
       | Ok (_, _, (_, ans), _) ->
         assert_bool "mixed disjunction keeps live arm payload 2"
           (List.exists (function
                | Eqty (TVar v, TCons (c, [t]), _) when v = delta && c = integertype ->
                  t = num (NumDefs.Cst (2, 1))
                | _ -> false) ans)
       | Error (exn, _) -> raise exn);
      match run [[dead], [payload 1]; [numeric_dead], [payload 2]] with
      | Ok (_, _, (_, ans), []) ->
        assert_bool "all-dead disjunction emits no numeric, order, or lattice atoms"
          (List.for_all (function Eqty _ -> true | _ -> false) ans);
        assert_bool "all-dead disjunction keeps anti-unified Integer skeleton"
          (List.exists (function
               | Eqty (TVar v, TCons (c, [TVar _]), _) when v = delta && c = integertype -> true
               | _ -> false) ans)
      | Ok _ -> assert_failure "expected all-dead disjunction to yield empty regions"
      | Error (exn, _) -> raise exn);

  "repeated split indices keep branch identity" >:: (fun () ->
      let join = TermDisjElim.join_regions 3 in
      let siblings = [0, ["a"]; 2, ["c"]] in
      assert_equal [["n2"; "c"]; ["n0"; "a"]; ["n2b"; "c"]]
        (join [[2, ["n2"]; 0, ["n0"]; 1, ["dead"]; 2, ["n2b"]]; siblings]);
      assert_equal [["a"; "n0"]; ["c"; "n2"]; ["c"; "n2b"]]
        (join [siblings; [2, ["n2"]; 0, ["n0"]; 2, ["n2b"]]]);
      assert_equal [["a"]; ["c"]] (join [[]; siblings]));

  "previous numeric equalities retain their representation and order" >:: (fun () ->
      let open Defs in
      let open Terms in
      let n = VNam (Int_sort, "n") and k = VNam (Int_sort, "k") in
      let num_eq = Eqty (TVar n, TVar k, dummy_loc) in
      let bound = NumDefs.Leq (NumDefs.Cst (0,1), NumDefs.Lin (1,1,k), dummy_loc) in
      let previous = [num_eq; Eqty (ty_unit, ty_unit, dummy_loc); A (Num_atom bound)] in
      assert_equal [bound; NumDefs.Eq (NumDefs.Lin (1,1,n), NumDefs.Lin (1,1,k), dummy_loc)]
        (SearchWiring.Native_num_sort.project (List.rev previous)));

  "Phase.facts matches SearchConfig.disj_step across rounds 0..11 with and without restarts" >:: (fun () ->
      let default_ds = Array.copy SearchConfig.disj_step in
      let quiet n = List.init n (fun _ -> false, false) in
      (* 1. Quiet run across default budget 0..11. *)
      assert_phase_matches_model ~label:"quiet" ~settings:Settings.default
        ~disj_step:default_ds (quiet 12);
      (* 2. Restart from pass 5 (before widening, no doubling). *)
      let restart_at k len =
        List.init len (fun i -> i = k, false) in
      assert_phase_matches_model ~label:"restart-at-5"
        ~settings:{ Settings.default with budget = 25 }
        ~disj_step:default_ds (restart_at 5 20);
      (* 3. Restart from pass 7 (last strengthening pass: 8 > 8 is false, no doubling;
         pass 8 is Restart_base, pass 9 settles with check_only, pass 10 widens). *)
      assert_phase_matches_model ~label:"restart-at-7-no-double"
        ~settings:{ Settings.default with budget = 25 }
        ~disj_step:default_ds (restart_at 7 20);
      (* 4. Restart from pass 8 (widening: 9 > 8 doubles jump_at to 19). *)
      assert_phase_matches_model ~label:"restart-at-8-doubles"
        ~settings:{ Settings.default with budget = 25 }
        ~disj_step:default_ds (restart_at 8 24);
      (* 5. Restart from pass 9 (widening: 10 > 8 doubles jump_at to 21). *)
      assert_phase_matches_model ~label:"restart-at-9-doubles"
        ~settings:{ Settings.default with budget = 25 }
        ~disj_step:default_ds (restart_at 9 24);
      (* 6. Early widen_after = 2. *)
      let ds_early = Array.copy default_ds in
      ds_early.(5) <- 2;
      assert_phase_matches_model ~label:"early-widen-2"
        ~settings:{ Settings.default with widen_after = 2; budget = 15 }
        ~disj_step:ds_early (restart_at 4 14);
      List.iter (fun delay ->
          assert_phase_matches_model ~label:"sort guard eligibility"
            ~settings:{ Settings.default with sort_negatives_after = delay; budget = 20 }
            ~disj_step:default_ds (restart_at 9 16)) [0; 2; max_int / 2];
      (* 7. Supplier pass triggers once in widening and outlives restart. *)
      let supplier_then_restart =
        List.init 16 (fun i -> i = 10, i = 8 || i = 12) in
      assert_phase_matches_model ~label:"supplier-and-restart"
        ~settings:{ Settings.default with budget = 20 }
        ~disj_step:default_ds supplier_then_restart;
      (* Negative control: mutating widen_after in Settings breaks equality
         with the default disj_step model. *)
      let diverged =
        try
          assert_phase_matches_model ~label:"neg-control"
            ~settings:{ Settings.default with widen_after = 5 }
            ~disj_step:default_ds (quiet 10);
          false
        with OUnitTest.OUnit_failure _ -> true in
      assert_bool "changing widen_after must diverge from default disj_step model"
        diverged);

  "Phase.next charges skipped rounds and keeps the last retry frame" >:: (fun () ->
      let settings = Settings.default in
      let ready = { phase_events with ready_to_widen = true } in
      List.iter (fun pass ->
          let ph = advance_to settings pass in
          let { Phase.next_phase; retry_phase; refilled } =
            Option.get (Phase.next settings ph ready) in
          let at n entries = { (advance_to settings n) with entries } in
          assert_equal (at 8 (ph.entries + 1)) next_phase;
          assert_equal (at 7 ph.entries) retry_phase;
          assert_bool "a jump grants no credit" (not refilled);
          let failed = Phase.observe_input next_phase 4 in
          let retry = Option.get (Phase.retry ~allow_finite_retry:false
                                    retry_phase ~after_failure:failed) in
          assert_equal (7, ph.entries + 2, Some 4, 2)
            (retry.elapsed, retry.entries, retry.measure.least_atoms, retry.measure.rounds_left);
          assert_bool "resumed in widening"
            (Phase.facts (Option.get (Phase.resume settings next_phase))).widen)
        [4; 5; 6; 7]);

  "Phase.next keeps pending work and a fresh restart window" >:: (fun () ->
      let settings = { Settings.default with budget = 24 } in
      let unchanged settings ph ev =
        assert_equal (Phase.next settings ph ev)
          (Phase.next settings ph { ev with ready_to_widen = true }) in
      List.iter (fun pass -> unchanged settings (advance_to settings pass) phase_events)
        [0; 1; 2; 3; 8];
      List.iter (fun s -> unchanged s (advance_to s 4) phase_events)
        [{ settings with budget = 7 }; { settings with before_forcing = 4 };
         { settings with sort_negatives_after = 6 }; { settings with widen_on_event = false }];
      let restart = { phase_events with postcond_restarted = true } in
      unchanged settings (advance_to settings 4) restart;
      let advance ph ev = Option.get (advance_phase settings ph ev) in
      let p9 = advance (advance_to settings 8) restart in
      let p10 = advance p9 phase_events in
      List.iter (fun ph -> unchanged settings ph phase_events)
        [p9; p10; advance p10 phase_events]);

  "Search.same_solution renames witnesses and keeps parameters" >:: (fun () ->
      let open Defs in
      let open Terms in
      let v n = VId (Num_sort, n)
      and pred = Problem.Pred.(make ~kind:Postcondition 1) in
      let index n = TCons (numtype, [TVar (v n)]) in
      let solution ~parameter ~witness ~bound =
        let post = [v witness; v parameter],
                   [Eqty (tdelta', TCons (tuple, [TVar (v parameter)]), dummy_loc);
                    Eqty (tdelta, index witness, dummy_loc)]
        and pre = [v bound], [Eqty (tdelta, index bound, dummy_loc)] in
        ({ sol = Problem.Pred.Map.singleton pred pre;
           rol = Problem.Pred.Map.singleton pred post } : Problem.solution) in
      let same expected msg after =
        assert_equal ~msg ~printer:string_of_bool expected
          (Search.same_solution (solution ~parameter:101 ~witness:102 ~bound:103) after) in
      same true "the same names" (solution ~parameter:101 ~witness:102 ~bound:103);
      same true "a fresh witness" (solution ~parameter:101 ~witness:104 ~bound:103);
      same false "another parameter" (solution ~parameter:104 ~witness:102 ~bound:103);
      same false "a witness in place of the parameter"
        (solution ~parameter:102 ~witness:102 ~bound:103);
      same false "another variable of an invariant"
        (solution ~parameter:101 ~witness:102 ~bound:104));

  "#1520: a choice of parameters costs no other choice" >:: (fun () ->
      let open Terms in
      let var i = Defs.VId (Defs.Num_sort, i) in
      let typed i p = Eqty (TVar (Defs.VId (Defs.Type_sort, i)), TCons (numtype, [TVar p]), Defs.dummy_loc) in
      let indices = List.init 20 (fun i -> i + 10) in
      let u = var 1 and v = var 2 in
      let below i p = A (Num_atom (NumDefs.Leq (NumDefs.Lin (1, 1, var i), NumDefs.Lin (1, 1, p), Defs.dummy_loc))) in
      let arm_types = List.concat_map (fun i -> [typed i (var i); below i u; below i v]) indices in
      let before = Gc.allocated_bytes () in
      let choices = List.of_seq (Seq.take 3
          (Search.parameter_types ~params:(Defs.VarSet.of_list [u; v]) arm_types)) in
      let allocated = Gc.allocated_bytes () -. before in
      let choice first second = List.map (fun i ->
          typed i (if i = 10 then first else if i = 11 then second else u)) indices in
      assert_equal ~printer:(fun xs -> String.concat " | " (List.map (Format.asprintf "%a" pr_formula) xs))
        [choice u u; choice v u; choice u v] choices;
      assert_bool (Printf.sprintf "allocated %.0f bytes" allocated) (allocated < 1e6));

  "Search.package_parameters keeps what the variables do not determine" >:: (fun () ->
      let open Defs in
      let open Terms in
      let n = VId (Num_sort, 101) and m = VId (Num_sort, 102)
      and t = VId (Type_sort, 103) in
      let index v = TCons (numtype, [TVar v]) in
      let sum = TCons (numtype, [Alien (Num_term NumDefs.(
          Add [Lin (1, 1, n); Lin (1, 1, m)]))]) in
      let parameters args =
        let own, equations = Search.package_parameters args in
        List.map2 (fun arg -> function
            | None -> "dropped"
            | Some v when arg = TVar v -> "variable"
            | Some v when List.exists (function
                | Eqty (TVar w, ty, _) -> v = w && ty = arg
                | _ -> false) equations -> "defined"
            | Some _ -> "undefined") args own in
      let same expected args =
        assert_equal ~printer:(String.concat ", ") expected (parameters args) in
      same ["variable"; "variable"] [TVar n; TVar t];
      same ["variable"; "dropped"] [TVar n; TVar n];
      same ["variable"; "dropped"] [TVar n; index n];
      same ["dropped"; "variable"] [index n; TVar n];
      same ["dropped"] [ty_string];
      same ["defined"] [index n];
      (* The sum alone does not determine its first term. *)
      same ["defined"; "defined"] [sum; index n];
      same ["defined"; "variable"] [sum; TVar n];
      same ["variable"; "dropped"; "variable"] [TVar n; sum; TVar m]);

  "Phase.settled holds only when repeated events repeat the facts" >:: (fun () ->
      let settings = { Settings.default with budget = 40 } in
      let restart = { phase_events with postcond_restarted = true } in
      let supplier = { phase_events with request_supplier = true } in
      let settled = Hashtbl.create 3 in
      let rec repeats ev facts ph n =
        n = 0 || match advance_phase settings ph ev with
        | None -> true
        | Some ph -> Phase.facts ph = facts && repeats ev facts ph (n - 1) in
      List.iter (fun before ->
          let rec go ph =
            if ph.Phase.elapsed < 16 then (
              List.iter (fun ev ->
                  if Phase.settled ph ev then (
                    Hashtbl.replace settled (ev, (Phase.facts ph).is_restart) ();
                    assert_bool (Printf.sprintf "facts change after pass %d" ph.elapsed)
                      (repeats ev (Phase.facts ph) ph 20)))
                [phase_events; restart; supplier];
              go (Option.get (advance_phase settings ph (before ph.elapsed)))) in
          go (Phase.initial settings))
        [(fun _ -> phase_events);
         (fun pass -> if pass = 9 then supplier else phase_events);
         (fun pass -> if pass = 4 then restart else phase_events);
         (fun pass -> if pass >= 3 then restart else phase_events)];
      assert_equal ~msg:"widening settles on no event, a restart on restarts"
        [phase_events, false; restart, true]
        (List.sort compare (Hashtbl.fold (fun k () acc -> k :: acc) settled [])));

  "Phase.next spends exactly settings.budget advances without a drop" >:: (fun () ->
      List.iter (fun budget ->
          let settings = { Settings.default with budget } in
          let rec count steps ph =
            let ev = { phase_events with
              postcond_restarted = (steps mod 3 = 2);
              request_supplier = (steps = 8);
            } in
            match advance_phase settings ph ev with
            | None -> steps
            | Some ph' -> count (steps + 1) ph' in
          assert_equal ~printer:string_of_int
            ~msg:(Printf.sprintf "budget=%d" budget)
            budget (count 0 (Phase.initial settings)))
        [0; 1; 3; 8; 11; 15]);

  "Phase.next charges a refill and ignores growth and repeated lows" >:: (fun () ->
      let settings = Settings.default in
      let step ph input_atoms output_atoms =
        advance_phase settings ph { phase_events with input_atoms; output_atoms } in
      let advance ph a b = Option.get (step ph a b) in
      let p8 = advance_to settings 8 in
      let p9 = advance p8 6 5 in
      assert_equal (Some 5, 2) (p9.measure.least_atoms, p9.measure.rounds_left);
      let p11 = advance (advance p9 5 7) 7 5 in
      assert_equal 0 p11.measure.rounds_left;
      assert_equal None (step p11 5 5);
      let p12 = advance p11 5 4 in
      assert_equal 2 p12.measure.rounds_left;
      let p14 = advance (advance p12 4 4) 4 4 in
      assert_equal None (step p14 4 4);
      let p15 = advance p14 4 0 in
      assert_equal (Some 0, 2) (p15.measure.least_atoms, p15.measure.rounds_left);
      let no_credit = { settings with budget = 8 } in
      assert_equal None (advance_phase no_credit (advance_to no_credit 8)
                           { phase_events with input_atoms = 1 }));

  "Phase keeps the widening minimum through restart and retry" >:: (fun () ->
      let settings = { Settings.default with budget = 24 } in
      let advance ph ev = Option.get (advance_phase settings ph ev) in
      let p8 = advance_to settings 8 in
      let p9 = advance p8 { phase_events with input_atoms = 6; output_atoms = 5;
                                             postcond_restarted = true } in
      let p19 = List.fold_left advance p9 (List.init 10 (fun _ -> phase_events)) in
      assert_bool "widening resumes at 19" (Phase.facts p19).widen;
      assert_equal (Some 5, 5) (p19.measure.least_atoms, p19.measure.rounds_left);
      let drop = { phase_events with input_atoms = 7; output_atoms = 6 } in
      assert_equal 4 (advance p19 drop).measure.rounds_left;
      let below = advance p19 { drop with output_atoms = 4 } in
      assert_equal 15 below.measure.rounds_left;
      let retry = Option.get (Phase.retry ~allow_finite_retry:false p8 ~after_failure:below) in
      assert_equal (Some 4, 14) (retry.measure.least_atoms, retry.measure.rounds_left);
      assert_equal 13 (advance retry { drop with output_atoms = 4 }).measure.rounds_left);

  "Phase.resume into widening observes its input before crediting a drop" >:: (fun () ->
      let settings = Settings.default in
      let p7 = advance_to settings 7 in
      let retry = Option.get (Phase.retry ~allow_finite_retry:false p7
                                ~after_failure:(advance_to settings 8)) in
      let p8 = Option.get (Phase.resume settings retry) in
      assert_bool "resumed into widening" (Phase.facts p8).widen;
      assert_equal 1 p8.measure.rounds_left;
      let step output_atoms =
        advance_phase settings p8 { phase_events with input_atoms = 3; output_atoms } in
      let equal = Option.get (step 3) in
      assert_equal (Some 3, 0) (equal.measure.least_atoms, equal.measure.rounds_left);
      let p9 = Option.get (step 2) in
      assert_equal (Some 2, 2) (p9.measure.least_atoms, p9.measure.rounds_left);
      let p10 = Option.get (Phase.resume settings p9) in
      assert_equal (Some 2, 1) (p10.measure.least_atoms, p10.measure.rounds_left));

  "Phase records a widening input even if the pass backtracks" >:: (fun () ->
      let settings = Settings.default in
      let p8 = advance_to settings 8 in
      let failed = Phase.observe_input p8 2 in
      let retry = Option.get (Phase.retry ~allow_finite_retry:false p8 ~after_failure:failed) in
      let ev = { phase_events with input_atoms = 5; output_atoms = 3 } in
      let { Phase.next_phase = next; refilled; _ } = Option.get (Phase.next settings retry ev) in
      assert_bool "a drop above the failed input earns nothing" (not refilled);
      assert_equal (Some 2, 1) (next.measure.least_atoms, next.measure.rounds_left));

  "Phase distinguishes a one-round refill from a finite bypass" >:: (fun () ->
      let settings = { Settings.default with budget = 9 } in
      let p8 = advance_to settings 8 in
      let ev = { phase_events with input_atoms = 2; output_atoms = 2 } in
      let p9 = Option.get (advance_phase settings p8 ev) in
      let check output_atoms =
        let { Phase.next_phase = next; refilled; _ } = Option.get (Phase.next settings p9
            { ev with output_atoms; pure_finite_progress = true }) in
        assert_equal 0 next.measure.rounds_left;
        refilled in
      assert_bool "refill starts a fresh finite history" (check 1);
      assert_bool "bypass keeps finite history" (not (check 2)));

  "Phase.next stays within the atom and round bound across restarts" >:: (fun () ->
      let settings = { Settings.default with budget = 5; widen_after = 3 } in
      let rec visit ph input_atoms =
        assert_bool "at most one refill of two rounds" (ph.Phase.entries <= 8);
        List.iter (fun output_atoms ->
            List.iter (fun postcond_restarted ->
                let ev = { phase_events with input_atoms; output_atoms; postcond_restarted } in
                Option.iter (fun next -> visit next output_atoms)
                  (advance_phase settings ph ev))
              [false; true])
          [0; 1] in
      visit (Phase.initial settings) 1);

  "double_rate_supplier needs the last widening drop under budget 9" >:: (fun () ->
      (* The postcondition loses its fifth atom on pass 9. The next pass
         checks the fixpoint with the one transition earned by that drop. *)
      let src = input_file (TestFixtures.example_path "double_rate_supplier" ^ ".gadt") in
      let check widen_on_event expected =
        let settings = { (SearchWiring.settings_of_globals ()) with budget = 9; widen_on_event } in
        let entries = ref 0 in
        Trace.with_max_pass_count (fun n -> entries := n)
          (fun () -> ignore (infer_source_with ~settings src));
        assert_equal ~printer:string_of_int expected !entries in
      check false 11;
      check true 8);

  "Abort skips enclosing finish frames while Backtrack cuts and retries" >:: (fun () ->
      let cut_calls = ref 0 in
      let abd_calls = ref 0 in
      let scopes = ref [] and joined_scopes = ref [] in
      (* [same_as] gives a variable the place of [place_a]. *)
      let own = Defs.VNam (Int_sort, "own") and late = Defs.VNam (Int_sort, "late") in
      let run_mock ~cut_on_round2 =
        cut_calls := 0;
        abd_calls := 0;
        scopes := [];
        joined_scopes := [];
        Terms.reset_state ();
        let b = Terms.fresh_typ_var () in
        let dummy_atom =
          Terms.Eqty (Terms.TVar b, Terms.ty_unit, Defs.dummy_loc) in
        let module Mock_host = struct
          include Default_int_host
          let cut sort _ d =
            incr cut_calls;
            if cut_on_round2 && d < 1 then Some (sort, d + 1) else None

          let abd ~settings:_ ~sort_negatives:_ ~call_inputs:_ (q : Defs.quant_ops)
              ({round; _} as call : Sort.abd_call) ~discard:_ _ _ =
            incr abd_calls;
            scopes := q.cmp_v place_k place_m :: !scopes;
            joined_scopes := (q.cmp_v own place_k, q.cmp_v late place_k) :: !joined_scopes;
            if round = 1 then q.same_as own place_a;
            if round = 2 then q.same_as late place_a;
            if round = 0 then
              Ok ((Defs.VarSet.empty, Defs.VarMap.empty, ([], [])),
                  Defs.empty_solver_flags)
            else if round = 1 then
              let () = move_m call in
              (* Return an atom so round 1 does not stabilize (takes [Step_continue]
                 instead of [Step_advance_no_cut]), creating two nested [finish]
                 frames (round 0 and round 1) around round 2. *)
              Ok ((Defs.VarSet.empty, Defs.VarMap.empty, ([], [dummy_atom])),
                  Defs.empty_solver_flags)
            else
              Error (Terms.NoAnswer (Defs.Num_sort, "mock fail", None, Defs.dummy_loc), Defs.empty_solver_flags)
        end in
        let module S = Search.Make (Empty_sorts) (Mock_host) in
        let brs = [
          [Terms.PredVarU (1, Terms.TVar b, Defs.dummy_loc)],
          [Terms.PredVarU (1, Terms.TVar b, Defs.dummy_loc)];
        ] in
        let joined = Hashtbl.create 4 in
        let place v = try Hashtbl.find joined v with Not_found -> v in
        let q_mock = { Defs.empty_q with
                       uni_v = (fun v -> v = b);
                       cmp_v = (fun v w -> place_order (place v) (place w));
                       same_as = (fun v w -> Hashtbl.replace joined v (place w));
                       checkpoint = (fun () -> Aux.hashtbl_checkpoint joined) } in
        S.solve_clauses ~settings:Settings.default ~check_only:[] ~arms:[]
          q_mock [] (Hashtbl.create 1) brs in
      (* When round 1's finish gets cut = None on round 2's failure, it returns
         Abort so round 0's finish must NOT call cut or retry round 0. *)
      (match run_mock ~cut_on_round2:false with
       | Error _ -> ()
       | Ok _ -> assert_failure "expected mock failure");
      assert_equal ~msg:"Abort must skip outer finish frames"
        ~printer:string_of_int 1 !cut_calls;
      assert_equal ~msg:"no retry of round 0 after round 1 Abort"
        ~printer:string_of_int 3 !abd_calls;
      (* Contrast: when cut succeeds once, round 1 retries and then round 2
         fails a second time with cut = None -> Abort skipping round 0. *)
      (match run_mock ~cut_on_round2:true with
       | Error _ -> ()
       | Ok _ -> assert_failure "expected mock failure");
      assert_equal ~msg:"one successful cut then one un-cuttable Abort"
        ~printer:string_of_int 2 !cut_calls;
      assert_equal ~msg:"retry ran round 1 and round 2 once more"
        ~printer:string_of_int 5 !abd_calls;
      (* Round 1 moves [place_m], and its retry finds it back (#1285). *)
      assert_equal ~msg:"a discarded answer takes its places along"
        ~printer:(fun l -> String.concat " " (List.map Defs.var_scope_str l))
        Defs.[Left_of; Left_of; Right_of; Left_of; Right_of] (List.rev !scopes);
      (* The retry keeps what round 1 moved, and round 2 moved [late] in vain. *)
      assert_equal ~msg:"a cut drops what the later passes moved (#1471)"
        ~printer:(fun l -> String.concat " " (List.map (fun (own, late) ->
            Defs.var_scope_str own ^ "," ^ Defs.var_scope_str late) l))
        Defs.[Same_quant, Same_quant; Same_quant, Same_quant; Left_of, Same_quant;
              Left_of, Same_quant; Left_of, Same_quant] (List.rev !joined_scopes));

  "#1285: a run starts from the places of its own answers" >:: (fun () ->
      let b = Terms.fresh_typ_var () in
      let moves = ref false and fails = ref false and seen = ref [] in
      let module Mock_host = struct
        include Default_int_host
        let abd ~settings:_ ~sort_negatives:_ ~call_inputs:_ (q : Defs.quant_ops)
            (call : Sort.abd_call) ~discard:_ _ _ =
          seen := q.cmp_v place_k place_m :: !seen;
          if !moves then move_m call;
          if !fails then
            Error (Terms.NoAnswer (Type_sort, "refused", None, Defs.dummy_loc),
                   Defs.empty_solver_flags)
          else Ok ((Defs.VarSet.empty, Defs.VarMap.empty, ([], [])),
                   Defs.empty_solver_flags)
      end in
      let module S = Search.Make (Empty_sorts) (Mock_host) in
      let session = S.prepare ~settings:Settings.default ~check_only:[] ~arms:[]
          { Defs.empty_q with uni_v = ((=) b); cmp_v = place_order }
          [] (Hashtbl.create 1)
          [[Terms.PredVarU (1, TVar b, Defs.dummy_loc)],
           [Terms.PredVarU (1, TVar b, Defs.dummy_loc)]] in
      let check msg expected scope =
        assert_equal ~msg ~printer:Defs.var_scope_str expected scope in
      let current () = (S.quantifier session).cmp_v place_k place_m in
      let first run =
        seen := [];
        let result = run () in
        List.hd (List.rev !seen), result in
      let converged = function
        | S.Run_ok conv -> conv
        | S.Backtrack _ | S.Abort _ -> assert_failure "expected the run to converge" in
      moves := true; fails := true;
      (match S.run session () with
       | S.Run_ok _ -> assert_failure "expected the run to fail"
       | S.Backtrack _ | S.Abort _ -> ());
      check "a failed run takes its places along" Left_of (current ());
      fails := false;
      let start, moved = first (fun () -> converged (S.run session ())) in
      check "a run after a failed one" Left_of start;
      check "the converged run moved the index" Right_of (current ());
      moves := false;
      let start, _ = first (fun () -> converged (S.run session ())) in
      check "a fresh run after a converged one" Left_of start;
      check "the fresh run moved nothing" Left_of (current ());
      let seed = Option.get (S.resume_seed moved) in
      let start, _ = first (fun () -> converged (S.resume seed ())) in
      check "a resumed run" Right_of start;
      ignore (S.run session ());
      check "another run in between" Left_of (current ());
      (match S.check ~can_export:false moved with
       | Ok checked ->
         check "the check of the converged run" Right_of (current ());
         ignore (S.run session ());
         ignore (S.finish checked);
         check "the export of the converged run" Right_of (current ())
       | Error _ -> assert_failure "expected the check to pass"));

  "#1285: a failed forcing attempt takes its places along" >:: (fun () ->
      let open Defs in
      let open Terms in
      Terms.reset_state ();
      Hashtbl.replace sigma (Extype 1)
        ([delta; delta'], [PredVarB (1, tdelta, tdelta', dummy_loc)],
         [tdelta], Extype 1, [delta']);
      let typ name = VNam (Type_sort, name) in
      let neg = typ "neg" and pos = typ "pos" and anchor = typ "anchor" in
      let result = typ "result" in
      let seen = ref [] in
      let module Mock_host = struct
        include Default_unit_host
        let disjelim ~settings:_ _ ?previous_type:_ ~previous:_ ~bvs:_ ~param_bvs:_
            ~up_of_anchor:_ ~do_num:_ ~guess:_ ~initstep:_ ?keep_indices:_ ~residuum:_ _ =
          Ok (false, [], ([result], [Eqty (tdelta, TVar result, dummy_loc)]), [])
        let abd ~settings:_ ~sort_negatives:_ ~call_inputs:_ (q : quant_ops)
            (call : Sort.abd_call) ~discard:_ _ _ =
          seen := (call.trace_site, q.cmp_v place_k place_m) :: !seen;
          if call.trace_site = "postcond" then begin
            move_m call;
            Error (NoAnswer (Num_sort, "refused", None, dummy_loc), empty_solver_flags)
          end else
            Ok ((VarSet.empty, VarMap.empty,
                 ([], [Eqty (TVar neg, ty_unit, dummy_loc)])), empty_solver_flags)
      end in
      let module S = Search.Make (Empty_sorts) (Mock_host) in
      let session = S.prepare ~settings:{ Settings.default with budget = 6 }
          ~check_only:[] ~arms:[]
          { empty_q with uni_v = ((=) neg); cmp_v = place_order }
          [1, dummy_loc] (Hashtbl.create 1) [
          [PredVarB (1, TVar neg, TVar (typ "p"), dummy_loc)],
          [PredVarB (1, TVar pos, TVar (typ "r"), dummy_loc);
           PredVarU (1, TVar anchor, dummy_loc)]] in
      ignore (S.run session ());
      assert_bool "a pass follows a failed forcing attempt"
        (List.length (List.filter (fun (site, _) -> site = "postcond") !seen) > 1);
      List.iter (fun (site, scope) ->
          assert_equal ~msg:site ~printer:var_scope_str Left_of scope) !seen);

  "#1324: a pass starts without the type places that its answers do not mention" >:: (fun () ->
      let open Defs in
      let open Terms in
      Terms.reset_state ();
      Hashtbl.replace sigma (Extype 1)
        ([delta; delta'], [PredVarB (1, tdelta, tdelta', dummy_loc)],
         [tdelta], Extype 1, [delta']);
      let typ name = VNam (Type_sort, name) in
      let neg = typ "neg" in
      let kept = typ "kept" and dropped = typ "dropped" in
      let order v w =
        let place v = if v = place_a then 0 else if v = place_k then 1 else 2 in
        match compare (place v) (place w) with
        | 0 -> Same_quant
        | c -> if c < 0 then Left_of else Right_of in
      let seen = ref [] in
      let note site (q : quant_ops) =
        seen := (site, (q.cmp_v place_k kept, q.cmp_v place_k dropped)) :: !seen in
      let module Mock_host = struct
        include Default_unit_host
        let disjelim ~settings:_ q ?previous_type:_ ~previous:_ ~bvs:_ ~param_bvs:_
            ~up_of_anchor:_ ~do_num:_ ~guess:_ ~initstep:_ ?keep_indices:_ ~residuum:_ _ =
          note "disjelim" q;
          Ok (false, [], ([], [Eqty (tdelta, TVar kept, dummy_loc)]), [])
        let abd ~settings:_ ~sort_negatives:_ ~call_inputs:_ q
            (call : Sort.abd_call) ~discard:_ _ _ =
          if call.trace_site = "main" then note "abd" q;
          ignore (call.settle_types (VarMap.singleton place_a
                                       (Fun (TVar kept, TVar dropped), dummy_loc)));
          Ok ((VarSet.empty, VarMap.empty,
               ([], [Eqty (TVar neg, ty_unit, dummy_loc)])), empty_solver_flags)
      end in
      let module S = Search.Make (Empty_sorts) (Mock_host) in
      let session = S.prepare ~settings:{ Settings.default with budget = 6 }
          ~check_only:[] ~arms:[]
          { empty_q with uni_v = ((=) neg); cmp_v = order }
          [1, dummy_loc] (Hashtbl.create 1) [
          [PredVarB (1, TVar neg, TVar (typ "p"), dummy_loc)],
          [PredVarB (1, TVar (typ "pos"), TVar (typ "r"), dummy_loc);
           PredVarU (1, TVar (typ "anchor"), dummy_loc)]] in
      ignore (S.run session ());
      let last site = List.assoc site !seen in
      List.iter (fun site ->
          assert_equal ~msg:site
            ~printer:(fun (v, w) -> var_scope_str v ^ " " ^ var_scope_str w)
            (Right_of, Left_of) (last site)) ["disjelim"; "abd"]);

  "#1291: an arm typed by an answer converges on what the answer says last" >:: (fun () ->
      let open Defs in
      let open Terms in
      Terms.reset_state ();
      Hashtbl.replace sigma (Extype 1)
        ([delta; delta'], [PredVarB (1, tdelta, tdelta', dummy_loc)],
         [tdelta], Extype 1, [delta']);
      let typ name = VNam (Type_sort, name) in
      let neg = typ "neg" and arm = typ "arm" and anchor = typ "anchor" in
      let settled = 5 in
      let known round = TCons (CNam (Printf.sprintf "T%d" (min round settled)), []) in
      let seen = ref [] in
      let module Mock_host = struct
        include Default_unit_host
        let disjelim ~settings:_ _ ?previous_type:_ ~previous:_ ~bvs:_ ~param_bvs:_
            ~up_of_anchor:_ ~do_num:_ ~guess:_ ~initstep:_ ?keep_indices:_ ~residuum:_ brs =
          let given = List.find_map (function
              | Eqty (TVar v, t, _) when v = arm -> Some t
              | _ -> None) (List.concat_map snd brs) in
          seen := given :: !seen;
          let ans = [], [Eqty (tdelta, ty_unit, dummy_loc)] in
          match given with
          | Some _ -> Ok (false, [], ans, [])
          | None ->
            let index = TVar (fresh_var Int_sort) in
            Ok (true, [Eqty (TVar arm, TCons (CNam "Indexed", [index]), dummy_loc)], ans, [])
        let abd ~settings:_ ~sort_negatives:_ ~call_inputs:_ _
            ({ round; _ } : Sort.abd_call) ~discard:_ _ _ =
          Ok ((VarSet.empty, VarMap.empty,
               ([], [Eqty (TVar neg, ty_unit, dummy_loc);
                     Eqty (TVar arm, known round, dummy_loc)])), empty_solver_flags)
      end in
      let module S = Search.Make (Empty_sorts) (Mock_host) in
      let session = S.prepare ~settings:Settings.default ~check_only:[] ~arms:[]
          { empty_q with uni_v = ((=) neg) } [1, dummy_loc] (Hashtbl.create 1) [
          [PredVarB (1, TVar neg, TVar (typ "p"), dummy_loc)],
          [PredVarB (1, TVar arm, TVar (typ "r"), dummy_loc);
           PredVarU (1, TVar anchor, dummy_loc)]] in
      let converged = function
        | S.Run_ok c -> c
        | S.Backtrack _ | S.Abort _ -> assert_failure "expected the run to converge" in
      let show = Option.fold ~none:"open" ~some:(pr_to_str pr_ty) in
      let expect label given =
        assert_equal ~msg:label ~printer:(String.concat ", ")
          (List.map show given) (List.rev_map show !seen);
        seen := [] in
      let first = converged (S.run session ()) in
      expect "each pass takes what the answer before it says"
        [None; None; Some (known 2); Some (known 3); Some (known 4); Some (known settled)];
      let seed = match S.resume_seed first with
        | Some seed -> seed
        | None -> assert_failure "expected rounds left" in
      ignore (converged (S.resume seed ()));
      expect "a resumed run keeps it" [Some (known settled)]);

  "#1355: an arm that opens a package relies on the package's parameters" >:: (fun () ->
      let open Defs in
      let open Terms in
      let typ name = VNam (Type_sort, name) in
      let outer = typ "outer" and param = typ "param" in
      let run ?(typed = true) ~answered () =
        Terms.reset_state ();
        List.iter (fun i ->
            Hashtbl.replace sigma (Extype i)
              ([delta; delta'], [PredVarB (i, tdelta, tdelta', dummy_loc)],
               [tdelta], Extype i, [delta'])) [1; 2];
        let anchor = typ "anchor" in
        let given = ref [] and joined = ref false in
        let module Mock_host = struct
          include Default_unit_host
          let disjelim ~settings:_ _ ?previous_type:_ ~previous:_ ~bvs:_ ~param_bvs:_
              ~up_of_anchor:_ ~do_num:_ ~guess:_ ~initstep:_ ?keep_indices:_ ~residuum:_ brs =
            List.iter (fun (_, phi) -> List.iter (function
                | Eqty (TVar v, TCons (_, [TVar w]), _) when v = param ->
                  given := w :: !given
                | Eqty (d, TVar v, _) when d = tdelta && v = typ "arm" -> joined := true
                | _ -> ()) phi) brs;
            Ok (false, [], ([], if typed then [Eqty (tdelta, TVar outer, dummy_loc)] else []), [])
          let abd ~settings:_ ~sort_negatives:_ ~call_inputs:_ _ _ ~discard:_ _ _ =
            let ans = List.map (fun (v, ty) -> Eqty (TVar v, ty, dummy_loc)) answered in
            Ok ((VarSet.empty, VarMap.empty, ([], ans)), empty_solver_flags)
        end in
        let module S = Search.Make (Empty_sorts) (Mock_host) in
        let session = S.prepare
            ~settings:{ Settings.default with link_packages = true } ~check_only:[] ~arms:[]
            { empty_q with upward_of = (fun v _ -> v = outer) }
            [1, dummy_loc; 2, dummy_loc] (Hashtbl.create 1) [
            [], [PredVarB (1, TVar (typ "whole"), TVar (typ "p"), dummy_loc);
                 PredVarU (1, TVar anchor, dummy_loc)];
            [PredVarB (1, TVar (typ "opened"), TVar param, dummy_loc)],
            [PredVarB (2, TVar (typ "arm"), TVar (typ "r"), dummy_loc);
             PredVarU (2, TVar (typ "anchor2"), dummy_loc)]] in
        let converged = match S.run session () with
          | S.Run_ok _ -> true
          | S.Backtrack _ | S.Abort _ -> false in
        converged, !joined, List.mem outer !given in
      let printer (converged, joined, given) =
        Printf.sprintf "converged %b, joined the answer %b, given the parameter %b"
          converged joined given in
      assert_equal ~printer (true, true, true) (run ~answered:[param, TCons (tuple, [TVar outer])] ());
      assert_equal ~msg:"the answer does not say what the parameter is"
        ~printer (false, true, true) (run ~answered:[] ());
      assert_equal ~msg:"the answer says that the parameter is something else"
        ~printer (false, true, true) (run ~answered:[
            param, TCons (tuple, [TCons (CNam "Int", [])]); outer, TCons (CNam "Bool", [])] ());
      assert_equal ~msg:"the arm waits for a package whose type is not known"
        ~printer (false, false, false) (run ~typed:false ~answered:[param, TCons (tuple, [])] ()));

  "Host.abd captures solver flags into results and leaves global refs untouched" >:: (fun () ->
      let saved_cand = !SearchConfig.num_abd_candidates_count
      and saved_flags = Defs.save_solver_flags () in
      Fun.protect ~finally:(fun () ->
          SearchConfig.num_abd_candidates_count := saved_cand;
          Defs.restore_solver_flags saved_flags) (fun () ->
          Terms.reset_state ();
          Defs.clear_solver_flags ();
          let n = Defs.VNam (Defs.Int_sort, "n") in
          let bvs = Defs.vars_of_list [n] in
          let q = { Defs.empty_q with uni_v = (fun v -> v = n) } in
          let leq a b = Terms.a_num (NumDefs.Leq (a, b, Defs.dummy_loc)) in
          let lin v = NumDefs.Lin (1, 1, v) in
          let brs : Problem.abd_branch list = [
            { is_nonrec = true; chi_pos = [];
              prem = [leq (NumDefs.Cst (0, 1)) (lin n)];
              concl = [leq (NumDefs.Cst (1, 1)) (lin n)] };
          ] in
          let pred = Problem.Pred.make ~kind:Invariant 1 in
          let call : Sort.abd_call = {
            bvs; rigid_params = Defs.VarSet.empty; under_contract = false; xbvs = [pred, bvs]; orig_ren = Hashtbl.create 1; b_of_v = Fun.id;
            upward_of = (fun _ _ -> false); nonparam_vars = Defs.VarSet.empty;
            allow_fractional = (fun _ -> false); round = 2; trace_site = "test";
            recover_caller = false; dissociate = false; neg_before_abd = true; settle_types = Fun.id; any_negatives = false } in
          SearchConfig.num_abd_candidates_count := 0;
          (match
             SearchWiring.Host.abd ~settings:Settings.default ~sort_negatives:true
               ~call_inputs:[] q call
               ~discard:SearchWiring.Host.no_discard brs []
           with
           | Error (_, flags) ->
             assert_bool "host failure must record num_candidates flag"
               flags.num_candidates;
             assert_bool "host must leave global num_abd_candidates_flag clear"
               (not !Defs.num_abd_candidates_flag)
           | Ok _ ->
             assert_failure "expected candidate-limit failure with abd_candidates_count=0");
          Defs.clear_solver_flags ();
          SearchConfig.num_abd_candidates_count := saved_cand;
          match
            SearchWiring.Host.abd ~settings:Settings.default ~sort_negatives:true
              ~call_inputs:[] q call
              ~discard:SearchWiring.Host.no_discard brs []
          with
          | Ok (_, flags) ->
            assert_bool "clean call must not set num_candidates" (not flags.num_candidates);
            assert_bool "clean call must not set num_timeout" (not flags.num_timeout);
            assert_bool "clean call must not set num_fail" (not flags.num_fail)
          | Error (exn, _) ->
            assert_failure ("expected passing Host.abd call, got: " ^
                            Printexc.to_string exn)));

  "pure finite-domain progress bypasses tight budget on lattice fixpoint" >:: (fun () ->
      let src = {|
lattice A, B
datatype Cap : lattice
datacons CA : Cap A
datacons CB : Cap B
external let need_a : ∀e[A ≤ e]. Cap e → Bool = "fun _ -> true"
external let touch : ∀e, f, g, h. Cap e → Cap f → Cap g → Cap h → Bool = "fun _ _ _ _ -> true"
let rec rot = fun b c1 c2 c3 c4 ->
  let _ = touch c1 c2 c3 c4 in
  if b then need_a c1 else rot True c2 c3 c4 c1
|} in
      let settings_on =
        { Settings.default with budget = 2; pure_lattice_bypass = true } in
      let _, annot =
        infer_source_with ~settings:settings_on src in
      InvarGenT.check_annotated annot;
      assert_bool "expected pure-lattice fixpoint to run past budget=2"
        (!SearchConfig.last_solve_pass > 2);
      (* Negative control: disabling pure_lattice_bypass hits budget=2. *)
      let settings_off =
        { Settings.default with budget = 2; pure_lattice_bypass = false } in
      match infer_source_with ~settings:settings_off src with
      | _ -> assert_failure "expected non-convergence with pure_lattice_bypass=false"
      | exception Terms.NoAnswer (Defs.Type_sort, "Answers do not converge", _, _) -> ());

  "#350: budget control respects Settings.budget and InvarGenT.infer derives omitted solver from check_excluded" >:: (fun () ->
      let src = {|
datatype Nat : int
datacons Z : Nat 0
datacons S : ∀n[0 ≤ n]. Nat n ⟶ Nat (n + 1)
let rec id = function Z -> Z | S x -> S (id x)
|} in
      ignore (infer_source_with ~settings:Settings.default src);
      (match infer_source_with ~settings:{ Settings.default with budget = 0 } src with
       | _ -> assert_failure "expected search to fail at budget=0"
       | exception Terms.NoAnswer (Defs.Type_sort, "Answers do not converge", _, _) -> ());
      (* Driver callback contract: omitting ~solver when supplying ~check_excluded
         derives the default solver from check_excluded []. *)
      Terms.reset_state ();
      Infer.reset_state ();
      let prog = InvarGenT.parse (Lexing.from_string src) in
      let called_with = ref [] in
      let check_excluded check_only =
        called_with := check_only :: !called_with;
        InvarGenT.solve_checked_with check_only in
      ignore (InvarGenT.infer_parsed (InvarGenT.infer ~check_excluded ~check:false) prog);
      assert_bool "InvarGenT.infer must call check_excluded [] when ~solver is omitted"
        (List.exists (fun xs -> xs = []) !called_with));

  "#350, #1162: CLI runs flagless end-to-end and rejects retired search flags" >:: (fun () ->
      let cli_options, _ = InvarGenT.cli_options () in
      let has_flag name =
        List.exists (fun ((flag, _, _), _) -> flag = name) cli_options in
      assert_bool "cli_options must not register -new_search" (not (has_flag "-new_search"));
      assert_bool "cli_options must not register -old_search" (not (has_flag "-old_search"));
      let tmp = Filename.temp_file "invargent_cli_flagless_" ".gadt" in
      let base = Filename.chop_suffix tmp ".gadt" in
      let gadti = base ^ ".gadti" in
      let cleanup () =
        List.iter InvarGenTTest.remove_if_exists [tmp; gadti] in
      Fun.protect ~finally:cleanup (fun () ->
          InvarGenTTest.write_text_file tmp
            "datatype Nat : int\n\
             datacons Z : Nat 0\n\
             datacons S : ∀n[0 ≤ n]. Nat n ⟶ Nat (n + 1)\n\
             let rec add = function Z -> (fun y -> y) | S x -> (fun y -> S (add x y))\n";
          let status, out =
            InvarGenTTest.run_invargent_cli ["-no_ml"; "-no_verif"; tmp] in
          assert_equal
            ~printer:InvarGenTTest.pr_process_status
            ~msg:("flagless CLI exit code:\n" ^ out)
            (Unix.WEXITED 0) status;
          assert_bool "flagless CLI must write .gadti" (Sys.file_exists gadti);
          let sig_text = input_file gadti in
          assert_bool ("unexpected signature: " ^ sig_text)
            (String.length sig_text > 0);
          List.iter (fun flag ->
              InvarGenTTest.remove_if_exists gadti;
              let st, err =
                InvarGenTTest.run_invargent_cli [flag; "-no_ml"; "-no_verif"; tmp] in
              assert_equal
                ~printer:InvarGenTTest.pr_process_status
                ~msg:(flag ^ " must exit 2 with unknown option:\n" ^ err)
                (Unix.WEXITED 2) st;
              assert_bool (flag ^ " output must mention unknown option: " ^ err)
                (Aux.contains err ("unknown option '" ^ flag ^ "'"));
              assert_bool (flag ^ " must not create .gadti") (not (Sys.file_exists gadti)))
            ["-old_search"; "-new_search";
             "-no_alien_prem"; "-passing_ineq_trs"; "-early_postcond_abd"]));

  "Search fixture: without postconditions (eval)" >::
    run_new_search_fixture "eval";
  "Search fixture: existential postcondition (avl_tree)" >::
    run_new_search_fixture "avl_tree";
  "Search jumps on a stalled demand and waits for a moving bound" >:: (fun () ->
      let passes lines =
        List.filter_map (fun line ->
            match String.split_on_char ' ' line with
            | "TRACE" :: "pass" :: n :: _ -> int_of_string_opt n
            | _ -> None) lines in
      let check name expected =
        let (), lines = Trace.capture (run_new_search_fixture name) in
        assert_equal ~msg:name expected (passes lines) in
      check "capped_climb" (List.init 10 Fun.id);
      check "redundant_supplier" [0; 1; 2; 3; 4; 8; 9];
      let src = input_file (TestFixtures.example_path "redundant_supplier" ^ ".gadt") in
      let status, out = InvarGenTTest.run_invargent_cli_on_source
          ["-trace"; "-no_ml"; "-no_verif"; "-convergence_step"; "8"] src in
      assert_equal ~msg:out (Unix.WEXITED 0) status;
      assert_equal (List.init 10 Fun.id) (passes (String.split_on_char '\n' out)));
  "#608: finite-cap capped_climb (5/6) keeps upper bound 5" >:: (fun () ->
      let cap_src = {|
datatype Nat
datacons Z : Nat
datacons S : Nat ⟶ Nat

datatype StepResult : int * int
datacons B : ∀m, n, k [m≤k ∧ k≤n+1 ∧ k≤m+5]. Integer k ⟶ StepResult (m, n)
external let step : ∀m, n [m≤n ∧ n≤m+6]. Integer m → Integer n → StepResult (m, n) =
  "fun m n -> B (min (n + 1) (m + 5))"

let rec climb m = efunction
  | Z -> m
  | S t -> let r = climb m t in
           let B u = step m r in u
|} in
      let expected =
        signature_tokens "∀n. Integer n → Nat → ∃k[k ≤ n + 5 ∧ n ≤ k].Integer k" in
      let sigs, annot = infer_source_with ~check:true cap_src in
      let actual = Terms.pr_to_str Terms.pr_typscheme (List.assoc "climb" sigs) in
      assert_bool ("default schedule must keep upper bound 5, got: " ^ actual)
        (signature_tokens actual = expected);
      Checker.check_program annot;
      let status, out = InvarGenTTest.run_invargent_cli_on_source
          ["-inform"; "-no_ml"; "-no_verif"; "-convergence_step"; "8"] cap_src in
      assert_equal ~msg:out (Unix.WEXITED 0) status;
      let climb_line =
        match List.find_opt (fun line -> Aux.contains line "val climb :")
                (String.split_on_char '\n' out) with
        | Some line -> line
        | None -> assert_failure ("missing val climb line in:\n" ^ out) in
      assert_bool ("-convergence_step 8 must keep upper bound 5, got: " ^ climb_line)
        (signature_tokens climb_line =
         signature_tokens "val climb : ∀n. Integer n → Nat → ∃k[k ≤ n + 5 ∧ n ≤ k].Integer k"));
  "Search fixture: order sort (order_security)" >::
    run_new_search_fixture "order_security";
  "Search fixture: lattice sort (lattice_guard)" >::
    run_new_search_fixture "lattice_guard";
  "#388: new search checks the written pattern precondition" >::
    run_new_search_fixture "pattern_written_precondition";

  "Search preserves #313 fractional-premise allowlist" >:: (fun () ->
      let frac_loop_src = {|
external let at_most_three_halves : ∀n[2 n ≤ 3]. Integer n → Bool = "fun _ -> true"
external let at_most_succ : ∀n, k[n ≤ k + 1]. Integer n → Integer k → Bool = "fun _ _ -> true"
let f b n =
  let rec loop k =
    if b then at_most_succ n k else loop k in
  if at_most_three_halves n then loop 0 else False
|} in
      let fl_sigs, fl_annot =
        infer_source_with ~check:true frac_loop_src in
      let fl_actual =
        Terms.pr_to_str Terms.pr_typscheme (List.assoc "f" fl_sigs) in
      assert_bool
        ("fractional-premise loop should tighten past n <= 3/2, got: " ^ fl_actual)
        (signature_tokens fl_actual =
         signature_tokens "∀n[n ≤ 0]. Bool → Integer n → Bool");
      Checker.check_program fl_annot;
      let written_frac_src = {|
external let mk_half : ∀x. Num x → ∃n[n ≤ 1/2 ∧ x ≤ n]. Integer n = "fun _ -> 0"
external let nonpos : ∀n[n ≤ 0]. Integer n → Bool = "fun n -> n <= 0"
let check_half : ∀x. Num x → Bool = fun x ->
  let n = mk_half x in nonpos n
|} in
      let wf_sigs, wf_annot =
        infer_source_with ~check:true written_frac_src in
      let wf_actual =
        Terms.pr_to_str Terms.pr_typscheme (List.assoc "check_half" wf_sigs) in
      assert_bool
        ("Search written fractional premise should keep ∀x. Num x → Bool, got: " ^ wf_actual)
        (signature_tokens wf_actual =
         signature_tokens "∀x. Num x → Bool");
      Checker.check_program wf_annot);

  "NumDefs.ratio compares large quotients without fixed-width overflow" >:: (fun () ->
      let big1 = 1 lsl 32 in
      let big2 = 1 lsl 33 in
      let r1 =
        NumDefs.div_ratio (NumDefs.ratio_of_pair big1 1)
          (NumDefs.ratio_of_pair 1 big1) in
      let r2 =
        NumDefs.div_ratio (NumDefs.ratio_of_pair big2 1)
          (NumDefs.ratio_of_pair 1 big1) in
      assert_bool "2^64 must not equal 2^65" (not (NumDefs.equal_ratio r1 r2));
      assert_bool "2^64 must equal itself" (NumDefs.equal_ratio r1 r1));

  "clean later abduction pass clears stale per-attempt budget flags" >:: (fun () ->
      (* Test on a failing descent (where post-convergence settlement does not
         run) so clearing is proven by [replace_abd_flags], not settlement. *)
      let b = Terms.fresh_typ_var () in
      let dummy_atom =
        Terms.Eqty (Terms.TVar b, Terms.ty_unit, Defs.dummy_loc) in
      let module Mock_host = struct
        include Default_int_host

        let abd ~settings:_ ~sort_negatives:_ ~call_inputs:_ _ ({round; _} : Sort.abd_call) ~discard:_ _ _ =
          if round = 0 then
            (* Pass 0 succeeds after an internal timeout flag was raised. *)
            Ok ((Defs.VarSet.empty, Defs.VarMap.empty, ([], [])),
                { Defs.empty_solver_flags with num_timeout = true })
          else if round = 1 then
            (* Pass 1 succeeds cleanly with a non-empty answer to advance to round 2. *)
            Ok ((Defs.VarSet.empty, Defs.VarMap.empty, ([], [dummy_atom])),
                Defs.empty_solver_flags)
          else
            (* Pass 2 fails cleanly with empty flags; stale num_timeout must stay clear. *)
            Error (Terms.NoAnswer (Defs.Num_sort, "clean fail", None, Defs.dummy_loc), Defs.empty_solver_flags)
      end in
      let module S = Search.Make (Empty_sorts) (Mock_host) in
      let brs = [
        [Terms.PredVarU (1, Terms.TVar b, Defs.dummy_loc)],
        [Terms.PredVarU (1, Terms.TVar b, Defs.dummy_loc)];
      ] in
      let q_mock = { Defs.empty_q with uni_v = (fun v -> v = b) } in
      match S.solve_clauses ~settings:Settings.default ~check_only:[] ~arms:[]
              q_mock [] (Hashtbl.create 1) brs with
      | Error (f, _) ->
        assert_bool "stale num_timeout from pass 0 must be cleared by clean later passes"
          (not f.flags.num_timeout)
      | Ok _ ->
        assert_failure "expected mock failure on round 2");

  "backtracking retries spend budget and stop with Answers do not converge" >:: (fun () ->
      (* Mock where [cut] always succeeds and round 2 always fails. Without
         charging retries against the round budget, round 1 retries forever. *)
      let check_budget budget =
        let abd_calls = ref 0 in
        let cut_calls = ref 0 in
        Terms.reset_state ();
        let b = Terms.fresh_typ_var () in
        let dummy_atom =
          Terms.Eqty (Terms.TVar b, Terms.ty_unit, Defs.dummy_loc) in
        let module Mock_host = struct
          include Default_int_host
          let cut sort _ d =
            incr cut_calls;
            Some (sort, d + 1)

          let abd ~settings:_ ~sort_negatives:_ ~call_inputs:_ _ ({round; _} : Sort.abd_call) ~discard:_ _ _ =
            incr abd_calls;
            if !abd_calls > 25 then
              failwith "unbounded retry loop exceeded safety cap";
            if round = 0 then
              Ok ((Defs.VarSet.empty, Defs.VarMap.empty, ([], [])),
                  Defs.empty_solver_flags)
            else if round = 1 then
              Ok ((Defs.VarSet.empty, Defs.VarMap.empty, ([], [dummy_atom])),
                  Defs.empty_solver_flags)
            else
              Error (Terms.NoAnswer (Defs.Num_sort, "mock fail", None, Defs.dummy_loc), Defs.empty_solver_flags)
        end in
        let module S = Search.Make (Empty_sorts) (Mock_host) in
        let brs = [
          [Terms.PredVarU (1, Terms.TVar b, Defs.dummy_loc)],
          [Terms.PredVarU (1, Terms.TVar b, Defs.dummy_loc)];
        ] in
        let q_mock = { Defs.empty_q with uni_v = (fun v -> v = b) } in
        let settings = { Settings.default with budget } in
        match S.solve_clauses ~settings ~check_only:[] ~arms:[]
                q_mock [] (Hashtbl.create 1) brs with
        | Ok _ -> assert_failure "expected timeout on repeating retry cycle"
        | Error (f, _) ->
          assert_bool "iter_timeout flag must be set" f.flags.iter_timeout;
          (match f.exn with
           | Terms.NoAnswer (_, "Answers do not converge", _, _) -> ()
           | other ->
             assert_failure
               ("expected Answers do not converge, got: " ^ Printexc.to_string other));
          assert_bool
            (Printf.sprintf "budget=%d: expected abd_calls <= %d, got %d"
               budget (budget + 1) !abd_calls)
            (!abd_calls <= budget + 1);
          assert_bool "at least one cut must have been attempted" (!cut_calls >= 1) in
      check_budget 4;
      check_budget 5);

  "over-budget prologue retry does not advance past budget" >:: (fun () ->
      let settings = { Settings.default with budget = 1 } in
      let p0 = Phase.initial settings in
      let quiet = phase_events in
      let p1 = match advance_phase settings p0 quiet with
        | Some p -> p
        | None -> assert_failure "pass 0 with budget=1 should advance to pass 1" in
      assert_equal ~printer:string_of_int 2 p1.entries;
      assert_equal ~printer:string_of_int 0 p1.measure.rounds_left;
      let prolog_ev = { quiet with prologue_finished = true; input_atoms = 2 } in
      (* Unretried pass 1 (entries = 2) still advances to pass 2. *)
      let p2 = Option.get (advance_phase settings p1 prolog_ev) in
      assert_equal ~msg:"the prologue exemption gives no credit" p1.measure p2.measure;
      (* After an initialization retry, pass 1 reaches entries = 4 with
         rounds_left = 0 and must NOT take the prologue exemption. *)
      let s3 = { Settings.default with budget = 3 } in
      let q0 = Phase.initial s3 in
      let q1 = Option.get (advance_phase s3 q0 quiet) in
      let q0_retry =
        Option.get (Phase.retry ~allow_finite_retry:false q0 ~after_failure:q1) in
      let q1_after_retry = Option.get (advance_phase s3 q0_retry quiet) in
      assert_equal ~printer:string_of_int 4 q1_after_retry.entries;
      assert_equal ~printer:string_of_int 0 q1_after_retry.measure.rounds_left;
      assert_bool "over-budget retried Nonrecursive_branches (entries=4) must stop"
        (Option.is_none (advance_phase s3 q1_after_retry prolog_ev)));

  (* The native order and lattice sorts check every tied maximal universal,
     so the refusal does not depend on which name comes first. *)
  split_tie_tests "installed Split" split_installed_invariant
    ~order_expected:(fun lower _ -> lower, lower)
    ~lattice_expected:(fun lower _ -> lower, lower);

  "#1290: an invariant takes an atom on an index opened around it" >:: (fun () ->
      let open Defs in
      let index name = VNam (Int_sort, name) in
      let sibling = index "j" and inside = index "z" in
      (* Variables of one block are compared by name. *)
      List.iter (fun (around, owned) ->
          List.iter (fun same_block ->
              let split = split_opened ~same_block ~around ~owned ~sibling ~inside in
              let var v = NumDefs.Lin (1, 1, v) in
              let num a = Terms.A (Num_atom a) in
              let leq u v = num (NumDefs.Leq (u, v, dummy_loc))
              and eq u v = num (NumDefs.Eq (u, v, dummy_loc)) in
              let taken atom =
                let residuum, (vs, answer) = split [atom] in
                let shown = Terms.pr_to_str Terms.pr_formula in
                assert_equal ~printer:shown [] residuum;
                assert_equal ~printer:shown [atom] answer;
                assert_bool "the invariant does not quantify the outer index"
                  (not (List.mem around vs)) in
              taken (leq (var owned) (var around));
              taken (leq (var around) (var owned));
              taken (eq (var owned) (var around));
              taken (eq (var around) (NumDefs.Add [var owned; Cst (1, 1)]));
              let refused why atoms =
                match split atoms with
                | exception Terms.NoAnswer (Int_sort, msg, _, _)
                | exception Terms.NoAnswer (Num_sort, msg, _, _) ->
                  assert_bool (why ^ ": " ^ msg)
                    (List.mem msg ["Quantifier violation (numeric inequality)";
                                   "Quantifier violation (numeric equation)";
                                   "Escaping universal variable"])
                | _ -> assert_failure ("accepted " ^ why) in
              refused "a sibling's index" [leq (var owned) (var sibling)];
              refused "an index opened inside" [leq (var owned) (var inside)];
              refused "an atom on the outer index alone" [leq (Cst (0, 1)) (var around)];
              refused "a sibling's index beside the outer one"
                [leq (var owned) (NumDefs.Add [var around; var sibling])];
              refused "a sibling's index equal to the parameter" [eq (var owned) (var sibling)])
            [true; false])
        [index "m", index "n"; index "n", index "m"]);

  "#1356: an invariant takes an order or lattice atom on an index opened around it" >:: (fun () ->
      let open Defs in
      let check sort leq eq =
        let index name = VNam (sort, name) in
        let sibling = index "j" and inside = index "z" in
        List.iter (fun (around, owned) ->
            List.iter (fun same_block ->
                let split = split_opened ~same_block ~around ~owned ~sibling ~inside in
                let shown = Terms.pr_to_str Terms.pr_formula in
                List.iter (fun atom ->
                    let residuum, (vs, answer) = split [atom] in
                    assert_equal ~printer:shown [] residuum;
                    assert_equal ~printer:shown [atom] answer;
                    assert_bool "the invariant does not quantify the outer index"
                      (not (List.mem around vs)))
                  [leq (Some owned) (Some around); leq (Some around) (Some owned); eq owned around];
                let refused why atoms =
                  match split atoms with
                  | exception Terms.NoAnswer (s, msg, _, _) when s = sort ->
                    assert_bool (why ^ ": " ^ msg)
                      (List.mem msg [String.capitalize_ascii (sort_str sort) ^ " quantifier violation";
                                     "Escaping universal variable"])
                  | _ -> assert_failure ("accepted " ^ why) in
                refused "a sibling's index" [leq (Some owned) (Some sibling)];
                refused "an index opened inside" [leq (Some owned) (Some inside)];
                refused "an atom on the outer index alone" [leq (Some around) None];
                refused "a sibling's index beside the outer one"
                  [leq (Some owned) (Some around); leq (Some around) (Some sibling)];
                refused "a sibling's index equal to the parameter" [eq owned sibling])
              [true; false])
          [index "m", index "n"; index "n", index "m"] in
      OrderDefs.with_order OrderDefs.empty_poset (fun () ->
          let term = function Some v -> OrderDefs.OVar v | None -> OrderDefs.Bot in
          check Order_sort
            (fun u v -> Terms.A (Order_atom (OrderDefs.Leq (term u, term v, dummy_loc))))
            (fun u v -> Terms.A (Order_atom (OrderDefs.Eq (OVar u, OVar v, dummy_loc)))));
      LatticeDefs.with_lattice LatticeDefs.empty_poset (fun () ->
          let term = function Some v -> LatticeDefs.LVar v | None -> LatticeDefs.Bot in
          check Lattice_sort
            (fun u v -> Terms.A (Lattice_atom (LatticeDefs.Leq (term u, term v, dummy_loc))))
            (fun u v -> Terms.A (Lattice_atom (LatticeDefs.Eq (LVar u, LVar v, dummy_loc))))));

  "finite-domain retry bypass allows fresh lattice discard and halts on repeat" >:: (fun () ->
      let check_sorts label sorts =
        let module MS = Sorts.Make (struct let sorts = sorts end) in
        let v = Defs.VNam (Defs.Lattice_sort, "l") in
        let a1 = Terms.A (Terms.Lattice_atom
          (LatticeDefs.Eq (LatticeDefs.LVar v, LatticeDefs.Bot, Defs.dummy_loc))) in
        let a2 = Terms.A (Terms.Lattice_atom
          (LatticeDefs.Eq (LatticeDefs.LVar v, LatticeDefs.Top, Defs.dummy_loc))) in
        assert_bool (label ^ ": fresh lattice discard must be detected")
          (MS.has_new_finite_discard ~sort:Defs.Lattice_sort ~prev:[[a1]] ~next:[[a2]; [a1]]);
        assert_bool (label ^ ": repeated equivalent lattice discard must be rejected")
          (not (MS.has_new_finite_discard ~sort:Defs.Lattice_sort ~prev:[[a1]] ~next:[[a1]]));
        assert_bool (label ^ ": non-finite sort never triggers finite retry bypass")
          (not (MS.has_new_finite_discard ~sort:Defs.Num_sort ~prev:[] ~next:[[a1]])) in
      check_sorts "installed" SearchWiring.native_sorts;
      let s0 = { Settings.default with budget = 0 } in
      let p0 = Phase.initial s0 in
      assert_bool "retry at rounds_left=0 refused without allow_finite_retry"
        (Option.is_none (Phase.retry ~allow_finite_retry:false p0 ~after_failure:p0));
      assert_bool "retry at rounds_left=0 allowed with allow_finite_retry"
        (Option.is_some (Phase.retry ~allow_finite_retry:true p0 ~after_failure:p0)));

  "#1208: a round visits premises in proportion to the constraint of a local function's calls" >:: (fun () ->
      (* The nth call is solved under a premise of n equations, so the
         constraint grows fourfold when the calls double. *)
      let visits calls =
        let src = String.concat "\n"
            (["let f = fun u ->"; "  let rec g = fun k -> (fun z -> k) in"]
             @ List.init calls (fun _ -> "  let _ = g True in")
             @ ["  g True"]) in
        let visited = ref 0 in
        let settings = { (SearchWiring.settings_of_globals ()) with
                         on_premise_visit = (fun () -> incr visited) } in
        ignore (infer_source_with ~settings ~check:false src);
        !visited in
      let once = visits 25 and twice = visits 50 in
      assert_bool
        (Printf.sprintf "expected under 5 times the visits for twice the calls, got %d and %d"
           once twice)
        (0 < once && twice < 5 * once));

  "#339: liquid_simplex_step_4 charges each pass 8 retry and return to pass 9" >:: (fun () ->
      let src = input_file (TestFixtures.example_path "liquid_simplex_step_4" ^ ".gadt") in
      let saved_flags = Defs.save_solver_flags () in
      let check budget expected =
        (* Count entries independently so a retry that resets the phase
           counter fails on the spot, even if the search would loop. *)
        let entries = ref 0 and visits = ref [] in
        let on_pass ~pass_count ~restart:_ ~retry ~supplier:_ pass =
          incr entries;
          if !entries > budget + 1 then
            assert_failure (Printf.sprintf "budget %d admitted entry %d (pass %d)"
                              budget !entries pass);
          assert_equal ~msg:"phase entries" ~printer:string_of_int !entries pass_count;
          if pass >= 8 || retry then visits := (pass, retry) :: !visits in
        let settings = { (SearchWiring.settings_of_globals ()) with budget; on_pass } in
        match infer_source_with ~settings ~check:false src with
        | exception Terms.NoAnswer (_, "Answers do not converge", _, _) ->
          assert_bool "iteration timeout flag must be set" !Defs.iter_timeout_flag;
          assert_equal ~printer:string_of_int (budget + 1) !entries;
          assert_equal ~msg:"widening passes"
            ~printer:(fun xs -> String.concat ", " (List.map (fun (pass, retry) ->
                string_of_int pass ^ (if retry then " retry" else "")) xs))
            expected (List.rev !visits)
        | _ -> assert_failure "expected iteration timeout" in
      Fun.protect ~finally:(fun () -> Defs.restore_solver_flags saved_flags) (fun () ->
          (* Each item replay would start a fresh search with its own budget. *)
          Strategy.without ["affine_retry"; "joint_retry"] (fun () ->
              let first = [8, false; 9, false; 8, true; 9, false] in
              check 11 first;
              check 13 (first @ [8, true; 9, false]))));

  "#1520: the search for a parameter spends the rounds of the whole search" >:: (fun () ->
      let prelude =
        "external let below : ∀m, n[m ≤ n]. Integer m → Integer n → Bool = \"fun _ _ -> true\"\n\
         external let some : ∀a. Bool → a = \"fun _ -> assert false\"\n\
         datatype Arm\ndatacons A : Arm\ndatacons B : Arm\ndatacons C : Arm\n\
         datatype List : type * num\n\
         datacons LNil : ∀a. List (a, 0)\n\
         datacons LCons : ∀n, a[0 ≤ n]. a * List (a, n) ⟶ List (a, n + 1)\n" in
      let check ?(check = false) label budget ~accepted last source =
        let entries = ref 0 in
        let on_pass ~pass_count ~restart:_ ~retry:_ ~supplier:_ pass =
          incr entries;
          if !entries > budget + 1 then
            assert_failure (Printf.sprintf "%s: budget %d admitted entry %d (pass %d)"
                              label budget !entries pass);
          assert_equal ~msg:(label ^ ": phase entries") ~printer:string_of_int
            !entries pass_count in
        let settings = { (SearchWiring.settings_of_globals ()) with
                         budget; on_pass; on_solve_begin = (fun () -> entries := 0) } in
        let found = match infer_source_with ~settings ~check (prelude ^ source) with
          | _ -> true
          | exception Terms.NoAnswer _ -> false in
        assert_equal ~msg:label ~printer:string_of_bool accepted found;
        assert_equal ~msg:(label ^ ": entries of the last search") ~printer:string_of_int
          last !entries in
      let saved_flags = Defs.save_solver_flags () in
      Fun.protect ~finally:(fun () -> Defs.restore_solver_flags saved_flags) (fun () ->
          check "every parameter fails" 11 ~accepted:false 12
            "let f = fun u -> let x = some True in let a = efunction A -> 6 | B -> x | C -> 5 in let r = a A in let _ = below r 2 in below x u";
          check "wrong parameters use up the rounds" 11 ~accepted:true 12
            "let f = fun u v w z -> let x = some True in let y = some True in let a = efunction A -> x | B -> 7 in let b = efunction A -> y | B -> 5 in let r = a A in let s = b A in let _ = below x u in let _ = below x v in let _ = below y w in let _ = below y z in let _ = below u r in below w s";
          check ~check:true "an earlier answer resumes" 14 ~accepted:true 15
            "let f = fun u -> let x = some True in let a = efunction A -> x | B -> 6 | C -> 5 in let r = a B in let _ = below u r in let _ = below u x in let _ = below u 9 in let rec append = function LNil -> (fun l -> l) | LCons (x, xs) -> (fun l -> LCons (x, append xs l)) in append"));

  "#1520: a search that fails is repeated without parameters for arms" >:: (fun () ->
      let prelude =
        "external let below : ∀m, n[m ≤ n]. Integer m → Integer n → Bool = \"fun _ _ -> true\"\n\
         external let some : ∀a. Bool → a = \"fun _ -> assert false\"\n\
         datatype Arm\ndatacons A : Arm\ndatacons B : Arm\ndatacons C : Arm\n" in
      let fails = "let f = fun u -> let x = some True in let a = efunction A -> 6 | B -> x | C -> 5 in let r = a A in let _ = below r 2 in below x u"
      (* The search with the index of another arm spends every round. *)
      and runs_out = "let f = fun u -> let x = some True in let a = efunction A -> x | B -> 7 | C -> 6 in let r = a B in let _ = below u x in let _ = below r u in below 5 r" in
      let retries ?settings source =
        let refused, trace = Trace.capture (fun () ->
            match infer_source_with ?settings ~check:false (prelude ^ source) with
            | _ -> false
            | exception Terms.NoAnswer _ -> true) in
        assert_bool "expected a refusal" refused;
        List.exists (String.starts_with ~prefix:"TRACE solve retry=plain_arms") trace in
      assert_bool "the settings of the driver" (retries fails);
      assert_bool "explicit settings"
        (not (retries ~settings:(SearchWiring.settings_of_globals ()) fails));
      assert_bool "no round left for a parameter" (not (retries runs_out)));

  "Phase.resume matches old re-entry at pass+1 across converged passes, restarts, and supplier states" >:: (fun () ->
      let settings = Settings.default in
      let quiet = phase_events in
      let expected_resumed_facts ~next_pass =
        let m = {
          iter_no = next_pass;
          jump_at = settings.widen_after;
          initstep = false;
          fallback_postcond = false;
          supplier_pass = None;
        } in
        fst (model_step_facts ~disj_step:SearchConfig.disj_step
               ~sort_negatives_after:settings.sort_negatives_after m) in
      let p0 = Phase.initial settings in
      let p1 = Option.get (advance_phase settings p0 quiet) in
      (* Prologue stages cannot converge and must raise Invalid_argument. *)
      let assert_invalid_resume label ph =
        match Phase.resume settings ph with
        | exception Invalid_argument _ -> ()
        | _ -> assert_failure ("expected Invalid_argument for " ^ label) in
      assert_invalid_resume "No_postconditions" p0;
      assert_invalid_resume "Nonrecursive_branches" p1;
      (* Quiet sequence passes 2..budget: resume succeeds for 2..budget-1 and
         returns None at pass = budget (rounds_left = 0). *)
      let rec check_quiet ph =
        if ph.Phase.measure.rounds_left = 0 then
          assert_equal ~msg:"rounds_left=0 must return None" None (Phase.resume settings ph)
        else (
          let res = Option.get (Phase.resume settings ph) in
          assert_equal ~printer:string_of_int (ph.elapsed + 1) res.elapsed;
          assert_equal ~printer:string_of_int (ph.entries + 1) res.entries;
          assert_equal ~printer:string_of_int (ph.measure.rounds_left - 1) res.measure.rounds_left;
          assert_equal ~msg:(Printf.sprintf "resumed facts at pass %d" res.elapsed)
            (expected_resumed_facts ~next_pass:res.elapsed)
            (Phase.facts res);
          match advance_phase settings ph quiet with
          | None -> assert_failure "unexpected exhaustion before rounds_left=0"
          | Some ph' -> check_quiet ph') in
      let p2 = Option.get (advance_phase settings p1 quiet) in
      check_quiet p2;
      (* After a doubled restart window (restart at pass 8 sets jump_at=19),
         Phase.resume must reset the widening window back to widen_after (8). *)
      let rec advance_to target ph =
        if ph.Phase.elapsed = target then ph
        else advance_to target (Option.get (advance_phase settings ph quiet)) in
      let p8 = advance_to 8 p2 in
      let p9_restart = Option.get (advance_phase settings p8 { quiet with postcond_restarted = true }) in
      assert_invalid_resume "Restart_base" p9_restart;
      let p10_settling = Option.get (advance_phase settings p9_restart quiet) in
      assert_bool "pass 10 after restart is still Strengthening under doubled window"
        (not (Phase.facts p10_settling).widen);
      let p11_resumed = Option.get (Phase.resume settings p10_settling) in
      assert_equal ~printer:string_of_int 0 p11_resumed.measure.rounds_left;
      assert_bool "Phase.resume resets doubled restart window back to Widening"
        (Phase.facts p11_resumed).widen;
      assert_equal ~msg:"resumed pass 11 matches old re-entry"
        (expected_resumed_facts ~next_pass:11) (Phase.facts p11_resumed);
      (* After supplier = Tried, Phase.resume resets supplier to Untried. *)
      let p9_sup = Option.get (advance_phase settings p8 { quiet with request_supplier = true }) in
      assert_bool "supplier Now at pass 9" (Phase.facts p9_sup).recover_caps;
      let p10_tried = Option.get (advance_phase settings p9_sup quiet) in
      assert_bool "supplier Tried at pass 10 cannot retry"
        (not (Phase.facts p10_tried).can_try_supplier);
      let p11_sup_reset = Option.get (Phase.resume settings p10_tried) in
      assert_bool "Phase.resume resets supplier to Untried"
        (Phase.facts p11_sup_reset).can_try_supplier;
      assert_bool "Phase.resume does not activate recover_caps"
        (not (Phase.facts p11_sup_reset).recover_caps));

  "seeded resume preserves non-identity q.b_renaming witness and charges remaining rounds" >:: (fun () ->
      let open Defs in
      let open Terms in
      Terms.reset_state ();
      let b_neg = VNam (Type_sort, "bn") in
      let b_pos = VNam (Type_sort, "bp") in
      let b_caller = VNam (Type_sort, "b_caller") in
      let w = VNam (Type_sort, "tw") in
      let box = CNam "Box" in
      let seen_pos_vars = ref [] in
      let abd_rounds = ref [] in
      let mode = ref `Producer in
      let module Mock_host = struct
        include Default_int_host
        let abd ~settings:_ ~sort_negatives:_ ~call_inputs:_ _ ({round; _} : Sort.abd_call)
            ~discard:_ brs _ =
          abd_rounds := round :: !abd_rounds;
          (* Record any witness argument of [Box v] equated to [b_pos] in conclusions. *)
          List.iter (fun (br : Problem.abd_branch) ->
              List.iter (function
                  | Eqty (TVar v1, TCons (c, [TVar v2]), _)
                  | Eqty (TCons (c, [TVar v2]), TVar v1, _)
                    when v1 = b_pos && c = box ->
                    seen_pos_vars := v2 :: !seen_pos_vars
                  | _ -> ()) br.concl) brs;
          let has_caller =
            List.exists (fun (br : Problem.abd_branch) ->
                List.exists (function
                    | Eqty (TVar v, _, _) when v = b_caller -> true
                    | _ -> false) br.concl) brs in
          if has_caller then
            Error (NoAnswer (Type_sort, "caller obligation failed", None, dummy_loc),
                   empty_solver_flags)
          else
            match !mode with
            | `Producer ->
              if round = 0 then
                Ok ((VarSet.empty, VarMap.empty,
                     ([w], [Eqty (TVar b_neg, TCons (box, [TVar w]), dummy_loc)])),
                    empty_solver_flags)
              else
                Ok ((VarSet.empty, VarMap.empty, ([], [])), empty_solver_flags)
            | `Resume_converge ->
              Ok ((VarSet.empty, VarMap.empty, ([], [])), empty_solver_flags)
            | `Resume_diverge ->
              (* Deepen the innermost Box witness from [br.prem] on every pass so
                 [sol2] strictly grows and exhausts the seed's remaining rounds. *)
              let rec innermost = function
                | TCons (_, [t]) -> innermost t
                | TVar v -> Some v
                | _ -> None in
              let target =
                match brs with
                | br :: _ ->
                  (match List.find_map (function
                       | Eqty (TVar v, t, _) when v = b_neg -> innermost t
                       | Eqty (t, TVar v, _) when v = b_neg -> innermost t
                       | _ -> None) br.prem with
                   | Some v -> v
                   | None -> b_neg)
                | [] -> b_neg in
              let fresh = fresh_typ_var () in
              Ok ((VarSet.empty, VarMap.empty,
                   ([fresh], [Eqty (TVar target, TCons (box, [TVar fresh]), dummy_loc)])),
                  empty_solver_flags)
      end in
      let module S = Search.Make (Empty_sorts) (Mock_host) in
      let brs = [
        [PredVarU (1, TVar b_neg, dummy_loc)],
        [PredVarU (1, TVar b_pos, dummy_loc)];
      ] in
      let b_group = Hashtbl.create 8 in
      Hashtbl.replace b_group b_neg ();
      Hashtbl.replace b_group b_pos ();
      let q_mock = {
        empty_q with
        uni_v = (fun v -> Hashtbl.mem b_group v);
        same_as = (fun v b ->
            if Hashtbl.mem b_group b then Hashtbl.replace b_group v ());
        checkpoint = (fun () -> Aux.hashtbl_checkpoint b_group);
        cmp_v = (fun v1 v2 ->
            let g1 = Hashtbl.mem b_group v1 and g2 = Hashtbl.mem b_group v2 in
            if g1 && not g2 then Left_of
            else if not g1 && g2 then Right_of
            else Same_quant);
      } in
      let settings = { Settings.default with budget = 5 } in
      let session = S.prepare ~settings ~check_only:[] ~arms:[] q_mock [] (Hashtbl.create 1) brs in
      let conv = match S.run session () with
        | S.Run_ok c -> c
        | _ -> assert_failure "expected producer run to converge" in
      (* Producer ran passes 0, 1, 2; matchup_vars freshened the solution witness
         on positive [b_pos] into a non-identity entry in [q.b_renaming b_pos]. *)
      let sol_vs, _ =
        Problem.Pred.Map.find (Problem.Pred.make ~kind:Invariant 1)
          (S.converged_solution conv).sol in
      let sol_w = match sol_vs with
        | [v] -> v
        | _ -> assert_failure "expected one witness variable in producer solution" in
      let q = S.quantifier session in
      let pos_ren = Hashtbl.find q.b_renaming b_pos in
      let renamed_w =
        match VarMap.find_opt sol_w pos_ren with
        | Some v -> v
        | None -> assert_failure "expected solution witness to be registered in q.b_renaming b_pos" in
      assert_bool "positive occurrence must hold a non-identity renaming of the solution witness"
        (renamed_w <> sol_w);
      let seed = Option.get (S.resume_seed conv) in
      let next_phase = S.seed_phase seed in
      assert_equal ~printer:string_of_int 3 next_phase.elapsed;
      assert_equal ~printer:string_of_int 2 next_phase.measure.rounds_left;
      (* Resuming on the originating session via S.solve ~seed must reuse
         renamed_w without allocating a new witness. *)
      let checked = match S.check ~can_export:false conv with
        | Ok checked -> checked
        | Error _ -> assert_failure "expected the producer solution to pass the checks" in
      (* Another run of the session starts without the copies (#1471). *)
      let run_again () =
        mode := `Producer;
        (match S.run session () with
         | S.Run_ok _ -> ()
         | _ -> assert_failure "expected another producer run to converge");
        assert_bool "another run must make its own copy of the witness"
          (VarMap.find_opt sol_w (Hashtbl.find q.b_renaming b_pos) <> Some renamed_w) in
      run_again ();
      (* A guard keeps the tables of the answer that it strengthens. *)
      let strengthened = S.add_owner_guard ~owner:b_neg ~guard:[] conv in
      seen_pos_vars := [];
      mode := `Resume_converge;
      (match S.resume (Option.get (S.resume_seed strengthened)) () with
       | S.Run_ok _ -> ()
       | _ -> assert_failure "expected the strengthened answer to resume");
      assert_equal ~msg:"a strengthened answer must keep its copy of the witness"
        [renamed_w] !seen_pos_vars;
      run_again ();
      (match S.finish checked with
       | Ok res ->
         assert_equal ~msg:"the earlier answer must keep its copy of the witness"
           (Some renamed_w) (VarMap.find_opt sol_w (res.q_ops.b_renaming b_pos))
       | Error (f : Problem.failure) ->
         assert_failure ("expected the earlier answer to finish, got: " ^ Printexc.to_string f.exn));
      run_again ();
      seen_pos_vars := [];
      abd_rounds := [];
      mode := `Resume_converge;
      (match S.solve session ~seed () with
       | Ok res -> assert_equal ~printer:string_of_int 3 res.last_round
       | Error (f, _) ->
         assert_failure ("expected seeded solve to converge, got: " ^ Printexc.to_string f.exn));
      assert_equal ~msg:"resumed host must observe the exact same renamed witness"
        [renamed_w] !seen_pos_vars;
      assert_equal ~msg:"resumed solve must start at pass 3" [3] !abd_rounds;
      (* Contrast: a fresh session allocates a distinct witness name for b_pos,
         and solve rejects a seed from a different session. *)
      let fresh_session =
        S.prepare ~settings ~check_only:[] ~arms:[] q_mock [] (Hashtbl.create 1) brs in
      let mismatched_rejected =
        try ignore (S.solve fresh_session ~seed ()); false
        with Invalid_argument _ -> true in
      assert_bool "solve must reject a seed belonging to a different session"
        mismatched_rejected;
      let cfalse_branch_rejected =
        try
          ignore (S.solve session ~seed
                    ~branches:[{ Problem.is_nonrec = true; prem = [];
                                 concl = [CFalse dummy_loc] }] ());
          false
        with Invalid_argument _ -> true in
      assert_bool "solve must reject CFalse negative checks passed via ~branches"
        cfalse_branch_rejected;
      seen_pos_vars := [];
      mode := `Producer;
      (match S.run fresh_session () with
       | S.Run_ok _ -> ()
       | _ -> assert_failure "expected fresh-session run to converge");
      assert_bool "fresh session must allocate a different witness name"
        (List.exists (fun v -> v <> renamed_w) !seen_pos_vars);
      (* Restoring an omitted caller changes the verdict through S.solve ~seed. *)
      let brs_with_caller = brs @ [
        [PredVarU (1, TVar b_neg, dummy_loc)],
        [Eqty (TVar b_caller, ty_unit, dummy_loc)];
      ] in
      let caller_session =
        S.prepare ~settings ~check_only:[] ~arms:[]
          q_mock [] (Hashtbl.create 1) brs_with_caller in
      let producer_only =
        List.filter (fun (br : Problem.raw_branch) ->
            not (List.exists (function
                | Eqty (TVar v, _, _) when v = b_caller -> true
                | _ -> false) br.concl))
          (S.branches caller_session) in
      mode := `Producer;
      let prod_conv = match S.run caller_session ~branches:producer_only () with
        | S.Run_ok c -> c
        | _ -> assert_failure "expected producer-only subset to converge" in
      let prod_seed = Option.get (S.resume_seed prod_conv) in
      mode := `Resume_converge;
      (match S.solve caller_session ~seed:prod_seed ~branches:producer_only () with
       | Ok _ -> ()
       | Error (f, _) ->
         assert_failure ("expected producer-only seeded solve to stay Ok, got: " ^
                         Printexc.to_string f.exn));
      (match S.solve caller_session ~seed:prod_seed () with
       | Error ({ exn = NoAnswer (Type_sort, "caller obligation failed", _, _); _ }, _) -> ()
       | Ok _ ->
         assert_failure "restoring omitted caller via S.solve ~seed must change verdict to Error"
       | Error (f, _) ->
         assert_failure ("unexpected error on restored caller: " ^ Printexc.to_string f.exn));
      (* Budget charging: a diverging seeded run starting with rounds_left = 2
         executes passes 3, 4, 5 and stops with Answers do not converge. *)
      abd_rounds := [];
      mode := `Resume_diverge;
      match S.resume seed () with
      | S.Abort (f, _) ->
        assert_bool "iter_timeout must be set on seeded exhaustion" f.flags.iter_timeout;
        (match f.exn with
         | NoAnswer (_, "Answers do not converge", _, _) -> ()
         | other -> assert_failure ("unexpected exn: " ^ Printexc.to_string other));
        assert_equal ~msg:"seeded run must execute only its remaining rounds 3..5"
          [3; 4; 5] (List.rev !abd_rounds)
      | S.Run_ok c ->
        assert_failure (Printf.sprintf "expected Abort, got Run_ok at round %d (rounds=%s)"
                          (S.converged_round c)
                          (String.concat "," (List.map string_of_int (List.rev !abd_rounds))))
      | S.Backtrack (f, _) ->
        assert_failure (Printf.sprintf "expected Abort, got Backtrack: %s (rounds=%s)"
                          (Printexc.to_string f.exn)
                          (String.concat "," (List.map string_of_int (List.rev !abd_rounds)))));

  "call_inputs reach the host only on the starting pass and its backtracking retries" >:: (fun () ->
      let open Defs in
      let open Terms in
      Terms.reset_state ();
      let b = VNam (Type_sort, "tb") in
      let dummy_atom = Eqty (TVar b, ty_unit, dummy_loc) in
      let sample = sep_formulas [Eqty (TVar b, ty_unit, dummy_loc)] in
      let recorded = ref [] in
      let pass1_calls = ref 0 in
      let module Mock_host = struct
        include Default_int_host
        let cut sort _ d = if d < 1 then Some (sort, d + 1) else None
        let abd ~settings:_ ~sort_negatives:_ ~call_inputs _
            ({round; trace_site; _} : Sort.abd_call) ~discard:_ _ _ =
          recorded := (round, trace_site, List.length call_inputs) :: !recorded;
          if round = 0 then
            Ok ((VarSet.empty, VarMap.empty, ([], [dummy_atom])), empty_solver_flags)
          else if round = 1 && !pass1_calls = 0 then (
            incr pass1_calls;
            Error (NoAnswer (Type_sort, "trigger pass-0 retry", None, dummy_loc),
                   empty_solver_flags))
          else
            Ok ((VarSet.empty, VarMap.empty, ([], [])), empty_solver_flags)
      end in
      let module S = Search.Make (Empty_sorts) (Mock_host) in
      let brs = [
        [PredVarU (1, TVar b, dummy_loc)],
        [PredVarU (1, TVar b, dummy_loc)];
      ] in
      let q_mock = { empty_q with uni_v = (fun v -> v = b) } in
      let session =
        S.prepare ~settings:Settings.default ~check_only:[] ~arms:[]
          q_mock [] (Hashtbl.create 1) brs in
      (match S.run session ~call_inputs:[sample] () with
       | S.Run_ok _ -> ()
       | _ -> assert_failure "expected run with pass-0 retry to converge");
      let trace = List.rev !recorded in
      let pr_rec = List.map (fun (r, s, n) -> Printf.sprintf "(%d,%s,%d)" r s n) in
      assert_equal ~msg:"samples must appear on pass 0 and its retry, never on pass 1 or pass 2"
        ~printer:(fun l -> String.concat "; " (pr_rec l))
        [(0, "main", 1); (1, "main", 0); (0, "main", 1); (1, "main", 0); (2, "main", 0)]
        trace);

  "unchanged tpar preserves instantiated Extype parameters and sharing (#652)" >:: (fun () ->
      let open Defs in
      let open Terms in
      let run_mode mode =
        Terms.reset_state ();
        Hashtbl.replace sigma (Extype 1)
          ([delta; delta'], [PredVarB (1, tdelta, tdelta', dummy_loc)],
           [tdelta], Extype 1, [delta']);
        let b_outer = VNam (Type_sort, "b_outer") in
        let b_outer_call = VNam (Type_sort, "b_outer_call") in
        let b_pc_neg = VNam (Type_sort, "b_pc_neg") in
        let b_pc_pos = VNam (Type_sort, "b_pc_pos") in
        let p_neg = VNam (Type_sort, "p_neg") in
        let p_pos = VNam (Type_sort, "p_pos") in
        let anchor = VNam (Type_sort, "anchor") in
        let t_init = VNam (Type_sort, "t_init") in
        let t_out = VNam (Type_sort, "t_out") in
        let t_in = VNam (Type_sort, "t_in") in
        let t_alt = VNam (Type_sort, "t_alt") in
        let t_res = VNam (Type_sort, "t_res") in
        let reps = Hashtbl.create 16 in
        let rep v = try Hashtbl.find reps v with Not_found -> v in
        let q_mock = {
          empty_q with
          same_as = (fun v b -> Hashtbl.replace reps v (rep b));
          checkpoint = (fun () -> Aux.hashtbl_checkpoint reps);
          cmp_v = (fun v1 v2 ->
              let r1 = rep v1 and r2 = rep v2 in
              if r1 = b_outer && (r2 = t_in || r2 = t_alt) then Left_of
              else if (r1 = t_in || r1 = t_alt) && r2 = b_outer then Right_of
              else Same_quant);
          uni_v = (fun v -> v = b_outer || v = b_pc_neg);
          upward_of = (fun v1 v2 ->
              v2 = anchor && (v1 = t_out || v1 = t_in || v1 = t_alt));
        } in
        let brs = [
          [PredVarU (2, TVar b_outer, dummy_loc);
           PredVarB (1, TVar b_pc_neg, TVar p_neg, dummy_loc)],
          [PredVarU (2, TVar b_outer_call, dummy_loc);
           PredVarB (1, TVar b_pc_pos, TVar p_pos, dummy_loc);
           PredVarU (1, TVar anchor, dummy_loc)];
        ] in
        let prem_ex_args = ref [] in
        let caller_ex_args = ref [] in
        let find_ex_args target atoms =
          List.find_map (function
              | Eqty (TVar v, Fun (arg_ty, TCons (Extype 1, args)), _)
              | Eqty (Fun (arg_ty, TCons (Extype 1, args)), TVar v, _)
                when v = target -> Some (arg_ty, args)
              | _ -> None) atoms in
        let module Mock_host = struct
          include Default_unit_host
          let disjelim ~settings:_ _ ?previous_type:_ ~previous:_ ~bvs:_
              ~param_bvs:_ ~up_of_anchor:_ ~do_num:_ ~guess:_ ~initstep ?keep_indices:_
              ~residuum:_ _ =
            let payload =
              match mode with
              | `Shrink_tpar when not initstep ->
                TCons (tuple, [TVar t_res; TVar t_out])
              | `Replace_tpar when not initstep ->
                TCons (tuple, [TVar t_res; TVar t_out; TVar t_alt])
              | _ ->
                TCons (tuple, [TVar t_res; TVar t_out; TVar t_in]) in
            Ok (false, [], ([t_res], [Eqty (tdelta, payload, dummy_loc)]), [])
          let abd ~settings:_ ~sort_negatives:_ ~call_inputs:_ _
              ({round; _} : Sort.abd_call) ~discard:_ abd_brs _ =
            let prem_args =
              List.find_map (fun (br : Problem.abd_branch) ->
                  find_ex_args b_outer br.prem) abd_brs in
            let call_args =
              List.find_map (fun (br : Problem.abd_branch) ->
                  find_ex_args b_outer_call br.concl) abd_brs in
            prem_ex_args := (round, prem_args) :: !prem_ex_args;
            caller_ex_args := (round, call_args) :: !caller_ex_args;
            let ans =
              if round = 0 then
                [Eqty (TVar b_outer,
                       Fun (TVar t_out, TCons (Extype 1, [TVar t_init])),
                       dummy_loc)]
              else
                let should_equate =
                  match mode with
                  | `Shared -> round >= 1
                  | `Shrink_tpar | `Replace_tpar -> round = 1
                  | `Delayed_share -> round = 2 in
                if not should_equate then []
                else
                  match prem_args with
                  | Some (_, [TCons (t, [TVar v1; TVar v2])])
                    when t = tuple && v1 <> v2 ->
                    [Eqty (TVar v2, TVar v1, dummy_loc)]
                  | _ -> [] in
            Ok ((VarSet.empty, VarMap.empty, ([], ans)), empty_solver_flags)
        end in
        let module S = Search.Make (Empty_sorts) (Mock_host) in
        let settings = { Settings.default with budget = 5 } in
        let session =
          S.prepare ~settings ~check_only:[] ~arms:[]
            q_mock [1, dummy_loc] (Hashtbl.create 1) brs in
        let outcome =
          match S.run session () with
          | S.Run_ok c -> Ok (S.converged_round c)
          | S.Abort (f, _) -> Error f.exn
          | S.Backtrack (f, _) -> Error f.exn in
        outcome, List.rev !prem_ex_args, List.rev !caller_ex_args in
      (* (a) Instantiated sharing (v, v) matching the parameter type is kept in
             pc.sol and exposed to callers on round 2, converging at round 2. *)
      let out_shared, prems_shared, callers_shared = run_mode `Shared in
      (match out_shared with
       | Ok r ->
         assert_equal ~msg:"shared Extype must converge at round 2"
           ~printer:string_of_int 2 r
       | Error exn ->
         assert_failure ("expected `Shared mode to converge, got: " ^
                         Printexc.to_string exn));
      (match List.assoc_opt 2 prems_shared with
       | Some (Some (TVar a, [TCons (t, [TVar v1; TVar v2])]))
         when t = tuple && v1 = a && v2 = a -> ()
       | _ -> assert_failure "expected round 2 premise to keep shared Extype(a, a)");
      (match List.assoc_opt 2 callers_shared with
       | Some (Some (TVar a, [TCons (t, [TVar v1; TVar v2])]))
         when t = tuple && v1 = a && v2 = a -> ()
       | _ -> assert_failure "expected round 2 caller to see shared Extype(a, a)");
      (* (b) Equating the escaping parameter for the first time on round 2
             must not converge on round 2; it requires round 3. *)
      let out_delayed, prems_delayed, _ = run_mode `Delayed_share in
      (match out_delayed with
       | Ok r ->
         assert_equal ~msg:"delayed sharing must require round 3"
           ~printer:string_of_int 3 r
       | Error exn ->
         assert_failure ("expected `Delayed_share mode to converge, got: " ^
                         Printexc.to_string exn));
      (match List.assoc_opt 3 prems_delayed with
       | Some (Some (TVar a, [TCons (t, [TVar v1; TVar v2])]))
         when t = tuple && v1 = a && v2 = a -> ()
       | _ -> assert_failure "expected round 3 premise to preserve newly shared Extype");
      (* (c) When tpar shrinks from 2 params to 1 on round 2, esb_typ must
             re-stamp the stale 2-tuple to the new 1-tuple and converge at round 3. *)
      let out_shrink, prems_shrink, _ = run_mode `Shrink_tpar in
      (match out_shrink with
       | Ok r ->
         assert_equal ~msg:"shrunk tpar must converge at round 3"
           ~printer:string_of_int 3 r
       | Error exn ->
         assert_failure ("expected `Shrink_tpar mode to converge, got: " ^
                         Printexc.to_string exn));
      (match List.assoc_opt 2 prems_shrink with
       | Some (Some (_, [TCons (t, [TVar _])])) when t = tuple -> ()
       | _ -> assert_failure "expected round 2 premise to re-stamp shrunk 1-tuple");
      (* (d) When tpar replaces one parameter with a distinct variable while
             keeping arity 2 on round 2, same_tpar is false and esb_typ must
             re-stamp the tuple with two distinct variables instead of keeping
             the stale shared Extype(a, a). *)
      let out_replace, prems_replace, _ = run_mode `Replace_tpar in
      (match out_replace with
       | Ok r ->
         assert_equal ~msg:"replaced-param tpar must converge at round 3"
           ~printer:string_of_int 3 r
       | Error exn ->
         assert_failure ("expected `Replace_tpar mode to converge, got: " ^
                         Printexc.to_string exn));
      (match List.assoc_opt 2 prems_replace with
       | Some (Some (_, [TCons (t, [TVar v1; TVar v2])]))
         when t = tuple && v1 <> v2 -> ()
       | _ ->
         assert_failure "expected round 2 premise to re-stamp 2-tuple with distinct variables on parameter replacement"));

  "Search.finish recursively unwraps nested Extype parameter tuples (#652)" >:: (fun () ->
      let open Defs in
      let open Terms in
      Terms.reset_state ();
      Hashtbl.replace sigma (Extype 1)
        ([delta; delta'], [PredVarB (1, tdelta, tdelta', dummy_loc)],
         [tdelta], Extype 1, [delta']);
      Hashtbl.replace sigma (Extype 2)
        ([delta; delta'], [PredVarB (2, tdelta, tdelta', dummy_loc)],
         [tdelta], Extype 2, [delta']);
      let b_fn = VNam (Type_sort, "b_fn") in
      let b_pc1_neg = VNam (Type_sort, "b_pc1_neg") in
      let b_pc1_pos = VNam (Type_sort, "b_pc1_pos") in
      let p1_neg = VNam (Type_sort, "p1_neg") in
      let p1_pos = VNam (Type_sort, "p1_pos") in
      let a1 = VNam (Type_sort, "a1") in
      let b_pc2_neg = VNam (Type_sort, "b_pc2_neg") in
      let b_pc2_pos = VNam (Type_sort, "b_pc2_pos") in
      let p2_neg = VNam (Type_sort, "p2_neg") in
      let p2_pos = VNam (Type_sort, "p2_pos") in
      let a2 = VNam (Type_sort, "a2") in
      let t_cb = VNam (Type_sort, "t_cb") in
      let t_x = VNam (Type_sort, "t_x") in
      let t_y = VNam (Type_sort, "t_y") in
      let t_r1 = VNam (Type_sort, "t_r1") in
      let t_r2 = VNam (Type_sort, "t_r2") in
      let t_init = VNam (Type_sort, "t_init") in
      let q_mock = {
        empty_q with
        uni_v = (fun v -> v = b_fn || v = b_pc1_neg || v = b_pc2_neg);
        upward_of = (fun v1 v2 ->
            (v2 = a1 && v1 = t_cb) || (v2 = a2 && (v1 = t_x || v1 = t_y)));
      } in
      let brs = [
        [PredVarU (3, TVar b_fn, dummy_loc);
         PredVarB (1, TVar b_pc1_neg, TVar p1_neg, dummy_loc);
         PredVarB (2, TVar b_pc2_neg, TVar p2_neg, dummy_loc)],
        [PredVarB (1, TVar b_pc1_pos, TVar p1_pos, dummy_loc);
         PredVarU (1, TVar a1, dummy_loc);
         PredVarB (2, TVar b_pc2_pos, TVar p2_pos, dummy_loc);
         PredVarU (2, TVar a2, dummy_loc)];
      ] in
      let module Mock_host = struct
        include Default_unit_host
        let disjelim ~settings:_ _ ?previous_type:_ ~previous:_ ~bvs:_
            ~param_bvs:_ ~up_of_anchor ~do_num:_ ~guess:_ ~initstep:_ ?keep_indices:_
            ~residuum:_ _ =
          if up_of_anchor t_cb then
            Ok (false, [],
                ([t_r1], [Eqty (tdelta, TCons (tuple, [TVar t_r1; TVar t_cb]), dummy_loc)]),
                [])
          else
            Ok (false, [],
                ([t_r2], [Eqty (tdelta, TCons (tuple, [TVar t_r2; TVar t_x; TVar t_y]), dummy_loc)]),
                [])
        let abd ~settings:_ ~sort_negatives:_ ~call_inputs:_ _
            ({round; _} : Sort.abd_call) ~discard:_ _ _ =
          let ans =
            if round = 0 then
              [Eqty (TVar b_fn,
                     Fun (TVar t_x, Fun (TVar t_y, TCons (Extype 1, [TVar t_init]))),
                     dummy_loc)]
            else if round = 1 then
              [Eqty (TVar t_cb,
                     Fun (ty_unit, TCons (Extype 2, [TCons (tuple, [TVar t_x; TVar t_y])])),
                     dummy_loc)]
            else [] in
          Ok ((VarSet.empty, VarMap.empty, ([], ans)), empty_solver_flags)
      end in
      let module S = Search.Make (Empty_sorts) (Mock_host) in
      let settings = { Settings.default with budget = 5 } in
      let session =
        S.prepare ~settings ~check_only:[] ~arms:[]
          q_mock [1, dummy_loc; 2, dummy_loc] (Hashtbl.create 1) brs in
      match S.solve session () with
      | Error (f, _) ->
        assert_failure ("expected nested Extype solve to succeed, got: " ^
                        Printexc.to_string f.exn)
      | Ok res ->
        let _, phi = List.assoc 3 res.sol in
        let rec has_wrapped_tuple = function
          | TCons (Extype _, [TCons (t, _)]) when t = tuple -> true
          | TCons (_, args) -> List.exists has_wrapped_tuple args
          | Fun (t1, t2) -> has_wrapped_tuple t1 || has_wrapped_tuple t2
          | TVar _ | Alien _ -> false in
        assert_bool "exported solution must not retain wrapped Extype tuples"
          (not (List.exists (function
               | Eqty (t1, t2, _) -> has_wrapped_tuple t1 || has_wrapped_tuple t2
               | _ -> false) phi));
        let has_unwrapped_nested =
          List.exists (function
              | Eqty (TVar v, Fun (_, Fun (_, TCons (Extype 1, [Fun (_, TCons (Extype 2, [TVar _; TVar _]))]))), _)
              | Eqty (Fun (_, Fun (_, TCons (Extype 1, [Fun (_, TCons (Extype 2, [TVar _; TVar _]))]))), TVar v, _)
                when v = delta -> true
              | _ -> false) phi in
        assert_bool "expected outer Extype 1 to contain unwrapped 2-param Extype 2"
          has_unwrapped_nested);

  "TermHost.abd ~call_inputs rejects conflicting sample" >:: (fun () ->
      let open Defs in
      let open Terms in
      let run ~with_sample =
        Terms.reset_state ();
        let ta = VNam (Type_sort, "ta") in
        let bvs = VarSet.singleton ta in
        let br = host_branch [] [Eqty (TVar ta, TCons (CNam "Int", []), dummy_loc)] in
        let sample =
          sep_formulas [Eqty (TVar ta, TCons (booltype, []), dummy_loc)] in
        let call_inputs = if with_sample then [sample] else [] in
        match
          SearchWiring.Host.abd ~settings:Settings.default ~sort_negatives:true
            ~call_inputs empty_q (host_call ~bvs ~has_guards:false)
            ~discard:SearchWiring.Host.no_discard [br] []
        with
        | Ok ((_, _, ans), _) -> Ok ans
        | Error (exn, _) -> Error exn in
      (match run ~with_sample:false with
       | Ok _ -> ()
       | Error exn ->
         assert_failure ("expected host to accept without conflicting sample, got: " ^
                         Printexc.to_string exn));
      match run ~with_sample:true with
      | Error (NoAnswer (Type_sort, _, _, _)) -> ()
      | _ ->
        assert_failure "expected conflicting call_inputs sample to reject candidate");

  "SearchReplays combinators and Backtrack vs Abort routing" >:: (fun () ->
      let open Defs in
      let open Terms in
      let open SearchReplays.For_tests in
      let d : Search_impl.descent = {
        d_phase = Phase.initial Settings.default;
        d_seen_finite_states = Sorts.empty_finite_history;
      } in
      let mk_fail ?(sort = Type_sort) ?(flags = empty_solver_flags) ?(limit = false) msg : Problem.failure =
        { sort; exn = NoAnswer (sort, msg, None, dummy_loc); flags; limit } in
      let type_bt = Search_impl.Backtrack (mk_fail "type err", d) in
      let type_abort = Search_impl.Abort (mk_fail "type abort", d) in
      let num_bt = Search_impl.Backtrack (mk_fail ~sort:Num_sort "num err", d) in
      (* Returned Type_sort failure routes to on_replay when call_inputs is
         enabled without marking reached until a proposal runs (#472), and
         passes through when call_inputs is disabled. *)
      let hit, reached =
        TestFixtures.reached_during (fun () ->
            route_call_inputs type_bt
              ~on_replay:(fun _ -> true) ~on_passthrough:(fun _ -> false)) in
      assert_bool "Backtrack Type_sort must route to call_inputs" hit;
      assert_bool "route_call_inputs checks is_enabled without marking reached"
        (not (List.memq Strategy.call_inputs reached));
      Strategy.without ["call_inputs"] (fun () ->
          let hit = route_call_inputs type_bt
              ~on_replay:(fun _ -> true) ~on_passthrough:(fun _ -> false) in
          assert_bool "disabled call_inputs must pass through" (not hit));
      (* Raised (Abort) Type_sort failure and non-Type_sort failures must NOT
         consult Strategy.call_inputs. *)
      let (hit_abort, hit_num), reached_other =
        TestFixtures.reached_during (fun () ->
            let hit_abort = route_call_inputs type_abort
                ~on_replay:(fun _ -> true) ~on_passthrough:(fun _ -> false) in
            let hit_num = route_call_inputs num_bt
                ~on_replay:(fun _ -> true) ~on_passthrough:(fun _ -> false) in
            hit_abort, hit_num) in
      assert_bool "Abort Type_sort must not route to call_inputs" (not hit_abort);
      assert_bool "Backtrack Num_sort must not route to call_inputs" (not hit_num);
      assert_bool "call_inputs must stay unreached"
        (not (List.memq Strategy.call_inputs reached_other));
      (* preserving_reachable_assert: success merges numeric abduction flags;
         ordinary failure restores round and orig; limit surfaces without restoring. *)
      let reach_flags = { empty_solver_flags with num_candidates = true; deadcode = true } in
      let reach_orig = Search_impl.Backtrack (
          { sort = Type_sort;
            exn = NoAnswer (Type_sort, Problem.reachable_assert_msg, None, dummy_loc);
            flags = reach_flags;
            limit = false }, d) in
      let round = ref 3 in
      let dummy_session =
        Search_impl.prepare ~settings:Settings.default ~check_only:[] ~arms:[]
          empty_q [] (Hashtbl.create 1) [] in
      let conv_ok = match Search_impl.run dummy_session () with
        | Search_impl.Run_ok c -> c
        | _ -> assert_failure "expected empty session to converge" in
      (match
         preserving_reachable_assert
           ~get_round:(fun () -> !round) ~set_round:(fun r -> round := r)
           ~is_limit:(fun _ -> false) reach_orig
           (fun () -> round := 5; Search_impl.Run_ok conv_ok)
       with
       | Search_impl.Run_ok c ->
         let fl = Search_impl.converged_flags c in
         assert_bool "success merges saved num_candidates" fl.num_candidates;
         assert_bool "success does not merge saved deadcode" (not fl.deadcode)
       | _ -> assert_failure "expected Run_ok");
      (* Verify Search.Make.merge_num_abd_flags preserves non-numeric retry flags
         (such as order_timeout) on a genuine converged value. *)
      let module Flag_host = struct
        include Default_unit_host
        let abd ~settings:_ ~sort_negatives:_ ~call_inputs:_ _ _ ~discard:_ _ _ =
          Ok ((VarSet.empty, VarMap.empty, ([], [])),
              { empty_solver_flags with order_timeout = true })
      end in
      let module SF = Search.Make (Empty_sorts) (Flag_host) in
      let b_flag = VNam (Type_sort, "b_flag") in
      let flag_session =
        SF.prepare ~settings:Settings.default ~check_only:[] ~arms:[]
          { empty_q with uni_v = (fun v -> v = b_flag) } [] (Hashtbl.create 1)
          [[PredVarU (1, TVar b_flag, dummy_loc)], [PredVarU (1, TVar b_flag, dummy_loc)]] in
      let flag_conv = match SF.run flag_session () with
        | SF.Run_ok c -> c
        | _ -> assert_failure "expected flag_session to converge" in
      let merged_fl = SF.converged_flags (SF.merge_num_abd_flags reach_flags flag_conv) in
      assert_bool "merge_num_abd_flags merges saved num_candidates" merged_fl.num_candidates;
      assert_bool "merge_num_abd_flags preserves retry's order_timeout" merged_fl.order_timeout;
      assert_bool "merge_num_abd_flags does not merge saved deadcode" (not merged_fl.deadcode);
      round := 3;
      (match
         preserving_reachable_assert
           ~get_round:(fun () -> !round) ~set_round:(fun r -> round := r)
           ~is_limit:(fun _ -> false) reach_orig
           (fun () -> round := 7; Search_impl.Backtrack (mk_fail "ordinary", d))
       with
       | Search_impl.Backtrack (f, _) ->
         assert_bool "ordinary retry failure restores reachable assert"
           (Problem.is_reachable_assert f.exn);
         assert_equal ~msg:"ordinary retry failure restores saved round"
           ~printer:string_of_int 3 !round
       | _ -> assert_failure "expected restored Backtrack");
      round := 3;
      (match
         preserving_reachable_assert
           ~get_round:(fun () -> !round) ~set_round:(fun r -> round := r)
           ~is_limit:(fun _ -> false) reach_orig
           (fun () -> round := 9;
             Search_impl.Abort (Problem.not_converging ~flags:empty_solver_flags dummy_loc, d))
       with
       | Search_impl.Abort (f, _) ->
         assert_bool "solver limit after reachable assert must surface" f.limit;
         assert_equal ~msg:"surfacing limit keeps retry round" ~printer:string_of_int 9 !round
       | _ -> assert_failure "expected surfacing Abort limit");
      round := 3;
      (match
         preserving_reachable_assert
           ~get_round:(fun () -> !round) ~set_round:(fun r -> round := r)
           ~is_limit:(fun _ -> false) reach_orig
           (fun () -> round := 7; raise (NumDefs.Coefficient_overflow Defs.dummy_loc))
       with
       | Search_impl.Backtrack (f, _) ->
         assert_bool "overflow in the retry restores reachable assert"
           (Problem.is_reachable_assert f.exn);
         assert_equal ~msg:"overflow in the retry restores saved round"
           ~printer:string_of_int 3 !round
       | _ -> assert_failure "expected restored Backtrack after overflow");
      (* keeping: catches Coefficient_overflow and ordinary failures while
         keeping retry's last_round; surfaces limit after reachable assert. *)
      round := 2;
      (match keeping ~orig:type_bt (fun () -> round := 6; raise (NumDefs.Coefficient_overflow Defs.dummy_loc)) with
       | Search_impl.Backtrack (f, _) ->
         assert_equal "type err"
           (match f.exn with NoAnswer (_, m, _, _) -> m | _ -> "");
         assert_equal ~msg:"keeping retains retry round after coefficient overflow"
           ~printer:string_of_int 6 !round
       | _ -> assert_failure "expected orig after coefficient overflow");
      (match keeping ~orig:reach_orig (fun () ->
           Search_impl.Abort (Problem.not_converging ~flags:empty_solver_flags dummy_loc, d)) with
       | Search_impl.Abort (f, _) -> assert_bool "limit after reachable assert surfaces" f.limit
       | _ -> assert_failure "expected limit to surface through keeping"));

  "replay budget exhaustion and settings observers" >:: (fun () ->
      (* export_precondition must not run when initial convergence uses the full
         budget (budget = 2 -> converges at pass 2 with rounds_left = 0). *)
      let min_src = input_file (TestFixtures.example_path "exported_min_precondition" ^ ".gadt") in
      let begins = ref 0 and ends = ref 0 in
      let make_settings budget = {
        (SearchWiring.settings_of_globals ()) with
        budget;
        on_solve_begin = (fun () -> incr begins);
        on_solve_end = (fun _ _ -> incr ends);
      } in
      let saved_flags = Defs.save_solver_flags () in
      Fun.protect ~finally:(fun () -> Defs.restore_solver_flags saved_flags) (fun () ->
          let rejected_hidden, reached_hidden =
            TestFixtures.reached_during (fun () ->
                try
                  ignore (infer_source_with
                            ~settings:(make_settings 2) ~check:false min_src);
                  false
                with Terms.Contradiction (Defs.Num_sort, msg, _, _) ->
                  msg = NumDefs.hidden_extremum_msg) in
          assert_bool "budget=2 leaves rounds_left=0 so export_precondition cannot run"
            rejected_hidden;
          assert_bool "export_precondition stays unreached when budget is exhausted"
            (not (List.memq Strategy.export_precondition reached_hidden));
          (* With default budget, export_precondition succeeds and calls the
             custom settings' begin/end observers once per definition solve. *)
          begins := 0; ends := 0;
          ignore (infer_source_with
                    ~settings:(make_settings 11) ~check:true min_src);
          assert_bool "on_solve_begin must be called at least once" (!begins >= 1);
          assert_equal ~msg:"every solve begin pairs with exactly one solve end"
            ~printer:string_of_int !begins !ends;
          (* call_inputs with tight budget: producers converge at pass 2 with
             rounds_left = 0, so resuming all branches hits Answers do not converge. *)
          let obs_src = input_file (TestFixtures.example_path "observed_tag" ^ ".gadt") in
          let timed_out =
            try
              ignore (infer_source_with
                        ~settings:(make_settings 2) ~check:false obs_src);
              false
            with Terms.NoAnswer (_, "Answers do not converge", _, _) -> true in
          assert_bool "call_inputs must stop with Answers do not converge when producers spend budget"
            timed_out;
          assert_bool "iter_timeout flag must be set on producer budget exhaustion"
            !Defs.iter_timeout_flag));

  "settlement failures: raising check adapter and raising arm callback" >:: (fun () ->
      let open Defs in
      let open Terms in
      let module S = Search.Make (Empty_sorts) (Default_unit_host) in
      let end_events = ref [] in
      let settings = {
        Settings.default with
        on_solve_end = (fun status r -> end_events := (status, r) :: !end_events);
      } in
      (* 1. Unexpected exception escaping check (NumLogic.Projection_limit) must
            invoke on_solve_end "failed-after-convergence" and propagate. *)
      let check_raised =
        let session =
          S.prepare ~settings ~check_only:[] ~arms:[]
            empty_q [] (Hashtbl.create 1) [] in
        match S.run session () with
        | S.Run_ok conv ->
          (try
             ignore (S.finalize
                       ~check:(fun _ -> raise (NumLogic.Projection_limit NumDefs.Rows))
                       conv);
             false
           with NumLogic.Projection_limit NumDefs.Rows -> true)
        | S.Backtrack _ | S.Abort _ ->
          assert_failure "expected empty system to converge before settlement" in
      assert_bool "Projection_limit escaping check must propagate" check_raised;
      assert_equal ~msg:"raising check adapter must emit failed-after-convergence at round 2"
        [("failed-after-convergence", 2)] !end_events;
      (* 2. Contradiction raised by on_unreachable_arm inside finish must return
            Error with empty flags and emit failed-after-convergence in Search.Make.solve. *)
      end_events := [];
      let unreachable_arm =
        [Eqty (TCons (CNam "Int", []), TCons (booltype, []), dummy_loc)], [], dummy_loc in
      let arm_cb sort loc =
        raise (Contradiction (sort, "arm callback boom", None, loc)) in
      (match S.solve_clauses ~settings ~check_only:[] ~arms:[unreachable_arm]
               ~on_unreachable_arm:arm_cb empty_q [] (Hashtbl.create 1) [] with
       | Error (f, r) ->
         (match f.exn with
          | Contradiction (Type_sort, "arm callback boom", None, _) -> ()
          | other -> assert_failure ("unexpected exn: " ^ Printexc.to_string other));
         assert_equal ~msg:"settlement failure from finish must have empty flags"
           empty_solver_flags f.flags;
         assert_equal ~msg:"last_round must report round 2" ~printer:string_of_int 2 r;
         assert_equal ~msg:"raising arm callback must emit failed-after-convergence"
           [("failed-after-convergence", 2)] !end_events
       | Ok _ -> assert_failure "expected Error from raising arm callback");
      (* 3. In SearchReplays.solve, a Contradiction raised by on_unreachable_arm
            must clear stale global flags (e.g. iter_timeout from a prior solve),
            update last_solve_pass, and emit failed-after-convergence. *)
      let saved_flags = Defs.save_solver_flags () in
      let saved_pass = !SearchConfig.last_solve_pass in
      Fun.protect ~finally:(fun () ->
          Defs.restore_solver_flags saved_flags;
          SearchConfig.last_solve_pass := saved_pass) (fun () ->
          end_events := [];
          Defs.restore_solver_flags { empty_solver_flags with iter_timeout = true };
          SearchConfig.last_solve_pass := 99;
          let raised_arm =
            try
              ignore (SearchReplays.solve ~settings ~check_only:[]
                        ~arms:[unreachable_arm] ~on_unreachable_arm:arm_cb
                        ~uses_pos_assertions:false
                        empty_q [] (Hashtbl.create 1) []);
              false
            with Contradiction (Type_sort, "arm callback boom", None, _) -> true in
          assert_bool "arm callback Contradiction must propagate from SearchReplays.solve"
            raised_arm;
          assert_equal ~msg:"SearchReplays.solve must clear stale iter_timeout on finish Contradiction"
            empty_solver_flags (Defs.save_solver_flags ());
          assert_equal ~msg:"SearchReplays.solve must update last_solve_pass"
            ~printer:string_of_int 2 !SearchConfig.last_solve_pass;
          assert_equal ~msg:"SearchReplays.solve must emit failed-after-convergence once"
            [("failed-after-convergence", 2)] !end_events;
          (* 4. Unexpected exception from on_unreachable_arm in SearchReplays.solve
                must update last_solve_pass and emit failed-after-convergence once. *)
          end_events := [];
          SearchConfig.last_solve_pass := 99;
          let raised_unexpected =
            try
              ignore (SearchReplays.solve ~settings ~check_only:[]
                        ~arms:[unreachable_arm]
                        ~on_unreachable_arm:(fun _ _ -> failwith "arm unexpected")
                        ~uses_pos_assertions:false
                        empty_q [] (Hashtbl.create 1) []);
              false
            with Failure msg when msg = "arm unexpected" -> true in
          assert_bool "unexpected exception from finish must propagate" raised_unexpected;
          assert_equal ~msg:"unexpected finish exception must update last_solve_pass"
            ~printer:string_of_int 2 !SearchConfig.last_solve_pass;
          assert_equal ~msg:"unexpected finish exception must emit failed-after-convergence once"
            [("failed-after-convergence", 2)] !end_events;
          (* 5. Reachable assert false at a check_only location produces a typed
                check failure with clear flags; restore flags and last_solve_pass
                BEFORE invoking on_solve_end, so a raising observer sees cleared
                flags and cannot leave stale iter_timeout set afterwards. *)
          let observed_in_end = ref [] in
          let raising_settings = {
            Settings.default with
            on_solve_end = (fun status r ->
                observed_in_end :=
                  (status, r, Defs.save_solver_flags (), !SearchConfig.last_solve_pass)
                  :: !observed_in_end;
                failwith "observer boom");
          } in
          Defs.restore_solver_flags { empty_solver_flags with iter_timeout = true };
          SearchConfig.last_solve_pass := 99;
          let observer_raised =
            try
              ignore (SearchReplays.solve ~settings:raising_settings
                        ~check_only:[dummy_loc] ~uses_pos_assertions:false
                        empty_q [] (Hashtbl.create 1) [[], [CFalse dummy_loc]]);
              false
            with Failure msg when msg = "observer boom" -> true in
          assert_bool "raising on_solve_end must propagate" observer_raised;
          assert_equal ~msg:"on_solve_end must run once with restored empty flags and round 2"
            [("failed-after-convergence", 2, empty_solver_flags, 2)]
            !observed_in_end;
          assert_equal ~msg:"stale iter_timeout must remain cleared after raising observer"
            empty_solver_flags (Defs.save_solver_flags ());
          assert_equal ~msg:"last_solve_pass must remain updated after raising observer"
            ~printer:string_of_int 2 !SearchConfig.last_solve_pass;
          (* 6. A raising success observer on a converged solve must run once
                and leave round 2 and cleared flags visible after it raises. *)
          observed_in_end := [];
          Defs.restore_solver_flags { empty_solver_flags with iter_timeout = true };
          SearchConfig.last_solve_pass := 99;
          let success_observer_raised =
            try
              ignore (SearchReplays.solve ~settings:raising_settings
                        ~check_only:[] ~uses_pos_assertions:false
                        empty_q [] (Hashtbl.create 1) []);
              false
            with Failure msg when msg = "observer boom" -> true in
          assert_bool "raising success on_solve_end must propagate" success_observer_raised;
          assert_equal ~msg:"success on_solve_end must run once with restored empty flags and round 2"
            [("converged", 2, empty_solver_flags, 2)]
            !observed_in_end;
          assert_equal ~msg:"stale iter_timeout must remain cleared after raising success observer"
            empty_solver_flags (Defs.save_solver_flags ());
          assert_equal ~msg:"last_solve_pass must remain round 2 after raising success observer"
            ~printer:string_of_int 2 !SearchConfig.last_solve_pass));

    "#963: SearchWiring.earlier_guard_schedule contracts" >:: (fun () ->
      let saved_drop = !OCaml.drop_assert_false in
      let saved_since = !SearchConfig.num_neg_since in
      Fun.protect ~finally:(fun () ->
          OCaml.drop_assert_false := saved_drop;
          SearchConfig.num_neg_since := saved_since) (fun () ->
          OCaml.drop_assert_false := true;
          SearchConfig.num_neg_since := 1;
          let s_drop = SearchWiring.settings_of_globals () in
          assert_equal ~printer:string_of_int 1 s_drop.sort_negatives_after;
          assert_equal None (SearchWiring.earlier_guard_schedule s_drop);
          OCaml.drop_assert_false := false;
          let s_keep = SearchWiring.settings_of_globals () in
          assert_equal ~printer:string_of_int 2 s_keep.sort_negatives_after;
          (match SearchWiring.earlier_guard_schedule s_keep with
           | None -> assert_failure "expected earlier_guard_schedule under -keep_assert_false"
           | Some s_retry ->
             assert_equal ~printer:string_of_int 1 s_retry.sort_negatives_after;
             assert_equal ~printer:string_of_int s_keep.budget s_retry.budget;
             assert_equal s_keep.nodeadcode s_retry.nodeadcode;
             assert_equal s_keep.check_negatives s_retry.check_negatives;
             assert_bool "on_solve_begin must be preserved"
               (s_retry.on_solve_begin == s_keep.on_solve_begin);
             assert_bool "on_solve_end must be preserved"
               (s_retry.on_solve_end == s_keep.on_solve_end);
             assert_bool "on_pass must be preserved"
               (s_retry.on_pass == s_keep.on_pass);
             assert_equal ~msg:"retry schedule must not re-trigger itself"
               None (SearchWiring.earlier_guard_schedule s_retry));
          assert_equal ~msg:"non-matching sort_negatives_after must not trigger"
            None (SearchWiring.earlier_guard_schedule { s_keep with sort_negatives_after = 5 });
          SearchConfig.num_neg_since := max_int;
          let s_max = SearchWiring.settings_of_globals () in
          assert_equal ~printer:string_of_int max_int s_max.sort_negatives_after;
          assert_equal None (SearchWiring.earlier_guard_schedule s_max);
          SearchConfig.num_neg_since := -1;
          let s_neg = SearchWiring.settings_of_globals () in
          assert_equal ~msg:"negative num_neg_since must not trigger a no-op retry"
            None (SearchWiring.earlier_guard_schedule s_neg)));

    "#963: SearchReplays earlier_guard_schedule retry and observer contracts" >:: (fun () ->
      let open Defs in
      let open Terms in
      let saved_drop = !OCaml.drop_assert_false in
      let saved_nodead = !Defs.nodeadcode in
      let saved_flags = Defs.save_solver_flags () in
      let saved_pass = !SearchConfig.last_solve_pass in
      Fun.protect ~finally:(fun () ->
          OCaml.drop_assert_false := saved_drop;
          Defs.nodeadcode := saved_nodead;
          Defs.restore_solver_flags saved_flags;
          SearchConfig.last_solve_pass := saved_pass) (fun () ->
          (* 1. Explicit ?settings passed to SearchReplays.solve is authoritative
                even when OCaml.drop_assert_false is false; omitted ?settings
                retries and recovers guard_kills_sibling_arm. *)
          let guard_src =
            input_file (TestFixtures.example_path "guard_kills_sibling_arm" ^ ".gadt") in
          OCaml.drop_assert_false := false;
          Defs.nodeadcode := false;
          let explicit_rejected =
            try
              ignore (infer_source_with
                        ~settings:(SearchWiring.settings_of_globals ())
                        ~check:false guard_src);
              false
            with NoAnswer (_, msg, _, _) -> msg = Problem.reachable_assert_msg in
          assert_bool "explicit ?settings must not consult global -keep_assert_false for retry"
            explicit_rejected;
          let recovered, trace_ok =
            Trace.capture (fun () ->
                let sigs, _ = infer_source_with ~check:false guard_src in
                Format.asprintf "%a" Terms.pr_typscheme (List.assoc "f" sigs)) in
          assert_bool ("expected earlier_guard_schedule retry trace:\n" ^
                       String.concat "\n" trace_ok)
            (List.exists (String.starts_with ~prefix:"TRACE solve retry=earlier_guard_schedule") trace_ok);
          assert_bool ("unexpected recovered signature: " ^ recovered)
            (Aux.contains recovered "n ≤ 0");
          (* 2. Observer count (1 begin, 1 end) on search-stage recovery, ordinary
                retry failure restoration, post-convergence retry, solver-limit
                surfacing, empty search_negatives, and non-reachable-assert no-retry. *)
          let mk_observers () =
            let begins = ref 0 and ends = ref [] in
            let s = {
              (SearchWiring.settings_of_globals ()) with
              on_solve_begin = (fun () -> incr begins);
              on_solve_end = (fun status r -> ends := (status, r) :: !ends);
            } in
            begins, ends, s in
          (* 2a. Search-stage recovery invokes on_solve_begin/on_solve_end once. *)
          let begins, ends, base_s = mk_observers () in
          let retry_s = Option.get (SearchWiring.earlier_guard_schedule base_s) in
          let custom_check_excluded check_only ?written ?rigid_params ~uses_pos_assertions
              ~new_ex_types ~preserve cn =
            let q_ops, _, cn = Infer.prenexize_with_prefix cn in
            let rigid_inhabs = ref [] in
            let exty_res_of_chi, pre_brs, arms =
              Infer.normalize_with_arms ~allow_dead:true ~rigid_inhabs q_ops cn in
            let brs = Infer.simplify preserve q_ops pre_brs in
            SearchReplays.For_tests.solve_with_earlier_guard
              ~settings:base_s ~earlier_guard_settings:(Some retry_s)
              ~check_only ~arms ?written ?rigid_params ~rigid_inhabs:!rigid_inhabs
              ~uses_pos_assertions q_ops new_ex_types exty_res_of_chi brs in
          Terms.reset_state ();
          Infer.reset_state ();
          let prog = InvarGenT.parse (Lexing.from_string guard_src) in
          ignore (InvarGenT.infer_parsed
                    (InvarGenT.infer ~check_excluded:custom_check_excluded ~check:false) prog);
          assert_equal ~msg:"search-stage recovery must invoke on_solve_begin once"
            ~printer:string_of_int 1 !begins;
          assert_equal ~msg:"search-stage recovery must invoke on_solve_end once"
            [("converged", 2)] !ends;
          (* 2b. Ordinary retry failure restores original search-stage reachable-assert
                 failure, stage, round, and solver flags across distinct retry outcomes. *)
          let ta = VNam (Type_sort, "ta") and tb = VNam (Type_sort, "tb") in
          let eq_a = Eqty (TVar ta, ty_unit, dummy_loc)
          and eq_b = Eqty (TVar tb, ty_unit, dummy_loc) in
          (* 2b-i: Attempt 1 fails in search at round 2 with term_timeout = true;
             Attempt 2 uses check_negatives = false and generous term_abd_steps so
             it fails after convergence with Contradiction and empty flags. *)
          let begins, ends, s_fail = mk_observers () in
          let s_fail = { s_fail with sort_negatives_after = 2; budget = 6;
                                     check_negatives = true; term_abd_steps = 1 } in
          let r_fail = { s_fail with sort_negatives_after = 1;
                                     check_negatives = false; term_abd_steps = 700 } in
          Defs.restore_solver_flags { empty_solver_flags with deadcode = true };
          let raised, trace_fail =
            Trace.capture (fun () ->
                try
                  ignore (SearchReplays.For_tests.solve_with_earlier_guard
                            ~settings:s_fail ~earlier_guard_settings:(Some r_fail)
                            ~check_only:[] ~uses_pos_assertions:false
                            empty_q [] (Hashtbl.create 1)
                            [[], [eq_a; eq_b]; [], [eq_a]; [], [CFalse dummy_loc]]);
                  false
                with NoAnswer (Type_sort, msg, _, _) -> msg = Problem.reachable_assert_msg) in
          assert_bool "ordinary retry failure must restore original NoAnswer reachable_assert_msg" raised;
          assert_bool "ordinary retry failure must have attempted retry"
            (List.exists (String.starts_with ~prefix:"TRACE solve retry=earlier_guard_schedule") trace_fail);
          assert_equal ~printer:string_of_int 1 !begins;
          assert_equal [("failed", 2)] !ends;
          assert_equal ~printer:string_of_int 2 !SearchConfig.last_solve_pass;
          assert_equal ~msg:"ordinary retry failure must restore original term_timeout flag and clear stale deadcode"
            { empty_solver_flags with term_timeout = true } (Defs.save_solver_flags ());
          (* 2b-ii: Attempt 1 fails in search at round 2 with empty flags; Attempt 2
             fails in search at round 0 with term abduction failure and term_timeout = true. *)
          let begins, ends, s_fail2 = mk_observers () in
          let s_fail2 = { s_fail2 with sort_negatives_after = 2; budget = 6;
                                       check_negatives = true; term_abd_steps = 700 } in
          let r_fail2 = { s_fail2 with sort_negatives_after = 1; term_abd_steps = 0 } in
          Defs.restore_solver_flags { empty_solver_flags with deadcode = true };
          let raised2, trace_fail2 =
            Trace.capture (fun () ->
                try
                  ignore (SearchReplays.For_tests.solve_with_earlier_guard
                            ~settings:s_fail2 ~earlier_guard_settings:(Some r_fail2)
                            ~check_only:[] ~uses_pos_assertions:false
                            empty_q [] (Hashtbl.create 1)
                            [[], [eq_a]; [], [CFalse dummy_loc]]);
                  false
                with NoAnswer (Type_sort, msg, _, _) -> msg = Problem.reachable_assert_msg) in
          assert_bool "round-0 retry failure must restore round-2 reachable_assert_msg" raised2;
          assert_bool "round-0 retry failure must have attempted retry"
            (List.exists (String.starts_with ~prefix:"TRACE solve retry=earlier_guard_schedule") trace_fail2);
          assert_equal ~printer:string_of_int 1 !begins;
          assert_equal [("failed", 2)] !ends;
          assert_equal ~printer:string_of_int 2 !SearchConfig.last_solve_pass;
          assert_equal ~msg:"round-0 retry failure must restore original empty flags (not retry term_timeout)"
            empty_solver_flags (Defs.save_solver_flags ());
          (* 2c. Post-convergence reachable-assert refusal (round 2, empty flags)
                 retries with opposite check_negatives and fails at round 0 with
                 term_timeout = true; restores failed-after-convergence, round 2,
                 Contradiction, and empty flags. *)
          let begins, ends, s_post = mk_observers () in
          let s_post = { s_post with sort_negatives_after = 2;
                                     check_negatives = false; term_abd_steps = 700 } in
          let r_post = { s_post with sort_negatives_after = 1;
                                     check_negatives = true; term_abd_steps = 0 } in
          Defs.restore_solver_flags { empty_solver_flags with term_timeout = true; iter_timeout = true };
          let raised_post, trace_post =
            Trace.capture (fun () ->
                try
                  ignore (SearchReplays.For_tests.solve_with_earlier_guard
                            ~settings:s_post ~earlier_guard_settings:(Some r_post)
                            ~check_only:[] ~uses_pos_assertions:false
                            empty_q [] (Hashtbl.create 1)
                            [[], [eq_a]; [], [CFalse dummy_loc]]);
                  false
                with Contradiction (Type_sort, msg, _, _) -> msg = Problem.reachable_assert_msg) in
          assert_bool "post-convergence retry must restore Contradiction reachable_assert_msg" raised_post;
          assert_bool "post-convergence reachable assert must attempt retry"
            (List.exists (String.starts_with ~prefix:"TRACE solve retry=earlier_guard_schedule") trace_post);
          assert_equal ~printer:string_of_int 1 !begins;
          assert_equal [("failed-after-convergence", 2)] !ends;
          assert_equal ~printer:string_of_int 2 !SearchConfig.last_solve_pass;
          assert_equal ~msg:"post-convergence retry must restore original empty flags"
            empty_solver_flags (Defs.save_solver_flags ());
          (* 2c'. The retry's first pass returns and its second raises
                  Coefficient_overflow outside the search's own handlers. The
                  original refusal, round and flags come back. *)
          let begins, ends, s_ovf = mk_observers () in
          let s_ovf = { s_ovf with sort_negatives_after = 2; budget = 6;
                                   check_negatives = true; term_abd_steps = 700 } in
          let overflowed = ref false in
          let r_ovf = { s_ovf with
                        sort_negatives_after = 1;
                        on_pass = (fun ~pass_count:_ ~restart:_ ~retry:_ ~supplier:_ round ->
                            if round = 1 then begin
                              overflowed := true;
                              raise (NumDefs.Coefficient_overflow Defs.dummy_loc)
                            end) } in
          Defs.restore_solver_flags { empty_solver_flags with deadcode = true };
          let raised_ovf =
            try
              ignore (SearchReplays.For_tests.solve_with_earlier_guard
                        ~settings:s_ovf ~earlier_guard_settings:(Some r_ovf)
                        ~check_only:[] ~uses_pos_assertions:false
                        empty_q [] (Hashtbl.create 1)
                        [[], [eq_a]; [], [CFalse dummy_loc]]);
              false
            with
            | NoAnswer (Type_sort, msg, _, _) -> msg = Problem.reachable_assert_msg
            | NumDefs.Coefficient_overflow _ -> false in
          assert_bool "the retry must reach the pass that overflows" !overflowed;
          assert_bool "an overflow in the retry must restore reachable_assert_msg" raised_ovf;
          assert_equal ~printer:string_of_int 1 !begins;
          assert_equal [("failed", 2)] !ends;
          assert_equal ~printer:string_of_int 2 !SearchConfig.last_solve_pass;
          assert_equal ~msg:"an overflow in the retry must restore original empty flags"
            empty_solver_flags (Defs.save_solver_flags ());
          (* 2d. Solver limit on retry surfaces instead of restoring reachable-assert. *)
          let begins, ends, s_lim = mk_observers () in
          let s_lim = { s_lim with sort_negatives_after = 2; budget = 6 } in
          let r_lim = { s_lim with sort_negatives_after = 1; budget = 0 } in
          let surfaced_limit =
            try
              ignore (SearchReplays.For_tests.solve_with_earlier_guard
                        ~settings:s_lim ~earlier_guard_settings:(Some r_lim)
                        ~check_only:[] ~uses_pos_assertions:false
                        empty_q [] (Hashtbl.create 1) [[], [CFalse dummy_loc]]);
              false
            with NoAnswer (Type_sort, "Answers do not converge", _, _) -> true in
          assert_bool "solver limit on retry must surface" surfaced_limit;
          assert_bool "surfacing timeout must set iter_timeout flag"
            (Defs.save_solver_flags ()).iter_timeout;
          assert_equal ~printer:string_of_int 1 !begins;
          assert_equal [("timeout", 0)] !ends;
          (* 2e. Empty search_negatives (all CFalse in check_only, including a
                 merged negative branch whose first CFalse is in check_only) must not retry. *)
          let pos2 = { Lexing.dummy_pos with Lexing.pos_lnum = 2 } in
          let loc_b = make_loc pos2 pos2 in
          let begins, ends, s_co = mk_observers () in
          let s_co = { s_co with sort_negatives_after = 2 } in
          let r_co = { s_co with sort_negatives_after = 1 } in
          let co_raised, trace_co =
            Trace.capture (fun () ->
                try
                  ignore (SearchReplays.For_tests.solve_with_earlier_guard
                            ~settings:s_co ~earlier_guard_settings:(Some r_co)
                            ~check_only:[dummy_loc] ~uses_pos_assertions:false
                            empty_q [] (Hashtbl.create 1)
                            [[], [CFalse dummy_loc; CFalse loc_b]]);
                  false
                with Contradiction (Type_sort, msg, _, _) -> msg = Problem.reachable_assert_msg) in
          assert_bool "check_only reachable assert must still reject" co_raised;
          assert_bool "empty search_negatives must not emit earlier_guard_schedule retry"
            (not (List.exists (String.starts_with ~prefix:"TRACE solve retry=earlier_guard_schedule") trace_co));
          assert_equal ~printer:string_of_int 1 !begins;
          assert_equal [("failed-after-convergence", 2)] !ends;
          (* 2f. Non-reachable-assert failure must not retry even with search_negatives. *)
          let begins, ends, s_other = mk_observers () in
          let s_other = { s_other with sort_negatives_after = 2 } in
          let r_other = { s_other with sort_negatives_after = 1 } in
          let other_raised, trace_other =
            Trace.capture (fun () ->
                try
                  ignore (SearchReplays.For_tests.solve_with_earlier_guard
                            ~settings:s_other ~earlier_guard_settings:(Some r_other)
                            ~check_only:[] ~uses_pos_assertions:false
                            empty_q [] (Hashtbl.create 1)
                            [[], [Eqty (ty_unit, ty_string, dummy_loc)];
                             [], [CFalse dummy_loc]]);
                  false
                with NoAnswer (_, msg, _, _) | Contradiction (_, msg, _, _) ->
                  msg <> Problem.reachable_assert_msg) in
          assert_bool "non-reachable-assert failure must raise its own error" other_raised;
          assert_bool "non-reachable-assert failure must not retry"
            (not (List.exists (String.starts_with ~prefix:"TRACE solve retry=earlier_guard_schedule") trace_other));
          assert_equal ~printer:string_of_int 1 !begins;
          assert_equal 1 (List.length !ends)));

    "#349 PR2: SearchChecks.is_solver_limit and allow_fractional" >:: (fun () ->
      let open Defs in
      let open Terms in
      assert_bool "Answers do not converge is a solver limit"
        (SearchChecks.is_solver_limit empty_solver_flags
           (NoAnswer (Type_sort, "Answers do not converge", None, dummy_loc)));
      assert_bool "abd_projection_limit_msg is a solver limit"
        (SearchChecks.is_solver_limit empty_solver_flags
           (NoAnswer (Num_sort, NumLogic.abd_projection_limit_msg, None, dummy_loc)));
      assert_bool "case_split_limit_msg is a solver limit"
        (SearchChecks.is_solver_limit empty_solver_flags
           (NoAnswer (Num_sort, NumLogic.case_split_limit_msg, None, dummy_loc)));
      assert_bool "guard_search_limit_msg is a solver limit"
        (SearchChecks.is_solver_limit empty_solver_flags
           (NoAnswer (Num_sort, NumDefs.guard_search_limit_msg, None, dummy_loc)));
      assert_bool "guard_projection_limit_msg is a solver limit"
        (SearchChecks.is_solver_limit empty_solver_flags
           (NoAnswer (Num_sort, NumDefs.guard_projection_limit_msg, None, dummy_loc)));
      assert_bool "hidden_extremum_budget_msg is a solver limit"
        (SearchChecks.is_solver_limit empty_solver_flags
           (Contradiction (Num_sort, SearchChecks.hidden_extremum_budget_msg, None, dummy_loc)));
      assert_bool "numerical abduction failed without flags is not a limit"
        (not (SearchChecks.is_solver_limit empty_solver_flags
                (NoAnswer (Num_sort, NumSort.abduction_failed_msg, None, dummy_loc))));
      assert_bool "numerical abduction failed with num_timeout is a limit"
        (SearchChecks.is_solver_limit { empty_solver_flags with num_timeout = true }
           (NoAnswer (Num_sort, NumSort.abduction_failed_msg, None, dummy_loc)));
      assert_bool "term abduction timeout is excluded from solver limits"
        (not (SearchChecks.is_solver_limit { empty_solver_flags with term_timeout = true }
                (NoAnswer (Type_sort, "term abduction failed", None, dummy_loc))));
      let n = VNam (Int_sort, "n") and x = VNam (Num_sort, "x") in
      let frac = NumDefs.Leq (Lin (1, 2, x), Lin (1, 1, n), dummy_loc) in
      let other_frac = NumDefs.Leq (Lin (1, 3, x), Lin (1, 1, n), dummy_loc) in
      let integ = NumDefs.Leq (Lin (1, 1, n), Cst (5, 1), dummy_loc) in
      let br : Problem.raw_branch = {
        is_nonrec = true;
        prem = [A (Num_atom frac); A (Num_atom integ)];
        concl = [];
      } in
      let allow = SearchChecks.allow_fractional [br] in
      assert_bool "whitelists written fractional atom" (allow frac);
      assert_bool "rejects unwritten fractional atom" (not (allow other_frac));
      assert_bool "integral atom is not in written_frac allowlist" (not (allow integ)));

    "#1324: a type variable keeps its place while a predicate answer mentions it" >:: (fun () ->
      let open Defs in
      let open Terms in
      let typ name = VNam (Type_sort, name) and m = VNam (Int_sort, "m") in
      let a = typ "a" and k = typ "k" and v = typ "v" and w = typ "w" in
      let op, _ =
        let ex vs cn = Infer.Ex (vars_of_list vs, cn) in
        Infer.prenexize
          (ex [a] (Infer.All (VarSet.singleton k, ex [v; w; m] (Infer.A [])))) in
      let q, _ = Quantifier.create op in
      let pair v w = TCons (tuple, [TVar v; Fun (TVar w, TCons (integertype, [TVar m]))]) in
      let settle t =
        let ans = q.settle_types ~bvs:VarSet.empty (VarMap.singleton a (t, dummy_loc)) in
        assert_equal ~msg:"the answer stays" t (fst (VarMap.find a ans)) in
      let scopes msg expected =
        assert_equal ~msg ~printer:(fun l -> String.concat " " (List.map var_scope_str l))
          expected (List.map (q.cmp_v k) [v; w; m]) in
      let answer t = Problem.Pred.Map.singleton (Problem.Pred.make ~kind:Invariant 1)
          ([], [Eqty (tdelta, t, dummy_loc)]) in
      scopes "before the answer" [Left_of; Left_of; Left_of];
      settle (pair v w);
      scopes "the answer determines all three" [Right_of; Right_of; Right_of];
      Quantifier.forget_places q [answer (TVar v); answer (TVar w)];
      scopes "each is mentioned, or an index" [Right_of; Right_of; Right_of];
      Quantifier.forget_places q [answer (TVar v)];
      scopes "nothing mentions w" [Right_of; Left_of; Right_of];
      (* [w] takes the place that [v] has. *)
      ignore (q.settle_types ~bvs:VarSet.empty
                (VarMap.singleton v (Fun (TVar w, TVar w), dummy_loc)));
      scopes "a moved variable determines w" [Right_of; Right_of; Right_of]);

    "#1285: an index takes the place of the type variable whose type determines it" >:: (fun () ->
      let open Defs in
      let open Terms in
      let int name = VNam (Int_sort, name) and typ name = VNam (Type_sort, name) in
      let a = typ "a" and c = typ "c" and t = typ "t" and later = typ "later" in
      let k = int "k" and z = int "z" and m = int "m" and n = int "n" and p = int "p" in
      (* [∃a. (∀k ∃c, p) ∧ (∀z ∃m, n, later)]: [z] encloses [m], and [k] does not. *)
      let op, _ =
        let ex vs = Infer.Ex (vars_of_list vs, A []) in
        Infer.prenexize
          (Infer.Ex (VarSet.singleton a, And [
               All (vars_of_list [k; t], ex [c; p]);
               All (VarSet.singleton z, All (VarSet.singleton (int "z2"), ex [m; n; later]))])) in
      let num x = Alien (Num_term x) in
      let sum = num (NumDefs.Add [Lin (1, 1, m); Lin (1, 1, n)]) in
      let settle ?(var = a) index =
        let q, _ = Quantifier.create op in
        let ans = q.settle_types ~bvs:(vars_of_list [k; t])
            (VarMap.singleton var (TCons (integertype, [index]), dummy_loc)) in
        match VarMap.find var ans with
        | TCons (_, [index]), _ -> q, index
        | _ -> assert_failure "expected an integer type" in
      let scope msg expected q v =
        assert_equal ~msg ~printer:var_scope_str expected (q.Quantifier.cmp_v k v) in
      let stays msg (q, found) index v =
        assert_equal ~msg index found;
        scope msg Left_of q v;
        q in
      let moves msg (q, found) index v =
        assert_equal ~msg index found;
        scope msg Right_of q v;
        assert_equal ~msg ~printer:var_scope_str Same_quant (q.Quantifier.cmp_v a v);
        assert_bool (msg ^ ": z no longer encloses it") (not (Quantifier.upward_of q z v));
        assert_bool (msg ^ ": it encloses what a does") (Quantifier.upward_of q v k);
        q in
      assert_bool "z encloses m" (op.upward_of z m);
      let q = moves "a variable" (settle (TVar m)) (TVar m) m in
      scope "n is not in the type" Left_of q n;
      let shifted = num (Add [Lin (2, 1, m); Cst (1, 1)]) in
      ignore (moves "a linear term" (settle shifted) shifted m);
      let cancelled = num (Add [Lin (1, 1, m); Lin (-1, 1, m)]) in
      let q, _ = settle cancelled in
      scope "a term that its variable cancels in" Left_of q m;
      ignore (stays "a type inside the scope of k" (settle ~var:c (TVar m)) (TVar m) m);
      ignore (stays "the type of a parameter" (settle ~var:t (TVar m)) (TVar m) m);
      ignore (moves "a type variable" (settle (TVar later)) (TVar later) later);
      (match settle sum with
       | q, TVar v ->
         scope "the name of a sum" Right_of q v;
         scope "a term of the sum" Left_of q m;
         let again = q.settle_types ~bvs:VarSet.empty
             (VarMap.singleton a (TCons (integertype, [sum]), dummy_loc)) in
         assert_equal ~msg:"a sum keeps its name" (TCons (integertype, [TVar v]))
           (fst (VarMap.find a again))
       | _ -> assert_failure "expected a name for the sum"));

    "#1107: a rigid witness whose modulus overflows is refused" >:: (fun () ->
      let open Defs in
      let open Terms in
      let n = VNam (Int_sort, "n") and m = VNam (Int_sort, "m") and k = VNam (Int_sort, "k") in
      let op, _ = Infer.prenexize
          (Infer.All (vars_of_list [n; m], Ex (VarSet.singleton k, A []))) in
      let refused label a b msg =
        let q, _ = Quantifier.create op in
        let concl = [A (Num_atom (NumDefs.Eq
                                    (Lin (1, 1, k), Add [Lin (1, a, n); Lin (1, b, m)], dummy_loc)))] in
        let br : Problem.raw_branch = {is_nonrec = true; prem = []; concl} in
        match SearchChecks.check_rigid_branches q ~max_rows:1000
                ~integer_witnesses:Settings.default.integer_witnesses ~brs:[br]
                ~rol:Problem.Pred.Map.empty ~sol:Problem.Pred.Map.empty [] with
        | () -> assert_failure (label ^ ": expected a refusal")
        | exception NoAnswer (Num_sort, found, None, _) ->
          assert_equal ~msg:label ~printer:Fun.id msg found in
      let msg = "Residual integer divisibility constraint not implied by branch premise" in
      refused "small modulus" 2 3 msg;
      (* The modulus is the product of the coprime denominators. *)
      refused "overflowing modulus" (1 lsl 40) ((1 lsl 40) - 1) msg);

    "#1246: an integer witness serves every branch and the indices around it" >:: (fun () ->
      let open Defs in
      let open Terms in
      let var s = VNam (Int_sort, s) in
      let n = var "n" and m = var "m" and k = var "k" in
      let leq a b = A (Num_atom (NumDefs.Leq (a, b, dummy_loc))) in
      let times c v = NumDefs.Lin (c, 1, v) and int c = NumDefs.Cst (c, 1) in
      let after = Infer.(All (vars_of_list [n; m], Ex (VarSet.singleton k, A [])))
      and before = Infer.(Ex (VarSet.singleton k, All (vars_of_list [n; m], A []))) in
      (* These bounds leave a [k] at every [n] up to 15. *)
      let near n = [leq (times 1 n) (NumDefs.add (times 2 k) (int 1));
                    leq (times 3 k) (NumDefs.add (times 1 n) (int 7))] in
      let small n = [leq (int 0) (times 1 n); leq (times 1 n) (int 15)] in
      List.iter (fun (label, accepted, prefix, branches) ->
          let op, _ = Infer.prenexize prefix in
          let q, _ = Quantifier.create op in
          let brs = List.map (fun (prem, concl) : Problem.raw_branch ->
              {is_nonrec = true; prem; concl}) branches in
          match SearchChecks.check_rigid_branches q ~max_rows:1000
                  ~integer_witnesses:(SearchWiring.settings_of_globals ()).integer_witnesses
                  ~brs ~rol:Problem.Pred.Map.empty ~sol:Problem.Pred.Map.empty [] with
          | () -> assert_bool (label ^ ": expected a refusal") accepted
          | exception NoAnswer (Num_sort, msg, None, _) ->
            assert_bool (label ^ ": " ^ msg) (not accepted))
        ["one branch", true, after, [small n, near n];
         "an index chosen before the others", false, before, [small n, near n];
         "a branch at a larger index", false, after, [small n, near n; [], near n];
         "two branches with one premise", true, after, [small n, near n; small n, near n];
         "two branches with other indices", false, after,
         [small n @ small m, near n; small n @ small m, near m];
         "a branch that cannot run", true, after,
         [small n, near n; [leq (times 1 n) (int (-1)); leq (int 0) (times 1 n)], near m]]);

    "#349 PR2: SearchChecks.check_recursive_guards refutes leaving step and preserves fresh IDs" >:: (fun () ->
      let open Defs in
      let open Terms in
      let chi_id = 1 in
      let b = VNam (Type_sort, "b") and b' = VNam (Type_sort, "b'") in
      let n = VNam (Int_sort, "n") and n' = VNam (Int_sort, "n'") in
      let int_ty v = TCons (integertype, [TVar v]) in
      let make_env step_atom =
        let q, _ = Quantifier.create empty_q in
        q.add_bchi b chi_id ~posi:false ~chiK:false;
        q.add_bchi b' chi_id ~posi:true ~chiK:false;
        let chi_rec = Hashtbl.create 2 in
        Hashtbl.add chi_rec chi_id ();
        let br : Problem.raw_branch = {
          is_nonrec = false;
          prem = [PredVarU (chi_id, TVar b, dummy_loc)];
          concl = [
            Eqty (TVar b, int_ty n, dummy_loc);
            A (Num_atom (NumDefs.Leq (Cst (0, 1), Lin (1, 1, n), dummy_loc)));
            Eqty (TVar b', int_ty n', dummy_loc);
            A (Num_atom step_atom);
            PredVarU (chi_id, TVar b', dummy_loc);
          ];
        } in
        let pred = Quantifier.pred_of_id q chi_id in
        q, chi_rec, [br], [pred] in
      (* Step n' = n - 1 leaves guard 0 <= n on every iteration -> must refute. *)
      let q1, chi_rec1, brs1, preds1 =
        make_env (NumDefs.Eq (Lin (1, 1, n'), Add [Lin (1, 1, n); Cst (-1, 1)], dummy_loc)) in
      let before_id = Terms.preserving_fresh_ids (fun () -> Terms.fresh_typ_var ()) in
      let refuted =
        try
          SearchChecks.check_recursive_guards q1 chi_rec1 brs1 preds1;
          false
        with Contradiction (Num_sort, "Recursive call leaves the guard domain", None, _) -> true in
      assert_bool "decreasing step against 0 <= n must be refuted" refuted;
      let after_id = Terms.preserving_fresh_ids (fun () -> Terms.fresh_typ_var ()) in
      assert_equal ~msg:"check_recursive_guards must preserve fresh variable IDs"
        before_id after_id;
      (* Step n' = n + 1 stays inside the recession cone of 0 <= n -> accepted. *)
      let q2, chi_rec2, brs2, preds2 =
        make_env (NumDefs.Eq (Lin (1, 1, n'), Add [Lin (1, 1, n); Cst (1, 1)], dummy_loc)) in
      SearchChecks.check_recursive_guards q2 chi_rec2 brs2 preds2);

    "#349 PR2: SearchChecks.check_hidden_extrema_clauses (#180 decoupling, alternation, row_budget)" >:: (fun () ->
      let open Defs in
      let open Terms in
      let module Checks = SearchChecks.Make (SearchWiring.Native_sorts) in
      let parse s = Parser.formula Lexer.token (Lexing.from_string s) in
      let b = VNam (Type_sort, "b") in
      let n1 = VNam (Int_sort, "n1") and n2 = VNam (Int_sort, "n2") in
      let k = VNam (Int_sort, "k") and j = VNam (Int_sort, "j") and l = VNam (Int_sort, "l") in
      let order_q ranks uni_list =
        let rank v = match List.assoc_opt v ranks with Some r -> r | None -> 100 in
        let cmp_v v1 v2 =
          let r1 = rank v1 and r2 = rank v2 in
          if r1 < r2 then Left_of else if r1 > r2 then Right_of else Same_quant in
        { empty_q with cmp_v; uni_v = (fun v -> List.mem v uni_list) } in
      let q_decouple = order_q [n1, 0; n2, 0; k, 1; j, 1; l, 1] [n1; n2] in
      let outer_row = [], parse "k<=5" in
      let first_arm bound =
        parse ("a = Integer n1 ∧ " ^ bound), parse "a = Integer j ∧ j<=max(k, 3)" in
      let unrelated_arm =
        parse "a = Integer n2 ∧ l=n2", parse "a = Integer l ∧ l=n2" in
      let residual = parse "n1<=max(k, 3) ∧ k<=5" in
      let p1 = Problem.Pred.make ~kind:Problem.Pred.Invariant 1 in
      let sol_map = Problem.Pred.Map.singleton p1 ([], []) in
      (* 1. #180 decoupled arms yield the same replacement as omitting unrelated_arm. *)
      let brs_ok = [outer_row; first_arm "n1<=5"; unrelated_arm] in
      let native_res =
        Checks.check_hidden_extrema_clauses q_decouple
          ~owners:[1, b, []] ~brs:brs_ok sol_map residual in
      let expected_res =
        Checks.check_hidden_extrema_clauses q_decouple
          ~owners:[1, b, []] ~brs:[outer_row; first_arm "n1<=5"] sol_map residual in
      (match native_res, expected_res with
       | Some nr, Some er ->
         let st_n = NumLogic.satisfiable_exn nr
         and st_e = NumLogic.satisfiable_exn er in
         assert_bool "decoupled replacement implies base replacement"
           (NumLogic.implies_cnj st_n er);
         assert_bool "base replacement implies decoupled replacement"
           (NumLogic.implies_cnj st_e nr)
       | _ -> assert_failure "expected matching replacement with and without unrelated arm");
      (* 2. Widening first arm to n1 <= 6 refuses with hidden_extremum_msg. *)
      let refused_wide =
        try
          ignore (Checks.check_hidden_extrema_clauses q_decouple
                    ~owners:[1, b, []] ~brs:[outer_row; first_arm "n1<=6"; unrelated_arm]
                    sol_map residual);
          false
        with Contradiction (Num_sort, msg, None, _) when msg = NumDefs.hidden_extremum_msg ->
          true in
      assert_bool "widened arm must refuse with hidden_extremum_msg" refused_wide;
      (* 3. Alternating quantifiers ∀n1 ∃k ∀n2: k depends on n1, bounded by n1<=k<=max(n1, n2). *)
      let q_alt = order_q [n1, 0; k, 1; n2, 2] [n1; n2] in
      let res_alt = parse "n1<=k ∧ k<=max(n1, n2)" in
      assert_equal None
        (Checks.check_hidden_extrema_clauses q_alt ~owners:[1, b, []]
           ~brs:[] sol_map res_alt);
      (* 4. Row budget 0 exhausts QE when Fourier-Motzkin combines opposite bounds. *)
      let res_budget = parse "0 <= k ∧ k <= max(n1, n2) ∧ n1 <= k" in
      let brs_budget = [
        parse "0 <= n1", parse "0 <= k ∧ k <= max(n1, n2)";
        parse "0 <= n2", parse "n1 <= k ∧ k <= max(n1, n2)";
      ] in
      let budget_hit =
        try
          ignore (Checks.check_hidden_extrema_clauses ~row_budget:0 q_alt
                    ~owners:[1, b, []] ~brs:brs_budget sol_map res_budget);
          false
        with Contradiction (Num_sort, msg, None, _)
          when msg = SearchChecks.hidden_extremum_budget_msg -> true in
      assert_bool "row_budget=0 must raise hidden_extremum_budget_msg" budget_hit);

    "#1310: the hidden-extremum check lets a failed lookup escape" >:: (fun () ->
      let open Defs in
      let open Terms in
      let module Checks = SearchChecks.Make (SearchWiring.Native_sorts) in
      let parse s = Parser.formula Lexer.token (Lexing.from_string s) in
      let b = VNam (Type_sort, "b") in
      let n = VNam (Int_sort, "n") and m = VNam (Int_sort, "m") in
      let integer v = TCons (CNam "Integer", [TVar v]) in
      let residual = parse "min(k, n)<=0 ∧ 1<=k" in
      (* The fault is in the variable order, as when a variable was never
         registered. It appears only once the check reaches one of its parts. *)
      let check ?written ?(can_export = true) ?(allow_export = ignore) unknown =
        let cmp_v v w =
          if unknown v || unknown w then raise Not_found
          else if v = w then Same_params else if v = n then Left_of
          else if w = n then Right_of else Same_quant in
        let q, _ = Quantifier.create { empty_q with cmp_v; uni_v = ((=) n) } in
        q.add_bchi b 1 ~posi:false ~chiK:false;
        q.add_b_vs_of b (VarMap.singleton n n);
        let p1 = Problem.Pred.make ~kind:Problem.Pred.Invariant 1 in
        Checks.check_hidden_extrema q ~can_export
          ~allow_export:(fun () -> allow_export (); true)
          ~written:(Option.map (fun pre -> 1, integer (VNam (Int_sort, "j")), parse pre) written)
          ~brs:[{ Problem.is_nonrec = true; prem = []; concl = residual }]
          ~rol:Problem.Pred.Map.empty
          ~sol:(Problem.Pred.Map.singleton p1
                  ([n], [Eqty (tdelta, integer n, dummy_loc)])) residual in
      let known _ = false in
      let written = "j<=0 ∧ m<=j" in
      assert_bool "the written precondition covers the residual"
        (check ~written ~can_export:false known = Ok None);
      assert_raises ~msg:"a fault in the written precondition" Not_found (fun () ->
          check ~written ~can_export:false ((=) m));
      (match check known with
       | Error { SearchChecks.guard; _ } ->
         assert_equal ~cmp:(List.equal NumDefs.eq_atom)
           ~printer:(Format.asprintf "%a" NumDefs.pr_formula)
           (NumLogic.sort_formula (parse "n<=0")) guard
       | Ok _ -> assert_failure "expected an exported guard");
      let exporting = ref false in
      assert_raises ~msg:"a fault in the exported guard" Not_found (fun () ->
          check ~allow_export:(fun () -> exporting := true) (fun _ -> !exporting)));
    "#349 PR2: export_precondition honors Strategy.without even with explicit Settings.default" >:: (fun () ->
      let open Defs in
      let open Terms in
      let source =
        "external let need : ∀n,k[min(n, k) ≤ 0 ∧ 1 ≤ k]. Integer n → Bool = \"fun _ -> true\"\n" ^
        "let rec f : ∀n[min(n, 2) ≤ 1 ∧ _]. Integer n → Bool = fun s ->\n" ^
        "  let _ = if s <= -1 then f (s + 1) else if s <= 1 then True else False in need s\n" ^
        "let at_boundary = f -1\n" in
      let explicit_settings = { Settings.default with nodeadcode = false } in
      let run_with_explicit_settings () =
        Terms.reset_state ();
        Infer.reset_state ();
        let program = InvarGenT.parse (Lexing.from_string source) in
        let solver =
          InvarGenT.solve_checked_with
            ~settings:explicit_settings [] in
        InvarGenT.infer_parsed (InvarGenT.infer ~check:false ~solver) program in
      (* Enabled with explicit Settings.default: exports n <= 0 and marks reached. *)
      let reached_en =
        Strategy.without [] (fun () ->
            ignore (run_with_explicit_settings ());
            Strategy.reached ()) in
      assert_bool "enabled export_precondition marked reached"
        (List.memq Strategy.export_precondition reached_en);
      (* Disabled with explicit Settings.default: refuses without marking reached. *)
      Strategy.without ["export_precondition"] (fun () ->
          let refused =
            try
              ignore (run_with_explicit_settings ());
              false
            with Contradiction (Num_sort, msg, None, _)
              when msg = NumDefs.hidden_extremum_msg -> true in
          assert_bool "disabled export_precondition must refuse with hidden_extremum_msg"
            refused;
          assert_bool "disabled export_precondition must stay unreached"
            (not (List.memq Strategy.export_precondition (Strategy.reached ())))));

    "#1355: linked_packages keeps to the settings and to the passes that need it" >:: (fun () ->
      let source =
        "let f = fun u -> let j = efunction True -> u | False -> u in " ^
        "let l = efunction True -> j True | False -> u in l" in
      let saved_budget = !SearchConfig.iterations_timeout
      and saved_bypass = !SearchConfig.pure_lattice_budget_bypass in
      let run ?settings () =
        Strategy.without [] (fun () ->
            let accepted, trace = Trace.capture (fun () ->
                match infer_source_with ?settings ~check:false source with
                | _ -> true
                | exception Terms.NoAnswer (_, "Answers do not converge", _, _) -> false) in
            accepted,
            List.exists (String.starts_with ~prefix:"TRACE solve retry=linked_packages") trace,
            List.memq Strategy.linked_packages (Strategy.reached ())) in
      let printer (accepted, retried, reached) =
        Printf.sprintf "accepted %b, retried %b, reached %b" accepted retried reached in
      assert_equal ~msg:"no settings" ~printer (true, true, true) (run ());
      let settings = SearchWiring.settings_of_globals () in
      assert_equal ~msg:"explicit settings without the packages' parameters" ~printer
        (false, false, false) (run ~settings ());
      assert_equal ~msg:"explicit settings with the packages' parameters" ~printer
        (true, false, false) (run ~settings:(SearchWiring.linked_packages settings) ());
      Fun.protect ~finally:(fun () ->
          SearchConfig.iterations_timeout := saved_budget;
          SearchConfig.pure_lattice_budget_bypass := saved_bypass) (fun () ->
          SearchConfig.iterations_timeout := 0;
          SearchConfig.pure_lattice_budget_bypass := false;
          assert_equal ~msg:"a budget that ends before the first postcondition" ~printer
            (false, false, false) (run ()));
      (* The retry of a reachable assertion reports the limit that it hits. *)
      let refusal linked_packages_settings =
        Terms.reset_state ();
        Infer.reset_state ();
        let check_excluded check_only ?written ?rigid_params ~uses_pos_assertions
            ~new_ex_types ~preserve cn =
          let q_ops, _, cn = Infer.prenexize_with_prefix cn in
          let rigid_inhabs = ref [] in
          let exty_res_of_chi, brs, arms =
            Infer.normalize_with_arms ~rigid_inhabs q_ops cn in
          SearchReplays.For_tests.solve_with_earlier_guard
            ~settings ~earlier_guard_settings:None ?linked_packages_settings
            ~check_only ~arms ?written ?rigid_params ~rigid_inhabs:!rigid_inhabs
            ~uses_pos_assertions q_ops new_ex_types exty_res_of_chi
            (Infer.simplify preserve q_ops brs) in
        match InvarGenT.infer_parsed (InvarGenT.infer ~check_excluded ~check:false)
                (InvarGenT.parse (Lexing.from_string (
                     "let f = fun u b -> " ^
                     "let j = efunction True -> u | False -> u in " ^
                     "let l = efunction True -> j True | False -> u in " ^
                     "match b with True -> l | False -> assert false"))) with
        | _ -> "accepted"
        | exception Terms.NoAnswer (_, msg, _, _) -> msg in
      let printer = Fun.id in
      assert_equal ~printer Problem.reachable_assert_msg (refusal None);
      assert_equal ~msg:"a retry with a budget" ~printer Problem.reachable_assert_msg
        (refusal (Some (SearchWiring.linked_packages settings)));
      assert_equal ~msg:"a retry without a budget" ~printer "Answers do not converge"
        (refusal (Some { (SearchWiring.linked_packages settings) with
                         budget = 0; pure_lattice_bypass = false })));

    "#1471: a retry starts from the quantifier tables of the first attempt" >:: (fun () ->
      let open Defs in
      let vars_of = List.concat_map (function
          | NumQuery.Forall vs | NumQuery.Exists vs -> VarSet.elements vs) in
      (* How the prefix orders the variables, one line for each. *)
      let order (q : quant_ops) vs = List.map (fun v ->
          var_str v ^ (if q.uni_v v then " ∀" else " ∃") ^
          String.concat "" (List.map (fun w -> match q.cmp_v v w with
              | Left_of -> "<" | Right_of -> ">" | Same_quant -> "=" | Same_params -> "p") vs)) vs in
      let normalized preserve cn =
        let q_ops, prefix, cn = Infer.prenexize_with_prefix cn in
        let rigid_inhabs = ref [] in
        let exty_res_of_chi, brs, arms = Infer.normalize_with_arms ~rigid_inhabs q_ops cn in
        q_ops, vars_of prefix, exty_res_of_chi, Infer.simplify preserve q_ops brs, arms, !rigid_inhabs in
      let infer check_excluded source =
        Terms.reset_state ();
        Infer.reset_state ();
        ignore (InvarGenT.infer_parsed (InvarGenT.infer ~check_excluded ~check:false)
                  (InvarGenT.parse (Lexing.from_string source))) in
      (* The first attempt fails after it moved a variable of the constraint. *)
      let three_functions =
        InvarGenTTest.external_below ^
        "let f = fun x y -> let g = efunction True -> 4 | False -> 3 in\n\
         let rec h = efunction True -> (let z = g False in z) | False -> h True in\n\
         let rec k = efunction True -> h False | False -> k True in\n\
         let r = (let z = k True in z) in below y r" in
      let example name =
        input_file (TestFixtures.example_path name ^ ".gadt") in
      let printer = String.concat "\n" in
      let on_start f = fun ~pass_count:_ ~restart:_ ~retry ~supplier:_ round ->
        if round = 0 && not retry then f () in
      (* All the runs of one solve, over the replays of [SearchReplays]. *)
      List.iter (fun (replay, dead_code, source) ->
          let retried = ref false in
          let check_excluded check_only ?written ?rigid_params ~uses_pos_assertions
              ~new_ex_types ~preserve cn =
            let q_ops, vars, exty_res_of_chi, brs, arms, rigid_inhabs = normalized preserve cn in
            (* The calls of [same_as] that hold, also for the new variables. *)
            let calls = ref [] in
            let q_ops = { q_ops with
                          same_as = (fun v b ->
                              calls := (var_str v ^ " as " ^ var_str b) :: !calls;
                              q_ops.same_as v b);
                          checkpoint = (fun () ->
                              let saved = !calls and undo = q_ops.checkpoint () in
                              fun () -> calls := saved; undo ()) } in
            let start = ref [] and runs = ref 0 in
            let settings = { (SearchWiring.settings_of_globals ()) with
                             on_pass = on_start (fun () ->
                                 incr runs;
                                 let tables = order q_ops vars @ List.sort_uniq compare !calls in
                                 if !runs = 1 then start := tables else retried := true;
                                 assert_equal ~msg:(Printf.sprintf "%s, run %d" replay !runs)
                                   ~printer !start tables) } in
            SearchReplays.For_tests.solve_with_earlier_guard ~settings
              ~earlier_guard_settings:(SearchWiring.earlier_guard_schedule settings)
              ~linked_packages_settings:(SearchWiring.linked_packages settings)
              ~check_only ~arms ?written ?rigid_params ~rigid_inhabs
              ~uses_pos_assertions q_ops new_ex_types exty_res_of_chi brs in
          let nodeadcode = !Defs.nodeadcode and drop = !OCaml.drop_assert_false in
          Fun.protect ~finally:(fun () ->
              Defs.nodeadcode := nodeadcode;
              OCaml.drop_assert_false := drop) (fun () ->
              Defs.nodeadcode := not dead_code;
              OCaml.drop_assert_false := false;
              let (), trace = Trace.capture (fun () ->
                  try infer check_excluded source
                  with Terms.(NoAnswer _ | Contradiction _) -> ()) in
              let name = List.hd (String.split_on_char ' ' replay) in
              assert_bool (replay ^ " starts again") (!retried && List.exists
                (String.starts_with ~prefix:("TRACE solve retry=" ^ name)) trace)))
        [ "linked_packages", false, three_functions;
          (* The first attempt converges, and its answer is refused. So is the
             program. *)
          "linked_packages after an answer", false,
          "datatype Tag : type * type\n\
           datacons Left : ∀a. a ⟶ Tag (a, Bool)\n\
           datacons Right : ∀a. a ⟶ Tag (Bool, a)\n" ^
          InvarGenTTest.external_below ^
          "let f = fun x y b ->\n\
           let rec g = efunction True -> 2 | False -> g True in\n\
           let rec h = efunction True -> (match x with Left _ -> g True | Right _ -> g False)\n\
           | False -> (let z = g True in z) in\n\
           let r = h True in let s = g True in let _ = below 3 r in\n\
           if 1 <= r then r else assert false";
          "call_inputs", false, example "ordered_calls";
          "guardless_callers", true, example "local_guard_helper";
          "earlier_guard_schedule", true, example "guard_kills_sibling_arm" ];
      (* Two runs of one session, with the tables that a session adds. *)
      let module S = Search.Make (SearchWiring.Native_sorts) (SearchWiring.Host) in
      let table pr h = List.sort compare
          (List.map (fun (b, x) -> var_str b ^ ": " ^ pr x) (Aux.hashtbl_to_assoc h)) in
      let names vs = String.concat " " (List.map var_str vs) in
      let check_excluded check_only ?written ?rigid_params ~uses_pos_assertions:_
          ~new_ex_types ~preserve cn =
        let q_ops, vars, exty_res_of_chi, brs, arms, rigid_inhabs = normalized preserve cn in
        let tables = ref (fun () -> []) and starts = ref [] in
        let settings = { (SearchWiring.settings_of_globals ()) with
                         on_pass = on_start (fun () -> starts := !tables () :: !starts) } in
        let session = S.prepare ~settings ~check_only ~arms ?written ?rigid_params ~rigid_inhabs
            q_ops new_ex_types exty_res_of_chi brs in
        let q = S.quantifier session in
        tables := (fun () ->
            order q.op vars
            @ table (fun vs -> names (VarSet.elements vs)) q.b_vs
            @ table names q.b_qvs
            @ table (fun rn -> names (varmap_codom rn)) q.b_renaming
            @ [names (VarSet.elements q.allbvs); names q.negbs;
               names (VarMap.fold (fun v w vs -> v :: w :: vs) !(q.places) [])]);
        let prepared = !tables () in
        let run () = match S.run session () with
          | S.Run_ok _ -> assert_failure "a run without the packages' parameters fails"
          | S.Backtrack _ | S.Abort _ ->
            assert_equal ~msg:"tables after a failed run" ~printer prepared (!tables ()) in
        run ();
        run ();
        List.iter (assert_equal ~msg:"tables before a run" ~printer prepared) !starts;
        assert_equal ~msg:"runs" ~printer:string_of_int 2 (List.length !starts);
        raise Exit in
      assert_raises Exit (fun () -> infer check_excluded three_functions));

    "#349 PR2: ReplayHelpers behavior" >:: (fun () ->
      let open Defs in
      let open Terms in
      let parse s = Parser.formula Lexer.token (Lexing.from_string s) in
      (* 1. opens_result_at_caller *)
      let is_rec_exchi i = i = 2 in
      let prem_caller = [PredVarB (2, TVar (VNam (Type_sort, "a")),
                                   TVar (VNam (Type_sort, "b")), dummy_loc)] in
      let prem_inner = PredVarU (1, TVar (VNam (Type_sort, "x")), dummy_loc) :: prem_caller in
      let prem_plain = parse "0 <= n" in
      assert_equal true (ReplayHelpers.opens_result_at_caller ~is_rec_exchi prem_caller);
      assert_equal false (ReplayHelpers.opens_result_at_caller ~is_rec_exchi prem_inner);
      assert_equal false (ReplayHelpers.opens_result_at_caller ~is_rec_exchi prem_plain);
      (* 2. forced_call_guard *)
      let n = VNam (Int_sort, "n") in
      let q_fcg = { empty_q with uni_v = (fun v -> v = n) } in
      let fcg_brs = [[], parse "0 <= n"; parse "1 <= n", parse "m = n"] in
      let native_fcg = ReplayHelpers.forced_call_guard q_fcg fcg_brs in
      assert_equal ~printer:string_of_bool true (native_fcg []);
      assert_equal ~printer:string_of_bool true (native_fcg (parse "0 <= n"));
      assert_equal ~printer:string_of_bool true (native_fcg (parse "1 <= n"));
      assert_equal ~printer:string_of_bool false (native_fcg (parse "1 <= n ∧ m <= 0"));
      assert_equal ~printer:string_of_bool true (native_fcg (parse "n <= -1"));
      (* 3. call_input_samples *)
      let f_var = VNam (Type_sort, "f")
      and g_var = VNam (Type_sort, "g")
      and h_var = VNam (Type_sort, "h") in
      let arg_f = VNam (Type_sort, "af") and ret_f = VNam (Type_sort, "rf") in
      let n_act = VNam (Int_sort, "na") in
      let int_t v = TCons (integertype, [TVar v]) in
      let def_br : Problem.raw_branch = {
        is_nonrec = false;
        prem = [PredVarU (1, TVar f_var, dummy_loc)];
        concl = [Eqty (TVar f_var, Fun (TVar arg_f, TVar ret_f), dummy_loc)];
      } in
      let site_br1 : Problem.raw_branch = {
        is_nonrec = true;
        prem = [];
        concl = [
          Eqty (TVar g_var, Fun (int_t n_act, TCons (booltype, [])), dummy_loc);
          PredVarU (1, TVar g_var, dummy_loc);
        ];
      } in
      let site_br2 : Problem.raw_branch = {
        is_nonrec = true;
        prem = [];
        concl = [
          Eqty (TVar h_var, Fun (TCons (booltype, []), TCons (booltype, [])), dummy_loc);
          PredVarU (1, TVar h_var, dummy_loc);
        ];
      } in
      let raw_brs = [def_br; site_br1; site_br2] in
      let native_samples =
        Terms.preserving_fresh_ids (fun () ->
            let q, _ = Quantifier.create empty_q in
            ReplayHelpers.call_input_samples q raw_brs [site_br1; site_br2]) in
      assert_equal ~msg:"expected two distinct call_input_samples"
        ~printer:string_of_int 2 (List.length native_samples);
      assert_bool "ordered samples are order-sensitive (reversing changes list)"
        (native_samples <> List.rev native_samples);
      (* 4. strengthen_guarded_callers preserves is_nonrec and strips numeric guards *)
      let guarded_caller : Problem.raw_branch = {
        is_nonrec = false;
        prem = parse "0 <= n";
        concl = [PredVarU (1, TVar g_var, dummy_loc)];
      } in
      let unguarded_brs = [def_br; site_br1] in
      assert_equal None
        (ReplayHelpers.strengthen_guarded_callers ~is_chiK:(fun _ -> false) unguarded_brs);
      let mixed_brs = [def_br; guarded_caller] in
      match ReplayHelpers.strengthen_guarded_callers ~is_chiK:(fun _ -> false) mixed_brs with
      | Some ns ->
        assert_equal false (List.nth ns 1).is_nonrec;
        assert_equal [] (List.nth ns 1).prem
      | None -> assert_failure "expected Some strengthened branches");

  ("#591 guard scope" >::: (
      let open Defs in
      let open Terms in
      let open Infer in
      let module GA = GuardAbd.Make (SearchWiring.Native_sorts) in
      let env = SearchWiring.num_env () in
      let m = VNam (Int_sort, "m") and k = VNam (Int_sort, "k") in
      let lin v = NumDefs.Lin (1, 1, v) and c n = NumDefs.Cst (n, 1) in
      let le x y = Terms.A (Num_atom (NumDefs.Leq (x, y, dummy_loc))) in
      let outer = le (lin m) (c 0) and inner = le (lin k) (c (-1)) in
      let def = A [Terms.A (Num_atom (NumDefs.Eq (lin k, c 0, dummy_loc)))] in
      let arm = ArmCheck dummy_loc in
      let problem body =
        let cn = All (VarSet.singleton m, Ex (VarSet.singleton k, body)) in
        let q, prefix, cn = prenexize_with_prefix cn in
        let branches, arms = normalize_guard_cnstrnt q cn in
        { GuardAbd.q; prefix; branches; arms; nodeadcode = true;
          has_unresolved_local_pred = false; notex_violation = None } in
      let check body = GA.check_branches ~env ~extra_guard:[] (problem body) in
      let undecided reason = function
        | GuardAbd.Undecided msg -> assert_equal ~printer:Fun.id reason msg
        | GuardAbd.No_shared_index -> assert_equal ~printer:Fun.id reason GuardAbd.no_shared_index
        | GuardAbd.Checks -> assert_failure "certified an arm using a sibling definition"
        | GuardAbd.Fails msg -> assert_failure (Option.value msg ~default:"unexpected failure") in
      let incomplete = undecided "branch reachability depends on incomplete operand constraints" in
      (* With k in the defining clause's premise, keeping k local also
         prevents the quantified checker from certifying the clause. *)
      let unlifted = undecided "existential variable occurs outside quantified clause scope" in
      let same_prem () = problem (And [Impl ([inner], def); Impl ([inner], arm)]) in
      let shared_type left right =
        let t = VNam (Type_sort, "t") in
        let bind prem name =
          Impl (prem, A [Eqty (TVar t, TCons (name, []), dummy_loc)]) in
        check (Ex (VarSet.singleton t,
                   And [Impl ([outer], def); bind left booltype; bind right stringtype])) in
      [
        "an enclosing definition refutes the arm" >:: (fun () ->
            assert_equal (GuardAbd.Fails (Some "unreachable match arm"))
              (check (Impl ([outer], And [def; Impl ([inner], arm)]))));
        "a sibling with a subset premise does not refute the arm" >:: (fun () ->
            incomplete (check (And [Impl ([outer], def); Impl ([inner; outer], arm)])));
        "a negative cannot inherit a sibling definition" >:: (fun () ->
            let negative = A [CFalse dummy_loc] in
            incomplete (check (And [Impl ([outer], def); Impl ([inner; outer], negative)])));
        "an uncertain arm cannot choose the type of a live sibling" >:: (fun () ->
            incomplete (shared_type [inner; outer] [le (c 1) (lin m)]));
        "two uncertain arms cannot choose incompatible types independently" >:: (fun () ->
            let prem = [le (lin k) (c 0); outer] in
            incomplete (shared_type prem prem));
        "equal premises do not make siblings one scope" >:: (fun () ->
            unlifted (GA.check_branches ~env ~extra_guard:[] (same_prem ())));
        "equal-premise siblings under both complements" >:: (fun () ->
            let comparisons = [NumDefs.Leq (c 0, lin m, dummy_loc);
                               NumDefs.Leq (lin m, c 5, dummy_loc)] in
            unlifted (GA.check_else_negation ~env ~comparisons (same_prem ())));
        "deduplication preserves the implication step" >:: (fun () ->
            let p = problem (And [A [outer]; Impl ([outer], arm)]) in
            match p.arms with
            | [([_, []] as steps), _, _] ->
              assert_bool "arm and body share a step" (List.mem (steps, []) p.branches)
            | _ -> assert_failure "lost the step whose premise was redundant");
        "a selected opening encloses the continuation only" >:: (fun () ->
            let b = VNam (Type_sort, "b") in
            let body = And [arm; Impl ([outer], arm)] in
            let p = problem (Or (b, [VarSet.empty, def, [inner], (fun () -> assert false)], body)) in
            match p.arms with
            | [([id, _] as steps), _, _; nested, _, _] ->
              assert_equal [id, [inner]] steps;
              assert_bool "opening must reach the body" (List.mem (steps, []) p.branches);
              assert_bool "opening must reach the nested arm" (List.mem (id, [inner]) nested);
              assert_equal [inner; outer] (List.concat_map snd nested);
              assert_bool "the pattern precedes the opening"
                (List.exists (function [], _ :: _ -> true | _ -> false) p.branches)
            | _ -> assert_failure "expected two arms under one opening");
      ]));

  "#1033: a guard that takes a branch out of the source range stays undecided" >:: (fun () ->
      (* ∀x, b. ∃z. 1 ≤ -x ∧ z = 1/(max_int - 1) + min_int b ∧ x = 3 + b.
         Without a guard, [x] is solved for and [min_int b] stays as written.
         The candidate [x ≤ -1] keeps [x], so [b] is replaced in it. *)
      let open Defs in
      let module GA = GuardAbd.Make (SearchWiring.Native_sorts) in
      let x = VNam (Int_sort, "x") and b = VNam (Int_sort, "b") and z = VNam (Int_sort, "z") in
      let open NumDefs in
      let atom a = Terms.A (Terms.Num_atom a) in
      let cn = Infer.(All (vars_of_list [x; b], Ex (VarSet.singleton z, A [
          atom (Leq (Cst (1, 1), Lin (-1, 1, x), dummy_loc));
          atom (Eq (Lin (1, 1, z), Add [Cst (1, max_int - 1); Lin (min_int, 1, b)], dummy_loc));
          atom (Eq (Lin (1, 1, x), Add [Cst (3, 1); Lin (1, 1, b)], dummy_loc))]))) in
      let q, prefix, cn = Infer.prenexize_with_prefix cn in
      let branches, arms = Infer.normalize_guard_cnstrnt q cn in
      let prob = { GuardAbd.q; prefix; branches; arms; nodeadcode = true;
                   has_unresolved_local_pred = false; notex_violation = None } in
      let env = SearchWiring.num_env () in
      let overflow = "numeric coefficient overflow" in
      assert_equal (GuardAbd.Undecided overflow)
        (GA.check_branches ~env ~extra_guard:[Leq (Lin (1, 1, x), Cst (-1, 1), dummy_loc)] prob);
      assert_equal (GuardAbd.Undecided_abd overflow)
        (GA.abduce ~env ~guard_vars:(VarSet.singleton x) ~entry_prem:[] prob));

  ("#1035 guard witness" >::: (
      let open Defs in
      let open Terms in
      let open Infer in
      let module GA = GuardAbd.Make (SearchWiring.Native_sorts) in
      let env = SearchWiring.num_env () in
      let int s = VNam (Int_sort, s) and typ s = VNam (Type_sort, s) in
      let r = typ "r" and s = typ "s" and n = int "n" and m = int "m" in
      let i = int "i" and j = int "j" in
      let lin v = NumDefs.Lin (1, 1, v) and c n = NumDefs.Cst (n, 1) in
      let succ t = NumDefs.Add [t; c 1] in
      let leq x y = NumDefs.Leq (x, y, dummy_loc) in
      let le x y = Terms.A (Num_atom (leq x y)) in
      let eq x y = Terms.A (Num_atom (NumDefs.Eq (x, y, dummy_loc))) in
      let integer v = TCons (CNam "Integer", [TVar v]) in
      let is v t = Eqty (TVar v, t, dummy_loc) in
      let low = [le (lin n) (c 0)] and high = [le (c 1) (lin n)] in
      let problem cn =
        let q, prefix, cn = prenexize_with_prefix cn in
        let branches, arms = normalize_guard_cnstrnt q cn in
        { GuardAbd.q; prefix; branches; arms; nodeadcode = true;
          has_unresolved_local_pred = false; notex_violation = None } in
      let check ?(extra_guard = []) cn = GA.check_branches ~env ~extra_guard (problem cn) in
      let checks ?extra_guard cn = assert_equal GuardAbd.Checks (check ?extra_guard cn) in
      let fails cn = match check cn with
        | GuardAbd.Fails _ -> ()
        | GuardAbd.Checks -> assert_failure "certified two types for one existential"
        | GuardAbd.No_shared_index -> assert_failure "expected a definite failure"
        | GuardAbd.Undecided msg -> assert_failure ("expected a definite failure: " ^ msg) in
      (* The result precedes [n], and the indices follow it. *)
      let scoped clauses =
        Ex (vars_of_list [r; s],
            All (VarSet.singleton n, Ex (vars_of_list [i; j], And clauses))) in
      let first k = Impl (low, A [is r (integer i); eq (lin i) k]) in
      let second ?(result = r) ?(prem = high) k =
        Impl (prem, A [is result (integer j); eq (lin j) k]) in
      [
        "disjoint clauses need one type" >:: (fun () ->
            let p = problem (scoped [first (c 0); second (c 1)]) in
            assert_equal 2 (List.length (List.filter (fun (_, concl) -> concl <> []) p.branches));
            List.iter (fun v -> assert_equal Right_of (p.q.cmp_v v r)) [i; j];
            checks (scoped [first (c 0)]);
            checks (scoped [second (c 1)]);
            fails (scoped [first (c 0); second (c 1)]);
            fails (scoped [second (c 1); first (c 0)]));
        "clauses that agree on the type check" >:: (fun () ->
            checks (scoped [first (c 0); second (c 0)]);
            (* No equation fixes either index, so any shared value serves. *)
            checks (scoped [Impl (low, A [is r (integer i)]);
                            Impl (high, A [is r (integer j)])]));
        "distinct results keep distinct types" >:: (fun () ->
            checks (scoped [first (c 0); second ~result:s (c 1)]));
        "types assumed by the premises are not a conflict" >:: (fun () ->
            let x = VNam (Num_sort, "x") and y = VNam (Num_sort, "y") in
            let boxed v = is r (TCons (CNam "Num", [TVar v])) in
            checks (Ex (VarSet.singleton r, All (VarSet.singleton n,
              Ex (vars_of_list [x; y], And [
                  Impl (boxed x :: low, A [le (c 1) (lin x)]);
                  Impl (boxed y :: high, A [le (lin y) (c 0)])])))));
        "a premise's type does not silence a sibling" >:: (fun () ->
            let p = typ "p" in
            let given t prem = is p t :: prem in
            let bool = TCons (CNam "Bool", []) and zero = TCons (CNam "Integer", [num (c 0)]) in
            let both_orders check a b = check [a; b]; check [b; a] in
            let one_type clauses =
              fails (Ex (vars_of_list [p; r], All (VarSet.singleton n,
                Ex (vars_of_list [i; j], And clauses)))) in
            both_orders one_type
              (Impl (given bool low, A [is r (integer i); eq (lin i) (c 0)]))
              (Impl (given zero high, A [is r (integer j); eq (lin j) (c 1)]));
            let live arms = checks (All (VarSet.singleton n,
              Ex (VarSet.singleton p, And arms))) in
            both_orders live
              (Impl (given bool low, ArmCheck dummy_loc))
              (Impl (given zero high, ArmCheck dummy_loc)));
        "an index whose definition overflows gets a verdict" >:: (fun () ->
            let doubled = All (VarSet.singleton m, And [
                A [le (c 1) (lin m)];
                Ex (VarSet.singleton r, All (VarSet.singleton n,
                  Ex (VarSet.singleton i, Impl (low, A [
                      is r (TCons (CNam "Integer", [num (NumDefs.Lin (2, 1, i))]));
                      eq (lin i) (c max_int)]))))]) in
            let overflow = "numeric coefficient overflow" in
            assert_equal (GuardAbd.Undecided overflow) (check doubled);
            assert_equal (GuardAbd.Undecided overflow)
              (GA.check_else_negation ~env ~comparisons:[leq (lin m) (c 5)] (problem doubled));
            assert_equal (GuardAbd.Undecided_abd overflow)
              (GA.abduce ~env ~guard_vars:(VarSet.singleton m) ~entry_prem:[]
                 (problem doubled)));
        "a guard that kills one clause removes the conflict" >:: (fun () ->
            checks ~extra_guard:[leq (lin n) (c 0)] (scoped [first (c 0); second (c 1)]));
        "bounds without a definition share one index" >:: (fun () ->
            let bounded hi = scoped [
                Impl (low, A [is r (integer i); le (c 1) (lin i)]);
                Impl (high, A [is r (integer j); le (lin j) (c hi)])] in
            fails (bounded 0);
            checks (bounded 1));
        "bounds certify an integer witness only if it can round down" >:: (fun () ->
            let after rows = All (VarSet.singleton n, Ex (vars_of_list [i; j], A rows)) in
            let uncertified cn = assert_bool "certified by a rational solution alone"
                (check cn <> GuardAbd.Checks) in
            let twice v = NumDefs.Lin (2, 1, v) and sum = NumDefs.Add [lin i; lin j] in
            checks (after [le (lin n) (lin i)]);
            checks (after [le (lin n) (lin i); le (lin i) (lin j); le (lin j) (succ (lin n))]);
            checks (after [le (lin i) (lin j); le sum (lin n)]);
            checks (after [le (twice i) (lin n)]);
            (* The rational solution of each system below need not round to
               an integer one. The first has none when [n] is odd. *)
            uncertified (after [le (lin n) (twice i); le (twice i) (lin n)]);
            uncertified (after [le (c 1) sum; le sum (c 1); le (lin i) (lin j); le (lin j) (lin i)]);
            uncertified (after [le (lin n) (twice i)]);
            (* A witness bound before [n] cannot follow it. *)
            let before prem rows = Ex (VarSet.singleton i, All (VarSet.singleton n, Impl (prem, A rows))) in
            checks (before low [le (lin n) (lin i)]);
            assert_bool "no witness exceeds every n" (check (before [] [le (lin n) (lin i)]) <> GuardAbd.Checks));
        "clauses with different premises share one witness" >:: (fun () ->
            let common ?(prefix = fun cn -> All (VarSet.singleton n, Ex (vars_of_list [i; j], cn)))
                verdict a b =
              List.iter (fun clauses ->
                  assert_equal verdict (check (prefix (And clauses)))) [[a; b]; [b; a]] in
            let one = common GuardAbd.Checks in
            let unfound = GuardAbd.No_shared_index in
            let split = common unfound in
            let on prem rows = Impl (prem, A rows) in
            let pred = NumDefs.Add [lin n; c (-1)] in
            split (on low [eq (lin i) (lin n)]) (on high [eq (lin i) pred]);
            split (on low [le (lin i) (lin n); le (lin n) (lin i)]) (on high [eq (lin i) pred]);
            split (on low [eq (lin j) (lin n); eq (lin i) (lin j)]) (on high [eq (lin i) pred]);
            one (on low [eq (lin i) (lin n)]) (on high [eq (lin i) (lin n)]);
            one (on low [eq (lin i) (lin n)]) (on high [eq (lin j) pred]);
            (* One clause gives a term that the other accepts under its own
               premise, as an equation or as a bound. *)
            one (on low [eq (lin i) (lin n)]) (on high [le (c 1) (lin i)]);
            one (on low [le (lin i) (lin n)]) (on high [le (c 1) (lin i)]);
            (* Half of [n] would do, but is no integer. *)
            split (on low [le (NumDefs.Lin (2, 1, i)) (lin n)]) (on high [le (c (-3)) (lin i)]);
            (* No linear term is at least [-n] and [n], but a relation is. *)
            one (on low [le (c 0) (NumDefs.Add [lin n; lin i])]) (on high [le (lin n) (lin i)]);
            (* Only the term [-n] for [j] leaves a relation for [i], whichever
               of the two is tried first. *)
            let negated = NumDefs.Lin (-1, 1, n) in
            List.iter (fun (i, j) ->
                one (on low [le negated (lin j); le (lin j) (lin i)])
                  (on high [le (lin j) (c (-1)); le (lin n) (lin i)])) [i, j; j, i];
            (* Two copies of a clause ask for one witness, though no term is a
               maximum. *)
            let maximum = Terms.A (Num_atom (NumDefs.Opti (
                NumDefs.diff (lin n) (lin i), NumDefs.diff negated (lin i), dummy_loc))) in
            let copied prem = on prem [maximum; le (c 1) (lin i)] in
            one (copied [le (c 1) (lin n)]) (copied [le (lin n) (c (-1))]);
            (* A bound whose term is out of range hides no other. *)
            one (on low [le (lin i) (lin n);
                         le (NumDefs.Add [lin i; c min_int]) (c 0)]) (on high [le (c 1) (lin i)]);
            (* A witness bound before [n] is one constant. *)
            let before cn = Ex (VarSet.singleton i, All (VarSet.singleton n, cn)) in
            common ~prefix:before GuardAbd.Checks
              (on low [le (lin n) (lin i)]) (on high [le (lin i) (lin n)]);
            (* Nor can its term mention a later universal. *)
            let around cn = All (VarSet.singleton n, Ex (VarSet.singleton i,
                All (VarSet.singleton m, cn))) in
            let when_m k prem = Impl (le k (lin m) :: le (lin m) k :: prem, A [eq (lin i) (lin m)]) in
            common ~prefix:around GuardAbd.Checks
              (when_m (lin n) low) (on high [eq (lin i) (lin n)]);
            common ~prefix:around unfound (when_m (lin n) low) (when_m pred high));
        "a type cannot follow an inner universal" >:: (fun () ->
            fails (scoped [first (lin n)]));
        "one index cannot take two values" >:: (fun () ->
            fails (scoped [first (c 0); Impl (high, A [is r (integer i); eq (lin i) (c 1)])]));
        "overlapping clauses need one type" >:: (fun () ->
            let per_instance k =
              All (VarSet.singleton n, Ex (VarSet.singleton r,
                All (VarSet.singleton m, Ex (vars_of_list [i; j],
                  And [first (lin n); second ~prem:low k])))) in
            fails (per_instance (succ (lin n)));
            checks (per_instance (lin n)));
        "an alias does not hide the earlier type" >:: (fun () ->
            (* The alias is lifted before the clauses that fix the types. *)
            let aliased k =
              Ex (vars_of_list [r; s], All (VarSet.singleton n, And [
                  A [is s (TVar r)];
                  Impl (low, A [is r (TCons (CNam "Integer", [num (c 0)]))]);
                  Impl (high, A [is s (TCons (CNam "Integer", [num k]))])])) in
            fails (aliased (c 1));
            checks (aliased (c 0)));
        "order and lattice indices are shared too" >:: (fun () ->
            let shared sort atom bot top =
              let o = VNam (sort, "o") and p = VNam (sort, "p") and u = VNam (sort, "u") in
              let clause ?(result = r) prem v bound = Impl (prem, A [
                  is result (TCons (CNam "Ranked", [TVar v])); atom v bound]) in
              let program ?(vs = [n]) clauses =
                Ex (vars_of_list [r; s], All (vars_of_list vs, Ex (vars_of_list [o; p], And clauses))) in
              let either_order check a b = check (program [a; b]); check (program [b; a]) in
              either_order checks (clause low o bot) (clause high p bot);
              either_order fails (clause low o bot) (clause high p top);
              either_order checks (clause low o bot) (clause ~result:s high p top);
              either_order checks (clause low o bot) (clause (low @ high) p top);
              (* A witness satisfies each pair of clauses below, so that they
                 conflict together refutes neither. In the first, the
                 premises hold at different values of [u]. In the others, a
                 witness keeps one premise from holding. *)
              let e = VNam (sort, "e") and f = VNam (sort, "f") in
              let unrefuted outer inner a b = List.iter (fun clauses ->
                  match check (Ex (vars_of_list outer, All (vars_of_list inner,
                    Ex (vars_of_list [o; p], And clauses)))) with
                  | GuardAbd.Fails _ -> assert_failure "refuted clauses that a witness satisfies"
                  | GuardAbd.Checks | GuardAbd.Undecided _ | GuardAbd.No_shared_index -> ()) [[a; b]; [b; a]] in
              let at_value v bound =
                Impl ([atom u bound], A [atom e (`Var f); atom v (`Var u); atom v bound]) in
              unrefuted [e; f] [u] (at_value o bot) (at_value p top);
              let chosen premise v bound =
                Impl (premise, A [atom e (`Var v); atom v bound]) in
              unrefuted [e; f] [n] (chosen (atom f bot :: low) o bot) (chosen (atom f top :: high) p top);
              let typed name prem = is r (TCons (CNam name, [])) :: prem in
              unrefuted [e; r] [n] (chosen (typed "Bool" low) o bot) (chosen (typed "Int" high) p top);
              (* The result precedes [u]. *)
              assert_bool "an index cannot follow a later universal"
                (check (program ~vs:[n; u] [clause low o (`Var u); clause high p (`Var u)])
                 <> GuardAbd.Checks) in
            shared Order_sort (fun v t -> Terms.A (Order_atom (OrderDefs.Eq (OrderDefs.OVar v,
                (match t with `Bot -> OrderDefs.Bot | `Top -> OrderDefs.Top | `Var u -> OrderDefs.OVar u),
                dummy_loc)))) `Bot `Top;
            shared Lattice_sort (fun v t -> Terms.A (Lattice_atom (LatticeDefs.Eq (LatticeDefs.LVar v,
                (match t with `Bot -> LatticeDefs.Bot | `Top -> LatticeDefs.Top | `Var u -> LatticeDefs.LVar u),
                dummy_loc)))) `Bot `Top);
        "a guard is still found beside an agreed type" >:: (fun () ->
            let p = problem (All (VarSet.singleton m,
                And [A [le (c 1) (lin m)]; scoped [first (c 0); second (c 0)]])) in
            match GA.abduce ~env ~guard_vars:(VarSet.singleton m) ~entry_prem:[] p with
            | GuardAbd.Abduced [g] ->
              assert_equal GuardAbd.Checks (GA.check_branches ~env ~extra_guard:[g] p);
              let admits k = GA.check_feasible ~max_rows:1000
                  [g; NumDefs.Eq (lin m, c k, dummy_loc)] in
              assert_equal GuardAbd.Feas_sat (admits 1);
              assert_equal GuardAbd.Feas_unsat (admits 0)
            | _ -> assert_failure "expected the guard 1 <= m");
      ]));

  "#432 guard: GuardAbd proof boundaries, shared witnesses, and integer soundness" >:: (fun () ->
      let open Defs in
      let open Terms in
      let open Infer in
      let module GA = GuardAbd.Make (SearchWiring.Native_sorts) in
      let env = SearchWiring.num_env () in
      let lin v = NumDefs.Lin (1, 1, v) in
      let cst n = NumDefs.Cst (n, 1) in
      let leq t1 t2 = Terms.A (Num_atom (NumDefs.Leq (t1, t2, dummy_loc))) in
      let eq t1 t2 = Terms.A (Num_atom (NumDefs.Eq (t1, t2, dummy_loc))) in
      let opti_max v t1 t2 =
        Terms.A (Num_atom (NumDefs.Opti (NumDefs.diff t1 (lin v), NumDefs.diff t2 (lin v), dummy_loc))) in
      let make_prob ?(nodeadcode = true) cn =
        let q, prefix, cn' = Infer.prenexize_with_prefix cn in
        let branches, arms = Infer.normalize_guard_cnstrnt q cn' in
        { GuardAbd.q; prefix; branches; arms; nodeadcode;
          has_unresolved_local_pred = false; notex_violation = None } in
      (* 1. Incompatible shared-witness control (mirrors NumSTest.ml:1542):
            ∃k ∀n1, n2. (0 ≤ n1 ≤ 1 => n1 ≤ k) ∧ (0 ≤ n2 ≤ 0 => k ≤ n2)
            Each clause alone has a witness, yet no single k satisfies both. *)
      let k = VNam (Int_sort, "k") in
      let n1 = VNam (Int_sort, "n1") and n2 = VNam (Int_sort, "n2") in
      let shared_cn =
        Ex (VarSet.singleton k,
            And [
              All (VarSet.singleton n1,
                   Impl ([leq (cst 0) (lin n1); leq (lin n1) (cst 1)],
                         A [leq (lin n1) (lin k)]));
              All (VarSet.singleton n2,
                   Impl ([leq (cst 0) (lin n2); leq (lin n2) (cst 0)],
                         A [leq (lin k) (lin n2)]));
            ]) in
      (match GA.check_branches ~env ~extra_guard:[] (make_prob shared_cn) with
       | GuardAbd.Fails _ -> ()
       | GuardAbd.Checks ->
         assert_failure "shared-witness counterexample must not check"
       | GuardAbd.No_shared_index ->
         assert_failure "expected Fails on shared-witness counterexample, got No_shared_index"
       | GuardAbd.Undecided msg ->
         assert_failure ("expected Fails on shared-witness counterexample, got Undecided: " ^ msg));
      (* 2. Already-sufficient premise returns No_guard_needed. *)
      let m = VNam (Int_sort, "m") and n = VNam (Int_sort, "n") in
      let gvs = vars_of_list [m; n] in
      let triv_prem = [leq (lin n) (lin m)] in
      let triv_prob =
        make_prob (All (gvs, Impl (triv_prem, A [leq (lin n) (lin m)]))) in
      assert_equal GuardAbd.No_guard_needed
        (GA.abduce ~env ~guard_vars:gvs ~entry_prem:triv_prem triv_prob);
      (* 3. Opti in premise: k = max (m, n) => m = k abduces n <= m,
            and else branch (n = k) checks under negation m + 1 <= n. *)
      let r = VNam (Int_sort, "r") in
      let max_prem = [opti_max r (lin m) (lin n)] in
      let max_all = vars_of_list [m; n; r] in
      let then_max = make_prob (All (max_all, Impl (max_prem, A [eq (lin m) (lin r)]))) in
      let else_max = make_prob (All (max_all, Impl (max_prem, A [eq (lin n) (lin r)]))) in
      (match GA.abduce ~env ~guard_vars:gvs ~entry_prem:max_prem ~else_prob:else_max then_max with
       | GuardAbd.Abduced [c] ->
         assert_equal GuardAbd.Checks
           (GA.check_else_negation ~env ~comparisons:[c] else_max)
       | _ -> assert_failure "expected single abduced comparison for max");
      (* 4. Eq splits into two inequalities, and already-entailed half is pruned. *)
      let eq_prob = make_prob (All (gvs, Impl ([], A [eq (lin m) (lin n)]))) in
      (match GA.abduce ~env ~guard_vars:gvs ~entry_prem:[] eq_prob with
       | GuardAbd.Abduced cs ->
         assert_equal ~printer:string_of_int 2 (List.length cs)
       | _ -> assert_failure "expected two inequalities for m = n");
      let half_prem = [leq (lin m) (lin n)] in
      let half_prob = make_prob (All (gvs, Impl (half_prem, A [eq (lin m) (lin n)]))) in
      (match GA.abduce ~env ~guard_vars:gvs ~entry_prem:half_prem half_prob with
       | GuardAbd.Abduced [_] -> ()
       | _ -> assert_failure "expected pruning to leave one comparison when m <= n is given");
      (* 5. Multi-comparison conjunction: else fails when just one negated disjunct fails. *)
      let two_prob =
        make_prob (All (VarSet.singleton m,
                        Impl ([], A [leq (cst 0) (lin m); leq (lin m) (cst 5)]))) in
      (match GA.abduce ~env ~guard_vars:(VarSet.singleton m) ~entry_prem:[] two_prob with
       | GuardAbd.Abduced ([_; _] as cs) ->
         (* Else requires m <= -1: passes under !(0 <= m) [m <= -1], fails under !(m <= 5) [6 <= m]. *)
         let bad_else =
           make_prob (All (VarSet.singleton m, Impl ([], A [leq (lin m) (cst (-1))]))) in
         (match GA.check_else_negation ~env ~comparisons:cs bad_else with
          | GuardAbd.Fails _ -> ()
          | _ -> assert_failure "conjunction negation must fail when one disjunct fails")
       | _ -> assert_failure "expected 2-comparison conjunction for 0 <= m <= 5");
      (* 6. CFalse negative exclusion: m <= 0 => CFalse abduces 1 <= m. *)
      let neg_prob =
        make_prob (All (VarSet.singleton m,
                        Impl ([leq (lin m) (cst 0)], A [CFalse dummy_loc]))) in
      (match GA.abduce ~env ~guard_vars:(VarSet.singleton m) ~entry_prem:[] neg_prob with
       | GuardAbd.Abduced [c] ->
         assert_equal GuardAbd.Checks
           (GA.check_branches ~env ~extra_guard:[c] neg_prob)
       | _ -> assert_failure "expected 1 <= m to exclude m <= 0 => CFalse");
      (* 7. Contradictory entry fails separately from feasible entry + impossible candidate. *)
      let contra_prem = [leq (lin m) (cst 0); leq (cst 1) (lin m)] in
      let contra_prob =
        make_prob (All (VarSet.singleton m, Impl (contra_prem, A [leq (cst 0) (lin m)]))) in
      (match GA.abduce ~env ~guard_vars:(VarSet.singleton m) ~entry_prem:contra_prem contra_prob with
       | GuardAbd.Failed msg ->
         assert_bool msg (Aux.contains msg "contradictory")
       | _ -> assert_failure "contradictory entry must return Failed");
      let feas_prem = [leq (cst 0) (lin m)] in
      let imposs_prob =
        make_prob (All (VarSet.singleton m, Impl (feas_prem, A [leq (lin m) (cst (-1))]))) in
      (match GA.abduce ~env ~guard_vars:(VarSet.singleton m) ~entry_prem:feas_prem imposs_prob with
       | GuardAbd.Failed msg ->
         assert_bool msg (not (Aux.contains msg "contradictory"))
       | _ -> assert_failure "feasible entry with impossible goal must fail without vacuous guard");
      (* 8. Hidden universal with favorable existential projection:
            ∀m, u. m <= u <= m + 1 => u <= 5 must abduce m <= 4 (not m <= 5);
            ∀m, u. 0 <= u => u <= m has no sufficient guard over m alone. *)
      let u = VNam (Int_sort, "u") in
      let hid_prem = [leq (lin m) (lin u); leq (lin u) (NumDefs.Add [lin m; cst 1])] in
      let hid_prob =
        make_prob (All (vars_of_list [m; u], Impl (hid_prem, A [leq (lin u) (cst 5)]))) in
      (match GA.abduce ~env ~guard_vars:(VarSet.singleton m) ~entry_prem:[] hid_prob with
       | GuardAbd.Abduced [c] ->
         (* Verify m = 5 does not satisfy c, while m = 4 does. *)
         assert_equal GuardAbd.Feas_unsat
           (GA.check_feasible ~max_rows:env.knobs.search_max_rows
              [c; NumDefs.Eq (lin m, cst 5, dummy_loc)]);
         assert_equal GuardAbd.Feas_sat
           (GA.check_feasible ~max_rows:env.knobs.search_max_rows
              [c; NumDefs.Eq (lin m, cst 4, dummy_loc)])
       | _ -> assert_failure "expected m <= 4 for hidden universal u in [m, m + 1]");
      let unb_prob =
        make_prob (All (vars_of_list [m; u],
                        Impl ([leq (cst 0) (lin u)], A [leq (lin u) (lin m)]))) in
      (match GA.abduce ~env ~guard_vars:(VarSet.singleton m) ~entry_prem:[] unb_prob with
       | GuardAbd.Failed _ -> ()
       | _ -> assert_failure "unbounded hidden universal must fail, not certify existential projection");
      (* 9. Fractional integer witness: ∃k:Int. 2k = 1 is refuted;
            ∀n:Int ∃k:Int. 2k = n is Undecided (never Checks). *)
      let frac1 =
        make_prob (Ex (VarSet.singleton k, A [eq (NumDefs.Lin (2, 1, k)) (cst 1)])) in
      (match GA.check_branches ~env ~extra_guard:[] frac1 with
       | GuardAbd.Fails _ -> ()
       | _ -> assert_failure "2*k = 1 over Int must fail");
      let frac_n =
        make_prob (All (VarSet.singleton n,
                        Ex (VarSet.singleton k, A [eq (NumDefs.Lin (2, 1, k)) (lin n)]))) in
      (match GA.check_branches ~env ~extra_guard:[] frac_n with
       | GuardAbd.Undecided _ | GuardAbd.No_shared_index -> ()
       | GuardAbd.Checks -> assert_failure "∀n ∃k:Int. 2k = n must never return Checks"
       | GuardAbd.Fails _ -> ());
      (* 10. Row-limit exhaustion returns Undecided_abd (never vacuous success). *)
      let tight_env = { env with knobs = { env.knobs with search_max_rows = 1 } } in
      let a = VNam (Int_sort, "a") and b = VNam (Int_sort, "b")
      and c = VNam (Int_sort, "c") and d = VNam (Int_sort, "d")
      and x = VNam (Int_sort, "x") and y = VNam (Int_sort, "y") in
      let heavy_prem = [
        opti_max x (lin a) (lin b);
        opti_max y (lin c) (lin d);
        leq (cst 0) (lin a); leq (cst 0) (lin b);
        leq (cst 0) (lin c); leq (cst 0) (lin d);
      ] in
      let heavy_prob =
        make_prob (All (vars_of_list [a; b; c; d; x; y],
                        Impl (heavy_prem, A [leq (lin x) (lin y)]))) in
      (match GA.abduce ~env:tight_env ~guard_vars:(vars_of_list [a; b; c; d])
               ~entry_prem:heavy_prem heavy_prob with
       | GuardAbd.Undecided_abd _ -> ()
       | GuardAbd.No_guard_needed | GuardAbd.Abduced _ ->
         assert_failure "row-limit exhaustion must not certify a vacuous guard"
       | GuardAbd.Failed _ ->
         assert_failure "row-limit exhaustion should report Undecided_abd");
      (* 11. Non-numeric (type clash) fails immediately in GuardAbd.abduce. *)
      let q_m = { empty_q with uni_v = (fun v -> v = m) } in
      let type_clash = {
        GuardAbd.q = q_m;
        prefix = [NumQuery.Forall (VarSet.singleton m)];
        branches = [[], [Eqty (TCons (booltype, []), TCons (integertype, [TVar m]), dummy_loc)]];
        arms = [];
        nodeadcode = true;
        has_unresolved_local_pred = false;
        notex_violation = None;
      } in
      (match GA.abduce ~env ~guard_vars:(VarSet.singleton m) ~entry_prem:[] type_clash with
       | GuardAbd.Failed _ -> ()
       | _ -> assert_failure "non-numeric type clash must fail");
      (* 12. Local-review regressions:
             (a) Extremum [0 = max (m, 0)] survives witness substitution [k := 0]
                 and requires [m <= 0] rather than returning No_guard_needed. *)
      let opti_after_sub =
        make_prob (All (VarSet.singleton m,
                        Ex (VarSet.singleton k,
                            A [eq (lin k) (cst 0); opti_max k (lin m) (cst 0)]))) in
      (match GA.abduce ~env ~guard_vars:(VarSet.singleton m) ~entry_prem:[] opti_after_sub with
       | GuardAbd.Abduced [c] ->
         assert_equal GuardAbd.Feas_unsat
           (GA.check_feasible ~max_rows:env.knobs.search_max_rows
              [c; NumDefs.Eq (lin m, cst 1, dummy_loc)]);
         assert_equal GuardAbd.Feas_sat
           (GA.check_feasible ~max_rows:env.knobs.search_max_rows
              [c; NumDefs.Eq (lin m, cst 0, dummy_loc)])
       | _ -> assert_failure "0 = max(m, 0) must abduce m <= 0 after k := 0");
      (* (b) Sampled points must not conflate witnesses that depend on an outer
             universal: ∀n:Int. ∃kr:Num. (0<=n<=1 => kr=n) ∧ (0<=n ∧ 2n<=1 => kr<=0)
             holds over integers (kr = n), so it must not return Fails. *)
      let kr = VNam (Num_sort, "kr") in
      let dep_witness =
        make_prob (All (VarSet.singleton n,
                        Ex (VarSet.singleton kr,
                            And [
                              Impl ([leq (cst 0) (lin n); leq (lin n) (cst 1)],
                                    A [eq (lin kr) (lin n)]);
                              Impl ([leq (cst 0) (lin n); leq (NumDefs.Lin (2, 1, n)) (cst 1)],
                                    A [leq (lin kr) (cst 0)]);
                            ]))) in
      (match GA.check_branches ~env ~extra_guard:[] dep_witness with
       | GuardAbd.Fails _ ->
         assert_failure "point-dependent witness formula holds on integers and must not fail"
       | GuardAbd.Checks | GuardAbd.Undecided _ | GuardAbd.No_shared_index -> ());
      (* (c) Entailed rational atom [r >= -1] under [r >= 0] alongside an
             unproved rational relaxation on an integer universal must not
             trigger a false rational counterexample. *)
      let rr = VNam (Num_sort, "rr") in
      let rat_entailed =
        make_prob (All (vars_of_list [n; rr],
                        Impl ([leq (cst 0) (lin rr);
                               leq (cst 0) (lin n);
                               leq (lin n) (cst 1);
                               leq (NumDefs.Lin (2, 1, n)) (cst 1)],
                              Ex (VarSet.singleton kr,
                                  A [leq (cst (-1)) (lin rr);
                                     leq (lin kr) (cst 0);
                                     eq (lin kr) (lin n)])))) in
      (match GA.check_branches ~env ~extra_guard:[] rat_entailed with
       | GuardAbd.Fails _ ->
         assert_failure "entailed rational atom rr >= -1 must not produce a false counterexample"
       | GuardAbd.Checks | GuardAbd.Undecided _ | GuardAbd.No_shared_index -> ());
      (* (d) Branch premises over guard variables stay in forbidden-cell
             projection: (1 <= m => m <= -1) ∧ (m <= -1 => 1 <= m) abduces m = 0. *)
      let prem_forb =
        make_prob (All (VarSet.singleton m,
                        And [
                          Impl ([leq (cst 1) (lin m)], A [leq (lin m) (cst (-1))]);
                          Impl ([leq (lin m) (cst (-1))], A [leq (cst 1) (lin m)]);
                        ])) in
      (match GA.abduce ~env ~guard_vars:(VarSet.singleton m) ~entry_prem:[] prem_forb with
       | GuardAbd.Abduced [_; _] -> ()
       | _ -> assert_failure "expected m <= 0 && 0 <= m for guarded contradictory arms");
      (* (e) When fast projection picks a single comparison whose else fails,
             continue to Path 2 to find an alternative whose else checks. *)
      let alt_then =
        make_prob (All (vars_of_list [n; u],
                        Impl ([eq (lin u) (lin n); leq (cst 1) (lin u)],
                              A [leq (cst 2) (lin u)]))) in
      let alt_else =
        make_prob (All (VarSet.singleton n, Impl ([], A [leq (cst 1) (lin n)]))) in
      (match GA.abduce ~env ~guard_vars:(VarSet.singleton n) ~entry_prem:[]
               ~else_prob:alt_else alt_then with
       | GuardAbd.Abduced [c] ->
         assert_equal GuardAbd.Checks
           (GA.check_else_negation ~env ~comparisons:[c] alt_else)
       | _ -> assert_failure "expected single-comparison guard (n <= 0) whose else checks");
      (* 13. Peer review + round 1 regressions:
             (a) Single-clause private existential left of universal:
                 ∃k:Int. ∀n:Int. (0 <= n <= 1 => k = n) must fail, not drop k := n. *)
      let single_scope_cn =
        Ex (VarSet.singleton k,
            All (VarSet.singleton n,
                 Impl ([leq (cst 0) (lin n); leq (lin n) (cst 1)],
                       A [eq (lin k) (lin n)]))) in
      (match GA.check_branches ~env ~extra_guard:[] (make_prob single_scope_cn) with
       | GuardAbd.Fails _ -> ()
       | GuardAbd.Checks ->
         assert_failure "∃k ∀n. (0<=n<=1 => k=n) must not certify Checks"
       | GuardAbd.No_shared_index ->
         assert_failure "expected Fails, got No_shared_index"
       | GuardAbd.Undecided msg ->
         assert_failure ("expected Fails on ∃k ∀n. k=n, got Undecided: " ^ msg));
      (* (b) Shared order and lattice witnesses across clauses must not pass
             independently: ∃o ∀n. (n<=0 => o=⊥) ∧ (1<=n => o=⊤) must fail. *)
      let ov = VNam (Order_sort, "o") in
      let ord_shared_cn =
        Ex (VarSet.singleton ov,
            All (VarSet.singleton n,
                 And [
                   Impl ([leq (lin n) (cst 0)],
                         A [Terms.A (Order_atom (OrderDefs.Eq (OrderDefs.OVar ov, OrderDefs.Bot, dummy_loc)))]);
                   Impl ([leq (cst 1) (lin n)],
                         A [Terms.A (Order_atom (OrderDefs.Eq (OrderDefs.OVar ov, OrderDefs.Top, dummy_loc)))]);
                 ])) in
      (match GA.check_branches ~env ~extra_guard:[] (make_prob ord_shared_cn) with
       | GuardAbd.Fails _ -> ()
       | GuardAbd.Checks ->
         assert_failure "shared order witness o=⊥ ∧ o=⊤ must not certify Checks"
       | GuardAbd.No_shared_index ->
         assert_failure "expected Fails, got No_shared_index"
       | GuardAbd.Undecided msg ->
         assert_failure ("expected Fails on shared order witness, got Undecided: " ^ msg));
      let lv = VNam (Lattice_sort, "e") in
      let lat_shared_cn =
        Ex (VarSet.singleton lv,
            All (VarSet.singleton n,
                 And [
                   Impl ([leq (lin n) (cst 0)],
                         A [Terms.A (Lattice_atom (LatticeDefs.Eq (LatticeDefs.LVar lv, LatticeDefs.Bot, dummy_loc)))]);
                   Impl ([leq (cst 1) (lin n)],
                         A [Terms.A (Lattice_atom (LatticeDefs.Eq (LatticeDefs.LVar lv, LatticeDefs.Top, dummy_loc)))]);
                 ])) in
      (match GA.check_branches ~env ~extra_guard:[] (make_prob lat_shared_cn) with
       | GuardAbd.Fails _ -> ()
       | GuardAbd.Checks ->
         assert_failure "shared lattice witness e=⊥ ∧ e=⊤ must not certify Checks"
       | GuardAbd.No_shared_index ->
         assert_failure "expected Fails, got No_shared_index"
       | GuardAbd.Undecided msg ->
         assert_failure ("expected Fails on shared lattice witness, got Undecided: " ^ msg));
      (* (c) Incomplete search vs proof of no guard: ∀n:Int. ∃k:Int. 2*k = n
             in abduce must report Undecided_abd (n = 0 suffices with k = 0),
             never Failed "no satisfiable comparison guard suffices". *)
      (match GA.abduce ~env ~guard_vars:(VarSet.singleton n) ~entry_prem:[] frac_n with
       | GuardAbd.Undecided_abd _ -> ()
       | GuardAbd.Failed msg ->
         assert_failure ("∀n ∃k:Int. 2k=n must return Undecided_abd, got Failed: " ^ msg)
       | GuardAbd.No_guard_needed ->
         assert_failure "∀n ∃k:Int. 2k=n must not return No_guard_needed"
       | GuardAbd.Abduced cs ->
         (* If a future improvement finds n = 0, verify it genuinely checks. *)
         assert_equal GuardAbd.Checks
           (GA.check_branches ~env ~extra_guard:cs frac_n));
      (* (d) Discriminating candidate-feasibility control: entry premise 0 <= m
             is feasible and then has CFalse under 0 <= m (skipping fast_candidate),
             so only candidate feasibility blocks the vacuous complement m <= -1. *)
      let cand_feas_prob =
        make_prob (All (VarSet.singleton m,
                        Impl ([leq (cst 0) (lin m)], A [CFalse dummy_loc]))) in
      (match GA.abduce ~env ~guard_vars:(VarSet.singleton m)
               ~entry_prem:[leq (cst 0) (lin m)] cand_feas_prob with
       | GuardAbd.Failed msg ->
         assert_bool msg (not (Aux.contains msg "contradictory"))
       | _ -> assert_failure "unsatisfiable candidate m <= -1 under 0 <= m must fail");
      (* 14. Round-2 negation-disjunct shared-witness regressions:
             (a) Numeric existential preceding guard variable across negation
                 disjuncts: comparisons = [0 <= n; n <= 5],
                 else = ∃kr:Num. ∀n:Int. (n <= -1 => kr = 0) ∧ (6 <= n => kr = 1)
                 must fail, while a compatible shared witness (kr = 0 on both)
                 must check. *)
      let band_comps = [NumDefs.Leq (cst 0, lin n, dummy_loc);
                        NumDefs.Leq (lin n, cst 5, dummy_loc)] in
      let neg_shared_num_bad =
        make_prob (Ex (VarSet.singleton kr,
                       All (VarSet.singleton n,
                            And [
                              Impl ([leq (lin n) (cst (-1))], A [eq (lin kr) (cst 0)]);
                              Impl ([leq (cst 6) (lin n)], A [eq (lin kr) (cst 1)]);
                            ]))) in
      (match GA.check_else_negation ~env ~comparisons:band_comps neg_shared_num_bad with
       | GuardAbd.Fails _ -> ()
       | GuardAbd.Checks ->
         assert_failure "∃kr ∀n. (n<=-1 => kr=0) ∧ (6<=n => kr=1) must not certify Checks"
       | GuardAbd.No_shared_index ->
         assert_failure "expected Fails, got No_shared_index"
       | GuardAbd.Undecided msg ->
         assert_failure ("expected Fails on incompatible shared witness across disjuncts, got Undecided: " ^ msg));
      let neg_shared_num_ok =
        make_prob (Ex (VarSet.singleton kr,
                       All (VarSet.singleton n,
                            And [
                              Impl ([leq (lin n) (cst (-1))], A [eq (lin kr) (cst 0)]);
                              Impl ([leq (cst 6) (lin n)], A [eq (lin kr) (cst 0)]);
                            ]))) in
      assert_equal GuardAbd.Checks
        (GA.check_else_negation ~env ~comparisons:band_comps neg_shared_num_ok);
      (* (b) Order existential preceding guard variable across negation disjuncts:
             ∃o:Order. ∀n:Int. (n <= -1 => o = ⊥) ∧ (6 <= n => o = ⊤) must fail. *)
      let neg_shared_ord_bad =
        make_prob (Ex (VarSet.singleton ov,
                       All (VarSet.singleton n,
                            And [
                              Impl ([leq (lin n) (cst (-1))],
                                    A [Terms.A (Order_atom (OrderDefs.Eq (OrderDefs.OVar ov, OrderDefs.Bot, dummy_loc)))]);
                              Impl ([leq (cst 6) (lin n)],
                                    A [Terms.A (Order_atom (OrderDefs.Eq (OrderDefs.OVar ov, OrderDefs.Top, dummy_loc)))]);
                            ]))) in
      (match GA.check_else_negation ~env ~comparisons:band_comps neg_shared_ord_bad with
       | GuardAbd.Fails _ -> ()
       | GuardAbd.Checks ->
         assert_failure "∃o ∀n. (n<=-1 => o=⊥) ∧ (6<=n => o=⊤) must not certify Checks"
       | GuardAbd.No_shared_index ->
         assert_failure "expected Fails, got No_shared_index"
       | GuardAbd.Undecided msg ->
         assert_failure ("expected Fails on incompatible shared order witness across disjuncts, got Undecided: " ^ msg));
      (* (c) Defining operand existential inside else still propagates across
             both negation disjuncts so dead inner branches are dropped. *)
      let xop = VNam (Int_sort, "xop") in
      let neg_op_def =
        make_prob (All (VarSet.singleton n,
                        Ex (VarSet.singleton xop,
                            And [
                              Impl ([], A [eq (lin xop) (lin n)]);
                              Impl ([leq (cst 0) (lin xop); leq (lin xop) (cst 5)],
                                    A [CFalse dummy_loc]);
                            ]))) in
      assert_equal GuardAbd.Checks
        (GA.check_else_negation ~env ~comparisons:band_comps neg_op_def);
      (* (d) When a strictly dominating operand constraint has unknown
             reachability (e.g. nonlinear atom), a contradiction in the inner
             arm must report Undecided rather than Fails. *)
      let nonlin_eq =
        Terms.A (Num_atom (NumDefs.Eq (lin xop, NumDefs.Mul [lin n; lin n], dummy_loc))) in
      let unk_reach_num =
        make_prob (All (VarSet.singleton n,
                        Ex (VarSet.singleton xop,
                            And [
                              Impl ([], A [nonlin_eq]);
                              Impl ([leq (lin xop) (cst (-1))], A [leq (cst 1) (cst 0)]);
                            ]))) in
      (match GA.check_branches ~env ~extra_guard:[] unk_reach_num with
       | GuardAbd.Undecided _ | GuardAbd.No_shared_index -> ()
       | GuardAbd.Fails _ ->
         assert_failure "unestablished reachability with numeric contradiction must return Undecided"
       | GuardAbd.Checks ->
         assert_failure "unestablished reachability with numeric contradiction must not return Checks");
      let unk_reach_ord =
        make_prob (All (VarSet.singleton n,
                        Ex (VarSet.singleton xop,
                            And [
                              Impl ([], A [nonlin_eq]);
                              Impl ([leq (lin xop) (cst (-1))],
                                    A [Terms.A (Order_atom (OrderDefs.Eq (OrderDefs.Bot, OrderDefs.Top, dummy_loc)))]);
                            ]))) in
      (match GA.check_branches ~env ~extra_guard:[] unk_reach_ord with
       | GuardAbd.Undecided _ | GuardAbd.No_shared_index -> ()
       | GuardAbd.Fails _ ->
         assert_failure "unestablished reachability with order contradiction must return Undecided"
       | GuardAbd.Checks ->
         assert_failure "unestablished reachability with order contradiction must not return Checks");
      (* (e) Non-dominating defining obligation or unresolved PredVarU on an
             operand existential must downgrade reachability to Undecided
             rather than reporting a contradiction as Fails. *)
      let non_dom_op =
        make_prob (All (VarSet.singleton m,
                        Ex (VarSet.singleton xop,
                            And [
                              Impl ([leq (lin m) (cst 0)], A [leq (cst 0) (lin xop)]);
                              Impl ([leq (cst 1) (lin m)], A [leq (cst 0) (lin xop)]);
                              Impl ([leq (lin xop) (cst (-1))], A [leq (cst 1) (cst 0)]);
                            ]))) in
      (match GA.check_branches ~env ~extra_guard:[] non_dom_op with
       | GuardAbd.Undecided _ | GuardAbd.No_shared_index -> ()
       | GuardAbd.Fails _ ->
         assert_failure "non-dominating operand constraints must return Undecided, not Fails"
       | GuardAbd.Checks ->
         assert_failure "non-dominating operand constraints must not return Checks");
      let pred_op =
        make_prob (All (VarSet.singleton n,
                        Ex (VarSet.singleton xop,
                            And [
                              Impl ([], A [PredVarU (999999, TCons (integertype, [TVar xop]), dummy_loc)]);
                              Impl ([leq (lin xop) (cst (-1))], A [leq (cst 1) (cst 0)]);
                            ]))) in
      (match GA.check_branches ~env ~extra_guard:[] pred_op with
       | GuardAbd.Undecided _ | GuardAbd.No_shared_index -> ()
       | GuardAbd.Fails _ ->
         assert_failure "unresolved PredVarU operand definition must return Undecided, not Fails"
       | GuardAbd.Checks ->
         assert_failure "unresolved PredVarU operand definition must not return Checks");
      (* (f) Real-code arm reachability (ArmCheck) under nodeadcode uses the
             same completeness check: a trivial arm guarded by a conditional
             operand whose definitions do not dominate the arm must report
             Undecided rather than certifying Checks. *)
      let arm_non_dom =
        make_prob (All (VarSet.singleton m,
                        Ex (VarSet.singleton xop,
                            And [
                              Impl ([leq (lin m) (cst 0)], A [leq (cst 0) (lin xop)]);
                              Impl ([leq (cst 1) (lin m)], A [leq (cst 0) (lin xop)]);
                              Impl ([leq (lin xop) (cst (-1))], ArmCheck dummy_loc);
                            ]))) in
      (match GA.check_branches ~env ~extra_guard:[] arm_non_dom with
       | GuardAbd.Undecided _ | GuardAbd.No_shared_index -> ()
       | GuardAbd.Checks ->
         assert_failure "ArmCheck with incomplete conditional operand must not certify Checks"
       | GuardAbd.Fails _ ->
         assert_failure "ArmCheck with incomplete conditional operand should report Undecided"));

  "Search.Make.prepare registers chiK_anchor from negative branch" >:: (fun () ->
      let open Defs in
      let open Terms in
      let module S = Search.Make (Empty_sorts) (Default_int_host) in
      let b_neg = VNam (Type_sort, "b_neg") in
      let arg = VNam (Type_sort, "arg") in
      let anchor = VNam (Type_sort, "anchor") in
      let chi_k = 7 in
      let brs = [
        [], [PredVarB (chi_k, TVar b_neg, TVar arg, dummy_loc)];
        [], [PredVarU (chi_k, TVar anchor, dummy_loc); CFalse dummy_loc];
      ] in
      let q_mock = {
        empty_q with
        uni_v = (fun v -> v = b_neg || v = arg);
        cmp_v = (fun v1 v2 ->
            if v1 = v2 then Same_quant
            else if v1 = anchor then Right_of
            else if v2 = anchor then Left_of
            else Same_quant);
      } in
      let session =
        S.prepare ~settings:Settings.default ~check_only:[] ~arms:[]
          q_mock [] (Hashtbl.create 1) brs in
      let q = S.quantifier session in
      assert_bool "chi_k must be recognized as a postcondition predicate"
        (q.is_chiK chi_k);
      assert_equal ~msg:"chiK_anchor must be registered from the negative branch"
        ~printer:(function None -> "None" | Some v -> "Some " ^ var_str v)
        (Some anchor) (Hashtbl.find_opt q.chiK_anchor chi_k));
]
