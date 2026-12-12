(** Unit and integration tests for the rewritten search library
    ({!Invargent_search}), adapters ({!SearchAdapters}), and [-new_search]
    flag (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open OUnit
open Invargent_search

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
      let ev : Phase.events = {
        postcond_restarted;
        request_supplier = req;
        pure_finite_progress = false;
        prologue_finished = false;
      } in
      match Phase.next settings ph ev with
      | None ->
        assert_equal
          ~msg:(Printf.sprintf "%s expected exhaustion at budget=%d" label settings.budget)
          settings.budget step_idx
      | Some ph' ->
        let m'' = model_advance m' ~postcond_restarted ~request_supplier:req in
        go (step_idx + 1) ph' m'' rest in
  go 0 (Phase.initial settings) (model_initial ~widen_after:disj_step.(5))
    events_seq

let infer_source_with ?search ?settings ?(check = true) src =
  Terms.reset_state ();
  Infer.reset_state ();
  let prog = InvarGenT.parse (Lexing.from_string src) in
  let check_excluded check_only =
    InvarGenT.solve_checked_with ?search ?settings check_only in
  let solver = check_excluded [] in
  InvarGenT.infer ~check_excluded ~solver ~check (Infer.normalize_program prog)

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
        InvarGenT.process_file ~search:InvarGenT.New_search
          ~do_sig:true ~do_ml:true ~verif_ml:true (base ^ ".gadt") in
      assert_bool ("OCaml verification failed for " ^ name)
        (verif_res = None || verif_res = Some 0);
      let expected = input_file (file ^ ".gadti.target") in
      let actual = input_file (base ^ ".gadti") in
      assert_equal ~msg:("signature mismatch under -new_search for " ^ name)
        ~cmp:(fun a b -> signature_tokens a = signature_tokens b)
        ~printer:Fun.id expected actual)

let split_with sorts op ~owner ~params =
  let module MS = Sorts.Make (struct let sorts = sorts end) in
  let q, _ = Quantifier.create op in
  q.add_bchi owner 0 ~posi:false ~chiK:false;
  q.add_b_vs_of owner params;
  let bvs = Quantifier.bparams ~include_postconds:false q in
  bvs, fun ans -> ignore (MS.split false ~avs:[] ans ~bvs q)

let split_rewritten_invariant =
  split_with [Sort.Sort (module SearchAdapters.Order_sort);
              Sort.Sort (module SearchAdapters.Lattice_sort)]

(* The sorts [-new_search] installs, whose order and lattice entries are the
   native sorts. *)
let split_installed_invariant = split_with SearchAdapters.sorts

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
    let setup () =
      let op, _ = Infer.prenexize
          (Infer.Ex (VarSet.singleton root,
                     All (VarSet.singleton foreign,
                          All (VarSet.singleton owner,
                               Ex (VarSet.singleton bridge, A []))))) in
      let bvs, split =
        split_invariant op ~owner ~params:(VarMap.singleton owned owned) in
      assert_equal Same_quant (op.cmp_v owned foreign);
      assert_bool "only the predicate parameter belongs to bvs"
        (op.uni_v owned && op.uni_v foreign
         && VarSet.mem owned bvs && not (VarSet.mem foreign bvs));
      split in
    let lower = leq foreign bridge lower_loc and upper = leq bridge owned upper_loc in
    setup () [upper];
    let msg = String.capitalize_ascii (sort_str sort) ^ " quantifier violation" in
    let split = setup () in
    match split [lower; upper] with
    | () -> assert_failure ("expected " ^ msg)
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
  bvs; xbvs = []; orig_ren = Hashtbl.create 1; b_of_v = Fun.id;
  upward_of = (fun _ _ -> false); nonparam_vars = Defs.VarSet.empty;
  allow_fractional = (fun _ -> false); round = 2; trace_site = "test";
  recover_caller = false; dissociate = false; neg_before_abd = true; any_negatives = has_guards;
}

let host_branch prem concl : Problem.abd_branch =
  { is_nonrec = true; chi_pos = []; prem; concl }

let tests = "Search" >::: [
  "term host uses its own candidate budget" >:: (fun () ->
      let open Defs in
      let open Terms in
      let var = VNam (Type_sort, "ta") in
      let bvs = VarSet.singleton var in
      let goal = Eqty (TVar var, ty_unit, dummy_loc) in
      let old () = Abduction.abd empty_q ~bvs ~xbvs:[] ~upward_of:empty_q.upward_of
          ~nonparam_vars:VarSet.empty ~iter_no:2 ~discard:Invariants.empty_dl
          [true, [], [], [goal]] [] in
      let run steps = SearchAdapters.Host.abd
          ~settings:{ Settings.default with term_abd_steps = steps }
          ~sort_negatives:true ~call_inputs:[]
          empty_q (host_call ~bvs ~has_guards:false) ~discard:SearchAdapters.Host.no_discard
          [host_branch [] [goal]] [] in
      let outer = save_solver_flags () and budget = !Abduction.timeout_count in
      Fun.protect ~finally:(fun () -> restore_solver_flags outer; Abduction.timeout_count := budget)
        (fun () ->
           Abduction.timeout_count := 0;
           (match old () with
            | exception NoAnswer (Type_sort, "term abduction failed", _, _) -> ()
            | _ -> assert_failure "expected old term budget to fail");
           let answer = match run 700 with
             | Ok ((_, _, answer), flags) -> assert_bool "fresh budget" (not flags.term_timeout); answer
             | Error (exn, _) -> raise exn in
           Abduction.timeout_count := 700;
           let _, _, expected = old () in
           assert_equal expected answer;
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
        match SearchAdapters.Host.abd
                ~settings:{ Settings.default with term_abd_steps = 0; term_abd_fails = 0 }
                ~sort_negatives:true ~call_inputs:[] empty_q
                (host_call ~bvs:(VarSet.singleton ta) ~has_guards:false)
                ~discard:SearchAdapters.Host.no_discard brs [] with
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
      let run prem concl = SearchAdapters.Host.abd ~settings:Settings.default
          ~sort_negatives:true ~call_inputs:[]
          empty_q (host_call ~bvs:VarSet.empty ~has_guards:false)
          ~discard:SearchAdapters.Host.no_discard [host_branch prem concl] [] in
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
        include SearchAdapters.Num_sort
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
        include SearchAdapters.Num_sort
        let satisfiable ?charge_label ?state f =
          if f = [positive; excluded] then incr mixed_checks;
          SearchAdapters.Num_sort.satisfiable ?charge_label ?state f
        let abd ~settings:_ _ _ ~discard:_ ~negatives _ =
          seen_num := negatives; Ok (([], [positive]), empty_solver_flags)
      end in
      let module O = struct
        include SearchAdapters.Order_sort
        let abd ~settings:_ _ _ ~discard:_ ~negatives _ =
          seen_order := negatives; Ok (([], []), empty_solver_flags)
      end in
      let module H = TermHost.Make (struct let sorts = [Sort.Sort (module N); Sort.Sort (module O)] end)
          (struct let phantom_family _ = [] end) in
      let guards = [[], dummy_loc; [A (Num_atom excluded)], dummy_loc; [A (Order_atom ord)], dummy_loc;
                    [A (Order_atom ord); A (Num_atom excluded)], dummy_loc] in
      (match H.abd ~settings:Settings.default ~sort_negatives:true ~call_inputs:[] empty_q
               (host_call ~bvs:VarSet.empty ~has_guards:true) ~discard:H.no_discard [] guards with
       | Ok ((_, _, (_, [A (Num_atom found)])), _) -> assert_equal positive found
       | _ -> assert_failure "expected the first sort's answer");
      assert_equal [[], dummy_loc; [excluded], dummy_loc; [excluded], dummy_loc] !seen_num;
      assert_equal ~msg:"only the mixed guard has a later consumer" 1 !mixed_checks;
      assert_equal [[ord], dummy_loc] !seen_order);

  "mixed and all-dead disjunctions agree with the old generalization" >:: (fun () ->
      let open Defs in
      let open Terms in
      let payload n =
        Eqty (TVar delta, TCons (integertype, [num (NumDefs.Cst (n,1))]), dummy_loc) in
      let dead = A (Lattice_atom (LatticeDefs.Leq (LatticeDefs.Top, LatticeDefs.Bot, dummy_loc))) in
      let numeric_dead = A (Num_atom (NumDefs.Leq (NumDefs.Cst (1,1), NumDefs.Cst (0,1), dummy_loc))) in
      let check brs =
        let old = preserving_fresh_ids (fun () ->
            DisjElim.disjelim empty_q ~bvs:VarSet.empty ~param_bvs:VarSet.empty
              ~up_of_anchor:(fun _ -> true) ~do_num:true ~guess:true ~initstep:true ~residuum:[] brs) in
        let actual = preserving_fresh_ids (fun () ->
            SearchAdapters.Host.disjelim ~settings:Settings.default empty_q ~previous:[]
              ~bvs:VarSet.empty ~param_bvs:VarSet.empty ~up_of_anchor:(fun _ -> true)
              ~do_num:true ~guess:true ~initstep:true ~residuum:[] brs) in
        match actual with Ok answer -> assert_equal old answer | Error (exn, _) -> raise exn in
      check [[dead], [payload 1]; [], [payload 2]];
      check [[dead], [payload 1]; [numeric_dead], [payload 2]]);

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
        (SearchAdapters.Num_sort.project (List.rev previous)));

  "Phase.facts matches Invariants.disj_step across rounds 0..11 with and without restarts" >:: (fun () ->
      let default_ds = Array.copy Invariants.disj_step in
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

  "Phase.next halts after exactly settings.budget non-converged steps" >:: (fun () ->
      List.iter (fun budget ->
          let settings = { Settings.default with budget } in
          let rec count steps ph =
            let ev : Phase.events = {
              postcond_restarted = (steps mod 3 = 2);
              request_supplier = (steps = 8);
              pure_finite_progress = false;
              prologue_finished = false;
            } in
            match Phase.next settings ph ev with
            | None -> steps
            | Some ph' -> count (steps + 1) ph' in
          assert_equal ~printer:string_of_int
            ~msg:(Printf.sprintf "budget=%d" budget)
            budget (count 0 (Phase.initial settings)))
        [0; 1; 3; 8; 11; 15]);

  "error message constants match Invariants" >:: (fun () ->
      assert_equal ~printer:Fun.id
        Invariants.reachable_assert_msg Problem.reachable_assert_msg;
      assert_equal ~printer:Fun.id
        Invariants.unreachable_arm_msg Problem.unreachable_arm_msg);

  "Abort skips enclosing finish frames while Backtrack cuts and retries" >:: (fun () ->
      let cut_calls = ref 0 in
      let abd_calls = ref 0 in
      let run_mock ~cut_on_round2 =
        cut_calls := 0;
        abd_calls := 0;
        Terms.reset_state ();
        let module Mock_sorts = struct let sorts = [] end in
        let b = Terms.fresh_typ_var () in
        let dummy_atom =
          Terms.Eqty (Terms.TVar b, Terms.ty_unit, Defs.dummy_loc) in
        let module Mock_host : Sort.HOST with type discard = int = struct
          type discard = int
          let no_discard = 0
          let is_empty_discard d = d = 0
          let cut sort _ d =
            incr cut_calls;
            if cut_on_round2 && d < 1 then Some (sort, d + 1) else None
          let sort_discards _ _ = []

          let abd ~settings:_ ~sort_negatives:_ ~call_inputs:_ _ ({round; _} : Sort.abd_call) ~discard:_ _ _ =
            incr abd_calls;
            if round = 0 then
              Ok ((Defs.VarSet.empty, Defs.VarMap.empty, ([], [])),
                  Defs.empty_solver_flags)
            else if round = 1 then
              (* Return an atom so round 1 does not stabilize (takes [Step_continue]
                 instead of [Step_advance_no_cut]), creating two nested [finish]
                 frames (round 0 and round 1) around round 2. *)
              Ok ((Defs.VarSet.empty, Defs.VarMap.empty, ([], [dummy_atom])),
                  Defs.empty_solver_flags)
            else
              Error (Terms.NoAnswer (Defs.Num_sort, "mock fail", None, Defs.dummy_loc), Defs.empty_solver_flags)
          let disjelim ~settings:_ _ ?previous_type:_ ~previous:_ ~bvs:_ ~param_bvs:_
              ~up_of_anchor:_ ~do_num:_ ~guess:_ ~initstep:_ ~residuum:_ _ =
            Ok (false, [], ([], []), [])
        end in
        let module S = Search.Make (Mock_sorts) (NumLogic) (Mock_host) in
        let brs = [
          [Terms.PredVarU (1, Terms.TVar b, Defs.dummy_loc)],
          [Terms.PredVarU (1, Terms.TVar b, Defs.dummy_loc)];
        ] in
        let q_mock = { Defs.empty_q with uni_v = (fun v -> v = b) } in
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
        ~printer:string_of_int 5 !abd_calls);

  "Host.abd captures solver flags into results and restores global refs" >:: (fun () ->
      let saved_cand = !NumS.abd_candidates_count
      and saved_flags = Defs.save_solver_flags () in
      Fun.protect ~finally:(fun () ->
          NumS.abd_candidates_count := saved_cand;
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
            bvs; xbvs = [pred, bvs]; orig_ren = Hashtbl.create 1; b_of_v = Fun.id;
            upward_of = (fun _ _ -> false); nonparam_vars = Defs.VarSet.empty;
            allow_fractional = (fun _ -> false); round = 2; trace_site = "test";
            recover_caller = false; dissociate = false; neg_before_abd = true; any_negatives = false } in
          NumS.abd_candidates_count := 0;
          (* Adapter call: captures num_candidates in failure.flags and restores
             global NumS.abd_candidates_flag back to false. *)
          (match
             SearchAdapters.Host.abd ~settings:Settings.default ~sort_negatives:true
               ~call_inputs:[] q call
               ~discard:SearchAdapters.Host.no_discard brs []
           with
           | Error (_, flags) ->
             assert_bool "adapter failure must record num_candidates flag"
               flags.num_candidates;
             assert_bool "adapter must restore global abd_candidates_flag"
               (not !NumS.abd_candidates_flag)
           | Ok _ ->
             assert_failure "expected candidate-limit failure with abd_candidates_count=0");
          (* Negative control: calling Abduction.abd directly leaks the global flag. *)
          let raw_brs = List.map (fun (br : Problem.abd_branch) ->
              br.is_nonrec, [], br.prem, br.concl) brs in
          (try
             ignore (Abduction.abd q ~bvs ~xbvs:[1, bvs] ~upward_of:(fun _ _ -> false)
                       ~nonparam_vars:Defs.VarSet.empty ~iter_no:2
                       ~discard:Invariants.empty_dl raw_brs []);
             assert_failure "expected raw Abduction.abd to fail at abd_candidates_count=0"
           with Terms.NoAnswer _ ->
             assert_bool "negative control: raw Abduction.abd leaves global flag set"
               !NumS.abd_candidates_flag);
          (* Restore budget and verify a subsequent passing adapter call returns
             clean flags. *)
          Defs.clear_solver_flags ();
          NumS.abd_candidates_count := saved_cand;
          match
            SearchAdapters.Host.abd ~settings:Settings.default ~sort_negatives:true
              ~call_inputs:[] q call
              ~discard:SearchAdapters.Host.no_discard brs []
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
        infer_source_with ~search:InvarGenT.New_search ~settings:settings_on src in
      InvarGenT.check_annotated annot;
      assert_bool "expected pure-lattice fixpoint to run past budget=2"
        (!Invariants.last_solve_pass > 2);
      (* Negative control: disabling pure_lattice_bypass hits budget=2. *)
      let settings_off =
        { Settings.default with budget = 2; pure_lattice_bypass = false } in
      match infer_source_with ~search:InvarGenT.New_search ~settings:settings_off src with
      | _ -> assert_failure "expected non-convergence with pure_lattice_bypass=false"
      | exception Terms.NoAnswer (Defs.Type_sort, "Answers do not converge", _, _) -> ());

  "routing controls: default, Old_search, and New_search obey their own budgets" >:: (fun () ->
      let src = {|
datatype Nat : int
datacons Z : Nat 0
datacons S : ∀n[0 ≤ n]. Nat n ⟶ Nat (n + 1)
let rec id = function Z -> Z | S x -> S (id x)
|} in
      let saved_timeout = !Invariants.timeout_count in
      Fun.protect ~finally:(fun () -> Invariants.timeout_count := saved_timeout) (fun () ->
          (* Control 1: Old_search fails when Invariants.timeout_count=0,
             while omitted ?search (default) and explicit New_search with
             Settings.default pass. *)
          Invariants.timeout_count := 0;
          (match infer_source_with ~search:InvarGenT.Old_search src with
           | _ -> assert_failure "expected Old_search to fail at timeout_count=0"
           | exception Terms.NoAnswer (Defs.Type_sort, "Answers do not converge", _, _) -> ());
          ignore (infer_source_with ~settings:Settings.default src);
          ignore (infer_source_with ~search:InvarGenT.New_search
                    ~settings:Settings.default src);
          (* Control 2: omitted ?search (default) and explicit New_search fail
             when Settings.budget=0, while Old_search with default timeout_count passes. *)
          Invariants.timeout_count := saved_timeout;
          ignore (infer_source_with ~search:InvarGenT.Old_search src);
          (match infer_source_with
                   ~settings:{ Settings.default with budget = 0 } src with
           | _ -> assert_failure "expected default search to fail at budget=0"
           | exception Terms.NoAnswer (Defs.Type_sort, "Answers do not converge", _, _) -> ());
          match infer_source_with ~search:InvarGenT.New_search
                  ~settings:{ Settings.default with budget = 0 } src with
          | _ -> assert_failure "expected New_search to fail at budget=0"
          | exception Terms.NoAnswer (Defs.Type_sort, "Answers do not converge", _, _) -> ());
      (* INVARGENT_SEARCH parsing: absent, empty, and "new" select New_search,
         "old" selects Old_search, and anything else fails closed. *)
      let pr_search = function
        | InvarGenT.Old_search -> "Old_search"
        | InvarGenT.New_search -> "New_search" in
      assert_equal ~printer:pr_search InvarGenT.New_search InvarGenT.default_search;
      assert_equal ~printer:pr_search InvarGenT.New_search (InvarGenTTest.search_of_env None);
      assert_equal ~printer:pr_search InvarGenT.New_search (InvarGenTTest.search_of_env (Some ""));
      assert_equal ~printer:pr_search InvarGenT.New_search (InvarGenTTest.search_of_env (Some "new"));
      assert_equal ~printer:pr_search InvarGenT.Old_search (InvarGenTTest.search_of_env (Some "old"));
      assert_raises
        (Failure "Unknown INVARGENT_SEARCH=\"bogus\" (expected \"old\" or \"new\")")
        (fun () -> ignore (InvarGenTTest.search_of_env (Some "bogus"))));

  "CLI -new_search flag runs end-to-end" >:: (fun () ->
      let tmp = Filename.temp_file "invargent_cli_new_search_" ".gadt" in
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
            InvarGenTTest.run_invargent_cli ["-new_search"; "-no_ml"; "-no_verif"; tmp] in
          assert_equal
            ~printer:InvarGenTTest.pr_process_status
            ~msg:("CLI -new_search exit code:\n" ^ out)
            (Unix.WEXITED 0) status;
          assert_bool "CLI -new_search must write .gadti" (Sys.file_exists gadti);
          let sig_text = input_file gadti in
          assert_bool ("unexpected signature: " ^ sig_text)
            (String.length sig_text > 0)));

  "CLI defaults to new search and -old_search selects legacy search" >:: (fun () ->
      let cli_options, _ = InvarGenT.cli_options () in
      let has_flag name =
        List.exists (fun ((flag, _, _), _) -> flag = name) cli_options in
      assert_bool "cli_options must register -new_search" (has_flag "-new_search");
      assert_bool "cli_options must register -old_search" (has_flag "-old_search");
      let run_with_shadow flags src_file shadow_log =
        let overrides = [
          "INVARGENT_NUM_SHADOW", Some "1";
          "INVARGENT_NUM_SHADOW_LOG", Some shadow_log;
          "INVARGENT_SEARCH", None;
        ] in
        let base_env =
          Array.to_list (Unix.environment ())
          |> List.filter (fun entry ->
              not (List.exists (fun (k, _) ->
                  String.starts_with ~prefix:(k ^ "=") entry) overrides)) in
        let extra_env =
          List.filter_map (fun (k, v) -> Option.map (fun s -> k ^ "=" ^ s) v) overrides in
        let env = Array.of_list (base_env @ extra_env) in
        let status, out, _ =
          InvarGenTTest.run_cli_raw ~env ~streams:InvarGenTTest.Merged
            (flags @ ["-no_ml"; "-no_verif"; src_file]) in
        status, out in
      let tmp = Filename.temp_file "invargent_cli_default_" ".gadt" in
      let base = Filename.chop_suffix tmp ".gadt" in
      let gadti = base ^ ".gadti" in
      let shadow_log = base ^ ".shadow.log" in
      let cleanup () =
        List.iter InvarGenTTest.remove_if_exists [tmp; gadti; shadow_log] in
      Fun.protect ~finally:cleanup (fun () ->
          InvarGenTTest.write_text_file tmp
            "datatype Nat : int\n\
             datacons Z : Nat 0\n\
             datacons S : ∀n[0 ≤ n]. Nat n ⟶ Nat (n + 1)\n\
             let rec add = function Z -> (fun y -> y) | S x -> (fun y -> S (add x y))\n";
          let check_case label flags expect_new =
            InvarGenTTest.remove_if_exists gadti;
            InvarGenTTest.remove_if_exists shadow_log;
            let status, out = run_with_shadow flags tmp shadow_log in
            assert_equal
              ~printer:InvarGenTTest.pr_process_status
              ~msg:(label ^ " exit code:\n" ^ out)
              (Unix.WEXITED 0) status;
            assert_bool (label ^ " must write .gadti") (Sys.file_exists gadti);
            let sig_text = input_file gadti in
            assert_bool (label ^ " unexpected signature: " ^ sig_text)
              (String.length sig_text > 0);
            if expect_new then (
              assert_bool (label ^ " must trigger Shadow_num_sort log")
                (Sys.file_exists shadow_log);
              let log_text = input_file shadow_log in
              assert_bool (label ^ " shadow log missing compared: entry: " ^ log_text)
                (Aux.contains log_text "compared:"))
            else
              assert_bool (label ^ " must not trigger Shadow_num_sort log")
                (not (Sys.file_exists shadow_log));
            sig_text in
          let sig_new = check_case "explicit -new_search" ["-new_search"] true in
          let sig_def = check_case "flagless default" [] true in
          let sig_old = check_case "explicit -old_search" ["-old_search"] false in
          ignore (check_case "-old_search then -new_search" ["-old_search"; "-new_search"] true);
          ignore (check_case "-new_search then -old_search" ["-new_search"; "-old_search"] false);
          assert_equal ~printer:Fun.id ~msg:"default and -new_search signatures must match"
            sig_new sig_def;
          assert_equal ~printer:Fun.id ~msg:"-old_search and -new_search signatures must match"
            sig_new sig_old));

  "New_search fixture: without postconditions (eval)" >::
    run_new_search_fixture "eval";
  "New_search fixture: existential postcondition (avl_tree)" >::
    run_new_search_fixture "avl_tree";
  "New_search fixture: widening pass (capped_climb)" >:: (fun () ->
      let (), lines = Trace.capture (run_new_search_fixture "capped_climb") in
      let reached_widening =
        List.exists (fun line ->
            String.length line >= 12 &&
            String.sub line 0 11 = "TRACE pass " &&
            let rest = String.sub line 11 (String.length line - 11) in
            match String.split_on_char ' ' rest with
            | n :: _ -> (match int_of_string_opt n with Some k -> k >= 8 | None -> false)
            | [] -> false) lines in
      assert_bool "expected capped_climb to reach widening (pass >= 8)"
        reached_widening);
  "New_search fixture: order sort (order_security)" >::
    run_new_search_fixture "order_security";
  "New_search fixture: lattice sort (lattice_guard)" >::
    run_new_search_fixture "lattice_guard";
  "#388: new search checks the written pattern precondition" >::
    run_new_search_fixture "pattern_written_precondition";

  "New_search preserves #313 fractional-premise allowlist" >:: (fun () ->
      let frac_loop_src = {|
external let at_most_three_halves : ∀n[2 n ≤ 3]. Integer n → Bool = "fun _ -> true"
external let at_most_succ : ∀n, k[n ≤ k + 1]. Integer n → Integer k → Bool = "fun _ _ -> true"
let f b n =
  let rec loop k =
    if b then at_most_succ n k else loop k in
  if at_most_three_halves n then loop 0 else False
|} in
      let fl_sigs, fl_annot =
        infer_source_with ~search:InvarGenT.New_search ~check:true frac_loop_src in
      let fl_actual =
        Terms.pr_to_str Terms.pr_typscheme (List.assoc "f" fl_sigs) in
      assert_bool
        ("New_search fractional-premise loop should tighten past n <= 3/2, got: " ^ fl_actual)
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
        infer_source_with ~search:InvarGenT.New_search ~check:true written_frac_src in
      let wf_actual =
        Terms.pr_to_str Terms.pr_typscheme (List.assoc "check_half" wf_sigs) in
      assert_bool
        ("New_search written fractional premise should keep ∀x. Num x → Bool, got: " ^ wf_actual)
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
      let module Mock_sorts = struct let sorts = [] end in
      let b = Terms.fresh_typ_var () in
      let dummy_atom =
        Terms.Eqty (Terms.TVar b, Terms.ty_unit, Defs.dummy_loc) in
      let module Mock_host : Sort.HOST with type discard = int = struct
        type discard = int
        let no_discard = 0
        let is_empty_discard d = d = 0
        let cut _ _ _ = None
        let sort_discards _ _ = []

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
        let disjelim ~settings:_ _ ?previous_type:_ ~previous:_ ~bvs:_ ~param_bvs:_
            ~up_of_anchor:_ ~do_num:_ ~guess:_ ~initstep:_ ~residuum:_ _ =
          Ok (false, [], ([], []), [])
      end in
      let module S = Search.Make (Mock_sorts) (NumLogic) (Mock_host) in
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
        let module Mock_sorts = struct let sorts = [] end in
        let b = Terms.fresh_typ_var () in
        let dummy_atom =
          Terms.Eqty (Terms.TVar b, Terms.ty_unit, Defs.dummy_loc) in
        let module Mock_host : Sort.HOST with type discard = int = struct
          type discard = int
          let no_discard = 0
          let is_empty_discard d = d = 0
          let cut sort _ d =
            incr cut_calls;
            Some (sort, d + 1)
          let sort_discards _ _ = []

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
          let disjelim ~settings:_ _ ?previous_type:_ ~previous:_ ~bvs:_ ~param_bvs:_
              ~up_of_anchor:_ ~do_num:_ ~guess:_ ~initstep:_ ~residuum:_ _ =
            Ok (false, [], ([], []), [])
        end in
        let module S = Search.Make (Mock_sorts) (NumLogic) (Mock_host) in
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
      let quiet : Phase.events = {
        postcond_restarted = false;
        request_supplier = false;
        pure_finite_progress = false;
        prologue_finished = false;
      } in
      let p1 = match Phase.next settings p0 quiet with
        | Some p -> p
        | None -> assert_failure "pass 0 with budget=1 should advance to pass 1" in
      assert_equal ~printer:string_of_int 2 p1.entries;
      assert_equal ~printer:string_of_int 0 p1.rounds_left;
      let prolog_ev = { quiet with prologue_finished = true } in
      (* Unretried pass 1 (entries = 2) still advances to pass 2. *)
      assert_bool "unretried Nonrecursive_branches (entries=2) may advance"
        (Option.is_some (Phase.next settings p1 prolog_ev));
      (* After an initialization retry, pass 1 reaches entries = 4 with
         rounds_left = 0 and must NOT take the prologue exemption. *)
      let s3 = { Settings.default with budget = 3 } in
      let q0 = Phase.initial s3 in
      let q1 = Option.get (Phase.next s3 q0 quiet) in
      let q0_retry =
        Option.get (Phase.retry ~allow_finite_retry:false q0 ~after_failure:q1) in
      let q1_after_retry = Option.get (Phase.next s3 q0_retry quiet) in
      assert_equal ~printer:string_of_int 4 q1_after_retry.entries;
      assert_equal ~printer:string_of_int 0 q1_after_retry.rounds_left;
      assert_bool "over-budget retried Nonrecursive_branches (entries=4) must stop"
        (Option.is_none (Phase.next s3 q1_after_retry prolog_ev)));

  split_tie_tests "default Split" Invariants.For_tests.split_invariant;
  split_tie_tests "rewritten Split" split_rewritten_invariant;
  (* The native order and lattice sorts check every tied maximal universal,
     so the refusal no longer depends on which name comes first. *)
  split_tie_tests "installed Split" split_installed_invariant
    ~order_expected:(fun lower _ -> lower, lower)
    ~lattice_expected:(fun lower _ -> lower, lower);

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
      check_sorts "adapter" [Sort.Sort (module SearchAdapters.Lattice_sort)];
      check_sorts "installed" SearchAdapters.sorts;
      let s0 = { Settings.default with budget = 0 } in
      let p0 = Phase.initial s0 in
      assert_bool "retry at rounds_left=0 refused without allow_finite_retry"
        (Option.is_none (Phase.retry ~allow_finite_retry:false p0 ~after_failure:p0));
      assert_bool "retry at rounds_left=0 allowed with allow_finite_retry"
        (Option.is_some (Phase.retry ~allow_finite_retry:true p0 ~after_failure:p0)));

  "#339: liquid_simplex_step_4 stops at budget across pass 8 retry under New_search" >:: (fun () ->
      let src = input_file (TestFixtures.example_path "liquid_simplex_step_4" ^ ".gadt") in
      let saved_flags = Defs.save_solver_flags () in
      let starts_with prefix s =
        let n = String.length prefix in
        String.length s >= n && String.sub s 0 n = prefix in
      Fun.protect ~finally:(fun () -> Defs.restore_solver_flags saved_flags) (fun () ->
          Strategy.without ["affine_retry"; "joint_retry"] (fun () ->
              let check ~limit ~expect_retry ~expect_timeout_pass =
                let saved_to = !Invariants.timeout_count in
                let flag, trace =
                  Fun.protect
                    ~finally:(fun () -> Invariants.timeout_count := saved_to)
                    (fun () ->
                       Invariants.timeout_count := limit;
                       Trace.capture (fun () ->
                           let got_timeout =
                             try
                               ignore (infer_source_with ~search:InvarGenT.New_search
                                         ~check:false src);
                               false
                             with Terms.NoAnswer (_, "Answers do not converge", _, _) ->
                               true in
                           assert_bool
                             (Printf.sprintf
                                "New_search liquid_simplex_step_4 must stop with \
                                 Answers do not converge at limit=%d" limit)
                             got_timeout;
                           !Invariants.timeout_flag)) in
                let passes = List.filter (starts_with "TRACE pass ") trace in
                assert_bool "iteration timeout flag must be set" flag;
                assert_equal ~msg:"retry presence" ~printer:string_of_bool
                  expect_retry
                  (List.exists (starts_with "TRACE pass 8 retry ") passes);
                assert_bool
                  (Printf.sprintf "expected TRACE solve timeout pass=%d, got:\n%s"
                     expect_timeout_pass (String.concat "\n" trace))
                  (List.exists
                     (starts_with
                        (Printf.sprintf "TRACE solve timeout pass=%d "
                           expect_timeout_pass))
                     trace);
                assert_bool
                  (Printf.sprintf "expected at most %d passes, got %d"
                     (limit + 1) (List.length passes))
                  (List.length passes <= limit + 1) in
              check ~limit:9 ~expect_retry:false ~expect_timeout_pass:9;
              check ~limit:10 ~expect_retry:true ~expect_timeout_pass:8)));

  "Phase.resume matches old re-entry at pass+1 across converged passes, restarts, and supplier states" >:: (fun () ->
      let settings = Settings.default in
      let quiet : Phase.events = {
        postcond_restarted = false;
        request_supplier = false;
        pure_finite_progress = false;
        prologue_finished = false;
      } in
      let expected_resumed_facts ~next_pass =
        let m = {
          iter_no = next_pass;
          jump_at = settings.widen_after;
          initstep = false;
          fallback_postcond = false;
          supplier_pass = None;
        } in
        fst (model_step_facts ~disj_step:Invariants.disj_step
               ~sort_negatives_after:settings.sort_negatives_after m) in
      let p0 = Phase.initial settings in
      let p1 = Option.get (Phase.next settings p0 quiet) in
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
        if ph.Phase.rounds_left = 0 then
          assert_equal ~msg:"rounds_left=0 must return None" None (Phase.resume settings ph)
        else (
          let res = Option.get (Phase.resume settings ph) in
          assert_equal ~printer:string_of_int (ph.elapsed + 1) res.elapsed;
          assert_equal ~printer:string_of_int (ph.entries + 1) res.entries;
          assert_equal ~printer:string_of_int (ph.rounds_left - 1) res.rounds_left;
          assert_equal ~msg:(Printf.sprintf "resumed facts at pass %d" res.elapsed)
            (expected_resumed_facts ~next_pass:res.elapsed)
            (Phase.facts res);
          match Phase.next settings ph quiet with
          | None -> assert_failure "unexpected exhaustion before rounds_left=0"
          | Some ph' -> check_quiet ph') in
      let p2 = Option.get (Phase.next settings p1 quiet) in
      check_quiet p2;
      (* After a doubled restart window (restart at pass 8 sets jump_at=19),
         Phase.resume must reset the widening window back to widen_after (8). *)
      let rec advance_to target ph =
        if ph.Phase.elapsed = target then ph
        else advance_to target (Option.get (Phase.next settings ph quiet)) in
      let p8 = advance_to 8 p2 in
      let p9_restart = Option.get (Phase.next settings p8 { quiet with postcond_restarted = true }) in
      assert_invalid_resume "Restart_base" p9_restart;
      let p10_settling = Option.get (Phase.next settings p9_restart quiet) in
      assert_bool "pass 10 after restart is still Strengthening under doubled window"
        (not (Phase.facts p10_settling).widen);
      let p11_resumed = Option.get (Phase.resume settings p10_settling) in
      assert_equal ~printer:string_of_int 0 p11_resumed.rounds_left;
      assert_bool "Phase.resume resets doubled restart window back to Widening"
        (Phase.facts p11_resumed).widen;
      assert_equal ~msg:"resumed pass 11 matches old re-entry"
        (expected_resumed_facts ~next_pass:11) (Phase.facts p11_resumed);
      (* After supplier = Tried, Phase.resume resets supplier to Untried. *)
      let p9_sup = Option.get (Phase.next settings p8 { quiet with request_supplier = true }) in
      assert_bool "supplier Now at pass 9" (Phase.facts p9_sup).recover_caps;
      let p10_tried = Option.get (Phase.next settings p9_sup quiet) in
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
      let module Mock_sorts = struct let sorts = [] end in
      let module Mock_host : Sort.HOST with type discard = int = struct
        type discard = int
        let no_discard = 0
        let is_empty_discard d = d = 0
        let cut _ _ _ = None
        let sort_discards _ _ = []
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
        let disjelim ~settings:_ _ ?previous_type:_ ~previous:_ ~bvs:_ ~param_bvs:_
            ~up_of_anchor:_ ~do_num:_ ~guess:_ ~initstep:_ ~residuum:_ _ =
          Ok (false, [], ([], []), [])
      end in
      let module S = Search.Make (Mock_sorts) (NumLogic) (Mock_host) in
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
      assert_equal ~printer:string_of_int 2 next_phase.rounds_left;
      (* Resuming on the originating session via S.solve ~seed must reuse
         renamed_w without allocating a new witness. *)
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
      let module Mock_sorts = struct let sorts = [] end in
      let module Mock_host : Sort.HOST with type discard = int = struct
        type discard = int
        let no_discard = 0
        let is_empty_discard d = d = 0
        let cut sort _ d = if d < 1 then Some (sort, d + 1) else None
        let sort_discards _ _ = []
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
        let disjelim ~settings:_ _ ?previous_type:_ ~previous:_ ~bvs:_ ~param_bvs:_
            ~up_of_anchor:_ ~do_num:_ ~guess:_ ~initstep:_ ~residuum:_ _ =
          Ok (false, [], ([], []), [])
      end in
      let module S = Search.Make (Mock_sorts) (NumLogic) (Mock_host) in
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

  "TermHost.abd ~call_inputs agrees with Abduction.abd ~call_inputs on sample rejection" >:: (fun () ->
      let open Defs in
      let open Terms in
      let run_both ~with_sample =
        let make_inputs () =
          Terms.reset_state ();
          let ta = VNam (Type_sort, "ta") in
          let bvs = VarSet.singleton ta in
          let br = host_branch [] [Eqty (TVar ta, TCons (CNam "Int", []), dummy_loc)] in
          let sample =
            sep_formulas [Eqty (TVar ta, TCons (booltype, []), dummy_loc)] in
          let call_inputs = if with_sample then [sample] else [] in
          bvs, br, call_inputs in
        let bvs_old, br_old, ci_old = make_inputs () in
        let old_res =
          try
            let _, _, ans =
              Abduction.abd empty_q ~bvs:bvs_old ~xbvs:[] ~upward_of:empty_q.upward_of
                ~nonparam_vars:VarSet.empty ~iter_no:2 ~call_inputs:ci_old
                ~discard:Invariants.empty_dl
                [br_old.is_nonrec, [], br_old.prem, br_old.concl] [] in
            Ok ans
          with (NoAnswer _ | Contradiction _) as exn -> Error exn in
        let bvs_new, br_new, ci_new = make_inputs () in
        let new_res =
          match
            SearchAdapters.Host.abd ~settings:Settings.default ~sort_negatives:true
              ~call_inputs:ci_new empty_q (host_call ~bvs:bvs_new ~has_guards:false)
              ~discard:SearchAdapters.Host.no_discard [br_new] []
          with
          | Ok ((_, _, ans), _) -> Ok ans
          | Error (exn, _) -> Error exn in
        old_res, new_res in
      let old_plain, new_plain = run_both ~with_sample:false in
      (match old_plain, new_plain with
       | Ok a1, Ok a2 -> assert_equal ~msg:"without sample both accept same answer" a1 a2
       | _ -> assert_failure "expected both searches to accept without conflicting sample");
      let old_sampled, new_sampled = run_both ~with_sample:true in
      match old_sampled, new_sampled with
      | Error (NoAnswer (Type_sort, _, _, _)), Error (NoAnswer (Type_sort, _, _, _)) -> ()
      | _ ->
        assert_failure "expected conflicting call_inputs sample to reject candidate in both hosts");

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
      Strategy.without [] (fun () ->
          let hit = route_call_inputs type_bt
              ~on_replay:(fun _ -> true) ~on_passthrough:(fun _ -> false) in
          assert_bool "Backtrack Type_sort must route to call_inputs" hit;
          assert_bool "route_call_inputs checks is_enabled without marking reached"
            (not (List.memq Strategy.call_inputs (Strategy.reached ()))));
      Strategy.without ["call_inputs"] (fun () ->
          let hit = route_call_inputs type_bt
              ~on_replay:(fun _ -> true) ~on_passthrough:(fun _ -> false) in
          assert_bool "disabled call_inputs must pass through" (not hit));
      (* Raised (Abort) Type_sort failure and non-Type_sort failures must NOT
         consult Strategy.call_inputs. *)
      Strategy.without [] (fun () ->
          let hit_abort = route_call_inputs type_abort
              ~on_replay:(fun _ -> true) ~on_passthrough:(fun _ -> false) in
          let hit_num = route_call_inputs num_bt
              ~on_replay:(fun _ -> true) ~on_passthrough:(fun _ -> false) in
          assert_bool "Abort Type_sort must not route to call_inputs" (not hit_abort);
          assert_bool "Backtrack Num_sort must not route to call_inputs" (not hit_num);
          assert_bool "call_inputs must stay unreached"
            (not (List.memq Strategy.call_inputs (Strategy.reached ()))));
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
      let module Flag_sorts = struct let sorts = [] end in
      let module Flag_host : Sort.HOST with type discard = unit = struct
        type discard = unit
        let no_discard = ()
        let is_empty_discard () = true
        let cut _ _ _ = None
        let sort_discards _ _ = []
        let abd ~settings:_ ~sort_negatives:_ ~call_inputs:_ _ _ ~discard:_ _ _ =
          Ok ((VarSet.empty, VarMap.empty, ([], [])),
              { empty_solver_flags with order_timeout = true })
        let disjelim ~settings:_ _ ?previous_type:_ ~previous:_ ~bvs:_ ~param_bvs:_
            ~up_of_anchor:_ ~do_num:_ ~guess:_ ~initstep:_ ~residuum:_ _ =
          Ok (false, [], ([], []), [])
      end in
      let module SF = Search.Make (Flag_sorts) (NumLogic) (Flag_host) in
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
      (* keeping: catches Failure "int_of_big_int" and ordinary failures while
         keeping retry's last_round; surfaces limit after reachable assert. *)
      round := 2;
      (match keeping ~orig:type_bt (fun () -> round := 6; failwith "int_of_big_int") with
       | Search_impl.Backtrack (f, _) ->
         assert_equal "type err"
           (match f.exn with NoAnswer (_, m, _, _) -> m | _ -> "");
         assert_equal ~msg:"keeping retains retry round after int_of_big_int"
           ~printer:string_of_int 6 !round
       | _ -> assert_failure "expected orig after int_of_big_int");
      (match keeping ~orig:reach_orig (fun () ->
           Search_impl.Abort (Problem.not_converging ~flags:empty_solver_flags dummy_loc, d)) with
       | Search_impl.Abort (f, _) -> assert_bool "limit after reachable assert surfaces" f.limit
       | _ -> assert_failure "expected limit to surface through keeping"));

  "replay budget exhaustion and settings observers under New_search" >:: (fun () ->
      (* export_precondition must not run when initial convergence uses the full
         budget (budget = 2 -> converges at pass 2 with rounds_left = 0). *)
      let min_src = input_file (TestFixtures.example_path "exported_min_precondition" ^ ".gadt") in
      let begins = ref 0 and ends = ref 0 in
      let make_settings budget = {
        (SearchAdapters.settings_of_globals ()) with
        budget;
        on_solve_begin = (fun () -> incr begins);
        on_solve_end = (fun _ _ -> incr ends);
      } in
      let saved_flags = Defs.save_solver_flags () in
      Fun.protect ~finally:(fun () -> Defs.restore_solver_flags saved_flags) (fun () ->
          Strategy.without [] (fun () ->
              let rejected_hidden =
                try
                  ignore (infer_source_with ~search:InvarGenT.New_search
                            ~settings:(make_settings 2) ~check:false min_src);
                  false
                with Terms.Contradiction (Defs.Num_sort, msg, _, _) ->
                  msg = Invariants.hidden_extremum_msg in
              assert_bool "budget=2 leaves rounds_left=0 so export_precondition cannot run"
                rejected_hidden;
              assert_bool "export_precondition stays unreached when budget is exhausted"
                (not (List.memq Strategy.export_precondition (Strategy.reached ()))));
          (* With default budget, export_precondition succeeds and calls the
             custom settings' begin/end observers once per definition solve. *)
          begins := 0; ends := 0;
          ignore (infer_source_with ~search:InvarGenT.New_search
                    ~settings:(make_settings 11) ~check:true min_src);
          assert_bool "on_solve_begin must be called at least once" (!begins >= 1);
          assert_equal ~msg:"every solve begin pairs with exactly one solve end"
            ~printer:string_of_int !begins !ends;
          (* call_inputs with tight budget: producers converge at pass 2 with
             rounds_left = 0, so resuming all branches hits Answers do not converge. *)
          let obs_src = input_file (TestFixtures.example_path "observed_tag" ^ ".gadt") in
          let timed_out =
            try
              ignore (infer_source_with ~search:InvarGenT.New_search
                        ~settings:(make_settings 2) ~check:false obs_src);
              false
            with Terms.NoAnswer (_, "Answers do not converge", _, _) -> true in
          assert_bool "call_inputs must stop with Answers do not converge when producers spend budget"
            timed_out;
          assert_bool "iter_timeout flag must be set on producer budget exhaustion"
            !Invariants.timeout_flag));

  "settlement failures: raising check adapter and raising arm callback" >:: (fun () ->
      let open Defs in
      let open Terms in
      let module Mock_sorts = struct let sorts = [] end in
      let module Mock_host : Sort.HOST with type discard = unit = struct
        type discard = unit
        let no_discard = ()
        let is_empty_discard () = true
        let cut _ _ _ = None
        let sort_discards _ _ = []
        let abd ~settings:_ ~sort_negatives:_ ~call_inputs:_ _ _ ~discard:_ _ _ =
          Ok ((VarSet.empty, VarMap.empty, ([], [])), empty_solver_flags)
        let disjelim ~settings:_ _ ?previous_type:_ ~previous:_ ~bvs:_ ~param_bvs:_
            ~up_of_anchor:_ ~do_num:_ ~guess:_ ~initstep:_ ~residuum:_ _ =
          Ok (false, [], ([], []), [])
      end in
      let module S = Search.Make (Mock_sorts) (NumLogic) (Mock_host) in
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
      let saved_pass = !Invariants.last_solve_pass in
      Fun.protect ~finally:(fun () ->
          Defs.restore_solver_flags saved_flags;
          Invariants.last_solve_pass := saved_pass) (fun () ->
          end_events := [];
          Defs.restore_solver_flags { empty_solver_flags with iter_timeout = true };
          Invariants.last_solve_pass := 99;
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
            ~printer:string_of_int 2 !Invariants.last_solve_pass;
          assert_equal ~msg:"SearchReplays.solve must emit failed-after-convergence once"
            [("failed-after-convergence", 2)] !end_events;
          (* 4. Unexpected exception from on_unreachable_arm in SearchReplays.solve
                must update last_solve_pass and emit failed-after-convergence once. *)
          end_events := [];
          Invariants.last_solve_pass := 99;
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
            ~printer:string_of_int 2 !Invariants.last_solve_pass;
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
                  (status, r, Defs.save_solver_flags (), !Invariants.last_solve_pass)
                  :: !observed_in_end;
                failwith "observer boom");
          } in
          Defs.restore_solver_flags { empty_solver_flags with iter_timeout = true };
          Invariants.last_solve_pass := 99;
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
            ~printer:string_of_int 2 !Invariants.last_solve_pass;
          (* 6. A raising success observer on a converged solve must run once
                and leave round 2 and cleared flags visible after it raises. *)
          observed_in_end := [];
          Defs.restore_solver_flags { empty_solver_flags with iter_timeout = true };
          Invariants.last_solve_pass := 99;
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
            ~printer:string_of_int 2 !Invariants.last_solve_pass));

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
                (NoAnswer (Num_sort, "numerical abduction failed", None, dummy_loc))));
      assert_bool "numerical abduction failed with num_timeout is a limit"
        (SearchChecks.is_solver_limit { empty_solver_flags with num_timeout = true }
           (NoAnswer (Num_sort, "numerical abduction failed", None, dummy_loc)));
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
      let module Checks = SearchChecks.Make (SearchAdapters.Sort_list) in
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
      (* 1. #180 decoupled arms match Invariants.check_hidden_extrema_clauses. *)
      let brs_ok = [outer_row; first_arm "n1<=5"; unrelated_arm] in
      let native_res =
        Checks.check_hidden_extrema_clauses q_decouple
          ~owners:[1, b, []] ~brs:brs_ok sol_map residual in
      let legacy_res =
        Invariants.check_hidden_extrema_clauses q_decouple
          ~owners:[1, b, []] ~brs:brs_ok [1, ([], [])] residual in
      (match native_res, legacy_res with
       | Some nr, Some lr ->
         let st_n = NumLogic.satisfiable_exn nr
         and st_l = NumLogic.satisfiable_exn lr in
         assert_bool "native replacement implies legacy replacement"
           (NumLogic.implies_cnj st_n lr);
         assert_bool "legacy replacement implies native replacement"
           (NumLogic.implies_cnj st_l nr)
       | _ -> assert_failure "expected matching replacement from native and legacy checks");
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
        let program =
          Infer.normalize_program (InvarGenT.parse (Lexing.from_string source)) in
        let solver =
          InvarGenT.solve_checked_with ~search:InvarGenT.New_search
            ~settings:explicit_settings [] in
        InvarGenT.infer ~check:false ~solver program in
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

    "#349 PR2: ReplayHelpers differential parity against Invariants" >:: (fun () ->
      let open Defs in
      let open Terms in
      let parse s = Parser.formula Lexer.token (Lexing.from_string s) in
      (* 1. opens_result_at_caller *)
      let is_rec_exchi i = i = 2 in
      let prem_caller = [PredVarB (2, TVar (VNam (Type_sort, "a")),
                                   TVar (VNam (Type_sort, "b")), dummy_loc)] in
      let prem_inner = PredVarU (1, TVar (VNam (Type_sort, "x")), dummy_loc) :: prem_caller in
      let prem_plain = parse "0 <= n" in
      List.iter (fun prem ->
          assert_equal
            (Invariants.opens_result_at_caller ~is_rec_exchi prem)
            (ReplayHelpers.opens_result_at_caller ~is_rec_exchi prem))
        [prem_caller; prem_inner; prem_plain];
      assert_equal true (ReplayHelpers.opens_result_at_caller ~is_rec_exchi prem_caller);
      assert_equal false (ReplayHelpers.opens_result_at_caller ~is_rec_exchi prem_inner);
      (* 2. forced_call_guard *)
      let n = VNam (Int_sort, "n") in
      let q_fcg = { empty_q with uni_v = (fun v -> v = n) } in
      let fcg_brs = [[], parse "0 <= n"; parse "1 <= n", parse "m = n"] in
      let native_fcg = ReplayHelpers.forced_call_guard q_fcg fcg_brs
      and legacy_fcg = Invariants.forced_call_guard q_fcg fcg_brs in
      List.iter (fun g ->
          assert_equal ~printer:string_of_bool (legacy_fcg g) (native_fcg g))
        [[]; parse "0 <= n"; parse "1 <= n"; parse "1 <= n ∧ m <= 0"; parse "n <= -1"];
      (* 3. call_input_samples: run each side in its own Terms.preserving_fresh_ids
            scope and compare both ordered samples and the next fresh ID. *)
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
      let tuple_brs = List.map (fun (br : Problem.raw_branch) ->
          br.is_nonrec, br.prem, br.concl) raw_brs in
      let native_samples, native_next_id =
        Terms.preserving_fresh_ids (fun () ->
            let q, _ = Quantifier.create empty_q in
            let s = ReplayHelpers.call_input_samples q raw_brs [site_br1; site_br2] in
            s, Terms.fresh_typ_var ()) in
      let legacy_samples, legacy_next_id =
        Terms.preserving_fresh_ids (fun () ->
            let s = Invariants.For_tests.call_input_samples empty_q ~chiKs:[]
                tuple_brs [List.nth tuple_brs 1; List.nth tuple_brs 2] in
            s, Terms.fresh_typ_var ()) in
      assert_equal ~msg:"expected two distinct call_input_samples"
        ~printer:string_of_int 2 (List.length native_samples);
      assert_bool "ordered samples are order-sensitive (reversing changes list)"
        (native_samples <> List.rev native_samples);
      assert_equal ~msg:"call_input_samples must match Invariants exactly"
        legacy_samples native_samples;
      assert_equal ~msg:"call_input_samples must advance fresh variable IDs identically"
        legacy_next_id native_next_id;
      (* 4. strengthen_guarded_callers preserves is_nonrec and matches Invariants *)
      let guarded_caller : Problem.raw_branch = {
        is_nonrec = false;
        prem = parse "0 <= n";
        concl = [PredVarU (1, TVar g_var, dummy_loc)];
      } in
      let unguarded_brs = [def_br; site_br1] in
      assert_equal None
        (ReplayHelpers.strengthen_guarded_callers ~is_chiK:(fun _ -> false) unguarded_brs);
      let mixed_brs = [def_br; guarded_caller] in
      let native_str =
        ReplayHelpers.strengthen_guarded_callers ~is_chiK:(fun _ -> false) mixed_brs
      and legacy_str =
        Invariants.strengthen_guarded_callers ~is_chiK:(fun _ -> false)
          (List.map (fun (br : Problem.raw_branch) -> br.is_nonrec, br.prem, br.concl) mixed_brs) in
      (match native_str, legacy_str with
       | Some ns, Some ls ->
         let ns_tuples = List.map (fun (br : Problem.raw_branch) ->
             br.is_nonrec, br.prem, br.concl) ns in
         assert_equal ls ns_tuples;
         assert_equal false (List.nth ns 1).is_nonrec;
         assert_equal [] (List.nth ns 1).prem
       | _ -> assert_failure "expected Some strengthened branches from both implementations"));

  "#432 guard: GuardAbd proof boundaries, shared witnesses, and integer soundness" >:: (fun () ->
      let open Defs in
      let open Terms in
      let open Infer in
      let module GA = GuardAbd.Make (SearchAdapters.Sort_list) in
      let env = SearchAdapters.num_env () in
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
       | GuardAbd.Undecided _ -> ()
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
       | GuardAbd.Checks | GuardAbd.Undecided _ -> ());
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
       | GuardAbd.Checks | GuardAbd.Undecided _ -> ());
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
       | GuardAbd.Undecided _ -> ()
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
       | GuardAbd.Undecided _ -> ()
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
       | GuardAbd.Undecided _ -> ()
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
       | GuardAbd.Undecided _ -> ()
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
       | GuardAbd.Undecided _ -> ()
       | GuardAbd.Checks ->
         assert_failure "ArmCheck with incomplete conditional operand must not certify Checks"
       | GuardAbd.Fails _ ->
         assert_failure "ArmCheck with incomplete conditional operand should report Undecided"));
]
