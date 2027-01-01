(** Driver-level replays ([call_inputs], [guardless_callers],
    [export_precondition], [integer_parameters], [linked_packages], and the
    [-keep_assert_false] earlier-guard-schedule retry) over the rewritten search loop (#349, #963).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Defs
open Terms
open Invargent_search

let trace_solve_retry = Trace.solve_retry ~active_work:GuardBudget.active_guard_work

module Search_impl = Search.Make (SearchWiring.Native_sorts) (SearchWiring.Host)
module Guard_abd_impl = GuardAbd.Make (SearchWiring.Native_sorts)

let prepare_guard_problem (inp : Infer.guard_branch_input) =
    try
      let q, prefix, cn = Infer.prenexize_with_prefix inp.gb_cn in
      let branches, arms = Infer.normalize_guard_cnstrnt q cn in
      Ok {
        GuardAbd.q;
        prefix;
        branches;
        arms;
        nodeadcode = !Defs.nodeadcode || !Defs.force_nodeadcode;
        has_unresolved_local_pred = inp.gb_has_unresolved_local_pred;
        notex_violation = None;
      }
    with
    | Contradiction (_, msg, _, _) -> Error msg
    | Report_toplevel (msg, _) -> Error msg

  let map_check_verdict = function
    | GuardAbd.Checks -> Infer.Guard_checks
    | GuardAbd.Fails msg -> Infer.Guard_fails msg
    | GuardAbd.Undecided msg -> Infer.Guard_check_undecided msg
    | GuardAbd.No_shared_index -> Infer.Guard_check_undecided GuardAbd.no_shared_index

  let guard_solver : Infer.guard_solver =
    let gs_abduce ~guard_vars ~entry_prem ?else_input then_input =
      match prepare_guard_problem then_input with
      | Error msg -> Infer.Guard_abduce_failed msg
      | Ok then_prob ->
        let else_prob = match else_input with
          | None -> None
          | Some ei ->
            (match prepare_guard_problem ei with
             | Ok p -> Some p
             | Error _ -> None) in
        let env = SearchWiring.num_env () in
        match Guard_abd_impl.abduce ~env ~guard_vars ~entry_prem ?else_prob then_prob with
        | GuardAbd.Abduced cs -> Infer.Guard_abduced cs
        | GuardAbd.No_guard_needed -> Infer.Guard_no_guard_needed
        | GuardAbd.Failed msg -> Infer.Guard_abduce_failed msg
        | GuardAbd.Undecided_abd msg -> Infer.Guard_abduce_undecided msg in
    let gs_check_else_negation ~comparisons else_input =
      match prepare_guard_problem else_input with
      | Error msg -> Infer.Guard_fails (Some msg)
      | Ok else_prob ->
        let env = SearchWiring.num_env () in
        map_check_verdict (Guard_abd_impl.check_else_negation ~env ~comparisons else_prob) in
    let check_branch branch_input =
      match prepare_guard_problem branch_input with
      | Error msg -> GuardAbd.Fails (Some msg)
      | Ok prob ->
        let env = SearchWiring.num_env () in
        Guard_abd_impl.check_branches ~env ~extra_guard:[] prob in
    let gs_check_branch branch_input = map_check_verdict (check_branch branch_input) in
    let gs_one_index branch_input = match check_branch branch_input with
      | GuardAbd.Checks -> Infer.One_index
      | GuardAbd.Fails _ -> Infer.No_index
      | GuardAbd.No_shared_index -> Infer.Index_not_found
      | GuardAbd.Undecided _ -> Infer.Index_undecided in
    (* The copy of a loop's body only has to agree with the original on the
       result, so the clauses that show an arm unreachable play no part. *)
    let gs_check_instances branch_input =
      match prepare_guard_problem branch_input with
      | Error msg -> Infer.Guard_fails (Some msg)
      | Ok prob ->
        let positive (_, concl) =
          not (List.exists (function CFalse _ -> true | _ -> false) concl) in
        match List.filter positive prob.branches with
        | [] -> Infer.Guard_check_undecided "no clause gives the result a type"
        | branches ->
          let env = SearchWiring.num_env () in
          map_check_verdict (Guard_abd_impl.check_branches ~env ~extra_guard:[]
                               { prob with GuardAbd.branches; arms = [] }) in
    { Infer.gs_abduce; gs_check_else_negation; gs_check_branch; gs_one_index;
      gs_check_instances }

  let preserving_reachable_assert ~get_round ~set_round ~is_limit orig retry =
    match orig with
    | Search_impl.Backtrack (orig_f, orig_d)
      when Problem.is_reachable_assert orig_f.exn ->
      let saved_round = get_round () in
      let keep_original () =
        set_round saved_round;
        Search_impl.Backtrack (orig_f, orig_d) in
      (try
         match retry () with
         | Search_impl.Run_ok conv ->
           Search_impl.Run_ok (Search_impl.merge_num_abd_flags orig_f.flags conv)
         | (Search_impl.Backtrack (rf, _) | Search_impl.Abort (rf, _)) as res
           when rf.limit -> res
         | Search_impl.Backtrack _ | Search_impl.Abort _ -> keep_original ()
       with
       | (NoAnswer _ | Contradiction _) as exn when is_limit exn -> raise exn
       | NoAnswer _ | Contradiction _ | NumDefs.Coefficient_overflow _ -> keep_original ())
    | _ -> retry ()

  let keeping ~orig retry =
    let orig_reachable = match orig with
      | Search_impl.Backtrack (f, _) | Search_impl.Abort (f, _) ->
        Problem.is_reachable_assert f.exn
      | Search_impl.Run_ok _ -> false in
    try
      match retry () with
      | Search_impl.Run_ok _ as answer -> answer
      | (Search_impl.Backtrack (rf, _) | Search_impl.Abort (rf, _)) as res
        when orig_reachable && rf.limit -> res
      | Search_impl.Backtrack _ | Search_impl.Abort _ -> orig
    with
    | (NoAnswer _ | Contradiction _) as exn ->
      if orig_reachable
         && SearchChecks.is_solver_limit Defs.empty_solver_flags exn
      then raise exn
      else orig
    | NumDefs.Coefficient_overflow _ -> orig

  (* Only a returned [Type_sort] failure enters [call_inputs]; raised failures
     ([Abort]) and non-type failures pass through. Checks [Strategy.is_enabled]
     here and marks reach with [Strategy.mark] only when a proposal actually runs
     (#472). *)
  let route_call_inputs outcome ~on_replay ~on_passthrough =
    match outcome with
    | Search_impl.Backtrack (orig_f, _)
      when orig_f.sort = Type_sort && Strategy.is_enabled Strategy.call_inputs ->
      on_replay orig_f
    | other -> on_passthrough other

  type attempt_outcome =
    | Attempt_ok of Search_impl.converged * Search_impl.checked
    | Attempt_failed of {
        failure : Problem.failure;
        round : int;
        has_negatives : bool;
        misses_parameters : bool;
        after_conv : Search_impl.converged option;
      }

  (* Bound on runs inside [solve]:
     - [call_inputs]: at most two runs per proposal (producers + resumed full),
       at most one initial proposal plus one per strictly shrinking deferred set;
     - [guardless_callers]: at most one strengthened rerun of [search];
     - [export_precondition]: each [Phase.resume] spends a round and
       preserves the least atom count. Only a new minimum can refill the
       budget during the replay;
     - [integer_parameters], in the second attempt at an item: each proposal
       leaves fewer rational indices, and each [Phase.resume] spends a round;
     - [earlier_guard_schedule]: at most one fresh attempt with the undelayed
       negative-guard schedule after a reachable-assertion refusal;
     - [plain_arms]: at most one fresh attempt, when the first one tried
       parameters for the indices of arms;
     - [linked_packages]: at most one fresh attempt, when a pass missed the
       parameters of a package that an arm opens. *)
  let solve_internal ~(settings : Settings.t) ~earlier_guard_settings
      ?plain_arms_settings ?linked_packages_settings
      ?(check_only = []) ?(arms = []) ?on_unreachable_arm
      ?written ?rigid_params ?rigid_inhabs ~uses_pos_assertions
      q_ops new_ex_types exty_res_chi brs =
    SearchConfig.with_assertion_settings ~uses_pos_assertions (fun () ->
        let is_limit exn =
          SearchChecks.is_solver_limit Defs.empty_solver_flags exn in
        let publish_before_end flags_opt r =
          Option.iter Defs.restore_solver_flags flags_opt;
          SearchConfig.last_solve_pass := r in
        let last_session_round = ref (-1) in
        let in_settle = ref false in
        let tried_parameters = ref (fun () -> false) in
        let not_resumed = ref false in

        (* The passes of an attempt move variables between the blocks of the
           prefix, so the next attempt has to put them back (#1471). *)
        let restart = q_ops.checkpoint () in

        let run_attempt attempt_settings =
          in_settle := false;
          not_resumed := false;
          restart ();
          let session =
            Search_impl.prepare ~settings:attempt_settings ~check_only ~arms
              ?on_unreachable_arm ?written ?rigid_params ?rigid_inhabs
              q_ops new_ex_types exty_res_chi brs in
          tried_parameters := (fun () -> Search_impl.tried_parameters session);
          let q = Search_impl.quantifier session in
          let is_rec_exchi = Search_impl.is_rec_exchi session in
          let get_round () = Search_impl.last_round session in
          let set_round r = Search_impl.set_last_round session r in

          let search branches =
            let initial = Search_impl.run session ~branches () in
            route_call_inputs initial
              ~on_passthrough:Fun.id
              ~on_replay:(fun _orig_f ->
                  let err = initial in
                  preserving_reachable_assert ~get_round ~set_round ~is_limit err (fun () ->
                      let is_caller (br : Problem.raw_branch) =
                        ReplayHelpers.opens_result_at_caller ~is_rec_exchi br.prem in
                      let callers, producers = List.partition is_caller branches in
                      let propose samples =
                        Strategy.mark Strategy.call_inputs;
                        trace_solve_retry "call_inputs";
                        if callers = [] then
                          (* No external result opening: fresh unseeded run on all
                             branches with [samples], outside producer [keeping]. *)
                          Search_impl.run session ~branches ~call_inputs:samples (), None
                        else
                          match keeping ~orig:err (fun () ->
                              Search_impl.run session ~branches:producers
                                ~call_inputs:samples ()) with
                          | (Search_impl.Backtrack _ | Search_impl.Abort _) as res ->
                            res, None
                          | Search_impl.Run_ok prod_conv ->
                            match Search_impl.resume_seed prod_conv with
                            | None ->
                              let loc = formula_loc
                                  (Aux.concat_map (fun (br : Problem.raw_branch) -> br.prem)
                                     callers) in
                              let f = Problem.not_converging
                                  ~flags:(Search_impl.converged_flags prod_conv) loc in
                              let d : Search_impl.descent = {
                                d_phase = Search_impl.converged_phase prod_conv;
                                d_seen_finite_states = Sorts.empty_finite_history;
                              } in
                              Search_impl.Abort (f, d), None
                            | Some seed ->
                              Search_impl.resume seed ~branches ~call_inputs:[] (),
                              Some (Search_impl.converged_solution prod_conv) in
                      let previous = if callers = [] then err, None else propose [] in
                      match previous with
                      | Search_impl.Backtrack (f, _), _ when f.sort = Type_sort ->
                        let sites = List.filter (fun (br : Problem.raw_branch) ->
                            List.exists (function
                                | PredVarU (i, TVar _, _) -> not (q.is_chiK i)
                                | _ -> false) br.concl) branches in
                        let required = ReplayHelpers.forced_call_guard q.op
                            (List.map (fun (br : Problem.raw_branch) ->
                                 br.prem, br.concl) branches) in
                        let known, deferred =
                          List.partition (fun (br : Problem.raw_branch) ->
                              required br.prem) sites in
                        let samples =
                          ReplayHelpers.call_input_samples q branches known in
                        let rec retry samples deferred = function
                          | (Search_impl.Backtrack (rf, _) as failure),
                            Some (sol : Problem.solution)
                            when rf.sort = Type_sort && deferred <> [] ->
                            let expand (br : Problem.raw_branch) =
                              if is_caller br
                              then Quantifier.sb_formula_pred q false sol.rol sol.sol br.prem
                              else br.prem in
                            let context = Aux.map_some (fun (br : Problem.raw_branch) ->
                                if List.exists (function PredVarU _ -> true | _ -> false) br.prem
                                then None
                                else Some (expand br, br.concl @ Aux.concat_map (function
                                    | PredVarU _ as pred ->
                                      Quantifier.sb_atom_pred q true sol.rol sol.sol pred
                                    | _ -> []) br.concl)) branches in
                            let reachable = ReplayHelpers.forced_call_guard q.op context in
                            let new_sites, rest =
                              List.partition (fun br -> reachable (expand br)) deferred in
                            (match ReplayHelpers.call_input_samples q branches new_sites with
                             | [] -> failure
                             | extra ->
                               let samples = samples @ extra in
                               retry samples rest (propose samples))
                          | result, _ -> result in
                        retry samples (List.filter is_caller deferred)
                          (if samples = [] then previous else propose samples)
                      | result, _ -> result)) in

          let search_with_guardless () =
            match search (Search_impl.branches session) with
            | Search_impl.Backtrack (orig_f, _) as err
              when orig_f.sort = Type_sort
                   && not !Defs.force_nodeadcode
                   && Strategy.is_enabled Strategy.guardless_callers ->
              preserving_reachable_assert ~get_round ~set_round ~is_limit err (fun () ->
                  match
                    ReplayHelpers.strengthen_guarded_callers ~is_chiK:q.is_chiK
                      (Search_impl.branches session)
                  with
                  | None -> err
                  | Some strengthened ->
                    Strategy.mark Strategy.guardless_callers;
                    trace_solve_retry "guardless_callers";
                    keeping ~orig:err (fun () -> search strengthened))
            | result -> result in

          let fail_export (e : SearchChecks.export) : Problem.failure = {
            sort = Num_sort;
            exn = e.refusal;
            flags = Defs.empty_solver_flags;
            limit = false;
          } in

          let allow_export () = Strategy.is_enabled Strategy.export_precondition in

          let rec settle (conv : Search_impl.converged) :
              (Search_impl.checked, Problem.failure) result =
            let can_export =
              check_only = [] && Option.is_some (Search_impl.resume_seed conv) in
            match Search_impl.check ~allow_export ~can_export conv with
            | Ok checked -> Ok (integer_parameters conv checked)
            | Error (Search_impl.Refused f) -> Error f
            | Error (Search_impl.Proposed (e, conv)) ->
              if not (Strategy.on Strategy.export_precondition) then
                Error (fail_export e)
              else
                let keeps_guard solution =
                  Search_impl.owner_implies session ~owner:e.owner ~solution
                    (NumLogic.formula_of_sort e.instantiated) in
                try
                  let conv' =
                    Search_impl.add_owner_guard ~owner:e.owner
                      ~guard:(NumLogic.num_to_formula e.guard) conv in
                  if not (keeps_guard (Search_impl.converged_solution conv')) then
                    Error (fail_export e)
                  else
                    match
                      Search_impl.resume_seed ~flags:Defs.empty_solver_flags conv'
                    with
                    | None -> Error (fail_export e)
                    | Some seed ->
                      trace_solve_retry "export_precondition";
                      match Search_impl.resume seed () with
                      | Search_impl.Backtrack _ | Search_impl.Abort _ ->
                        Error (fail_export e)
                      | Search_impl.Run_ok replay ->
                        match settle replay with
                        | Error _ -> Error (fail_export e)
                        | Ok checked ->
                          if keeps_guard (Search_impl.solution checked) then Ok checked
                          else Error (fail_export e)
                with
                | NoAnswer _ | Contradiction _ -> Error (fail_export e)
                | NumDefs.Coefficient_overflow _ -> Error (fail_export e)

          (* The answer can state a rational index where a constructor needs an
             integer (#1394). Whether that is wrong is the checker's question,
             so the first attempt only notes that there is an index to change. *)
          and integer_parameters conv checked =
            let integers () =
              GuardBudget.without_guard_search_budget (fun () ->
                  Search_impl.integer_indices conv) in
            match !Proposer.index_reading with
            | _ when check_only <> [] -> checked
            | NumDefs.Ordinary -> checked
            | NumDefs.Observe seen ->
              if !seen <> NumDefs.Possible && not (VarSet.is_empty (integers ()))
              then seen := NumDefs.Possible;
              checked
            | NumDefs.Recover ->
              let integers = integers () in
              if VarSet.is_empty integers then checked else
                let saved_round = get_round () in
                let keep () =
                  not_resumed := true;
                  set_round saved_round;
                  checked in
                match Search_impl.resume_seed (Search_impl.with_integers integers conv) with
                | None -> keep ()
                | Some seed ->
                  trace_solve_retry "integer_parameters";
                  match
                    match Search_impl.resume seed () with
                    | Search_impl.Run_ok replay -> Result.to_option (settle replay)
                    | Search_impl.Backtrack _ | Search_impl.Abort _ -> None
                  with
                  | Some checked -> checked
                  | None -> keep ()
                  | exception (NoAnswer _ | Contradiction _ | NumDefs.Projection_limit _
                              | NumDefs.Guard_search_limit _
                              | NumDefs.Coefficient_overflow _) -> keep () in

          let has_negatives = Search_impl.has_search_negatives session in
          try
            match search_with_guardless () with
            | Search_impl.Backtrack (f, _) | Search_impl.Abort (f, _) ->
              let r = get_round () in
              last_session_round := r;
              Attempt_failed { failure = f; round = r; has_negatives;
                               misses_parameters = Search_impl.misses_parameters session;
                               after_conv = None }
            | Search_impl.Run_ok conv ->
              in_settle := true;
              match settle conv with
              | Ok checked ->
                let r = get_round () in
                last_session_round := r;
                Attempt_ok (conv, checked)
              | Error f ->
                let r = get_round () in
                last_session_round := r;
                Attempt_failed { failure = f; round = r; has_negatives;
                                 misses_parameters = Search_impl.misses_parameters session;
                                 after_conv = Some conv }
          with exn ->
            let bt = Printexc.get_raw_backtrace () in
            last_session_round := get_round ();
            Printexc.raise_with_backtrace exn bt in

        (* A retry that hit a limit replaces a reachable assertion, since a
           larger budget could show that the assertion is unreachable. *)
        let retry_attempt name retry_settings orig (orig_f : Problem.failure) =
          trace_solve_retry name;
          let saved_round = !last_session_round in
          let keep_original () = last_session_round := saved_round; orig in
          let reachable = Problem.is_reachable_assert orig_f.exn in
          try
            match run_attempt retry_settings with
            | Attempt_ok _ as ok -> ok
            | Attempt_failed { failure = rf; _ } as lim when reachable && rf.limit -> lim
            | Attempt_failed _ -> keep_original ()
          with
          | (NoAnswer _ | Contradiction _) as exn when reachable && is_limit exn -> raise exn
          | NoAnswer _ | Contradiction _ | NumDefs.Coefficient_overflow _ -> keep_original () in

        (* The rounds that go into parameters for the indices of arms can leave
           too few for the rest of the search. The plain attempt then finds
           what it would find without them (#1520). *)
        let first_attempt () =
          match plain_arms_settings with
          | None -> run_attempt settings
          | Some plain ->
            let retry () =
              trace_solve_retry "plain_arms";
              run_attempt plain in
            match run_attempt settings with
            | Attempt_failed _ when !tried_parameters () -> retry ()
            | Attempt_ok _ when !not_resumed && !tried_parameters () -> retry ()
            | outcome -> outcome
            | exception (NoAnswer _ | Contradiction _ | NumDefs.Coefficient_overflow _)
              when !tried_parameters () -> retry () in

        let retry_earlier_guard_schedule orig =
          match orig, earlier_guard_settings with
          | Attempt_failed { failure; has_negatives; _ }, Some retry_settings
            when has_negatives && Problem.is_reachable_assert failure.exn ->
            retry_attempt "earlier_guard_schedule" retry_settings orig failure
          | _ -> orig in

        (* What an arm knows of the packages that it opens can change an answer,
           so the search uses it only when it finds none without it (#1355).
           Without it the answers often do not converge, so the retry follows
           an [Abort] too. It is of no use when the attempt stopped before a
           pass that missed the parameters. *)
        let retry_linked_packages orig =
          match orig, linked_packages_settings with
          | Attempt_failed { failure; misses_parameters = true; _ },
            Some retry_settings when Strategy.is_enabled Strategy.linked_packages ->
            Strategy.mark Strategy.linked_packages;
            retry_attempt "linked_packages" retry_settings orig failure
          | _ -> orig in

        settings.on_solve_begin ();
        let outcome =
          try retry_linked_packages
                (retry_earlier_guard_schedule (first_attempt ()))
          with exn ->
            let bt = Printexc.get_raw_backtrace () in
            let r = !last_session_round in
            let status =
              if !in_settle then "failed-after-convergence"
              else match exn with
                | NoAnswer (_, "Answers do not converge", _, _) -> "timeout"
                | _ -> "failed" in
            publish_before_end None r;
            settings.on_solve_end status r;
            Printexc.raise_with_backtrace exn bt in
        match outcome with
        | Attempt_failed { failure = f; round; after_conv = None } ->
          publish_before_end (Some f.flags) round;
          settings.on_solve_end (if f.flags.iter_timeout then "timeout" else "failed") round;
          raise f.exn
        | Attempt_failed { failure = f; after_conv = Some conv; _ } ->
          (match
             Search_impl.finalize ~check:(fun _ -> Error f)
               ~before_end:publish_before_end conv
           with
           | Error (f, _) -> raise f.exn
           | Ok _ -> assert false)
        | Attempt_ok (conv, checked) ->
          match
            Search_impl.finalize ~check:(fun _ -> Ok checked)
              ~before_end:publish_before_end conv
          with
          | Error (f, _) -> raise f.exn
          | Ok res ->
            (* [finalize] publishes flags/round and invokes [on_solve_end
               "converged"] before returning, so a raising observer never leaves
               committed packages in [sigma] or a stale round behind. *)
            List.iter (fun (name, scheme) -> Hashtbl.replace sigma name scheme)
              res.packages;
            res.q_ops, res.residual, res.sol)

  let solve ?settings ?check_only ?arms ?on_unreachable_arm
      ?written ?rigid_params ?rigid_inhabs ~uses_pos_assertions
      q_ops new_ex_types exty_res_chi brs =
    let settings, earlier_guard_settings, plain_arms_settings, linked_packages_settings =
      match settings with
      | Some s -> s, None, None, None
      | None ->
        let s = SearchWiring.settings_of_globals () in
        let plain = { s with arm_parameters = false } in
        s, SearchWiring.earlier_guard_schedule plain, Some plain,
        Some (SearchWiring.linked_packages plain) in
    solve_internal ~settings ~earlier_guard_settings ?plain_arms_settings
      ?linked_packages_settings ?check_only ?arms
      ?on_unreachable_arm ?written ?rigid_params ?rigid_inhabs
      ~uses_pos_assertions q_ops new_ex_types exty_res_chi brs

  module For_tests = struct
    module Search_impl = Search_impl
    let preserving_reachable_assert = preserving_reachable_assert
    let keeping = keeping
    let route_call_inputs = route_call_inputs
    let solve_with_earlier_guard = solve_internal
  end
