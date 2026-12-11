(** Driver-level replays ([call_inputs], [guardless_callers], and
    [export_precondition]) over the rewritten search loop (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Defs
open Terms
open Invargent_search

module Search_impl =
  Search.Make (SearchAdapters.Sort_list) (NumS) (SearchAdapters.Host) (SearchAdapters.Legacy)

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
         Search_impl.Run_ok {
           conv with
           flags = Problem.merge_num_abd_flags orig_f.flags conv.flags;
         }
       | (Search_impl.Backtrack (rf, _) | Search_impl.Abort (rf, _)) as res
         when rf.limit -> res
       | Search_impl.Backtrack _ | Search_impl.Abort _ -> keep_original ()
     with
     | (NoAnswer _ | Contradiction _) as exn when is_limit exn -> raise exn
     | NoAnswer _ | Contradiction _ -> keep_original ())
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
       && Invariants.is_solver_limit_with Defs.empty_solver_flags exn
    then raise exn
    else orig
  | Failure msg when msg = "int_of_big_int" -> orig

(* Only a returned [Type_sort] failure triggers [call_inputs]; raised failures
   ([Abort]) and non-type failures pass through without consulting the switch. *)
let route_call_inputs outcome ~on_replay ~on_passthrough =
  match outcome with
  | Search_impl.Backtrack (orig_f, _)
    when orig_f.sort = Type_sort && Strategy.on Strategy.call_inputs ->
    on_replay orig_f
  | other -> on_passthrough other

let add_export_guard (q : Quantifier.t) (e : Invariants.export)
    (sol : Problem.solution) =
  let id = q.find_chi e.owner in
  let pred = Problem.Pred.make ~kind:Problem.Pred.Invariant id in
  let guard_f = NumS.num_to_formula e.guard in
  let guard_vs = NumDefs.fvs_formula e.guard in
  let sol' = Problem.Pred.Map.update pred (Option.map (fun (vs, phi) ->
      let extra =
        VarSet.elements (VarSet.diff guard_vs (vars_of_list vs)) in
      vs @ extra, guard_f @ phi)) sol.sol in
  { sol with sol = sol' }

(* Bound on runs inside [solve]:
   - [call_inputs]: at most two runs per proposal (producers + resumed full),
     at most one initial proposal plus one per strictly shrinking deferred set;
   - [guardless_callers]: at most one strengthened rerun of [search];
   - [export_precondition]: at most [settings.budget] seeded replays, since
     each replay calls [Phase.resume] which strictly decreases [rounds_left]. *)
let solve ?settings ?(check_only = []) ?(arms = []) ?on_unreachable_arm
    ?written ~uses_pos_assertions q_ops new_ex_types exty_res_chi brs =
  let settings = match settings with
    | Some s -> s
    | None -> SearchAdapters.settings_of_globals () in
  Invariants.with_assertion_settings ~uses_pos_assertions (fun () ->
      let session =
        Search_impl.prepare ~settings ~check_only ~arms ?on_unreachable_arm
          ?written q_ops new_ex_types exty_res_chi brs in
      let q = Search_impl.quantifier session in
      let is_rec_exchi = Search_impl.is_rec_exchi session in
      let get_round () = Search_impl.last_round session in
      let set_round r = Search_impl.set_last_round session r in
      let is_limit exn =
        Invariants.is_solver_limit_with Defs.empty_solver_flags exn in

      let search branches =
        let initial = Search_impl.run session ~branches () in
        route_call_inputs initial
          ~on_passthrough:Fun.id
          ~on_replay:(fun _orig_f ->
              let err = initial in
              preserving_reachable_assert ~get_round ~set_round ~is_limit err (fun () ->
                  let is_caller (br : Problem.raw_branch) =
                    Invariants.opens_result_at_caller ~is_rec_exchi br.prem in
                  let callers, producers = List.partition is_caller branches in
                  let propose samples =
                    Trace.solve_retry "call_inputs";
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
                        match Phase.resume settings prod_conv.phase with
                        | None ->
                          let loc = formula_loc
                              (Aux.concat_map (fun (br : Problem.raw_branch) -> br.prem)
                                 callers) in
                          let f = Problem.not_converging ~flags:prod_conv.flags loc in
                          let d : Search_impl.descent = {
                            d_phase = prod_conv.phase;
                            d_seen_finite_states = Sorts.empty_finite_history;
                          } in
                          Search_impl.Abort (f, d), None
                        | Some next_phase ->
                          let seed : Search_impl.seed = {
                            session;
                            solution = prod_conv.solution;
                            phase = next_phase;
                            flags = prod_conv.flags;
                          } in
                          Search_impl.resume seed ~branches ~call_inputs:[] (),
                          Some prod_conv.solution in
                  let previous = if callers = [] then err, None else propose [] in
                  match previous with
                  | Search_impl.Backtrack (f, _), _ when f.sort = Type_sort ->
                    let q_view = SearchAdapters.live_view q in
                    let raw_brs = SearchAdapters.raw_branches branches in
                    let sites = List.filter (fun (br : Problem.raw_branch) ->
                        List.exists (function
                            | PredVarU (i, TVar _, _) -> not (q.is_chiK i)
                            | _ -> false) br.concl) branches in
                    let required = Invariants.forced_call_guard q.op
                        (List.map (fun (br : Problem.raw_branch) ->
                             br.prem, br.concl) branches) in
                    let known, deferred =
                      List.partition (fun (br : Problem.raw_branch) ->
                          required br.prem) sites in
                    let samples =
                      Invariants.call_input_samples q_view raw_brs
                        (SearchAdapters.raw_branches known) in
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
                        let reachable = Invariants.forced_call_guard q.op context in
                        let new_sites, rest =
                          List.partition (fun br -> reachable (expand br)) deferred in
                        (match
                           Invariants.call_input_samples q_view raw_brs
                             (SearchAdapters.raw_branches new_sites)
                         with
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
               && Strategy.on Strategy.guardless_callers ->
          preserving_reachable_assert ~get_round ~set_round ~is_limit err (fun () ->
              match
                Invariants.strengthen_guarded_callers ~is_chiK:q.is_chiK
                  (SearchAdapters.raw_branches (Search_impl.branches session))
              with
              | None -> err
              | Some strengthened ->
                let strengthened = List.map (fun (is_nonrec, prem, concl) ->
                    { Problem.is_nonrec; prem; concl }) strengthened in
                Trace.solve_retry "guardless_callers";
                keeping ~orig:err (fun () -> search strengthened))
        | result -> result in

      let fail_export (e : Invariants.export) : Problem.failure = {
        sort = Num_sort;
        exn = e.refusal;
        flags = Defs.empty_solver_flags;
        limit = false;
      } in

      let rec settle (conv : Search_impl.converged) :
          (Search_impl.checked, Problem.failure) result =
        let can_export =
          check_only = [] && Option.is_some (Phase.resume settings conv.phase) in
        match Search_impl.check session ~can_export conv with
        | Ok checked -> Ok checked
        | Error (Search_impl.Refused f) -> Error f
        | Error (Search_impl.Proposed e) ->
          if not (Strategy.on Strategy.export_precondition) then
            Error (fail_export e)
          else
            let keeps_guard solution =
              Search_impl.owner_implies session ~owner:e.owner ~solution
                (NumS.formula_of_sort e.instantiated) in
            try
              let sol' = add_export_guard q e conv.solution in
              if not (keeps_guard sol') then Error (fail_export e)
              else
                match Phase.resume settings conv.phase with
                | None -> Error (fail_export e)
                | Some next_phase ->
                  Trace.solve_retry "export_precondition";
                  let seed : Search_impl.seed = {
                    session;
                    solution = sol';
                    phase = next_phase;
                    flags = Defs.empty_solver_flags;
                  } in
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
            | Failure msg when msg = "int_of_big_int" -> Error (fail_export e) in

      settings.on_solve_begin ();
      let outcome =
        try Ok (search_with_guardless ())
        with exn ->
          let bt = Printexc.get_raw_backtrace () in
          let r = get_round () in
          Invariants.last_solve_pass := r;
          settings.on_solve_end (if !Invariants.timeout_flag then "timeout" else "failed") r;
          Printexc.raise_with_backtrace exn bt in
      match outcome with
      | Error _ -> assert false
      | Ok (Search_impl.Backtrack (f, _) | Search_impl.Abort (f, _)) ->
        let r = get_round () in
        Defs.restore_solver_flags f.flags;
        Invariants.last_solve_pass := r;
        settings.on_solve_end (if f.flags.iter_timeout then "timeout" else "failed") r;
        raise f.exn
      | Ok (Search_impl.Run_ok conv) ->
        let settled =
          try settle conv
          with exn ->
            let bt = Printexc.get_raw_backtrace () in
            let r = get_round () in
            Invariants.last_solve_pass := r;
            settings.on_solve_end "failed-after-convergence" r;
            Printexc.raise_with_backtrace exn bt in
        match settled with
        | Error f ->
          let r = get_round () in
          Defs.restore_solver_flags f.flags;
          Invariants.last_solve_pass := r;
          settings.on_solve_end "failed-after-convergence" r;
          raise f.exn
        | Ok checked ->
          let res =
            try Search_impl.finish session checked
            with exn ->
              let bt = Printexc.get_raw_backtrace () in
              let r = get_round () in
              Invariants.last_solve_pass := r;
              settings.on_solve_end "failed-after-convergence" r;
              Printexc.raise_with_backtrace exn bt in
          List.iter (fun (name, scheme) -> Hashtbl.replace sigma name scheme)
            res.packages;
          Defs.restore_solver_flags res.flags;
          Invariants.last_solve_pass := res.last_round;
          settings.on_solve_end "converged" res.last_round;
          res.q_ops, res.residual, res.sol)

module For_tests = struct
  module Search_impl = Search_impl
  let preserving_reachable_assert = preserving_reachable_assert
  let keeping = keeping
  let route_call_inputs = route_call_inputs
end
