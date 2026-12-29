(** Unit tests for the proposer interface, driver state isolation,
    checker-gated candidate acceptance, and the Cycles plugin switch (#24).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)
open OUnit
open Defs
open Terms

let int_ty t = TCons (integertype, [t])

let range_error loc =
  NoAnswer (Num_sort, "Numeric inference exceeded the source coefficient range", None, loc)

let sound_and_unsound_candidates () =
  let n = VNam (Int_sort, "n") in
  let x = PVar ("x", dummy_loc) in
  let body = Lam (None, [x, [], Var ("x", dummy_loc)], dummy_loc) in
  let unsound_sch = [n], [], Fun (int_ty (TVar n), int_ty (Alien (Num_term (NumDefs.Cst (0, 1))))) in
  let sound_sch = [n], [], Fun (int_ty (TVar n), int_ty (TVar n)) in
  let make sch =
    Proposer.{
      bindings = ["f", sch];
      items = [ILetVal (None, PVar ("f", dummy_loc), body, sch, ["f", sch],
                        no_choices, Inferred, dummy_loc)];
      reusable_schemes = [];
    } in
  make unsound_sch, make sound_sch

let tests = "Proposer" >::: [
    "#779: a diagnostic fork keeps the committed prefix and isolates later commits" >:: (fun () ->
        let calls = ref [] in
        let record what = calls := what :: !calls in
        let driver = Proposer.create
            ~accept:(fun _ -> record "check"; Proposer.Accepted)
            ~on_commit:(fun _ -> record "commit")
            ~report:(fun _ x _ -> record x) () in
        let scheme = [], [], TCons (booltype, []) in
        let prim x = IPrimVal (None, x, scheme, Right "true", dummy_loc) in
        let add d x =
          let finish x = Proposer.{
              bindings = [x, scheme]; items = [prim x]; reusable_schemes = [scheme] } in
          Proposer.item d ~finish ~leaf:Fun.id ~layers:[] x in
        add driver "x";
        let fork = Proposer.fork_for_diagnostics driver in
        add fork "y";
        assert_equal ~msg:"fork results in source order"
          (["x", scheme; "y", scheme], [prim "x"; prim "y"]) (Proposer.results fork);
        assert_equal [scheme; scheme] (Proposer.reusable_cycle_schemes fork);
        assert_equal (["x", scheme], [prim "x"]) (Proposer.results driver);
        assert_equal [scheme] (Proposer.reusable_cycle_schemes driver);
        assert_equal ~printer:(String.concat ", ") ["check"; "commit"; "x"] (List.rev !calls));

    "a two-strategy layer chains last as p; s1 p; s2 (s1 p)" >:: (fun () ->
        let tried = ref [] in
        let driver = Proposer.create () in
        let leaf p =
          tried := p :: !tried;
          if p = "s2(s1(p0))" then p
          else raise (NoAnswer (Type_sort, "fail " ^ p, None, dummy_loc)) in
        let finish s = Proposer.{ bindings = [s, ([], [], TCons (booltype, []))];
                                  items = []; reusable_schemes = [] } in
        let layer = Proposer.make_layer [
            {
              switch = Some Strategy.branch_packages;
              ask = On_failure (fun _p fail ->
                  Some (fun () ->
                      let p' = "s1(" ^ fail.last ^ ")" in
                      Problem (p', function
                          | Ok ans -> Keep ans
                          | Error _ -> Fail { fail with last = p' })));
            };
            {
              switch = Some Strategy.name_consumed_matches;
              ask = On_failure (fun _p fail ->
                  Some (fun () ->
                      let p' = "s2(" ^ fail.last ^ ")" in
                      Problem (p', function
                          | Ok ans -> Keep ans
                          | Error _ -> Fail fail)));
            };
          ] in
        Strategy.without [] (fun () ->
            Proposer.item driver ~finish ~leaf ~layers:[layer] "p0");
        assert_equal ~printer:(String.concat "; ")
          ["p0"; "s1(p0)"; "s2(s1(p0))"] (List.rev !tried);
        let gamma, _ = Proposer.results driver in
        assert_bool "winning binding installed" (List.mem_assoc "s2(s1(p0))" gamma));

    "combined-guard winner followed by value-pattern trial never re-enters improvement" >:: (fun () ->
        let seen_calls = ref [] in
        let improve_entries = ref 0 in
        let driver = Proposer.create () in
        let leaf (tag, fits) =
          Proposer.with_fits fits (fun () ->
              let mode_tag = match !Proposer.guard_choice with
                | NumDefs.Ordinary -> "ord"
                | NumDefs.Observe r -> r := NumDefs.Possible; "obs"
                | NumDefs.Recover -> "rec" in
              seen_calls := (tag ^ ":" ^ mode_tag) :: !seen_calls;
              tag ^ ":" ^ mode_tag, fits.guard = NumDefs.Recover) in
        let finish (s, _) = Proposer.{ bindings = [s, ([], [], TCons (booltype, []))];
                                       items = []; reusable_schemes = [] } in
        let improve_layer = Proposer.make_layer
            ~on_enter:(fun (tag, fits) ->
                incr improve_entries;
                tag, { fits with NumDefs.guard = NumDefs.Observe (ref NumDefs.Unseen) })
            [
              {
                switch = Some Strategy.combined_guards;
                ask = On_answer (fun (tag, fits) incumbent ->
                    match fits.NumDefs.guard with
                    | NumDefs.Observe seen when !seen = NumDefs.Possible ->
                      Some (fun () ->
                          Tentative ((tag ^ "+cg", { fits with guard = NumDefs.Recover }), function
                              | Ok cand -> Keep cand
                              | Error _ -> Keep incumbent))
                    | _ -> None);
              };
              {
                switch = Some Strategy.value_patterns;
                ask = On_answer (fun (tag, fits) incumbent ->
                    let _, used_combined = Proposer.found_value incumbent in
                    Some (fun () ->
                        let guard = if used_combined then NumDefs.Recover else NumDefs.Ordinary in
                        Tentative ((tag ^ "+vp", { fits with guard }), function
                            | Ok cand -> Keep cand
                            | Error _ -> Keep incumbent)));
              };
            ] in
        Strategy.without [] (fun () ->
            Proposer.item driver ~finish ~leaf ~layers:[improve_layer] ("base", NumDefs.ordinary_fits));
        assert_equal ~printer:string_of_int 1 !improve_entries;
        assert_equal ~printer:(String.concat "; ")
          ["base:obs"; "base+cg:rec"; "base+vp:rec"] (List.rev !seen_calls);
        assert_equal NumDefs.Ordinary !Proposer.guard_choice);

    "rewrite returning None still marks switch reached; disabled thunk never runs; inapplicable stays unreached" >:: (fun () ->
        let driver = Proposer.create () in
        let leaf _ = raise (NoAnswer (Type_sort, "no", None, dummy_loc)) in
        let finish () = Proposer.{ bindings = []; items = []; reusable_schemes = [] } in
        let layer = Proposer.make_layer [
            {
              switch = Some Strategy.branch_packages;
              ask = On_failure (fun _p _fail -> Some (fun () -> Nothing));
            };
            {
              switch = Some Strategy.name_consumed_matches;
              ask = On_failure (fun _p _fail -> Some (fun () -> failwith "must not force disabled thunk"));
            };
            {
              switch = Some Strategy.joint_retry;
              ask = On_failure (fun _p _fail -> None);
            };
          ] in
        Strategy.without ["name_consumed_matches"] (fun () ->
            (try Proposer.item driver ~finish ~leaf ~layers:[layer] ()
             with NoAnswer _ -> ());
            let reached = Strategy.reached () in
            assert_bool "branch_packages marked reached even on Nothing"
              (List.memq Strategy.branch_packages reached);
            assert_bool "disabled name_consumed_matches marked reached without forcing"
              (List.memq Strategy.name_consumed_matches reached);
            assert_bool "inapplicable joint_retry not marked reached"
              (not (List.memq Strategy.joint_retry reached))));

    "Proposer.peek_enabled queries driver selection without marking reached; is_enabled marks reached" >:: (fun () ->
        let default_driver = Proposer.create () in
        Strategy.without [] (fun () ->
            assert_bool "default driver peeks enabled"
              (Proposer.peek_enabled default_driver Strategy.cycle_written);
            assert_equal [] (Strategy.reached ());
            assert_bool "default driver is_enabled marks reached"
              (Proposer.is_enabled default_driver Strategy.cycle_written);
            assert_bool "cycle_written marked reached after is_enabled"
              (List.memq Strategy.cycle_written (Strategy.reached ())));
        Strategy.without ["cycle_written"] (fun () ->
            assert_bool "disabled strategy peeks false"
              (not (Proposer.peek_enabled default_driver Strategy.cycle_written));
            assert_equal [] (Strategy.reached ()));
        let custom_driver =
          Proposer.create ~enabled:(fun s -> s == Strategy.cycle_written) () in
        Strategy.without [] (fun () ->
            assert_bool "custom driver peeks true for selected strategy"
              (Proposer.peek_enabled custom_driver Strategy.cycle_written);
            assert_bool "custom driver peeks false for unselected strategy"
              (not (Proposer.peek_enabled custom_driver Strategy.value_patterns));
            assert_equal [] (Strategy.reached ());
            assert_bool "custom driver is_enabled returns false for unselected strategy"
              (not (Proposer.is_enabled custom_driver Strategy.value_patterns));
            assert_bool "unselected strategy is marked reached after is_enabled"
              (List.memq Strategy.value_patterns (Strategy.reached ()))));

    "failing attempt restores all_ex_types, sigma, and extype_id; Keep reinstates incumbent state" >:: (fun () ->
        Terms.reset_state ();
        let ex1 = Extype 1 in
        let orig_sch = [], [], [TCons (booltype, [])], ex1, [] in
        let alt_sch = [], [], [TCons (stringtype, [])], ex1, [] in
        let extra_sch = [], [], [TCons (booltype, [])], Extype 2, [] in
        Hashtbl.replace sigma ex1 orig_sch;
        all_ex_types := [1, dummy_loc];
        extype_id := 1;
        let driver = Proposer.create () in
        let leaf step =
          if step = 0 then (
            Hashtbl.replace sigma ex1 alt_sch;
            all_ex_types := [2, dummy_loc; 1, dummy_loc];
            extype_id := 2;
            Hashtbl.add sigma (Extype 2) extra_sch;
            raise (NoAnswer (Type_sort, "mutate and fail", None, dummy_loc)))
          else (
            (* Must see restored state before step 1 runs. *)
            assert_equal [1, dummy_loc] !all_ex_types;
            assert_equal 1 !extype_id;
            assert_equal (Some orig_sch) (Hashtbl.find_opt sigma ex1);
            assert_equal None (Hashtbl.find_opt sigma (Extype 2));
            if step = 1 then (
              Hashtbl.replace sigma ex1 alt_sch;
              "incumbent")
            else (
              (* Speculative trial mutates state and loses. *)
              Hashtbl.replace sigma ex1 orig_sch;
              all_ex_types := [3, dummy_loc; 1, dummy_loc];
              extype_id := 3;
              Hashtbl.add sigma (Extype 3) extra_sch;
              "loser")) in
        let finish s = Proposer.{ bindings = [s, ([], [], TCons (booltype, []))];
                                  items = []; reusable_schemes = [] } in
        let layer = Proposer.make_layer [
            {
              switch = None;
              ask = On_failure (fun _p _fail ->
                  Some (fun () ->
                      Problem (1, function Ok a -> Keep a | Error e -> Fail e)));
            };
            {
              switch = None;
              ask = On_answer (fun _p incumbent ->
                  Some (fun () ->
                      Tentative (2, fun _ -> Keep incumbent)));
            };
          ] in
        Proposer.item driver ~finish ~leaf ~layers:[layer] 0;
        (* Incumbent's state (alt_sch on Extype 1, no Extype 3) must be reinstated. *)
        assert_equal [1, dummy_loc] !all_ex_types;
        assert_equal 1 !extype_id;
        assert_equal (Some alt_sch) (Hashtbl.find_opt sigma ex1);
        assert_equal None (Hashtbl.find_opt sigma (Extype 3)));

    "package rollback restores stacked bindings and leaves named constructors alone" >:: (fun () ->
        Terms.reset_state ();
        let package = Extype 1 and marker = CNam "Mark" in
        let scheme ty = [], [], [TCons (ty, [])], package, [] in
        let older = scheme booltype and newer = scheme stringtype in
        extype_id := 1;
        all_ex_types := [1, dummy_loc; 1, dummy_loc];
        Hashtbl.add sigma package older;
        Hashtbl.add sigma package newer;
        let saved = Proposer.save () in
        Hashtbl.remove sigma package;
        Hashtbl.replace sigma package newer;
        let constructor = [], [], [], CNam "Marker", [] in
        Hashtbl.add sigma marker constructor;
        Proposer.restore saved;
        assert_equal ~msg:"restore each package stack once, newest first"
          [newer; older] (Hashtbl.find_all sigma package);
        assert_equal [constructor] (Hashtbl.find_all sigma marker));

    "with_fits restores all three mode references after normal return and exception" >:: (fun () ->
        let modes = NumDefs.{ affine = Recover; joint = Observe (ref Unseen); guard = Recover } in
        let inside = Proposer.with_fits modes (fun () ->
            !Proposer.affine_search = NumDefs.Recover && !Proposer.guard_choice = NumDefs.Recover) in
        assert_bool "modes active inside with_fits" inside;
        assert_equal NumDefs.Ordinary !Proposer.affine_search;
        assert_equal NumDefs.Ordinary !Proposer.joint_search;
        assert_equal NumDefs.Ordinary !Proposer.guard_choice;
        (try
           Proposer.with_fits modes (fun () -> raise Exit)
         with Exit -> ());
        assert_equal NumDefs.Ordinary !Proposer.affine_search;
        assert_equal NumDefs.Ordinary !Proposer.joint_search;
        assert_equal NumDefs.Ordinary !Proposer.guard_choice);

    "checker decides in the driver: refuted strategy rolls back to sound strategy (with unchecked negative control)" >:: (fun () ->
        let unsound, sound = sound_and_unsound_candidates () in
        let strat2_called = ref false in
        let layers = [
          Proposer.make_layer [
            {
              switch = None;
              ask = Instead (fun () -> Some (fun () -> Answer unsound));
            };
            {
              switch = None;
              ask = Instead (fun () ->
                  Some (fun () -> strat2_called := true; Answer sound));
            };
          ];
        ] in
        let leaf () = raise (NoAnswer (Type_sort, "no leaf", None, dummy_loc)) in
        (* With real Checker.session: Strategy 1 is refuted, Strategy 2 is installed. *)
        Checker.with_session (fun session ->
            let driver = Proposer.create
                ~accept:(Proposer.checker_accept session)
                ~on_commit:(Checker.commit_items session) () in
            Proposer.item driver ~finish:Fun.id ~leaf ~layers ();
            assert_bool "strategy 2 ran after strategy 1 was refuted" !strat2_called;
            let gamma, _ = Proposer.results driver in
            assert_equal [snd (List.hd sound.bindings)] [List.assoc "f" gamma]);
        (* Negative control: with checking disabled, Strategy 1 is installed and Strategy 2 never runs. *)
        strat2_called := false;
        let driver_unchecked = Proposer.create ~accept:(fun _ -> Proposer.Accepted) () in
        Proposer.item driver_unchecked ~finish:Fun.id ~leaf ~layers ();
        assert_bool "strategy 2 must not run when checking is disabled" (not !strat2_called);
        let gamma_u, _ = Proposer.results driver_unchecked in
        assert_equal [snd (List.hd unsound.bindings)] [List.assoc "f" gamma_u]);

    "Undecided stops immediately without steering to later strategies; all-refuted installs nothing" >:: (fun () ->
        let unsound, sound = sound_and_unsound_candidates () in
        let strat2_called = ref false in
        let leaf () = raise (NoAnswer (Type_sort, "no leaf", None, dummy_loc)) in
        let layers = [
          Proposer.make_layer [
            { switch = None; ask = Instead (fun () -> Some (fun () -> Answer unsound)) };
            { switch = None; ask = Instead (fun () -> Some (fun () -> strat2_called := true; Answer sound)) };
          ];
        ] in
        let driver_undecided = Proposer.create
            ~accept:(fun _ -> Proposer.Undecided (Checker.Rejected { msg = "timeout"; loc = dummy_loc; refuted = false }))
            () in
        (match Proposer.item driver_undecided ~finish:Fun.id ~leaf ~layers () with
         | () -> assert_failure "Undecided must not be accepted"
         | exception Checker.Rejected { refuted = false; _ } -> ());
        assert_bool "Undecided must not steer to strategy 2" (not !strat2_called);
        assert_equal ([], []) (Proposer.results driver_undecided);
        (* All-refuted raises Checker.Rejected and installs nothing. *)
        let driver_refuted = Proposer.create
            ~accept:(fun _ -> Proposer.Refuted (Checker.Rejected { msg = "bad"; loc = dummy_loc; refuted = true }))
            () in
        let layers_one = [
          Proposer.make_layer [
            { switch = None; ask = Instead (fun () -> Some (fun () -> Answer unsound)) };
          ];
        ] in
        (match Proposer.item driver_refuted ~finish:Fun.id ~leaf ~layers:layers_one () with
         | () -> assert_failure "all-refuted must not be accepted"
         | exception Checker.Rejected { refuted = true; _ } -> ());
        assert_equal ([], []) (Proposer.results driver_refuted));

    "a retry after a refutation: accepted, or the first refutation stands" >:: (fun () ->
        let unsound, sound = sound_and_unsound_candidates () in
        let rejected msg refuted = Checker.Rejected { msg; loc = dummy_loc; refuted } in
        let run ?(first = Proposer.Refuted (rejected "first" true)) ?no_answer second =
          let retried = ref false in
          let driver = Proposer.create
              ~accept:(fun items -> if items == unsound.Proposer.items then first else
                          match second with `Verdict v -> v | `Raise _ -> Proposer.Accepted) () in
          let layer = Proposer.make_layer [
              { switch = None;
                ask = On_refutation (fun _ ->
                    Some (fun () -> retried := true; Proposer.Retry true)) } ] in
          let leaf = function
            | false -> Option.iter raise no_answer; unsound
            | true -> match second with `Verdict _ -> sound | `Raise exn -> raise exn in
          let outcome =
            match Proposer.item driver ~finish:Fun.id ~leaf ~layers:[layer] false with
            | () -> "accepted"
            | exception (Checker.Rejected { msg; _ } | NoAnswer (_, msg, _, _)) -> msg in
          outcome, !retried, List.length (fst (Proposer.results driver)) in
        assert_equal ("accepted", true, 1) (run (`Verdict Proposer.Accepted));
        List.iter (fun second -> assert_equal ("first", true, 0) (run second))
          [`Verdict (Proposer.Refuted (rejected "second" true));
           `Verdict (Proposer.Undecided (rejected "second" false));
           `Raise (NoAnswer (Num_sort, "second", None, dummy_loc));
           `Raise (Defs.Report_toplevel ("second", None));
           `Raise (NumDefs.Projection_limit NumDefs.Rows)];
        assert_equal ("none", false, 0)
          (run ~no_answer:(NoAnswer (Num_sort, "none", None, dummy_loc))
             (`Verdict Proposer.Accepted));
        assert_equal ("first", false, 0)
          (run ~first:(Proposer.Undecided (rejected "first" false)) (`Verdict Proposer.Accepted)));

    "unsound On_answer improvement is rejected by checker and keeps already-checked incumbent" >:: (fun () ->
        let unsound, sound = sound_and_unsound_candidates () in
        Checker.with_session (fun session ->
            let driver = Proposer.create
                ~accept:(Proposer.checker_accept session)
                ~on_commit:(Checker.commit_items session) () in
            let leaf () = sound in
            let layer = Proposer.make_layer [
                {
                  switch = None;
                  ask = On_answer (fun () _incumbent ->
                      Some (fun () -> Answer unsound));
                };
              ] in
            Proposer.item driver ~finish:Fun.id ~leaf ~layers:[layer] ();
            let gamma, _ = Proposer.results driver in
            assert_equal [snd (List.hd sound.bindings)] [List.assoc "f" gamma]);
        (* Custom accept returning Refuted with an arbitrary exception also
           retains the incumbent rather than matching only Checker.Rejected. *)
        let driver_custom = Proposer.create
            ~accept:(fun items ->
                if items == unsound.items then Proposer.Refuted Exit else Proposer.Accepted)
            () in
        let layer = Proposer.make_layer [
            {
              switch = None;
              ask = On_answer (fun () _incumbent -> Some (fun () -> Answer unsound));
            };
          ] in
        Proposer.item driver_custom ~finish:Fun.id ~leaf:(fun () -> sound) ~layers:[layer] ();
        let gamma_c, _ = Proposer.results driver_custom in
        assert_equal [snd (List.hd sound.bindings)] [List.assoc "f" gamma_c]);

    "Check_or and Answer_or resume on Refuted and stop immediately on Undecided" >:: (fun () ->
        let unsound, sound = sound_and_unsound_candidates () in
        (* Check_or: Refuted resumes fallback, Undecided does not. *)
        let fallback_called = ref false in
        let check_or_layer = Proposer.make_layer [
            {
              switch = None;
              ask = Instead (fun () ->
                  Some (fun () ->
                      Tentative ((), function
                          | Ok cand ->
                            Check_or (cand, fun _ ->
                                fallback_called := true;
                                Answer sound)
                          | Error e -> Fail e)));
            };
          ] in
        Checker.with_session (fun session ->
            let driver = Proposer.create
                ~accept:(Proposer.checker_accept session)
                ~on_commit:(Checker.commit_items session) () in
            Proposer.item driver ~finish:Fun.id ~leaf:(fun () -> unsound)
              ~layers:[check_or_layer] ();
            assert_bool "Check_or fallback ran after Refuted" !fallback_called;
            let gamma, _ = Proposer.results driver in
            assert_equal [snd (List.hd sound.bindings)] [List.assoc "f" gamma]);
        fallback_called := false;
        let driver_undecided = Proposer.create
            ~accept:(fun _ -> Proposer.Undecided (Checker.Rejected { msg = "timeout"; loc = dummy_loc; refuted = false }))
            () in
        (match Proposer.item driver_undecided ~finish:Fun.id ~leaf:(fun () -> unsound)
                 ~layers:[check_or_layer] () with
         | () -> assert_failure "Check_or must stop on Undecided"
         | exception Checker.Rejected { refuted = false; _ } -> ());
        assert_bool "Check_or fallback must not run on Undecided" (not !fallback_called);
        (* Answer_or: Refuted resumes fallback (Keep incumbent), Undecided stops. *)
        let answer_or_layer = Proposer.make_layer [
            {
              switch = None;
              ask = On_answer (fun () incumbent ->
                  Some (fun () ->
                      Answer_or (unsound, fun _ ->
                          fallback_called := true;
                          Keep incumbent)));
            };
          ] in
        fallback_called := false;
        Checker.with_session (fun session ->
            let driver = Proposer.create
                ~accept:(Proposer.checker_accept session)
                ~on_commit:(Checker.commit_items session) () in
            Proposer.item driver ~finish:Fun.id ~leaf:(fun () -> sound)
              ~layers:[answer_or_layer] ();
            assert_bool "Answer_or fallback ran after Refuted" !fallback_called;
            let gamma, _ = Proposer.results driver in
            assert_equal [snd (List.hd sound.bindings)] [List.assoc "f" gamma]);
        fallback_called := false;
        let calls = ref 0 in
        let driver_undecided_2 = Proposer.create
            ~accept:(fun _ ->
                incr calls;
                if !calls = 1 then Proposer.Accepted
                else Proposer.Undecided (Checker.Rejected { msg = "timeout"; loc = dummy_loc; refuted = false }))
            () in
        (match Proposer.item driver_undecided_2 ~finish:Fun.id ~leaf:(fun () -> sound)
                 ~layers:[answer_or_layer] () with
         | () -> assert_failure "Answer_or must stop on Undecided"
         | exception Checker.Rejected { refuted = false; _ } -> ());
        assert_bool "Answer_or fallback must not run on Undecided" (not !fallback_called));

    "Infer.infer_prog invokes caller-supplied on_commit in checked and unchecked modes" >:: (fun () ->
        let source = "let id = fun x -> x\n" in
        let run ~check =
          Terms.reset_state ();
          Infer.reset_state ();
          let prog = Parser.program Lexer.token (Lexing.from_string source) in
          let committed = ref 0 in
          ignore (InvarGenTTest.infer_program ~check ~on_commit:(fun items ->
              committed := !committed + List.length items) prog);
          !committed in
        assert_bool "on_commit invoked when check=true" (run ~check:true > 0);
        assert_bool "on_commit invoked when check=false" (run ~check:false > 0));

    "coefficient overflow during publication rolls back the solved package" >:: (fun () ->
        Terms.reset_state ();
        Infer.reset_state ();
        (* The pattern combines two representable equations into n = 3 * max_int.
           The efunction gives the solver a package to update before that step. *)
        let source = Printf.sprintf {|
datatype Box
datacons Hide : ∀n,k[n=%d k ∧ k=3]. Integer k ⟶ Box
external let box : Box = "Hide 3"
let (Hide x, f) = (box, efunction True -> 0 | False -> 1)
|} max_int in
        let prog = Infer.normalize_program (InvarGenT.parse (Lexing.from_string source)) in
        let loc = match List.rev prog with
          | (_, LetVal (_, _, e, _, _)) :: _ -> expr_loc e
          | _ -> assert_failure "expected a pattern binding" in
        assert_bool "the binding has a source location" (loc <> dummy_loc);
        let before = Proposer.save () in
        let solved = ref false in
        let solver ?written ?rigid_params ~uses_pos_assertions ~new_ex_types ~preserve cn =
          let solution = InvarGenT.solver ?written ?rigid_params
              ~uses_pos_assertions ~new_ex_types ~preserve cn in
          solved := Proposer.save () <> before;
          solution in
        let committed = ref [] in
        let on_commit items = committed := List.rev_append items !committed in
        assert_raises (range_error loc)
          (fun () -> InvarGenT.infer ~check:true ~solver ~on_commit prog);
        assert_bool "the solver updated the package before publication" !solved;
        assert_equal ~msg:"restore the unsolved package" before (Proposer.save ());
        match !committed with
        | [IPrimVal _; IValConstr _; ITypConstr _] -> ()
        | _ -> assert_failure "only the three preceding declarations should commit");

    "coefficient overflow during tentative cycle scheme inspection is located" >:: (fun () ->
        Terms.reset_state ();
        Infer.reset_state ();
        let prog = InvarGenT.parse (Lexing.from_string {|
datatype Scale : num
datacons Grow : ∀z[z≤0]. Scale (2 z+1) ⟶ Scale z
let rec forever = Grow forever
|}) in
        let loc = match List.rev prog with
          | LetRecVal (_, _, e, _, _, _) :: _ -> expr_loc e
          | _ -> assert_failure "expected a recursive binding" in
        (* Add the equations after search so the first overflow occurs when
           the affine cycle strategy forces the tentative answer's scheme. *)
        let equations = Parser.formula Lexer.token
            (Lexing.from_string (Printf.sprintf "n=%d k ∧ k=3" max_int)) in
        let solver ?written ?rigid_params ~uses_pos_assertions ~new_ex_types ~preserve cn =
          let q, residual, predicates = InvarGenT.solver ?written ?rigid_params
              ~uses_pos_assertions ~new_ex_types ~preserve cn in
          q, equations @ residual, predicates in
        let (), reached = TestFixtures.reached_during (fun () ->
            assert_raises (range_error loc)
              (fun () -> InvarGenTTest.infer_program ~solver prog)) in
        assert_bool "the affine cycle strategy ran" (List.memq Strategy.cycle_affine reached));

    "#959: fractional min_int equation through affine binding compiles and checks" >:: (fun () ->
        Terms.reset_state ();
        Infer.reset_state ();
        let source = Printf.sprintf {|
datatype Pair : num * num
datacons Mk : ∀x, y. (Num x, Num y) ⟶ Pair (x, y)

datatype Guard
datacons G1 : ∀x, y, z[z = 2 x - 2 y ∧ 1/2 = %d z ∧ 0 ≤ y].
  (Num x, Num y) ⟶ Guard
datacons G2 : ∀x, y, z[z = 2 x - 2 y ∧ 1/2 = %d z ∧ y ≤ 0].
  (Num x, Num y) ⟶ Guard

let f = efunction
  | G1 (x, y) -> Mk (x, y)
  | G2 (x, y) -> Mk (x, y)
|} min_int min_int in
        let prog = Infer.normalize_program (InvarGenT.parse (Lexing.from_string source)) in
        let _, items = InvarGenT.infer ~check:true prog in
        let expected = Parser.formula Lexer.token
            (Lexing.from_string (Printf.sprintf "1/4 + %d y = %d x" min_int min_int)) in
        let expected_num = NumLogic.sort_formula expected in
        let found_ex = List.exists (function
            | IValConstr (_, Extype _, _, phi, _, _, _, _, _) ->
              let phi_num = NumLogic.sort_formula
                  (List.filter (function A (Num_atom _) -> true | _ -> false) phi) in
              (match NumLogic.satisfiable phi_num with
               | Aux.Right st -> NumLogic.implies_cnj st expected_num
               | Aux.Left _ -> false)
            | _ -> false) items in
        assert_bool "inferred existential keeps 1/4 + min_int y = min_int x" found_ex);

    "#959: unrecoverable fractional min_int overflow gives located NoAnswer in infer and Search" >:: (fun () ->
        let check_infer_refused source =
          Terms.reset_state ();
          Infer.reset_state ();
          let prog = Infer.normalize_program (InvarGenT.parse (Lexing.from_string source)) in
          match InvarGenT.infer ~check:true prog with
          | _ -> assert_failure "expected located numeric NoAnswer"
          | exception NoAnswer (Num_sort, msg, None, lc) ->
            assert_equal ~printer:Fun.id NumDefs.source_range_error_msg
              (List.hd (String.split_on_char '\n' msg));
            assert_bool "refusal carries a source location" (lc <> dummy_loc) in
        check_infer_refused (Printf.sprintf {|
datatype Pair : num * num
datacons Mk : ∀x, y. (Num x, Num y) ⟶ Pair (x, y)

datatype Guard
datacons G1 : ∀x, y, z[z = 2 x - 2 y ∧ 1/%d = %d z ∧ 0 ≤ y].
  (Num x, Num y) ⟶ Guard
datacons G2 : ∀x, y, z[z = 2 x - 2 y ∧ 1/%d = %d z ∧ y ≤ 0].
  (Num x, Num y) ⟶ Guard

let f = efunction
  | G1 (x, y) -> Mk (x, y)
  | G2 (x, y) -> Mk (x, y)
|} max_int min_int max_int min_int);
        (* Direct SearchReplays.solve settles an unrecoverable coefficient
           overflow as a located numeric NoAnswer instead of leaking it. *)
        Terms.reset_state ();
        Infer.reset_state ();
        let direct_src = Printf.sprintf {|
datatype T : int
datacons Mk : ∀i, k, l[l = 3 k ∧ k = %d i]. Integer i ⟶ T l
let f = fun x -> Mk x
|} max_int in
        let prog = Infer.normalize_program (InvarGenT.parse (Lexing.from_string direct_src)) in
        let new_ex_types, preserve, orig_cn = Infer.infer_prog_mockup prog in
        let q_ops, cn = Infer.prenexize orig_cn in
        let exty_res_of_chi, brs, arms = Infer.normalize_with_arms q_ops cn in
        let brs = Infer.simplify preserve q_ops brs in
        match SearchReplays.solve ~arms ~uses_pos_assertions:!Infer.uses_pos_assertions
                q_ops new_ex_types exty_res_of_chi brs with
        | _ -> assert_failure "expected located numeric NoAnswer from SearchReplays.solve"
        | exception NoAnswer (Num_sort, msg, None, lc) ->
          assert_equal ~printer:Fun.id NumDefs.source_range_error_msg
            (List.hd (String.split_on_char '\n' msg));
          assert_bool "Search refusal carries a source location" (lc <> dummy_loc));

    "#1030: redundant affine rows and bound cycles compile and check" >:: (fun () ->
        let program phi = Printf.sprintf {|
datatype Pair : num * num
datacons Mk : ∀x, w. (Num x, Num w) ⟶ Pair (x, w)

datatype Guard
datacons G1 : ∀x, y, z, w[%s ∧ 0 ≤ w].
  (Num x, Num w) ⟶ Guard
datacons G2 : ∀x, y, z, w[%s ∧ w ≤ 0].
  (Num x, Num w) ⟶ Guard

let f = efunction
  | G1 (x, w) -> Mk (x, w)
  | G2 (x, w) -> Mk (x, w)
|} phi phi in
        let k = 1 lsl 61 in
        List.iter (fun phi ->
            Terms.reset_state ();
            Infer.reset_state ();
            let prog = Infer.normalize_program
                (InvarGenT.parse (Lexing.from_string (program phi))) in
            let _, items = InvarGenT.infer ~check:true prog in
            let expected = NumLogic.sort_formula (Parser.formula Lexer.token
                (Lexing.from_string (Printf.sprintf "1/3 = %d x" min_int))) in
            assert_bool ("the inferred existential keeps 1/3 = min_int x: " ^ phi)
              (List.exists (function
                 | IValConstr (_, Extype _, _, phi, _, _, _, _, _) ->
                   let phi = NumLogic.sort_formula
                       (List.filter (function A (Num_atom _) -> true | _ -> false) phi) in
                   (match NumLogic.satisfiable phi with
                    | Aux.Right st -> NumLogic.implies_cnj st expected
                    | Aux.Left _ -> false)
                 | _ -> false) items))
          [Printf.sprintf "y = %d x ∧ %d/3 = %d y ∧ y + z = -1/6 ∧ y - z ≤ -1/6 ∧ -1/6 ≤ y - z"
             k k min_int;
           Printf.sprintf "z = 0 ∧ y = 4 x + z ∧ 4/3 + z = %d y" min_int;
           Printf.sprintf "y ≤ z ∧ z ≤ 4 x ∧ 4 x ≤ y ∧ 4/3 = %d y" min_int]);

    "Tentative propagates through inner Problem layers before the checker gate runs" >:: (fun () ->
        let checked_count = ref 0 in
        let driver = Proposer.create
            ~accept:(fun _ -> incr checked_count; Proposer.Accepted) () in
        let leaf x = x in
        let finish x = Proposer.{ bindings = [x, ([], [], TCons (booltype, []))];
                                  items = []; reusable_schemes = [] } in
        let inner = Proposer.make_layer [
            {
              switch = None;
              ask = Instead (fun p ->
                  Some (fun () ->
                      Problem (p ^ "+inner", function
                          | Ok ans -> Keep ans
                          | Error e -> Fail e)));
            };
          ] in
        let outer = Proposer.make_layer [
            {
              switch = None;
              ask = Instead (fun p ->
                  Some (fun () ->
                      Tentative (p, function
                          | Ok _ ->
                            (* Inner Problem must NOT have run the checker yet. *)
                            assert_equal ~printer:string_of_int 0 !checked_count;
                            Answer "filtered"
                          | Error e -> Fail e)));
            };
          ] in
        Proposer.item driver ~finish ~leaf ~layers:[inner; outer] "p0";
        (* Exactly one check, on the final accepted candidate. *)
        assert_equal ~printer:string_of_int 1 !checked_count);

    "#178: failing retry restores the reported attempt's solver flags and clears flags between attempts" >:: (fun () ->
        let saved_flags = Defs.save_solver_flags () in
        Fun.protect ~finally:(fun () -> Defs.restore_solver_flags saved_flags) (fun () ->
            let finish s = Proposer.{ bindings = [s, ([], [], TCons (booltype, []))];
                                      items = []; reusable_schemes = [] } in
            (* Retry overwrites term/postcond flags and sets iter/num/deadcode flags,
               then falls back to attempt 1: attempt 1's flags must be restored. *)
            let driver1 = Proposer.create () in
            let leaf1 step =
              if step = 0 then (
                Defs.term_abd_timeout_flag := true;
                Defs.term_abd_fail_flag := true;
                Defs.unfinished_postcond_flag := true;
                raise (NoAnswer (Type_sort, "first", None, dummy_loc)))
              else (
                (* run_leaf must clear attempt 1's flags before running attempt 2. *)
                assert_equal Defs.empty_solver_flags (Defs.save_solver_flags ());
                Defs.iter_timeout_flag := true;
                Defs.num_abd_timeout_flag := true;
                Defs.num_abd_fail_flag := true;
                Defs.deadcode_flag := true;
                raise (NoAnswer (Num_sort, "retry", None, dummy_loc))) in
            let keep_first_layer = Proposer.make_layer [
                {
                  switch = None;
                  ask = On_failure (fun _p fail ->
                      Some (fun () ->
                          Problem (1, function Ok a -> Keep a | Error _ -> Fail fail)));
                };
              ] in
            (match Proposer.item driver1 ~finish ~leaf:leaf1 ~layers:[keep_first_layer] 0 with
             | () -> assert_failure "expected first attempt failure"
             | exception NoAnswer (Type_sort, "first", None, _) ->
               assert_equal
                 Defs.{ empty_solver_flags with
                        term_timeout = true;
                        term_fail = true;
                        unfinished_postcond = true }
                 (Defs.save_solver_flags ())
             | exception exn -> assert_failure ("unexpected: " ^ Printexc.to_string exn));
            (* When a retry fails cleanly and replaces attempt 1, attempt 1's flags
               must not leak into the reported retry failure. *)
            let driver2 = Proposer.create () in
            let leaf2 step =
              if step = 0 then (
                Defs.term_abd_timeout_flag := true;
                Defs.iter_timeout_flag := true;
                raise (NoAnswer (Type_sort, "first", None, dummy_loc)))
              else
                raise (NoAnswer (Num_sort, "clean retry", None, dummy_loc)) in
            let keep_retry_layer = Proposer.make_layer [
                {
                  switch = None;
                  ask = On_failure (fun _p _fail ->
                      Some (fun () ->
                          Problem (1, function Ok a -> Keep a | Error e -> Fail e)));
                };
              ] in
            (match Proposer.item driver2 ~finish ~leaf:leaf2 ~layers:[keep_retry_layer] 0 with
             | () -> assert_failure "expected retry failure"
             | exception NoAnswer (Num_sort, "clean retry", None, _) ->
               assert_equal Defs.empty_solver_flags (Defs.save_solver_flags ())
             | exception exn -> assert_failure ("unexpected: " ^ Printexc.to_string exn));
            (* A winning retry or Refuse clears flags so nothing leaks to later items. *)
            let driver3 = Proposer.create () in
            let leaf3 step =
              if step = 0 then (
                Defs.term_abd_timeout_flag := true;
                Defs.iter_timeout_flag := true;
                raise (NoAnswer (Type_sort, "first", None, dummy_loc)))
              else "ok" in
            Proposer.item driver3 ~finish ~leaf:leaf3 ~layers:[keep_retry_layer] 0;
            assert_equal Defs.empty_solver_flags (Defs.save_solver_flags ());
            (* Deferred finishing of a Tentative candidate restores that candidate's
               own flags even after a competing Tentative trial clobbered globals. *)
            let driver4 = Proposer.create () in
            let leaf4 step =
              if step = 0 then (
                Defs.num_abd_timeout_flag := true;
                "cand0")
              else (
                Defs.iter_timeout_flag := true;
                raise (NoAnswer (Type_sort, "competing", None, dummy_loc))) in
            let finish4 _ = raise (NoAnswer (Num_sort, "finish failed", None, dummy_loc)) in
            let deferred_layer = Proposer.make_layer [
                {
                  switch = None;
                  ask = Instead (fun _p ->
                      Some (fun () ->
                          Tentative (0, function
                              | Ok cand0 ->
                                Tentative (1, fun _ -> Keep cand0)
                              | Error e -> Fail e)));
                };
              ] in
            (match Proposer.item driver4 ~finish:finish4 ~leaf:leaf4 ~layers:[deferred_layer] 0 with
             | () -> assert_failure "expected finish failure"
             | exception NoAnswer (Num_sort, "finish failed", None, _) ->
               assert_equal
                 Defs.{ empty_solver_flags with num_timeout = true }
                 (Defs.save_solver_flags ())
             | exception exn -> assert_failure ("unexpected: " ^ Printexc.to_string exn))));

    "#497: Tentative catches Expansion limit without making leaf Expansion retryable" >:: (fun () ->
        let finish tag =
          Proposer.{ bindings = [tag, ([], [], TCons (CNam "Bool", []))]; items = []; reusable_schemes = [] } in
        (* A tentative improvement that hits Projection_limit Expansion hands Error
           to its continuation so the strategy keeps its incumbent. *)
        let driver1 = Proposer.create () in
        let leaf1 step =
          if step = 0 then "incumbent"
          else raise (NumDefs.Projection_limit NumDefs.Expansion) in
        let layer1 = Proposer.make_layer [
            {
              switch = None;
              ask = On_answer (fun _p incumbent ->
                  Some (fun () ->
                      Tentative (1, function
                          | Ok better -> Keep better
                          | Error { exn = NumDefs.Projection_limit NumDefs.Expansion; _ } ->
                            Keep incumbent
                          | Error f -> Fail f)));
            };
          ] in
        Proposer.item driver1 ~finish ~leaf:leaf1 ~layers:[layer1] 0;
        let gamma1, _ = Proposer.results driver1 in
        assert_equal ~printer:(String.concat ",")
          ["incumbent"] (List.map fst gamma1);
        (* Outside Tentative, Projection_limit Expansion is not a search failure
           and escapes without triggering On_failure retries. *)
        let driver2 = Proposer.create () in
        let retried = ref false in
        let layer2 = Proposer.make_layer [
            {
              switch = None;
              ask = On_failure (fun _p _fail ->
                  retried := true;
                  Some (fun () -> Answer "fallback"));
            };
          ] in
        assert_raises (NumDefs.Projection_limit NumDefs.Expansion) (fun () ->
            Proposer.item driver2 ~finish
              ~leaf:(fun _ -> raise (NumDefs.Projection_limit NumDefs.Expansion))
              ~layers:[layer2] 0);
        assert_bool "ordinary Projection_limit Expansion must not invoke On_failure" (not !retried));

    "-no_cycles bypasses Cycles plugin, rejects witnessed cyclic fixtures, and keeps acyclic numeric aliases" >:: (fun () ->
        Cycles.without (fun () ->
            assert_equal [] (Cycles.layers ());
            List.iter (fun (file, reason) ->
                let source = InvarGenTTest.input_file (InvarGenTTest.example_path file ^ ".gadt") in
                InvarGenTTest.assert_rejected (file ^ " without Cycles") reason
                  (fun () -> ignore (InvarGenTTest.infer_source ~check:false source)))
              [
                "affine_cyclic_values", InvarGenTTest.Not_converging;
                "word_guard_cycle", InvarGenTTest.Num_abduction;
                "spectral_cyclic_value", InvarGenTTest.Num_abduction;
                "caller_cyclic_value", InvarGenTTest.Num_abduction;
                "folded_quadratic_cycle", InvarGenTTest.Num_abduction;
                "inferred_folded_cycle", InvarGenTTest.Range;
                "weighted_prefix_cycle", InvarGenTTest.Range;
                "fixed_orbit", InvarGenTTest.Num_budget;
                "folded_cyclic_value", InvarGenTTest.Num_budget;
              ];
            (* General acyclic written numeric alias opening remains available. *)
            let acyclic_alias = {|
datatype Box : int
datacons Mk : ∀n. Integer n ⟶ Box n
external let hide : ∀n,k[0 ≤ k ∧ n ≤ k]. Box n = "()"
let narrow : ∀n[n ≤ 0]. Box n = hide
|} in
            ignore (InvarGenTTest.infer_source acyclic_alias);
            (* Non-cyclic fixtures still pass under -no_cycles. *)
            List.iter (fun file ->
                let source = InvarGenTTest.input_file (InvarGenTTest.example_path file ^ ".gadt") in
                ignore (InvarGenTTest.infer_source source))
              ["broader_guard"; "packed_closure"; "constructor_value_bounds"]));

    "Cycles.program_has_direct_cycle classifies written, inferred, and non-cyclic programs" >:: (fun () ->
        let check expected src =
          Terms.reset_state ();
          Infer.reset_state ();
          let prog = Infer.normalize_program
              (Parser.program Lexer.token (Lexing.from_string src)) in
          assert_equal ~printer:string_of_bool expected (Cycles.program_has_direct_cycle prog) in
        check true {|
datatype Scale : num
datacons Grow : ∀z[z≤0]. Scale (2 z+1) ⟶ Scale z
let rec forever : ∀z[z≤-1]. Scale z = Grow forever
|};
        check false {|
datatype Scale : num
datacons Grow : ∀z[z≤0]. Scale (2 z+1) ⟶ Scale z
let rec bad : ∀z[z≤0]. Scale z = Grow bad
|};
        check true {|
datatype Scale : num
datacons Grow : ∀z[z≤0]. Scale (2 z+1) ⟶ Scale z
let rec forever = Grow forever
|};
        check false {|
datatype Tower : int
datacons Floor : Tower 0
datacons Step : ∀n. Tower n ⟶ Tower (n+1)
let rec spiral = Step spiral
|};
        check false "let id x = x\n");

    "#349: GuardBudget nested spending, exception restore, and suspension" >:: (fun () ->
        let saved_work = !GuardBudget.guard_abduction_work in
        Fun.protect ~finally:(fun () -> GuardBudget.guard_abduction_work := saved_work) (fun () ->
            GuardBudget.guard_abduction_work := 10;
            let outer = GuardBudget.make_guard_search_budget () in
            GuardBudget.with_guard_search_budget outer (fun () ->
                let spend_via_gb kind n =
                  match GuardBudget.active_guard_hooks () with
                  | Some h -> h.spend_work kind n
                  | None -> assert_failure "expected active GuardBudget hooks" in
                spend_via_gb NumDefs.Guard_candidate 3;
                spend_via_gb NumDefs.Guard_validate 2;
                (* Nested inner budget with tighter cap raises and restores outer. *)
                GuardBudget.guard_abduction_work := 4;
                let inner = GuardBudget.make_guard_search_budget () in
                let raised =
                  try
                    GuardBudget.with_guard_search_budget inner (fun () ->
                        spend_via_gb NumDefs.Guard_candidate 3;
                        spend_via_gb NumDefs.Guard_validate 2;
                        false)
                  with NumDefs.Guard_search_limit _ -> true in
                assert_bool "inner budget exhaustion raises Guard_search_limit" raised;
                assert_bool "inner budget marked intervened"
                  (GuardBudget.guard_budget_intervened inner);
                assert_bool "outer budget not yet intervened"
                  (not (GuardBudget.guard_budget_intervened outer));
                (* Suspension hides the active budget and restores it even on exception. *)
                let susp_raised =
                  try
                    GuardBudget.without_guard_search_budget (fun () ->
                        assert_equal None (GuardBudget.active_guard_hooks ());
                        raise Not_found)
                  with Not_found -> true in
                assert_bool "exception propagates through without_guard_search_budget" susp_raised;
                (* Outer still has exactly 5 of 10 units remaining. *)
                spend_via_gb NumDefs.Guard_candidate 5;
                assert_bool "outer still not intervened at exact limit"
                  (not (GuardBudget.guard_budget_intervened outer));
                let outer_raised =
                  try spend_via_gb NumDefs.Guard_validate 1; false
                  with NumDefs.Guard_search_limit _ -> true in
                assert_bool "outer budget exhausts on 11th unit" outer_raised;
                assert_bool "outer budget marked intervened after exhaustion"
                  (GuardBudget.guard_budget_intervened outer)));
        assert_equal None (GuardBudget.active_guard_hooks ());
        (* SearchConfig.with_assertion_settings restores cells on exception. *)
        let saved_reward = !SearchConfig.reward_constrn
        and saved_prefer = !SearchConfig.prefer_bound_to_local
        and saved_same = !SearchConfig.same_with_assertions in
        Fun.protect ~finally:(fun () ->
            SearchConfig.reward_constrn := saved_reward;
            SearchConfig.prefer_bound_to_local := saved_prefer;
            SearchConfig.same_with_assertions := saved_same) (fun () ->
            SearchConfig.same_with_assertions := false;
            let raised =
              try
                SearchConfig.with_assertion_settings ~uses_pos_assertions:true (fun () ->
                    assert_equal (-1) !SearchConfig.reward_constrn;
                    assert_equal true !SearchConfig.prefer_bound_to_local;
                    raise Not_found)
              with Not_found -> true in
            assert_bool "with_assertion_settings re-raises exception" raised;
            assert_equal saved_reward !SearchConfig.reward_constrn;
            assert_equal saved_prefer !SearchConfig.prefer_bound_to_local));

    "#540: Cycles.program_has_direct_cycle scopes constructors locally" >:: (fun () ->
        let check expected src =
          Terms.reset_state ();
          Infer.reset_state ();
          let prog = Infer.normalize_program
              (Parser.program Lexer.token (Lexing.from_string src)) in
          assert_equal ~printer:string_of_bool expected (Cycles.program_has_direct_cycle prog) in
        let scale = {|datatype Scale : num
datacons Grow : ∀z[z≤0]. Scale (2 z+1) ⟶ Scale z
|} and other = {|datatype Other
datacons Grow : Bool ⟶ Other
|} in
        let cycle = scale ^ "let rec forever = Grow forever\n" in
        let bad = other ^ "let rec bad = Grow bad\n" in
        TestFixtures.assert_constructor_refused ~first:2 ~line:5 "Grow" (cycle ^ other);
        TestFixtures.assert_constructor_refused ~first:2 ~line:5 "Grow" (bad ^ scale);
        check true cycle;
        check false bad;
        assert_equal None (Hashtbl.find_opt Terms.sigma (Terms.CNam "Grow")));
  ]
