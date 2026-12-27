(** Tests for the search trace of {!Trace} (#90).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)
open OUnit

let infer_fixture file =
  let source = InvarGenTTest.input_file (InvarGenTTest.example_path file ^ ".gadt") in
  InvarGenTTest.infer_source source

let starts_with prefix s =
  let n = String.length prefix in
  String.length s >= n && String.sub s 0 n = prefix

let has_time line =
  match String.split_on_char ' ' line |> List.rev with
  | last :: _ when starts_with "t=" last && last.[String.length last - 1] = 's' ->
    let body = String.sub last 2 (String.length last - 3) in
    (match float_of_string_opt body with Some x -> x >= 0.0 | None -> false)
  | _ -> false

let assert_has_line ~msg pred lines =
  assert_bool
    (Printf.sprintf "%s; trace was:\n%s" msg (String.concat "\n" lines))
    (List.exists pred lines)

let parse_guard_work lines =
  let guard_lines = List.filter (starts_with "TRACE guard_work ") lines in
  assert_equal ~printer:string_of_int 1 (List.length guard_lines);
  let line = List.hd guard_lines in
  assert_bool ("expected time suffix: " ^ line) (has_time line);
  line,
  Scanf.sscanf line
    "TRACE guard_work used=%d limit=%d separator=%d separator_limits=%d validate=%d candidates=%d prep=%d other=%d stops=%d t=%s"
    (fun u l s sl v c p o st _ -> u, l, s, sl, v, c, p, o, st)

let running_total line =
  match List.find_opt (starts_with "guard_work=") (String.split_on_char ' ' line) with
  | Some field -> Scanf.sscanf field "guard_work=%d" Fun.id
  | None -> assert_failure ("expected a running total: " ^ line)

let local_const_source =
  "datatype Nat\n\
   datacons Z : Nat\n\
   datacons S : Nat ⟶ Nat\n\
   external let observe : ∀i. Integer i → Bool = \"fun v -> v = 0\"\n\
   let rec run : ∀i,n,k[0≤i ∧ i≤1 ∧ 2≤n ∧ 0≤k ∧ k≤n ∧ min(k,1 + -i)≤0 ∧ _].\n\
     Integer i → Integer n → Nat → ∃l[0≤l ∧ l≤i ∧ min(k+l + -n,n + -k)≤0]. Integer l =\n\
     fun flag width -> efunction\n\
     | Z -> 0\n\
     | S d -> 0\n\
   test (let p = run 1 4 (S (S Z)) in let ok = observe p in\n\
         let q = run 0 4 (S (S Z)) in observe q)\n"

let global_const_source =
  "datatype Nat\n\
   datacons Z : Nat\n\
   datacons S : Nat ⟶ Nat\n\
   external let observe : ∀i. Integer i → Bool = \"fun v -> v = 0\"\n\
   let rec run : ∀i,n,k[0≤i ∧ i≤1 ∧ 2≤n ∧ 0≤k ∧ k≤n ∧ min(k,1 + -i)≤0 ∧ _].\n\
     Integer i → Integer n → Nat → ∃l[0≤l ∧ l≤i ∧ min(k+l + -n,n + -k)≤0]. Integer l =\n\
     fun flag width -> efunction\n\
     | Z -> 0\n\
     | S d -> 0\n\
   test (let q = run 0 4 (S (S Z)) in let ok = observe q in\n\
         let p = run 1 4 (S (S Z)) in observe p)\n"

(* The [PROFILE folded] rows of a report, as frames from caller to leaf and
   a positive count. *)
let folded_stacks lines =
  let prefix = "PROFILE folded " in
  List.filter (starts_with prefix) lines |> List.map (fun row ->
      let start = String.length prefix and last = String.rindex row ' ' in
      let count = int_of_string (String.sub row (last+1) (String.length row-last-1)) in
      assert_bool "nonpositive folded count" (count > 0);
      String.split_on_char ';' (String.sub row start (last-start)), count)

(* Every folded stack ends at its self frame, so summing counts by leaf gives
   the self table, sorted by name. *)
let folded_leaves stacks =
  let module Counts = Map.Make(String) in
  List.fold_left (fun counts (frames, n) ->
      Counts.update (List.hd (List.rev frames))
        (fun old -> Some (n + Option.value ~default:0 old)) counts)
    Counts.empty stacks
  |> Counts.bindings

let self_rows lines =
  lines |> List.drop_while ((<>) "PROFILE self:") |> List.tl
  |> List.take_while (fun line -> not (starts_with "PROFILE depth=" line))
  |> List.map (fun line -> Scanf.sscanf line "PROFILE %d %[^\n]" (fun n name -> name, n))
  |> List.sort compare

(* Runs [ProfileProbe] 4,000 frames deep, so one folded row is about 128 KB.
   The probe's stderr is a Unix socket whose buffers the test sets to 4 KiB,
   not a pipe, whose capacity grows with the page size (1 MiB on Linux with
   64 KiB pages). The test reads stderr only until the report's header
   arrives, so the report's write blocks. [signal_before_report], when given,
   stops the probe once it has its samples (the probe's [-hold]);
   [signal_during_report] arrives after the header. Every wait is bounded by
   one 60 s deadline, after which the probe is killed. Returns the exit
   status, all of stderr, and whether the probe was still alive 200 ms after
   the last signal: with nobody reading, only a blocked report keeps it so. *)
let interrupted_report ~signal_before_report ~signal_during_report =
  let exe = InvarGenTTest.sibling_exe ProfileProbePath.path in
  let args =
    ["-frames"; "4000"; "-target-at-limit"; "0"; "-max-deep-ticks"; "5"; "-timeout"; "30"]
    @ (if signal_before_report = None then [] else ["-hold"]) in
  let env = [|"INVARGENT_PROFILE=10000"; "INVARGENT_PROFILE_DEPTH=4096";
              "INVARGENT_PROFILE_FOLDED=1"|] in
  let deadline = Unix.gettimeofday () +. 60. in
  let out_r, out_w = Unix.pipe ~cloexec:true () in
  let err_r, err_w = Unix.socketpair ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
  List.iter (fun fd ->
      Unix.setsockopt_int fd Unix.SO_SNDBUF 4096;
      Unix.setsockopt_int fd Unix.SO_RCVBUF 4096) [err_r; err_w];
  let pid =
    Fun.protect ~finally:(fun () -> Unix.close out_w; Unix.close err_w) (fun () ->
        Unix.create_process_env exe (Array.of_list (exe :: args)) env
          Unix.stdin out_w err_w) in
  let status = ref None in
  let rec poll_exit () =
    !status <> None ||
    match Unix.waitpid [Unix.WNOHANG] pid with
    | 0, _ -> false
    | _, s -> status := Some s; true
    | exception Unix.Unix_error (Unix.EINTR, _, _) -> poll_exit () in
  let remaining () =
    let left = deadline -. Unix.gettimeofday () in
    if left <= 0. then assert_failure "ProfileProbe did not finish within 60 s";
    left in
  (* Reads [fd] in small pieces into [acc] until [enough acc] holds or EOF. *)
  let read_until fd acc enough =
    let buf = Bytes.create 256 in
    let rec go () =
      if not (enough acc) then
        match Unix.select [fd] [] [] (remaining ()) with
        | [], _, _ -> ignore (remaining ()); go ()
        | _ ->
          let n = Unix.read fd buf 0 (Bytes.length buf) in
          if n > 0 then (Buffer.add_subbytes acc buf 0 n; go ())
        | exception Unix.Unix_error (Unix.EINTR, _, _) -> go () in
    go () in
  let contains sub acc = InvarGenTTest.contains (Buffer.contents acc) sub in
  Fun.protect
    ~finally:(fun () ->
        if not (poll_exit ()) then begin
          Unix.kill pid Sys.sigkill;
          ignore (Unix.waitpid [] pid)
        end;
        Unix.close out_r; Unix.close err_r)
    (fun () ->
       Option.iter (fun s ->
           read_until out_r (Buffer.create 64) (contains "ProfileProbe ready\n");
           Unix.kill pid s) signal_before_report;
       let err = Buffer.create (1 lsl 18) in
       read_until err_r err (contains "PROFILE ");
       Unix.kill pid signal_during_report;
       Unix.sleepf 0.2;
       let blocked = not (poll_exit ()) in
       read_until err_r err (fun _ -> false);
       while not (poll_exit ()) do ignore (remaining ()); Unix.sleepf 0.01 done;
       Option.get !status, Buffer.contents err, blocked)

(* The report a stop signal interrupted must still be whole, and the probe
   must die of the first stop signal, SIGTERM. *)
let assert_complete_report status err blocked =
  let short = if String.length err > 2000 then String.sub err 0 2000 ^ "..." else err in
  assert_equal ~printer:InvarGenTTest.pr_process_status
    ~msg:("the probe must die of SIGTERM, which OCaml numbers -11 (SIGINT is -6)\n" ^ short)
    (Unix.WSIGNALED Sys.sigterm) status;
  assert_bool "the report was cut off mid-line"
    (err <> "" && err.[String.length err - 1] = '\n');
  let lines = List.filter ((<>) "") (String.split_on_char '\n' err) in
  let headers = List.filter (fun line ->
      starts_with "PROFILE " line && String.ends_with ~suffix:" ticks of 10 ms" line) lines in
  assert_equal ~msg:"report headers" ~printer:string_of_int 1 (List.length headers);
  let ticks = Scanf.sscanf (List.hd headers) "PROFILE %d ticks of 10 ms%!" Fun.id in
  assert_equal ~msg:"GC lines" ~printer:string_of_int 1
    (List.length (List.filter (starts_with "PROFILE gc minor_words=") lines));
  let stacks = folded_stacks lines in
  assert_equal ~msg:"folded counts must cover every tick" ~printer:string_of_int
    ticks (List.fold_left (fun sum (_, n) -> sum + n) 0 stacks);
  assert_equal ~msg:"folded leaf counts must reproduce self" (self_rows lines)
    (folded_leaves stacks);
  assert_bool "the report finished before the signal: the workload no longer fills the socket"
    blocked

let tests = "Trace" >::: [
    "profiler settings require INVARGENT_PROFILE and invalid depths use 200" >:: (fun () ->
        let report env =
          let status, _, err =
            InvarGenTTest.run_cli_raw ~env ~streams:Split ["-help"] in
          assert_equal (Unix.WEXITED 0) status;
          String.split_on_char '\n' err in
        let off = report [|"INVARGENT_PROFILE_DEPTH=1024"; "INVARGENT_PROFILE_FOLDED=1"|] in
        assert_bool "profiling was enabled" (not (List.exists (starts_with "PROFILE ") off));
        let lines = report [|"INVARGENT_PROFILE="; "INVARGENT_PROFILE_DEPTH=0"|] in
        assert_has_line ~msg:"default depth" (starts_with "PROFILE depth=200 ") lines;
        assert_has_line ~msg:"GC snapshot" (starts_with "PROFILE gc minor_words=") lines;
        let custom = report [|"INVARGENT_PROFILE=10000"; "INVARGENT_PROFILE_DEPTH=256"|] in
        assert_has_line ~msg:"custom depth" (starts_with "PROFILE depth=256 ") custom);

    "profiler retains recursive callers beyond 200 frames" >:: (fun () ->
        (* Spin at 300 recursive frames until the profiler takes a sample at
           the 256-frame cap, so passing does not depend on when SIGPROF fires. *)
        let env = [|"INVARGENT_PROFILE=10000"; "INVARGENT_PROFILE_DEPTH=256";
                    "INVARGENT_PROFILE_FOLDED=1"|] in
        let status, _, err =
          InvarGenTTest.run_sibling_exe ~env ~streams:Split ProfileProbePath.path
            ["-frames"; "300"; "-target-at-limit"; "2"; "-max-deep-ticks"; "5";
             "-timeout"; "30"] in
        assert_equal ~msg:err ~printer:InvarGenTTest.pr_process_status
          (Unix.WEXITED 0) status;
        let lines = String.split_on_char '\n' err in
        (* Inlined calls can give more names than raw frames. *)
        assert_bool "no sample reached 256 raw frames"
          (List.exists (fun line ->
               starts_with "PROFILE depth=256 " line &&
               Scanf.sscanf line "PROFILE depth=256 at_limit=%d" (fun n -> n > 0)) lines);
        let stacks = folded_stacks lines in
        assert_bool "no long folded stack with repeated calls"
          (List.exists (fun (frames, _) ->
               List.length frames > 200 &&
               List.length (List.sort_uniq compare frames) < List.length frames) stacks);
        assert_equal ~msg:"folded leaf counts must reproduce self" (self_rows lines)
          (folded_leaves stacks));

    "profiler report survives SIGTERM during a blocked normal-exit report (#955)" >:: (fun () ->
        (* PR #938's opening sampler died at once when a stop signal arrived
           during the exit report, keeping 15 of 92 folded ticks. *)
        let status, err, blocked =
          interrupted_report ~signal_before_report:None ~signal_during_report:Sys.sigterm in
        assert_complete_report status err blocked);

    "profiler keeps the first stop signal when SIGINT interrupts a SIGTERM report (#955)" >:: (fun () ->
        (* PR #938's opening sampler died of the SIGINT, mid-report. OCaml
           blocks SIGTERM while its own handler runs, so a SIGTERM raised
           again here waits for the report: only the later signal can cut
           this report short. *)
        let status, err, blocked =
          interrupted_report ~signal_before_report:(Some Sys.sigterm)
            ~signal_during_report:Sys.sigint in
        assert_complete_report status err blocked);

    "profiler with INVARGENT_PROFILE=0 prints folded stacks and GC but no function rows (#955)" >:: (fun () ->
        let env = [|"INVARGENT_PROFILE=0"; "INVARGENT_PROFILE_FOLDED=1"|] in
        let status, _, err =
          InvarGenTTest.run_sibling_exe ~env ~streams:Split ProfileProbePath.path
            ["-frames"; "50"; "-target-at-limit"; "0"; "-max-deep-ticks"; "3";
             "-timeout"; "30"] in
        assert_equal ~msg:err ~printer:InvarGenTTest.pr_process_status
          (Unix.WEXITED 0) status;
        let lines = List.filter ((<>) "") (String.split_on_char '\n' err) in
        let ticks = Scanf.sscanf (List.hd lines) "PROFILE %d ticks of 10 ms%!" Fun.id in
        let summary = List.filter (fun line -> not (starts_with "PROFILE folded " line)) lines in
        let shape line =
          List.find_opt (fun p -> starts_with p line)
            ["PROFILE depth=200 at_limit="; "PROFILE gc minor_words="]
          |> Option.value ~default:line in
        assert_equal ~msg:"summary lines" ~printer:(String.concat "\n")
          [List.hd lines; "PROFILE inclusive:"; "PROFILE self:";
           "PROFILE depth=200 at_limit="; "PROFILE gc minor_words="]
          (List.map shape summary);
        let stacks = folded_stacks lines in
        assert_equal ~msg:"folded counts must cover every tick" ~printer:string_of_int
          ticks (List.fold_left (fun sum (_, n) -> sum + n) 0 stacks);
        assert_bool "fewer than 3 ticks" (ticks >= 3));

    "tracing is off by default and capture restores state on exception" >:: (fun () ->
        assert_bool "tracing should be off by default" (not (Trace.enabled ()));
        assert_bool "answer tracing should be off by default"
          (not (Trace.answers_enabled ()));
        (try ignore (Trace.capture (fun () ->
             assert_bool "tracing should be enabled inside capture" (Trace.enabled ());
             assert_bool "answer tracing should stay off under default capture"
               (not (Trace.answers_enabled ()));
             raise Exit))
         with Exit -> ());
        assert_bool "tracing should be off again after exception" (not (Trace.enabled ()));
        assert_bool "answer tracing should stay off after default capture"
          (not (Trace.answers_enabled ()));
        (try ignore (Trace.capture ~search:false ~answers:true (fun () ->
             assert_bool "search tracing should stay off for answers-only capture"
               (not (Trace.enabled ()));
             assert_bool "answer tracing should be enabled inside answers capture"
               (Trace.answers_enabled ());
             raise Exit))
         with Exit -> ());
        assert_bool "tracing should be off after answers-only exception"
          (not (Trace.enabled ()));
        assert_bool "answer tracing should be off again after exception"
          (not (Trace.answers_enabled ())));

    "per-pass lines record pass number, elapsed time, and unsplit attempts" >:: (fun () ->
        let _, lines = Trace.capture (fun () -> infer_fixture "binomial_heap") in
        assert_has_line ~msg:"expected item ins_tree"
          ((=) "TRACE item ins_tree") lines;
        assert_has_line ~msg:"expected pass 0 with time"
          (fun l -> starts_with "TRACE pass 0 " l && has_time l) lines;
        assert_has_line ~msg:"expected pass 2 with time"
          (fun l -> starts_with "TRACE pass 2 " l && has_time l) lines;
        assert_has_line ~msg:"expected unsplit numeric abduction attempt"
          (fun l -> InvarGenTTest.contains l "TRACE num_abd " &&
                    InvarGenTTest.contains l "attempt=unsplit " &&
                    InvarGenTTest.contains l "round_int=false " &&
                    not (InvarGenTTest.contains l "retry_used=") &&
                    has_time l) lines;
        assert_has_line ~msg:"expected converged solve line"
          (fun l -> starts_with "TRACE solve converged pass=" l && has_time l) lines;
        assert_bool "default -trace must not emit TRACE answer lines"
          (not (List.exists (starts_with "TRACE answer ") lines)));

    "pass count advances when the retry moves the pass index back" >:: (fun () ->
        let (), lines = Trace.capture (fun () ->
            Trace.pass ~pass_count:10 ~restart:false ~retry:false ~supplier:false 9;
            Trace.pass ~pass_count:11 ~restart:true ~retry:true ~supplier:true 8) in
        List.iter (fun line -> assert_bool line (has_time line)) lines;
        assert_equal ~printer:(String.concat "\n")
          ["TRACE pass 9 pass_count=10";
           "TRACE pass 8 restart retry supplier pass_count=11"]
          (List.map (fun line -> String.sub line 0 (String.rindex line ' ')) lines));

    "solve and retry lines carry the guarded work spent so far (#1168)" >:: (fun () ->
        let emit_all active_work =
          Trace.num_retry ~active_work ~kind:"unsplit-fallback" ~used:9 ~limit:40 ~exhausted:false;
          Trace.solve_retry ~active_work "call_inputs";
          Trace.solve_end ~active_work "failed" 1;
          Trace.solve_end ~active_work "failed" (-1) in
        let formats active_work =
          let (), lines = Trace.capture (fun () -> emit_all active_work) in
          List.iter (fun line -> assert_bool line (has_time line)) lines;
          List.map (fun line -> String.sub line 0 (String.rindex line ' ')) lines in
        assert_equal ~msg:"a budget is active" ~printer:(String.concat "\n")
          ["TRACE num_retry kind=unsplit-fallback used=9 limit=40 exhausted=false guard_work=1880";
           "TRACE solve retry=call_inputs guard_work=1880";
           "TRACE solve failed pass=1 guard_work=1880";
           "TRACE solve failed guard_work=1880"]
          (formats (fun () -> Some 1880));
        assert_equal ~msg:"no budget is active" ~printer:(String.concat "\n")
          ["TRACE num_retry kind=unsplit-fallback used=9 limit=40 exhausted=false";
           "TRACE solve retry=call_inputs";
           "TRACE solve failed pass=1";
           "TRACE solve failed"]
          (formats (fun () -> None));
        let (), lines = Trace.capture ~search:false ~answers:true (fun () ->
            emit_all (fun () -> assert_failure "the total was read without -trace")) in
        assert_equal ~printer:(String.concat "\n") [] lines);

    "split attempt is recorded when witness-equation split answers" >:: (fun () ->
        let _, lines = Trace.capture (fun () -> infer_fixture "crossing_caps_annotated") in
        assert_has_line ~msg:"expected attempt=split"
          (fun l -> InvarGenTTest.contains l "TRACE num_abd " &&
                    InvarGenTTest.contains l "attempt=split " &&
                    InvarGenTTest.contains l "round_int=false " && has_time l) lines);

    "witness preference reports the promoted source inequality" >:: (fun () ->
        let source = InvarGenTTest.bounded_witness "min(y,1 + -y) ≤ 0" "x ≤ 1/4 ∧ _" in
        let _, lines = Trace.capture (fun () -> InvarGenTTest.infer_source source) in
        let is_source_row line =
          (* Match the complete event. Solver output and other trace lines
             do not identify a candidate displacement. *)
          try Scanf.sscanf line
                "TRACE num_abd witness-order source=[-1*x%u+ 1*x%u + 0 ≤ 0] displaced=[-1*x%u + 1/4 ≤ 0]%!"
                (fun witness key displaced -> witness <> key && displaced = witness)
          with Scanf.Scan_failure _ | End_of_file -> false in
        assert_has_line ~msg:"expected the source inequality to move ahead of a derived bound"
          is_source_row lines);

    "witness preference is quiet when the source inequality already leads" >:: (fun () ->
        (* This input reaches the witness-sharing arm of [NumAbdSimple.abd_simple]
           with the source candidate already first. Widen the witness-order
           guard to fire on a source head too, and this test fails. The
           emitted source and displaced rows are then the same inequality,
           [1*x7+ -1*x11 + -1/2 ≤ 0]. *)
        let source = InvarGenTTest.bounded_witness "min(y,1 + -y) ≤ 0" "1 ≤ x" in
        let _, lines = Trace.capture (fun () -> InvarGenTTest.infer_source source) in
        assert_has_line ~msg:"expected numeric abduction to run"
          (starts_with "TRACE num_abd ") lines;
        assert_bool ("no row should be displaced; trace was:\n" ^ String.concat "\n" lines)
          (not (List.exists (starts_with "TRACE num_abd witness-order ") lines)));

    "unsplit-fallback and postcondition restart are recorded" >:: (fun () ->
        let _, lines = Trace.capture (fun () -> infer_fixture "moving_floor_rising_test") in
        assert_has_line ~msg:"expected main-site unsplit-fallback"
          (fun l -> InvarGenTTest.contains l "TRACE num_abd " &&
                    InvarGenTTest.contains l "site=main " &&
                    InvarGenTTest.contains l "attempt=unsplit-fallback " &&
                    InvarGenTTest.contains l "round_int=false " &&
                    InvarGenTTest.contains l "retry_used=" &&
                    InvarGenTTest.contains l "retry_limit=" && has_time l) lines;
        assert_has_line ~msg:"expected paired num_retry line for unsplit-fallback"
          (fun l -> starts_with "TRACE num_retry kind=unsplit-fallback used=" l &&
                    InvarGenTTest.contains l " exhausted=false " && has_time l) lines;
        assert_has_line ~msg:"expected postcond-site numeric abduction line"
          (fun l -> InvarGenTTest.contains l "TRACE num_abd " &&
                    InvarGenTTest.contains l "site=postcond " && has_time l) lines;
        assert_has_line ~msg:"expected restart pass tag"
          (fun l -> starts_with "TRACE pass " l &&
                    InvarGenTTest.contains l " restart " && has_time l) lines);

    "local constant retry attempt is recorded" >:: (fun () ->
        let _, lines = Trace.capture (fun () ->
            InvarGenTTest.infer_source local_const_source) in
        assert_has_line ~msg:"expected attempt=const-retry-local/..."
          (fun l -> InvarGenTTest.contains l "TRACE num_abd " &&
                    InvarGenTTest.contains l "attempt=const-retry-local/" &&
                    InvarGenTTest.contains l "round_int=false " &&
                    InvarGenTTest.contains l "retry_used=" &&
                    InvarGenTTest.contains l "retry_limit=" && has_time l) lines;
        assert_has_line ~msg:"expected paired num_retry line for local constant retry"
          (fun l -> starts_with "TRACE num_retry kind=const-retry-local used=" l &&
                    InvarGenTTest.contains l " exhausted=false " && has_time l) lines);

    "global constant retry attempt is recorded" >:: (fun () ->
        let _, lines = Trace.capture (fun () ->
            InvarGenTTest.infer_source global_const_source) in
        assert_has_line ~msg:"expected attempt=const-retry-global/..."
          (fun l -> InvarGenTTest.contains l "TRACE num_abd " &&
                    InvarGenTTest.contains l "attempt=const-retry-global/" &&
                    InvarGenTTest.contains l "round_int=false " &&
                    InvarGenTTest.contains l "retry_used=" &&
                    InvarGenTTest.contains l "retry_limit=" && has_time l) lines;
        assert_has_line ~msg:"expected paired num_retry line for global constant retry"
          (fun l -> starts_with "TRACE num_retry kind=const-retry-global used=" l &&
                    InvarGenTTest.contains l " exhausted=false " && has_time l) lines);

    "keep-dead retry preserves retry usage on TRACE num_abd and TRACE num_retry" >:: (fun () ->
        let numeric_formula = NumLogicTest.numeric_formula in
        let split_branch =
          true, [], numeric_formula "0=min(i, 1 + -i) ∧ 0<=j", numeric_formula "i<=j" in
        let branches =
          [split_branch;
           split_branch;
           true, [], numeric_formula "0<=i ∧ i<=2", numeric_formula "j<=0"] in
        let public = Defs.vars_of_list
            (List.map (fun v -> Defs.VNam (Defs.Int_sort, v)) ["i"; "j"]) in
        let q = {NumLogicTest.q with cmp_v = (fun _ _ -> Defs.Same_params);
                                     uni_v = (fun _ -> false)} in
        let call : Invargent_search.Sort.abd_call = {
          bvs = public;
          rigid_params = Defs.VarSet.empty; under_contract = false;
          xbvs = [];
          orig_ren = Hashtbl.create 4;
          b_of_v = Fun.id;
          upward_of = q.upward_of;
          nonparam_vars = Defs.VarSet.empty;
          allow_fractional = (fun _ -> false);
          round = 0;
          trace_site = "main";
          recover_caller = false;
          dissociate = false;
          any_negatives = false;
          neg_before_abd = false; settle_types = Fun.id;
        } in
        let res, lines =
          Trace.capture (fun () ->
              SearchWiring.Native_num_sort.abd
                ~settings:(SearchWiring.settings_of_globals ())
                q call ~discard:[] ~negatives:[] branches) in
        (match res with
         | Ok _ -> ()
         | Error (exn, _) -> assert_failure ("unexpected abd failure: " ^ Printexc.to_string exn));
        assert_has_line ~msg:"expected +keep-dead num_abd line carrying retry usage"
          (fun l -> InvarGenTTest.contains l "TRACE num_abd " &&
                    InvarGenTTest.contains l "+keep-dead " &&
                    InvarGenTTest.contains l "round_int=false " &&
                    InvarGenTTest.contains l "retry_used=" &&
                    InvarGenTTest.contains l "retry_limit=" && has_time l) lines;
        assert_has_line ~msg:"expected keep-dead num_retry summary line"
          (fun l -> starts_with "TRACE num_retry kind=keep-dead used=" l &&
                    InvarGenTTest.contains l " exhausted=false " && has_time l) lines);

    "rounded integer retry records round_int and retry-pool consumption" >:: (fun () ->
        let div2_decls = {|
external let div2 : ∀n. Integer n → ∃k[2 k ≤ n ∧ n ≤ 2 k + 1]. Integer k =
  "fun n -> let q = n / 2 in if n mod 2 < 0 then q - 1 else q"
external let same : ∀k. Integer k → Integer k → Bool = "fun a b -> a = b"
|} in
        let passing_source = div2_decls ^ {|
let rec agree2 : ∀n. Integer n → Bool =
  fun n ->
    if n <= 0 then (let k = div2 n in let j = div2 n in same k j)
    else if n <= 5 then (let k = div2 n in let j = div2 n in same k j)
    else (let k = div2 n in let j = div2 n in same k j)
|} in
        let failing_source = {|
external let eq_zero : ∀n[n = 0]. Integer n → Bool = "fun n -> n = 0"
external let any : ∀n. Integer n → ∃k. Integer k = "fun n -> n"
let bad : ∀n. Integer n → Bool = fun n -> let k = any n in eq_zero k
|} in
        let parse_num_retry line =
          try
            Some (Scanf.sscanf line
                    "TRACE num_retry kind=%s used=%d limit=%d exhausted=%b t=%s"
                    (fun chk u l exh _ -> chk, u, l, exh))
          with Scanf.Scan_failure _ | End_of_file -> None in
        (* 1. Succeeding rounded retry reports round_int=true and retry pool usage
           on both TRACE num_abd and the closing TRACE num_retry line. *)
        let _, pass_lines = Trace.capture (fun () ->
            InvarGenTTest.infer_source passing_source) in
        let default_limit = min !GuardBudget.abd_timeout_count !SearchConfig.num_abd_candidates_count in
        assert_has_line ~msg:"expected answering rounded num_abd with retry pool usage"
          (fun l -> InvarGenTTest.contains l "TRACE num_abd " &&
                    InvarGenTTest.contains l "round_int=true " &&
                    InvarGenTTest.contains l "retry_used=" &&
                    InvarGenTTest.contains l (Printf.sprintf "retry_limit=%d " default_limit) &&
                    has_time l) pass_lines;
        assert_has_line ~msg:"expected non-exhausted abd.rounded_retry summary line"
          (fun l -> match parse_num_retry l with
             | Some ("abd.rounded_retry", used, limit, false) ->
               used > 0 && used <= limit && limit = default_limit && has_time l
             | _ -> false) pass_lines;
        (* 2. Non-exhausted failing rounded retry emits neither answering num_abd
           with round_int=true nor num_limit, yet still reports its pool use. *)
        let fail_outcome, fail_lines = Trace.capture (fun () ->
            try ignore (InvarGenTTest.infer_source failing_source); `Ok
            with Terms.NoAnswer _ | Terms.Suspect _ | Terms.Contradiction _ -> `Rejected) in
        assert_equal `Rejected fail_outcome;
        assert_bool "failing rounded retry must not emit an answering round_int=true line"
          (not (List.exists (fun l ->
               InvarGenTTest.contains l "TRACE num_abd " &&
               InvarGenTTest.contains l "round_int=true ") fail_lines));
        assert_bool "failing rounded retry did not exhaust its pool"
          (not (List.exists (fun l ->
               InvarGenTTest.contains l "TRACE num_limit check=abd.rounded_retry ") fail_lines));
        assert_has_line ~msg:"expected closing abd.rounded_retry line on non-exhausted failure"
          (fun l -> match parse_num_retry l with
             | Some ("abd.rounded_retry", used, limit, false) ->
               used > 0 && used < limit && limit = default_limit && has_time l
             | _ -> false) fail_lines;
        (* 3. Exhausted rounded retry reports exhausted=true with used=limit. *)
        let saved_timeout = !GuardBudget.abd_timeout_count in
        let exh_outcome, exh_lines =
          Fun.protect ~finally:(fun () -> GuardBudget.abd_timeout_count := saved_timeout) (fun () ->
              GuardBudget.abd_timeout_count := 20;
              Trace.capture (fun () ->
                  try ignore (InvarGenTTest.infer_source passing_source); `Ok
                  with Terms.NoAnswer _ | Terms.Suspect _ -> `Rejected)) in
        assert_equal `Rejected exh_outcome;
        assert_has_line ~msg:"expected exhausted abd.rounded_retry summary line"
          (fun l -> match parse_num_retry l with
             | Some ("abd.rounded_retry", 20, 20, true) -> has_time l
             | _ -> false) exh_lines);

    "timeout records the last pass reached before stopping" >:: (fun () ->
        let saved = !SearchConfig.iterations_timeout in
        let outcome, lines =
          Fun.protect ~finally:(fun () -> SearchConfig.iterations_timeout := saved) (fun () ->
              SearchConfig.iterations_timeout := 2;
              Trace.capture (fun () ->
                  try ignore (infer_fixture "binomial_heap"); `Ok
                  with Terms.NoAnswer (_, msg, _, _) -> `NoAnswer msg)) in
        assert_equal (`NoAnswer "Answers do not converge") outcome;
        assert_has_line ~msg:"expected solve timeout at pass 2"
          (fun l -> starts_with "TRACE solve timeout pass=2 " l && has_time l) lines);

    "direct-cycle bindings emit an item line before cycle inference" >:: (fun () ->
        let _, lines = Trace.capture (fun () -> infer_fixture "word_guard_cycle") in
        assert_has_line ~msg:"expected item node" ((=) "TRACE item node") lines;
        assert_has_line ~msg:"expected item shear" ((=) "TRACE item shear") lines);

    "negative abduction trace reports selected proposals and drop outcomes" >:: (fun () ->
        let _, lines = Trace.capture (fun () -> infer_fixture "state_dependent_interval") in
        assert_has_line ~msg:"expected no spurious proposal on pass 2"
          (fun l -> starts_with "TRACE neg_num pass=2 " l &&
                    InvarGenTTest.contains l "stage=search " &&
                    InvarGenTTest.contains l "live=0 dead=1 " &&
                    InvarGenTTest.contains l "kept=[] " &&
                    InvarGenTTest.contains l "dropped=[] " &&
                    has_time l) lines;
        assert_bool
          ("state_dependent_interval must not emit any proposal for dead guards:\n" ^
           String.concat "\n" lines)
          (List.for_all (fun l ->
               not (starts_with "TRACE neg_num " l &&
                    InvarGenTTest.contains l "live=0 dead=1 ") ||
               (InvarGenTTest.contains l "kept=[] " &&
                InvarGenTTest.contains l "dropped=[] ")) lines);
        let drop_source =
          "let f = fun s -> match s with x when x <= 0 -> assert false | x when x <= 1 -> assert false | _ -> 0\n" in
        let _, lines = Trace.capture (fun () ->
            InvarGenTTest.infer_source drop_source) in
        assert_has_line ~msg:"expected dropped redundant proposal at search stage"
          (fun l -> starts_with "TRACE neg_num pass=1 " l &&
                    InvarGenTTest.contains l "stage=search " &&
                    InvarGenTTest.contains l "live=2 dead=0 " &&
                    InvarGenTTest.contains l "dropped=[" &&
                    not (InvarGenTTest.contains l "dropped=[] ") &&
                    has_time l) lines;
        assert_has_line ~msg:"expected answer-stage revalidation line for live guards"
          (fun l -> starts_with "TRACE neg_num pass=1 " l &&
                    InvarGenTTest.contains l "stage=answer " &&
                    InvarGenTTest.contains l "live=2 dead=0 " &&
                    InvarGenTTest.contains l "dropped=[] " &&
                    has_time l) lines;
        let source =
          "external let need : ∀i,k[min(k, i) ≤ 0 ∧ 1 ≤ k]. Integer i → Bool = \"fun i -> assert (i <= 0); true\"\n" ^
          "let f = fun s -> let y = need s in (match s with x when 1 <= x -> assert false | _ -> y)\n" in
        let _, lines = Trace.capture (fun () ->
            InvarGenTTest.infer_source source) in
        assert_has_line ~msg:"expected dead guard to skip negation_elim at search stage"
          (fun l -> starts_with "TRACE neg_num pass=1 " l &&
                    InvarGenTTest.contains l "stage=search " &&
                    InvarGenTTest.contains l "live=0 dead=1 " &&
                    InvarGenTTest.contains l "kept=[] " &&
                    InvarGenTTest.contains l "dropped=[] " &&
                    has_time l) lines;
        assert_bool "dead guard alone must not trigger answer-stage hint revalidation"
          (not (List.exists (fun l ->
               starts_with "TRACE neg_num " l &&
               InvarGenTTest.contains l "stage=answer ") lines));
        InvarGenTTest.assert_scheme "∀n[n ≤ 0]. Integer n → Bool" "f" source;
        let _, lat_lines = Trace.capture (fun () -> infer_fixture "lattice_guard") in
        assert_has_line ~msg:"expected lattice_guard to classify guard as dead with no proposal"
          (fun l -> starts_with "TRACE neg_num pass=1 " l &&
                    InvarGenTTest.contains l "stage=search " &&
                    InvarGenTTest.contains l "live=0 dead=1 " &&
                    InvarGenTTest.contains l "kept=[] " &&
                    InvarGenTTest.contains l "dropped=[] " &&
                    has_time l) lat_lines;
        assert_bool
          ("lattice_guard must not emit conflicting dead-guard proposals:\n" ^
           String.concat "\n" lat_lines)
          (List.for_all (fun l ->
               not (starts_with "TRACE neg_num " l &&
                    InvarGenTTest.contains l "live=0 dead=1 ") ||
               (InvarGenTTest.contains l "kept=[] " &&
                InvarGenTTest.contains l "dropped=[] ")) lat_lines);
        assert_has_line ~msg:"expected zero separator rows on lattice_guard dead guard"
          (fun l -> starts_with "TRACE guard_work " l &&
                    InvarGenTTest.contains l " separator=0 " &&
                    has_time l) lat_lines);

    "integer-impossible guards settle on the first solve (#321)" >:: (fun () ->
        List.iter (fun file ->
            let _, lines = Trace.capture (fun () -> infer_fixture file) in
            let solves = List.filter (starts_with "TRACE solve ") lines in
            assert_equal ~msg:file ~printer:string_of_int 1 (List.length solves);
            assert_has_line ~msg:file (starts_with "TRACE solve converged pass=2 ") solves)
          ["lattice_guard"; "fractional_guard_result"; "joint_native_guard"]);

    "guarded search trace separates separator rows, candidate validations, and attempts" >:: (fun () ->
        let saved_timeout = !GuardBudget.abd_timeout_count in
        let _, lines =
          Fun.protect ~finally:(fun () -> GuardBudget.abd_timeout_count := saved_timeout) (fun () ->
              GuardBudget.abd_timeout_count := 40;
              Trace.capture (fun () -> infer_fixture "moving_native_menu")) in
        let line, (used, limit, sep, sep_lim, validate, cands, prep, other, stops) =
          parse_guard_work lines in
        assert_equal ~printer:string_of_int 8_000_000 limit;
        assert_equal ~printer:string_of_int used (sep + validate + cands + prep + other);
        assert_bool ("expected positive separator rows: " ^ line) (sep > 0);
        assert_bool ("expected positive validation rows: " ^ line) (validate > 0);
        assert_bool ("expected positive candidate attempts: " ^ line) (cands > 0);
        assert_bool ("expected positive candidate prep: " ^ line) (prep > 0);
        assert_equal ~printer:string_of_int 0 sep_lim;
        assert_equal ~printer:string_of_int 0 stops;
        (* The totals run across the item's solves and end within the summary's. *)
        let attempts = List.filter (fun l ->
            starts_with "TRACE solve " l || starts_with "TRACE num_retry " l) lines in
        let totals = List.map running_total attempts in
        assert_bool "expected both retry pools and solves"
          (List.exists (starts_with "TRACE num_retry ") attempts &&
           List.length (List.filter (starts_with "TRACE solve ") attempts) > 1);
        assert_equal ~msg:"totals never fall" ~printer:(fun l ->
            String.concat " " (List.map string_of_int l))
          (List.sort compare totals) totals;
        assert_bool "expected later attempts to add work"
          (List.hd totals > 0 && List.hd totals < List.nth totals (List.length totals - 1));
        assert_bool "expected the last total within the item's"
          (List.for_all (fun total -> total <= used) totals);
        let saved_work = !GuardBudget.guard_abduction_work in
        let outcome, exh_lines =
          Fun.protect ~finally:(fun () -> GuardBudget.guard_abduction_work := saved_work) (fun () ->
              GuardBudget.guard_abduction_work := 0;
              Trace.capture (fun () ->
                  try ignore (infer_fixture "joint_native_guard"); `Ok
                  with Terms.NoAnswer (_, msg, _, _) -> `NoAnswer msg)) in
        assert_equal (`NoAnswer NumDefs.guard_search_limit_msg) outcome;
        assert_has_line ~msg:"expected guarded_abduction.work limit line"
          (fun l -> InvarGenTTest.contains l "TRACE num_limit check=guarded_abduction.work used=0 limit=0 ")
          exh_lines;
        let _, (used0, limit0, sep0, _, val0, cand0, prep0, other0, _) =
          parse_guard_work exh_lines in
        assert_equal ~printer:string_of_int 0 used0;
        assert_equal ~printer:string_of_int 0 limit0;
        assert_equal ~printer:string_of_int 0 (sep0 + val0 + cand0 + prep0 + other0));

    "whole-solve retry reports the work its first attempt spent (#1168)" >:: (fun () ->
        let saved_drop = !OCaml.drop_assert_false in
        let outcome, lines =
          Fun.protect ~finally:(fun () -> OCaml.drop_assert_false := saved_drop) (fun () ->
              OCaml.drop_assert_false := false;
              Trace.capture (fun () ->
                  try ignore (infer_fixture "fixed_result_input"); `Ok
                  with Terms.NoAnswer _ | Terms.Contradiction _ | Terms.Suspect _ -> `Rejected)) in
        assert_equal `Rejected outcome;
        match List.filter (starts_with "TRACE solve ") lines with
        | retry :: ending :: _ ->
          assert_bool ("expected a retry first: " ^ retry)
            (starts_with "TRACE solve retry=earlier_guard_schedule " retry);
          let first = running_total retry and both = running_total ending in
          assert_bool (Printf.sprintf "expected work in both attempts: %d, then %d" first both)
            (0 < first && first < both)
        | _ -> assert_failure "expected a retry and the end of its solve");

    "guarded search caps repeated separator row limits (#251)" >:: (fun () ->
        (* After #245 skips [negation_elim] on proven-dead guards, [lattice_guard]
           no longer enters [sparse_separating_guard]; [separated_result_keys]
           below still exercises the live-guard separator row-limit cap. *)
        let _, lat_lines = Trace.capture (fun () -> infer_fixture "lattice_guard") in
        let sep_lim_lines = List.filter (fun l ->
            InvarGenTTest.contains l "TRACE num_limit check=guarded_abduction.separators ")
            lat_lines in
        assert_equal ~printer:string_of_int 0 (List.length sep_lim_lines);
        let _, (used, _, sep, sep_lim, validate, cands, prep, other, stops) =
          parse_guard_work lat_lines in
        assert_equal ~printer:string_of_int used (sep + validate + cands + prep + other);
        assert_equal ~printer:string_of_int 0 sep;
        assert_equal ~printer:string_of_int 0 sep_lim;
        assert_equal ~printer:string_of_int 0 stops;
        let outcome, sep_lines =
          Trace.capture (fun () ->
              try ignore (infer_fixture "separated_result_keys"); `Ok
              with Terms.Contradiction (Defs.Num_sort, msg, _, _) -> `Contra msg) in
        assert_equal (`Contra Infer.unavailable_key_msg) outcome;
        let rej_lim_lines = List.filter (fun l ->
            InvarGenTTest.contains l "TRACE num_limit check=guarded_abduction.separators used=4 limit=4 ")
            sep_lines in
        assert_equal ~printer:string_of_int 1 (List.length rej_lim_lines);
        let _, (_, _, _, sep_lim2, _, _, _, _, stops2) = parse_guard_work sep_lines in
        assert_equal ~printer:string_of_int 4 sep_lim2;
        assert_equal ~printer:string_of_int 0 stops2);

    "answers-only trace labels flexible diagnostic re-solves" >:: (fun () ->
        let source = {|
lattice A, B
datatype Cap : lattice
external let need_a : ∀e[A ≤ e]. Cap e → Bool = "fun _ -> true"
let rec outer : ∀e[e ≤ A]. Cap e → Cap e = fun x ->
  let rec inner : ∀f[f ≤ e]. Cap f → Cap f = fun y -> let _ = need_a y in y in x
|} in
        let primary = "TRACE item outer" in
        let diagnostic = "TRACE item outer diagnostic_retry=flexible" in
        let is_item = starts_with "TRACE item " in
        let check_trace expected_headers lines =
          assert_equal ~printer:(String.concat "\n") expected_headers
            (List.filter is_item lines);
          let retry_answers =
            match List.drop_while ((<>) diagnostic) lines with
            | _ :: rest -> List.take_while (fun line -> not (is_item line)) rest
            | [] -> assert_failure "expected diagnostic item header" in
          assert_has_line ~msg:"expected a predicate answer under the diagnostic header"
            (starts_with "TRACE answer ") retry_answers;
          List.iter (fun line ->
              assert_bool ("unexpected answers-only trace line: " ^ line)
                (is_item line || starts_with "TRACE answer " line)) lines in
        let _, lines = Trace.capture ~search:false ~answers:true (fun () ->
            match InvarGenTTest.infer_source source with
            | exception Defs.Report_toplevel (msg, _) ->
              assert_bool msg (InvarGenTTest.contains msg "f = A");
              assert_bool msg (InvarGenTTest.contains msg "e = A")
            | _ -> assert_failure "expected rigid contract refusal") in
        check_trace [primary; diagnostic] lines;
        let holes = ref [] in
        let _, lines = Trace.capture ~search:false ~answers:true (fun () ->
            Terms.reset_state ();
            Infer.reset_state ();
            let program =
              InvarGenT.parse (Lexing.from_string (source ^ "let later = fun x -> ?\n")) in
            let on_holes reports = holes := List.map (fun r -> r.Holes.item) reports in
            match InvarGenTTest.infer_program ~on_holes ~on_written_schemes:ignore program with
            | exception (Terms.NoAnswer _ | Terms.Contradiction _) -> ()
            | _ -> assert_failure "expected deferred rigid refusal") in
        assert_equal ~printer:(String.concat "\n") ["later"] !holes;
        check_trace [primary; diagnostic; "TRACE item later"] lines;
        (* The run that confirms a guard hole's claim is not a retry (#1200). *)
        let guard_items ?(needs = "") bound =
          let source =
            "external need_pos : ∀k[1 ≤ k]. Integer k → ()\n\
             let outer : ∀n. Integer n → () = fun x -> assert num (if ? then (" ^ needs
            ^ "4) else 4) <= " ^ bound ^ "; ()\n" in
          let _, lines = Trace.capture ~search:false ~answers:true (fun () ->
              InvarGenTTest.refused_guard_reports source) in
          List.filter is_item lines in
        List.iter (fun bound ->
            assert_equal ~msg:bound ~printer:(String.concat "\n")
              [primary; "TRACE item outer guard_confirmation"] (guard_items bound))
          ["5"; "3"];
        (* So does the run that tries an edit, and an edit that the report
           withholds by itself has none (#1199). *)
        let needs = "need_pos x; " in
        assert_equal ~printer:(String.concat "\n")
          [primary; "TRACE item outer guard_confirmation"] (guard_items ~needs "5");
        assert_equal ~printer:(String.concat "\n") [primary] (guard_items ~needs "3");
        (* Nor is a branch's own definition a reason to ask inference when the
           checker, which has the last word, is off (#1155). *)
        let own checked =
          let enabled = !Checker.enabled in
          Fun.protect ~finally:(fun () -> Checker.enabled := enabled) (fun () ->
              Checker.enabled := checked;
              let _, lines = Trace.capture ~search:false ~answers:true (fun () ->
                  InvarGenTTest.guard_reports
                    "let outer x = let rec g k = if ? then g (k - 1) + 1 \
                     else (let rec h j = j in h k) in g x\n") in
              List.filter is_item lines) in
        assert_equal ~printer:(String.concat "\n")
          [primary; "TRACE item outer guard_confirmation"] (own true);
        assert_equal ~printer:(String.concat "\n") [primary] (own false));

    "per-pass answer trace prints proposed preconditions and postconditions" >:: (fun () ->
        let strip_time line =
          assert_bool ("answer line must end with time: " ^ line) (has_time line);
          let idx = String.rindex line ' ' in
          String.sub line 0 idx in
        (* 1. Answers-only trace prints item headers, pass-level tags, and one-line
              pre/post answers without -trace pass or abduction lines. *)
        let _, ans_lines = Trace.capture ~search:false ~answers:true (fun () ->
            infer_fixture "moving_floor_rising_test") in
        assert_has_line ~msg:"expected item climb under answers-only trace"
          ((=) "TRACE item climb") ans_lines;
        assert_has_line ~msg:"expected pass 0 precondition answer"
          (fun l -> starts_with "TRACE answer pass=0 kind=pre X" l &&
                    InvarGenTTest.contains l " = " &&
                    InvarGenTTest.contains l "δ = " &&
                    has_time l) ans_lines;
        assert_has_line ~msg:"expected pass 0 empty postcondition printed as true"
          (fun l -> starts_with "TRACE answer pass=0 kind=post X" l &&
                    InvarGenTTest.contains l " = true " &&
                    has_time l) ans_lines;
        assert_has_line ~msg:"expected pass 1 postcondition answer with δ'"
          (fun l -> starts_with "TRACE answer pass=1 kind=post X" l &&
                    InvarGenTTest.contains l "δ' = " &&
                    has_time l) ans_lines;
        assert_has_line ~msg:"expected pass 2 precondition answer with numeric bound"
          (fun l -> starts_with "TRACE answer pass=2 kind=pre X" l &&
                    InvarGenTTest.contains l "≤" &&
                    has_time l) ans_lines;
        assert_has_line ~msg:"expected restart tag on restarted pass answer"
          (fun l -> starts_with "TRACE answer pass=" l &&
                    InvarGenTTest.contains l " restart kind=pre X" &&
                    has_time l) ans_lines;
        assert_bool "answers-only trace must not emit TRACE pass lines"
          (not (List.exists (starts_with "TRACE pass ") ans_lines));
        assert_bool "answers-only trace must not emit TRACE num_abd lines"
          (not (List.exists (starts_with "TRACE num_abd ") ans_lines));
        assert_bool "answers-only trace must not emit TRACE solve lines"
          (not (List.exists (starts_with "TRACE solve ") ans_lines));
        List.iter (fun l ->
            if starts_with "TRACE answer " l then (
              assert_bool ("answer line must stay on one line: " ^ l)
                (not (String.contains l '\n'));
              assert_bool ("answer line must end with time: " ^ l) (has_time l)))
          ans_lines;
        (* 2. Pin exact pass-by-pass content on the guarded bsearch precondition
              chain (#247): with [hidden_witness_bounds] off, extract the fresh
              predicate id and parameter names from pass 0 and assert the exact
              body (minus t=) on passes 1, 2, and 11; by default the same source
              converges to the inductive signature. *)
        let bsearch_chain_source = {|
datatype Array : type * int
external let array_get :
  ∀n, k, a [0≤k ∧ k+1≤n]. Array (a, n) → Integer k → a = "fun a b -> Array.get a b"
datatype LinOrder
datacons LE : LinOrder
datacons GT : LinOrder
datacons EQ : LinOrder
external let compare : ∀a. a → a → LinOrder =
  "fun a b -> let c = Stdlib.compare a b in if c < 0 then LE else if c > 0 then GT else EQ"
external let equal : ∀a. a → a → Bool = "fun a b -> a = b"
external let div2 : ∀n. Integer n → ∃k[2 k ≤ n ∧ n ≤ 2 k + 1]. Integer k =
  "fun x -> if x < 0 && x mod 2 <> 0 then x / 2 - 1 else x / 2"
datatype Answer : type
datacons NotFound : ∀a. Answer a
datacons Found : ∀a. a ⟶ Answer a
let rec look key vec lo hi =
  if lo <= hi then
    let m = div2 (hi + lo) in
    if lo <= m then
      let x = array_get vec m in
      match compare key x with
        | LE -> look key vec lo (m + (-1))
        | GT -> look key vec (m + 1) hi
        | EQ -> if equal key x then Found x else NotFound
    else assert false
  else NotFound
|} in
        let bsearch_outcome, chain_lines =
          Strategy.without ["hidden_witness_bounds"] (fun () ->
              Trace.capture ~search:false ~answers:true (fun () ->
                  try ignore (InvarGenTTest.infer_source bsearch_chain_source); `Ok
                  with Terms.NoAnswer (_, msg, _, _) -> `NoAnswer msg)) in
        assert_equal (`NoAnswer "Answers do not converge") bsearch_outcome;
        let pass0 =
          List.find (starts_with "TRACE answer pass=0 kind=pre X") chain_lines
          |> strip_time in
        let pred_id, hi, lo, len, elem =
          Scanf.sscanf pass0
            "TRACE answer pass=0 kind=pre X%d = ∃%[^,], %[^,], %[^,], %[^.]. δ = (%[^ ] → Array (%[^,], %[^)]) → Integer %[^ ] → Integer %[^ ] → Answer %[^)])"
            (fun id hi lo len elem e1 e2 len2 lo2 hi2 e3 ->
               assert_equal ~printer:(fun s -> s) elem e1;
               assert_equal ~printer:(fun s -> s) elem e2;
               assert_equal ~printer:(fun s -> s) elem e3;
               assert_equal ~printer:(fun s -> s) len len2;
               assert_equal ~printer:(fun s -> s) lo lo2;
               assert_equal ~printer:(fun s -> s) hi hi2;
               id, hi, lo, len, elem) in
        let expected_prefix pass =
          Printf.sprintf
            "TRACE answer pass=%d kind=pre X%d = ∃%s, %s, %s, %s. δ = (%s → Array (%s, %s) → Integer %s → Integer %s → Answer %s)"
            pass pred_id hi lo len elem elem elem len lo hi elem in
        let find_pass pass =
          let prefix = Printf.sprintf "TRACE answer pass=%d kind=pre X%d = " pass pred_id in
          List.find (starts_with prefix) chain_lines |> strip_time in
        assert_equal ~printer:(fun s -> s)
          (Printf.sprintf "%s ∧ (1/2) %s + (1/2) %s + 1 ≤ %s ∧ 0 ≤ %s"
             (expected_prefix 1) hi lo len lo)
          (find_pass 1);
        assert_equal ~printer:(fun s -> s)
          (Printf.sprintf "%s ∧ (3/4) %s + (1/4) %s + (3/2) ≤ %s ∧ (1/2) %s + (1/2) %s + 1 ≤ %s ∧ 0 ≤ %s"
             (expected_prefix 2) hi lo len hi lo len lo)
          (find_pass 2);
        assert_equal ~printer:(fun s -> s)
          (Printf.sprintf "%s ∧ (2047/2048) %s + (1/2048) %s + (2047/1024) ≤ %s ∧ (1/2) %s + (1/2) %s + 1 ≤ %s ∧ 0 ≤ %s"
             (expected_prefix 11) hi lo len hi lo len lo)
          (find_pass 11);
        InvarGenTTest.assert_scheme ~check:true
          "∀i, k, n, a[n + 1 ≤ i ∧ 0 ≤ k]. a → Array (a, i) → Integer k → Integer n → Answer a"
          "look" bsearch_chain_source;
        (* 3. Combined trace interleaves pass and answer lines; non-converging
              runs still report every pass reached before stopping. *)
        let saved = !SearchConfig.iterations_timeout in
        let outcome, both_lines =
          Fun.protect ~finally:(fun () -> SearchConfig.iterations_timeout := saved) (fun () ->
              SearchConfig.iterations_timeout := 2;
              Trace.capture ~answers:true (fun () ->
                  try ignore (infer_fixture "binomial_heap"); `Ok
                  with Terms.NoAnswer (_, msg, _, _) -> `NoAnswer msg)) in
        assert_equal (`NoAnswer "Answers do not converge") outcome;
        assert_has_line ~msg:"expected pass 2 line under combined trace"
          (fun l -> starts_with "TRACE pass 2 " l && has_time l) both_lines;
        assert_has_line ~msg:"expected pass 2 answer before timeout"
          (fun l -> starts_with "TRACE answer pass=2 kind=pre X" l &&
                    InvarGenTTest.contains l "δ = " &&
                    has_time l) both_lines;
        assert_has_line ~msg:"expected solve timeout line under combined trace"
          (fun l -> starts_with "TRACE solve timeout pass=2 " l && has_time l) both_lines);

    "trace_joint_stop prints limit=unbounded for max_int and numeric limit otherwise" >:: (fun () ->
        let settings = SearchWiring.settings_of_globals () in
        let (), lines = Trace.capture (fun () ->
            settings.Invargent_search.Settings.on_joint_stop
              { Invargent_search.JointAbd.sort = Defs.Lattice_sort;
                fails = 0;
                limit = max_int;
                probe = Invargent_search.JointAbd.Not_run };
            settings.Invargent_search.Settings.on_joint_stop
              { Invargent_search.JointAbd.sort = Defs.Order_sort;
                fails = 3;
                limit = 10;
                probe = Invargent_search.JointAbd.Resolved }) in
        assert_equal ~printer:(String.concat "\n")
          [
            "TRACE joint sort=lattice fails=0 limit=unbounded probe=not-run";
            "TRACE joint sort=order fails=3 limit=10 probe=resolved";
          ]
          lines);
  ]
