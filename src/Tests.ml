open OUnit

let subsuites =
  [TermsTest.tests; InferTest.tests;
   OrderLogicTest.tests; OrderSortTest.tests; LatticeLogicTest.tests; LatticeSortTest.tests; NumLogicTest.tests; RationalSimplexTest.tests; NumSortTest.tests;
   TermAbdTest.tests; TermDisjElimTest.tests;
   SearchSolveTest.tests; SearchTest.tests; InvarGenTTest.tests; HoleFillTest.tests; GuardFillTest.tests;
   CheckerTest.tests; HornTest.tests; InterfaceTest.tests; OrPatternTest.tests; WhenGuardTest.tests; ExportFormsTest.tests; DatatypeInvariantTest.tests; RecordTest.tests;
   SameProgramTest.tests;
   StrategyTest.tests; ProposerTest.tests; TraceTest.tests]

(* ounit2 counts a todo case as a failure, so todo cases become skips with
   their reason kept. Each non-skipped case prints its wall time, OCaml CPU
   time, and checker wall time so slow phases show up in CI logs.
   [InvarGenT.process_file] leaves [Defs.current_file_name] set, and a later
   case in the shard would print that name in its locations, so each case
   gives back the name it found. *)
let rec prepare labels = function
  | TestCase f ->
    let name = String.concat ":" (List.rev labels) in
    TestCase (fun () ->
        let wall0 = Unix.gettimeofday () in
        let cpu0 = Sys.time () in
        let check0 = Checker.stats.Checker.time in
        let skipped = ref false in
        let file = !Defs.current_file_name in
        let report_time () =
          if not !skipped then (
            let wall = Unix.gettimeofday () -. wall0 in
            let cpu = Sys.time () -. cpu0 in
            let check = Checker.stats.Checker.time -. check0 in
            Format.print_flush ();
            Printf.printf "[time] %s: wall=%.3fs cpu=%.3fs check=%.3fs\n%!"
              name wall cpu check) in
        Fun.protect ~finally:(fun () ->
            Defs.current_file_name := file;
            report_time ()) (fun () ->
            try f () with
            | OUnitTest.Todo msg ->
              skipped := true;
              skip_if true ("todo: " ^ msg)
            | OUnitTest.Skip _ as exn ->
              skipped := true;
              raise exn))
  | TestList tests -> TestList (List.map (prepare labels) tests)
  | TestLabel (label, test) -> TestLabel (label, prepare (label :: labels) test)

let tests = "InvarGenT" >::: List.map (prepare []) subsuites

(* Return (ounit2 path, stable label name) for every leaf case. The outer
   "InvarGenT" root is omitted from the label name so -only-name InvarGenT
   selects only the fixture sub-suite. *)
let collect_cases suite =
  let rec walk path labels = function
    | OUnitTest.TestCase _ ->
      [OUnitTest.string_of_path path, String.concat ":" (List.rev labels)]
    | OUnitTest.TestList ts ->
      List.concat (List.mapi (fun i t ->
          walk (OUnitTest.ListItem i :: path) labels t) ts)
    | OUnitTest.TestLabel (lbl, t) ->
      let labels = if path = [] then labels else lbl :: labels in
      walk (OUnitTest.Label lbl :: path) labels t in
  walk [] [] suite

let fail_cli msg =
  Printf.eprintf "%s\n%!" msg;
  exit 2

(* Write one header before the shards start appending records. Main.exe
   is the CLI that Dune builds alongside this suite for the parity tally. *)
let init_suite_counts slice =
  match Sys.getenv_opt "INVARGENT_PASS_COUNTS" with
  | None | Some "" -> ()
  | Some _ ->
    let compiler = Filename.concat (Filename.dirname Sys.executable_name) MainExePath.path in
    let selection = match slice with
      | None -> "all"
      | Some (k, n) -> Printf.sprintf "%d/%d" k n in
    let args = Array.append
        [|"python3"; "-B"; TestFixtures.fixture_path "bench" "parity_tally.py";
          "--init-suite-counts"; compiler; MainExePath.sha256; Sys.executable_name;
          string_of_int !Checker.timeout_ms; selection|]
        Sys.argv in
    let pid = Unix.create_process "python3" args Unix.stdin Unix.stdout Unix.stderr in
    if snd (Unix.waitpid [] pid) <> Unix.WEXITED 0 then
      fail_cli "Cannot initialize INVARGENT_PASS_COUNTS."

(* Parse "k/n" with 1 <= k <= n. *)
let parse_slice str =
  match String.split_on_char '/' str with
  | [k; n] ->
    (match int_of_string_opt k, int_of_string_opt n with
     | Some k, Some n when 1 <= k && k <= n -> k, n
     | _ -> fail_cli (Printf.sprintf "Bad slice %S: expected k/n with 1 <= k <= n." str))
  | _ -> fail_cli (Printf.sprintf "Bad slice %S: expected k/n with 1 <= k <= n." str)

(* A copy of OUnitCore.run_test_tt_main (ounit2 2.x) with -only-name,
   -only-exact, -list-names and -slice added; keep it in step with upstream.
   Reads ounit2's options (-runner, -shards, -only-test, -list-test) plus
   -only-name and -only-exact for position-independent selection by substring
   and by full name, and exits 1 when a case fails or errors. Its default runner forks worker processes. *)
let () =
  (* A slower machine needs more time for the same verdicts. *)
  (match Sys.getenv_opt "INVARGENT_CHECK_TIMEOUT_MS" with
   | Some ms -> Checker.timeout_ms := int_of_string ms
   | None -> ());
  (* One worker per processor unless OUNIT_SHARDS or -shards says otherwise;
     ounit2's own default reads /proc/cpuinfo and falls back to 2. *)
  if Sys.getenv_opt "OUNIT_SHARDS" = None then
    Unix.putenv "OUNIT_SHARDS"
      (string_of_int (Domain.recommended_domain_count ()));
  let suite = OUnit.ounit2_of_ounit1 tests in
  let only_test = ref [] in
  let only_name = ref [] in
  let only_exact = ref [] in
  (* CI splits the suite across jobs by setting INVARGENT_TEST_SLICE, which
     `dune test` passes on to the test. *)
  let slice = ref (Option.map parse_slice (Sys.getenv_opt "INVARGENT_TEST_SLICE")) in
  let listing = ref None in
  let extra_specs = [
    "-only-test",
    Arg.String (fun str -> only_test := str :: !only_test),
    "path Run only the selected tests (by ounit2 path).";
    "-only-name",
    Arg.String (fun str -> only_name := str :: !only_name),
    "substring Run only tests whose name contains substring (repeatable).";
    "-only-exact",
    Arg.String (fun str -> only_exact := str :: !only_exact),
    "name Run only the test with this full name (repeatable, adds to -only-name).";
    "-slice",
    Arg.String (fun str -> slice := Some (parse_slice str)),
    "k/n Run the k-th of n slices that together cover the selected tests.";
    "-list-test",
    Arg.Unit (fun () -> listing := Some `Paths),
    " List tests";
    "-list-names",
    Arg.Unit (fun () -> listing := Some `Names),
    " List the selected tests by the full names that -only-exact takes";
  ] in
  let preset =
    match suite with
    | OUnitTest.TestLabel (suite_name, _) -> ["suite_name", suite_name]
    | OUnitTest.TestCase _ | OUnitTest.TestList _ -> [] in
  let conf =
    OUnitConf.load
      ~preset:(OUnitChooser.preset (OUnitRunner.preset preset))
      extra_specs in
  let only_test = List.rev !only_test in
  let only_name = List.rev !only_name in
  let only_exact = List.rev !only_exact in
  let by_name = only_name <> [] || only_exact <> [] in
  if only_name <> [] && only_test <> [] then
    fail_cli "Cannot combine -only-name and -only-test.";
  if only_exact <> [] && only_test <> [] then
    fail_cli "Cannot combine -only-exact and -only-test.";
  if !listing = Some `Names && only_test <> [] then
    fail_cli "Cannot combine -list-names and -only-test.";
  let all_cases = collect_cases suite in
  List.iter (fun pat ->
      if pat = "" then fail_cli "Empty pattern for -only-name.";
      if not (List.exists (fun (_, name) -> Aux.contains name pat) all_cases) then
        fail_cli (Printf.sprintf "No test matches -only-name %S." pat))
    only_name;
  (* Two cases may carry one name; running both would break the promise that
     an exact name selects a single case. *)
  let check_exact exact =
    match List.filter (fun (_, name) -> name = exact) all_cases with
    | [_] -> ()
    | [] ->
      fail_cli (Printf.sprintf
                  "No test is named -only-exact %S. -list-names prints the \
                   full names." exact)
    | same ->
      fail_cli (Printf.sprintf "-only-exact %S names %d tests: %s."
                  exact (List.length same)
                  (String.concat ", " (List.map fst same))) in
  List.iter check_exact only_exact;
  if !slice <> None && only_test <> [] then
    fail_cli "Cannot combine -slice (or INVARGENT_TEST_SLICE) with -only-test.";
  let matched =
    if not by_name then all_cases
    else
      List.filter (fun (_, name) ->
          List.mem name only_exact
          || List.exists (fun pat -> Aux.contains name pat) only_name)
        all_cases in
  (* Slices deal the cases out in rounds of n, reversing the order every
     other round (1..n, n..1, ...), so each slice gets a share of every
     sub-suite and neighbouring slow cases split between slices. *)
  let matched =
    match !slice with
    | None -> matched
    | Some (k, n) ->
      let slice_of i =
        let p = i mod (2 * n) in
        if p < n then p else 2 * n - 1 - p in
      let sliced = List.filteri (fun i _ -> slice_of i = k - 1) matched in
      if sliced = [] then
        fail_cli (Printf.sprintf "Slice %d/%d selects no tests." k n);
      sliced in
  let matched_paths = List.map fst matched in
  match !listing with
  | Some `Paths -> List.iter print_endline matched_paths
  | Some `Names ->
    (* Print nothing unless every line can go back to -only-exact. *)
    let names = List.map snd matched in
    List.iter (fun name ->
        check_exact name;
        if String.contains name '\n' then
          fail_cli (Printf.sprintf "-list-names cannot print %S on one line." name))
      names;
    List.iter print_endline names
  | None ->
    let filter_paths =
      if by_name || !slice <> None then matched_paths else only_test in
    let selected =
      if filter_paths = [] then suite
      else
        match OUnitTest.test_filter ~skip:true filter_paths suite with
        | Some s -> s
        | None ->
          fail_cli (Printf.sprintf "Filtering test %s led to no tests."
                      (String.concat ", " filter_paths)) in
    let logger =
      OUnitLogger.combine [
        OUnitLoggerStd.create conf OUnitLogger.shard_default;
        OUnitLoggerHTML.create conf;
        OUnitLoggerJUnit.create conf;
        OUnitLoggerCI.create conf;
      ] in
    let runner_name, runner = OUnitRunner.choice conf in
    let chooser_name, chooser = OUnitChooser.choice conf in
    OUnitLogger.infof logger "Runner: %s" runner_name;
    OUnitLogger.infof logger "Chooser: %s" chooser_name;
    init_suite_counts !slice;
    HoleFillTest.(start_sweep hole_sweep; start_sweep GuardFillTest.guard_sweep);
    let results = OUnitCore.run_test_tt conf logger runner chooser selected in
    (* [-only-test] can name a group, so a case can be selected by the path of
       a group around it. A selected case may still be skipped. *)
    let chosen = Aux.Strings.of_list filter_paths in
    let rec is_chosen path =
      Aux.Strings.mem (OUnitTest.string_of_path path) chosen
      || match path with [] -> false | _ :: outer -> is_chosen outer in
    let by_case_name = lazy (List.filter_map (fun (path, result, _) ->
        if filter_paths = [] || is_chosen path then
          Option.map (fun name -> name, result)
            (List.assoc_opt (OUnitTest.string_of_path path) all_cases)
        else None) results) in
    (* Each sweep answers for its own families and for the other cases. *)
    let without cases = lazy (List.filter (fun (case, _) -> not (List.mem case cases))
                                (Lazy.force by_case_name)) in
    let sweeps = HoleFillTest.[
        end_sweep hole_sweep ~cases:hole_cases (without GuardFillTest.guard_cases);
        end_sweep GuardFillTest.guard_sweep ~cases:GuardFillTest.guard_cases (without hole_cases)] in
    exit (match List.filter_map Fun.id sweeps with
        | [] -> if OUnitResultSummary.was_successful results then 0 else 1
        | statuses when List.mem 1 statuses -> 1
        | statuses -> List.fold_left max 0 statuses)
