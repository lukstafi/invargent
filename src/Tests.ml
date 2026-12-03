open OUnit

let tests =
  "InvarGenT" >::: [TermsTest.tests; InferTest.tests;
                    OrderSTest.tests; NumSTest.tests;
                    AbductionTest.tests; DisjElimTest.tests;
                    InvariantsTest.tests; InvarGenTTest.tests;
                    CheckerTest.tests; HornTest.tests;
                    StrategyTest.tests; TraceTest.tests]

(* ounit2 counts a todo case as a failure. The todo cases here record known
   limitations, so they are reported as skips, with the reason kept. *)
let rec todo_as_skip = function
  | TestCase f ->
    TestCase (fun () ->
        try f () with OUnitTest.Todo msg -> skip_if true ("todo: " ^ msg))
  | TestList tests -> TestList (List.map todo_as_skip tests)
  | TestLabel (label, test) -> TestLabel (label, todo_as_skip test)

(* run_test_tt_main reads ounit2's options (-runner, -shards, -only-test,
   -list-test) from the command line and exits 1 when a case fails or
   errors. Its default runner forks worker processes. *)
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
  OUnit2.run_test_tt_main (OUnit.ounit2_of_ounit1 (todo_as_skip tests))
