open OUnit

let tests =
  "InvarGenT" >::: [TermsTest.tests; InferTest.tests;
                    OrderSTest.tests; NumSTest.tests;
                    AbductionTest.tests; DisjElimTest.tests;
                    InvariantsTest.tests; InvarGenTTest.tests]

let () =
  let results = OUnit.run_test_tt ~verbose:true tests in
  let failed = function
    | OUnit.RFailure _ | OUnit.RError _ -> true
    | OUnit.RSuccess _ | OUnit.RSkip _ | OUnit.RTodo _ -> false in
  if List.exists failed results then exit 1
