(** Solving second-order i.e. formula variables tests for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)
open OUnit
open Defs
open Terms
open Aux

let debug = ref false(*[* true *]*)

let test_common ?more_general ?more_existential ?no_num_abduction
    ?nodeadcode ?force_nodeadcode ?prefer_guess
    ?guess_from_postcond msg test =
  Terms.reset_state ();
  Infer.reset_state ();
  let old_nodeadcode = !Defs.nodeadcode in
  (match nodeadcode with
   | None -> () | Some nodeadcode -> Defs.nodeadcode := nodeadcode);
  let old_guess_from_postcond = !Defs.guess_from_postcond in
  (match guess_from_postcond with
   | None -> ()
   | Some guess_from_postcond ->
     Defs.guess_from_postcond := guess_from_postcond);
  let old_force_nodeadcode = !Defs.force_nodeadcode in
  (match force_nodeadcode with
   | None -> ()
   | Some force_nodeadcode -> Defs.force_nodeadcode := force_nodeadcode);
  let prog = (Infer.normalize_program % Parser.program Lexer.token)
      (Lexing.from_string test) in
  (*[* Format.printf "prog: %s@\n%a@\n%!" msg
    Terms.pr_program (List.map snd prog); *]*)
  let new_ex_types, preserve, orig_cn = Infer.infer_prog_mockup prog in
  (*[* Format.printf "orig_cn: %s@\n%a@\n%!" msg
    Infer.pr_cnstrnt orig_cn; *]*)
  let q_ops, cn = Infer.prenexize orig_cn in
  let exty_res_of_chi, brs, arms = Infer.normalize_with_arms q_ops cn in
  (*[* Format.printf "brs: %s@\n%a@\n%!" msg Infer.pr_brs brs; *]*)
  let brs = Infer.simplify preserve q_ops brs in
  (*[* Format.printf "simpl-brs: %s@\n%a@\nex_types:@\n%!"
    msg Infer.pr_brs brs;
  List.iter
    (fun (i,loc) ->
       let (allvs, phi, ty, n, pvs) =
         Hashtbl.find sigma (Extype i) in
       let ty = match ty with [ty] -> ty | _ -> assert false in
       Format.printf "∃%d: pvs=%a@ allvs=%a@ t=%a@ phi=%a@\n%!"
         i pr_vars (vars_of_list pvs) pr_vars (vars_of_list allvs)
         pr_ty ty pr_formula phi)
    !all_ex_types;
  *]*)
  let old_more_general = !SearchConfig.term_more_general in
  (match more_general with
   | None -> ()
   | Some more_general -> SearchConfig.term_more_general := more_general);
  let old_no_num_abduction = !SearchConfig.no_num_abduction in
  (match no_num_abduction with
   | None -> ()
   | Some no_num_abduction -> SearchConfig.no_num_abduction := no_num_abduction);
  let old_more_existential = !SearchConfig.more_existential in
  (match more_existential with
   | None -> ()
   | Some more_existential -> SearchConfig.more_existential := more_existential);
  let old_prefer_guess = !SearchConfig.prefer_guess in
  (match prefer_guess with
   | None -> () | Some prefer_guess -> SearchConfig.prefer_guess := prefer_guess);
  let _, res, sol =
    SearchReplays.solve ~arms ~uses_pos_assertions:!Infer.uses_pos_assertions
      q_ops new_ex_types exty_res_of_chi brs in
  Defs.nodeadcode := old_nodeadcode;
  Defs.guess_from_postcond := old_guess_from_postcond;
  Defs.force_nodeadcode := old_force_nodeadcode;
  SearchConfig.term_more_general := old_more_general;
  SearchConfig.no_num_abduction := old_no_num_abduction;
  SearchConfig.prefer_guess := old_prefer_guess;
  SearchConfig.more_existential := old_more_existential;
  (*[* Format.printf
    "Test: res=@\n%a@\n%!" pr_formula res;
  List.iter
    (fun (i,loc) ->
       let (allvs, phi, ty, n, pvs) =
         Hashtbl.find sigma (Extype i) in
       let ty = match ty with [ty] -> ty | _ -> assert false in
       Format.printf "so∃%d: pvs=%a@ allvs=%a@ t=%a@ phi=%a@\n%!"
         i pr_vars (vars_of_list pvs) pr_vars (vars_of_list allvs)
         pr_ty ty pr_formula phi)
    !all_ex_types;
  *]*)
  q_ops, res, sol

let test_case ?more_general ?more_existential
    ?no_num_abduction ?nodeadcode ?force_nodeadcode ?prefer_guess
    ?guess_from_postcond msg test answers =
  let old_nodeadcode = !Defs.nodeadcode in
  let old_guess_from_postcond = !Defs.guess_from_postcond in
  let old_force_nodeadcode = !Defs.force_nodeadcode in
  let old_more_general = !SearchConfig.term_more_general in
  let old_no_num_abduction = !SearchConfig.no_num_abduction in
  let old_prefer_guess = !SearchConfig.prefer_guess in
  let old_more_existential = !SearchConfig.more_existential in
  if !debug then Printexc.record_backtrace true;
  try
    let q, res, sol =
      test_common ?more_general ?more_existential ?no_num_abduction
        ?nodeadcode ?force_nodeadcode ?prefer_guess
        ?guess_from_postcond msg test in
    let test_sol (chi, result) =
      let _, (vs, ans) = nice_ans (List.assoc chi sol) in
      ignore (Format.flush_str_formatter ());
      Format.fprintf Format.str_formatter "@[<2>∃%a.@ %a@]"
        (pr_sep_list "," pr_tyvar) vs pr_formula ans;
      assert_equal ~cmp:Aux.equal_modulo_layout ~printer:(fun x -> x)
        result
        (Format.flush_str_formatter ()) in
    List.iter test_sol answers
  with (Defs.Report_toplevel _ | Terms.Contradiction _) as exn ->
    ignore (Format.flush_str_formatter ());
    Terms.pr_exception Format.str_formatter exn;
    Defs.nodeadcode := old_nodeadcode;
    Defs.guess_from_postcond := old_guess_from_postcond;
    Defs.force_nodeadcode := old_force_nodeadcode;
    SearchConfig.term_more_general := old_more_general;
    SearchConfig.no_num_abduction := old_no_num_abduction;
    SearchConfig.prefer_guess := old_prefer_guess;
    SearchConfig.more_existential := old_more_existential;
    assert_failure (Format.flush_str_formatter ())

let test_nonrec_case ?more_general ?more_existential
    ?no_num_abduction ?nodeadcode ?force_nodeadcode ?prefer_guess
    ?guess_from_postcond msg test answers =
  let old_nodeadcode = !Defs.nodeadcode in
  let old_guess_from_postcond = !Defs.guess_from_postcond in
  let old_force_nodeadcode = !Defs.force_nodeadcode in
  let old_more_general = !SearchConfig.term_more_general in
  let old_no_num_abduction = !SearchConfig.no_num_abduction in
  let old_prefer_guess = !SearchConfig.prefer_guess in
  let old_more_existential = !SearchConfig.more_existential in
  if !debug then Printexc.record_backtrace true;
  try
    let q, res, sol =
      test_common ?more_general ?more_existential ?no_num_abduction
        ?nodeadcode ?force_nodeadcode ?prefer_guess
        ?guess_from_postcond msg test in
    let test_sol (v, result) =
      let res_sb, _ = Infer.separate_subst ~apply:false q res in
      let ty = fst (VarMap.find (VId (Type_sort, v)) res_sb) in
      ignore (Format.flush_str_formatter ());
      Format.fprintf Format.str_formatter "%a" pr_ty ty;
      assert_equal ~cmp:Aux.equal_modulo_layout ~printer:(fun x -> x)
        result
        (Format.flush_str_formatter ()) in
    List.iter test_sol answers
  with (Report_toplevel _ | Contradiction _ | NoAnswer _) as exn ->
    ignore (Format.flush_str_formatter ());
    Terms.pr_exception Format.str_formatter exn;
    Defs.nodeadcode := old_nodeadcode;
    Defs.guess_from_postcond := old_guess_from_postcond;
    Defs.force_nodeadcode := old_force_nodeadcode;
    SearchConfig.term_more_general := old_more_general;
    SearchConfig.no_num_abduction := old_no_num_abduction;
    SearchConfig.prefer_guess := old_prefer_guess;
    SearchConfig.more_existential := old_more_existential;
    assert_failure (Format.flush_str_formatter ())

let test_case_fail ?more_general ?more_existential ?no_num_abduction
    ?nodeadcode ?force_nodeadcode ?prefer_guess
    ?guess_from_postcond msg test answer =
  let old_nodeadcode = !Defs.nodeadcode in
  let old_guess_from_postcond = !Defs.guess_from_postcond in
  let old_force_nodeadcode = !Defs.force_nodeadcode in
  let old_more_general = !SearchConfig.term_more_general in
  let old_no_num_abduction = !SearchConfig.no_num_abduction in
  let old_prefer_guess = !SearchConfig.prefer_guess in
  let old_more_existential = !SearchConfig.more_existential in
  if !debug then Printexc.record_backtrace true;
  try
    let q, res, sol =
      test_common ?more_general ?more_existential ?no_num_abduction
        ?nodeadcode ?force_nodeadcode ?prefer_guess
        ?guess_from_postcond msg test in
    let _, (vs, ans) = nice_ans (snd (List.hd sol)) in
    ignore (Format.flush_str_formatter ());
    Format.fprintf Format.str_formatter "@[<2>∃%a.@ %a@]"
      (pr_sep_list "," pr_tyvar) vs pr_formula ans;
    assert_failure (Format.flush_str_formatter ())
  with (Defs.Report_toplevel _ | Terms.Contradiction _ |
        Terms.NoAnswer _) as exn ->
    ignore (Format.flush_str_formatter ());
    Terms.pr_exception Format.str_formatter exn;
    Defs.nodeadcode := old_nodeadcode;
    Defs.guess_from_postcond := old_guess_from_postcond;
    Defs.force_nodeadcode := old_force_nodeadcode;
    SearchConfig.term_more_general := old_more_general;
    SearchConfig.no_num_abduction := old_no_num_abduction;
    SearchConfig.prefer_guess := old_prefer_guess;
    SearchConfig.more_existential := old_more_existential;
    assert_equal ~cmp:Aux.equal_modulo_layout ~printer:(fun x->x) answer (Format.flush_str_formatter ())

module Search_checks = Invargent_search.SearchChecks.Make (SearchWiring.Native_sorts)

let check_hidden_extrema_clauses q ~owners ~brs sol residual =
  let sol_map =
    List.fold_left
      (fun acc (id, ans) ->
         Invargent_search.Problem.Pred.Map.add
           (Invargent_search.Problem.Pred.make ~kind:Invariant id) ans acc)
      Invargent_search.Problem.Pred.Map.empty sol in
  Search_checks.check_hidden_extrema_clauses q ~owners ~brs sol_map residual

let tests = "SearchSolve" >::: [
    "failed assertion search restores numeric preferences" >:: (fun () ->
      let reward = !SearchConfig.reward_constrn and prefer = !SearchConfig.prefer_bound_to_local in
      let rejected =
        try
          ignore (SearchReplays.solve ~uses_pos_assertions:true empty_q []
                    (Hashtbl.create 1) [[], [CFalse dummy_loc]]);
          false
        with Contradiction _ | NoAnswer _ -> true in
      let result = !SearchConfig.reward_constrn, !SearchConfig.prefer_bound_to_local in
      SearchConfig.reward_constrn := reward;
      SearchConfig.prefer_bound_to_local := prefer;
      assert_bool "the unconditional negative clause fails" rejected;
      assert_equal (reward, prefer) result);


  "a call must be reached on a play of every legal strategy" >:: (fun () ->
    let parse s = Parser.formula Lexer.token (Lexing.from_string s) in
    let x = VarSet.choose (fvs_formula (parse "n1=0")) in
    let q first_universal =
      {empty_q with uni_v = (fun v -> (v=x) = first_universal);
       cmp_v = (fun v w -> if v=w then Same_params else if v=x then Left_of else Right_of)} in
    let check first facts guard expected =
      let required = Invargent_search.ReplayHelpers.forced_call_guard (q first)
          (List.map (fun (p,c) -> parse p, parse c) facts) in
      assert_equal ~msg:guard expected (required (parse guard)) in
    (* An adaptive existential reply can always avoid equality. An
       earlier existential move can always be matched by a later universal. *)
    check true [] "n1=n2" false;
    check false [] "n1=n2" true;
    check true ["n1<=0", "n2=1"] "n1<=0 ∧ n2=1" true;
    check true ["n2=1", "n2=1"] "n1<=0 ∧ n2=1" false;
    check true ["n1<=0", "n2=1"] "n1<=0 ∧ n2=0" false);
  "a shared numeric witness must be available in an earlier type" >:: (fun () ->
    let parse s = Parser.formula Lexer.token (Lexing.from_string s) in
    let one s = VarSet.choose (fvs_formula (parse s)) in
    let a = one "a=a" and i = one "n1=0" and j = one "n2=0" in
    let check order expected =
      let pos v = List.assoc v order in
      let cmp_v v w =
        if v=w then Same_params else if pos v = pos w then Same_quant
        else if pos v < pos w then Left_of else Right_of in
      let q = {empty_q with cmp_v; uni_v=(fun v -> v <> i)} in
      let required = Invargent_search.ReplayHelpers.forced_call_guard q [] in
      assert_equal expected (required (parse "a=Integer n2 ∧ n2=n1")) in
    check [a,0; i,1; j,2] false;
    check [i,0; a,1; j,1] true);
  "#80: hidden extremum fallback keeps type-guarded branch conclusions out of facts" >:: (fun () ->
    let parse s = Parser.formula Lexer.token (Lexing.from_string s) in
    let b = VNam (Type_sort, "b") in
    let a = VNam (Type_sort, "a") in
    let k = VNam (Int_sort, "k") in
    let marker = Eqty (TVar a, TCons (CNam "Marker", []), dummy_loc) in
    let residual = parse "n1=min(k,1) ∧ 1<=n1" in
    let brs = [
      [marker], parse "n1=0";
      [], parse "0<=n1";
    ] in
    let run inv =
      check_hidden_extrema_clauses empty_q
        ~owners:[1, b, [a; k]] ~brs [1, ([a; k], inv)] residual in
    (* Without [a = Marker] in the invariant, the type-guarded conclusion
       [n1 = 0] must stay out of [facts], leaving [1 <= n1] satisfiable. *)
    (match run (parse "0<=k ∧ k<=1") with
     | None -> assert_failure "expected fallback replacement"
     | Some replaced ->
       let st = NumLogic.satisfiable_exn replaced in
       assert_bool "unconditional conclusion should enter facts"
         (NumLogic.implies_cnj st (NumLogic.sort_formula (parse "0<=n1")));
       assert_bool "type-guarded conclusion must not enter facts"
         (not (NumLogic.implies_cnj st (NumLogic.sort_formula (parse "n1=0")))));
    (* Positive control: when the invariant establishes [a = Marker],
       the branch is unconditional and [n1 = 0] enters [facts]. *)
    match run (marker :: parse "0<=k ∧ k<=1") with
    | None -> assert_failure "expected fallback replacement under refined invariant"
    | Some replaced ->
      let st = NumLogic.satisfiable_exn replaced in
      assert_bool "implied type guard should allow n1 = 0 into facts"
        (NumLogic.implies_cnj st (NumLogic.sort_formula (parse "n1=0"))));
  "#80: hidden extremum recheck rejects a linear restriction left after replacement" >:: (fun () ->
    let parse s = Parser.formula Lexer.token (Lexing.from_string s) in
    let b = VNam (Type_sort, "b") in
    let k = VNam (Int_sort, "k") in
    (* Replacing [n1 = min(k,1) ∧ 1 <= n1] with [n1 = n2 ∧ n1 <= 0] leaves
       the linear component [n1 = n2 ∧ n1 <= 0 ∧ k <= n2], which excludes
       the admitted key [k = 1]. *)
    let residual = parse "n1=min(k,1) ∧ 1<=n1 ∧ k<=n2" in
    let brs = [[], parse "n1=n2 ∧ n1<=0"] in
    let run inv =
      check_hidden_extrema_clauses empty_q
        ~owners:[1, b, [k]] ~brs [1, ([k], inv)] residual in
    (match run (parse "0<=k ∧ k<=1") with
     | _ -> assert_failure "expected recheck to reject the linear restriction"
     | exception Contradiction (Num_sort, msg, _, _) ->
       assert_equal ~printer:Fun.id NumDefs.hidden_extremum_msg msg);
    (* Positive control: when the invariant admits only [k <= 0],
       [n1 = n2 = 0] witnesses every admitted key. *)
    match run (parse "k<=0") with
    | None -> assert_failure "expected fallback replacement when k <= 0"
    | Some replaced ->
      let st = NumLogic.satisfiable_exn replaced in
      assert_bool "replacement should keep the linear restriction"
        (NumLogic.implies_cnj st (NumLogic.sort_formula (parse "k<=n2 ∧ n1<=0"))));
  "#142: common-premise check unifies conclusions with ty_res and common_prem" >:: (fun () ->
    let parse s = Parser.formula Lexer.token (Lexing.from_string s) in
    let b = VNam (Type_sort, "b") in
    let m = VNam (Int_sort, "m") in
    let n1 = VNam (Int_sort, "n1") in
    let n2 = VNam (Int_sort, "n2") in
    let q = {empty_q with uni_v = (fun v -> v = n1 || v = n2)} in
    let eq_a_n2 = parse "a = Integer n2" in
    let run ~in_ty_res ~bound_n2 =
      let prem_base =
        (if bound_n2 then parse "n1<=m ∧ n2<=m" else parse "n1<=m") @
        (if in_ty_res then [] else eq_a_n2) in
      let brs = [
        prem_base, parse "k<=5";
        parse "c = Int" @ prem_base, parse "n1<=max(k, 3)";
        parse "c = Bool" @ prem_base, parse "a = Integer n3 ∧ n3<=max(k, 3)";
      ] in
      let residual =
        (if in_ty_res then eq_a_n2 else []) @ parse "n1<=max(k, 3) ∧ k<=5" in
      check_hidden_extrema_clauses q
        ~owners:[1, b, [m]] ~brs [1, ([m], parse "m<=5")] residual in
    (* Without [a = Integer n2] carried into the common-premise conclusion solve,
       [n3] stays an unconstrained hidden variable and the unbounded [n2]
       obligation would be accepted. *)
    List.iter (fun in_ty_res ->
        (match run ~in_ty_res ~bound_n2:false with
         | _ -> assert_failure "expected unbounded n2 to be rejected via a = Integer n2"
         | exception Contradiction (Num_sort, msg, _, _) ->
           assert_equal ~printer:Fun.id NumDefs.hidden_extremum_msg msg);
        match run ~in_ty_res ~bound_n2:true with
        | Some _ -> ()
        | None -> assert_failure "expected common-premise replacement when n2 <= m")
      [false; true]);
  "#128: hidden extrema accept ∀m. ∃k. ∀n and guarded sibling arms with a shared witness" >:: (fun () ->
    let parse s = Parser.formula Lexer.token (Lexing.from_string s) in
    let assert_refused msg f =
      match f () with
      | _ -> assert_failure msg
      | exception Contradiction (Num_sort, err, _, _) ->
        assert_equal ~printer:Fun.id NumDefs.hidden_extremum_msg err in
    let b = VNam (Type_sort, "b") in
    let m = VNam (Int_sort, "m") in
    let k = VNam (Int_sort, "k") in
    let n = VNam (Int_sort, "n") in
    let j = VNam (Int_sort, "j") in
    let n1 = VNam (Int_sort, "n1") in
    let n2 = VNam (Int_sort, "n2") in
    let j1 = VNam (Int_sort, "j1") in
    let j2 = VNam (Int_sort, "j2") in
    let order_q ranks uni_list =
      let rank v = match List.assoc_opt v ranks with Some r -> r | None -> 100 in
      let cmp_v v1 v2 =
        let r1 = rank v1 and r2 = rank v2 in
        if r1 < r2 then Left_of else if r1 > r2 then Right_of else Same_quant in
      {empty_q with cmp_v; uni_v = (fun v -> List.mem v uni_list)} in
    (* Shape 1: ∀m. ∃k. ∀n. ∃j with m <= k <= m + n for 0 <= n <= 2. *)
    let run_shape1 q ~lower ~n_guard =
      let brs = [
        [], parse lower;
        parse n_guard, parse "min(j, k + -m + -n)<=0 ∧ 1<=j";
      ] in
      let residual = parse (lower ^ " ∧ min(j, k + -m + -n)<=0 ∧ 1<=j") in
      check_hidden_extrema_clauses q
        ~owners:[1, b, [m]] ~brs [1, ([m], [])] residual in
    let q_m_k_n = order_q [m, 0; k, 1; n, 2; j, 3] [m; n] in
    (match run_shape1 q_m_k_n ~lower:"m<=k" ~n_guard:"0<=n ∧ n<=2" with
     | Some _ -> ()
     | None -> assert_failure "expected ∀m. ∃k. ∀n to succeed with k = m");
    (* Partial-order cmp_v (only k Left_of n specified) still derives ∀m ∃k ∀n. *)
    let partial_q =
      let cmp_v v1 v2 =
        if v1 = k && v2 = n then Left_of
        else if v1 = n && v2 = k then Right_of
        else Same_quant in
      {empty_q with cmp_v; uni_v = (fun v -> v = m || v = n)} in
    (match run_shape1 partial_q ~lower:"m<=k" ~n_guard:"0<=n ∧ n<=2" with
     | Some _ -> ()
     | None -> assert_failure "expected partial-order cmp_v to succeed with k = m");
    assert_refused "m + 1 <= k fails at n = 0"
      (fun () -> run_shape1 q_m_k_n ~lower:"m+1<=k" ~n_guard:"0<=n ∧ n<=2");
    assert_refused "n <= 2 alone admits negative n"
      (fun () -> run_shape1 q_m_k_n ~lower:"m<=k" ~n_guard:"n<=2");
    let q_k_m_n = order_q [k, 0; m, 1; n, 2; j, 3] [m; n] in
    assert_refused "k Left_of m requires one constant k for every m"
      (fun () -> run_shape1 q_k_m_n ~lower:"m<=k" ~n_guard:"0<=n ∧ n<=2");
    (* Shape 2: guarded sibling arms sharing outer witness k. *)
    let q_k_n12 = order_q [k, 0; n1, 1; n2, 1; j1, 2; j2, 2] [n1; n2] in
    let run_shape2 bound2 =
      let brs = [
        [], parse "k<=5";
        parse "n1<=5", parse "n1<=max(k, 3)";
        parse bound2, parse "n2<=max(k, 3)";
      ] in
      let residual = parse "n1<=max(k, 3) ∧ k<=5" in
      check_hidden_extrema_clauses q_k_n12
        ~owners:[1, b, []] ~brs [1, ([], [])] residual in
    (match run_shape2 "n2<=5" with
     | Some _ -> ()
     | None -> assert_failure "expected k = 5 to satisfy both guarded sibling arms");
    assert_refused "n2 <= 6 refutes k <= 5" (fun () -> run_shape2 "n2<=6");
    (* Incompatible sibling arms on shared outer k: each arm alone succeeds. *)
    let arm_ge = parse "0<=n1 ∧ n1<=1", parse "min(j1, n1 + -k)<=0 ∧ 1<=j1" in
    let arm_le = parse "0<=n2 ∧ n2<=0", parse "min(j2, k + -n2)<=0 ∧ 1<=j2" in
    let res_ge = parse "min(j1, n1 + -k)<=0 ∧ 1<=j1" in
    let res_le = parse "min(j2, k + -n2)<=0 ∧ 1<=j2" in
    (match check_hidden_extrema_clauses q_k_n12
             ~owners:[1, b, []] ~brs:[arm_ge] [1, ([], [])] res_ge with
     | Some _ -> ()
     | None -> assert_failure "ge arm alone should pass");
    (match check_hidden_extrema_clauses q_k_n12
             ~owners:[1, b, []] ~brs:[arm_le] [1, ([], [])] res_le with
     | Some _ -> ()
     | None -> assert_failure "le arm alone should pass");
    assert_refused "incompatible sibling arms sharing outer k must fail"
      (fun () ->
        check_hidden_extrema_clauses q_k_n12
          ~owners:[1, b, []] ~brs:[arm_ge; arm_le] [1, ([], [])] res_ge);
    (* Indirect sibling bound: Arm 1 links residual witness k to l, Arm 2 constrains l alone. *)
    let l = VNam (Int_sort, "l") in
    let q_kl_n12 = order_q [k, 0; l, 0; n1, 1; n2, 1] [n1; n2] in
    let brs_indirect = [
      [], parse "k<=5";
      parse "n1<=5", parse "k=l ∧ n1<=max(k, 3)";
      parse "n2<=5", parse "l<=0";
    ] in
    assert_refused "indirect sibling bound l <= 0 via k = l must be retained and refuse"
      (fun () ->
        check_hidden_extrema_clauses q_kl_n12
          ~owners:[1, b, []] ~brs:brs_indirect [1, ([], [])]
          (parse "n1<=max(k, 3) ∧ k<=5"));
    (* Split-conclusion type equality: a = Integer k1 in Arm 1 and a = Integer k2 in Arm 2
       outside ty_res and common_prem still couple k1 = k2. *)
    let a = VNam (Type_sort, "a") in
    let k1 = VNam (Int_sort, "k1") in
    let k2 = VNam (Int_sort, "k2") in
    let q_split = order_q [a, 0; k1, 0; k2, 0; n1, 1; n2, 1; j1, 2; j2, 2] [n1; n2] in
    let run_split_ty arm2_concl =
      let brs = [
        parse "c = Int ∧ 0<=n1 ∧ n1<=1",
        parse "a = Integer k1 ∧ min(j1, n1 + -k1)<=0 ∧ 1<=j1";
        parse "c = Bool ∧ 0<=n2 ∧ n2<=0",
        parse ("a = Integer k2 ∧ " ^ arm2_concl);
      ] in
      check_hidden_extrema_clauses q_split
        ~owners:[1, b, []] ~brs [1, ([], [])]
        (parse "min(j1, n1 + -k1)<=0 ∧ 1<=j1") in
    assert_refused "split-conclusion a = Integer k1 / a = Integer k2 couples k1 = k2"
      (fun () -> run_split_ty "min(j2, k2 + -n2)<=0 ∧ 1<=j2");
    (match run_split_ty "min(j2, n2 + -k2)<=0 ∧ 1<=j2" with
     | Some _ -> ()
     | None -> assert_failure "compatible split-conclusion k1 = k2 = 1 should pass");
    (* Premise-only type equality on an unrelated empty-conclusion arm must not
       pull that arm into relevant obligations or trigger admission overlap. *)
    let brs_prem_only = [
      [], parse "k<=5";
      parse "n1<=5", parse "n1<=max(k, 3)";
      parse "a = Integer n2", [];
    ] in
    (match check_hidden_extrema_clauses q_k_n12
             ~owners:[1, b, []] ~brs:brs_prem_only [1, ([], [])]
             (parse "a = Integer k ∧ n1<=max(k, 3) ∧ k<=5") with
     | Some _ -> ()
     | None -> assert_failure "premise-only unrelated arm must not refuse");
    (* A nested branch's type conclusion must stay under its own guard and not
       leak into the wider enclosing branch. *)
    let q_mn_k = order_q [m, 0; n, 0; k, 1] [m; n] in
    let run_nested_ty n_val =
      let brs = [
        parse "m<=5", parse "m<=max(k, 3) ∧ k<=5";
        parse ("m<=5 ∧ n=" ^ n_val), parse "a = Integer n";
      ] in
      check_hidden_extrema_clauses q_mn_k
        ~owners:[1, b, [m]] ~brs [1, ([m], [])]
        (parse "a = Integer k ∧ m<=max(k, 3) ∧ k<=5") in
    (match run_nested_ty "5" with
     | Some _ -> ()
     | None -> assert_failure "nested a = Integer n under n = 5 must not leak to m <= 5");
    assert_refused "nested a = Integer n under n = 6 conflicts with k <= 5"
      (fun () -> run_nested_ty "6");
    (* Cross-arm admission/witness overlap must stay conservatively refused. *)
    assert_refused "witness k mentioned in sibling premise must be refused"
      (fun () ->
        check_hidden_extrema_clauses q_k_n12
          ~owners:[1, b, []]
          ~brs:[
            parse "n1<=5", parse "n1<=max(k, 3)";
            parse "k<=5", parse "k<=5";
          ]
          [1, ([], [])] (parse "n1<=max(k, 3)")));
  ("#180: check_hidden_extrema decoupling" >::: (
    let parse s = Parser.formula Lexer.token (Lexing.from_string s) in
    let assert_refused msg f =
      match f () with
      | _ -> assert_failure msg
      | exception Contradiction (Num_sort, err, _, _) ->
        assert_equal ~printer:Fun.id NumDefs.hidden_extremum_msg err in
    let b = VNam (Type_sort, "b") in
    let a = VNam (Type_sort, "a") in
    let c = VNam (Type_sort, "c") in
    let r = VNam (Type_sort, "r") in
    let s = VNam (Type_sort, "s") in
    let k = VNam (Int_sort, "k") in
    let j = VNam (Int_sort, "j") in
    let l = VNam (Int_sort, "l") in
    let n1 = VNam (Int_sort, "n1") in
    let n2 = VNam (Int_sort, "n2") in
    let n3 = VNam (Int_sort, "n3") in
    let k1 = VNam (Int_sort, "k1") in
    let k2 = VNam (Int_sort, "k2") in
    let j1 = VNam (Int_sort, "j1") in
    let j2 = VNam (Int_sort, "j2") in
    let i1 = VNam (Int_sort, "i1") in
    let i2 = VNam (Int_sort, "i2") in
    let order_q ranks uni_list =
      let rank v = match List.assoc_opt v ranks with Some r -> r | None -> 100 in
      let cmp_v v1 v2 =
        let r1 = rank v1 and r2 = rank v2 in
        if r1 < r2 then Left_of else if r1 > r2 then Right_of else Same_quant in
      {empty_q with cmp_v; uni_v = (fun v -> List.mem v uni_list)} in
    let q_decouple = order_q [n1, 0; n2, 0; k, 1; j, 1; l, 1] [n1; n2] in
    let outer_row = [], parse "k<=5" in
    let first_arm bound =
      parse ("a = Integer n1 ∧ " ^ bound), parse "a = Integer j ∧ j<=max(k, 3)" in
    let unrelated_arm =
      parse "a = Integer n2 ∧ l=n2", parse "a = Integer l ∧ l=n2" in
    let residual = parse "n1<=max(k, 3) ∧ k<=5" in
    let run_decouple brs =
      check_hidden_extrema_clauses q_decouple
        ~owners:[1, b, []] ~brs [1, ([], [])] residual in
    let q_split = order_q [a, 0; c, 0; r, 0; s, 0; k1, 0; k2, 0; n1, 1; n2, 1; n3, 1;
                           j1, 2; j2, 2; i1, 2; i2, 2; l, 2] [n1; n2; n3] in
    [
      "same-constructor GADT arms refining a stay decoupled" >:: (fun () ->
        let expected_replaced =
          match run_decouple [outer_row; first_arm "n1<=5"] with
          | Some r -> r
          | None -> assert_failure "expected replacement without unrelated arm" in
        List.iter (fun (label, brs) ->
            match run_decouple brs with
            | None -> assert_failure (label ^ ": expected fallback replacement")
            | Some replaced ->
              let st = NumLogic.satisfiable_exn replaced in
              let exp = NumLogic.satisfiable_exn expected_replaced in
              assert_bool (label ^ ": replacement should match deleting unrelated arm")
                (NumLogic.implies_cnj st expected_replaced && NumLogic.implies_cnj exp replaced))
          ["normal order", [outer_row; first_arm "n1<=5"; unrelated_arm];
           "reversed order", [unrelated_arm; first_arm "n1<=5"; outer_row]];
        assert_refused "widening first arm to n1 <= 6 must still refuse"
          (fun () -> run_decouple [outer_row; first_arm "n1<=6"; unrelated_arm]));
      "intervening type alias decouples in all equality orientations" >:: (fun () ->
        List.iter (fun (res_alias, p1, p2) ->
            let brs_ok = [
              outer_row;
              parse (p1 ^ " ∧ n1<=5"), parse "a = Integer j ∧ j<=max(k, 3)";
              parse (p2 ^ " ∧ l=n2"), parse "a = Integer l ∧ l=n2";
            ] in
            let res = parse (res_alias ^ " ∧ n1<=max(k, 3) ∧ k<=5") in
            (match check_hidden_extrema_clauses q_decouple
                     ~owners:[1, b, []] ~brs:brs_ok [1, ([], [])] res with
             | Some _ -> ()
             | None -> assert_failure ("alias orientation should accept: " ^ res_alias ^ " / " ^ p1));
            let brs_bad = [
              outer_row;
              parse (p1 ^ " ∧ n1<=6"), parse "a = Integer j ∧ j<=max(k, 3)";
              parse (p2 ^ " ∧ l=n2"), parse "a = Integer l ∧ l=n2";
            ] in
            assert_refused ("alias orientation with n1 <= 6 must refuse: " ^ res_alias)
              (fun () ->
                 check_hidden_extrema_clauses q_decouple
                   ~owners:[1, b, []] ~brs:brs_bad [1, ([], [])] res))
          ["a = r", "r = Integer n1", "r = Integer n2";
           "r = a", "r = Integer n1", "r = Integer n2";
           "a = r", "Integer n1 = r", "Integer n2 = r";
           "r = a", "Integer n1 = r", "Integer n2 = r"]);
      "heterogeneous GADT arms refining Integer vs Bool stay decoupled" >:: (fun () ->
        let bool_arm = parse "a = Bool", parse "a = Bool" in
        (match run_decouple [outer_row; first_arm "n1<=5"; bool_arm] with
         | Some _ -> ()
         | None -> assert_failure "heterogeneous GADT arms refining a to Integer vs Bool should pass");
        assert_refused "unrefined arms concluding a = Integer j and a = Bool must refuse"
          (fun () ->
             run_decouple [
               outer_row;
               parse "c = Int ∧ n1<=5", parse "a = Integer j ∧ j<=max(k, 3)";
               parse "c = Bool", parse "a = Bool";
             ]);
        (* With [r = a] established globally in [ty_res], both arms refine [r]
           through [a] and pass; when [r] is genuinely unrefined, [r = a] under
           [a = Integer n1] vs [a = Bool] clashes and refuses. *)
        let brs_alias = [
          outer_row;
          parse "a = Integer n1 ∧ n1<=5", parse "r = a ∧ a = Integer j ∧ j<=max(k, 3)";
          parse "a = Bool", parse "r = a ∧ a = Bool";
        ] in
        (match check_hidden_extrema_clauses q_decouple
                 ~owners:[1, b, []] ~brs:brs_alias [1, ([], [])]
                 (parse "r = a ∧ n1<=max(k, 3) ∧ k<=5") with
         | Some _ -> ()
         | None -> assert_failure "global r = a in ty_res should allow Integer/Bool arms");
        assert_refused "unrefined r equated to Integer n1 in one arm and Bool in another must refuse"
          (fun () -> run_decouple brs_alias));
      "unrelated refined arm preserves unrefined split-conclusion coupling" >:: (fun () ->
        let run_split_with_refined arm2_concl =
          let brs = [
            parse "c = Int ∧ 0<=n1 ∧ n1<=1",
            parse "a = Integer k1 ∧ min(j1, n1 + -k1)<=0 ∧ 1<=j1";
            parse "c = Bool ∧ 0<=n2 ∧ n2<=0",
            parse ("a = Integer k2 ∧ " ^ arm2_concl);
            parse "a = Integer n3 ∧ l=n3",
            parse "a = Integer l ∧ l=n3";
          ] in
          check_hidden_extrema_clauses q_split
            ~owners:[1, b, []] ~brs [1, ([], [])]
            (parse "min(j1, n1 + -k1)<=0 ∧ 1<=j1") in
        assert_refused "unrelated arm refining a must not hide incompatible unrefined arms"
          (fun () -> run_split_with_refined "min(j2, k2 + -n2)<=0 ∧ 1<=j2");
        match run_split_with_refined "min(j2, n2 + -k2)<=0 ∧ 1<=j2" with
        | Some _ -> ()
        | None -> assert_failure "compatible unrefined arms with unrelated refined arm should pass");
      "compound Pair equality decouples refined a while coupling unrefined r" >:: (fun () ->
        let run_compound arm2_concl =
          let brs = [
            parse "a = Integer n1 ∧ c = Int ∧ 0<=n1 ∧ n1<=1",
            parse "Pair (a, r) = Pair (Integer i1, Integer k1) ∧ min(j1, i1 + -k1)<=0 ∧ 1<=j1";
            parse "a = Integer n2 ∧ c = Bool ∧ 0<=n2 ∧ n2<=0",
            parse ("Pair (a, r) = Pair (Integer i2, Integer k2) ∧ " ^ arm2_concl);
            parse "a = Integer n3 ∧ l=n3",
            parse "a = Integer l ∧ l=n3";
          ] in
          check_hidden_extrema_clauses q_split
            ~owners:[1, b, []] ~brs [1, ([], [])]
            (parse "min(j1, n1 + -k1)<=0 ∧ 1<=j1") in
        assert_refused "compound Pair (a, r) must still couple unrefined r"
          (fun () -> run_compound "min(j2, k2 + -i2)<=0 ∧ 1<=j2");
        match run_compound "min(j2, i2 + -k2)<=0 ∧ 1<=j2" with
        | Some _ -> ()
        | None -> assert_failure "compatible compound Pair (a, r) should pass");
      "unrefined split-conclusion couples hidden witness to public index" >:: (fun () ->
        let run_split_public n1_upper =
          let brs = [
            parse ("c = Int ∧ 0<=n1 ∧ n1<=" ^ n1_upper),
            parse "a = Integer k1 ∧ min(j1, n1 + -k1)<=0 ∧ 1<=j1";
            parse "c = Bool ∧ 0<=n2 ∧ n2<=0",
            parse "a = Integer n2";
          ] in
          check_hidden_extrema_clauses q_split
            ~owners:[1, b, []] ~brs [1, ([], [])]
            (parse "min(j1, n1 + -k1)<=0 ∧ 1<=j1") in
        assert_refused "unrefined a = Integer n2 in Arm 2 must couple k1 = n2 = 0 and fail at n1 = 1"
          (fun () -> run_split_public "1");
        match run_split_public "0" with
        | Some _ -> ()
        | None -> assert_failure "compatible a = Integer n2 with n1 <= 0 should pass");
      "Layer 2 preserves premise-induced type equalities on unbounded indices" >:: (fun () ->
        let q_l2 = order_q [n1, 0; n2, 0; k, 1; n3, 1] [n1; n2] in
        let run_layer2 inv =
          let brs = [
            parse "a = Integer n2", parse "k<=5 ∧ n1<=max(k, 3)";
            parse "a = Integer n2", parse "a = Integer n3 ∧ n3<=max(k, 3)";
          ] in
          check_hidden_extrema_clauses q_l2
            ~owners:[1, b, [n1; n2]] ~brs [1, ([n1; n2], inv)]
            (parse "n1<=max(k, 3) ∧ k<=4") in
        assert_refused "Layer 2 must not drop n3 = n2 from premise a = Integer n2"
          (fun () -> run_layer2 (parse "n1<=5"));
        match run_layer2 (parse "n1<=5 ∧ n2<=5") with
        | Some _ -> ()
        | None -> assert_failure "bounded n2 <= 5 should pass Layer 2");
      "outer type scope is preserved for inherited and single-row bindings" >:: (fun () ->
        let q_outer_ty = order_q [a, 0; n1, 1; k, 2] [n1] in
        let run_inherited_scope guard =
          let brs = [
            [], parse "a = Integer k ∧ k<=5";
            parse guard, parse "k=min(n1, 5) ∧ n1<=k";
          ] in
          check_hidden_extrema_clauses q_outer_ty
            ~owners:[1, b, []] ~brs [1, ([], [])]
            (parse "k=min(n1, 5) ∧ n1<=k ∧ k<=5") in
        assert_refused "inherited outer a = Integer k must not let k vary with n1"
          (fun () -> run_inherited_scope "n1<=5");
        (match run_inherited_scope "n1=5" with
         | Some _ -> ()
         | None -> assert_failure "fixed n1 = 5 with k = 5 should satisfy outer a = Integer k");
        (* Single-row case: [a = Integer k] in the same row as the extremum. *)
        let run_single_row guard =
          let brs = [
            parse guard, parse "a = Integer k ∧ k<=5 ∧ k=min(n1, 5) ∧ n1<=k";
          ] in
          check_hidden_extrema_clauses q_outer_ty
            ~owners:[1, b, []] ~brs [1, ([], [])]
            (parse "k=min(n1, 5) ∧ n1<=k ∧ k<=5") in
        assert_refused "single-row outer a = Integer k must not let k vary with n1"
          (fun () -> run_single_row "n1<=5");
        match run_single_row "n1=5" with
        | Some _ -> ()
        | None -> assert_failure "single-row fixed n1 = 5 should satisfy outer a = Integer k");
      "an unrefined constructor argument stays coupled through a refined premise" >:: (fun () ->
        (* Refined constructor premise exposing unrefined [c]: [s = List (Integer k1)]
           with conclusion [s = List c] must couple [c = Integer k1] against sibling
           [c = Integer k2]. *)
        let run_via_refined_ctor arm2_concl =
          let brs = [
            parse "a = Int ∧ s = List (Integer k1) ∧ 0<=n1 ∧ n1<=1",
            parse "s = List c ∧ min(j1, n1 + -k1)<=0 ∧ 1<=j1";
            parse "a = Bool ∧ 0<=n2 ∧ n2<=0",
            parse ("c = Integer k2 ∧ " ^ arm2_concl);
          ] in
          check_hidden_extrema_clauses q_split
            ~owners:[1, b, []] ~brs [1, ([], [])]
            (parse "min(j1, n1 + -k1)<=0 ∧ 1<=j1") in
        assert_refused "s = List (Integer k1) with s = List c must couple c = Integer k1 to k2"
          (fun () -> run_via_refined_ctor "min(j2, k2 + -n2)<=0 ∧ 1<=j2");
        match run_via_refined_ctor "min(j2, n2 + -k2)<=0 ∧ 1<=j2" with
        | Some _ -> ()
        | None -> assert_failure "compatible s = List c coupling should pass");
      "an alias to a refined variable stays coupled" >:: (fun () ->
        (* Alias to refined variable: premise [s = Integer k1] with conclusion
           [a = s] must expose [a = Integer k1] to sibling [a = Integer k2]. *)
        let run_via_refined_alias arm2_concl =
          let brs = [
            parse "c = Int ∧ s = Integer k1 ∧ 0<=n1 ∧ n1<=1",
            parse "a = s ∧ min(j1, n1 + -k1)<=0 ∧ 1<=j1";
            parse "c = Bool ∧ 0<=n2 ∧ n2<=0",
            parse ("a = Integer k2 ∧ " ^ arm2_concl);
          ] in
          check_hidden_extrema_clauses q_split
            ~owners:[1, b, []] ~brs [1, ([], [])]
            (parse "min(j1, n1 + -k1)<=0 ∧ 1<=j1") in
        assert_refused "a = s under premise s = Integer k1 must couple a to k2"
          (fun () -> run_via_refined_alias "min(j2, k2 + -n2)<=0 ∧ 1<=j2");
        match run_via_refined_alias "min(j2, n2 + -k2)<=0 ∧ 1<=j2" with
        | Some _ -> ()
        | None -> assert_failure "compatible a = s coupling should pass");
      "a transitive branch-local alias stays coupled" >:: (fun () ->
        (* Transitive branch-local alias chain [a = r ∧ r = Integer k1] with [r]
           quantified after public [n1, n2] must still couple [a] to [k2]. *)
        let q_trans = order_q [a, 0; k1, 0; k2, 0; n1, 1; n2, 1; r, 2; j1, 2; j2, 2] [n1; n2] in
        let run_transitive arm2_concl =
          let brs = [
            parse "c = Int ∧ 0<=n1 ∧ n1<=1",
            parse "a = r ∧ r = Integer k1 ∧ min(j1, n1 + -k1)<=0 ∧ 1<=j1";
            parse "c = Bool ∧ 0<=n2 ∧ n2<=0",
            parse ("a = Integer k2 ∧ " ^ arm2_concl);
          ] in
          check_hidden_extrema_clauses q_trans
            ~owners:[1, b, []] ~brs [1, ([], [])]
            (parse "min(j1, n1 + -k1)<=0 ∧ 1<=j1") in
        assert_refused "transitive a = r ∧ r = Integer k1 must couple k1 = k2"
          (fun () -> run_transitive "min(j2, k2 + -n2)<=0 ∧ 1<=j2");
        match run_transitive "min(j2, n2 + -k2)<=0 ∧ 1<=j2" with
        | Some _ -> ()
        | None -> assert_failure "compatible transitive a = r ∧ r = Integer k1 should pass");
      "premise-only type equality regenerated in conclusion is excluded from relevance" >:: (fun () ->
        let q_prem_eq = order_q [l, 0; n1, 1; n2, 1; k, 2] [n1; n2] in
        List.iter (fun prem_s ->
            let brs_redundant_prem = [
              [], parse "l<=5";
              parse "n1<=5", parse "n1<=max(l, 3)";
              parse prem_s, parse "a = Integer l";
            ] in
            match check_hidden_extrema_clauses q_prem_eq
                    ~owners:[1, b, []] ~brs:brs_redundant_prem [1, ([], [])]
                    (parse "n1<=max(l, 3) ∧ l<=5") with
            | Some _ -> ()
            | None -> assert_failure ("redundant a = Integer l under " ^ prem_s ^ " must pass"))
          ["a = Integer n2 ∧ a = Integer l";
           "a = Integer l ∧ a = Integer n2"]);
    ]));
  "simple eval" >::
    (fun () ->
      skip_if !debug "debug";
      test_case "eval term"
"datatype Term : type
external let plus : Int → Int → Int = \"(+)\"
external let is_zero : Int → Bool = \"(=) 0\"
datacons Lit : Int ⟶ Term Int
datacons Plus : Term Int * Term Int ⟶ Term Int
datacons IsZero : Term Int ⟶ Term Bool
datacons If : ∀a. Term Bool * Term a * Term a ⟶ Term a

let rec eval = function
  | Lit i -> i
  | IsZero x -> is_zero (eval x)
  | Plus (x, y) -> plus (eval x) (eval y)
  | If (b, t, e) -> match eval b with True -> eval t | False -> eval e"

        [1, "∃a. δ = (Term a → a)"]
    );

  "simple assert false" >::
    (fun () ->
      skip_if !debug "debug";
      test_case "eval term"
"datatype Term : type
datacons Lit : Int ⟶ Term Int
datacons IsZero : Term Int ⟶ Term Bool
external let is_zero : Int → Bool = \"(=) 0\"

let rec eval = function
  | Lit i -> i
  | True -> assert false
  | IsZero x -> is_zero (eval x)"

        [1, "∃a. δ = (Term a → a)"]
    );

  "foo without when 1" >::
    (fun () ->
      skip_if !debug "debug";
      test_case "foo without when, positive"
"datatype Positive : int
datacons Pos : ∀n [0 ≤ n]. Integer n ⟶ Positive n

let rec foo = function i -> Pos (i + -7)"

        [1, "∃n. δ = (Integer (n + 7) → Positive n) ∧ 0 ≤ n"]
    );

  "foo without when 2" >::
    (fun () ->
      skip_if !debug "debug";
      test_case "foo without when, non-negative and non-positive"
"datatype Signed : int
datacons Pos : ∀n [0 ≤ n]. Integer n ⟶ Signed n
datacons Neg : ∀n [n ≤ 0]. Integer n ⟶ Signed n

let rec foo = function
  | i -> Pos (i + -7)
  | i -> Neg (i + -7)"

        [1, "∃. δ = (Integer 7 → Signed 0)"]
    );

  "foo with when 1" >::
    (fun () ->
      skip_if !debug "debug";
      test_case "foo with when"
"datatype Signed : int
datacons Pos : ∀n [0 ≤ n]. Integer n ⟶ Signed n
datacons Neg : ∀n [n ≤ 0]. Integer n ⟶ Signed n

let rec foo = function
  | i when 7 <= i -> Pos (i + -7)
  | i when i <= 7 -> Neg (i + -7)"

        [1, "∃n. δ = (Integer (n + 7) → Signed n)"]
    );

  "foo with when 2" >::
    (fun () ->
      skip_if !debug "debug";
      test_case "foo with when, unsafe positive"
"datatype Positive : int
datacons Pos : ∀n [0 ≤ n]. Integer n ⟶ Positive n

let rec foo = function
  | i when 7 <= i -> Pos (i + -7)"

        [1, "∃n. δ = (Integer (n + 7) → Positive n)"]
    );

  "deadcode foo" >::
    (fun () ->
      skip_if !debug "debug";
      test_case ~nodeadcode:false "foo without when, positive"
"datatype Positive : int
datacons Pos : ∀n [0 ≤ n]. Integer n ⟶ Positive n

let rec foo =
  function
  | Pos i when i <= -1 -> 7
  | Pos i -> i"

        [1, "∃n. δ = (Positive n → Integer n)"]
    );

  "deadcode foo fail" >::
    (fun () ->
      skip_if !debug "debug";
      test_case_fail ~force_nodeadcode:true "foo without when, positive"
"datatype Positive : int
datacons Pos : ∀n [0 ≤ n]. Integer n ⟶ Positive n

let rec foo =
  function
  | Pos i when i <= -1 -> 7
  | Pos i -> i"

        "File \"\", line 2, characters 21-28:
Contradiction in num: Failed numeric inequality
types involved:
1
n23
"
    );

  "abs" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "absolute value by coefficient"
         "let abs = efunction x -> eif 0 <= x then x else -1 * x"
         [2, "∃n. δ = (Integer n → ∃k[k=max (-n, n)].Integer k)"]
    );

  "abs2" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "absolute value by subtraction"
         "let abs = efunction x -> eif 0 <= x then x else 0 - x"
         [2, "∃n. δ = (Integer n → ∃k[k=max (-n, n)].Integer k)"]
    );

  "eval" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "eval term"
"datatype Term : type

external let plus : Int → Int → Int = \"(+)\"
external let is_zero : Int → Bool = \"(=) 0\"

datacons Lit : Int ⟶ Term Int
datacons Plus : Term Int * Term Int ⟶ Term Int
datacons IsZero : Term Int ⟶ Term Bool
datacons If : ∀a. Term Bool * Term a * Term a ⟶ Term a
datacons Pair : ∀a, b. Term a * Term b ⟶ Term (a, b)
datacons Fst : ∀a, b. Term (a, b) ⟶ Term a
datacons Snd : ∀a, b. Term (a, b) ⟶ Term b

let rec eval = function
  | Lit i -> i
  | IsZero x -> is_zero (eval x)
  | Plus (x, y) -> plus (eval x) (eval y)
  | If (b, t, e) -> (match eval b with True -> eval t | False -> eval e)
  | Pair (x, y) -> eval x, eval y
  | Fst p -> (match eval p with x, y -> x)
  | Snd p -> (match eval p with x, y -> y)"

        [1, "∃a. δ = (Term a → a)"]
    );

  "eval hard" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "eval term"
"datatype Term : type

datacons If : ∀a. Term Bool * Term a * Term a ⟶ Term a
datacons Pair : ∀a, b. Term a * Term b ⟶ Term (a, b)
datacons Fst : ∀a, b. Term (a, b) ⟶ Term a
datacons Snd : ∀a, b. Term (a, b) ⟶ Term b

let rec eval = function
  | If (b, t, e) -> (match eval b with True -> eval t | False -> eval e)
  | Pair (x, y) -> eval x, eval y
  | Fst p -> (match eval p with x, y -> x)
  | Snd p -> (match eval p with x, y -> y)"

        [1, "∃a. δ = (Term a → a)"]
    );

  "equal1 wrong type" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "equal1 wrong type"
"datatype Ty : type
datatype List : type
datacons Nil : ∀a. List a
datacons TInt : Ty Int
datacons TPair : ∀a, b. Ty a * Ty b ⟶ Ty (a, b)
datacons TList : ∀a. Ty a ⟶ Ty (List a)
external let eq_int : Int → Int → Bool = \"(=)\"
external let b_and : Bool → Bool → Bool = \"(&&)\"
external let b_not : Bool → Bool = \"not\"
external forall2 : ∀a, b. (a → b → Bool) → List a → List b → Bool

let rec equal1 = function
  | TInt, TInt -> fun x y -> eq_int x y
  | TPair (t1, t2), TPair (u1, u2) ->  
    (fun (x1, x2) (y1, y2) ->
        b_and (equal1 (t1, u1) x1 y1)
              (equal1 (t2, u2) x2 y2))
  | TList t, TList u -> forall2 (equal1 (t, u))
  | _ -> fun _ _ -> False"
        [1, "∃a, b. δ = ((Ty a, Ty b) → b → b → Bool)"]
    );

  "equal with test" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "equal terms"
"datatype Ty : type
datatype List : type
external let zero_int : Int = \"0\"
datacons Nil : ∀a. List a
datacons TInt : Ty Int
datacons TPair : ∀a, b. Ty a * Ty b ⟶ Ty (a, b)
datacons TList : ∀a. Ty a ⟶ Ty (List a)
external let eq_int : Int → Int → Bool = \"(=)\"
external let b_and : Bool → Bool → Bool = \"(&&)\"
external let b_not : Bool → Bool = \"not\"
external forall2 : ∀a, b. (a → b → Bool) → List a → List b → Bool

let rec equal = function
  | TInt, TInt -> fun x y -> eq_int x y
  | TPair (t1, t2), TPair (u1, u2) ->  
    (fun (x1, x2) (y1, y2) ->
        b_and (equal (t1, u1) x1 y1)
              (equal (t2, u2) x2 y2))
  | TList t, TList u -> forall2 (equal (t, u))
  | _ -> fun _ _ -> False
test b_not (equal (TInt, TList TInt) zero_int Nil)"
        [1, "∃a, b. δ = ((Ty a, Ty b) → a → b → Bool)"]
    );

  "equal with assert" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "equal terms"
"datatype Ty : type
datatype List : type
datacons Nil : ∀a. List a
datacons TInt : Ty Int
datacons TPair : ∀a, b. Ty a * Ty b ⟶ Ty (a, b)
datacons TList : ∀a. Ty a ⟶ Ty (List a)
external let eq_int : Int → Int → Bool = \"(=)\"
external let b_and : Bool → Bool → Bool = \"(&&)\"
external let b_not : Bool → Bool = \"not\"
external forall2 : ∀a, b. (a → b → Bool) → List a → List b → Bool

let rec equal = function
  | TInt, TInt -> fun x y -> eq_int x y
  | TPair (t1, t2), TPair (u1, u2) ->  
    (fun (x1, x2) (y1, y2) ->
        b_and (equal (t1, u1) x1 y1)
              (equal (t2, u2) x2 y2))
  | TList t, TList u -> forall2 (equal (t, u))
  | _ -> fun _ _ -> False
  | TInt, TList l -> (function Nil -> assert false)
  | TList l, TInt -> (fun _ -> function Nil -> assert false)"
        [1, "∃a, b. δ = ((Ty a, Ty b) → a → b → Bool)"]
    );

  "equal with assert and test" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "equal terms"
"datatype Ty : type
datatype List : type
external let zero_int : Int = \"0\"
datacons Nil : ∀a. List a
datacons TInt : Ty Int
datacons TPair : ∀a, b. Ty a * Ty b ⟶ Ty (a, b)
datacons TList : ∀a. Ty a ⟶ Ty (List a)
external let eq_int : Int → Int → Bool = \"(=)\"
external let b_and : Bool → Bool → Bool = \"(=)\"
external let b_not : Bool → Bool = \"not\"
external forall2 : ∀a, b. (a → b → Bool) → List a → List b → Bool

let rec equal = function
  | TInt, TInt -> fun x y -> eq_int x y
  | TPair (t1, t2), TPair (u1, u2) ->  
    (fun (x1, x2) (y1, y2) ->
        b_and (equal (t1, u1) x1 y1)
              (equal (t2, u2) x2 y2))
  | TList t, TList u -> forall2 (equal (t, u))
  | _ -> fun _ _ -> False
  | TInt, TList l -> (function Nil -> assert false)
  | TList l, TInt -> (fun _ -> function Nil -> assert false)
test b_not (equal (TInt, TList TInt) zero_int Nil)"
        [1, "∃a, b. δ = ((Ty a, Ty b) → a → b → Bool)"]
    );

  "SPJ non-principal 1" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "SPJ non-principal"
"datatype T : type
datacons T1 : Bool ⟶ T Bool
datacons T2 : ∀a. T a

let f = fun y -> function
  | T1 z -> True
  | T2 -> y"
        [1, "∃a. δ = (a → T a → a)"]
    );

  "SPJ non-principal 2" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "SPJ non-principal"
"datatype T : type
datacons T1 : Bool ⟶ T Bool
datacons T2 : ∀a. T a
external c : T Int

let rec f = fun y -> function
  | T1 z -> True
  | T2 -> y
test f False c"
        [1, "∃a. δ = (Bool → T a → Bool)"]
    );


  "TS infinitely non-principal" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "TS non-principal"
"datatype List : type
datacons LCons : ∀a. a * List a ⟶ List a
datatype Erk : type * type * type
datacons K : ∀a, b. a * b ⟶ Erk (a, b, Char)

let f = function K (x, y) -> LCons (x, y)
"
        [1, "∃a, b. δ = (Erk (a, List a, b) → List a)"]
    );

  "TS non-principal subexpr" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "TS non-principal"
"datatype List : type
datacons LNil : ∀a. List a
datacons LCons : ∀a. a * List a ⟶ List a
datatype Erk : type * type * type
datacons K : ∀a, b. a * b ⟶ Erk (a, b, String)
datacons L : ∀a, b. a * b ⟶ Erk (a, b, Bool)

let rec g = function
  | K (x, y) -> LCons (x, y)
  | L (x, y) -> y
"
        [1, "∃a, b. δ = (Erk (a, List a, b) → List a)"]
    );

  "TS non-principal subexpr 2" >::
    (fun () ->
       skip_if !debug "debug";
       test_case_fail "TS non-principal"
"datatype List : type
datacons LNil : ∀a. List a
datacons LCons : ∀a. a * List a ⟶ List a
datatype Erk : type * type * type
datacons K : ∀a, b. a * b ⟶ Erk (a, b, String)
datacons L : ∀a, b. a * b ⟶ Erk (a, b, Bool)

let rec g = function
  | K (x, y) -> LCons (x, y)
  | L (x, y) -> y
test g (L (LCons (True, LNil), LCons (\"a\", LNil)))
"
     "File \"\", line 9, characters 16-28:
No answer in type: term abduction failed
"
     (* possible type if abduction gets "too good":
        "δ = (Erk (List a, List (List String), a) → List (List String))" *)
    );

  "simple existential" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "simple existential"
"datatype Z
datatype S : type
datatype Unary : type
datacons Zero : Unary Z
datacons Succ : ∀a. Unary a ⟶ Unary (S a)

let rec incr = efunction
  | Zero -> Succ Zero
  | Succ x ->
    let y = incr x in Succ y
"
        [2,"∃a. δ = (Unary a → ∃a.Unary (S a))"];
    );

  "simple universal" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "simple existential"
"datatype Z
datatype S : type
datatype Unary : type
datacons Zero : Unary Z
datacons Succ : ∀a. Unary a ⟶ Unary (S a)

let rec incr = function
  | Zero -> Succ Zero
  | Succ x ->
    let y = incr x in Succ y
"
        [1,"∃a. δ = (Unary a → Unary (S a))"];
    );

  "simple existential 2" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "simple existential 2"
"datatype Z
datatype I : type
datatype O : type
datatype IOZ : type
datacons Baz : IOZ Z
datacons Foo : ∀a. IOZ a ⟶ IOZ (O a)
datacons Bar : ∀a. IOZ a ⟶ IOZ (I a)

let rec foobar = efunction
  | Baz -> Bar Baz
  | Foo x -> foobar x
  | Bar x -> let y = foobar x in Bar y
"
        [2,"∃a. δ = (IOZ a → ∃a.IOZ (I a))"];
    );

  "map mono" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "list map simplest numeric"
"datatype Elem
datatype List : int
datacons LNil : List 0
datacons LCons : ∀n [0≤n]. Elem * List n ⟶ List (n+1)

let rec map = fun f ->
  function LNil -> LNil
    | LCons (x, xs) ->
      let ys = map f xs in
      LCons (f x, ys)"
        [1,"∃n. δ = ((Elem → Elem) → List n → List n)"];
    );

  "append expanded" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "list append simple numeric"
"datatype Elem
datatype List : int
datacons LNil : List 0
datacons LCons : ∀n [0≤n]. Elem * List n ⟶ List (n+1)

let rec append =
  function LNil -> (function LNil -> LNil | LCons (_,_) as l -> l)
    | LCons (x, xs) ->
      (function LNil -> LCons (x, append xs LNil)
        | LCons (_,_) as l -> LCons (x, append xs l))"
        [1,"∃n, k. δ = (List k → List n → List (n + k))"];
    );

  "append asserted" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "list append simple numeric"
"datatype Elem
datatype List : int
datacons LNil : List 0
datacons LCons : ∀n [0≤n]. Elem * List n ⟶ List (n+1)
external length : ∀n. List n → Integer n

let rec append =
  function
    | LNil ->
      (function l when (length l + 1) <= 0 -> assert false | l -> l)
    | LCons (x, xs) ->
      (function l when (length l + 1) <= 0 -> assert false
      | l -> LCons (x, append xs l))"
        [1,"∃n, k. δ = (List k → List n → List (n + k)) ∧ 0 ≤ n"];
    );

  "interleave" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "list interleave simple numeric"
"datatype Elem
datatype List : int
datacons LNil : List 0
datacons LCons : ∀n [0≤n]. Elem * List n ⟶ List (n+1)

let rec interleave =
  function LNil -> (function LNil -> LNil | LCons (_,_) as l -> l)
    | LCons (x, xs) as l1 ->
      function LNil -> l1
        | LCons (y,ys) -> LCons (x, LCons (y, interleave xs ys))"
        [1,"∃n, k. δ = (List k → List n → List (n + k))"];
    );

  "interleave 3" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "list interleave 3 args simple numeric"
"datatype Elem
datatype List : int
datacons LNil : List 0
datacons LCons : ∀n [0≤n]. Elem * List n ⟶ List (n+1)

let rec interleave3 =
  function LNil -> 
    (function LNil -> (function LNil -> LNil | LCons (_,_) as l -> l)
      | LCons (x,xs) as l2 ->
        (function LNil -> l2
          | LCons (y,ys) -> LCons (x, LCons (y, interleave3 LNil xs ys))))
  | LCons (x, xs) as l1 ->
    (function
      | LNil ->
        (function LNil -> l1
        | LCons (z,zs) -> LCons (x, LCons (z, interleave3 xs LNil zs)))
      | LCons (y,ys) as l2 ->
        (function LNil -> LCons (x, LCons (y, interleave3 xs ys LNil))
          | LCons (z,zs) ->
            LCons (x, LCons (y, LCons (z, interleave3 xs ys zs)))))"
        [1,"∃n, k, i. δ = (List i → List k → List n → List (n + k + i))"];
    );

  "binary increment" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "binary increment"
"datatype Binary : int

datacons Zero : Binary 0
datacons PZero : ∀n [0≤n]. Binary n ⟶ Binary(2 n)
datacons POne : ∀n [0≤n]. Binary n ⟶ Binary(2 n + 1)

let rec increment =
  function Zero -> POne Zero
    | PZero a1 -> POne a1
    | POne a1 -> PZero (increment a1)"
        [1,"∃n. δ = (Binary n → Binary (n + 1))"]
    );

  "binary plus expanded" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "binary plus"
"datatype Binary : int
datatype Carry : int

datacons Zero : Binary 0
datacons PZero : ∀n [0≤n]. Binary n ⟶ Binary(2 n)
datacons POne : ∀n [0≤n]. Binary n ⟶ Binary(2 n + 1)

datacons CZero : Carry 0
datacons COne : Carry 1

let rec plus =
  function CZero ->
    (function Zero ->
        (function Zero -> Zero
          | PZero _ as b -> b
          | POne _ as b -> b)
      | PZero a1 as a ->
        (function Zero -> a
	  | PZero b1 -> PZero (plus CZero a1 b1)
	  | POne b1 -> POne (plus CZero a1 b1))
      | POne a1 as a ->
        (function Zero -> a
	  | PZero b1 -> POne (plus CZero a1 b1)
	  | POne b1 -> PZero (plus COne a1 b1)))
    | COne ->
    (function Zero ->
        (function Zero -> POne(Zero)
	  | PZero b1 -> POne b1
	  | POne b1 -> PZero (plus COne Zero b1))
      | PZero a1 as a ->
        (function Zero -> POne a1
	  | PZero b1 -> POne (plus CZero a1 b1)
	  | POne b1 -> PZero (plus COne a1 b1))
      | POne a1 as a ->
        (function Zero -> PZero (plus COne a1 Zero)
	  | PZero b1 -> PZero (plus COne a1 b1)
	  | POne b1 -> POne (plus COne a1 b1)))"
        [1,"∃n, k, i. δ = (Carry i → Binary k → Binary n → Binary (n + k + i))"]
    );

  "binary plus asserted" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "binary plus"
"datatype Binary : int
datatype Carry : int

datacons Zero : Binary 0
datacons PZero : ∀n [0≤n]. Binary n ⟶ Binary(2 n)
datacons POne : ∀n [0≤n]. Binary n ⟶ Binary(2 n + 1)
datacons CZero : Carry 0
datacons COne : Carry 1

external num_of_binary : ∀n. Binary n → Integer n

let rec plus =
  function CZero ->
    (function Zero ->
        (function b when num_of_binary b+1 <= 0 -> assert false
           | b when 0 <= num_of_binary b -> b)
      | PZero a1 as a ->
        (function Zero -> a
	  | PZero b1 -> PZero (plus CZero a1 b1)
	  | POne b1 -> POne (plus CZero a1 b1))
      | POne a1 as a ->
        (function Zero -> a
	  | PZero b1 -> POne (plus CZero a1 b1)
	  | POne b1 -> PZero (plus COne a1 b1)))
    | COne ->
    (function Zero ->
        (function Zero -> POne(Zero)
	  | PZero b1 -> POne b1
	  | POne b1 -> PZero (plus COne Zero b1))
      | PZero a1 as a ->
        (function Zero -> POne a1
	  | PZero b1 -> POne (plus CZero a1 b1)
	  | POne b1 -> PZero (plus COne a1 b1))
      | POne a1 as a ->
        (function Zero -> PZero (plus COne a1 Zero)
	  | PZero b1 -> PZero (plus COne a1 b1)
	  | POne b1 -> POne (plus COne a1 b1)))"
        [1,"∃n, k, i.
  δ = (Carry i → Binary k → Binary n → Binary (n + k + i)) ∧ 
  0 ≤ n"]
    );

  "binary plus with test" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "binary plus test"
"datatype Binary : int
datatype Carry : int

datacons Zero : Binary 0
datacons PZero : ∀n [0≤n]. Binary n ⟶ Binary(2 n)
datacons POne : ∀n [0≤n]. Binary n ⟶ Binary(2 n + 1)
datacons CZero : Carry 0
datacons COne : Carry 1

external let eq_Binary :  ∀n [0≤n]. Binary n → Binary n → Bool = \"(=)\"

let rec plus =
  function CZero ->
    (function
      | Zero ->
        (function Zero -> Zero
          | PZero _ as b -> b
          | POne _ as b -> b)
      | PZero a1 as a ->
        (function Zero -> a
	  | PZero b1 -> PZero (plus CZero a1 b1)
	  | POne b1 -> POne (plus CZero a1 b1))
      | POne a1 as a ->
        (function Zero -> a
	  | PZero b1 -> POne (plus CZero a1 b1)
	  | POne b1 -> PZero (plus COne a1 b1)))
    | COne ->
    (function Zero ->
        (function Zero -> POne(Zero)
	  | PZero b1 -> POne b1
	  | POne b1 -> PZero (plus COne Zero b1))
      | PZero a1 as a ->
        (function Zero -> POne a1
	  | PZero b1 -> POne (plus CZero a1 b1)
	  | POne b1 -> PZero (plus COne a1 b1))
      | POne a1 as a ->
        (function Zero -> PZero (plus COne a1 Zero)
	  | PZero b1 -> PZero (plus COne a1 b1)
	  | POne b1 -> POne (plus COne a1 b1)))
test (eq_Binary (plus CZero (POne Zero) (PZero (POne Zero)))
                   (POne (POne Zero)))"
        [1,"∃n, k, i. δ = (Carry i → Binary k → Binary n → Binary (n + k + i))"]
    );

  "flatten_pairs" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "list flatten_pairs"
"datatype List : type * int
datacons LNil : ∀a. List(a, 0)
datacons LCons : ∀n, a [0≤n]. a * List(a, n) ⟶ List(a, n+1)

let rec flatten_pairs =
  function LNil -> LNil
    | LCons ((x, y), l) ->
      LCons (x, LCons (y, flatten_pairs l))"
        [1,"∃n, a. δ = (List ((a, a), n) → List (a, 2 n))"];
    );

  "escape castle" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "escape castle"
"datatype Room
datatype Yard
datatype Outside

datatype Placement : type
datacons Room : Room ⟶ Placement Room
datacons Yard : Yard ⟶ Placement Yard
datacons Outside : Outside ⟶ Placement Outside

external leave : Room → ∃t. Placement t
external enter : Yard → Room

let rec escape = function Outside x -> x
  | Room x ->
    let y = leave x in
    escape y
  | Yard x ->
    let y = leave (enter x) in
    escape y"
        [1,"∃a. δ = (Placement a → Outside)"]

    );

  "easy nested universal" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "less nested universal"
"datatype Place : type
datatype Nearby : type * type
datacons Transitive : ∀a,b,c. Nearby (a, b) * Nearby (b, c) ⟶ Nearby (a, c)
external wander : ∀a. Place a → ∃b. (Place b, Nearby (a, b))
datatype Meet : type * type
datacons Close : ∀a,b. Nearby (a, b) ⟶ Meet (a, b)
datacons NotClose : ∀a, b. Meet (a, b)
external compare : ∀a,b. Place a → Place b → Meet (a, b)
let rec walk = fun x goal ->
  match compare x goal with
  | Close g -> g
  | NotClose ->
    let y, to_y = wander x in
    Transitive (to_y, walk y goal)"
        [1,"∃a, b. δ = (Place a → Place b → Nearby (a, b))"];
    );

  "equational nested universal" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "equational nested universal"
"datatype Place : type
datatype Nearby : type * type
datatype A
datatype B
datacons LocA : Place A
datacons LocB : Place B
external is_nearby : ∀a,b. Nearby (a, b) → Bool
datacons Here : ∀a. Place a * Place a ⟶ Nearby (a, a)
datacons Transitive : ∀a,b,c. Nearby (a, b) * Nearby (b, c) ⟶ Nearby (a, c)
external wander : ∀a. Place a → ∃b. (Place b, Nearby (a, b))
datatype Meet : type * type
datacons Same : ∀a,b [a=b]. Meet (a, b)
datacons NotSame : ∀a, b. Meet (a, b)
external compare : ∀a,b. Place a → Place b → Meet (a, b)
let rec walk = fun x goal ->
  match compare x goal with
  | Same -> Here (x, goal)
  | NotSame ->
    let y, to_y = wander x in
    Transitive (to_y, walk y goal)
test (is_nearby (walk LocA LocB))"
        [1,"∃a, b. δ = (Place a → Place b → Nearby (a, b))"];
    );


  "double nested universal" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "double nested universal"
"datatype Place : type
datatype Nearby : type * type
datatype A
datatype B
datacons LocA : Place A
datacons LocB : Place B
external is_nearby : ∀a,b. Nearby (a, b) → Bool
datacons Transitive : ∀a,b,c. Nearby (a, b) * Nearby (b, c) ⟶ Nearby (a, c)
external wander : ∀a. Place a → ∃b. (Place b, Nearby (a, b))
datatype Meet : type * type
datacons Close : ∀a,b. Nearby (a, b) ⟶ Meet (a, b)
datacons NotClose : ∀a, b. Meet (a, b)
external compare : ∀a,b. Place a → Place b → Meet (a, b)
let rec walk = fun x goal ->
  match compare x goal with
  | Close g -> g
  | NotClose ->
    let y, to_y = wander x in
    let to_z = walk y goal in
    Transitive (to_y, to_z)
test (is_nearby (walk LocA LocB))"
        [1,"∃a, b. δ = (Place a → Place b → Nearby (a, b))"];
    );

  "find castle" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "find castle small"
"datatype Room
datatype Yard
datatype Village

datatype Castle : type
datatype Placement : type
datacons Room : Room ⟶ Castle Room
datacons Yard : Yard ⟶ Castle Yard
datacons CastleRoom : Room ⟶ Placement Room
datacons CastleYard : Yard ⟶ Placement Yard
datacons Village : Village ⟶ Placement Village

external wander : ∀a. Placement a → ∃b. Placement b

let rec find_castle = efunction
  | CastleRoom x -> Room x
  | CastleYard x -> Yard x
  | Village _ as x ->
    let y = wander x in
    find_castle y"
        [2,"∃a. δ = (Placement a → ∃a.Castle a)"];
    );

  "find castle big" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "find castle big"
"datatype Room
datatype Yard
datatype Garden
datatype Village

datatype Castle : type
datatype Placement : type
datacons Room : Room ⟶ Castle Room
datacons Yard : Yard ⟶ Castle Yard
datacons CastleRoom : Room ⟶ Placement Room
datacons CastleYard : Yard ⟶ Placement Yard
datacons Garden : Garden ⟶ Placement Garden
datacons Village : Village ⟶ Placement Village

external wander : ∀a. Placement a → ∃b. Placement b

let rec find = efunction
  | CastleRoom x -> Room x
  | CastleYard x -> Yard x
  | Garden _ as x ->
    let y = wander x in
    find y
  | Village _ as x ->
    let y = wander x in
    find y"
        [2,"∃a. δ = (Placement a → ∃a.Castle a)"];
    );

  "search castle shortcut" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "search castle shortcut"
"datatype Room
datatype Yard
datatype Village

datatype Castle : type
datatype Placement : type
datacons Room : Room ⟶ Castle Room
datacons Yard : Yard ⟶ Castle Yard
datacons CastleRoom : Room ⟶ Placement Room
datacons Village : Village ⟶ Placement Village

datatype Explore
datacons Ordinary : Explore
datacons Shortcut : Yard ⟶ Explore

external wander : ∀a. Placement a → ∃b. Placement b
external check : ∀a. Placement a → Explore

let rec search = efunction
  | CastleRoom x -> Room x
  | Village _ as x ->
    let y = wander x in
    ematch check y with
    | Ordinary -> search y
    | Shortcut z -> Yard z"
        [2,"∃a. δ = (Placement a → ∃a.Castle a)"];
    );

  "search castle distance" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "find castle distance"
"datatype Room
datatype Yard
datatype Village

datatype Castle : type
datatype Placement : type
datacons Room : Room ⟶ Castle Room
datacons Yard : Yard ⟶ Castle Yard
datacons CastleRoom : Room ⟶ Placement Room
datacons CastleYard : Yard ⟶ Placement Yard
datacons Village : Village ⟶ Placement Village

external wander : ∀a. Placement a → ∃b. Placement b
external closer : ∀a. Placement a → Bool

let rec search = efunction
  | CastleRoom x -> Room x
  | CastleYard x -> Yard x
  | Village _ as x ->
    let y = wander x in
    ematch closer y with
    | True -> search y
    | False -> search x"
        [2,"∃a. δ = (Placement a → ∃a.Castle a)"];
    );

  "search castle distance A/B" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "find castle distance A/B"
"datatype Boolean : type
datatype A
datatype B
datacons Closer : Boolean A
datacons Farther : Boolean B
datatype Room
datatype Yard
datatype Village

datatype Castle : type
datatype Placement : type
datacons Room : Room ⟶ Castle Room
datacons Yard : Yard ⟶ Castle Yard
datacons CastleRoom : Room ⟶ Placement Room
datacons CastleYard : Yard ⟶ Placement Yard
datacons Village : Village ⟶ Placement Village

external wander : ∀a. Placement a → ∃b. Placement b
external closer : ∀a. Placement a → ∃b. Boolean b

let rec search = efunction
  | CastleRoom x -> Room x
  | CastleYard x -> Yard x
  | Village _ as x ->
    let y = wander x in
    let b = closer y in
    ematch b with
    | Closer -> search y
    | Farther -> search x"
        [2,"∃a. δ = (Placement a → ∃a.Castle a)"];
    );

  "castle not existential" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "castle not existential"
"datatype Yard
datatype Village

datatype Castle : type
datatype Placement : type
datacons Yard : Yard ⟶ Castle Yard
datacons CastleYard : Yard ⟶ Placement Yard
datacons Village : Village ⟶ Placement Village

external wander : Village → ∃b. Placement b

let rec search = efunction
  | CastleYard x -> Yard x
  | Village x ->
    let y = wander x in
    search y"
        [2,"∃a. δ = (Placement a → ∃.Castle Yard)"];
    );

  "castle nested not existential" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "castle nested not existential"
"datatype Answer
datacons No : Answer
datacons Nearby : Answer
datatype Yard
datatype Village

datatype Castle : type
datatype Placement : type
datacons Closeby : Castle Yard
datacons Yard : Yard ⟶ Castle Yard
datacons CastleYard : Yard ⟶ Placement Yard
datacons Village : Village ⟶ Placement Village

external wander : Village → ∃b. Placement b
external entrance : Village → Answer

let rec search = efunction
  | CastleYard x -> Yard x
  | Village x ->
    ematch entrance x with
    | Nearby -> Closeby
    | No ->
      let y = wander x in
      search y"
        [2,"∃a. δ = (Placement a → ∃.Castle Yard)"];
    );

  "castle nested existential factored" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "castle nested existential factored"
"datatype Answer
datacons Yes : Answer
datacons No : Answer
datatype Room
datatype Yard
datatype Village

datatype Castle : type
datatype Placement : type
datacons Yard : Yard ⟶ Castle Yard
datacons CastleYard : Yard ⟶ Placement Yard
datacons Village : Village ⟶ Placement Village

external wander : Village → ∃b. Placement b
external entrance : Village → Answer
external enter : ∀a. Placement a → Castle a

let rec search = efunction
  | CastleYard x -> Yard x
  | Village x ->
    let y = wander x in
    ematch entrance x with
    | Yes ->
      enter y
    | No ->
      search y"
        [2,"∃a. δ = (Placement a → ∃a.Castle a)"];
    );

  "castle nested existential" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "castle nested existential"
"datatype Answer
datacons Yes : Answer
datacons No : Answer
datatype Yard
datatype Village
datatype Room
datatype Castle : type
datatype Placement : type
datacons Yard : Yard ⟶ Castle Yard
datacons CastleYard : Yard ⟶ Placement Yard
datacons Village : Village ⟶ Placement Village

external wander : Village → ∃b. Placement b
external entrance : Village → Answer
external enter : ∀a. Placement a → Castle Room

let rec search = efunction
  | CastleYard x -> Yard x
  | Village x ->
    ematch entrance x with
    | Yes ->
      let y = wander x in
      enter y
    | No ->
      let y = wander x in
      search y"
        [2,"∃a. δ = (Placement a → ∃a.Castle a)"];
    );

  "existential by hand" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "existential by hand"
"datatype Place : type
datatype Nearby : type * type
datatype Near : type
datacons Here : ∀a. Place a ⟶ Nearby (a, a)
datacons Near : ∀a,b. Nearby (a, b) ⟶ Near a
datacons Transitive : ∀a,b,c. Nearby (a, b) * Nearby (b, c) ⟶ Nearby (a, c)
external wander : ∀a. Place a → ∃b. (Place b, Nearby (a, b))
external finish : ∀a. Place a → Bool
let rec walk = fun x ->
  match finish x with
  | True -> Near (Here x)
  | False ->
    let y, to_y = wander x in
    match walk y with
    | Near to_z ->
      Near (Transitive (to_y, to_z))"
        [1,"∃a. δ = (Place a → Near a)"];
    );

  "existential with param" >::
    (fun () ->
       skip_if !debug "debug";
       test_case ~more_existential:true "existential with param"
"datatype Place : type
datatype Nearby : type * type
datacons Here : ∀a. Place a ⟶ Nearby (a, a)
datacons Transitive : ∀a,b,c. Nearby (a, b) * Nearby (b, c) ⟶ Nearby (a, c)
external wander : ∀a. Place a → ∃b. (Place b, Nearby (a, b))
external finish : ∀a. Place a → Bool
let rec walk = fun x ->
  ematch finish x with
  | True -> Here x
  | False ->
    let y, to_y = wander x in
    let to_z = walk y in
    Transitive (to_y, to_z)"
        [2,"∃a. δ = (Place a → ∃b.Nearby (a, b))"];
    );

  "universal option" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "universal option"
"datatype Option : type
datacons None : ∀a. Option a
datacons Some : ∀a. a ⟶ Option a

let rec one_of =
  function (Some _ as a) -> (function _ -> a)
  | None -> (function None -> None | (Some _ as b) -> b)"
        [1,"∃a. δ = (Option a → Option a → Option a)"];
    );

  "existential option" >::
    (fun () ->
       skip_if !debug "debug";
       test_case ~more_existential:true "existential option"
"datatype Option : type
datacons None : ∀a. Option a
datacons Some : ∀a. a ⟶ Option a

let rec one_of =
  efunction (Some _ as a) -> (efunction _ -> a)
  | None -> (efunction None -> None | (Some _ as b) -> b)"
        [2,"∃a, b. δ = (Option a → Option b → ∃a.Option a)"];
    );

  "not existential option" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "not existential option"
"datatype Option : type
datacons None : ∀a. Option a
datacons Some : ∀a. a ⟶ Option a
external f : ∀a. a → a → a

let rec one_of =
  efunction (Some a) -> (efunction None -> a | (Some b) -> f a b)
  | None -> (efunction (Some b) -> b)"
        [2,"∃a. δ = (Option a → Option a → ∃.a)"];
    );

  "non-num map not existential poly" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "list without length map not existential poly"
"datatype List : type
datacons LNil : ∀a. List a
datacons LCons : ∀a. a * List a ⟶ List a

let rec map = fun f ->
  efunction LNil -> LNil
    | LCons (x, xs) ->
      let ys = map f xs in
      LCons (f x, ys)"
        [2,"∃a, b. δ = ((a → b) → List a → ∃.List b)"];
    );

  "non-num map not existential mono" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "list without length map not existential mono"
"datatype List : type
datacons LNil : ∀a. List a
datacons LCons : ∀a. a * List a ⟶ List a
datatype Foo
datatype Bar

external f : Foo → Bar

let rec map =
  efunction LNil -> LNil
    | LCons (x, xs) ->
      let ys = map xs in
      LCons (f x, ys)"
        [2,"∃. δ = (List Foo → ∃.List Bar)"];
    );

  "map not existential mono" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "list map not existential mono"
"datatype Elem
datatype List : int
datacons LNil : List 0
datacons LCons : ∀n [0≤n]. Elem * List n ⟶ List(n+1)

external f : Elem → Elem

let rec map =
  efunction LNil -> LNil
    | LCons (x, xs) ->
      let ys = map xs in
      LCons (f x, ys)"
        [2,"∃n. δ = (List n → ∃.List n)"];
    );

  "map not existential poly" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "list map not existential poly"
"datatype List : type * int
datacons LNil : ∀a. List(a, 0)
datacons LCons : ∀n, a [0≤n]. a * List(a, n) ⟶ List(a, n+1)

let rec map = fun f ->
  efunction LNil -> LNil
    | LCons (x, xs) ->
      let ys = map f xs in
      LCons (f x, ys)"
        [2,"∃n, a, b. δ = ((a → b) → List (a, n) → ∃.List (b, n))"];
    );

  "map not existential instance" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "list map not existential instance"
"datatype List : type * int
datacons LNil : ∀a. List(a, 0)
datacons LCons : ∀n, a [0≤n]. a * List(a, n) ⟶ List(a, n+1)
datatype Foo
datatype Bar

external f : Foo → Bar

let rec map =
  efunction LNil -> LNil
    | LCons (x, xs) ->
      let ys = map xs in
      LCons (f x, ys)"
        [2,"∃n. δ = (List (Foo, n) → ∃.List (Bar, n))"];
    );

  "filter mono" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "monomorphic list filter"
"datatype Bar
datatype List : int
datacons LNil : List 0
datacons LCons : ∀n [0≤n]. Bar * List n ⟶ List(n+1)
external f : Bar → Bool

let rec filter =
  efunction LNil -> LNil
    | LCons (x, xs) ->
      ematch f x with
        | True ->
          let ys = filter xs in
          LCons (x, ys)
	| False ->
          filter xs"
        [2,"∃n. δ = (List n → ∃k[k ≤ n ∧ 0 ≤ k].List k)"];

    );

  "filter Bar" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "list filter: Bar"
"datatype List : type * int
datacons LNil : ∀a. List(a, 0)
datacons LCons : ∀n, a [0≤n]. a * List(a, n) ⟶ List(a, n+1)

datatype Bar
external f : Bar → Bool

let rec filter =
  efunction LNil -> LNil
    | LCons (x, xs) ->
      ematch f x with
        | True ->
          let ys = filter xs in
          LCons (x, ys)
	| False ->
          filter xs"
        [2,"∃n. δ = (List (Bar, n) → ∃k[k ≤ n ∧ 0 ≤ k].List (Bar, k))"];
    );

  "filter poly" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "polymorphic list filter"
"datatype List : type * int
datacons LNil : ∀a. List(a, 0)
datacons LCons : ∀n, a [0≤n]. a * List(a, n) ⟶ List(a, n+1)

let rec filter = fun f ->
  efunction LNil -> LNil
    | LCons (x, xs) ->
      ematch f x with
        | True ->
          let ys = filter f xs in
          LCons (x, ys)
	| False ->
          filter f xs"
        [2,"∃n, a.
  δ =
    ((a → Bool) → List (a, n) → ∃k[k ≤ n ∧ 0 ≤ k].List (a, k))"];
    );

  "poly filter map" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "list filter map"
"datatype List : type * int
datacons LNil : ∀a. List(a, 0)
datacons LCons : ∀n, a [0≤n]. a * List(a, n) ⟶ List(a, n+1)

let rec filter = fun f g ->
  efunction LNil -> LNil
    | LCons (x, xs) ->
      ematch f x with
        | True ->
          let ys = filter f g xs in
          LCons (g x, ys)
	| False ->
          filter f g xs"
        [2,"∃n, a, b.
  δ =
    ((a → Bool) → (a → b) → List (a, n) → ∃k[k ≤ n ∧
       0 ≤ k].List (b, k))"];
    );

  "binary upper bound-wrong" >::
    (fun () ->
       skip_if !debug "debug";
       (* We need to expand the branch when the first argument is
          [Zero] from [efunction b -> b] to the cases as below, to
          convey the fact that the numerical parameter is non-negative. *)
       test_case "binary upper bound -- bitwise or"
"datatype Binary : int
datacons Zero : Binary 0
datacons PZero : ∀n [0≤n]. Binary n ⟶ Binary(2 n)
datacons POne : ∀n [0≤n]. Binary n ⟶ Binary(2 n + 1)

let rec ub = efunction
  | Zero -> (efunction b -> b)
  | PZero a1 as a ->
      (efunction Zero -> a
        | PZero b1 ->
          let r = ub a1 b1 in
          PZero r
        | POne b1 ->
          let r = ub a1 b1 in
          POne r)
  | POne a1 as a ->
      (efunction Zero -> a
        | PZero b1 ->
          let r = ub a1 b1 in
          POne r
        | POne b1 ->
          let r = ub a1 b1 in
          POne r)"
        [2,"∃n, k.
  δ = (Binary k → Binary n → ∃i[i ≤ n + k ∧ n ≤ i].Binary i)"]
    );

  "binary upper bound expanded" >::
    (fun () ->
       skip_if !debug "debug";
       (* We need to expand the branch when the first argument is
          [Zero] from [efunction b -> b] to the cases as below, to
          convey the fact that the numerical parameter is non-negative. *)
       test_case "binary upper bound -- bitwise or"
"datatype Binary : int
datacons Zero : Binary 0
datacons PZero : ∀n [0≤n]. Binary(n) ⟶ Binary(n+n)
datacons POne : ∀n [0≤n]. Binary(n) ⟶ Binary(n+n+1)

let rec ub = efunction
  | Zero ->
      (efunction Zero -> Zero
        | PZero b1 as b -> b
        | POne b1 as b -> b)
  | PZero a1 as a ->
      (efunction Zero -> a
        | PZero b1 ->
          let r = ub a1 b1 in
          PZero r
        | POne b1 ->
          let r = ub a1 b1 in
          POne r)
  | POne a1 as a ->
      (efunction Zero -> a
        | PZero b1 ->
          let r = ub a1 b1 in
          POne r
        | POne b1 ->
          let r = ub a1 b1 in
          POne r)"
        [2,"∃n, k.
  δ =
    (Binary k → Binary n → ∃i[i ≤ n + k ∧ n ≤ i ∧
       k ≤ i].Binary i)"]
    );

  "nested recursion simple eval" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "nested recursion eval with literal numbers only"
"datatype Term : type
datatype Calc : int

external let is_zero : ∀i. Integer i → Bool = \"(=) 0\"

datacons Lit : ∀k. Integer k ⟶ Calc k

datacons IsZero : ∀k. Calc k ⟶ Term Bool
datacons If : ∀a. Term Bool * Term a * Term a ⟶ Term a

let rec eval =
  let rec calc =
    function
    | Lit i -> i in
  function
  | IsZero x -> is_zero (calc x)
  | If (b, t, e) -> match eval b with True -> eval t | False -> eval e"

        [1, "∃a. δ = (Term a → a)";
        2, "∃n. δ = (Calc n → Integer n)"]
    );

  "nested recursion eval" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "nested recursion eval with plus only"
"datatype Term : type
datatype Calc : int

external let is_zero : ∀i. Integer i → Bool = \"(=) 0\"

datacons Lit : ∀k. Integer k ⟶ Calc k
datacons Plus : ∀i,j. Calc i * Calc j ⟶ Calc (i+j)

datacons IsZero : ∀k. Calc k ⟶ Term Bool
datacons If : ∀a. Term Bool * Term a * Term a ⟶ Term a
datacons Pair : ∀a, b. Term a * Term b ⟶ Term (a, b)
datacons Fst : ∀a, b. Term (a, b) ⟶ Term a
datacons Snd : ∀a, b. Term (a, b) ⟶ Term b

let rec eval =
  let rec calc =
    function
    | Lit i -> i
    | Plus (i, j) -> calc i + calc j in
  function
  | IsZero x -> is_zero (calc x)
  | If (b, t, e) -> (match eval b with True -> eval t | False -> eval e)
  | Pair (x, y) -> eval x, eval y
  | Fst p -> (match eval p with x, y -> x)
  | Snd p -> (match eval p with x, y -> y)"

        [1, "∃a. δ = (Term a → a)";
        2, "∃n. δ = (Calc n → Integer n)"]
    );

  "mutual recursion simple calc" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "mutual recursion simple universal eval and existential calc"
"datatype Term : type
datatype Calc

external let is_zero : ∀i. Integer i → Bool = \"(=) 0\"
external let cond : ∀i,j. Bool → Integer i → Integer j → ∃k. Integer k = \"fun c a b -> if c then a else b\"

datacons Lit : ∀k. Integer k ⟶ Calc
datacons Cond : Term Bool * Calc * Calc ⟶ Calc

datacons IsZero : Calc ⟶ Term Bool
datacons If : ∀a. Term Bool * Term a * Term a ⟶ Term a

let rec eval =
  let rec calc =
    efunction
    | Lit i -> i
    | Cond (b, t, e) ->
      let rt = calc t in
      let re = calc e in
      cond (eval b) rt re in
  function
  | IsZero x -> let r = calc x in is_zero r
  | If (b, t, e) -> match eval b with True -> eval t | False -> eval e"

        [2, "∃a. δ = (Term a → a)";
        3, "∃. δ = (Calc → ∃n.Integer n)"]
    );

  "mutual recursion medium calc" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "mutual recursion universal eval and existential calc"
"datatype Term : type
datatype Calc

external let is_zero : ∀i. Integer i → Bool = \"(=) 0\"
external let cond : ∀i,j. Bool → Integer i → Integer j → ∃k. Integer k = \"fun c a b -> if c then a else b\"

datacons Lit : ∀k. Integer k ⟶ Calc
datacons Cond : Term Bool * Calc * Calc ⟶ Calc

datacons IsZero : Calc ⟶ Term Bool
datacons If : ∀a. Term Bool * Term a * Term a ⟶ Term a
datacons Pair : ∀a, b. Term a * Term b ⟶ Term (a, b)

let rec eval =
  let rec calc =
    efunction
    | Lit i -> i
    | Cond (b, t, e) ->
      let rt = calc t in
      let re = calc e in
      cond (eval b) rt re in
  function
  | IsZero x -> let r = calc x in is_zero r
  | If (b, t, e) -> (match eval b with True -> eval t | False -> eval e)
  | Pair (x, y) -> eval x, eval y"

        [2, "∃a. δ = (Term a → a)";
        3, "∃. δ = (Calc → ∃n.Integer n)"]
    );

  "mutual recursion calc" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "mutual recursion universal eval and existential calc"
"datatype Term : type
datatype Calc

external let mult : ∀i,j. Integer i → Integer j → ∃k. Integer k = \"(*)\"
external let is_zero : ∀i. Integer i → Bool = \"(=) 0\"
external let cond : ∀i,j. Bool → Integer i → Integer j → ∃k. Integer k = \"fun c a b -> if c then a else b\"

datacons Lit : ∀k. Integer k ⟶ Calc
datacons Plus : Calc * Calc ⟶ Calc
datacons Mult : Calc * Calc ⟶ Calc
datacons Cond : Term Bool * Calc * Calc ⟶ Calc

datacons IsZero : Calc ⟶ Term Bool
datacons If : ∀a. Term Bool * Term a * Term a ⟶ Term a
datacons Pair : ∀a, b. Term a * Term b ⟶ Term (a, b)
datacons Fst : ∀a, b. Term (a, b) ⟶ Term a
datacons Snd : ∀a, b. Term (a, b) ⟶ Term b

let rec eval =
  let rec calc =
    efunction
    | Lit i -> i
    | Plus (x, y) ->
      let rx = calc x in
      let ry = calc y in
      rx + ry
    | Mult (x, y) ->
      let rx = calc x in
      let ry = calc y in
      mult rx ry
    | Cond (b, t, e) ->
      let rt = calc t in
      let re = calc e in
      cond (eval b) rt re in
  function
  | IsZero x -> let r = calc x in is_zero r
  | If (b, t, e) -> (match eval b with True -> eval t | False -> eval e)
  | Pair (x, y) -> eval x, eval y
  | Fst p -> (match eval p with x, y -> x)
  | Snd p -> (match eval p with x, y -> y)"

        [2, "∃a. δ = (Term a → a)";
        3, "∃. δ = (Calc → ∃n.Integer n)"]
    );

  (* TODO: mutual recursion where the nested function has nontrivial
     postcondition, which needs to be bootstrapped from its
     non-recursive part. *)

  "local defs simple" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "local defs simple"
"datatype Box : type
datacons Int : Int ⟶ Box Int
datacons String : String ⟶ Box String
external let fI : Int → Int → Int = \"(*)\"
external let fS : String → String → String = \"(@)\"

let rec foo =
  function
  | Int x -> let rec bar = fun y -> fI x y in bar x
  | String x -> let rec baz = fun y -> fS x y in baz x"

        [1, "∃a. δ = (Box a → a)"]
    );

  "local recursion simple" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "local defs simple"
"datatype Box : type
datacons Int : Int ⟶ Box Int
datacons String : String ⟶ Box String
external let fI : Int → Int → Int = \"(*)\"
external let decrI : Int → Int = \"fun i -> i - 1\"
external let zero_p : Int → Bool = \"(=) 0\"
external let one : Int = \"1\"
external let fS : String → String → String = \"(@)\"
external let decrS : String → String =
  \"fun s -> String.sub s 1 (String.length s - 1)\"
external let empty_p : String → Bool = \"fun s -> String.length s = 0\"

let rec foo =
  function
  | Int x ->
    let rec bar = fun y ->
      match zero_p y with
      | True -> one
      | False -> fI y (bar (decrI y)) in
    bar x
  | String x ->
    let rec baz = fun y ->
      match empty_p y with
      | True -> \"\"
      | False -> fS y (baz (decrS y)) in
    baz x"

        [1, "∃a. δ = (Box a → a)"]
    );

  "nonrec simple" >::
    (fun () ->
       skip_if !debug "debug";
       test_nonrec_case "nonrec simple"
"datatype Order : int * int
external compare : ∀i, j. Integer i → Integer j → (Order (i, j), Int)
let cmp7and8, res = compare 7 8
"
        [1, "(Order (7, 8), Int)"];

    );

  (* More non-recursive [let] tests are performed in {!InvarGenTTest}. *)

  "binomial heap--rank" >::
    (fun () ->
       skip_if !debug "debug";
       (* Here [rank] is defined using [let rec], the correct [let]
          forms are tested from {!InvarGenTTest}. *)
       test_case "binomial heap--rank"
"datatype Tree : type * int
datatype Forest : type * int

datacons Node : ∀a, k [0≤k]. Integer k * a * Forest (a, k) ⟶ Tree (a, k)
datacons TCons :
  ∀a, n [0≤n]. Tree (a, n) * Forest (a, n) ⟶ Forest (a, n+1)
datacons TNil : ∀a. Forest (a, 0)

let rec rank = function Node (r, _, _) -> r
"
        [1,"∃n, a. δ = (Tree (a, n) → Integer n)"];
    );

  "binomial heap--link" >::
    (fun () ->
       skip_if !debug "debug";
       (* Here [link] is defined using [let rec], the correct [let]
          forms are tested from {!InvarGenTTest}. *)
       test_case "binomial heap--link"
"datatype Tree : type * int
datatype Forest : type * int

datacons Node : ∀a, k [0≤k]. Integer k * a * Forest (a, k) ⟶ Tree (a, k)
datacons TCons :
  ∀a, n [0≤n]. Tree (a, n) * Forest (a, n) ⟶ Forest (a, n+1)
datacons TNil : ∀a. Forest (a, 0)

external let leq : ∀a. a → a → Bool = \"(<=)\"

let rec link = function
  | (Node (r, x1, c1) as t1), (Node (_, x2, c2) as t2) ->
    match leq x1 x2 with
    | True -> Node (r+1, x1, TCons (t2, c1))
    | False -> Node (r+1, x2, TCons (t1, c2))
"
        [1,"∃n, a. δ = ((Tree (a, n), Tree (a, n)) → Tree (a, n + 1))"];
    );

  "unary minimum expanded" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "unary minimum expanded"
"datatype Unary : int
datacons UNil : Unary 0
datacons UCons : ∀n [0≤n]. Unary n ⟶ Unary (n+1)

let rec zip =
  efunction
    | UNil, UNil -> UNil
    | UNil, UCons _ -> UNil
    | UCons _, UNil -> UNil
    | UCons xs, UCons ys ->
      let zs = zip (xs, ys) in
      UCons zs"
        [2,"∃n, k. δ = ((Unary n, Unary k) → ∃i[i=min (n, k)].Unary i)"]
    );

  "unary minimum asserted 1" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "unary minimum asserted 1"
"datatype Unary : int
datacons UNil : Unary 0
datacons UCons : ∀n [0≤n]. Unary n ⟶ Unary (n+1)
external num_of_unary : ∀n. Unary n → Integer n

let rec zip =
  efunction
    | UNil, u when num_of_unary u + 1 <= 0 -> assert false
    | UNil, u when 0 <= num_of_unary u -> UNil
    | UCons _, UNil -> UNil
    | UCons xs, UCons ys ->
      let zs = zip (xs, ys) in
      UCons zs"
        [2,"∃n, k. δ = ((Unary n, Unary k) → \
            ∃i[i=min (n, k)].Unary i) ∧ 0 ≤ k"]
    );

  "unary minimum asserted 2" >::
    (fun () ->
       skip_if !debug "debug";
       test_case ~guess_from_postcond:false "unary minimum asserted 2"
"datatype Unary : int
datacons UNil : Unary 0
datacons UCons : ∀n [0≤n]. Unary n ⟶ Unary (n+1)
external num_of_unary : ∀n. Unary n → Integer n

let rec zip =
  efunction
    | UNil, u when num_of_unary u + 1 <= 0 -> assert false
    | UNil, u when 0 <= num_of_unary u -> UNil
    | UCons _, UNil -> UNil
    | UCons xs, UCons ys ->
      let zs = zip (xs, ys) in
      UCons zs"
        [2,"∃n, k. δ = ((Unary n, Unary k) → ∃i[i=min (n, k)].Unary i) \
            ∧ 0 ≤ k"]
    );

  "unary minimum asserted 3" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "unary minimum asserted 3"
"datatype Unary : int
datacons UNil : Unary 0
datacons UCons : ∀n [0≤n]. Unary n ⟶ Unary (n+1)
external num_of_unary : ∀n. Unary n → Integer n

let rec zip =
  efunction
    | _, u when num_of_unary u + 1 <= 0 -> assert false
    | u, _ when num_of_unary u + 1 <= 0 -> assert false
    | UNil, u when 0 <= num_of_unary u -> UNil
    | u, UNil when 0 <= num_of_unary u -> UNil
    | UCons xs, UCons ys ->
      let zs = zip (xs, ys) in
      UCons zs"
        [2,"∃n, k. δ = ((Unary n, Unary k) → ∃i[i=min (n, k)].Unary i) ∧
  0 ≤ k ∧ 0 ≤ n"]
    );

  "list zip prefix expanded" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "list zip prefix expanded"
"datatype List : type * int
datacons LNil : ∀a. List(a, 0)
datacons LCons : ∀n, a [0≤n]. a * List(a, n) ⟶ List(a, n+1)

let rec zip =
  efunction
    | LNil, LNil -> LNil
    | LNil, LCons (_, _) -> LNil
    | LCons (_, _), LNil -> LNil
    | LCons (x, xs), LCons (y, ys) ->
      let zs = zip (xs, ys) in
      LCons ((x, y), zs)"
        [2,"∃n, k, a, b.
  δ = ((List (a, n), List (b, k)) → ∃i[i=min (k, n)].List ((a, b), i))"]
    );

  "unary maximum expanded" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "unary maximum"
"datatype Unary : int
datacons UNil : Unary 0
datacons UCons : ∀n [0≤n]. Unary n ⟶ Unary (n+1)

let rec map2 =
  efunction
    | UNil, UNil -> UNil
    | UNil, (UCons _ as l) -> l
    | (UCons _ as l), UNil -> l
    | UCons xs, UCons ys ->
      let zs = map2 (xs, ys) in
      UCons zs"
        (* The constraint i ≤ n + k is theoretically not redundant
           because n, k in principle could be negative. *)
        [2,"∃n, k.
  δ = ((Unary n, Unary k) → ∃i[i ≤ n + k ∧ i=max (k, n)].Unary i)"]
    );

  "list map2 with postfix expanded" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "list map2 with postfix expanded"
"datatype List : type * int
datacons LNil : ∀a. List(a, 0)
datacons LCons : ∀n, a [0≤n]. a * List(a, n) ⟶ List(a, n+1)

let rec map2 = fun f ->
  efunction
    | LNil, LNil -> LNil
    | LNil, (LCons (_, _) as l) -> l
    | (LCons (_, _) as l), LNil -> l
    | LCons (x, xs), LCons (y, ys) ->
      let zs = map2 f (xs, ys) in
      LCons (f x y, zs)"
(* We have i ≤ n + k because n and k are not guaranteed to be
   non-negative. *)
        [2,"∃n, k, a.
  δ =
    ((a → a → a) → (List (a, n), List (a, k)) → ∃i[i ≤ n + k ∧
       i=max (k, n)].List (a, i))"]
    );


  "list filter-zip prefix" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "list filter-zip prefix"
"datatype List : type * int
datacons LNil : ∀a. List(a, 0)
datacons LCons : ∀n, a [0≤n]. a * List(a, n) ⟶ List(a, n+1)

let rec filter_zip = fun f ->
  efunction
    | LNil, LNil -> LNil
    | LNil, LCons (_, _) -> LNil
    | LCons (_, _), LNil -> LNil
    | LCons (x, xs), LCons (y, ys) ->
      let zs = filter_zip f (xs, ys) in
      ematch f x y with
      | True -> LCons ((x, y), zs)
      | False -> zs"
        [2,"∃n, k, a, b.
  δ =
    ((a → b → Bool) → (List (a, n), List (b, k)) → ∃i[i ≤ n ∧
       i ≤ k ∧ 0 ≤ i].List ((a, b), i))"]
    );

  "list filter-map2 with postfix" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "list filter-map2 with postfix"
"datatype List : type * int
datacons LNil : ∀a. List(a, 0)
datacons LCons : ∀n, a [0≤n]. a * List(a, n) ⟶ List(a, n+1)

let rec filter_map2 = fun p f ->
  efunction
    | LNil, LNil -> LNil
    | LNil, (LCons (_, _) as l) -> l
    | (LCons (_, _) as l), LNil -> l
    | LCons (x, xs), LCons (y, ys) ->
      let zs = filter_map2 p f (xs, ys) in
      ematch p x y with
      | True -> LCons (f x y, zs)
      | False -> zs"
        [2,"∃n, k, a.
  δ =
    ((a → a → Bool) → (a → a → a) →
       (List (a, n), List (a, k)) → ∃i[k ≤ n + i ∧ n ≤ k + i ∧
       i≤max (n, k)].List (a, i))"]
    );

  "list filter-map2 with filter postfix mono" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "list filter-map2 with filter postfix mono"
"datatype Bar
datatype List : int
datacons LNil : ∀a. List 0
datacons LCons : ∀n [0≤n]. Bar * List n ⟶ List(n+1)
external p : Bar → Bar → Bool
external q : Bar → Bool
external f : Bar → Bar → Bar

let rec filter_map2 =
  efunction
    | LNil, LNil -> LNil
    | LNil, LCons (y, ys) ->
      let zs = filter_map2 (LNil, ys) in
      (ematch q y with
      | True -> LCons (y, zs)
      | False -> zs)
    | LCons (x, xs), LNil ->
      let zs = filter_map2 (xs, LNil) in
      (ematch q x with
      | True -> LCons (x, zs)
      | False -> zs)
    | LCons (x, xs), LCons (y, ys) ->
      let zs = filter_map2 (xs, ys) in
      ematch p x y with
      | True -> LCons (f x y, zs)
      | False -> zs"
        [2,"∃n, k.
  δ =
    ((List n, List k) → ∃i[i ≤ n + k ∧ 0 ≤ i ∧
       i≤max (k, n)].List i)"]
    );

  "non-num no postcond list filter-map2 with filter postfix" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "non-num no postcond list filter-map2 with filter postfix"
"datatype List : type
datacons LNil : ∀a. List a
datacons LCons : ∀a. a * List a ⟶ List a

let rec filter_map2 = fun p q r f g h ->
  function
    | LNil, LNil -> LNil
    | LNil, LCons (y, ys) ->
      let zs = filter_map2 p q r f g h (LNil, ys) in
      (match r y with
      | True -> LCons (h y, zs)
      | False -> zs)
    | LCons (x, xs), LNil ->
      let zs = filter_map2 p q r f g h (xs, LNil) in
      (match q x with
      | True -> LCons (g x, zs)
      | False -> zs)
    | LCons (x, xs), LCons (y, ys) ->
      let zs = filter_map2 p q r f g h (xs, ys) in
      match p x y with
      | True -> LCons (f x y, zs)
      | False -> zs"
        [1,"∃a, b, c.
  δ =
    ((b → c → Bool) → (b → Bool) → (c → Bool) →
       (b → c → a) → (b → a) → (c → a) → (List b, List c) →
       List a)"]
    );

  "non-num list filter-map2 with filter postfix" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "non-num list filter-map2 with filter postfix"
"datatype List : type
datacons LNil : ∀a. List a
datacons LCons : ∀a. a * List a ⟶ List a

let rec filter_map2 = fun p q r f g h ->
  efunction
    | LNil, LNil -> LNil
    | LNil, LCons (y, ys) ->
      let zs = filter_map2 p q r f g h (LNil, ys) in
      (ematch r y with
      | True -> LCons (h y, zs)
      | False -> zs)
    | LCons (x, xs), LNil ->
      let zs = filter_map2 p q r f g h (xs, LNil) in
      (ematch q x with
      | True -> LCons (g x, zs)
      | False -> zs)
    | LCons (x, xs), LCons (y, ys) ->
      let zs = filter_map2 p q r f g h (xs, ys) in
      ematch p x y with
      | True -> LCons (f x y, zs)
      | False -> zs"
        [2,"∃a, b, c.
  δ =
    ((b → c → Bool) → (b → Bool) → (c → Bool) →
       (b → c → a) → (b → a) → (c → a) → (List b, List c) →
       ∃.List a)"]
    );

  "list filter-map2 with filter postfix" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "list filter-map2 with filter postfix"
"datatype List : type * int
datacons LNil : ∀a. List(a, 0)
datacons LCons : ∀n, a [0≤n]. a * List(a, n) ⟶ List(a, n+1)

let rec filter_map2 = fun p q r f g h ->
  efunction
    | LNil, LNil -> LNil
    | LNil, LCons (y, ys) ->
      let zs = filter_map2 p q r f g h (LNil, ys) in
      (ematch r y with
      | True -> LCons (h y, zs)
      | False -> zs)
    | LCons (x, xs), LNil ->
      let zs = filter_map2 p q r f g h (xs, LNil) in
      (ematch q x with
      | True -> LCons (g x, zs)
      | False -> zs)
    | LCons (x, xs), LCons (y, ys) ->
      let zs = filter_map2 p q r f g h (xs, ys) in
      ematch p x y with
      | True -> LCons (f x y, zs)
      | False -> zs"
        [2,"∃n, k, a, b, c.
  δ =
    ((b → c → Bool) → (b → Bool) → (c → Bool) →
       (b → c → a) → (b → a) → (c → a) →
       (List (b, n), List (c, k)) → ∃i[i ≤ n + k ∧ 0 ≤ i ∧
       i≤max (k, n)].List (a, i))"]
    );

  "list map2 with filter postfix" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "list map2 with filter postfix"
"datatype List : type * int
datacons LNil : ∀a. List(a, 0)
datacons LCons : ∀n, a [0≤n]. a * List(a, n) ⟶ List(a, n+1)

let rec map2_filter = fun q r f g h ->
  efunction
    | LNil, LNil -> LNil
    | LNil, LCons (y, ys) ->
      let zs = map2_filter q r f g h (LNil, ys) in
      (ematch r y with
      | True -> LCons (h y, zs)
      | False -> zs)
    | LCons (x, xs), LNil ->
      let zs = map2_filter q r f g h (xs, LNil) in
      (ematch q x with
      | True -> LCons (g x, zs)
      | False -> zs)
    | LCons (x, xs), LCons (y, ys) ->
      let zs = map2_filter q r f g h (xs, ys) in
      LCons (f x y, zs)"
        [2,"∃n, k, a, b, c.
  δ =
    ((b → Bool) → (c → Bool) → (b → c → a) → (b → a) →
       (c → a) → (List (b, n), List (c, k)) → ∃i[0 ≤ i ∧
       i ≤ n + k ∧ i≤max (n, k) ∧ min (n, k)≤i].List (a, i))"]
    );

  "avl_tree--height" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--height"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)

let height = function
  | Empty -> 0
  | Node (_, _, _, k) -> k"
        [1,"∃n, a. δ = (Avl (a, n) → Integer n)"];
    );

  "avl_tree--create" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--create"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)

external height : ∀a,n. Avl (a, n) → Integer n

let create = fun l x r ->
  ematch height l, height r with
  | i, j when j <= i -> Node (l, x, r, i+1)
  | i, j when i <= j -> Node (l, x, r, j+1)"
        [2,"∃n, k, a.
  δ =
    (Avl (a, k) → a → Avl (a, n) →
       ∃i[i=max (k + 1, n + 1)].Avl (a, i)) ∧
  k ≤ n + 2 ∧ 0 ≤ k ∧ n ≤ k + 2 ∧ 0 ≤ n"];
    );

  "avl_tree--create2" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--create2"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)

external height : ∀a,n. Avl (a, n) → Integer n

let create = fun l x r ->
  eif height l <= height r then Node (l, x, r, height r + 1)
  else Node (l, x, r, height l + 1)"
        [2,"∃n, k, a.
  δ =
    (Avl (a, k) → a → Avl (a, n) →
       ∃i[i=max (n + 1, k + 1)].Avl (a, i)) ∧
  k ≤ n + 2 ∧ 0 ≤ k ∧ n ≤ k + 2 ∧ 0 ≤ n"];
    );

  "avl_tree--singleton" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--height"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)

let singleton = fun x -> Node (Empty, x, Empty, 1)"
        [1,"∃a. δ = (a → Avl (a, 1))"];
    );

  "avl_tree--min_binding" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--height"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)

let rec min_binding = function
  | Empty -> assert false
  | Node (Empty, x, r, _) -> x
  | Node ((Node (_,_,_,_) as l), x, r, _) -> min_binding l"
        [1,"∃n, a. δ = (Avl (a, n) → a) ∧ 1 ≤ n"];
    );

  "avl_tree--rotr-simple" >::
    (fun () ->
       skip_if !debug "debug";
       let source =
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external singleton : ∀a. a → Avl (a, 1)

let rotr = efunction (* hl = hr + 3 *)
    | Empty, x, r -> assert false
    | Node (ll, lx, lr, hl), x, r ->
      (ematch height ll, height lr, height r with
      | _, _, hr when hr+1 <= 0 -> assert false
      | _, _, hr when hl <= hr+2 -> assert false
      | _, _, hr when hr+4 <= hl -> assert false
      | m, n, _ when n <= m ->
        let r' = create lr x r in
        create ll lx r'
      | m, n, _ when m+1 <= n ->
        (ematch lr with
        | Empty -> assert false
        | Node (lrl, lrx, lrr, _) ->
          let l' = create ll lx lrl in
          let r' = create lrr x r in
          create l' lrx r'))
" in
       test_case "avl_tree--rotr-simple" source
        (* Converges at pass 3 once unchanged [tpar] preserves [Extype]
           instantiation (#652), instead of stalling until pass-8 widening;
           under [0 ≤ n], [3 ≤ k ∧ n + 3 ≤ k ∧ k ≤ max (n + 4, n + 3)] is
           equivalent to [n + 3 ≤ k ∧ k ≤ n + 4]. *)
        [2,"∃n, a.
  δ =
    ((Avl (a, n + 3), a, Avl (a, n)) → ∃k[3 ≤ k ∧ n + 3 ≤ k ∧
       k≤max (n + 4, n + 3)].Avl (a, k)) ∧
  0 ≤ n"];
       let _, annot = InvarGenTTest.infer_source ~check:true source in
       let last = List.hd (List.rev annot) in
       assert_equal ~cmp:InvarGenTTest.equal_signature_tokens ~printer:Fun.id
         "val rotr : ∀n, a[0 ≤ n].
          (Avl (a, n + 3), a, Avl (a, n)) → ∃k[n + 3 ≤ k ∧ k ≤ n + 4].Avl (a, k)"
         (Format.asprintf "%a" pr_signature [last])
    );

  "avl_tree--rotr-simple2" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--rotr-simple2"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external singleton : ∀a. a → Avl (a, 1)

let rotr = efunction
    | Empty, x, r -> assert false
    | Node (ll, lx, lr, hl), x, r ->
      assert num 0 <= height r;
      assert type hl = height r + 3;
      (ematch height ll, height lr with
      | m, n when n <= m ->
        let r' = create lr x r in
        create ll lx r'
      | m, n when m+1 <= n ->
        (ematch lr with
        | Empty -> assert false
        | Node (lrl, lrx, lrr, _) ->
          let l' = create ll lx lrl in
          let r' = create lrr x r in
          create l' lrx r'))
"
        [2,"∃n, a.
  δ =
    ((Avl (a, n + 3), a, Avl (a, n)) → ∃k[n + 3 ≤ k ∧
       k ≤ n + 4].Avl (a, k)) ∧
  0 ≤ n"];
    );

  "avl_tree--rotr-simple3" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--rotr-simple2"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external singleton : ∀a. a → Avl (a, 1)

let rotr = efunction
    | Empty, x, r -> assert false
    | Node (ll, lx, lr, hl), x, r ->
      let hr = height r in
      assert num 0 <= hr;
      assert type hl = hr + 3;
      (ematch height ll, height lr with
      | m, n when n <= m ->
        let r' = create lr x r in
        create ll lx r'
      | m, n when m+1 <= n ->
        (ematch lr with
        | Empty -> assert false
        | Node (lrl, lrx, lrr, _) ->
          let l' = create ll lx lrl in
          let r' = create lrr x r in
          create l' lrx r'))
"
        [2,"∃n, a.
  δ =
    ((Avl (a, n + 3), a, Avl (a, n)) → ∃k[k ≤ n + 4 ∧
       n + 3 ≤ k].Avl (a, k)) ∧
  0 ≤ n"];
    );

  "avl_tree--rotr" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--rotr"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external singleton : ∀a. a → Avl (a, 1)

let rotr = fun l x r -> (* hl = hr + 3 *)
    ematch l with
    | Empty -> assert false
    | Node (ll, lx, lr, _) ->
      eif height lr <= height ll then
        let r' = create lr x r in
        create ll lx r'
      else
        ematch lr with
        | Empty -> assert false
        | Node (lrl, lrx, lrr, _) ->
          let l' = create ll lx lrl in
          let r' = create lrr x r in
          create l' lrx r'
"
        [2,"∃n, k, a.
  δ =
    (Avl (a, k) → a → Avl (a, n) → ∃n[k ≤ n ∧
       n ≤ k + 1].Avl (a, n)) ∧
  k ≤ n + 3 ∧ n + 2 ≤ k ∧ 0 ≤ n"];
    );

  (* The [rotl] functions are symmetrical to [rotr]. *)
  "avl_tree--rotl-simple" >::
    (fun () ->
       skip_if !debug "debug";
       let source =
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external singleton : ∀a. a → Avl (a, 1)

let rotl = efunction (* hl + 3 = hr *)
    | l, x, Empty -> assert false
    | l, x, Node (rl, rx, rr, hr) ->
      (ematch height rr, height rl, height l with
      | _, _, hl when hl+1 <= 0 -> assert false
      | _, _, hl when hr <= hl+2 -> assert false
      | _, _, hl when hl+4 <= hr -> assert false
      | m, n, _ when n <= m ->
        let l' = create l x rl in
        create l' rx rr
      | m, n, _ when m+1 <= n ->
        (ematch rl with
        | Empty -> assert false
        | Node (rll, rlx, rlr, _) ->
          let l' = create l x rll in
          let r' = create rlr rx rr in
          create l' rlx r'))
" in
       test_case "avl_tree--rotl-simple" source
        (* Converges at pass 3 (#652); equivalent to [n + 3 ≤ k ∧ k ≤ n + 4]
           under [0 ≤ n]. *)
        [2,"∃n, a.
  δ =
    ((Avl (a, n), a, Avl (a, n + 3)) → ∃k[3 ≤ k ∧ k ≤ n + 4 ∧ n + 3 ≤ k ∧
       k≤max (n + 4, n + 3)].Avl (a, k)) ∧
  0 ≤ n"];
       let _, annot = InvarGenTTest.infer_source ~check:true source in
       let last = List.hd (List.rev annot) in
       assert_equal ~cmp:InvarGenTTest.equal_signature_tokens ~printer:Fun.id
         "val rotl : ∀n, a[0 ≤ n].
          (Avl (a, n), a, Avl (a, n + 3)) → ∃k[n + 3 ≤ k ∧ k ≤ n + 4].Avl (a, k)"
         (Format.asprintf "%a" pr_signature [last])
    );

  "avl_tree--rotl-simple2" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--rotl-simple2"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external singleton : ∀a. a → Avl (a, 1)

let rotl = efunction
    | l, x, Empty -> assert false
    | l, x, Node (rl, rx, rr, hr) ->
      assert num 0 <= height l;
      assert type hr = height l + 3;
      (ematch height rr, height rl with
      | m, n when n <= m ->
        let l' = create l x rl in
        create l' rx rr
      | m, n when m+1 <= n ->
        (ematch rl with
        | Empty -> assert false
        | Node (rll, rlx, rlr, _) ->
          let l' = create l x rll in
          let r' = create rlr rx rr in
          create l' rlx r'))
"
        [2,"∃n, a.
  δ =
    ((Avl (a, n), a, Avl (a, n + 3)) → ∃k[k ≤ n + 4 ∧
       n + 3 ≤ k].Avl (a, k)) ∧
  0 ≤ n"];
    );

  "avl_tree--rotl" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--rotl"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external singleton : ∀a. a → Avl (a, 1)

let rotl = fun l x r -> (* hl + 3 = hr *)
    ematch r with
    | Empty -> assert false
    | Node (rl, rx, rr, _) ->
      eif height rl <= height rr then
        let l' = create l x rl in
        create l' rx rr
      else
        ematch rl with
        | Empty -> assert false
        | Node (rll, rlx, rlr, _) ->
          let l' = create l x rll in
          let r' = create rlr rx rr in
          create l' rlx r'
"
        [2,"∃n, k, a.
  δ =
    (Avl (a, k) → a → Avl (a, n) → ∃k[k ≤ n + 1 ∧
       n ≤ k].Avl (a, k)) ∧
  k + 2 ≤ n ∧ 0 ≤ k ∧ n ≤ k + 3"];
    );

  "avl_tree--add-simple" >::
    (fun () ->
       skip_if !debug "debug";
       test_case ~no_num_abduction:true "avl_tree--add-simple"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)
datatype LinOrder
datacons LT : LinOrder
datacons EQ : LinOrder
datacons GT : LinOrder
external let compare : ∀a. a → a → LinOrder =
  \"fun x y -> let c=Stdlib.compare x y in
              if c<0 then LT else if c=0 then EQ else GT\"

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external rotr :
  ∀n, a. Avl (a, n+3) → a → Avl (a, n) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)
external rotl :
  ∀n, a. Avl (a, n) → a → Avl (a, n+3) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)

let rec add = fun x -> efunction
  | Empty -> Node (Empty, x, Empty, 1)
  | Node (l, y, r, h) ->
    ematch compare x y, height l, height r with
    | EQ, _, _ -> Node (l, x, r, h)
    | LT, hl, hr ->
      let l' = add x l in
      (ematch height l' with
       | hl' when hl' <= hr+2 -> create l' y r
       | hl' when hr+3 <= hl' -> rotr l' y r)
    | GT, hl, hr ->
      let r' = add x r in
      (ematch height r' with
       | hr' when hr' <= hl+2 -> create l y r'
       | hr' when hl+3 <= hr' -> rotl l y r')
"
        [2,"∃n, a.
  δ =
    (a → Avl (a, n) → ∃k[n ≤ k ∧ 1 ≤ k ∧
       k ≤ n + 1].Avl (a, k))"];
    );

  "avl_tree--add-simple2" >::
    (fun () ->
       skip_if !debug "debug";
       test_case ~no_num_abduction:true "avl_tree--add-simple2"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)
datatype LinOrder
datacons LT : LinOrder
datacons EQ : LinOrder
datacons GT : LinOrder
external let compare : ∀a. a → a → LinOrder =
  \"fun x y -> let c=Stdlib.compare x y in
              if c<0 then LT else if c=0 then EQ else GT\"

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external rotr :
  ∀n, a. Avl (a, n+3) → a → Avl (a, n) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)
external rotl :
  ∀n, a. Avl (a, n) → a → Avl (a, n+3) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)

let rec add = fun x -> efunction
  | Empty -> Node (Empty, x, Empty, 1)
  | Node (l, y, r, h) ->
    ematch compare x y with
    | EQ -> Node (l, x, r, h)
    | LT ->
      let l' = add x l in
      (ematch height l', height r with
       | hl', hr when hl' <= hr+2 -> create l' y r
       | hl', hr when hr+3 <= hl' -> rotr l' y r)
    | GT ->
      let r' = add x r in
      (ematch height r', height l with
       | hr', hl when hr' <= hl+2 -> create l y r'
       | hr', hl when hl+3 <= hr' -> rotl l y r')
"
[2,"∃n, a.
  δ =
    (a → Avl (a, n) → ∃k[k ≤ n + 1 ∧ 1 ≤ k ∧
       n ≤ k].Avl (a, k))"];
    );

  "avl_tree--add" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--add"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)
datatype LinOrder
datacons LT : LinOrder
datacons EQ : LinOrder
datacons GT : LinOrder
external let compare : ∀a. a → a → LinOrder =
  \"fun x y -> let c=Stdlib.compare x y in
              if c<0 then LT else if c=0 then EQ else GT\"

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external rotr :
  ∀n, a. Avl (a, n+3) → a → Avl (a, n) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)
external rotl :
  ∀n, a. Avl (a, n) → a → Avl (a, n+3) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)

let rec add = fun x -> efunction
  | Empty -> Node (Empty, x, Empty, 1)
  | Node (l, y, r, h) ->
    ematch compare x y, height l, height r with
    | EQ, _, _ -> Node (l, x, r, h)
    | LT, hl, hr ->
      let l' = add x l in
      (ematch height l' with
       | hl' when hl' <= hr+2 -> create l' y r
       | hl' when hr+3 <= hl' -> rotr l' y r)
    | GT, hl, hr ->
      let r' = add x r in
      (ematch height r' with
       | hr' when hr' <= hl+2 -> create l y r'
       | hr' when hl+3 <= hr' -> rotl l y r')
"
        [2,"∃n, a.
  δ =
    (a → Avl (a, n) → ∃k[n ≤ k ∧ 1 ≤ k ∧
       k ≤ n + 1].Avl (a, k))"];
    );

  "avl_tree--add2" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--add2"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)
datatype LinOrder
datacons LT : LinOrder
datacons EQ : LinOrder
datacons GT : LinOrder
external let compare : ∀a. a → a → LinOrder =
  \"fun x y -> let c=Stdlib.compare x y in
              if c<0 then LT else if c=0 then EQ else GT\"

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external rotr :
  ∀n, a. Avl (a, n+3) → a → Avl (a, n) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)
external rotl :
  ∀n, a. Avl (a, n) → a → Avl (a, n+3) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)

let rec add = fun x -> efunction
  | Empty -> Node (Empty, x, Empty, 1)
  | Node (l, y, r, h) ->
    ematch compare x y with
    | EQ -> Node (l, x, r, h)
    | LT ->
      let l' = add x l in
      (ematch height l', height r with
       | hl', hr when hl' <= hr+2 -> create l' y r
       | hl', hr when hr+3 <= hl' -> rotr l' y r)
    | GT ->
      let r' = add x r in
      (ematch height r', height l with
       | hr', hl when hr' <= hl+2 -> create l y r'
       | hr', hl when hl+3 <= hr' -> rotl l y r')
"
        [2,"∃n, a.
  δ =
    (a → Avl (a, n) → ∃k[k ≤ n + 1 ∧ 1 ≤ k ∧
       n ≤ k].Avl (a, k))"];
    );

  "avl_tree--add-harder" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--add-harder"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)
datatype LinOrder
datacons LT : LinOrder
datacons EQ : LinOrder
datacons GT : LinOrder
external let compare : ∀a. a → a → LinOrder =
  \"fun x y -> let c=Stdlib.compare x y in
              if c<0 then LT else if c=0 then EQ else GT\"

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external rotr :
  ∀n, k, a[0 ≤ n ∧ n + 2 ≤ k ∧ k ≤ n + 3].
    Avl (a, k) → a → Avl (a, n) → ∃n[k ≤ n ∧ n ≤ k + 1].Avl (a, n)
external rotl :
  ∀n, k, a[0 ≤ k ∧ n ≤ k + 3 ∧ k + 2 ≤ n].
    Avl (a, k) → a → Avl (a, n) → ∃k[n ≤ k ∧ k ≤ n + 1].Avl (a, k)

let rec add = fun x -> efunction
  | Empty -> Node (Empty, x, Empty, 1)
  | Node (l, y, r, h) ->
    ematch compare x y with
    | EQ -> Node (l, x, r, h)
    | LT ->
      let l' = add x l in
      eif height l' <= height r + 2 then create l' y r
      else rotr l' y r
    | GT ->
      let r' = add x r in
      eif height r' <= height l + 2 then create l y r'
      else rotl l y r'
"
        [2,"∃n, a.
  δ =
    (a → Avl (a, n) → ∃k[k ≤ n + 1 ∧ 1 ≤ k ∧
       n ≤ k].Avl (a, k))"];
    );

  "avl_tree--remove_min_binding-simple" >::
    (fun () ->
       skip_if !debug "debug";
       test_case ~no_num_abduction:true
         "avl_tree--remove_min_binding-simple"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)
datatype LinOrder
datacons LT : LinOrder
datacons EQ : LinOrder
datacons GT : LinOrder
external let compare : ∀a. a → a → LinOrder =
  \"fun x y -> let c=Stdlib.compare x y in
              if c<0 then LT else if c=0 then EQ else GT\"

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external rotr :
  ∀n, a. Avl (a, n+3) → a → Avl (a, n) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)
external rotl :
  ∀n, a. Avl (a, n) → a → Avl (a, n+3) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)

let rec remove_min_binding = efunction
  | Empty -> assert false
  | Node (Empty, x, r, _) -> r
  | Node ((Node (_,_,_,_) as l), x, r, _) ->
    let l' = remove_min_binding l in
    (ematch height l', height r with
     | hl', hr when hl' <= hr+2 && hr <= hl'+2 -> create l' x r
     | hl', hr when hl'+3 <= hr -> rotl l' x r)
"
(* The inequality [k + 2 ≤ 2 n] corresponds to the fact [n=1 ==> k=0]. *)
        [2,"∃n, a.
  δ =
    (Avl (a, n) → ∃k[k + 2 ≤ 2 n ∧ n ≤ k + 1 ∧
       k ≤ n].Avl (a, k)) ∧
  1 ≤ n"];
    );

  "avl_tree--remove_min_binding" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--remove_min_binding"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)
datatype LinOrder
datacons LT : LinOrder
datacons EQ : LinOrder
datacons GT : LinOrder
external let compare : ∀a. a → a → LinOrder =
  \"fun x y -> let c=Stdlib.compare x y in
              if c<0 then LT else if c=0 then EQ else GT\"

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external rotr :
  ∀n, a. Avl (a, n+3) → a → Avl (a, n) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)
external rotl :
  ∀n, a. Avl (a, n) → a → Avl (a, n+3) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)

let rec remove_min_binding = efunction
  | Empty -> assert false
  | Node (Empty, x, r, _) -> r
  | Node ((Node (_,_,_,_) as l), x, r, _) ->
    let l' = remove_min_binding l in
    (ematch height l', height r with
     | hl', hr when hl' <= hr+2 && hr <= hl'+2 -> create l' x r
     | hl', hr when hl'+3 <= hr -> rotl l' x r)
"
(* The inequality [k + 2 ≤ 2 n] corresponds to the fact [n=1 ==> k=0]. *)
        [2,"∃n, a.
  δ =
    (Avl (a, n) → ∃k[k + 2 ≤ 2 n ∧ n ≤ k + 1 ∧
       k ≤ n].Avl (a, k)) ∧
  1 ≤ n"];
    );

  "avl_tree--remove_min_binding-harder" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--remove_min_binding-harder"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)
datatype LinOrder
datacons LT : LinOrder
datacons EQ : LinOrder
datacons GT : LinOrder
external let compare : ∀a. a → a → LinOrder =
  \"fun x y -> let c=Stdlib.compare x y in
              if c<0 then LT else if c=0 then EQ else GT\"

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external rotr :
  ∀n, a. Avl (a, n+3) → a → Avl (a, n) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)
external rotl :
  ∀n, a. Avl (a, n) → a → Avl (a, n+3) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)

let rec remove_min_binding = efunction
  | Empty -> assert false
  | Node (Empty, x, r, _) -> r
  | Node ((Node (_,_,_,_) as l), x, r, _) ->
    let l' = remove_min_binding l in
    eif height r <= height l' + 2 then create l' x r
    else rotl l' x r
"
(* The inequality [k + 2 ≤ 2 n] corresponds to the fact [n=1 ==> k=0]. *)
        [2,"∃n, a.
  δ =
    (Avl (a, n) → ∃k[k ≤ n ∧ n ≤ k + 1 ∧
       k + 2 ≤ 2 n].Avl (a, k)) ∧
  1 ≤ n"];
    );

  "avl_tree--merge-simple" >::
    (fun () ->
       skip_if !debug "debug";
       test_case ~no_num_abduction:true "avl_tree--merge-simple"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)
datatype LinOrder
datacons LT : LinOrder
datacons EQ : LinOrder
datacons GT : LinOrder
external let compare : ∀a. a → a → LinOrder =
  \"fun x y -> let c=Stdlib.compare x y in
              if c<0 then LT else if c=0 then EQ else GT\"

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external rotr :
  ∀n, a. Avl (a, n+3) → a → Avl (a, n) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)
external rotl :
  ∀n, a. Avl (a, n) → a → Avl (a, n+3) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)
external min_binding : ∀n, a [1 ≤ n]. Avl (a, n) → a
external remove_min_binding :
  ∀n, a [1 ≤ n]. Avl (a, n) →
    ∃k[k + 2 ≤ 2 n ∧ n ≤ k + 1 ∧ k ≤ n].Avl (a, k)
  

let merge = efunction
  | Empty, Empty -> Empty
  | Empty, (Node (_,_,_,_) as t) -> t
  | (Node (_,_,_,_) as t), Empty -> t
  | Node (_,_,_,ht1), Node (_,_,_,ht2) when ht1+3 <= ht2 -> assert false
  | Node (_,_,_,ht1), Node (_,_,_,ht2) when ht2+3 <= ht1 -> assert false
  | (Node (_,_,_,_) as t1), (Node (_,_,_,_) as t2) ->
    let x = min_binding t2 in
    let t2' = remove_min_binding t2 in
    (ematch height t1, height t2' with
     | ht1, ht2' when ht1 <= ht2'+2 && ht2' <= ht1+2 -> create t1 x t2'
     | ht1, ht2' when ht2'+3 <= ht1 -> rotr t1 x t2')
"
        [2,"∃n, k, a.
  δ =
    ((Avl (a, n), Avl (a, k)) → ∃i[n ≤ i ∧ i ≤ n + k ∧
       k ≤ i ∧ i≤max (k + 1, n + 1)].Avl (a, i)) ∧
  k ≤ n + 2 ∧ n ≤ k + 2"];
    );

  "avl_tree--merge" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--merge"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)
datatype LinOrder
datacons LT : LinOrder
datacons EQ : LinOrder
datacons GT : LinOrder
external let compare : ∀a. a → a → LinOrder =
  \"fun x y -> let c=Stdlib.compare x y in
              if c<0 then LT else if c=0 then EQ else GT\"

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external rotr :
  ∀n, a. Avl (a, n+3) → a → Avl (a, n) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)
external rotl :
  ∀n, a. Avl (a, n) → a → Avl (a, n+3) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)
external min_binding : ∀n, a [1 ≤ n]. Avl (a, n) → a
external remove_min_binding :
  ∀n, a [1 ≤ n]. Avl (a, n) →
    ∃k[k + 2 ≤ 2 n ∧ n ≤ k + 1 ∧ k ≤ n].Avl (a, k)
  

let merge = efunction
  | Empty, Empty -> Empty
  | Empty, (Node (_,_,_,_) as t) -> t
  | (Node (_,_,_,_) as t), Empty -> t
  | Node (_,_,_,ht1), Node (_,_,_,ht2) when ht1+3 <= ht2 -> assert false
  | Node (_,_,_,ht1), Node (_,_,_,ht2) when ht2+3 <= ht1 -> assert false
  | (Node (_,_,_,_) as t1), (Node (_,_,_,_) as t2) ->
    let x = min_binding t2 in
    let t2' = remove_min_binding t2 in
    (ematch height t1, height t2' with
     | ht1, ht2' when ht1 <= ht2'+2 && ht2' <= ht1+2 -> create t1 x t2'
     | ht1, ht2' when ht2'+3 <= ht1 -> rotr t1 x t2')
"
        [2,"∃n, k, a.
  δ =
    ((Avl (a, n), Avl (a, k)) → ∃i[n ≤ i ∧ i ≤ n + k ∧
       k ≤ i ∧ i≤max (k + 1, n + 1)].Avl (a, i)) ∧
  k ≤ n + 2 ∧ n ≤ k + 2"];
    );

  "avl_tree--merge2" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--merge2"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)
datatype LinOrder
datacons LT : LinOrder
datacons EQ : LinOrder
datacons GT : LinOrder
external let compare : ∀a. a → a → LinOrder =
  \"fun x y -> let c=Stdlib.compare x y in
              if c<0 then LT else if c=0 then EQ else GT\"

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external rotr :
  ∀n, a. Avl (a, n+3) → a → Avl (a, n) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)
external rotl :
  ∀n, a. Avl (a, n) → a → Avl (a, n+3) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)
external min_binding : ∀n, a [1 ≤ n]. Avl (a, n) → a
external remove_min_binding :
  ∀n, a [1 ≤ n]. Avl (a, n) →
    ∃k[k + 2 ≤ 2 n ∧ n ≤ k + 1 ∧ k ≤ n].Avl (a, k)
  

let merge = efunction
  | Empty, Empty -> Empty
  | Empty, (Node (_,_,_,_) as t) -> t
  | (Node (_,_,_,_) as t), Empty -> t
  | (Node (_,_,_,ht1) as t1), (Node (_,_,_,ht2) as t2) ->
    assert num ht1 <= ht2+2;
    assert num ht2 <= ht1+2;
    let x = min_binding t2 in
    let t2' = remove_min_binding t2 in
    (ematch height t1, height t2' with
     | ht1, ht2' when ht1 <= ht2'+2 && ht2' <= ht1+2 -> create t1 x t2'
     | ht1, ht2' when ht2'+3 <= ht1 -> rotr t1 x t2')
"
        [2,"∃n, k, a.
  δ =
    ((Avl (a, n), Avl (a, k)) → ∃i[n ≤ i ∧ i ≤ n + k ∧
       k ≤ i ∧ i≤max (k + 1, n + 1)].Avl (a, i)) ∧
  k ≤ n + 2 ∧ n ≤ k + 2"];
    );

  "avl_tree--merge3" >::
    (fun () ->
       todo "#207 (search): unannotated numerical abduction fails on the three-way guarded match with assert false; avl_tree_merge3_annotated checks with the written type";
       skip_if !debug "debug";
       test_case "avl_tree--merge3"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)
datatype LinOrder
datacons LT : LinOrder
datacons EQ : LinOrder
datacons GT : LinOrder
external let compare : ∀a. a → a → LinOrder =
  \"fun x y -> let c=Stdlib.compare x y in
              if c<0 then LT else if c=0 then EQ else GT\"

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external rotr :
  ∀n, a. Avl (a, n+3) → a → Avl (a, n) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)
external rotl :
  ∀n, a. Avl (a, n) → a → Avl (a, n+3) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)
external min_binding : ∀n, a [1 ≤ n]. Avl (a, n) → a
external remove_min_binding :
  ∀n, a [1 ≤ n]. Avl (a, n) →
    ∃k[k + 2 ≤ 2 n ∧ n ≤ k + 1 ∧ k ≤ n].Avl (a, k)
  

let merge = efunction
  | Empty, Empty -> Empty
  | Empty, (Node (_,_,_,_) as t) -> t
  | (Node (_,_,_,_) as t), Empty -> t
  | (Node (_,_,_,_) as t1), (Node (_,_,_,_) as t2) ->
    let x = min_binding t2 in
    let t2' = remove_min_binding t2 in
    (ematch height t1, height t2' with
     | ht1, ht2' when ht1 <= ht2'+2 && ht2' <= ht1+2 -> create t1 x t2'
     | ht1, ht2' when ht2'+3 <= ht1 -> rotr t1 x t2'
     | ht1, ht2' when ht1+3 <= ht2' -> assert false)
"
        [2,"∃n, k, a.
  δ =
    ((Avl (a, n), Avl (a, k)) → ∃i[i ≤ n + k ∧ k ≤ i ∧
       n ≤ i ∧ i≤max (k + 1, n + 1)].Avl (a, i)) ∧
  n ≤ k + 2 ∧ k ≤ n + 2"];
    );

  "avl_tree--merge4" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--merge4"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)
datatype LinOrder
datacons LT : LinOrder
datacons EQ : LinOrder
datacons GT : LinOrder
external let compare : ∀a. a → a → LinOrder =
  \"fun x y -> let c=Stdlib.compare x y in
              if c<0 then LT else if c=0 then EQ else GT\"

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external rotr :
   ∀k, n, a[0 ≤ n ∧ n + 2 ≤ k ∧ k ≤ n + 3].
   Avl (a, k) → a → Avl (a, n) → ∃n[n ≤ k + 1 ∧
     k ≤ n].Avl (a, n)
external rotl :
   ∀k, n, a[0 ≤ k ∧ n ≤ k + 3 ∧ k + 2 ≤ n].
   Avl (a, k) → a → Avl (a, n) → ∃k[n ≤ k ∧
     k ≤ n + 1].Avl (a, k)
external min_binding : ∀n, a [1 ≤ n]. Avl (a, n) → a
external remove_min_binding :
  ∀n, a [1 ≤ n]. Avl (a, n) →
    ∃k[k + 2 ≤ 2 n ∧ n ≤ k + 1 ∧ k ≤ n].Avl (a, k)

let merge = efunction
  | Empty, Empty -> Empty
  | Empty, (Node (_,_,_,_) as t) -> t
  | (Node (_,_,_,_) as t), Empty -> t
  | (Node (_,_,_,_) as t1), (Node (_,_,_,_) as t2) ->
    let x = min_binding t2 in
    let t2' = remove_min_binding t2 in
    eif height t1 <= height t2' + 2 then create t1 x t2'
    else rotr t1 x t2'
"
        [2,"∃n, k, a.
  δ =
    ((Avl (a, n), Avl (a, k)) → ∃i[n ≤ i ∧ k ≤ i ∧
       i ≤ n + k ∧ i≤max (k + 1, n + 1)].Avl (a, i)) ∧
  k ≤ n + 2 ∧ n ≤ k + 2"];
    );

  "avl_tree--remove-simple" >::
    (fun () ->
       skip_if !debug "debug";
       test_case ~no_num_abduction:true "avl_tree--remove-simple"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)
datatype LinOrder
datacons LT : LinOrder
datacons EQ : LinOrder
datacons GT : LinOrder
external let compare : ∀a. a → a → LinOrder =
  \"fun x y -> let c=Stdlib.compare x y in
              if c<0 then LT else if c=0 then EQ else GT\"

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external rotr :
  ∀n, a. Avl (a, n+3) → a → Avl (a, n) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)
external rotl :
  ∀n, a. Avl (a, n) → a → Avl (a, n+3) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)
external min_binding : ∀n, a [1 ≤ n]. Avl (a, n) → a
external remove_min_binding :
  ∀n, a [1 ≤ n]. Avl (a, n) →
    ∃k[k + 2 ≤ 2 n ∧ n ≤ k + 1 ∧ k ≤ n].Avl (a, k)
external merge :
  ∀n, k, a [n ≤ k + 2 ∧ k ≤ n + 2].
    (Avl (a, n), Avl (a, k)) → ∃i[i ≤ n + k ∧ k ≤ i ∧
       n ≤ i ∧ i≤max (k + 1, n + 1)].Avl (a, i)
  
  
let rec remove = fun x -> efunction
  | Empty -> Empty
  | Node (l, y, r, h) ->
    ematch compare x y with
    | EQ -> merge (l, r)
    | LT ->
      let l' = remove x l in
      (ematch height l', height r with
       | hl', hr when hl' <= hr+2 && hr <= hl'+2 -> create l' y r
       | hl', hr when hl'+3 <= hr -> rotl l' y r)
    | GT ->
      let r' = remove x r in
      (ematch height l, height r' with
       | hl, hr' when hl <= hr'+2 && hr' <= hl+2 -> create l y r'
       | hl, hr' when hr'+3 <= hl -> rotr l y r')
"
        [2,"∃n, a.
  δ =
    (a → Avl (a, n) → ∃k[k ≤ n ∧ n ≤ k + 1 ∧
       0 ≤ k].Avl (a, k))"];
    );

  "avl_tree--remove" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--remove"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)
datatype LinOrder
datacons LT : LinOrder
datacons EQ : LinOrder
datacons GT : LinOrder
external let compare : ∀a. a → a → LinOrder =
  \"fun x y -> let c=Stdlib.compare x y in
              if c<0 then LT else if c=0 then EQ else GT\"

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external rotr :
  ∀n, a. Avl (a, n+3) → a → Avl (a, n) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)
external rotl :
  ∀n, a. Avl (a, n) → a → Avl (a, n+3) →
       ∃i[n+3 ≤ i ∧ i ≤ n+4].Avl (a, i)
external min_binding : ∀n, a [1 ≤ n]. Avl (a, n) → a
external remove_min_binding :
  ∀n, a [1 ≤ n]. Avl (a, n) →
    ∃k[k + 2 ≤ 2 n ∧ n ≤ k + 1 ∧ k ≤ n].Avl (a, k)
external merge :
  ∀n, k, a [n ≤ k + 2 ∧ k ≤ n + 2].
    (Avl (a, n), Avl (a, k)) → ∃i[i ≤ n + k ∧ k ≤ i ∧
       n ≤ i ∧ i≤max (k + 1, n + 1)].Avl (a, i)
  
  
let rec remove = fun x -> efunction
  | Empty -> Empty
  | Node (l, y, r, h) ->
    ematch compare x y with
    | EQ -> merge (l, r)
    | LT ->
      let l' = remove x l in
      (ematch height l', height r with
       | hl', hr when hl' <= hr+2 && hr <= hl'+2 -> create l' y r
       | hl', hr when hl'+3 <= hr -> rotl l' y r)
    | GT ->
      let r' = remove x r in
      (ematch height l, height r' with
       | hl, hr' when hl <= hr'+2 && hr' <= hl+2 -> create l y r'
       | hl, hr' when hr'+3 <= hl -> rotr l y r')
"
        [2,"∃n, a.
  δ =
    (a → Avl (a, n) → ∃k[k ≤ n ∧ n ≤ k + 1 ∧
       0 ≤ k].Avl (a, k))"];
    );

  "avl_tree--remove2" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--remove"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)
datatype LinOrder
datacons LT : LinOrder
datacons EQ : LinOrder
datacons GT : LinOrder
external let compare : ∀a. a → a → LinOrder =
  \"fun x y -> let c=Stdlib.compare x y in
              if c<0 then LT else if c=0 then EQ else GT\"

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external rotr :
  ∀n, k, a[0 ≤ n ∧ n + 2 ≤ k ∧ k ≤ n + 3].
    Avl (a, k) → a → Avl (a, n) → ∃n[k ≤ n ∧ n ≤ k + 1].Avl (a, n)
external rotl :
  ∀n, k, a[0 ≤ k ∧ n ≤ k + 3 ∧ k + 2 ≤ n].
    Avl (a, k) → a → Avl (a, n) → ∃k[n ≤ k ∧ k ≤ n + 1].Avl (a, k)
external min_binding : ∀n, a [1 ≤ n]. Avl (a, n) → a
external remove_min_binding :
  ∀n, a [1 ≤ n]. Avl (a, n) →
    ∃k[k + 2 ≤ 2 n ∧ n ≤ k + 1 ∧ k ≤ n].Avl (a, k)
external merge :
  ∀n, k, a [n ≤ k + 2 ∧ k ≤ n + 2].
    (Avl (a, n), Avl (a, k)) → ∃i[i ≤ n + k ∧ k ≤ i ∧
       n ≤ i ∧ i≤max (k + 1, n + 1)].Avl (a, i)
  
  
let rec remove = fun x -> efunction
  | Empty -> Empty
  | Node (l, y, r, h) ->
    ematch compare x y with
    | EQ -> merge (l, r)
    | LT ->
      let l' = remove x l in
      (ematch height l', height r with
       | hl', hr when hl' <= hr+2 && hr <= hl'+2 -> create l' y r
       | hl', hr when hl'+3 <= hr -> rotl l' y r)
    | GT ->
      let r' = remove x r in
      (ematch height l, height r' with
       | hl, hr' when hl <= hr'+2 && hr' <= hl+2 -> create l y r'
       | hl, hr' when hr'+3 <= hl -> rotr l y r')
"
        [2,"∃n, a.
  δ =
    (a → Avl (a, n) → ∃k[k ≤ n ∧ n ≤ k + 1 ∧
       0 ≤ k].Avl (a, k))"];
    );

  "avl_tree--remove-harder" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "avl_tree--remove-harder"
"datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)
datatype LinOrder
datacons LT : LinOrder
datacons EQ : LinOrder
datacons GT : LinOrder
external let compare : ∀a. a → a → LinOrder =
  \"fun x y -> let c=Stdlib.compare x y in
              if c<0 then LT else if c=0 then EQ else GT\"

external height : ∀a,n. Avl (a, n) → Integer n
external create :
  ∀a,n,k[k ≤ n + 2 ∧ n ≤ k + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
      Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1) ∧
       0 ≤ i].Avl (a, i)
external rotr :
  ∀n, k, a[0 ≤ n ∧ n + 2 ≤ k ∧ k ≤ n + 3].
    Avl (a, k) → a → Avl (a, n) → ∃n[k ≤ n ∧ n ≤ k + 1].Avl (a, n)
external rotl :
  ∀n, k, a[0 ≤ k ∧ n ≤ k + 3 ∧ k + 2 ≤ n].
    Avl (a, k) → a → Avl (a, n) → ∃k[n ≤ k ∧ k ≤ n + 1].Avl (a, k)
external min_binding : ∀n, a [1 ≤ n]. Avl (a, n) → a
external remove_min_binding :
  ∀n, a [1 ≤ n]. Avl (a, n) →
    ∃k[k + 2 ≤ 2 n ∧ n ≤ k + 1 ∧ k ≤ n].Avl (a, k)
external merge :
  ∀n, k, a [n ≤ k + 2 ∧ k ≤ n + 2].
    (Avl (a, n), Avl (a, k)) → ∃i[i ≤ n + k ∧ k ≤ i ∧
       n ≤ i ∧ i≤max (k + 1, n + 1)].Avl (a, i)

let rec remove = fun x -> efunction
  | Empty -> Empty
  | Node (l, y, r, h) ->
    ematch compare x y with
    | EQ -> merge (l, r)
    | LT ->
      let l' = remove x l in
      eif height r <= height l' + 2 then create l' y r
      else rotl l' y r
    | GT ->
      let r' = remove x r in
      eif height l <= height r' + 2 then create l y r'
      else rotr l y r'
"
        [2,"∃n, a.
  δ =
    (a → Avl (a, n) → ∃k[0 ≤ k ∧ n ≤ k + 1 ∧
       k ≤ n].Avl (a, k))"];
    );


]

let () =
  let executable = Filename.basename Sys.executable_name in
  let chop f =
    try Filename.chop_extension f with Invalid_argument _ -> f in
  let executable = chop (chop executable) in
  if executable = "SearchSolveTest"
  then ignore (OUnit.run_test_tt ~verbose:true tests)
