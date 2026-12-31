(** Numeric sort operations tests for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)
open OUnit

let debug = ref (* true *)false

open Aux
open Defs
open NumDefs
(* open Terms *)
open NumLogic
open NumLinear
open NumQuery
open GuardBudget

let abd_timeout_count = GuardBudget.abd_timeout_count
let search_max_rows = GuardBudget.search_max_rows
let abd_candidates_count = SearchConfig.num_abd_candidates_count
let abd_fail_timeout_count = SearchConfig.num_abd_fail_timeout_count
let disjelim_rotations = SearchConfig.disjelim_rotations
let max_subopti_postcond = SearchConfig.max_subopti_postcond
let more_general = SearchConfig.num_more_general
let strong_int_pruning = SearchConfig.strong_int_pruning
let guard_choice = Proposer.guard_choice

let cycle_alias ?(budget = !GuardBudget.abd_timeout_count) ~premise ~hidden opening loc =
  NumLinear.cycle_alias ~budget ~premise ~hidden opening loc

let common_result_check ?alternatives ~keys ~witnesses ~admissions ~post pre =
  NumQuery.common_result_check ~max_rows:!GuardBudget.search_max_rows
    ?alternatives ~keys ~witnesses ~admissions ~post pre

let separating_guard ~variables ~live ~forbidden ~fuel ~accept loc =
  Invargent_search.NumNeg.separating_guard (SearchWiring.num_env ())
    ~variables ~live ~forbidden ~fuel ~accept loc

let negation_elim ?upward_of ?rigid_params q ~bvs ~verif_cns bad =
  Invargent_search.NumNeg.negation_elim ?upward_of ?rigid_params
    (SearchWiring.num_env ()) q ~bvs ~verif_cns bad

let negation_elim_pre_solved ?upward_of ?rigid_params q ~bvs ~verif_cns bad =
  Invargent_search.NumNeg.negation_elim_pre_solved ?upward_of ?rigid_params
    (SearchWiring.num_env ()) q ~bvs ~verif_cns
    (List.map (fun (cell, loc, st) ->
         Invargent_search.Sort.{cell; premise = []; loc}, st) bad)

let holds = SearchWiring.Native_num_sort.holds
let abductive_holds = SearchWiring.Native_num_sort.abductive_holds
let simplify = SearchWiring.Native_num_sort.simplify
let prune_redundant q ?allow_weakening ?localvs ?guard ~initstep f =
  Invargent_search.NumPrune.prune_redundant (SearchWiring.num_env ()) q
    ?allow_weakening ?localvs ?guard ~initstep f
let converge = SearchWiring.Native_num_sort.converge
let transitive_cl = SearchWiring.Native_num_sort.transitive_cl

let disjelim q ?previous ~target_vs ~preserve ~bvs ?(param_bvs = bvs)
    ?(guess = false) ?(initstep = false) brs =
  match
    SearchWiring.Native_num_sort.disjelim q ?previous ~target_vs ~preserve
      ~bvs ~param_bvs ~guess ~initstep brs
  with
  | Ok (sb, exvs, ans, dsj) -> sb, exvs, ans, List.map snd dsj
  | Error (exn, _) -> raise exn

let abd_result q ~bvs ~xbvs ~upward_of ?(allow_fractional = fun _ -> false)
    ~nonparam_vars ~discard brs =
  ignore allow_fractional;
  let xbvs =
    List.map (fun (id, vs) ->
        Invargent_search.Problem.Pred.make ~kind:Invariant id, vs) xbvs in
  let brs =
    List.map (fun (is_pos, calls, prem, concl) ->
        is_pos,
        List.map (fun (id, sb) ->
            Invargent_search.Problem.Pred.make ~kind:Invariant id, sb) calls,
        prem, concl)
      brs in
  SearchWiring.Native_num_sort.abd_core
    ~settings:(SearchWiring.settings_of_globals ())
    q ~bvs ~xbvs ~upward_of ~nonparam_vars ~discard brs

let abd q ~bvs ~xbvs ~upward_of ?allow_fractional ~nonparam_vars ~discard brs =
  match
    abd_result q ~bvs ~xbvs ~upward_of ?allow_fractional
      ~nonparam_vars ~discard brs
  with
  | Ok (ans, flags) -> Defs.restore_solver_flags flags; ans
  | Error (exn, flags) -> Defs.restore_solver_flags flags; raise exn

type guard_work_summary = {
  gw_used : int;
  gw_limit : int;
  gw_separator : int;
  gw_separator_limits : int;
  gw_validate : int;
  gw_candidates : int;
  gw_prep : int;
  gw_other : int;
  gw_stops : int;
}

let parse_guard_work_line line =
  Scanf.sscanf line
    "TRACE guard_work used=%d limit=%d separator=%d separator_limits=%d validate=%d candidates=%d prep=%d other=%d stops=%d t=%s"
    (fun gw_used gw_limit gw_separator gw_separator_limits gw_validate
         gw_candidates gw_prep gw_other gw_stops _ ->
      { gw_used; gw_limit; gw_separator; gw_separator_limits; gw_validate;
        gw_candidates; gw_prep; gw_other; gw_stops })

let find_guard_work_summary lines =
  match List.filter (String.starts_with ~prefix:"TRACE guard_work ") lines with
  | [line] -> parse_guard_work_line line
  | found ->
    assert_failure
      (Printf.sprintf "expected one TRACE guard_work line, got %d"
         (List.length found))

let guard_work_used budget =
  let _, lines = Trace.capture (fun () -> GuardBudget.trace_guard_search_budget budget) in
  (find_guard_work_summary lines).gw_used

let cmp_v v1 v2 = Same_quant

(* Shared #331/#361 conclusion-validation matrix exercised by both NumLogicTest
   and NumSortTest (cache hits). *)
type validate_case_361 = {
  test_name : string;
  unis_str : string;
  refusal_cases : (string * (string * string) list) list;
  ok_label : string;
  ok_branches : (string * string) list;
  live_label : string;
  live_witness : string;
  implied_check : (string * string) option;
  check_cache_hits : bool;
}

let cases_361 : validate_case_361 list =
  let alias_branches b_var a_var concl = [
    "", "n1 = n2";
    "", "1 <= max(" ^ b_var ^ ", m)";
    "m <= 0", "1 <= " ^ b_var;
    "0 <= j1 ∧ 0 <= j2", concl a_var;
  ] in
  let collapse_branches b_var a_var = [
    "", "n1 = n2";
    "", "1 <= max(" ^ b_var ^ " + k, m)";
    "m <= 0 ∧ k <= 0", "1 <= " ^ b_var;
    "0 <= j1 ∧ 0 <= j2 ∧ 0 <= j3", a_var ^ " = 0";
  ] in
  [
    {
      test_name = "#331: pattern-bound d_eqs triggers Opti_w conclusion validation";
      unis_str = "0<=n_pat ∧ 0<=j1 ∧ 0<=j2 ∧ 0<=j3";
      refusal_cases = [
        "pattern-bound d_eqs Opti_w", [
          "", "1 <= max(n, m)";
          "m <= 0 ∧ n_pat = n", "1 <= n_pat";
          "0 <= j1 ∧ 0 <= j2 ∧ 0 <= j3", "0 = max(n, k)";
        ];
        "implicit pattern-bound d_eqs Opti_w", [
          "", "1 <= max(n, m)";
          "m <= 0 ∧ n_pat <= n ∧ n <= n_pat", "1 <= n_pat";
          "0 <= j1 ∧ 0 <= j2 ∧ 0 <= j3", "0 = max(n, k)";
        ];
      ];
      ok_label = "pattern-bound Opti_w neighbour";
      ok_branches = [
        "", "1 <= max(n, m)";
        "m <= 0 ∧ n_pat = n", "1 <= n_pat";
        "0 <= j1 ∧ 0 <= j2 ∧ 0 <= j3", "0 = max(n + -1, k)";
      ];
      live_label = "pattern-bound Opti_w neighbour keeps B live (n=1 /\\ m=0 /\\ k=0)";
      live_witness = "n = 1 ∧ m = 0 ∧ k = 0";
      implied_check = Some ("pattern-bound Opti_w neighbour implies both extrema",
                            "1 <= max(n, m) ∧ 0 = max(n + -1, k)");
      check_cache_hits = true;
    };
    {
      test_name = "#331: pattern-bound d_eqs triggers Subopti_w conclusion validation";
      unis_str = "0<=n_pat ∧ 0<=m1 ∧ 0<=m2 ∧ 0<=m3 ∧ 0<=m4";
      refusal_cases = [
        "pattern-bound d_eqs Subopti_w", [
          "", "min(i, k) <= 0 ∧ 0 <= k";
          "1 <= i ∧ n_pat = k", "n_pat <= 0";
          "0 <= m1 ∧ 0 <= m2 ∧ 0 <= m3 ∧ 0 <= m4", "min(1 + -k, i) <= 0";
        ];
      ];
      ok_label = "pattern-bound Subopti_w neighbour";
      ok_branches = [
        "", "min(i, k) <= 0 ∧ 0 <= k";
        "1 <= i ∧ n_pat = k", "n_pat <= 0";
        "0 <= m1 ∧ 0 <= m2 ∧ 0 <= m3 ∧ 0 <= m4", "min(-k, i) <= 0";
      ];
      live_label = "pattern-bound Subopti_w neighbour keeps B live (i=1 /\\ k=0)";
      live_witness = "i = 1 ∧ k = 0";
      implied_check = Some ("pattern-bound Subopti_w neighbour implies both extrema",
                            "min(i, k) <= 0 ∧ 0 <= k ∧ min(-k, i) <= 0");
      check_cache_hits = true;
    };
    {
      test_name = "#331: candidate alias in eqs triggers conclusion validation";
      unis_str = "0<=j1 ∧ 0<=j2";
      refusal_cases = [
        "eqs alias (B=n1, A=n2) Opti_w", alias_branches "n1" "n2" (fun a -> "0 = max(" ^ a ^ ", k)");
        "eqs alias (B=n1, A=n2) linear", alias_branches "n1" "n2" (fun a -> a ^ " <= 0");
        "eqs alias (B=n2, A=n1) Opti_w", alias_branches "n2" "n1" (fun a -> "0 = max(" ^ a ^ ", k)");
        "eqs alias (B=n2, A=n1) linear", alias_branches "n2" "n1" (fun a -> a ^ " <= 0");
      ];
      ok_label = "eqs alias neighbour";
      ok_branches = [
        "", "n1 = n2";
        "", "1 <= max(n1, m)";
        "m <= 0", "1 <= n1";
        "0 <= j1 ∧ 0 <= j2", "0 = max(n2 + -1, k)";
      ];
      live_label = "eqs alias neighbour keeps B live (n1=1 /\\ n2=1 /\\ m=0 /\\ k=0)";
      live_witness = "n1 = 1 ∧ n2 = 1 ∧ m = 0 ∧ k = 0";
      implied_check = None;
      check_cache_hits = false;
    };
    {
      (* [n1 = n2] sits in [eqs_acc0] as [n2 -> n1]. Adding [n1 = 0] collapses
         post-update [eqs_acc] to [{n1 -> 0; n2 -> 0}] without popping [n2],
         while [1 <= max(n1 + k, m)] stays uncollapsed as [1 <= max(k, m)].
         Only pre-update [eqs_acc0] closure preserves the [n1 <-> n2] link. *)
      test_name = "#331: constant-collapse alias keeps pre-update eqs_acc0 link in validate";
      unis_str = "0<=j1 ∧ 0<=j2 ∧ 0<=j3";
      refusal_cases = [
        "constant-collapse alias (B=n1, A=n2)", collapse_branches "n1" "n2";
        "constant-collapse alias (B=n2, A=n1)", collapse_branches "n2" "n1";
      ];
      ok_label = "constant-collapse neighbour";
      ok_branches = [
        "", "n1 = n2";
        "", "1 <= max(n2 + k, m)";
        "m <= 0 ∧ k <= 0", "1 <= n2";
        "0 <= j1 ∧ 0 <= j2 ∧ 0 <= j3", "n1 = 1";
      ];
      live_label = "constant-collapse neighbour keeps B live (n1=1 /\\ n2=1 /\\ m=0 /\\ k=0)";
      live_witness = "n1 = 1 ∧ n2 = 1 ∧ m = 0 ∧ k = 0";
      implied_check = None;
      check_cache_hits = false;
    };
    {
      test_name = "#331: alternating eqs and d_eqs chain triggers conclusion validation";
      unis_str = "0<=j1 ∧ 0<=j2 ∧ 0<=j3";
      refusal_cases = [
        "alternating eqs->d_eqs->eqs chain", [
          "", "n1 = n2 ∧ n3 = n4";
          "", "1 <= max(n4, m)";
          "m <= 0 ∧ n2 = n3", "1 <= n4";
          "0 <= j1 ∧ 0 <= j2 ∧ 0 <= j3", "n1 <= 0";
        ];
      ];
      ok_label = "alternating chain neighbour";
      ok_branches = [
        "", "n1 = n2 ∧ n3 = n4";
        "", "1 <= max(n4, m)";
        "m <= 0 ∧ n2 = n3", "1 <= n4";
        "0 <= j1 ∧ 0 <= j2 ∧ 0 <= j3", "n1 <= 1";
      ];
      live_label = "alternating chain neighbour keeps B live (n1=n2=n3=n4=1 /\\ m=0)";
      live_witness = "n1 = 1 ∧ n2 = 1 ∧ n3 = 1 ∧ n4 = 1 ∧ m = 0";
      implied_check = None;
      check_cache_hits = false;
    };
  ]
let uni_v v = v=VNam (Type_sort, "tx")
              || v=VNam (Type_sort, "ty")
let q = {cmp_v; uni_v; same_as = (fun _ _ -> ());
         upward_of = (fun _ _ -> false); b_renaming = (fun _ -> VarMap.empty)}

let make_q ?(same_params=[]) ~unis order =
  let pos x =
    let rec find idx = function
      | [] -> None
      | y :: rest -> if x = y then Some idx else find (idx + 1) rest in
    find 0 order in
  let cmp_v v1 v2 =
    if List.exists (fun grp -> List.mem v1 grp && List.mem v2 grp) same_params
    then Same_params
    else match pos v1, pos v2 with
      | Some i, Some j when i < j -> Left_of
      | Some i, Some j when i > j -> Right_of
      | _ -> Same_quant in
  let uni_v x = List.mem x unis in
  {q with cmp_v; uni_v}

let numeric_formula s =
  sort_formula (Parser.formula Lexer.token (Lexing.from_string s))

let run_abd q ~bvs branches =
  let branches = List.map (fun (prem, concl) ->
      true, [],
      (if prem = "" then [] else numeric_formula prem),
      (if concl = "" then [] else numeric_formula concl))
      branches in
  snd (abd q ~bvs ~xbvs:[] ~upward_of:q.upward_of
         ~nonparam_vars:VarSet.empty ~discard:[] branches)

let run_brs_result ~unis brs =
  let qc = {q with cmp_v = (fun _ _ -> Same_params);
                   uni_v = (fun v -> VarSet.mem v unis)} in
  let bvs =
    List.fold_left (fun acc (_, c) ->
        VarSet.union acc (VarSet.diff (fvs_formula c) unis))
      VarSet.empty brs in
  let brs = List.map (fun (p, c) -> true, [], p, c) brs in
  abd_result qc ~bvs ~xbvs:[] ~upward_of:qc.upward_of ~nonparam_vars:VarSet.empty
    ~discard:[] brs

let run_brs ~unis brs =
  match run_brs_result ~unis brs with
  | Ok (ans, _) -> ans
  | Error (exn, _) -> raise exn

let sorted_result_possible ?alternatives ~keys ~witnesses ~admissions ~post pre =
  match common_result_check ?alternatives ~keys ~witnesses ~admissions ~post pre with
  | Covered -> false
  | Uncovered _ -> true

let with_ref r v f =
  let saved = !r in
  r := v;
  Fun.protect ~finally:(fun () -> r := saved) f

let with_search_rows limit f = with_ref search_max_rows limit f

let with_nodeadcode flag f =
  let saved_nodeadcode = !nodeadcode and saved_deadcode = !deadcode_flag in
  nodeadcode := flag;
  Fun.protect ~finally:(fun () ->
      nodeadcode := saved_nodeadcode;
      deadcode_flag := saved_deadcode) f

let assert_row_stop ~check ~used ~limit lines =
  let prefix = Printf.sprintf "TRACE num_limit check=%s used=%d limit=%d " check used limit in
  assert_bool ("expected " ^ prefix ^ "in " ^ String.concat "\n" lines)
    (List.exists (String.starts_with ~prefix) lines)

let row_test_abduction branches =
  let formula s = if s = "" then [] else numeric_formula s in
  let branches = List.map (fun (premise, goal) ->
      true, [], formula premise, formula goal)
      branches in
  let public = List.fold_left (fun acc (_, _, premise, goal) ->
      VarSet.union acc (fvs_formula (premise @ goal))) VarSet.empty branches in
  fun () -> snd (abd q ~bvs:public ~xbvs:[] ~upward_of:q.upward_of
                    ~nonparam_vars:VarSet.empty ~discard:[] branches)

let assert_abduction_row_limit ~check ~limit ~used branches expected =
  let run = row_test_abduction branches in
  let outcome, lines = with_search_rows limit (fun () ->
      Trace.capture (fun () ->
          try Ok (run ()) with
          | Terms.NoAnswer (Num_sort, msg, _, _) when msg = abd_projection_limit_msg ->
            Error ())) in
  assert_equal ~msg:"the bounded check must stop abduction" (Error ()) outcome;
  assert_row_stop ~check ~used ~limit lines;
  let answer = run () in
  assert_bool "the default budget yields the expected answer"
    (implies_cnj (satisfiable_exn answer) expected &&
     implies_cnj (satisfiable_exn expected) answer)

let assert_retry_row_stop ~retry ~disabled ~check ~limit ~used branches =
  let run = row_test_abduction branches in
  let rejection disabled = Strategy.without disabled (fun () ->
      with_search_rows limit (fun () -> Trace.capture (fun () ->
          match run () with
          | _ -> assert_failure "abduction returned an answer"
          | exception Terms.Suspect (goal, loc) -> goal, loc))) in
  let first, first_lines = rejection (retry :: disabled) in
  assert_bool "the first search emits no limit trace"
    (not (List.exists (String.starts_with ~prefix:"TRACE num_limit ") first_lines));
  let retried, lines = rejection disabled in
  assert_equal ~msg:"the retry must preserve the first suspect goal and location"
    ~printer:(fun (goal, loc) -> Format.asprintf "%a@\n%a" pr_loc_long loc Terms.pr_formula goal)
    first retried;
  assert_row_stop ~check ~used ~limit lines

(* The recurrence of [folded_quadratic_cycle]: i steps down by one, j
   steps down along the squares, and the lone guard is 0≤j. *)
let quadratic_cycle () =
  let v n = VNam (Int_sort, n) in
  let field terms = List.map (fun s -> match numeric_formula ("n=" ^ s) with
      | [Eq (_, term, _)] -> term | _ -> assert false) terms in
  [v "i"; v "j"], numeric_formula "0≤j", [field ["i + -1"; "j + -2 i + 1"]]

let product_tests =
  let x i = VId (Num_sort, i) and y i = VId (Num_sort, 100 + i) in
  let lin v = Lin (1, 1, v) in
  let sum n v = Add (List.init n (fun i -> lin (v i))) in
  let xs = sum 65 x and ys = sum 65 y in
  let product = Mul [xs; ys] in
  (* The solver pivots on z, then a, b and c, before the sums' variables. *)
  let z = lin (x 203) and a = lin (x 202) and b = lin (x 201) and c = lin (x 200) in
  let zero = Cst (0, 1) and one = Cst (1, 1) in
  let eq t u = Eq (t, u, dummy_loc) in
  let flat t = flatten_term ~cmp_v:compare dummy_loc t in
  let compact = function
    | [(P _ as m), k], c, _ when Num.sign_num c = 0 -> m, k
    | w -> assert_failure (Format.asprintf "expected a single product in %a" pr_w w) in
  let expanded n (ms, _, _) =
    assert_equal ~printer:string_of_int n (List.length ms);
    assert_bool "expected plain monomials" (List.for_all (function
        | V _, _ -> true | _ -> false) ms) in
  let ws = sum 65 (fun i -> x (i - 100)) in
  let distribution label lhs rhs more =
    label >:: (fun () ->
      let goal = eq z (Mul (a :: b :: more)) in
      let tail = List.map (fun t -> if t = b then rhs else t) more in
      let check state =
        assert_bool "lost the original product" (implies_cnj state [goal]);
        assert_bool "lost the substituted product"
          (implies_cnj state [eq z (Mul (lhs :: rhs :: tail))]);
        if List.mem c more then
          let state = satisfiable_exn ~state [eq c ws] in
          assert_bool "lost the third factor"
            (implies_cnj state [eq z (Mul [lhs; rhs; ws]); goal]) in
      let facts = [goal; eq a lhs; eq b rhs] in
      check (List.fold_left (fun state fact -> satisfiable_exn ~state [fact])
               empty_state facts);
      check (satisfiable_exn facts)) in
  [
    "preserve source-order cancellation and the old expansion boundary" >:: (fun () ->
      expanded 4096 (flat (Mul [sum 64 x; sum 64 y]));
      let plus = Add [a; b] and minus = Add [a; scale_term (-1) 1 b] in
      let zs = sum 64 x and ws = sum 32 y in
      let check factors =
        let t = Mul factors in
        let w = flat t in
        expanded 4096 w;
        assert_bool "agrees with expanded polynomial"
          (NumDefs.MonMap.equal Num.eq_num (fst (poly_of_term t))
             (fst (poly_of_term (expand_w w)))) in
      check [plus; minus; zs; ws];
      check [minus; plus; ws; zs];
      let canonical = flat (Mul [plus; minus; zs; ws]) in
      assert_equal canonical (flat (Mul [zs; ws; plus; minus])));

    "canonical keys, state round trip and cancellation" >:: (fun () ->
      let other = Mul [Add [Mul [scale_term (-2) 1 ys; scale_term (-1) 2 xs]]] in
      let row = flat other in
      let m, k = compact row in
      assert_equal (compact (flat product)) (m, k);
      assert_equal row (flat (expand_w row));
      let changed = Mul [Add [xs; lin (x 0)]; ys] in
      let n, _ = compact (flat changed) in
      assert_equal 2 (Coord.degree m);
      assert_bool "same variables and degree do not imply equality"
        (cmp_mon compare m n <> 0 && Coord.compare m n <> 0);
      assert_equal 2 (WSet.cardinal (wset_of_list [row; flat product; flat changed]));
      let state = satisfiable_exn [eq a product] in
      assert_bool "nonlinear state" (state_has_nonlinear state);
      let rekeyed = rekey_state ~cmp_v:compare ~cmp_w:(order_rows compare) state in
      let restored = satisfiable_exn (formula_of_state rekeyed) in
      let shared = satisfiable_exn ~state:restored [eq b other] in
      assert_bool "cancel shared product" (implies_cnj shared [eq a b]);
      let shifted = [eq b (Add [product; one]); eq a b] in
      List.iter (function
          | Aux.Left (Terms.Contradiction (Num_sort, _, _, _)) -> ()
          | _ -> assert_failure "expected the residual numeric contradiction 0 = 1")
        [satisfiable ~state:restored shifted; satisfiable (eq a product :: shifted)];
      let extrema = MonMap.empty, MonMap.empty, [row, flat a], [flat b, row] in
      assert_equal ([], [], [row, flat a], [flat b, row])
        (split_flatten ~cmp_v:compare (formula_of_state extrema));
      let cube = Mul [a; ys; xs] in
      let mon, _ = compact (flat cube) in
      assert_equal 3 (Coord.degree mon);
      assert_equal (flat cube) (flat (Mul [product; a]));
      assert_equal (flat cube) (flat (expand_w (flat cube))));

    "factor substitutions, renaming and incremental pivots" >:: (fun () ->
      let row = flat product in
      let kill n = monmap_of_assoc (List.init n (fun i -> Coord.of_var (x i), flat zero)) in
      assert_bool "zero factor" (zero_p (subst_w ~cmp_v:compare (kill 65) row));
      let small = subst_w ~cmp_v:compare (kill 64) row in
      expanded 65 small;
      assert_bool "shrunk factor distributes"
        (equal_w ~cmp_v:compare small (flat (Mul [lin (x 64); ys])));
      let changed = subst_one ~cmp_v:compare (Coord.of_var (x 0), flat b) row in
      let renamed = rename_w ~cmp_v:compare (VarMap.singleton (x 0) (x 201)) row in
      assert_equal (compact changed) (compact renamed);
      assert_bool "new support"
        (not (VarSet.mem (x 0) (fvs_w changed)) && VarSet.mem (x 201) (fvs_w changed));
      let cancel = Add [xs; scale_term (-1) 1 (lin (x 201))] in
      let subst = VarMap.singleton (x 0) (x 201) in
      let reduced = rename_w ~cmp_v:compare subst (flat (Mul [cancel; ys])) in
      assert_bool "non-injective renaming cancels within a factor"
        (equal_w ~cmp_v:compare reduced (flat (Mul [sum 64 (fun i -> x (i+1)); ys])));
      let state = satisfiable_exn [eq a product] in
      let zeros = List.init 65 (fun i -> eq (lin (x i)) zero) in
      assert_bool "incremental solve touches product on RHS"
        (implies_cnj (satisfiable_exn ~state zeros) [eq a zero]));

    distribution "incremental distribution keeps the original equation" xs ys [];
    distribution "incremental distribution of a compact RHS" (sum 2 x) (Mul [ys; ws]) [];
    distribution "incremental distribution of a repeated variable" (sum 2 x) ys [b];
    distribution "incremental distribution with a common monomial" xs ys [c];

    "extract a repeated common monomial including a constant quotient" >:: (fun () ->
      let g = Mul [c; c] in
      let terms = List.init 65 (fun i -> Mul [g; lin (x i)]) in
      let distributed = Mul [Add (g :: terms); ys] in
      assert_equal (compact (flat (Mul [g; Add [xs; one]; ys])))
        (compact (flat distributed)));

    "repivoting spends the substitution budget" >:: (fun () ->
      let facts = [eq b (NumDefs.diff c xs); eq a (Mul [c; c])] in
      let run n =
        separate_subst_charged ~charge:(row_charge (Some n)) empty_q
          ~bvs:(VarSet.singleton (x 201)) ~apply:true facts in
      assert_raises (Projection_limit Rows) (fun () -> ignore (run 1));
      let _, sb, _ = run 8192 in
      assert_bool "repivoted the linear variable" (VarMap.mem (x 200) sb));

    "squaring a compact product doubles its retained terms" >:: (fun () ->
      let square row = mul_w ~cmp_v:compare row row in
      let rec check count row =
        match compact row with
        | P (_, fs), _ ->
          assert_equal count (List.length fs);
          if count = 32 then
            assert_raises (Projection_limit Expansion) (fun () -> ignore (square row))
          else check (count * 2) (square row)
        | _ -> assert_failure "expected compact square" in
      check 2 (flat product));

    "substitution spends the row budget on retained terms" >:: (fun () ->
      let state = satisfiable_exn [eq a xs; eq b ys] in
      let check state t =
        assert_raises (Projection_limit Rows) (fun () ->
            ignore (satisfiable ~max_rows:1 ~state [eq t zero])) in
      check empty_state product;
      check state (Mul [a; b]));

    "stop substituting as soon as one factor exceeds its budget" >:: (fun () ->
      let first = Add [Mul [a; a; xs]; one] in
      let row = flat (Mul [first; ys]) in
      (* Each of 65 terms contributes 78 distinct monomials after squaring. *)
      let rhs = flat (sum 12 y) in
      let sb = MonMap.singleton (Coord.of_var (x 202)) rhs in
      (* The 53rd expansion crosses 4,096 terms. A delayed size check
         would instead hit the row budget on the 54th square. *)
      let charge = row_charge (Some 7700) in
      assert_raises (Projection_limit Expansion) (fun () ->
          ignore (subst_w ~charge ~cmp_v:compare sb row)));

    "scope, exact projection and residual classification" >:: (fun () ->
      let u = y 17 in
      let q = {empty_q with uni_v = ((=) u)} in
      let first v w =
        let c = compare (w = u) (v = u) in if c = 0 then compare v w else c in
      List.iter (fun size ->
          let goal = [eq a (Mul [sum size x; sum size y])] in
          ignore (holds ~cmp_v:(fun v w -> first w v) q VarSet.empty empty_state goal);
          (match holds ~cmp_v:first q VarSet.empty empty_state goal with
           | exception Terms.Contradiction (Num_sort, "Quantifier violation (numeric equation)", _, _) -> ()
           | _ -> assert_failure "missed universal in the second factor");
          let _, held = abductive_holds ~cmp_v:first q ~bvs:(VarSet.singleton u) empty_state goal in
          assert_bool "held equation mentions the universal" (VarSet.mem u (fvs_formula held)))
        [64; 65];
      let goal = [eq product one] in
      assert_raises Nonlinear_elimination (fun () ->
          ignore (project_exists ~vars:(VarSet.singleton u) goal));
      let sb, _, residual, classified = separate_subst_classified empty_q ~apply:true goal in
      assert_bool "no variable pivot" (VarMap.is_empty sb);
      assert_bool "retained nonlinear equation"
        (match classified with [Nonlinear_eq, _] -> true | _ -> false);
      assert_bool "retained the original product" (implies_cnj (satisfiable_exn residual) goal));

    "primitive content controls integrality" >:: (fun () ->
      let left = sum 65 (fun i -> VId (Int_sort, i)) in
      let right = sum 65 (fun i -> VId (Int_sort, i + 100)) in
      let half = scale_term 1 2 left in
      List.iter (fun t ->
          let w = flat t in
          ignore (compact w);
          assert_equal ~printer:string_of_bool (term_sort t = Int_sort) (integer_w w);
          assert_equal (integer_w w) (subsort_w (VId (Int_sort, 0)) w))
        [Mul [left; right]; Mul [half; right]; Mul [half; scale_term 2 1 right];
         Mul [left; ys]; Mul [left; left]]);

    "bound the retained factors and reject recursive sums" >:: (fun () ->
      let first = Add [Mul [sum 63 x; sum 64 y]; a] in
      ignore (compact (flat (Mul [first; sum 63 x])));
      let huge = Add [Mul [sum 64 x; sum 64 y]; a] in
      let overflow = Add [Mul [Cst (max_int, 1); Lin (2, 1, x 0)]; sum 65 y] in
      List.iter (fun t ->
          assert_raises (Projection_limit Expansion) (fun () -> ignore (flat t)))
        [Mul [first; sum 64 x]; Mul [huge; Add [b; one]];
         Mul [Add [product; a]; Add [b; one]]; Mul [overflow; xs]]);
  ]

let tests = "NumLogic" >::: [
  "#1427: a state that gives an integer a fraction" >:: (fun () ->
    let n = VNam (Int_sort, "n") and k = VNam (Int_sort, "k")
    and x = VNam (Num_sort, "x") and y = VNam (Num_sort, "y") in
    let row terms cst = norm_w ~cmp_v:compare
        (List.map (fun (v, c) -> Coord.of_var v, c) terms, cst, dummy_loc) in
    (* [low <= v <= high] *)
    let between low v high = [row [v, !/(-1)] low; row [v, !/1] (Num.minus_num high)] in
    let check expected msg ?(eqn = []) ineqn =
      let state = solve ~eqn ~ineqn ~cmp_v:compare ~cmp_w:(order_rows compare)
          (fun _ -> false) in
      assert_equal ~msg ~printer:string_of_bool expected (fractional_state state) in
    let third = Num.(!/1 // !/3) and half = Num.(!/1 // !/2) in
    let refused = check true and kept = check false in
    refused "2 n = 3" ~eqn:[row [n, !/2] !/(-3)] [];
    refused "2 n = 2 k + 1" ~eqn:[row [n, !/2; k, !/(-2)] !/(-1)] [];
    refused "1/3 <= n <= 1/2" (between third n half);
    refused "2 n = -k and 2/3 <= k <= 4/3" ~eqn:[row [k, !/1; n, !/2] !/0]
      (between Num.(!/2 // !/3) k Num.(!/4 // !/3));
    refused "n = x and 1/3 <= x <= 1/2" ~eqn:[row [n, !/1; x, !/(-1)] !/0]
      (between third x half);
    kept "2 n = 4" ~eqn:[row [n, !/2] !/(-4)] [];
    kept "2 n = k + 1" ~eqn:[row [n, !/2; k, !/(-1)] !/(-1)] [];
    kept "2 n = 2 x + 1" ~eqn:[row [n, !/2; x, !/(-2)] !/(-1)] [];
    kept "1/3 <= n <= 1" (between third n !/1);
    kept "n <= 1/2" [row [n, !/1] (Num.minus_num half)];
    kept "2 x = 3" ~eqn:[row [x, !/2] !/(-3)] [];
    kept "1/3 <= x <= 1/2" (between third x half);
    kept "y = x and 1/3 <= x <= 1/2" ~eqn:[row [x, !/1; y, !/(-1)] !/0]
      (between third x half));
  "#1106: a row sorted under another order is refused" >:: (fun () ->
    skip_if (not BuildProfile.check_rows) "a release build leaves the check out";
    let flipped a b = compare b a in
    let row cmp_v k = norm_w ~cmp_v
        ([Coord.of_var (VNam (Num_sort, "a")), !/k;
          Coord.of_var (VNam (Num_sort, "b")), !/k], !/0, dummy_loc) in
    let refused what f =
      match f () with
      | exception Unsorted_row _ -> ()
      | _ -> assert_failure (what ^ ": expected Unsorted_row") in
    let sum = sum_w ~cmp_v:compare in
    assert_bool "rows in the given order cancel"
      (zero_p (sum (row compare 1) (row compare (-1))));
    refused "second row" (fun () -> sum (row compare 1) (row flipped (-1)));
    refused "first row" (fun () -> sum (row flipped 1) (row compare (-1)));
    refused "with a constant" (fun () -> sum (row flipped 1) ([], !/1, dummy_loc));
    let solve = solve ~cmp_v:compare ~cmp_w:(order_rows compare) in
    let w = row flipped 1 in
    ignore (solve ~eqn:[row compare 1] (fun _ -> false));
    refused "solve ~eqn" (fun () -> solve ~eqn:[w] (fun _ -> false));
    refused "solve ~ineqn" (fun () -> solve ~ineqn:[w] (fun _ -> false));
    refused "solve ~optis" (fun () -> solve ~optis:[row compare 1, w] (fun _ -> false));
    refused "solve ~suboptis" (fun () -> solve ~suboptis:[w, row compare 1] (fun _ -> false));
    refused "solve ~cnj'" (fun () -> solve ~cnj':[Leq_w w] (fun _ -> false));
    let a_is_b, _, _, _ = NumLogic.solve ~eqn:[sum_w ~cmp_v:flipped w
          ([Coord.of_var (VNam (Num_sort, "a")), !/(-2)], !/0, dummy_loc)]
        ~cmp_v:flipped ~cmp_w:(order_rows flipped) (fun _ -> false)
    and _, bounds, _, _ = NumLogic.solve ~ineqn:[w]
        ~cmp_v:flipped ~cmp_w:(order_rows flipped) (fun _ -> false) in
    refused "solve ~eqs" (fun () -> solve ~eqs:a_is_b (fun _ -> false));
    refused "solve ~eqs'" (fun () -> solve ~eqs':a_is_b (fun _ -> false));
    refused "solve ~ineqs" (fun () -> solve ~ineqs:bounds (fun _ -> false));
    let implies = implies_ineq ~charge:ignore ~cmp_v:compare ~cmp_w:(order_rows compare) in
    refused "implies_ineq, row" (fun () -> implies MonMap.empty w);
    refused "implies_ineq, bounds" (fun () -> implies bounds (row compare 1)));
  "#1110: joining two solved states gives the state and charges of solving anew" >:: (fun () ->
    let cmp_v = compare in
    let cmp_w = order_rows cmp_v in
    let rand = Random.State.make [|1110|] in
    let int n = Random.State.int rand n in
    let row n_vars =
      norm_w ~cmp_v
        (List.init n_vars (fun _ ->
             Coord.of_var (VId (Num_sort, int 9)), !/(int 5 - 2)),
         !/(int 7 - 3), dummy_loc) in
    let rows n n_vars = List.init n (fun _ -> row n_vars) in
    let solve = solve ~cmp_v ~cmp_w in
    let bare rows = List.sort compare
        (List.map (fun (vars, cst, _) ->
             List.map (fun (m, k) -> m, Num.string_of_num k) vars,
             Num.string_of_num cst) rows) in
    let bare2 pairs = List.sort compare
        (List.map (fun (w1, w2) -> bare [w1], bare [w2]) pairs) in
    (* A budget checks each debit before it accepts it, so the debits have to
       agree one by one. A debit of no rows never trips it. *)
    let run f =
      let debits = ref [] in
      let res = match f ~charge:(fun n -> if n <> 0 then debits := n :: !debits) with
        | eqs, ineqs, optis, suboptis ->
          Some (bare (unsubst eqs), bare (unsolve ineqs), bare2 optis, bare2 suboptis)
        | exception Terms.Contradiction _ -> None in
      res, List.rev !debits in
    let solved = ref 0 and refuted = ref 0 in
    for case = 1 to 2000 do
      match
        solve ~eqn:(rows (int 3) 3) ~ineqn:(rows (1 + int 4) 3) (fun _ -> false),
        solve ~eqn:(rows (2 + int 4) 3) (fun _ -> false)
      with
      | exception Terms.Contradiction _ -> ()
      | (eqs, ineqs, _, _), (candidate, _, _, _) ->
        let ineqn = rows (int 3) 3
        and optis = List.init (int 2) (fun _ -> row 2, row 2)
        and suboptis = List.init (int 2) (fun _ -> row 2, row 2) in
        let anew, anew_debits = run (fun ~charge ->
            solve ~charge ~eqs ~ineqs ~optis ~suboptis
              ~eqn:(unsubst candidate) ~ineqn (fun _ -> false))
        and joined, joined_debits = run (fun ~charge ->
            solve_joined ~charge ~solved:candidate ~eqs ~ineqs ~optis ~suboptis
              ~ineqn ~cmp_v ~cmp_w (fun _ -> false)) in
        incr (if anew = None then refuted else solved);
        let msg what = Printf.sprintf "%s of case %d" what case in
        assert_bool (msg "state") (anew = joined);
        assert_equal ~msg:(msg "debits") ~printer:(fun ds ->
            String.concat " " (List.map string_of_int ds)) anew_debits joined_debits
    done;
    assert_bool (Printf.sprintf "solved %d, refuted %d" !solved !refuted)
      (!solved > 100 && !refuted > 100));
  "#1110: joining does not eliminate the larger state's equations again" >:: (fun () ->
    let comparisons = ref 0 in
    let cmp_v a b = incr comparisons; compare a b in
    let cmp_w = order_rows cmp_v in
    let v i = Coord.of_var (VId (Num_sort, i)) in
    let row vars = norm_w ~cmp_v (vars, !/0, dummy_loc) in
    let n = 200 in
    let solved, _, _, _ = solve ~cmp_v ~cmp_w (fun _ -> false)
        ~eqn:(List.init n (fun i -> row [v i, !/1; v (n + i), !/(-1)]))
    and eqs, ineqs, _, _ = solve ~cmp_v ~cmp_w (fun _ -> false)
        ~eqn:[row [v 0, !/1; v 1, !/(-1)]] ~ineqn:[row [v 2, !/1; v 3, !/(-1)]] in
    let count f = comparisons := 0; ignore (f ()); !comparisons in
    let anew = count (fun () ->
        solve ~eqs ~ineqs ~eqn:(unsubst solved) ~cmp_v ~cmp_w (fun _ -> false))
    and joined = count (fun () ->
        solve_joined ~solved ~eqs ~ineqs ~optis:[] ~suboptis:[] ~ineqn:[]
          ~cmp_v ~cmp_w (fun _ -> false)) in
    assert_bool (Printf.sprintf "%d comparisons joined, %d anew" joined anew)
      (joined * 10 < anew));
  "#1106: revert_uni returns bindings in the caller's order" >:: (fun () ->
    let v name = VNam (Num_sort, name) in
    let u = v "u" and x = v "x" and r = v "r" in
    let place v0 = if v0 = u then 0 else if v0 = x then 1 else 2 in
    let cmp_v v1 v2 = compare (place v1) (place v2) in
    let row terms = norm_w ~cmp_v
        (List.map (fun (v, k) -> Coord.of_var v, !/k) terms, !/0, dummy_loc) in
    let sb = Invargent_search.NumCands.revert_uni ~cmp_v ~cmp_w:(order_rows cmp_v)
        ~uni_v:(fun v -> v = u || v = r) ~bvs:VarSet.empty
        ~rigid_params:(VarSet.singleton r) ~nonparam_vars:VarSet.empty
        [row [u, 1; r, -1; x, -1]] in
    let expected, _, _ = row [x, 1; r, 1]
    and vars, _, _ = MonMap.find (Coord.of_var u) sb in
    assert_bool "u = x + r, sorted as x, r" (vars = expected));
  "#1110: revert_uni moves a bound from a helper's variable to the contract's" >:: (fun () ->
    let v name = VNam (Num_sort, name) in
    let local = v "l" and helper = v "h" and contract = v "r" and param = v "p" in
    let row terms = norm_w ~cmp_v:compare
        (List.map (fun (v, k) -> Coord.of_var v, !/k) terms, !/0, dummy_loc) in
    let revert rigid_params eqn =
      Invargent_search.NumCands.revert_uni ~cmp_v:compare ~cmp_w:(order_rows compare)
        ~uni_v:(fun v -> v = local || v = contract) ~bvs:(VarSet.singleton param)
        ~rigid_params ~nonparam_vars:(VarSet.singleton helper) eqn in
    let expect label sb v w =
      match MonMap.find_opt (Coord.of_var v) sb with
      | Some (vars, _, _) -> assert_bool label (vars = [Coord.of_var w, !/1])
      | None -> assert_failure (label ^ ": no binding") in
    let rigid = VarSet.singleton contract in
    expect "helper to contract" (revert rigid [row [helper, 1; contract, -1]])
      helper contract;
    expect "local to helper" (revert rigid [row [local, 1; helper, -1]]) local helper;
    expect "helper to parameter" (revert rigid [row [helper, 1; param, -1]])
      helper param;
    assert_bool "without a contract, a helper's variable stays"
      (MonMap.is_empty (revert VarSet.empty [row [helper, 1; param, -1]])));
  "#1106: abduction probes let Unsorted_row escape" >:: (fun () ->
    let open Invargent_search in
    let run ?probe_unsolvable attempt =
      match JointAbd.run ?probe_unsolvable
              ~sort:Num_sort ~limit:0 ~observe:ignore ~note:ignore
              ~taut:(fun _ -> false) ~cut:ignore
              ~attempt:(fun ~discard:_ ~validation:_ _ _ -> attempt ())
              ~refuse:(fun _ -> Failure "refused")
              ~discard:[] ~validation:() () [()] with
      | exception Unsorted_row _ -> ()
      | _ -> assert_failure "expected Unsorted_row" in
    run ~probe_unsolvable:(fun _ -> raise (Unsorted_row "probe"))
      (fun () -> JointAbd.Out_of_budget);
    (* The scan and the revisit come before the default probe. *)
    let calls = ref 0 in
    run (fun () ->
        incr calls;
        if !calls <= 2 then JointAbd.Out_of_budget
        else raise (Unsorted_row "default probe")));
  "large source fractions cancel before conversion back to an index" >:: (fun () ->
    let v = VNam (Int_sort, "i") and m = max_int in
    assert_equal (Lin (1,1,v)) (scale_term m 2 (Lin (2,m,v)));
    assert_equal (Lin (1,1,v)) (add (Lin (m-1,m,v)) (Lin (1,m,v)));
    assert_equal ~cmp:Big_int.eq_big_int ~printer:Big_int.string_of_big_int
      (Big_int.big_int_of_int m) (denom (Add [Cst (1,m);Cst (1,m)]));
    let expected_lcm = Big_int.(mult_big_int (big_int_of_int m) (big_int_of_int (m - 1))) in
    assert_equal ~cmp:Big_int.eq_big_int ~printer:Big_int.string_of_big_int
      expected_lcm (denom (Add [Cst (1,m);Cst (1,m-1)]));
    let oversized = add (Lin (m,1,v)) (Lin (m,1,v)) in
    let at_one = satisfiable_exn [Eq (Lin (1,1,v),Cst (1,1),dummy_loc)] in
    assert_bool "a sum too large for one literal stays positive"
      (implies_cnj at_one [Leq (Cst (1,1),oversized,dummy_loc)]));
  "#789: required affine equalities round-trip two signed summands" >:: (fun () ->
    let i = Coord.of_var (VNam (Int_sort, "i")) in
    let j = Coord.of_var (VNam (Int_sort, "j")) in
    let cmp_v = Stdlib.compare in
    let twice = Num.(!/max_int +/ !/max_int) in
    let limit = Num.(minus_num (!/min_int +/ !/min_int)) in
    let row c = [i, !/1; j, c], Num.minus_num c, dummy_loc in
    let check w =
      assert_equal None (expand_atom_opt true w);
      TestFixtures.assert_overflow (fun () -> expand_atom false w);
      match flatten ~cmp_v (expand_atom true w) with
      | Eq_w actual -> assert_bool "exact signed coefficients" (equal_w ~cmp_v w actual)
      | _ -> assert_failure "expected an equation" in
    List.iter (fun c ->
        check (row c);
        check (mult !/(-1) (row c)))
      [twice; Num.(twice -/ !/1); Num.(limit -/ !/1); limit];
    let beyond = Num.(limit +/ !/1) in
    List.iter (fun w ->
        TestFixtures.assert_overflow (fun () -> expand_atom true w))
      [[i, !/1; j, beyond], !/0, dummy_loc;
       [i, !/1], Num.minus_num beyond, dummy_loc]);
  "denom and negation_elim stay in big numbers past max_int (#187)" >:: (fun () ->
    let m = max_int and ms = string_of_int max_int and ms1 = string_of_int (max_int - 1) in
    let i = VNam (Int_sort, "i") and j = VNam (Int_sort, "j") and n = VNam (Int_sort, "n") in
    let two_fracs = Add [Lin (1, m, i); Lin (1, m - 1, j)] in
    let k = denom two_fracs in
    assert_equal ~cmp:Big_int.eq_big_int ~printer:Big_int.string_of_big_int
      Big_int.(mult_big_int (big_int_of_int m) (big_int_of_int (m - 1))) k;
    assert_equal
      (Some (Add [Lin (-(m - 1), 1, i); Lin (-m, 1, j)]))
      (scale_term_big_int (Big_int.minus_big_int k) two_fracs);
    assert_equal None
      (scale_term_big_int (Big_int.minus_big_int k) (Add [Lin (1, 1, n); two_fracs]));
    (* Exact cleared-denominator separation when lcm > max_int but scaled terms fit:
       at i = -1, j = 1 the gap 1/(m*(m-1)) is smaller than 1/max_int. *)
    let check_neg required forbidden =
      let live = List.map (fun s -> satisfiable_exn (numeric_formula s)) required in
      let bad = List.map (fun s -> numeric_formula s, dummy_loc) forbidden in
      let answer = negation_elim q ~bvs:VarSet.empty ~verif_cns:live bad in
      assert_bool "negation_elim produced a nonempty guard" (answer <> []);
      List.iter (fun state -> assert_bool "a positive witness survives the guard"
          (match satisfiable ~state answer with Right _ -> true | Left _ -> false)) live;
      List.iter (fun (cnj, _) -> assert_bool "the guard excludes the forbidden cell"
          (match satisfiable (answer @ cnj) with Left _ -> true | Right _ -> false)) bad in
    check_neg ["i= -1 ∧ j=1"] ["1/" ^ ms ^ " i + 1/" ^ ms1 ^ " j ≤ 0"];
    check_neg ["i= -1 ∧ j=1"] ["1/" ^ ms ^ " i + 1/" ^ ms1 ^ " j = 0"];
    check_neg ["i= -1 ∧ j=1 ∧ n=1"]
      ["min(1/" ^ ms ^ " i + 1/" ^ ms1 ^ " j, n) ≤ 0"];
    (* Overflow fallback when a scaled term genuinely exceeds max_int. *)
    check_neg ["n=1 ∧ i=0 ∧ j=0"] ["n + 1/" ^ ms ^ " i + 1/" ^ ms1 ^ " j ≤ 0"]);
  "disjelim w_complexity2 stays in big numbers past max_int (#187)" >:: (fun () ->
    let ms = string_of_int max_int in
    let v s = VNam (Int_sort, s) in
    let i = v "i" and j = v "j" and m = v "m" in
    let ks = [v "k0"; v "k1"; v "k2"; v "k3"] in
    let ls = [v "l1"; v "l2"; v "l3"; v "l4"; v "l5"] in
    (* Keeping j in preserve leaves every polytope face within max_int, while
       ineq_transitive_cl sums the two max_int offsets across j into 2*max_int
       on i <= max_int*(k0+k1+k2) + k3 + 2*max_int (unit pivot on k3 keeps j's
       coefficient at 1). w_complexity2 scores it in Big_int behind the five
       simpler bounds before list_take. *)
    let brs = [
      [], numeric_formula
        ("i ≤ j + " ^ ms ^ " ∧ j ≤ " ^ ms ^ " k0 + " ^ ms ^ " k1 + " ^ ms ^ " k2 + k3 + " ^ ms ^
         " ∧ i ≤ l1 ∧ i ≤ l2 ∧ i ≤ l3 ∧ i ≤ l4 ∧ i ≤ l5");
      [], numeric_formula "i ≤ m";
    ] in
    let bvs = vars_of_list (j :: m :: ks @ ls) in
    let preserve = VarSet.add i bvs in
    let _, _, ans, _ = disjelim q ~target_vs:(VarSet.singleton i) ~preserve
        ~bvs ~param_bvs:bvs ~guess:false ~initstep:false brs in
    assert_equal ~printer:string_of_int !max_subopti_postcond
      (List.length (List.filter (function Subopti _ -> true | _ -> false) ans));
    (* With bvs empty, an unrepresentable derived bound (denominator M*(M-1))
       outranks the simpler bounds; disjelim skips it before list_take so the
       representable k and n1..n4 bounds fill all five slots. *)
    let ms1 = string_of_int (max_int - 1) in
    let k = v "k" and l1 = v "l1" and l2 = v "l2" in
    let ns = [v "n1"; v "n2"; v "n3"; v "n4"] in
    let brs2 = [
      [], numeric_formula
        ("i + 1/" ^ ms ^ " j ≤ k ∧ k ≤ l1 + l2 + 1/" ^ ms1 ^ " j + " ^ ms ^
         " ∧ i ≤ n1 ∧ i ≤ n2 ∧ i ≤ n3 ∧ i ≤ n4");
      [], numeric_formula "i ≤ m";
    ] in
    let preserve2 = vars_of_list (i :: j :: m :: k :: l1 :: l2 :: ns) in
    let _, _, ans2, _ = disjelim q ~target_vs:(VarSet.singleton i) ~preserve:preserve2
        ~bvs:VarSet.empty ~param_bvs:VarSet.empty ~guess:false ~initstep:false brs2 in
    let subs2 = List.filter (function Subopti _ -> true | _ -> false) ans2 in
    assert_equal ~printer:string_of_int !max_subopti_postcond (List.length subs2);
    let has_var v = List.exists (fun a -> VarSet.mem v (fvs_atom a)) subs2 in
    List.iter (fun v ->
        assert_bool ("expected representable bound mentioning " ^ var_str v) (has_var v))
      (k :: ns);
    List.iter (fun v ->
        assert_bool ("unrepresentable bound mentioning " ^ var_str v ^ " must be skipped")
          (not (has_var v)))
      [l1; l2]);
  "#739 projection" >::: (
    let check_projection ?exact_row name source expected guard =
      name >:: (fun () ->
          let expected = numeric_formula expected in
          let preserve = NumDefs.fvs_formula (expected @ numeric_formula guard) in
          let opposite = match numeric_formula guard with
            | [Leq (a, b, lc)] -> [Leq (b, a, lc)]
            | _ -> assert false in
          let br = numeric_formula source in
          let inputs = [br @ numeric_formula guard; br @ opposite] in
          let _, _, ans, regions = disjelim empty_q ~target_vs:preserve ~preserve
              ~bvs:preserve (List.map (fun phi -> [], phi) inputs) in
          assert_equal 2 (List.length regions);
          List.iter (fun input ->
              assert_bool "input implies answer" (implies_cnj (satisfiable_exn input) ans))
            inputs;
          let survives phi =
            assert_bool "eliminated variables absent"
              (VarSet.subset (NumDefs.fvs_formula phi) preserve);
            implies_cnj (satisfiable_exn phi) expected &&
            (match exact_row with
             | None -> true
             | Some pred -> pred expected phi) in
          assert_equal ~msg:"shared comparison in answer and both regions"
            ~printer:(fun flags -> String.concat ", " (List.map string_of_bool flags))
            [true; true; true] (List.map survives (ans :: regions))) in
    let low = string_of_int min_int in
    let check source expected guard = check_projection source source expected guard in
    let shared source guard = check source source guard in
    [
      shared ("1/2 x ≤ " ^ low ^ " y") "0 ≤ x";
      shared ("1/2 y ≤ " ^ low ^ " x") "0 ≤ y";
      shared ("1/2 ≤ " ^ low ^ " x") "x ≤ -1";
      shared ("1/2 i ≤ " ^ low ^ " j") "0 ≤ i";
      shared ("1/2 ≤ " ^ low ^ " i") "i ≤ -1";
      shared ("1/2 x ≤ " ^ low) "0 ≤ y";
      shared ("2/3 i ≤ " ^ low ^ " j") "0 ≤ i";
      shared ("2/3 ≤ " ^ low ^ " x") "x ≤ -1";
      check ("z = x - y ∧ 1/2 ≤ " ^ low ^ " z")
        ("1/2 + " ^ low ^ " y ≤ " ^ low ^ " x") "0 ≤ y";
      check ("z = 2 x - 2 y ∧ 1/2 ≤ " ^ low ^ " z")
        ("1/4 + " ^ low ^ " y ≤ " ^ low ^ " x") "0 ≤ y";
      check ("z = x - 2 y ∧ 1/2 ≤ " ^ low ^ " z")
        ("1/4 + " ^ low ^ " y ≤ " ^ string_of_int (min_int / 2) ^ " x") "0 ≤ y";
      check ("y = 2 ∧ 1/2 x ≤ " ^ low ^ " y") ("1/4 x ≤ " ^ low) "0 ≤ w";
      check ("k = i ∧ 2/3 k = " ^ low ^ " j") ("2/3 i = " ^ low ^ " j") "0 ≤ i";
      check ("k = j ∧ 2/3 i = " ^ low ^ " j") ("2/3 i = " ^ low ^ " k") "0 ≤ i";
      check ("l = n + 1 ∧ y = x ∧ 1/2 l = " ^ low ^ " y")
        ("1/2 n + 1/2 = " ^ low ^ " x") "0 ≤ n";
      check ("l = n + 1 ∧ y = 2 x ∧ 1/2 l ≤ " ^ low ^ " y")
        ("1/4 n + 1/4 ≤ " ^ low ^ " x") "0 ≤ n";
      "#959 projection" >::: (
        let half_low = string_of_int (min_int / 2) in
        let high = string_of_int max_int in
        let a1 = string_of_int (max_int - 1) in
        let d_const = string_of_int (-(min_int / 4) * 3) in
        let eq_row_match expected phi =
          let exp = match flatten ~cmp_v:compare (List.hd expected) with
            | Eq_w row -> row
            | _ -> assert false in
          List.exists (fun a ->
              match flatten ~cmp_v:compare a with
              | Eq_w row ->
                equal_w ~cmp_v:compare row exp ||
                equal_w ~cmp_v:compare row (mult !/(-1) exp)
              | _ -> false) phi in
        let check name source expected guard =
          check_projection ~exact_row:eq_row_match name source expected guard in
        [
          check "unit affine equation"
            ("z = x - y ∧ 1/2 = " ^ low ^ " z")
            ("1/2 + " ^ low ^ " y = " ^ low ^ " x") "0 ≤ y";
          check "unit affine opposite bounds"
            ("z = x - y ∧ 1/2 ≤ " ^ low ^ " z ∧ " ^ low ^ " z ≤ 1/2")
            ("1/2 + " ^ low ^ " y = " ^ low ^ " x") "0 ≤ y";
          check "doubled affine equation"
            ("z = 2 x - 2 y ∧ 1/2 = " ^ low ^ " z")
            ("1/4 + " ^ low ^ " y = " ^ low ^ " x") "0 ≤ y";
          check "doubled affine opposite bounds"
            ("z = 2 x - 2 y ∧ 1/2 ≤ " ^ low ^ " z ∧ " ^ low ^ " z ≤ 1/2")
            ("1/4 + " ^ low ^ " y = " ^ low ^ " x") "0 ≤ y";
          check "asymmetric affine equation"
            ("z = x - 2 y ∧ 1/2 = " ^ low ^ " z")
            ("1/4 + " ^ low ^ " y = " ^ half_low ^ " x") "0 ≤ y";
          check "asymmetric affine opposite bounds"
            ("z = x - 2 y ∧ 1/2 ≤ " ^ low ^ " z ∧ " ^ low ^ " z ≤ 1/2")
            ("1/4 + " ^ low ^ " y = " ^ half_low ^ " x") "0 ≤ y";
          check "reversed binding sides"
            ("2 x - 2 y = z ∧ 1/2 = " ^ low ^ " z")
            ("1/4 + " ^ low ^ " y = " ^ low ^ " x") "0 ≤ y";
          check "two-sided affine binding"
            ("z + 2 y = 2 x ∧ 1/2 = " ^ low ^ " z")
            ("1/4 + " ^ low ^ " y = " ^ low ^ " x") "0 ≤ y";
          check "reversed bound order"
            ("z = 2 x - 2 y ∧ " ^ low ^ " z ≤ 1/2 ∧ 1/2 ≤ " ^ low ^ " z")
            ("1/4 + " ^ low ^ " y = " ^ low ^ " x") "0 ≤ y";
          check "chained affine bindings"
            ("z = w - y ∧ w = 2 x - y ∧ 1/2 = " ^ low ^ " z")
            ("1/4 + " ^ low ^ " y = " ^ low ^ " x") "0 ≤ y";
          check "non-constant fractional source"
            ("z = 2 x - 2 y ∧ 1/2 w = " ^ low ^ " z")
            ("1/4 w + " ^ low ^ " y = " ^ low ^ " x") "0 ≤ y";
          check "affine binding with implicit zero"
            ("z = 2 x - 2 y ∧ 0 ≤ x ∧ x ≤ 0 ∧ 1/2 = " ^ low ^ " z")
            ("1/4 + " ^ low ^ " y = 0") "0 ≤ w";
          check "surviving mark alongside perturbed mark"
            ("z = 2 x - 2 y ∧ 1/2 + " ^ low ^ " x = " ^ low ^ " z")
            ("1/4 + " ^ low ^ " y = " ^ half_low ^ " x") "0 ≤ y";
          check "alias survives fitting solved constant"
            ("y = 4 x ∧ 4/3 = " ^ low ^ " y")
            ("1/3 = " ^ low ^ " x") "0 ≤ w";
          check "alias survives redundant root equation"
            ("y = 2 x ∧ 1/2 = " ^ low ^ " y ∧ " ^ a1 ^ " x + y = -1/4")
            ("1/4 = " ^ low ^ " x") "0 ≤ w";
          check "alias survives redundant root equation first"
            (a1 ^ " x + y = -1/4 ∧ y = 2 x ∧ 1/2 = " ^ low ^ " y")
            ("1/4 = " ^ low ^ " x") "0 ≤ w";
          check "multi-term binding survives redundant root equation"
            ("z = 2 x - 2 y ∧ 1/2 = " ^ low ^ " z ∧ " ^ a1 ^ " x + z = " ^ a1 ^ " y - 1/4")
            ("1/4 + " ^ low ^ " y = " ^ low ^ " x") "0 ≤ y";
          check "multi-term binding survives redundant root equation first"
            (a1 ^ " x + z = " ^ a1 ^ " y - 1/4 ∧ z = 2 x - 2 y ∧ 1/2 = " ^ low ^ " z")
            ("1/4 + " ^ low ^ " y = " ^ low ^ " x") "0 ≤ y";
          check "alias survives redundant constant binding"
            ("y = 4 x ∧ 4/3 = " ^ low ^ " y ∧ y = -1/" ^ d_const)
            ("1/3 = " ^ low ^ " x") "0 ≤ w";
          check "alias above the height of a redundant constant"
            ("y = 8589934592 x ∧ 2305843009213693952/2147483649 = " ^ low ^
             " y ∧ y = -1/4294967298")
            ("268435456/2147483649 = " ^ low ^ " x") "0 ≤ w";
          check "constant assembled from two affine rows"
            ("y = 2305843009213693952 x ∧ 2305843009213693952/3 = " ^ low ^
             " y ∧ y + z = -1/6 ∧ y - z ≤ -1/6 ∧ -1/6 ≤ y - z")
            ("1/3 = " ^ low ^ " x") "0 ≤ w";
          check "solved zero displaced by an affine pivot"
            ("z = 0 ∧ y = 4 x + z ∧ 4/3 + z = " ^ low ^ " y")
            ("1/3 = " ^ low ^ " x") "0 ≤ w";
          check "alias survives constant reached through an intermediate binding"
            ("x3 = x ∧ y = 4 x ∧ y + x3 - x = -1/" ^ d_const ^ " ∧ 4/3 = " ^ low ^ " y")
            ("1/3 = " ^ low ^ " x") "0 ≤ w";
          check "opposite affine bounds witness binding"
            ("z ≤ 2 x - 2 y ∧ 2 x - 2 y ≤ z ∧ 1/2 = " ^ low ^ " z")
            ("1/4 + " ^ low ^ " y = " ^ low ^ " x") "0 ≤ y";
          check "differently scaled opposite affine bounds witness binding"
            ("z ≤ 2 x - 2 y ∧ x - y ≤ 1/2 z ∧ 1/2 = " ^ low ^ " z")
            ("1/4 + " ^ low ^ " y = " ^ low ^ " x") "0 ≤ y";
          check "#1030 three-step cycle witnesses binding"
            ("z ≤ w ∧ w ≤ 2 x - 2 y ∧ 2 x - 2 y ≤ z ∧ 1/2 = " ^ low ^ " z")
            ("1/4 + " ^ low ^ " y = " ^ low ^ " x") "0 ≤ y";
          check "integer-summand equation survives projection"
            ("z = " ^ low ^ " x1 + 1/2 w + " ^ high ^ " y ∧ w = 2 x3 ∧ y = 2 x2")
            ("z = " ^ low ^ " x1 + x3 + " ^ high ^ " x2 + " ^ high ^ " x2") "0 ≤ x1";
          check "split candidate survives oversized source image"
            ("2 z = " ^ low ^ " x1 + 1/2 w + " ^ high ^ " y ∧ w = 4 x3 ∧ y = 4 x2")
            ("z = " ^ half_low ^ " x1 + x3 + " ^ high ^ " x2 + " ^ high ^ " x2") "0 ≤ x1";
        ]);
    ]);
  "#739 widening and simplification retain a fractional bound" >:: (fun () ->
    let phi = numeric_formula ("1/2 ≤ " ^ string_of_int min_int ^ " x") in
    let preserve = NumDefs.fvs_formula phi in
    let _, _, answer, _ = disjelim empty_q ~target_vs:preserve ~preserve ~bvs:preserve
        [[], phi; [], phi] in
    let widened = converge empty_q ~initstep:false answer answer in
    let _, simplified = simplify empty_q VarSet.empty widened in
    List.iter (fun out ->
        assert_bool "bound retained" (implies_cnj (satisfiable_exn out) phi);
        assert_bool "no stronger bound" (implies_cnj (satisfiable_exn phi) out))
      [widened; simplified]);
  "#739 controls" >::: (
    let a = string_of_int max_int and b = string_of_int (-(min_int / 2)) in
    let low = string_of_int min_int in
    let parse parts = List.concat_map numeric_formula parts in
    let separate parts =
      separate_subst empty_q ~keep:VarSet.empty ~apply:true (parse parts) in
    let stop name parts = name >:: (fun () ->
        TestFixtures.assert_overflow (fun () -> separate parts)) in
    let split name parts lhs scale = name >:: (fun () ->
        let _, _, residual = separate parts in
        let iv s = Coord.of_var (VNam (Int_sort, s)) in
        let expected = norm_w ~cmp_v:compare
            ([iv "i", scale; iv lhs, !/(-1)], !/0, dummy_loc) in
        let rec summands = function
          | Lin (_,1,VNam (Int_sort,"i")) -> 1
          | Add ts -> List.fold_left (fun n t -> n + summands t) 0 ts
          | _ -> 0 in
        (match residual with
         | [Eq (u,v,_)] -> assert_equal 2 (summands u + summands v)
         | _ -> assert_failure "expected one required equation");
        match flatten_formula ~cmp_v:compare residual with
        | [Eq_w row] ->
          assert_bool "required equation keeps the unscaled integer coefficient"
            (equal_w ~cmp_v:compare expected row)
        | _ -> assert_failure "expected one required equation") in
    let twice = Num.(!/max_int +/ !/max_int) in
    let generated = "k = " ^ b ^ " i ∧ 2 k ≤ " ^ b ^ "/" ^ a ^ " j" in
    let extremum mixed =
      (if mixed then "mixed extremum" else "substituted extremum") >:: (fun () ->
        let br = numeric_formula ("z = " ^ b ^ " x ∧ 0 = min(2 z + 1/2, y)") in
        let generated = numeric_formula ("1/2 = " ^ low ^ " x") in
        (* The other branch can even supply the exact missing spelling. *)
        let other = if mixed then generated else br in
        let preserve = vars_of_list (List.map (fun s -> VNam (Num_sort,s)) ["x";"y"]) in
        let regions = match SearchWiring.Native_num_sort.disjelim empty_q ~previous:[]
            ~target_vs:preserve ~preserve ~bvs:preserve ~param_bvs:preserve
            ~guess:false ~initstep:false [[],other; [],br] with
          | Ok (_,_,_,regions) -> List.filter_map (function 1,phi -> Some phi | _ -> None) regions
          | Error (exn,_) -> raise exn in
        assert_equal 2 (List.length regions);
        List.iter (fun phi ->
            assert_bool "no generated M x + 1/2 equation"
              (not (implies_cnj (satisfiable_exn phi) generated))) regions) in
    [
      split "back substitution" ["l = 2 k ∧ k = " ^ a ^ " i"] "l" twice;
      split "forward substitution" ["2 k = j"; "k = " ^ a ^ " i"] "j" twice;
      stop "oversized inequality" ["k = " ^ a ^ " i ∧ 2 k ≤ j"];
      split "factor 2M" ["l = 4 k ∧ k = " ^ b ^ " i"] "l"
        Num.(minus_num (!/min_int +/ !/min_int));
      split "generated M equation" ["2 k = " ^ b ^ "/" ^ a ^ " j"; "k = " ^ b ^ " i"] "j" twice;
      stop "generated M inequality" [generated];
      stop "flattened M" [a ^ " x = -x + 1/2"];
      extremum false;
      extremum true;
      stop "factor 3M" ["l = 6 k ∧ k = " ^ b ^ " i"];
      stop "disconnected flattening" ["1/2 = " ^ low ^ " w"; a ^ " x = -x + 1/2"];
      stop "disconnected inequality" ["1/2 = " ^ low ^ " w"; generated];
      stop "disconnected 3A" ["1/2 x ≤ " ^ low ^ " y"; "l = 3 k ∧ k = " ^ a ^ " i"];
      stop "cancelled after substitution" ["1/2 x + " ^ a ^ " y + " ^ low ^ " z ≤ 0 ∧ z = 0"];
      stop "cancelled affine marks"
        ["z = 2 x - 2 y ∧ w = 2 y - 2 x ∧ 1/2 i + " ^ a ^ " j ≤ " ^ low ^ " z + " ^ low ^ " w"];
      (* Dividing by two would fit, but neither contribution survived intact. *)
      stop "perturbed affine mark" ["z = 2 x - 2 y ∧ 1/2 - 2 x + 2 y ≤ " ^ low ^ " z"];
      stop "one bound cannot witness an equation" ["1/2 ≤ " ^ low ^ " x"; a ^ " x = -x - 1/2"];
      stop "#959 perturbed affine mark equation"
        ["z = 2 x - 2 y ∧ 1/2 - 2 x + 2 y = " ^ low ^ " z"];
      stop "#959 cancelled affine marks equation"
        ["z = 2 x - 2 y ∧ w = 2 y - 2 x ∧ " ^ a ^ " i = -i + 1/2 + " ^ low ^ " z + " ^ low ^ " w"];
      stop "#959 single bound with flattened M equation"
        ["z = 2 x - 2 y ∧ 1/2 ≤ " ^ low ^ " z"; a ^ " x - " ^ a ^ " y = -x + y - 1/4"];
      stop "#959 disconnected marked comparison with affine binding"
        ["z = 2 x - 2 y ∧ 1/2 = " ^ low ^ " w"; a ^ " x - " ^ a ^ " y = -x + y - 1/4"];
    ]);
  "#250: disjelim handles projected faces and guards past max_int" >::: (
    let ms = string_of_int max_int in
    let ms1 = string_of_int (max_int - 1) in
    let v s = VNam (Int_sort, s) in
    let i = v "i" and j = v "j" and k = v "k" and l = v "l" and m = v "m" and n = v "n" in
    let k0 = v "k0" and k1 = v "k1" and k2 = v "k2" and k3 = v "k3" in
    let l1 = v "l1" and l2 = v "l2" in
    let check_disjelim label ~target_vs ~preserve ~bvs brs expected =
      let _, _, ans, dsj = disjelim q ~target_vs ~preserve ~bvs
          ~param_bvs:bvs ~guess:false ~initstep:false brs in
      assert_equal ~msg:(label ^ ": projected branch count")
        ~printer:string_of_int (List.length brs) (List.length dsj);
      assert_bool (label ^ ": expected bound preserved in ans")
        (implies_cnj (satisfiable_exn ans) expected);
      ans, dsj in
    (* A common bound must also hold in every projected branch. Extremum
       bounds inferred by combining branches need only hold in [ans]. *)
    let check_common_bound label ~target_vs ~preserve brs expected =
      let ans, dsj = check_disjelim label ~target_vs ~preserve ~bvs:preserve brs expected in
      List.iter (fun (_, br) ->
          assert_bool (label ^ ": input branch implies ans")
            (implies_cnj (satisfiable_exn br) ans))
        brs;
      List.iter (fun br ->
          assert_bool (label ^ ": projected polytope preserves expected bound")
            (implies_cnj (satisfiable_exn br) expected))
        dsj in
    [
      "projected polytope face constant past max_int" >:: (fun () ->
        (* Eliminating local j across two max_int offsets produces a projected
           polytope face with constant -2*max_int; disjelim drops the
           unrepresentable face from dsj_brs while keeping representable bounds
           and both polytopes. *)
        let brs_poly = [
          [], numeric_formula
            ("i ≤ j + " ^ ms ^ " ∧ j ≤ " ^ ms ^ " k0 + " ^ ms ^ " k1 + " ^ ms ^ " k2 + k3 + " ^ ms ^
             " ∧ i ≤ l1");
          [], numeric_formula "i ≤ m";
        ] in
        let bvs_poly = vars_of_list [m; k0; k1; k2; k3; l1] in
        let preserve_poly = VarSet.add i bvs_poly in
        ignore (check_disjelim "projected face constant" ~target_vs:(VarSet.singleton i)
          ~preserve:preserve_poly ~bvs:bvs_poly brs_poly
          (numeric_formula "i ≤ max(l1, m)")));
      "shared unrepresentable inequality in ineqn" >:: (fun () ->
        (* The ridge between i <= -(M-1) and M <= k produces the unrepresentable
           face i <= k - (2*M - 1) in ineqn, which together with k <= M implies
           i <= -(M-1). Filtering ineqn before nonredundant keeps i <= -(M-1). *)
        let brs_ineq = [
          [], numeric_formula ("i ≤ -" ^ ms1 ^ " ∧ k = " ^ ms);
          [], numeric_formula ("i ≤ -" ^ ms ^ " ∧ " ^ ms1 ^ " ≤ k ∧ k ≤ " ^ ms);
        ] in
        let preserve_ineq = vars_of_list [i; k] in
        let _, _, ans_ineq, _ = disjelim q ~target_vs:(vars_of_list [i; k])
            ~preserve:preserve_ineq ~bvs:preserve_ineq ~param_bvs:preserve_ineq
            ~guess:false ~initstep:false brs_ineq in
        let st_ineq = satisfiable_exn ans_ineq in
        assert_bool "unrepresentable ridge in ineqn does not prune i <= -(M-1)"
          (implies_cnj st_ineq (numeric_formula ("i ≤ -" ^ ms1)));
        assert_bool "representable bounds on k survive alongside dropped ridge"
          (implies_cnj st_ineq (numeric_formula (ms1 ^ " ≤ k ∧ k ≤ " ^ ms))));
      "shared unrepresentable equation in common_equations" >:: (fun () ->
        (* intersect_equations derives the unrepresentable common equation
           i = k - (2*M - 1), which together with M-1 <= k <= M implies both
           -M <= i and i <= -(M-1). Filtering common_equations before
           nonredundant keeps all four representable box bounds. *)
        let brs_eq = [
          [], numeric_formula ("i = -" ^ ms1 ^ " ∧ k = " ^ ms);
          [], numeric_formula ("i = -" ^ ms ^ " ∧ k = " ^ ms1);
        ] in
        let preserve_eq = vars_of_list [i; k] in
        let _, _, ans_eq, _ = disjelim q ~target_vs:(vars_of_list [i; k])
            ~preserve:preserve_eq ~bvs:VarSet.empty ~param_bvs:VarSet.empty
            ~guess:false ~initstep:false brs_eq in
        let st_eq = satisfiable_exn ans_eq in
        assert_bool "unrepresentable common equation does not prune bounds on i"
          (implies_cnj st_eq (numeric_formula ("-" ^ ms ^ " ≤ i ∧ i ≤ -" ^ ms1)));
        assert_bool "unrepresentable common equation does not prune bounds on k"
          (implies_cnj st_eq (numeric_formula (ms1 ^ " ≤ k ∧ k ≤ " ^ ms))));
      "projected face variable coefficient denominator past max_int" >:: (fun () ->
        (* Eliminating local k produces a projected face with denominator
           M*(M-1) exceeding max_int; transitive closure stays in exact rationals
           and keeps representable bounds. *)
        let brs_coef = [
          [], numeric_formula
            ("i + 1/" ^ ms ^ " j ≤ k ∧ k ≤ l1 + l2 + 1/" ^ ms1 ^ " j + " ^ ms ^ " ∧ i ≤ n");
          [], numeric_formula "i ≤ m";
        ] in
        let preserve_coef = vars_of_list [i; j; m; l1; l2; n] in
        ignore (check_disjelim "projected face denominator" ~target_vs:(VarSet.singleton i)
          ~preserve:preserve_coef ~bvs:VarSet.empty brs_coef
          (numeric_formula "i ≤ max(n, m)")));
      "projected equation variable coefficient denominator past max_int" >:: (fun () ->
        (* Eliminating local k from branch equations produces a row in brs_eqn
           with denominator M*(M-1) exceeding max_int; opti transitive closure
           stays in exact rationals and still discovers n = min(l1, l2). *)
        let brs_eq_coef = [
          [], numeric_formula
            ("i + 1/" ^ ms ^ " j = k ∧ k = l1 + 1/" ^ ms1 ^ " j ∧ n = l1 ∧ l1 ≤ l2");
          [], numeric_formula "n = l2 ∧ l2 ≤ l1";
        ] in
        let preserve_eq_coef = vars_of_list [i; j; l1; l2; n] in
        ignore (check_disjelim "projected equation denominator" ~target_vs:(vars_of_list [i; n])
          ~preserve:preserve_eq_coef ~bvs:VarSet.empty brs_eq_coef
          (numeric_formula "n = min(l1, l2)")));
      "unrepresentable validate order guard under initstep" >:: (fun () ->
        (* Under initstep, validate does not emit an arm whose order guard
           -k - 2*max_int <= 0 cannot fit in int, falling back to the
           representable subopti instead. Two branches with 0 <= k make the
           reverse ordering fail in a majority of regions so validate enters
           the guarded-arm selection path. *)
        let brs_guard = [
          [], numeric_formula ("0 ≤ k ∧ i ≤ k + l + " ^ ms);
          [], numeric_formula ("1 ≤ k ∧ i ≤ k + l + " ^ ms);
          [], numeric_formula ("i ≤ l + -" ^ ms);
        ] in
        let param_bvs_guard = vars_of_list [k; l] in
        let preserve_guard = vars_of_list [i; k; l] in
        let _, abd_guard, ans_guard, _ = disjelim q ~target_vs:(VarSet.singleton i)
            ~preserve:preserve_guard ~bvs:preserve_guard ~param_bvs:param_bvs_guard
            ~guess:false ~initstep:true brs_guard in
        assert_equal [] abd_guard;
        assert_bool "unrepresentable order guard falls back cleanly to i <= max(k + l + M, l - M)"
          (implies_cnj (satisfiable_exn ans_guard)
             (numeric_formula ("i ≤ max(k + l + " ^ ms ^ ", l + -" ^ ms ^ ")")));
        assert_bool "fallback does not assert unguarded i <= k + l + M"
          (not (implies_cnj (satisfiable_exn ans_guard)
                  (numeric_formula ("i ≤ k + l + " ^ ms)))));
      "min_int common equation survives negated orientation" >:: (fun () ->
        (* When a common equation has constant -min_int = max_int + 1 in the
           initial orientation (n - i - min_int = 0), orient_expandable_eq and
           expand_atom_opt flip it to i - n + min_int = 0 instead of dropping it. *)
        let min_s = string_of_int min_int in
        let brs_min = [
          [], numeric_formula ("n = i + " ^ min_s ^ " ∧ 0 ≤ i");
          [], numeric_formula ("n = i + " ^ min_s ^ " ∧ i ≤ 0");
        ] in
        let preserve_min = vars_of_list [i; n] in
        check_common_bound "min_int common equation" ~target_vs:(VarSet.singleton n)
          ~preserve:preserve_min brs_min
          (numeric_formula ("n = i + " ^ min_s)));
      "#664: min_int monomial coefficient on RHS survives disjunction elimination" >:: (fun () ->
        let min_s = string_of_int min_int in
        let preserve_mono = vars_of_list [i; j] in
        check_common_bound "i <= min_int * j"
          ~target_vs:(VarSet.singleton i) ~preserve:preserve_mono
          [
            [], numeric_formula ("i ≤ " ^ min_s ^ " j ∧ 0 ≤ i");
            [], numeric_formula ("i ≤ " ^ min_s ^ " j ∧ i ≤ 0");
          ]
          (numeric_formula ("i ≤ " ^ min_s ^ " j"));
        (* Both variable orderings: pivoting on j yields 1/2^62 on i, while
           pivoting on i leaves -min_int directly on j. *)
        check_common_bound "j <= min_int * i"
          ~target_vs:(VarSet.singleton j) ~preserve:preserve_mono
          [
            [], numeric_formula ("j ≤ " ^ min_s ^ " i ∧ 0 ≤ j");
            [], numeric_formula ("j ≤ " ^ min_s ^ " i ∧ j ≤ 0");
          ]
          (numeric_formula ("j ≤ " ^ min_s ^ " i"));
        (* Rational single-variable bound 1 <= min_int * x pivots to
           x + 1/2^62 <= 0, where norm_by_all_gcd keeps 2^62 * x + 1 <= 0. *)
        let x = VNam (Num_sort, "x") and y = VNam (Num_sort, "y") in
        let preserve_x = VarSet.singleton x in
        check_common_bound "rational 1 <= min_int * x"
          ~target_vs:preserve_x ~preserve:preserve_x
          [
            [], numeric_formula ("1 ≤ " ^ min_s ^ " x ∧ x ≤ -1");
            [], numeric_formula ("1 ≤ " ^ min_s ^ " x ∧ -1 ≤ x");
          ]
          (numeric_formula ("1 ≤ " ^ min_s ^ " x"));
        (* Both min_int (left) and -min_int (right) monomials plus a min_int
           RHS constant in the same inequality. *)
        let preserve_both = vars_of_list [i; j; k] in
        check_common_bound "mixed-side min_int inequality"
          ~target_vs:(VarSet.singleton i) ~preserve:preserve_both
          [
            [], numeric_formula
              ("i + " ^ min_s ^ " k ≤ " ^ min_s ^ " j + " ^ min_s ^ " ∧ 0 ≤ i");
            [], numeric_formula
              ("i + " ^ min_s ^ " k ≤ " ^ min_s ^ " j + " ^ min_s ^ " ∧ i ≤ 0");
          ]
          (numeric_formula ("i + " ^ min_s ^ " k ≤ " ^ min_s ^ " j + " ^ min_s));
        (* Common equation with both min_int and -min_int monomials cannot fit
           every monomial on the left in either orientation, yet fits across
           the two sides, including through separate_subst. *)
        let expected_eq = numeric_formula ("i + " ^ min_s ^ " k = " ^ min_s ^ " j") in
        check_common_bound "mixed-side min_int common equation"
          ~target_vs:(VarSet.singleton i) ~preserve:preserve_both
          [
            [], numeric_formula ("i + " ^ min_s ^ " k = " ^ min_s ^ " j ∧ 0 ≤ i");
            [], numeric_formula ("i + " ^ min_s ^ " k = " ^ min_s ^ " j ∧ i ≤ 0");
          ]
          expected_eq;
        let sb_eq, _, rem_eq =
          separate_subst q ~bvs:preserve_both ~keep:VarSet.empty ~apply:true expected_eq in
        assert_bool "separate_subst keeps mixed-side min_int equation out of sb"
          (VarMap.is_empty sb_eq);
        assert_bool "separate_subst preserves mixed-side min_int equation"
          (implies_cnj (satisfiable_exn rem_eq) expected_eq &&
           implies_cnj (satisfiable_exn expected_eq) rem_eq);
        (* Coefficients past -min_int stay rejected in both orientations, and
           extremum arms still require single-term fit because expand_w writes
           one side. *)
        let neg_min_int = Num.minus_num !/min_int in
        let past_min_int = Num.(neg_min_int +/ !/1) in
        let row_rhs_min = [Coord.of_var i, !/1; Coord.of_var j, neg_min_int], !/0, dummy_loc in
        let row_too_big = [Coord.of_var i, !/1; Coord.of_var j, past_min_int], !/0, dummy_loc in
        let row_too_big_piv =
          [Coord.of_var j, !/1; Coord.of_var i, Num.(!/1 // past_min_int)], !/0, dummy_loc in
        let row_rat_too_big =
          [Coord.of_var x, !/1; Coord.of_var y, past_min_int], !/0, dummy_loc in
        let row_rat_too_big_piv =
          [Coord.of_var y, !/1; Coord.of_var x, Num.(!/1 // past_min_int)], !/0, dummy_loc in
        let row_unit = [Coord.of_var i, !/1], !/0, dummy_loc in
        assert_bool "can_expand_w accepts i - min_int * j"
          (can_expand_w row_rhs_min);
        assert_bool "can_expand_w rejects magnitude past -min_int"
          (not (can_expand_w row_too_big));
        assert_bool "can_expand_w rejects pivoted magnitude past -min_int"
          (not (can_expand_w row_too_big_piv));
        assert_bool "can_expand_w rejects rational magnitude past -min_int"
          (not (can_expand_w row_rat_too_big));
        assert_bool "can_expand_w rejects rational pivoted magnitude past -min_int"
          (not (can_expand_w row_rat_too_big_piv));
        assert_bool "orient_expandable_eq rejects magnitude past -min_int"
          (orient_expandable_eq row_too_big = None);
        assert_bool "orient_expandable_eq rejects pivoted magnitude past -min_int"
          (orient_expandable_eq row_too_big_piv = None);
        assert_bool "orient_expandable_eq rejects rational magnitude past -min_int"
          (orient_expandable_eq row_rat_too_big = None);
        assert_bool "orient_expandable_eq rejects rational pivoted magnitude past -min_int"
          (orient_expandable_eq row_rat_too_big_piv = None);
        assert_bool "can_expand_pair still rejects -min_int arm"
          (not (can_expand_pair (row_rhs_min, row_unit))));
      "exact transitive closure replaces looser oversized path with tighter one" >:: (fun () ->
        (* In exact mode (triggered by an unrelated M*(M-1) variable coefficient),
           if region 1 has both a looser path i <= j + M, j <= n + M (sum 2*M)
           and a tighter path i <= k, k <= n (sum 0), exact closure replaces the
           oversized edge so i <= max(n, m) is still generated. *)
        let brs_tight = [
          [], numeric_formula
            ("i ≤ j + " ^ ms ^ " ∧ j ≤ n + " ^ ms ^ " ∧ i ≤ k ∧ k ≤ n" ^
             " ∧ l1 + 1/" ^ ms ^ " l2 ≤ k0 ∧ k0 ≤ 1/" ^ ms1 ^ " l2");
          [], numeric_formula "i ≤ m";
        ] in
        let preserve_tight = vars_of_list [i; j; k; n; m; l1; l2] in
        let _, _, ans_tight, _ = disjelim q ~target_vs:(VarSet.singleton i)
            ~preserve:preserve_tight ~bvs:VarSet.empty ~param_bvs:VarSet.empty
            ~guess:false ~initstep:false brs_tight in
        assert_bool "tighter path i <= n survives alongside oversized i <= n + 2*M"
          (implies_cnj (satisfiable_exn ans_tight) (numeric_formula "i ≤ max(n, m)")));
    ]);
  "#325: transitive_cl guards overflow past max_int and preserves min_int sign" >::: (
    let ms = string_of_int max_int in
    let ms1 = string_of_int (max_int - 1) in
    let v s = VNam (Int_sort, s) in
    let i = v "i" and j = v "j" and k = v "k" in
    let vi = Lin (1, 1, i) and vj = Lin (1, 1, j) and vk = Lin (1, 1, k) in
    let assert_equiv label a b =
      assert_bool (label ^ ": closure implies input")
        (implies_cnj (satisfiable_exn b) a);
      assert_bool (label ^ ": input implies closure")
        (implies_cnj (satisfiable_exn a) b) in
    [
      "summed inequality offsets past max_int skip unrepresentable edge" >:: (fun () ->
        let neg_sum = numeric_formula ("i ≤ j + " ^ ms ^ " ∧ j ≤ k + " ^ ms) in
        let out_neg = transitive_cl q neg_sum in
        assert_equiv "negative sum past -max_int" neg_sum out_neg;
        let pos_sum = numeric_formula ("i + " ^ ms ^ " ≤ j ∧ j + " ^ ms ^ " ≤ k") in
        let out_pos = transitive_cl q pos_sum in
        assert_equiv "positive sum past max_int" pos_sum out_pos);
      "summed equality offsets past max_int skip unrepresentable edge" >:: (fun () ->
        let eq_sum = numeric_formula ("i = j + " ^ ms ^ " ∧ j = k + " ^ ms) in
        let out = transitive_cl q eq_sum in
        assert_equiv "equality sum past max_int" eq_sum out);
      "fractional denominator overflow skips unrepresentable edge" >:: (fun () ->
        let frac = numeric_formula ("i ≤ j + 1/" ^ ms ^ " ∧ j ≤ k + 1/" ^ ms1) in
        let out = transitive_cl q frac in
        assert_equiv "fractional denominator overflow" frac out);
      "direct min_int inequality offset keeps its sign" >:: (fun () ->
        let left_min = [Leq (Add [vi; Cst (min_int, 1)], vj, dummy_loc)] in
        let out_left = transitive_cl q left_min in
        assert_equiv "i + min_int <= j" left_min out_left;
        assert_bool "i = 0, j = 0 satisfies i + min_int <= j"
          (is_right (satisfiable (out_left @ numeric_formula "i = 0 ∧ j = 0")));
        assert_bool "i + min_int <= j does not flip to imply i <= j"
          (not (implies_cnj (satisfiable_exn out_left) (numeric_formula "i ≤ j")));
        let right_min = [Leq (vi, Add [vj; Cst (min_int, 1)], dummy_loc)] in
        let out_right = transitive_cl q right_min in
        assert_equiv "i <= j + min_int" right_min out_right;
        assert_bool "i = 0, j = 0 is rejected by i <= j + min_int"
          (not (is_right (satisfiable (out_right @ numeric_formula "i = 0 ∧ j = 0"))));
        assert_bool "i = min_int, j = 0 satisfies i <= j + min_int"
          (is_right (satisfiable (out_right @ [
               Eq (vi, Cst (min_int, 1), dummy_loc);
               Eq (vj, Cst (0, 1), dummy_loc)]))));
      "derived min_int offset from max_int + 1 keeps its sign" >:: (fun () ->
        let chain_neg = numeric_formula ("i ≤ j + " ^ ms ^ " ∧ j ≤ k + 1") in
        let out_neg = transitive_cl q chain_neg in
        assert_equiv "i <= j + max_int and j <= k + 1" chain_neg out_neg;
        let expected_neg = [Leq (Add [vi; Cst (min_int, 1)], vk, dummy_loc)] in
        let direct_ik = List.filter (fun a ->
            VarSet.equal (fvs_atom a) (vars_of_list [i; k])) out_neg in
        assert_bool "derived direct i/k edge exists" (direct_ik <> []);
        assert_equiv "derived direct i/k edge has min_int on left" expected_neg direct_ik;
        assert_bool "i = j = k = 0 satisfies closure"
          (is_right (satisfiable (out_neg @ numeric_formula "i = 0 ∧ j = 0 ∧ k = 0")));
        assert_bool "closure does not flip to imply i <= k"
          (not (implies_cnj (satisfiable_exn out_neg) (numeric_formula "i ≤ k")));
        let chain_pos = numeric_formula ("i + " ^ ms ^ " ≤ j ∧ j + 1 ≤ k") in
        let out_pos = transitive_cl q chain_pos in
        assert_equiv "i + max_int <= j and j + 1 <= k" chain_pos out_pos;
        let expected_pos = [Leq (vi, Add [vk; Cst (min_int, 1)], dummy_loc)] in
        let direct_pos = List.filter (fun a ->
            VarSet.equal (fvs_atom a) (vars_of_list [i; k])) out_pos in
        assert_bool "derived positive direct i/k edge exists" (direct_pos <> []);
        assert_equiv "derived direct i/k edge has min_int on right" expected_pos direct_pos);
      "min_int equality offset preserves both variable orderings" >:: (fun () ->
        let eq_ij = [Eq (Add [vi; Cst (min_int, 1)], vj, dummy_loc)] in
        assert_equiv "i + min_int = j" eq_ij (transitive_cl q eq_ij);
        let eq_ji = [Eq (Add [vj; Cst (min_int, 1)], vi, dummy_loc)] in
        assert_equiv "j + min_int = i" eq_ji (transitive_cl q eq_ji);
        let chain_eq = numeric_formula ("i = j + " ^ ms ^ " ∧ j = k + 1") in
        let out_eq = transitive_cl q chain_eq in
        assert_equiv "i = j + max_int and j = k + 1" chain_eq out_eq;
        let direct_eq = List.filter (fun a ->
            VarSet.equal (fvs_atom a) (vars_of_list [i; k])) out_eq in
        assert_bool "derived direct i/k equality exists" (direct_eq <> []);
        assert_equiv "derived direct i/k equality has right sign"
          [Eq (Add [vi; Cst (min_int, 1)], vk, dummy_loc)] direct_eq);
      "fractional min_int/3 offset keeps its sign" >:: (fun () ->
        let frac_left = [Leq (Add [vi; Cst (min_int, 3)], vj, dummy_loc)] in
        assert_equiv "i + min_int/3 <= j" frac_left (transitive_cl q frac_left);
        let frac_right = [Leq (vi, Add [vj; Cst (min_int, 3)], dummy_loc)] in
        assert_equiv "i <= j + min_int/3" frac_right (transitive_cl q frac_right));
      "disjelim preserves fractional min_int/3 offset across opposite sign guards" >:: (fun () ->
        let rx = VNam (Num_sort, "x") and ry = VNam (Num_sort, "y") in
        let vx = Lin (1, 1, rx) and vy = Lin (1, 1, ry) in
        let shared = [Leq (vx, Add [vy; Cst (min_int, 3)], dummy_loc)] in
        let zero = Cst (0, 1) in
        let brs = [
          [], Leq (zero, vx, dummy_loc) :: shared;
          [], Leq (vx, zero, dummy_loc) :: shared;
        ] in
        let _, _, ans, _ = disjelim q ~target_vs:(VarSet.singleton rx)
            ~preserve:(vars_of_list [rx; ry])
            ~bvs:VarSet.empty ~param_bvs:VarSet.empty
            ~guess:false ~initstep:false brs in
        assert_equiv "x <= y + min_int/3 across opposite sign guards" shared ans);
      "input constraints with oversized two-sided net offsets are preserved" >:: (fun () ->
        let wide_ineq = [
          Leq (Add [vi; Cst (max_int, 1)], Add [vj; Cst (-max_int, 1)], dummy_loc);
          Leq (vj, Add [vk; Cst (max_int, 1)], dummy_loc);
        ] in
        let out_ineq = transitive_cl q wide_ineq in
        assert_equiv "two-sided wide inequality plus cancelling step" wide_ineq out_ineq;
        let direct_ik = List.filter (fun a ->
            VarSet.equal (fvs_atom a) (vars_of_list [i; k])) out_ineq in
        assert_bool "cancelling step still derives representable i + max_int <= k"
          (direct_ik <> [] &&
           implies_cnj (satisfiable_exn direct_ik)
             (numeric_formula ("i + " ^ ms ^ " ≤ k")));
        let wide_eq = [
          Eq (Add [vi; Cst (max_int, 1)], Add [vj; Cst (-max_int, 1)], dummy_loc);
          Eq (vj, Add [vk; Cst (max_int, 1)], dummy_loc);
        ] in
        let out_eq = transitive_cl q wide_eq in
        assert_equiv "two-sided wide equality plus cancelling step" wide_eq out_eq;
        let direct_eq = List.filter (fun a ->
            VarSet.equal (fvs_atom a) (vars_of_list [i; k])) out_eq in
        assert_bool "cancelling step still derives representable i + max_int = k"
          (direct_eq <> [] &&
           implies_cnj (satisfiable_exn direct_eq)
             (numeric_formula ("i + " ^ ms ^ " = k"))));
    ]);
  "#326: ineq_transitive_cl keeps tighter offset regardless of path or edge order" >::: (
    let ms = string_of_int max_int in
    let v s = VNam (Int_sort, s) in
    let i = v "i" and j = v "j" and k = v "k" and m = v "m" and n = v "n" in
    let vi = Lin (1, 1, i) and vj = Lin (1, 1, j) and vn = Lin (1, 1, n) in
    [
      "TermSideTable disjelim keeps tighter path over oversized loose path" >:: (fun () ->
        (* Every variable coefficient fits in int, so disjelim_aux uses
           TermSideTable (ineq_transitive_cl). Checking both j-loose and
           k-loose guarantees one hits the loose intermediate node first
           under any hash order. *)
        let preserve = vars_of_list [i; j; k; n; m] in
        let check label br1 =
          let brs = [[], numeric_formula br1; [], numeric_formula "i ≤ m"] in
          let _, _, ans, _ = disjelim q ~target_vs:(VarSet.singleton i)
              ~preserve ~bvs:VarSet.empty ~param_bvs:VarSet.empty
              ~guess:false ~initstep:false brs in
          assert_bool (label ^ ": tighter path i <= n survives alongside oversized i <= n + 2*M")
            (implies_cnj (satisfiable_exn ans) (numeric_formula "i ≤ max(n, m)")) in
        check "j-loose max_int"
          ("i ≤ j + " ^ ms ^ " ∧ j ≤ n + " ^ ms ^ " ∧ i ≤ k ∧ k ≤ n");
        check "k-loose max_int"
          ("i ≤ k + " ^ ms ^ " ∧ k ≤ n + " ^ ms ^ " ∧ i ≤ j ∧ j ≤ n");
        check "j-loose small"
          "i ≤ j + 10 ∧ j ≤ n + 10 ∧ i ≤ k ∧ k ≤ n";
        check "k-loose small"
          "i ≤ k + 10 ∧ k ≤ n + 10 ∧ i ≤ j ∧ j ≤ n");
      "#606: ExactSideTable disjelim keeps a representable bound below a wide offset" >:: (fun () ->
        let ms1 = string_of_int (max_int - 1) in
        let l1 = v "l1" and l2 = v "l2" in
        (* Eliminating k0 gives l2 a coefficient with denominator M*(M-1),
           so disjelim uses ExactSideTable. The i-to-n offset 2*M hides the
           weaker path through k unless the fold supplies a representable offset. *)
        let brs = [
          [], numeric_formula
            ("i + " ^ ms ^ " ≤ j ∧ j + " ^ ms ^ " ≤ n ∧ i ≤ k ∧ k ≤ n" ^
             " ∧ l1 + 1/" ^ ms ^ " l2 ≤ k0 ∧ k0 ≤ 1/" ^ ms1 ^ " l2");
          [], numeric_formula "i ≤ m";
        ] in
        let preserve = vars_of_list [i; j; k; m; n; l1; l2] in
        let _, _, ans, _ = disjelim q ~target_vs:(VarSet.singleton i)
            ~preserve ~bvs:VarSet.empty ~param_bvs:VarSet.empty
            ~guess:false ~initstep:false brs in
        assert_bool "i <= max(n, m) survives the unrepresentable i + 2*M <= n"
          (implies_cnj (satisfiable_exn ans) (numeric_formula "i ≤ max(n, m)")));
      "#606: ExactSideTable fold clamps unrepresentable offsets and keeps normalized ones" >:: (fun () ->
        let cmp_v = make_cmp q in
        let m_num = !/max_int in
        let two_m = Num.mult_num !/2 m_num in
        let expected_var_part coeff =
          norm_w ~cmp_v
            ([Coord.of_var i, !/coeff; Coord.of_var n, !/(-coeff)], !/0, dummy_loc) in
        let find_entry tbl expected_vars =
          ExactSideTable.fold (fun key (cst, lc) acc ->
              let vars, _, _ = ExactSideTable.unsplit ~cmp_v (key, cst, lc) in
              if equal_w ~cmp_v (vars, !/0, dummy_loc) expected_vars
              then Some (key, cst) else acc)
            tbl None in
        let _, wide_ineqs, _, _ = split_flatten ~cmp_v
            (numeric_formula ("i + " ^ ms ^ " ≤ j ∧ j + " ^ ms ^ " ≤ n")) in
        let tbl = ExactSideTable.build ~cmp_v wide_ineqs in
        let key, folded_cst =
          match find_entry tbl (expected_var_part 1) with
          | Some entry -> entry
          | None -> assert_failure "expected i - n entry in ExactSideTable" in
        assert_bool
          ("fold must offer max_int for i + 2*max_int <= n, got " ^ Num.string_of_num folded_cst)
          (Num.eq_num m_num folded_cst);
        (match ExactSideTable.find_opt tbl key with
         | Some (exact_cst, _) ->
           assert_bool
             ("find_opt must return 2*max_int, got " ^ Num.string_of_num exact_cst)
             (Num.eq_num two_m exact_cst)
         | None -> assert_failure "ExactSideTable.find_opt missed key returned by fold");
        let _, scaled_ineqs, _, _ = split_flatten ~cmp_v
            (numeric_formula ("2 i + " ^ ms ^ " ≤ 2 j ∧ 2 j + " ^ ms ^ " ≤ 2 n")) in
        let scaled_tbl = ExactSideTable.build ~cmp_v scaled_ineqs in
        let _, scaled_cst =
          match find_entry scaled_tbl (expected_var_part 2) with
          | Some entry -> entry
          | None -> assert_failure "expected 2i - 2n entry in ExactSideTable" in
        assert_bool
          ("fold must keep exact 2*max_int when normalized row fits in int, got "
           ^ Num.string_of_num scaled_cst)
          (Num.eq_num two_m scaled_cst));
      "#1110: of_closed keeps the tighter offset and adds no row" >:: (fun () ->
        let cmp_v = make_cmp q in
        let rows s = let _, ineqn, _, _ = split_flatten ~cmp_v (numeric_formula s) in ineqn in
        let check msg (module T : SideTable) =
          let listed s = List.sort compare (T.fold (fun key (cst, lc) acc ->
              let vars, cst, _ = T.unsplit ~cmp_v (key, cst, lc) in
              Format.asprintf "%a" pr_w (vars, cst, dummy_loc) :: acc)
              (T.of_closed ~cmp_v (rows s)) []) in
          let expected s = List.sort compare (List.map (fun (vars, cst, _) ->
              Format.asprintf "%a" pr_w (vars, cst, dummy_loc)) (rows s)) in
          let same got want =
            assert_equal ~msg ~printer:(String.concat "; ") (expected want) (listed got) in
          same "i + 1 ≤ n ∧ i + 2 ≤ n" "i + 2 ≤ n";
          same "i + 2 ≤ n ∧ i + 1 ≤ n" "i + 2 ≤ n";
          same "i ≤ j ∧ j ≤ n" "i ≤ j ∧ j ≤ n" in
        check "TermSideTable" (module TermSideTable);
        check "ExactSideTable" (module ExactSideTable));
      "transitive_cl keeps tighter direct and transitive inequality edges" >:: (fun () ->
        let check_direct label atoms =
          let out = transitive_cl q atoms in
          assert_bool (label ^ ": tighter direct edge i <= n survives")
            (implies_cnj (satisfiable_exn out) (numeric_formula "i ≤ n"));
          assert_bool (label ^ ": input implies closure")
            (implies_cnj (satisfiable_exn atoms) out) in
        check_direct "tight then loose" (numeric_formula "i ≤ n ∧ i ≤ n + 10");
        check_direct "loose then tight" (numeric_formula "i ≤ n + 10 ∧ i ≤ n");
        let check_path label s =
          let atoms = numeric_formula s in
          let out = transitive_cl q atoms in
          let direct_in = List.filter (fun a ->
              VarSet.equal (fvs_atom a) (vars_of_list [i; n])) out in
          assert_bool (label ^ ": derived direct i <= n edge exists")
            (direct_in <> [] &&
             implies_cnj (satisfiable_exn direct_in) (numeric_formula "i ≤ n"));
          assert_bool (label ^ ": input implies closure")
            (implies_cnj (satisfiable_exn atoms) out) in
        check_path "j-loose max_int"
          ("i ≤ j + " ^ ms ^ " ∧ j ≤ n + " ^ ms ^ " ∧ i ≤ k ∧ k ≤ n");
        check_path "k-loose max_int"
          ("i ≤ k + " ^ ms ^ " ∧ k ≤ n + " ^ ms ^ " ∧ i ≤ j ∧ j ≤ n");
        check_path "j-loose small"
          "i ≤ j + 10 ∧ j ≤ n + 10 ∧ i ≤ k ∧ k ≤ n";
        check_path "k-loose small"
          "i ≤ k + 10 ∧ k ≤ n + 10 ∧ i ≤ j ∧ j ≤ n");
      "affine displacement preserves embedded constant difference" >:: (fun () ->
        (* An unnormalized Add with a non-trailing constant leaves the constant
           inside the node key; affine displacement must keep its sign instead
           of dropping it to 0. *)
        let shifted = Add [vi; Cst (1, 1); vj] in
        let plain = Add [vi; vj] in
        let atoms = [Leq (shifted, vn, dummy_loc); Leq (plain, vn, dummy_loc)] in
        let out = transitive_cl q atoms in
        assert_bool "i = 0, j = 0, n = 1 satisfies closure"
          (is_right (satisfiable (out @ numeric_formula "i = 0 ∧ j = 0 ∧ n = 1")));
        assert_bool "input implies closure"
          (implies_cnj (satisfiable_exn atoms) out));
      "unrepresentable tighter path preserves representable lower bound and exact closure" >:: (fun () ->
        let ms1 = string_of_int (max_int - 1) in
        let l = v "l" and l1 = v "l1" in
        (* i + M <= j and j + M <= n derive unrepresentable i + 2*M <= n.
           Exact closure keeps +2*M so cancellation n <= l + M yields i + M <= l,
           while output and TermSideTable.fold clamp > max_int to max_int so
           every downstream node (like l1 after n <= l1) keeps a representable
           bound independent of pivot order. *)
        let check_tcl label s target expected =
          let atoms = numeric_formula s in
          let out = transitive_cl q atoms in
          let direct = List.filter (fun a ->
              VarSet.equal (fvs_atom a) (vars_of_list [i; target])) out in
          assert_bool (label ^ ": direct edge implies " ^ expected)
            (direct <> [] &&
             implies_cnj (satisfiable_exn direct) (numeric_formula expected));
          assert_bool (label ^ ": input implies closure")
            (implies_cnj (satisfiable_exn atoms) out) in
        check_tcl "direct i <= n"
          ("i + " ^ ms ^ " ≤ j ∧ j + " ^ ms ^ " ≤ n ∧ i ≤ n ∧ n ≤ l + " ^ ms)
          n "i ≤ n";
        check_tcl "exact cancellation to l"
          ("i + " ^ ms ^ " ≤ j ∧ j + " ^ ms ^ " ≤ n ∧ i ≤ n ∧ n ≤ l + " ^ ms)
          l ("i + " ^ ms ^ " ≤ l");
        (* Multi-hop downstream propagation in both j/k orientations. *)
        check_tcl "downstream j-tighter"
          ("i + " ^ ms ^ " ≤ j ∧ j + " ^ ms ^ " ≤ n ∧ i ≤ k ∧ k ≤ n ∧ n ≤ l1")
          l1 "i ≤ l1";
        check_tcl "downstream k-tighter"
          ("i + " ^ ms ^ " ≤ k ∧ k + " ^ ms ^ " ≤ n ∧ i ≤ j ∧ j ≤ n ∧ n ≤ l1")
          l1 "i ≤ l1";
        (* Two-sided wide prefix followed by k <= n (Codex inline counterexample). *)
        let wide_prefix = [
          Leq (Add [vi; Cst (max_int, 1)], Add [Lin (1, 1, k); Cst (-max_int, 1)], dummy_loc);
          Leq (vi, Lin (1, 1, k), dummy_loc);
          Leq (Lin (1, 1, k), vn, dummy_loc);
        ] in
        let out_wide = transitive_cl q wide_prefix in
        let direct_wide = List.filter (fun a ->
            VarSet.equal (fvs_atom a) (vars_of_list [i; n])) out_wide in
        assert_bool "wide prefix propagates representable i <= n"
          (direct_wide <> [] &&
           implies_cnj (satisfiable_exn direct_wide) (numeric_formula "i ≤ n"));
        assert_bool "wide prefix input implies closure"
          (implies_cnj (satisfiable_exn wide_prefix) out_wide);
        (* Fractional denominator overflow preserves representable fractional bounds:
           1/2 + 1/M approximates from below >= 1/2, and -1/2 + 1/M >= -1/2
           (both over Int and Num/rational variables). *)
        check_tcl "fractional positive overflow"
          ("i + 1/" ^ ms ^ " ≤ j ∧ j + 1/" ^ ms1 ^ " ≤ n")
          n "i ≤ n";
        check_tcl "fractional 1/2 + 1/M preserves 1/2 bound"
          ("i + 1/2 ≤ n ∧ i + 1/2 ≤ j ∧ j + 1/" ^ ms ^ " ≤ n")
          n "i + 1/2 ≤ n";
        check_tcl "fractional 10 + 1/2 + 1/M (f > 0, p_u > 0)"
          ("i + 21/2 ≤ j ∧ j + 1/" ^ ms ^ " ≤ n")
          n "i + 21/2 ≤ n";
        check_tcl "fractional -1/2 + 1/M (f = -1, p_u = 0)"
          ("i ≤ n + 1/2 ∧ i ≤ j + 1/2 ∧ j + 1/" ^ ms ^ " ≤ n")
          n "i ≤ n + 1/2";
        check_tcl "fractional -10 + 1/2 + 1/M (f < -1, p_u < 0)"
          ("i ≤ j + 19/2 ∧ j + 1/" ^ ms ^ " ≤ n")
          n "i ≤ n + 19/2";
        check_tcl "fractional near min_int (f = min_int)"
          ("i + " ^ string_of_int min_int ^ " ≤ j ∧ j + 1/" ^ ms ^ " ≤ n")
          n ("i + " ^ string_of_int min_int ^ " ≤ n");
        (* Rational (Num_sort) variables: 1/2 + 1/M stays <= 1/2 + 1/M and >= 1/2. *)
        let x = VNam (Num_sort, "x") and y = VNam (Num_sort, "y")
        and z = VNam (Num_sort, "z") and w = VNam (Num_sort, "w") in
        let rat_atoms = numeric_formula
            ("x + 1/2 ≤ z ∧ x + 1/2 ≤ y ∧ y + 1/" ^ ms ^ " ≤ z") in
        let rat_out = transitive_cl q rat_atoms in
        let rat_direct = List.filter (fun a ->
            VarSet.equal (fvs_atom a) (vars_of_list [x; z])) rat_out in
        assert_bool "rational 1/2 + 1/M direct edge implies x + 1/2 <= z"
          (rat_direct <> [] &&
           implies_cnj (satisfiable_exn rat_direct) (numeric_formula "x + 1/2 ≤ z"));
        assert_bool "rational 1/2 + 1/M input implies closure"
          (implies_cnj (satisfiable_exn rat_atoms) rat_out);
        let rat_brs = [
          [], numeric_formula ("x + 1/2 ≤ z ∧ x + 1/2 ≤ y ∧ y + 1/" ^ ms ^ " ≤ z");
          [], numeric_formula "x ≤ w";
        ] in
        let _, _, rat_ans, _ = disjelim q ~target_vs:(VarSet.singleton x)
            ~preserve:(vars_of_list [x; y; z; w])
            ~bvs:VarSet.empty ~param_bvs:VarSet.empty
            ~guess:false ~initstep:false rat_brs in
        assert_bool "disjelim preserves fractional bound x <= max(z - 1/2, w)"
          (implies_cnj (satisfiable_exn rat_ans)
             (numeric_formula "x ≤ max(z + -1/2, w)"));
        (* Multi-hop downstream disjelim in both j/k orientations. *)
        let preserve_hop = vars_of_list [i; j; k; n; m; l1] in
        let check_disj_hop label br1 goal =
          let brs = [[], numeric_formula br1; [], numeric_formula "i ≤ m"] in
          let _, _, ans, _ = disjelim q ~target_vs:(VarSet.singleton i)
              ~preserve:preserve_hop ~bvs:VarSet.empty ~param_bvs:VarSet.empty
              ~guess:false ~initstep:false brs in
          assert_bool (label ^ ": yields " ^ goal)
            (implies_cnj (satisfiable_exn ans) (numeric_formula goal)) in
        check_disj_hop "disjelim j-tighter downstream"
          ("i + " ^ ms ^ " ≤ j ∧ j + " ^ ms ^ " ≤ n ∧ i ≤ k ∧ k ≤ n ∧ n ≤ l1")
          "i ≤ max(l1, m)";
        check_disj_hop "disjelim k-tighter downstream"
          ("i + " ^ ms ^ " ≤ k ∧ k + " ^ ms ^ " ≤ n ∧ i ≤ j ∧ j ≤ n ∧ n ≤ l1")
          "i ≤ max(l1, m)";
        (* Already-representable norm_by_gcd edge 2*i + 2*M <= 2*n keeps i + M <= n. *)
        let preserve_gcd = vars_of_list [i; j; n; m] in
        let brs_gcd = [
          [], numeric_formula ("2 i + " ^ ms ^ " ≤ 2 j ∧ 2 j + " ^ ms ^ " ≤ 2 n");
          [], numeric_formula "i ≤ m";
        ] in
        let _, _, ans_gcd, _ = disjelim q ~target_vs:(VarSet.singleton i)
            ~preserve:preserve_gcd ~bvs:VarSet.empty ~param_bvs:VarSet.empty
            ~guess:false ~initstep:false brs_gcd in
        assert_bool "norm_by_gcd edge 2*i + 2*M <= 2*n is not weakened"
          (implies_cnj (satisfiable_exn ans_gcd)
             (numeric_formula ("i ≤ max(n + -" ^ ms ^ ", m)")));
        (* Gated-FW order counterexample in both l1/l2 orientations. *)
        check_tcl "gated-FW order l1/l2"
          ("i ≤ l1 ∧ i + " ^ ms ^ " ≤ l2 ∧ l2 ≤ l1 ∧ l1 + " ^ ms ^ " ≤ n")
          n ("i + " ^ ms ^ " ≤ n");
        check_tcl "gated-FW order l2/l1"
          ("i ≤ l2 ∧ i + " ^ ms ^ " ≤ l1 ∧ l1 ≤ l2 ∧ l2 + " ^ ms ^ " ≤ n")
          n ("i + " ^ ms ^ " ≤ n"));
    ]);
  "a pair of reflections exposes the positive definite form to synthesis" >:: (fun () ->
    let params = List.map (fun n -> VNam (Int_sort,n)) ["i";"j";"k"] in
    let field terms = List.map (fun s -> match numeric_formula ("n="^s) with
        | [Eq (_,term,_)] -> term | _ -> assert false) terms in
    let fields = List.map field [["i";"-j";"65/64 k"];
                                 ["7/9 i + 8/9 j";"4/9 i + -7/9 j";"33/32 k"]] in
    let guard = numeric_formula "i≤1+k" in
    let demands = List.map numeric_formula ["i=2 ∧ j=0 ∧ k=1";"j=0 ∧ 1≤k ∧ -k≤i ∧ i≤k"] in
    match Cycles.folded_caller_guard ~params ~guard ~fields ~demands dummy_loc with
    | None -> assert_failure "the product rotates the measured plane"
    | Some domain ->
      assert_bool "the inferred type closes under each original reflection"
        (Cycles.replay_cycle ~params ~guard ~fields domain dummy_loc);
      (match Cycles.cycle_fold_opening ~params ~guard ~fields domain dummy_loc with
       | Some (_ :: _) -> ()
       | _ -> assert_failure "planar fold should export its tight-opening definitions"));
  "quadratic fold exports its own witnesses and callers validate with settled signs (#44)" >:: (fun () ->
    let v n = VNam (Int_sort, n) in
    let params, guard, fields = quadratic_cycle () in
    let demands = [numeric_formula "i=1024 ∧ j=1048576"] in
    match Cycles.folded_caller_guard ~params ~guard ~fields ~demands dummy_loc with
    | None -> assert_failure "expected a ten-fold quadratic domain"
    | Some domain ->
      let hidden = VarSet.diff (fvs_formula domain) (vars_of_list params) in
      assert_equal ~printer:string_of_int 10 (VarSet.cardinal hidden);
      (match Cycles.cycle_fold_opening ~params ~guard ~fields domain dummy_loc with
       | Some defs -> assert_equal ~printer:string_of_int 10 (List.length defs)
       | None -> assert_failure "quadratic fold should export all ten witnesses");
      (* Extra constraints break the exact fold lift. *)
      let extra = numeric_formula "0≤i" @ domain in
      assert_equal None (Cycles.cycle_fold_opening ~params ~guard ~fields extra dummy_loc);
      let check_caller premise_s max_lps =
        let lps = ref 0 in
        match instance_opening ~lp_count:lps ~premise:(numeric_formula premise_s)
                ~hidden domain dummy_loc with
        | None -> assert_failure ("caller rejected: " ^ premise_s)
        | Some defs ->
          assert_equal ~printer:string_of_int 10 (List.length defs);
          assert_bool (Printf.sprintf "%s used %d LPs (expected <= %d)" premise_s !lps max_lps)
            (!lps <= max_lps) in
      (* Point, ray and four-cell strip all settle their early signs past the old 6-abs cap. *)
      check_caller "i=1024 ∧ j=1048576" 4;
      check_caller "i=1024 ∧ 1048576≤j" 4;
      check_caller "i≤4 ∧ 16≤j" 20;
      (* All ten signs unsettled exceeds the cell cap cleanly. *)
      assert_equal None (instance_opening ~premise:(numeric_formula "0≤i ∧ i≤1024 ∧ 1048576≤j")
                           ~hidden domain dummy_loc);
      (* A premise where ∃m holds via m=1 but the tight opening m=|i| fails at i=0 is refused. *)
      let invalid = numeric_formula "i≤m ∧ -i≤m ∧ 1≤m" in
      assert_equal None (instance_opening ~premise:(numeric_formula "-1≤i ∧ i≤1")
                           ~hidden:(VarSet.singleton (v "m")) invalid dummy_loc);
      (* A ray touching zero settles every sign in one cell instead of splitting 2^k cells. *)
      let chain = numeric_formula
          "i≤m ∧ -i≤m ∧ 2 m + -n≤0 ∧ -2 m + -n≤0 ∧ 3 n + -k≤0 ∧ -3 n + -k≤0 ∧ 4 k + -l≤0 ∧ -4 k + -l≤0 ∧ l≤24 i" in
      let chain_lps = ref 0 in
      match instance_opening ~lp_count:chain_lps ~premise:(numeric_formula "0≤i")
              ~hidden:(vars_of_list [v "m"; v "n"; v "k"; v "l"]) chain dummy_loc with
      | None -> assert_failure "settled ray opening should validate"
      | Some defs ->
        assert_equal ~printer:string_of_int 4 (List.length defs);
        assert_bool (Printf.sprintf "settled ray used %d LPs (expected <= 6)" !chain_lps)
          (!chain_lps <= 6));
  "#1110: an alias contract that misses a visible row is refused before the projection" >:: (fun () ->
    let params, guard, fields = quadratic_cycle () in
    match Cycles.folded_caller_guard ~params ~guard ~fields
            ~demands:[numeric_formula "i=1024 ∧ j=1048576"] dummy_loc with
    | None -> assert_failure "expected a ten-fold quadratic domain"
    | Some domain ->
      let hidden = VarSet.elements (fvs_formula domain) in
      (* Fresh variables keep the order of the pivots, whatever ran before. *)
      let written = List.map (fun v -> v, Terms.freshen_var v) hidden in
      let i = List.hd params in
      let lone, others = List.partition (fun a ->
          VarSet.equal (fvs_formula [a]) (VarSet.singleton i)) domain in
      assert_equal ~msg:"rows on i alone" ~printer:string_of_int 1 (List.length lone);
      let opening = List.map (fun v ->
          Eq (Lin (1, 1, v), Lin (1, 1, List.assoc v written), dummy_loc)) params @ domain in
      (* The projection of the ten private indices takes minutes, so a run past
         the bound is stopped. *)
      let covers ~bound row =
        let work = ref 0 in
        let pivot n =
          work := !work + n;
          if !work > bound then
            assert_failure (Printf.sprintf "%s took more than %d pivot rows" row bound) in
        let premise = List.map (hvsubst_atom (varmap_of_assoc written))
            (numeric_formula row @ others) in
        NumLinear.cycle_alias ~pivot ~budget:!GuardBudget.abd_timeout_count
          ~premise ~hidden:(vars_of_list hidden) opening dummy_loc in
      List.iter (fun row ->
          assert_bool (row ^ " admits an index above 1024") (not (covers ~bound:50_000 row)))
        ["i≤1025"; "-1025≤i"]);
  "the quadratic cycle's guard 0≤j seeds no caller cone (#435)" >:: (fun () ->
    (* Every cone seed needs a guard row bounding one coordinate by another.
       The lone row -j≤0 bounds j by no coordinate, so [cycle_caller] must
       return [None] here and leave [folded_quadratic_cycle] to [cycle_folded]. *)
    let params, guard, fields = quadratic_cycle () in
    let demands = List.map numeric_formula
        ["i=1024 ∧ j=1048576"; "i=1024 ∧ 1048576≤j"; "i≤4 ∧ 16≤j"] in
    assert_bool "the caller cone has no seed"
      (Cycles.caller_cycle_guard ~params ~guard ~fields ~demands dummy_loc = None));
  "fold recognition stays in rationals when an isolated bound exceeds max_int" >:: (fun () ->
    let v n = VNam (Int_sort, n) and c = string_of_int max_int in
    let domain = numeric_formula
        ("2 i≤1/" ^ c ^ " m ∧ -2 i≤1/" ^ c ^ " m ∧ j≤n ∧ -j≤n") in
    assert_bool "non-fold scheme with oversized isolated bound returns false"
      (not (Cycles.is_folded_domain ~params:[v "i"; v "j"] domain dummy_loc)));
  "planar fold callers bound rational LPs on inferred_folded_cycle shapes (#44)" >:: (fun () ->
    let v n = VNam (Int_sort, n) in
    let params = [v "i"; v "j"; v "k"] in
    let field terms = List.map (fun s -> match numeric_formula ("n=" ^ s) with
        | [Eq (_, term, _)] -> term | _ -> assert false) terms in
    let fields = [field ["7/9 i + -8/9 j"; "4/9 i + 7/9 j"; "65/64 k"]] in
    let guard = numeric_formula "i≤1+k" in
    let demands = List.map numeric_formula
        ["i=2 ∧ j=0 ∧ k=1"; "-1≤i ∧ i≤1 ∧ -1≤j ∧ j≤1 ∧ k=1"; "1≤k ∧ -k≤i ∧ i≤k ∧ j=0"] in
    match Cycles.folded_caller_guard ~params ~guard ~fields ~demands dummy_loc with
    | None -> assert_failure "expected a planar folded domain"
    | Some domain ->
      let hidden = VarSet.diff (fvs_formula domain) (vars_of_list params) in
      let check_lps label premise_s eq_s max_lps =
        let lps = ref 0 in
        let opening = numeric_formula eq_s @ domain in
        match instance_opening ~lp_count:lps ~premise:(numeric_formula premise_s)
                ~hidden:(VarSet.union hidden (vars_of_list params)) opening dummy_loc with
        | None -> assert_failure (label ^ " rejected")
        | Some _ ->
          assert_bool (Printf.sprintf "%s used %d LPs (expected <= %d)" label !lps max_lps)
            (!lps <= max_lps) in
      check_lps "root" "0=0" "i=2 ∧ j=0 ∧ k=1" 2;
      check_lps "ray" "1≤n ∧ -n≤m ∧ m≤n" "i=m ∧ j=0 ∧ k=n" 12;
      check_lps "box" "-1≤m ∧ m≤1 ∧ -1≤n ∧ n≤1" "i=m ∧ j=n ∧ k=1" 220);
  "#1107: satisfiability past the source coefficient range is decided or possible" >:: (fun () ->
    (* The rational solver has no coefficient limit. The integer pass writes
       the solved state [n = 3 max_int j] as source atoms to eliminate [x],
       which does not fit, and an undecided conjunction counts as possible. *)
    let int name = VNam (Int_sort, name) in
    let j = int "j" and k = int "k" and n = int "n" and x = VNam (Num_sort, "x") in
    let atom t u = Eq (Lin (1, 1, t), u, dummy_loc) in
    let eqs = [atom n (Lin (max_int, 1, k)); atom k (Lin (3, 1, j))] in
    let state = satisfiable_exn (Leq (Cst (1, 1), Lin (1, 1, j), dummy_loc) :: eqs) in
    TestFixtures.assert_overflow (fun () -> formula_of_state state);
    assert_bool "decided" (implies_cnj state [Leq (Cst (max_int, 1), Lin (1, 1, n), dummy_loc)]);
    assert_bool "possible"
      (satisfiable_sorted (Leq (Lin (1, 1, x), Lin (1, 1, n), dummy_loc) :: eqs)));
  "an alias can project a private bound outside the source coefficient range" >:: (fun () ->
    let v n = VNam (Int_sort,n) in
    let hidden = vars_of_list [v "j";v "k";v "m";v "n"] in
    let opening = numeric_formula "j=65536 k ∧ k=65536 m ∧ m=65536 n ∧ n=65536 i ∧ l≤j" in
    let covers s = cycle_alias ~premise:(numeric_formula s) ~hidden opening dummy_loc in
    assert_bool "a nonnegative diagonal is covered" (covers "0≤i ∧ l=i");
    assert_bool "the same diagonal at a negative input is outside" (not (covers "i= -1 ∧ l=i")));
  "a strict contradiction can exceed the printable coefficient range" >:: (fun () ->
    let state = satisfiable_exn (numeric_formula
        "j=65536 k ∧ k=65536 m ∧ m=65536 n ∧ n=65536 i ∧ l≤j") in
    let entails s = implies_cnj state (numeric_formula s) in
    assert_bool "the original weak bound still holds" (entails "l≤j");
    assert_bool "the substituted weak bound also holds" (entails "l≤65536 k");
    assert_bool "the boundary remains attainable" (not (entails "l≤j + -1")));
  "private linear witnesses can change at a recursive field" >:: (fun () ->
    let i = VNam (Int_sort, "i") and j = VNam (Int_sort, "j") in
    let turn n = [Add [Lin (1,1,j);Cst (n,1)];Lin (1,1,i)] in
    let replay guard fields domain = Cycles.replay_cycle ~params:[i;j] ~guard:(numeric_formula guard)
        ~fields (numeric_formula domain) dummy_loc in
    let strip = "m=i + -j ∧ 0≤m ∧ m≤1" in
    assert_bool "the child can replace m by 1-m" (replay "j≤i" [turn 1] strip);
    assert_bool "a second field leaves the strip" (not (replay "j≤i" [turn 1;turn 2] strip));
    assert_bool "a recession direction violates the public guard" (not (replay "0≤i" [turn 1] strip));
    assert_bool "an empty opening cannot supply a recursive value"
      (not (replay "j≤i" [turn 1] (strip ^ " ∧ 2≤m"))));
  "a fixed key can retry an earlier integer choice" >:: (fun () ->
    let i = Lin (1,1,VNam (Int_sort,"i")) in
    let admission = numeric_formula "1≤i ∧ i≤2 ∧ i=2 j" in
    assert_equal (Some (Cst (2,1)))
      (constant_witness ~max_rows:100 ~integer:true i admission dummy_loc));
  "a point cover counts hidden extremum branches before projection" >:: (fun () ->
    let zero = Cst (0,1) in
    let var prefix i = Lin (1,1,VNam (Num_sort,prefix ^ string_of_int i)) in
    let formula = List.init 6 (fun i -> Subopti (var "x" i,var "y" i,dummy_loc)) in
    let points max_rows = bounded_integer_points ~max_rows ~max_points:2 zero [formula] dummy_loc in
    assert_equal [zero] (points 100);
    assert_raises (Projection_limit Rows) (fun () -> ignore (points 4)));
  "a point cover tells an unbounded projection from an exhausted point cap" >:: (fun () ->
    let x = Lin (1,1,VNam (Int_sort,"x")) in
    let points ~max_points phi =
      bounded_integer_points ~max_rows:100 ~max_points x [phi] dummy_loc in
    let at_least_0 = Leq (Cst (0,1),x,dummy_loc) in
    let at_most_5 = Leq (x,Cst (5,1),dummy_loc) in
    assert_equal ~printer:(fun ts -> String.concat ", " (List.map (Format.asprintf "%a" NumDefs.pr_term) ts))
      (List.init 6 (fun i -> Cst (i,1)))
      (List.sort compare (points ~max_points:6 [at_least_0; at_most_5]));
    assert_raises (Projection_limit Enumeration) (fun () ->
        ignore (points ~max_points:5 [at_least_0; at_most_5]));
    assert_raises (Projection_limit Unbounded) (fun () ->
        ignore (points ~max_points:32 [at_least_0])));
  "opposing affine arms can cover the whole line after substitution" >:: (fun () ->
    let residual phi = List.exists (function Subopti _ -> true | _ -> false)
        (formula_of_state (satisfiable_exn (numeric_formula phi))) in
    assert_bool "positive rescaling and a slack constant cover every index"
      (not (residual "j=i ∧ min(3 j + -1,-2 i)<=0"));
    assert_bool "opposite slopes with a gap still restrict the middle"
      (residual "min(3 i+1,1 + -2 i)<=0");
    assert_bool "different free directions can both be positive"
      (residual "min(3 i + j,-2 i)<=0"));
  "all typings allow new private witnesses at each tuple" >:: (fun () ->
    let v name = VNam (Int_sort,name) in
    let possible pre domains post =
      common_result_possible ~keys:(vars_of_list [v "j";v "k"])
        ~witnesses:(VarSet.singleton (v "m"))
        ~admissions:(List.map numeric_formula domains) ~post:(numeric_formula post) (numeric_formula pre) in
    assert_bool "choose m separately for each tuple" (possible "0=0" ["0=0"] "2 m=j+k");
    assert_bool "a fractional key refutes one" (not (possible "l=1" ["0<=2 k ∧ 2 k<=1"] "2 k+l<=1"));
    let interval = "0<=k ∧ k<=i" in
    assert_bool "zero survives precisely at the closed boundary"
      (possible "0<=i ∧ i<=1" [interval] "k<=0");
    assert_bool "the positive gap can depend on the observation"
      (not (possible "0<=i ∧ i<=1" [interval;"i=0 ∧ k=2"] "k<=0"));
    assert_bool "empty admission imposes no package" (possible "i=0" [] "1<=0"));
  "a min/max residual needs a witness at every admitted parameter (#7)" >:: (fun () ->
    let v name = VNam (Int_sort,name) in
    let witnessed domain post =
      common_result_possible ~keys:(VarSet.singleton (v "n"))
        ~witnesses:(VarSet.singleton (v "k"))
        ~admissions:[numeric_formula domain] ~post:(numeric_formula post) [] in
    let need = "min(k,n)<=0 ∧ 1<=k" in
    assert_bool "k = 1 fails at n = 1" (not (witnessed "0=0" need));
    assert_bool "n <= 0 admits k = 1" (witnessed "n<=0" need);
    let post = "k=max(n + -1,1 + -n) ∧ 1<=k" in
    assert_bool "max (n-1, 1-n) is below one at n = 1" (not (witnessed "0<=n ∧ n<=2" post));
    assert_bool "the key two alone" (witnessed "n=2" post);
    assert_bool "a total maximum has a witness everywhere" (witnessed "0=0" "k=max(n,1) ∧ 1<=k"));
  "one key must exclude every band before the result is chosen (#38)" >:: (fun () ->
    (* The plain order: ∀inputs ∃x ∀y. post → y outside every band. *)
    let key = VarSet.singleton (VNam (Num_sort, "x")) in
    let excluded pre domain post bands =
      not (sorted_result_possible ~keys:key
             ~witnesses:(VarSet.singleton (VNam (Num_sort, "y")))
             ~admissions:[numeric_formula domain] ~post:[]
             ~alternatives:(List.map (fun b -> numeric_formula b @ numeric_formula post) bands)
             (numeric_formula pre)) in
    (* The order the admission used before: each band, and each result in
       it, could find its own key. *)
    let excluded_after pre domain post bands =
      List.for_all (fun band ->
          not (common_result_possible ~keys:key
                 ~witnesses:VarSet.empty ~admissions:[numeric_formula domain]
                 ~post:(numeric_formula post) (numeric_formula (pre ^ " ∧ " ^ band)))) bands in
    let width = "1<=x ∧ x<=n" and band = "min(y+1 + -x,x+1 + -y)<=0" in
    assert_bool "no open band of width two covers 1..3"
      (not (excluded "n=3" width band ["1<=y ∧ y<=n"]));
    assert_bool "a key after the result excludes 1..3"
      (excluded_after "n=3" width band ["1<=y ∧ y<=n"]);
    assert_bool "the key 3/2 excludes 1..2 in either order"
      (excluded "n=2" width band ["1<=y ∧ y<=n"] &&
       excluded_after "n=2" width band ["1<=y ∧ y<=n"]);
    let offset = "i + -n<=x ∧ x<=i" and interval = "x<=y ∧ y<=x+n" in
    let state = "i= -1 ∧ n=2" in
    assert_bool "each guard alone has a key of its own"
      (excluded state offset interval ["y=0"] && excluded state offset interval ["y= -2"]);
    assert_bool "no single interval holding -1 avoids both 0 and -2"
      (not (excluded state offset interval ["y=0"; "y= -2"]));
    assert_bool "a key for each guard excludes both"
      (excluded_after state offset interval ["y=0"; "y= -2"]));
  "a scalar return can require a strict split in its opening key (limit_result_keys)" >:: (fun () ->
    let vi n = VNam (Int_sort,n) and vr n = VNam (Num_sort,n) in
    let key = vr "x" and result = vi "l" in
    let propose ~key admission post bands required =
      conditional_key ~scope:(vars_of_list [vi "i";key]) ~key ~result
        ~admission:(numeric_formula admission) ~post:(numeric_formula post)
        ~bands:(List.map numeric_formula bands) ~required:(numeric_formula required) dummy_loc in
    let equal a b = assert_bool (Format.asprintf "%a differs from %a" pr_term a pr_term b)
        (implies_cnj (satisfiable_exn []) [Eq (a,b,dummy_loc)]) in
    (match propose ~key "0<=i ∧ i<=1 ∧ 0<=x ∧ x<=1 ∧ min(i+x + -1,2 + -i + -x)<=0"
             "l<=1 ∧ min(x+l + -1,1 + -x)<=0" ["i+1<=l"]
             "2 l + -i<=1 ∧ min(x+2 l + -i + -1,1 + -x)<=0" with
     | Some (Terms.WIfLt (a,b,yes,no)) ->
       equal (Add [b;scale_term (-1) 1 a]) (Add [Cst (1,1);Lin (-1,1,key)]);
       equal yes (Add [Cst (1,2);Lin (-1,2,vi "i");Lin (1,2,key)]);
       equal no (Add [Cst (1,2);Lin (-1,2,vi "i")])
     | _ -> assert_failure "no strict conditional key");
    (* The same fractional key witnesses are refused for an integer key slot. *)
    let ikey = vi "k" in
    assert_equal None
      (propose ~key:ikey "0<=i ∧ i<=1 ∧ 0<=k ∧ k<=1 ∧ min(i+k + -1,2 + -i + -k)<=0"
         "l<=1 ∧ min(k+l + -1,1 + -k)<=0" ["i+1<=l"]
         "2 l + -i<=1 ∧ min(k+2 l + -i + -1,1 + -k)<=0");
    assert_equal None
      (propose ~key:ikey "0<=k ∧ k<=2" "2 k + l<=2" ["2<=l"] "l<=1");
    (match propose ~key:ikey "0<=k ∧ k<=2" "l+k<=2" ["2<=l"] "l<=1" with
     | Some (Terms.WParams [Terms.Alien (Terms.Num_term t)]) -> equal t (Cst (1,1))
     | _ -> assert_failure "no affine key");
    assert_equal None (propose ~key:ikey "0<=k ∧ k<=2" "l+k<=2" ["l<=1"] "l<=1"));
  "a rigid successor needs a live integer counterexample at every key (#788)" >:: (fun () ->
    let test ?(max_rows=8192) ?(guard="2<=l") ?(required="i=1") post =
      refuted_package_bound ~max_rows ~inputs:[] ~result:(VNam (Int_sort,"l"))
        ~admission:(numeric_formula "i=1 ∧ 0<=x ∧ x<=1")
        ~post:(numeric_formula post) ~bands:[numeric_formula guard]
        ~required:(numeric_formula required) ~successor:(numeric_formula "0<=2 l + -i")
        dummy_loc in
    let post = "0<=l ∧ l<=1" in
    assert_equal (Some (Cst (0,1))) (Option.map (fun (_,p,_) -> p) (test post));
    assert_equal None (test "0<=l ∧ x<=l ∧ l<=1");
    assert_equal None (test "3 l=1");
    assert_equal None (test ~guard:"l<=0" post);
    assert_equal None (test ~required:"1<=l" post);
    assert_equal None (test ~max_rows:0 post));
  "#1332: a rigid successor lets a failed lookup escape" >:: (fun () ->
    let l = VNam (Int_sort,"l") in
    let refuted ?witness ?(bands=["2<=l"]) () =
      refuted_package_bound ~max_rows:8192 ?witness ~inputs:[] ~result:l
        ~admission:(numeric_formula "i=1") ~post:(numeric_formula "0<=l ∧ l<=1")
        ~bands:(List.map numeric_formula bands) ~required:[]
        ~successor:(numeric_formula "0<=2 l + -i") dummy_loc
      |> Option.map (fun (_,payload,_) -> payload) in
    let fails exn _ _ _ _ = raise exn in
    assert_equal (Some (Cst (0,1))) (refuted ());
    assert_raises ~msg:"a fault in a sample" Not_found (refuted ~witness:(fails Not_found));
    assert_equal ~msg:"a sample without an answer" None
      (refuted ~witness:(fails (Projection_limit Rows)) ());
    (* A band that is no single comparison has no complement to assume. *)
    List.iter (fun (msg,bands) -> assert_equal ~msg None (refuted ~bands ()))
      ["no band",[]; "an equation",["l=2"]; "two comparisons",["2<=l ∧ l<=3"];
       "one band of two",["2<=l";"l=2"]]);
  "a rigid successor fixes the integer inputs but leaves the key open (#879)" >:: (fun () ->
    let vi n = VNam (Int_sort,n) in
    let i = Lin (1,1,vi "i") and one = Cst (1,1) in
    let shifted inputs =
      refuted_package_bound ~max_rows:8192 ~inputs ~result:(vi "l")
        ~admission:(numeric_formula "0<=i ∧ i<=1 ∧ 0<=x ∧ x<=1 ∧ min(i+x + -1,2 + -i + -x)<=0")
        ~post:(numeric_formula "l<=1 ∧ min(x+l + -1,1 + -x)<=0")
        ~bands:[numeric_formula "i+1<=l"] ~required:(numeric_formula "0<=i ∧ i<=1")
        ~successor:(numeric_formula "2 l + -i + 1<=1") dummy_loc in
    (* At i=1 both keys allow 1. At i=0 the key 1/2 excludes it. *)
    let lo = Add [i;one] in
    assert_equal (Some ([Eq (i,one,dummy_loc); Eq (lo,Cst (2,1),dummy_loc)],one))
      (Option.map (fun (fixed,p,_) -> fixed,p) (shifted [i;lo]));
    assert_equal None (shifted []);
    assert_equal None (shifted [i;Cst (1,2)]);
    assert_equal None (shifted [Lin (1,1,vi "l")]));
  "a rigid successor samples a bounded number of inputs (#1040)" >:: (fun () ->
    let var n = Lin (1,1,VNam (Int_sort,n)) in
    (* The key 0 excludes the payload 1 everywhere, and the payload 0 at
       every input where [need] is positive. *)
    let refuted ?(inputs=["i"]) ?(domain="0<=i") ?(successor="1<=l") need =
      refuted_package_bound ~max_rows:8192 ~inputs:(List.map var inputs)
        ~result:(VNam (Int_sort,"l"))
        ~admission:(numeric_formula (domain ^ " ∧ 0<=x ∧ x<=1"))
        ~post:(numeric_formula ("0<=l ∧ l<=x ∧ " ^ need ^ "<=9 x")) ~bands:[numeric_formula "2<=l"]
        ~required:[] ~successor:(numeric_formula successor) dummy_loc
      |> Option.map (fun (fixed,_,_) -> fixed) in
    let at = List.map (fun (v,n) -> Eq (var v,Cst (n,1),dummy_loc)) in
    let printer = function None -> "none" | Some phi -> Format.asprintf "%a" pr_formula phi in
    let check msg expected actual = assert_equal ~msg ~printer (Option.map at expected) actual in
    check "the first input" (Some ["i",0]) (refuted "0");
    check "the last sample" (Some ["i",7]) (refuted "7 + -i");
    check "one past the last sample" None (refuted "8 + -i");
    check "below zero" (Some ["i",-3]) (refuted ~domain:"i<=0" "3 + i");
    check "every admitted input fails" None (refuted ~domain:"0<=i ∧ i<=2" "3 + -i");
    check "a second coordinate" (Some ["i",0;"j",1])
      (refuted ~inputs:["i";"j"] ~domain:"0<=i ∧ i<=1 ∧ 0<=j ∧ j<=1" "1 + i + -j");
    let twice = "1<=l ∧ 1<=l" in
    check "two inequalities share nine samples" (Some ["i",4]) (refuted ~successor:twice "4 + -i");
    (* The first inequality forces the payload 1, so only the second can
       refute, and it reaches 4 on the tenth sample. *)
    check "no tenth sample" None (refuted ~successor:"l<=0 ∧ 1<=l" "4 + -i");
    let last = String.concat " ∧ " (List.init 9 (fun _ -> "l<=0") @ ["1<=l"]) in
    check "every inequality has a first sample" (Some ["i",0]) (refuted ~successor:last "0"));
  "a rigid successor samples other payloads within the same bound (#1108)" >:: (fun () ->
    let vi n = VNam (Int_sort,n) in
    (* The step fails at every live payload, so [post] alone decides which
       payload is allowed at both keys 0 and 1. *)
    let refuted ?(max_rows=8192) ?(inputs=[Lin (1,1,vi "i")]) ?(domain="i=0") post =
      refuted_package_bound ~max_rows ~inputs ~result:(vi "l")
        ~admission:(numeric_formula (domain ^ " ∧ 0<=x ∧ x<=1"))
        ~post:(numeric_formula post) ~bands:[numeric_formula "100<=l"]
        ~required:[] ~successor:(numeric_formula "100<=l") dummy_loc
      |> Option.map (fun (fixed,payload,_) -> fixed,payload) in
    let printer = function
      | None -> "none"
      | Some (phi,p) -> Format.asprintf "%a at %a" pr_term p pr_formula phi in
    let at i l = Some ([Eq (Lin (1,1,vi "i"),Cst (i,1),dummy_loc)],Cst (l,1)) in
    let check msg = assert_equal ~msg ~printer in
    (* The key 1 excludes every payload below 20, so the second sample
       is one that both keys allow (#1161). *)
    check "a far payload" (at 0 20) (refuted "20 x<=l");
    check "far below zero" (at 0 (-20)) (refuted "l<= -20 x");
    check "a fractional limit" (at 0 4) (refuted "7 x<=2 l");
    check "a choice of limits" (at 0 5) (refuted "-5<=l ∧ min(5 x + -1 l,9 x + l)<=0");
    (* The proof fits in 60 rows, but projecting the allowed payloads does
       not. The search then cuts out only the payload it tried. *)
    check "a projection out of rows" (at 0 1)
      (refuted ~max_rows:60 "l<=9 ∧ x<=l ∧ 2 x<=l+1 ∧ 3 x<=l+2 ∧ x<=2 l");
    (* The proof at the excluded payload 0 runs out of rows. The one at
       payload 1 fits. *)
    check "a proof out of rows" (at 0 1) (refuted ~max_rows:16 "x<=l");
    check "every payload is excluded" None (refuted "x<=l ∧ l<=2 x ∧ l<=1");
    check "fixed inputs" (Some ([],Cst (3,1))) (refuted ~inputs:[] "3 x<=l");
    check "another input comes before another payload" (at 1 0)
      (refuted ~domain:"0<=i ∧ i<=1" "0<=l ∧ x<=l+i");
    check "unbounded inputs leave room for another payload" (at 0 1)
      (refuted ~domain:"0<=i" "x<=l"));
  "a rigid successor can break a bound on the rational key (#1161)" >:: (fun () ->
    let vi n = VNam (Int_sort,n) in
    let i = Lin (1,1,vi "i") in
    let refuted ?(max_rows=8192) ?(domain="i=0 ∧ 0<=x ∧ x<=1") ?(post="l<=1") successor =
      refuted_package_bound ~max_rows ~inputs:[i] ~result:(vi "l")
        ~admission:(numeric_formula domain) ~post:(numeric_formula post)
        ~bands:[numeric_formula "2<=l"] ~required:[]
        ~successor:(numeric_formula successor) dummy_loc
      |> Option.map (fun (fixed,payload,_) -> fixed,payload) in
    let printer = function
      | None -> "none"
      | Some (phi,p) -> Format.asprintf "%a at %a" pr_term p pr_formula phi in
    let at i' l = Some ([Eq (i,Cst (i',1),dummy_loc)],Cst (l,1)) in
    let check msg = assert_equal ~msg ~printer in
    check "a key above the result" (at 0 1) (refuted ~post:"x<=l ∧ l<=1" "x + 2<=l");
    (* The key 1/2 exceeds the result by less than one. *)
    check "a gap below one" (at 0 0) (refuted ~domain:"i=0 ∧ 0<=x ∧ 2 x<=1" "x<=l");
    check "a key equal to the result" None
      (refuted ~domain:"i=0 ∧ 0<=x ∧ x<=1" ~post:"1<=l ∧ l<=1" "x<=l");
    check "every key allows only a good payload" None (refuted ~post:"x<=l ∧ l<=1" "x<=l");
    check "a key tied to the input" (at 3 0)
      (refuted ~domain:"0<=i ∧ i<=9 ∧ 3 x=i" ~post:"l<=0 ∧ 0<=l" "x<=l+2/3");
    check "a bound without rows" None (refuted ~max_rows:0 "x<=l");
    (* Only i=j=0 is admitted, and the key 0 meets the first bound there.
       Violating it needs 2 (i + -1 j)=1. The witness search runs out of rows
       on this fractional line, and the second bound must still get a sample. *)
    let exhausted = refuted_package_bound ~max_rows:8192 ~inputs:[i;Lin (1,1,vi "j")]
        ~result:(vi "l")
        ~admission:(numeric_formula
                      "0<=i ∧ 0<=j ∧ i+j<=100000 x ∧ x+2 j<=2 i ∧ x+2 i<=2 j+2")
        ~post:(numeric_formula "x<=l ∧ 1<=l ∧ l<=1") ~bands:[numeric_formula "2<=l"]
        ~required:[] ~successor:(numeric_formula "x<=l + -1 ∧ 1<=l + -1") dummy_loc in
    assert_equal (Some ([0;0],Cst (1,1)))
      (Option.map (fun (fixed,payload,_) ->
           List.map (function Eq (_,Cst (n,1),_) -> n | _ -> assert false) fixed,payload)
         exhausted));
  "a rigid successor moves past a payload whose proof has no answer (#1161)" >:: (fun () ->
    let vi n = VNam (Int_sort,n) in
    let i = Lin (1,1,vi "i") and l = Lin (1,1,vi "l") in
    let n k = Cst (k,1) and leq a b = Leq (a,b,dummy_loc) in
    let refuted ~domain ~post ~band ~required successor =
      refuted_package_bound ~max_rows:8192 ~inputs:[i] ~result:(vi "l")
        ~admission:(numeric_formula domain) ~post ~bands:[numeric_formula band] ~required
        ~successor dummy_loc
      |> Option.map (fun (fixed,payload,_) -> fixed,payload) in
    let at payload = Some ([Eq (i,n 0,dummy_loc)],n payload) in
    let printer = function
      | None -> "none"
      | Some (phi,p) -> Format.asprintf "%a at %a" pr_term p pr_formula phi in
    let check msg = assert_equal ~msg ~printer in
    (* The key is 1. The proof at payload 0 splits the minima without that
       fact and runs out of rows, but the projection knows it and keeps 0. *)
    let choices = List.init 14 (fun j ->
        Printf.sprintf "min(x + -%d,2 x + -%d)<=0" (j+2) (2*j+5)) in
    check "a proof out of rows" (at 1)
      (refuted ~domain:"i=0 ∧ x=1" ~band:"2<=l" ~required:[]
         ~post:(numeric_formula (String.concat " ∧ "
              ("0<=l" :: "min(1 + -1 x,3 + -2 x)<=0" :: choices @
               ["min(x + 1 + -3 l,1 + -1 x)<=0"])))
         [leq (n 0) (n (-1))]);
    (* The first sampled payload is 2, and doubling [large] overflows. *)
    let large = 1 lsl (Sys.int_size-2) in
    let two_first other = [Subopti (Add [n 2;Lin (-1,1,vi "l")],other,dummy_loc)] in
    check "a proof with an overflow" (at 0)
      (refuted ~domain:"i=0 ∧ x=0" ~band:"3<=l" ~required:(two_first l)
         ~post:[leq (n 0) l; leq (Lin (1,1,VNam (Num_sort,"x"))) (Lin (large,1,vi "l"))]
         [leq (n 0) (n (-1))]);
    check "an overflow in the refuted bound" (at 1)
      (refuted ~domain:"i=0 ∧ x=0" ~band:"3<=l" ~required:(two_first (Add [l;n (-1)]))
         ~post:[leq (n 1) l] [leq (Lin (large,1,vi "l")) (n 0)]));
  "a rigid successor builds a bounded number of cells (#1161)" >:: (fun () ->
    let vi n = VNam (Int_sort,n) in
    let i = Lin (1,1,vi "i") in
    let gaps v = concat_map (fun (a,b) ->
        numeric_formula (Printf.sprintf "min(%s + -%d,%d + -1 %s)<=0" v a b v)) in
    let refuted ?(max_rows=8192) ~domain ~post ~band successor =
      refuted_package_bound ~max_rows ~inputs:[i] ~result:(vi "l") ~admission:domain ~post
        ~bands:[numeric_formula band] ~required:[]
        ~successor:(numeric_formula successor) dummy_loc
      |> Option.map (fun (_,payload,_) -> payload) in
    let printer = function None -> "none" | Some p -> Format.asprintf "%a" pr_term p in
    let check msg = assert_equal ~msg ~printer in
    (* The proof overflows at every payload that is not a multiple of the
       coefficient's denominator, and the allowed payloads have five parts. *)
    let overflowing denominator =
      let scaled = Lin (1 lsl (Sys.int_size-2),denominator,vi "l") in
      refuted ~domain:(numeric_formula "i=1 ∧ x=0") ~band:"121<=l"
        ~post:(numeric_formula "2<=l ∧ l<=120" @ gaps "l" [20,25;45,50;70,75;95,100] @
               [Leq (Lin (1,1,VNam (Num_sort,"x")),scaled,dummy_loc)]) in
    check "no proof has an answer" None (overflowing 1 "2<=1 ∧ 1<=120");
    check "the sixth proof has an answer" (Some (Cst (7,1))) (overflowing 7 "2<=1");
    (* Key 8 excludes payload 0, and payload 11 is allowed. Each inequality
       first multiplies its cells by the allowed ones. *)
    let repeated n = refuted ~max_rows:400
        ~domain:(numeric_formula "i=1 ∧ 0<=x ∧ x<=8" @ gaps "x" [1,3;5,7])
        ~post:(numeric_formula "x<=l ∧ l<=16" @ gaps "l" [9,11;13,15]) ~band:"17<=l"
        (String.concat " ∧ " (List.init n (fun _ -> "x<= -1"))) in
    check "one inequality" (Some (Cst (11,1))) (repeated 1);
    check "too many inequalities for the cells" None (repeated 40));
  "a rigid successor can break an equation or a minimum (#1205)" >:: (fun () ->
    let vi n = VNam (Int_sort,n) in
    let i = Lin (1,1,vi "i") in
    let refuted ?(max_rows=8192) ?(domain="i=0 ∧ 0<=x ∧ x<=1") ?(post="l<=1") ?(band="2<=l") successor =
      refuted_package_bound ~max_rows ~inputs:[i] ~result:(vi "l")
        ~admission:(numeric_formula domain) ~post:(numeric_formula post)
        ~bands:[numeric_formula band] ~required:[] ~successor dummy_loc in
    let check msg ?max_rows ?domain ?post ?band expected successor =
      assert_equal ~msg ~printer:(function
          | None -> "none"
          | Some (i,l) -> Printf.sprintf "%d at i=%d" l i) expected
        (match refuted ?max_rows ?domain ?post ?band (numeric_formula successor) with
         | Some ([Eq (_,Cst (i,1),_)],Cst (l,1),_) -> Some (i,l)
         | None -> None
         | Some _ -> assert_failure (msg ^ ": not a sample")) in
    check "above an equation" (Some (0,1)) ~post:"l=1" "l + 1=1";
    check "below an equation" (Some (0,1)) ~post:"l=1" "l + -1=1";
    check "an equation kept" None ~post:"l=1" "2 l + -1=1";
    check "only the upper side can fail" (Some (0,1)) ~post:"0<=l ∧ l<=1" "l=0";
    check "only the lower side can fail" (Some (0,0)) ~post:"0<=l ∧ l<=1" "l=1";
    check "an equation with the key" (Some (0,1)) "l=x";
    check "an equation with the key kept" None ~domain:"i=0 ∧ x=1" ~post:"x<=l ∧ l<=1" "l=x";
    check "a minimum" (Some (0,1)) "min(l,1 + -1 l)<=0 ∧ min(l,2 + -1 l)<=0";
    check "a minimum kept" None "min(l,l + -1)<=0";
    (* Both arms are positive only at a key strictly between 0 and 1. *)
    check "a minimum with the key" (Some (0,0)) "min(x + -1 l,l + 1 + -1 x)<=0";
    check "a minimum with the key kept" None ~domain:"i=0 ∧ 0<=x ∧ x<=1"
      ~post:"0<=l ∧ l<=0" "min(x + -1 l,l + -1 x)<=0";
    let maximum a b = [Opti (a,b,dummy_loc)] and l = Lin (1,1,vi "l") in
    let maximum_at msg expected ~post (a,b) =
      assert_equal ~msg expected
        (Option.map (fun (_,p,_) -> p) (refuted ~post (maximum a b))) in
    let n k = Cst (k,1) in
    let less k = Add [l;n k] in
    maximum_at "the first arm of a maximum" (Some (n 1)) ~post:"1<=l ∧ l<=1" (l,less (-2));
    maximum_at "the second arm of a maximum" (Some (n 1)) ~post:"1<=l ∧ l<=1" (less (-2),l);
    maximum_at "both arms of a maximum" (Some (n 1)) ~post:"1<=l ∧ l<=1" (less (-2),less (-3));
    maximum_at "a maximum kept" None ~post:"1<=l ∧ l<=1" (less (-1),less (-2));
    (* The diagnostic shows the written atom, not the side that failed. *)
    (match refuted ~post:"l=1" (numeric_formula "l + 1=1") with
     | Some (_,_,Eq _) -> ()
     | _ -> assert_failure "the refuted bound is not the equation");
    (* Key 0 excludes the payload 1 up to [i=j]. An equation counts as two
       inequalities and a minimum as one. *)
    let late n = Printf.sprintf "0<=l ∧ l<=x ∧ %d + -1 i<=9 x" n in
    check "the last sample of an equation" (Some (8,0)) ~domain:"0<=i ∧ 0<=x ∧ x<=1"
      ~post:(late 8) "l=5 + l + l";
    check "no sample past the last one" None ~domain:"0<=i ∧ 0<=x ∧ x<=1"
      ~post:(late 9) "l=5 + l + l");
  "random successors are refuted only by real violations, also out of rows (#1205)" >:: (fun () ->
    (* A step has one rational key [x], one payload [l] and one input [i].
       A linear form is the coefficients of the three and a constant. *)
    let rng = Random.State.make [| 1205 |] in
    let int lo hi = lo + Random.State.int rng (hi - lo + 1) in
    let one_in n = Random.State.int rng n = 0 in
    let nonzero k = if one_in 2 then int 1 k else - (int 1 k) in
    let vi n = VNam (Int_sort,n) in
    let x = VNam (Num_sort,"x") and l = vi "l" and i = vi "i" in
    let term (p,q,r,c) =
      sum_terms (List.filter_map (fun (k,v) ->
          if k=0 then None else Some (Lin (k,1,v))) [p,x;q,l;r,i] @ [Cst (c,1)]) in
    let zero = Cst (0,1) in
    let atom = function
      | `Leq f -> Leq (term f,zero,dummy_loc)
      | `Eq f -> Eq (term f,zero,dummy_loc)
      | `Min (f,g) -> Subopti (term f,term g,dummy_loc)
      | `Max (f,g) -> Opti (term f,term g,dummy_loc) in
    let forms = function `Leq f | `Eq f -> [f] | `Min (f,g) | `Max (f,g) -> [f;g] in
    let value (p,q,r,c) (xv,lv,iv) =
      Num.(num_of_int p */ xv +/ num_of_int (q*lv + r*iv + c)) in
    let holds at a =
      let sign f = Num.sign_num (value f at) in
      match a with
      | `Leq f -> sign f <= 0
      | `Eq f -> sign f = 0
      | `Min (f,g) -> min (sign f) (sign g) <= 0
      | `Max (f,g) -> max (sign f) (sign g) = 0 in
    let all atoms at = List.for_all (holds at) atoms in
    (* No atom changes its truth value strictly between two neighbouring
       roots, and the admission bounds the key by two of them. *)
    let keys atoms lv iv =
      let roots = List.concat_map forms atoms |> List.filter_map (fun (p,q,r,c) ->
          if p=0 then None
          else Some Num.(num_of_int (- (q*lv + r*iv + c)) // num_of_int p))
        |> List.sort_uniq Num.compare_num in
      let rec between = function
        | a::(b::_ as rest) -> a :: Num.((a +/ b) // num_of_int 2) :: between rest
        | rest -> rest in
      between roots in
    (* [bad] is a broken atom of the successor. *)
    let real ~admission ~post ~live ~bad (iv,lv) =
      let ats = List.map (fun xv -> xv,lv,iv)
          (keys (bad :: live :: admission @ post) lv iv) in
      let admitted = List.filter (all admission) ats in
      List.for_all (all post) admitted &&
      List.exists (fun at -> all (live::post) at && not (holds at bad)) admitted in
    let wrap f = match int 0 5 with
      | 0 -> `Eq f
      | 1 -> `Min (f,(nonzero 2,nonzero 2,0,int (-6) 6))
      | 2 -> `Max (f,(0,nonzero 2,0,int (-6) 6))
      | _ -> `Leq f in
    let step ~inputs =
      let d = int 1 3 and low = int (-6) 6 in
      let high = low + int 0 20 in
      let admission =
        `Leq (-d,0,0,low) :: `Leq (d,0,0,-high) :: `Leq (0,0,-1,0) :: `Leq (0,0,1,-inputs) ::
        (if one_in 3 then [`Leq (int (-2) 2,0,int (-2) 2,int (-3) 3)] else []) in
      let post = `Leq (0,1,0,-25) :: `Leq (0,-1,0,-25) :: List.init (int 1 3) (fun _ ->
          wrap ((if one_in 2 then 0 else nonzero 3),nonzero 3,int (-1) 1,int (-12) 12)) in
      let top = int 0 25 in
      let m = int (-3) 3 and s = int (-1) 1 and k = int (-6) 6 in
      let next (p,q,r,c) = p,q*m,r+q*s,c+q*k in
      let successor = List.map (function
          | `Leq f -> `Leq (next f) | `Eq f -> `Eq (next f)
          | `Min (f,g) -> `Min (next f,next g) | `Max (f,g) -> `Max (next f,next g)) post in
      admission,post,top,successor in
    let sampled ~max_rows (admission,post,top,successor) =
      let atoms = List.map atom in
      match refuted_package_bound ~max_rows ~inputs:[Lin (1,1,i)] ~result:l
              ~admission:(atoms admission) ~post:(atoms post)
              ~bands:[[Leq (Cst (top+1,1),Lin (1,1,l),dummy_loc)]] ~required:[]
              ~successor:(atoms successor) dummy_loc with
      | None -> None
      | Some ([Eq (_,Cst (iv,1),_)],(Cst (lv,1) as payload),bound) ->
        let sb = VarMap.singleton l (payload,dummy_loc) in
        let bad = List.filter (fun a ->
            eq_atom bound (NumDefs.subst_atom (fun _ _ t -> t) sb (atom a))) successor in
        Some ((iv,lv),bad)
      | Some _ -> assert_failure "not a sample" in
    let real_at (admission,post,top,_) at bad =
      real ~admission ~post ~live:(`Leq (0,1,0,-top)) ~bad at in
    let show (admission,post,top,successor) =
      let pr = Format.asprintf "%a" pr_formula in
      Printf.sprintf "%s, bound %s, l<=%d, successor %s" (pr (List.map atom admission))
        (pr (List.map atom post)) top (pr (List.map atom successor)) in
    let check_real case found =
      Option.iter (fun ((iv,lv as at),bad) ->
          if not (List.exists (real_at case at) bad) then
            assert_failure (Printf.sprintf "l=%d at i=%d refutes nothing: %s" lv iv (show case)))
        found in
    (* A query out of rows can lose a refutation, but must not make one. *)
    let refuted = ref 0 in
    for _ = 1 to 1500 do
      let case = step ~inputs:(if one_in 2 then 0 else int 1 4) in
      let found = sampled ~max_rows:(int 15 120) case in
      check_real case found;
      if found <> None then incr refuted
    done;
    assert_bool "most limits leave no refutation to check" (!refuted >= 400);
    (* At a single input and with enough rows, no violation is missed. *)
    let refutable = ref 0 in
    for _ = 1 to 300 do
      let (_,_,_,successor as case) = step ~inputs:0 in
      let found = sampled ~max_rows:8192 case in
      check_real case found;
      let expected = List.exists (fun j ->
          List.exists (real_at case (0,j-25)) successor) (List.init 51 Fun.id) in
      if expected then incr refutable;
      if expected && found=None then assert_failure ("missed: " ^ show case)
    done;
    assert_bool "too few violations to miss" (!refutable >= 90));
  "an integral result under the key drops fractional hits" >:: (fun () ->
    let excluded witness pre post band =
      let post = numeric_formula band @ numeric_formula post in
      not (sorted_result_possible
             ~keys:(VarSet.singleton (VNam (Num_sort, "x")))
             ~witnesses:(VarSet.singleton witness)
             ~admissions:[numeric_formula "x=0"] ~post (numeric_formula pre)) in
    assert_bool "a rational result in the band can be three halves"
      (not (excluded (VNam (Num_sort, "y")) "0=0"
              "0<=y ∧ 2 y<=3 ∧ min(y,3 + -2 y)<=0" "1<=y ∧ y<=2"));
    assert_bool "an integral result misses three halves"
      (excluded (VNam (Int_sort, "l")) "0=0"
         "0<=l ∧ 2 l<=3 ∧ min(l,3 + -2 l)<=0" "1<=l ∧ l<=2");
    assert_bool "a rational flag lets 5/2-y into the guard"
      (not (excluded (VNam (Int_sort, "l")) "0<=y ∧ y<=2"
              "0<=l ∧ 2 l+2 y<=5 ∧ min(l,5 + -2 y + -2 l)<=0" "1<=l"));
    assert_bool "an integral flag and result leave only zero"
      (excluded (VNam (Int_sort, "l")) "0<=i ∧ i<=2"
         "0<=l ∧ 2 l+2 i<=5 ∧ min(l,5 + -2 i + -2 l)<=0" "1<=l"));
  "observations and witnesses keep their numeric sorts" >:: (fun () ->
    let possible pre domains post =
      sorted_result_possible ~keys:(VarSet.singleton (VNam (Num_sort, "x")))
        ~witnesses:(VarSet.singleton (VNam (Num_sort, "y")))
        ~admissions:(List.map numeric_formula domains) ~post:(numeric_formula post)
        (numeric_formula pre) in
    let ends = ["x= -1";"x=0 ∧ z=0";"x=0 ∧ z=1"] in
    assert_bool "the open unit interval contains no integer"
      (not (possible "z=l ∧ 0≤z ∧ z≤1" ends "x≤ -1"));
    assert_bool "doubling the rational observation retains the midpoint"
      (possible "n=2 z ∧ 0≤z ∧ z≤1" ends "x≤ -1");
    assert_bool "an admitted half key excludes one"
      (not (possible "l=1" ["2 x=1"] "l≤x"));
    assert_bool "rational package witnesses can depend on the key"
      (possible "l=1" ["x=0";"x=1"] "2 y=x+l");
    assert_bool "a result can share a constraint with a fractional input"
      (possible "2 l+2 z=5" ["2 x=1"] "2 y=x+l");
    assert_bool "two integral observations cannot sum to a half"
      (not (possible "2 l+2 i=5" ["2 x=1"] "2 y=x+l"));
    assert_bool "an integral affine index can have a rational parameter"
      (possible "n=2 z ∧ 2 z=1 ∧ l=2" ["2 x=1"] "2 y=x+l"));
  "negative guard proposals preserve a witness in each live branch" >:: (fun () ->
    let check required forbidden =
      let live = List.map (fun s -> satisfiable_exn (numeric_formula s)) required in
      let bad = List.map (fun s -> numeric_formula s,dummy_loc) forbidden in
      let answer = negation_elim q ~bvs:VarSet.empty ~verif_cns:live bad in
      List.iter (fun state -> assert_bool "a positive witness survives the entire answer"
          (match satisfiable ~state answer with Right _ -> true | Left _ -> false)) live;
      List.iter (fun (cnj,_) -> assert_bool "the answer excludes each forbidden cell"
          (match satisfiable (answer @ cnj) with Left _ -> true | Right _ -> false)) bad in
    check ["0≤i ∧ i≤1"] ["i≤0";"1≤i"];
    check ["2 i=1";"4 i=3"] ["i=0";"i=1"];
    check ["i+j=0"] ["i≤0 ∧ j≤0";"i≤0"];
    check ["i=1 ∧ j=0"; "i=0 ∧ j=1"] ["i≤0 ∧ j≤0"];
    check ["i=1 ∧ j=0"; "i=0 ∧ j=1"] ["i≤0 ∧ j≤0"; "1≤i ∧ 1≤j"];
    (* The guard i+j≥1 needs two of the four variables. *)
    check ["i=1 ∧ j=0 ∧ k=0 ∧ l=0"; "i=0 ∧ j=1 ∧ k=0 ∧ l=0"]
      ["i≤0 ∧ j≤0 ∧ k≤0 ∧ l≤0"];
    check ["i=0 ∧ j≤0"; "i≤0 ∧ j=0"] ["0≤i ∧ 0≤j"];
    check ["i=3 ∧ j= -4"; "i= -2 ∧ j=3"] ["i≤0 ∧ j≤0"];
    check ["2 i= -1 ∧ 3 j= -1"] ["min|max(i,j)"];
    check ["3 i=1 ∧ 4 j=1"] ["min||max(i,j)"]);
  "separating_guard returns None when no forbidden guard is satisfiable (#177)" >:: (fun () ->
    let i = VNam (Int_sort, "i") in
    let variables = VarSet.singleton i in
    let live = List.map (fun s -> satisfiable_exn (numeric_formula s)) ["i= -1"; "i=2"] in
    let assert_no_guard label forbidden =
      let accepted = ref false in
      let accept forms = accepted := true; Some forms in
      let fuel = ref 100 in
      let result = separating_guard ~variables ~live ~forbidden ~fuel ~accept dummy_loc in
      assert_equal ~msg:label None result;
      assert_bool (label ^ " must not invoke accept") (not !accepted) in
    assert_no_guard "empty forbidden list" [];
    assert_no_guard "linearly unsatisfiable forbidden guard"
      [numeric_formula "i≤0 ∧ 1≤i", dummy_loc];
    let unsat_split = numeric_formula "0≤i ∧ i≤1 ∧ min(i+1,2 + -i)≤0" in
    assert_no_guard "extremum-unsatisfiable forbidden guard"
      [unsat_split, dummy_loc];
    (* A satisfiable forbidden entry alongside an unsatisfiable one still yields a guard. *)
    let live_pos = [satisfiable_exn (numeric_formula "i=1")] in
    let mixed = [unsat_split, dummy_loc; numeric_formula "i≤0", dummy_loc] in
    (match separating_guard ~variables ~live:live_pos ~forbidden:mixed
             ~fuel:(ref 100) ~accept:(fun forms -> Some forms) dummy_loc with
     | Some (_ :: _ as forms) ->
       let guard = List.map (fun w -> Leq (Cst (1,1), w, dummy_loc)) forms in
       assert_bool "mixed guard preserves the live state"
         (match satisfiable ~state:(List.hd live_pos) guard with Right _ -> true | Left _ -> false);
       assert_bool "mixed guard excludes the satisfiable forbidden cell"
         (match satisfiable (guard @ numeric_formula "i≤0") with Left _ -> true | Right _ -> false)
     | _ -> assert_failure "expected a separating guard for the satisfiable forbidden entry");
    let answer = negation_elim q ~bvs:VarSet.empty ~verif_cns:live [unsat_split, dummy_loc] in
    assert_equal ~msg:"negation_elim must return [] when all forbidden guards are unsatisfiable"
      ~printer:(Format.asprintf "%a" pr_formula) [] answer;
    (* Early paths of negation_elim must also return [] when forbidden guards are
       unsatisfiable, even when syntactic negation validates against live or verif_cns is empty (#245). *)
    let live_two = [satisfiable_exn (numeric_formula "i=2")] in
    let unsat_linear = numeric_formula "i≤0 ∧ 1≤i" in
    assert_equal ~msg:"negation_elim must drop linearly unsat guard on early path"
      ~printer:(Format.asprintf "%a" pr_formula) []
      (negation_elim q ~bvs:VarSet.empty ~verif_cns:live_two [unsat_linear, dummy_loc]);
    assert_equal ~msg:"negation_elim must drop extremum-unsat guard on early path"
      ~printer:(Format.asprintf "%a" pr_formula) []
      (negation_elim q ~bvs:VarSet.empty ~verif_cns:live_two [unsat_split, dummy_loc]);
    assert_equal ~msg:"negation_elim must return [] for unsat guard with empty verif_cns"
      ~printer:(Format.asprintf "%a" pr_formula) []
      (negation_elim q ~bvs:VarSet.empty ~verif_cns:[] [unsat_split, dummy_loc]);
    let live_ij = [satisfiable_exn (numeric_formula "i=2 ∧ j=0")] in
    let mixed_ans =
      negation_elim q ~bvs:VarSet.empty ~verif_cns:live_ij
        [unsat_split, dummy_loc; numeric_formula "1≤j", dummy_loc] in
    assert_bool "mixed negation_elim must preserve the live state"
      (match satisfiable ~state:(List.hd live_ij) mixed_ans with Right _ -> true | Left _ -> false);
    assert_bool "mixed negation_elim must exclude the satisfiable guard"
      (match satisfiable (mixed_ans @ numeric_formula "1≤j") with Left _ -> true | Right _ -> false);
    assert_bool
      ("mixed negation_elim must not mention variable i from the unsat guard: " ^
       Format.asprintf "%a" pr_formula mixed_ans)
      (not (VarSet.mem i (fvs_formula mixed_ans))));
  "#1310: the search for a negative guard lets a failed lookup escape" >:: (fun () ->
    let module NumNeg = Invargent_search.NumNeg in
    let variables = VarSet.singleton (VNam (Int_sort, "i")) in
    let live = [satisfiable_exn (numeric_formula "2 i=1")] in
    let forbidden = [numeric_formula "i≤0", dummy_loc] in
    let not_found _ = raise Not_found in
    let separate ?(forbidden=forbidden) fuel accept =
      separating_guard ~variables ~live ~forbidden ~fuel:(ref fuel) ~accept dummy_loc in
    let eliminate implies_cnj =
      NumNeg.negation_elim ~implies_cnj (SearchWiring.num_env ()) q ~bvs:VarSet.empty
        ~verif_cns:live forbidden in
    assert_bool "the search finds a guard" (separate 100 Option.some <> None);
    assert_raises ~msg:"a fault in [accept]" Not_found (fun () -> separate 100 not_found);
    assert_bool "the negation keeps the live state"
      (Aux.is_right (satisfiable ~state:(List.hd live)
                       (eliminate (fun st f -> implies_cnj st f))));
    (* Only the first question fails, so no later part of the search can
       report the fault in place of the choice. *)
    let asked = ref false in
    assert_raises ~msg:"a fault in a choice" Not_found (fun () ->
        eliminate (fun st f ->
            if !asked then implies_cnj st f else (asked := true; raise Not_found)));
    (* What the search does mean by giving up has names of its own. *)
    assert_raises ~msg:"no fuel to describe the cells" NumNeg.Out_of_fuel (fun () ->
        separate 0 Option.some);
    assert_equal ~msg:"no fuel left for an attempt" None (separate 2 Option.some);
    let product = numeric_formula "6≤i ∧ i * k≤3", dummy_loc in
    assert_equal ~msg:"a product in a forbidden cell" None
      (separate ~forbidden:[product] 100 Option.some);
    (* The first choice of negations is [1≤i ∧ i≤0]. The separator search gives
       up at the product, and the guard for one live state replaces it. *)
    let live = List.map (fun s -> satisfiable_exn (numeric_formula s))
        ["i=1 ∧ j=0"; "i=0 ∧ j=1"] in
    let forbidden = [numeric_formula "i≤0 ∧ j≤0", dummy_loc;
                     numeric_formula "1≤i ∧ 1≤j", dummy_loc; product] in
    let guard = negation_elim q ~bvs:VarSet.empty ~verif_cns:live forbidden in
    assert_bool "the guard keeps a live state"
      (List.exists (fun state -> Aux.is_right (satisfiable ~state guard)) live);
    List.iter (fun (cell, _) ->
        assert_bool "the guard excludes each forbidden cell"
          (not (Aux.is_right (satisfiable (guard @ cell))))) forbidden);
  "#1333: a negative guard keeps a live state where it can" >:: (fun () ->
    let state s = satisfiable_exn (numeric_formula s) in
    let check name ~keeps live bad guard =
      let msg = Format.asprintf "%s: got %a" name pr_formula guard in
      assert_equal ~msg:(msg ^ ", live states kept") ~printer:string_of_int keeps
        (List.length (List.filter (fun st ->
             satisfiable_sorted (formula_of_state st @ guard)) live));
      List.iter (fun cell ->
          assert_bool (msg ^ ", which admits " ^ cell)
            (not (is_right (satisfiable (guard @ numeric_formula cell))))) bad in
    let run name ~keeps live bad =
      let live = List.map state live in
      check name ~keeps live bad
        (negation_elim q ~bvs:VarSet.empty ~verif_cns:live
           (List.map (fun s -> numeric_formula s, dummy_loc) bad)) in
    (* The first choice is [4≤i*k ∧ i≤0]. No linear separator is found for the
       product. *)
    let product = ["i≤0 ∧ j≤0 ∧ i * k≤3"; "1≤i ∧ 1≤j"] in
    run "both states lost" ~keeps:1 ["i=1 ∧ j=0"; "i=0 ∧ j=1"] product;
    (* Whether [5≤k*k] has an integer is left open, so no guard provably keeps
       a state, and the first choice stands. *)
    run "a product in each live state" ~keeps:0
      ["i=1 ∧ j=0 ∧ 5≤k * k"; "i=0 ∧ j=1 ∧ 5≤k * k"] product;
    (* [i+j=1] keeps every state. Describing the two forbidden and six live
       cells takes more fuel than the search for one state. *)
    let live = List.concat (List.init 3 (fun _ -> ["i=1 ∧ j=0"; "i=0 ∧ j=1 ∧ k=0"]))
    and linear = ["i≤0 ∧ j≤0 ∧ i+k≤3"; "1≤i ∧ 1≤j"] in
    run "a separator" ~keeps:6 live linear;
    with_ref abd_timeout_count 6 (fun () ->
        run "no fuel for a separator" ~keeps:3 live linear);
    (* The second state is forbidden, and the first choice leaves the first
       state only [i=1 ∧ k=1/2]. *)
    run "between two integers" ~keeps:1 ["0≤i ∧ i≤2 ∧ i=2 k ∧ j=0"; "i=0 ∧ j=0"]
      ["i≤0 ∧ j≤0"; "2≤i ∧ 1≤j"];
    (* Twenty states ask twenty questions, and each has the row limit alone. *)
    with_search_rows 20 (fun () ->
        run "a row limit for each question" ~keeps:20
          ("i=0 ∧ j=0" :: List.init 20 (fun _ -> "0≤i ∧ i≤2 ∧ i=2 k ∧ j=0"))
          ["i≤0 ∧ j≤0"; "2≤i ∧ 1≤j"]);
    (* The second state is forbidden. A unit gap would lose the first too. *)
    let x = VNam (Num_sort, "x") in
    let at n d = [Eq (Lin (1, 1, x), Cst (n, d), dummy_loc)] in
    let live = [satisfiable_exn (at 1 2); satisfiable_exn (at (-1) 1)] in
    let guard = negation_elim q ~bvs:VarSet.empty ~verif_cns:live
        [[Leq (Lin (1, 1, x), Cst (0, 1), dummy_loc)], dummy_loc] in
    check "a gap below one" ~keeps:1 live [] guard;
    (* [2*x≤1 ∨ k*k≤-1] is undecided at the gap 1 and proven at 1/2. *)
    let square = match numeric_formula "k * k + 1≤0" with
      | [Leq (t, _, _)] -> t | _ -> assert_failure "one inequality expected" in
    let live = [satisfiable_exn
                  [Subopti (Add [Lin (2, 1, x); Cst (-1, 1)], square, dummy_loc)];
                satisfiable_exn (at 0 1)] in
    let guard = negation_elim q ~bvs:VarSet.empty ~verif_cns:live
        [[Leq (Lin (1, 1, x), Cst (0, 1), dummy_loc)], dummy_loc] in
    assert_bool (Format.asprintf "an undecided gap: got %a" pr_formula guard)
      (satisfiable_sorted_charged ~charge:(row_charge (Some 1000)) ~on_limit:false
         (formula_of_state (List.hd live) @ guard));
    let live = List.map state ["i=1"; "i=0 ∧ k=0"] in
    let guard = negation_elim q ~bvs:VarSet.empty ~verif_cns:live
        [numeric_formula "i≤0 ∧ 0≤k * k", dummy_loc] in
    assert_bool (Format.asprintf "an undecided first choice: got %a" pr_formula guard)
      (implies_cnj (satisfiable_exn guard) (numeric_formula "1≤i"));
    (* Where every guard loses all states, the first choice stands. *)
    run "every state is forbidden" ~keeps:0 ["i=0 ∧ j=0"; "i=2 ∧ j=2"]
      ["i≤0 ∧ j≤0"; "1≤i ∧ 1≤j"];
    (* [n≤0] excludes the premises of both arms. [m≤0] keeps the second, but
       contradicts the conclusion of the first. *)
    let arm premise conclusion =
      Lazy.from_val (state premise), state (premise ^ " ∧ " ^ conclusion) in
    let arms = [arm "1≤n ∧ i=0" "1≤m"; arm "1≤n ∧ i=1" "m≤0"] in
    let guard = negation_elim_pre_solved q ~bvs:(fvs_formula (numeric_formula "n=m"))
        ~verif_cns:arms [numeric_formula "1≤n ∧ 1≤m", dummy_loc, None] in
    check "no arm refuted" ~keeps:0 (List.map snd arms) ["1≤n ∧ 1≤m"] guard;
    assert_bool "the first choice stands"
      (implies_cnj (satisfiable_exn guard) (numeric_formula "n≤0"));
    (* [j≤0 ∧ 1≤i] keeps the first arm, and leaves open whether the second is
       refuted. [1≤j ∧ i≤0] excludes the premises of both. *)
    let arms = [arm "i=1 ∧ j=0" "k=5"; arm "i=1 ∧ j=0" "5≤k * k";
                arm "i=0 ∧ j=1" "k=0"; arm "i=0 ∧ j=1" "k=1"] in
    let guard = negation_elim_pre_solved q ~verif_cns:arms
        ~bvs:(fvs_formula (numeric_formula "i+j=k"))
        (List.map (fun s -> numeric_formula s, dummy_loc, None) product) in
    assert_bool (Format.asprintf "an arm that may be refuted: got %a" pr_formula guard)
      (implies_cnj (satisfiable_exn guard) (numeric_formula "1≤j ∧ i≤0"));
    (* Without a conclusion there is nothing to refute, so [j≤0 ∧ 1≤i] will do. *)
    let guard = negation_elim q ~bvs:VarSet.empty
        ~verif_cns:(List.map state ["i=1 ∧ j=0"; "i=1 ∧ j=0 ∧ 5≤k * k";
                                    "i=0 ∧ j=1"; "i=0 ∧ j=1"])
        (List.map (fun s -> numeric_formula s, dummy_loc) product) in
    assert_bool (Format.asprintf "no conclusion to refute: got %a" pr_formula guard)
      (implies_cnj (satisfiable_exn guard) (numeric_formula "1≤i ∧ j≤0"));
    (* The first choice is the contradiction [1≤i ∧ i≤0]. The product stops the
       separator [i+j=1], and either guard for one arm refutes the other. *)
    let arms = List.map (arm "0≤i ∧ i≤1 ∧ 0≤j ∧ j≤1") ["i=1 ∧ j=0"; "i=0 ∧ j=1"]
    and bad = ["i≤0 ∧ j≤0"; "1≤i ∧ 1≤j"; "6≤i ∧ i * k≤3"] in
    check "in place of a contradiction" ~keeps:1 (List.map snd arms) bad
      (negation_elim_pre_solved q ~verif_cns:arms
         ~bvs:(fvs_formula (numeric_formula "i+j=k"))
         (List.map (fun s -> numeric_formula s, dummy_loc, None) bad));
    (* The first choice [1≤i ∧ 1≤k] refutes the first arm. The guard for the
       third arm refutes the second, and the one for the last refutes none. *)
    let arms = List.map (fun (premise, conclusion) -> arm premise conclusion)
        ["i=1 ∧ j=0 ∧ l=0", "k=0"; "i=0 ∧ k=1 ∧ l=0", "j=0";
         "i=0 ∧ j=1 ∧ k=1 ∧ l=0", "j=1"; "i=2 ∧ j=0 ∧ k=0 ∧ l=0", "i=2";
         "i=0 ∧ j=0 ∧ k=1 ∧ l=1", "l=1"] in
    let bad = ["i≤0 ∧ j≤0 ∧ l≤0"; "k≤0"] in
    let guard = negation_elim_pre_solved q ~verif_cns:arms
        ~bvs:(fvs_formula (numeric_formula "i+j=k+l"))
        (List.map (fun s -> numeric_formula s, dummy_loc, None) bad) in
    check "another arm refuted" ~keeps:1 (List.map snd arms) bad guard;
    assert_bool "the last arm is kept"
      (is_right (satisfiable ~state:(snd (List.nth arms 4)) guard));
    (* [x≤1/2] keeps the second arm, but leaves the first only [m=1/2]. *)
    let m = VNam (Int_sort, "m") in
    let n1 = numeric_formula "n=1" in
    let full = n1 @ Eq (Lin (1, 1, x), Lin (1, 1, m), dummy_loc)
                    :: numeric_formula "1≤2 m" in
    let whole f = let st = satisfiable_exn f in Lazy.from_val st, st in
    let arms = [Lazy.from_val (satisfiable_exn n1), satisfiable_exn full;
                whole (n1 @ at 1 2); whole (n1 @ at 1 1)] in
    let bad = Leq (Cst (1, 1), Lin (1, 1, x), dummy_loc) :: numeric_formula "1≤n" in
    let guard = negation_elim_pre_solved q ~bvs:(fvs_formula (full @ bad))
        ~verif_cns:arms [bad, dummy_loc, None] in
    check "no arm refuted over the integers" ~keeps:0 (List.map snd arms) [] guard;
    (* The one guard that keeps a state keeps only [i=1/2]. *)
    let live = List.map state ["n=1 ∧ 1≤2 i"; "n=1 ∧ i=1"] in
    let guard = negation_elim q ~bvs:VarSet.empty ~verif_cns:live
        (List.map (fun s -> numeric_formula s, dummy_loc) ["i≤0"; "1≤n ∧ 1≤i"]) in
    assert_bool (Format.asprintf "a proven loss is not undecided: got %a" pr_formula guard)
      (satisfiable_sorted guard));
  "negation_elim orders rows by the refined pivot order (#322)" >:: (fun () ->
    let i = VNam (Int_sort, "i") and n = VNam (Int_sort, "n") in
    let q = make_q ~unis:[i; n] [i; n] in
    let cmp_v, cmp_w =
      Invargent_search.NumNeg.negation_order q ~bvs:(VarSet.singleton n) in
    let row v = flatten_term ~cmp_v dummy_loc (Lin (1, 1, v)) in
    let ri = row i and rn = row n in
    assert_bool "the quantifier order puts the n row first"
      (order_rows (make_cmp q) rn ri < 0);
    assert_bool "only i is outside bvs, so it pivots first" (cmp_v i n < 0);
    assert_bool "the i row must precede the n row" (cmp_w ri rn < 0));
  "negation_elim_pre_solved ranks refutations before broken arms (#605)" >:: (fun () ->
    let arm premise conclusion =
      let prem = numeric_formula premise in
      Lazy.from_val (satisfiable_exn prem),
      satisfiable_exn (prem @ numeric_formula conclusion) in
    let first = arm "1≤n ∧ i=0" "1≤m"
    and second = arm "1≤n ∧ i=1" "m≤0"
    and third = arm "n≤0" "m≤0" in
    (* The first full arm lies inside the forbidden cell. No separator
       can preserve all three arms. [m≤0] refutes the first, while [n≤0]
       excludes the premises of both positive arms. *)
    let bad = numeric_formula "1≤n ∧ 1≤m" in
    let ans = negation_elim_pre_solved q ~bvs:(fvs_formula bad)
        ~verif_cns:[first; second; third] [bad, dummy_loc, None] in
    let msg = Format.asprintf "got %a" pr_formula ans in
    assert_bool (msg ^ ", expected n≤0")
      (implies_cnj (satisfiable_exn ans) (numeric_formula "n≤0"));
    assert_bool (msg ^ ", lost the nonpositive arm")
      (is_right (satisfiable ~state:(snd third) ans)));
  "negation_elim_pre_solved prefers premise-killing guards over conclusion-refuting negations (#323)" >:: (fun () ->
    let n = VNam (Int_sort, "n") and m = VNam (Int_sort, "m") in
    let bvs = vars_of_list [n; m] in
    let prem1 = satisfiable_exn (numeric_formula "1≤n")
    and full1 = satisfiable_exn (numeric_formula "1≤n ∧ m=n")
    and prem2 = satisfiable_exn (numeric_formula "n≤0")
    and full2 = satisfiable_exn (numeric_formula "n≤0 ∧ m=1") in
    let verif_pairs = [Lazy.from_val prem1, full1; Lazy.from_val prem2, full2] in
    let assert_kills_premise label bad =
      let ans = negation_elim_pre_solved q ~bvs ~verif_cns:verif_pairs [bad, dummy_loc, None] in
      let msg = label ^ ": got " ^ Format.asprintf "%a" pr_formula ans in
      assert_bool (msg ^ " must kill 1≤n")
        (match satisfiable (ans @ numeric_formula "1≤n") with Left _ -> true | Right _ -> false);
      assert_bool (msg ^ " must preserve n≤0 ∧ m=1")
        (match satisfiable ~state:full2 ans with Right _ -> true | Left _ -> false);
      assert_bool (msg ^ " must imply n≤0")
        (implies_cnj (satisfiable_exn ans) (numeric_formula "n≤0")) in
    assert_kills_premise "eq before guard" (numeric_formula "m=n ∧ 1≤n");
    assert_kills_premise "guard before eq" (numeric_formula "1≤n ∧ m=n");
    (* Control: without premises, negation_elim breaks the broken=1 tie by larger
       formula_size and picks a negation that leaves 1≤n satisfiable. *)
    let no_prem_ans =
      negation_elim q ~bvs ~verif_cns:[full1; full2] [numeric_formula "m=n ∧ 1≤n", dummy_loc] in
    assert_bool
      ("without premises, tie should leave 1≤n satisfiable; got " ^
       Format.asprintf "%a" pr_formula no_prem_ans)
      (match satisfiable (no_prem_ans @ numeric_formula "1≤n") with Right _ -> true | Left _ -> false);
    (* Eq two-sided tie: 1≤n refutes [n=0] while leaving [0≤n] alive; n≤-1 kills [0≤n]. *)
    let eq_verif =
      [Lazy.from_val (satisfiable_exn (numeric_formula "0≤n")),
       satisfiable_exn (numeric_formula "n=0")] in
    let eq_ans =
      negation_elim_pre_solved q ~bvs:(VarSet.singleton n) ~verif_cns:eq_verif
        [numeric_formula "n=0", dummy_loc, None] in
    assert_bool
      ("Eq tie must pick premise-killing n≤-1; got " ^ Format.asprintf "%a" pr_formula eq_ans)
      (match satisfiable (eq_ans @ numeric_formula "0≤n") with Left _ -> true | Right _ -> false);
    (* All-refuted sentinel: when every candidate has broken=refuted=n_live, still pick one. *)
    let all_refuted_verif =
      [Lazy.from_val (satisfiable_exn []), satisfiable_exn (numeric_formula "n=0")] in
    let all_refuted_ans =
      negation_elim_pre_solved q ~bvs:(VarSet.singleton n) ~verif_cns:all_refuted_verif
        [numeric_formula "n=0", dummy_loc, None] in
    assert_bool "all-refuted branch must still return a non-empty guard" (all_refuted_ans <> []);
    assert_bool "all-refuted guard must exclude n=0"
      (match satisfiable (all_refuted_ans @ numeric_formula "n=0") with Left _ -> true | Right _ -> false);
    (* Equal (broken, refuted) ties still break by larger formula_size. *)
    let tie_state = satisfiable_exn (numeric_formula "1≤n ∧ 1≤m") in
    let tie_ans =
      negation_elim_pre_solved q ~bvs ~verif_cns:[Lazy.from_val tie_state, tie_state]
        [numeric_formula "1≤n ∧ 2≤n+m", dummy_loc, None] in
    assert_bool
      ("equal (broken, refuted) tie must keep larger formula_size; got " ^
       Format.asprintf "%a" pr_formula tie_ans)
      (VarSet.mem m (fvs_formula tie_ans));
    (* With an affine result, keep the guard on the input. *)
    let i = VNam (Int_sort, "i") and j = VNam (Int_sort, "j") in
    let rw_bvs = vars_of_list [n; i; j] in
    let rw_s1 = satisfiable_exn (numeric_formula "1≤n ∧ n=i+j")
    and rw_s2 = satisfiable_exn (numeric_formula "n≤0 ∧ n=i+j") in
    let rw_ans =
      negation_elim_pre_solved q ~bvs:rw_bvs
        ~verif_cns:[Lazy.from_val rw_s1, rw_s1; Lazy.from_val rw_s2, rw_s2]
        [numeric_formula "1≤n ∧ n=i+j", dummy_loc, None] in
    assert_bool
      ("expected direct n≤0 without i or j; got " ^
       Format.asprintf "%a" pr_formula rw_ans)
      (not (VarSet.mem i (fvs_formula rw_ans)) && not (VarSet.mem j (fvs_formula rw_ans))));
  "guarded budget caps repeated separating_guard row limits without breaking unsat checks (#251)" >:: (fun () ->
    let i = VNam (Int_sort, "i")
    and j = VNam (Int_sort, "j")
    and k = VNam (Int_sort, "k") in
    let vars3 = vars_of_list [i; j; k] in
    let live3 = [satisfiable_exn (numeric_formula "i= -10 ∧ j= -10 ∧ k= -10")] in
    let heavy_forbidden = [
      numeric_formula
        "0≤i ∧ i≤10 ∧ 0≤j ∧ j≤10 ∧ 0≤k ∧ k≤10 \
         ∧ i+j≤15 ∧ i+k≤15 ∧ j+k≤15 ∧ i+j+k≤20 \
         ∧ -1 i+j≤5 ∧ i + -1 j≤5 ∧ -1 i+k≤5 ∧ i + -1 k≤5 \
         ∧ -1 j+k≤5 ∧ j + -1 k≤5",
      dummy_loc
    ] in
    let live_pos = [satisfiable_exn (numeric_formula "i=1")] in
    let simple_forbidden = [numeric_formula "i≤0", dummy_loc] in
    let unsat_split = numeric_formula "0≤i ∧ i≤1 ∧ min(i+1,2 + -i)≤0" in
    let live_unsat = List.map (fun s -> satisfiable_exn (numeric_formula s)) ["i= -1"; "i=2"] in
    let budget = make_guard_search_budget () in
    let (), lines = Trace.capture (fun () ->
        with_guard_search_budget budget (fun () ->
            for attempt = 1 to 4 do
              let fuel = ref 100 in
              let res = separating_guard ~variables:vars3 ~live:live3
                  ~forbidden:heavy_forbidden ~fuel ~accept:(fun forms -> Some forms) dummy_loc in
              assert_equal ~msg:(Printf.sprintf "heavy call %d hits the row cap" attempt) None res;
              assert_bool (Printf.sprintf "heavy call %d must run before the cap" attempt) (!fuel < 100)
            done;
            assert_bool "four separator limits without a skipped check must not record intervention"
              (not (guard_budget_intervened budget));
            let fuel_after = ref 100 in
            let skipped = separating_guard ~variables:(VarSet.singleton i) ~live:live_pos
                ~forbidden:simple_forbidden ~fuel:fuel_after
                ~accept:(fun forms -> Some forms) dummy_loc in
            assert_equal ~msg:"separator search must stop once the cap is reached" None skipped;
            assert_bool "skipping a subsequent separator check must record intervention"
              (guard_budget_intervened budget);
            assert_equal ~msg:"capped separator search must not spend fuel"
              ~printer:string_of_int 100 !fuel_after;
            let unsat_ans = negation_elim q ~bvs:VarSet.empty ~verif_cns:live_unsat
                [unsat_split, dummy_loc] in
            assert_equal ~msg:"unsatisfiable forbidden check stays active after separator cap"
              ~printer:(Format.asprintf "%a" pr_formula) [] unsat_ans);
        trace_guard_search_budget budget) in
    let sep_limit_lines = List.filter
        (String.starts_with ~prefix:"TRACE num_limit check=guarded_abduction.separators used=4 limit=4 ")
        lines in
    assert_equal ~msg:"expected exactly one separator limit trace line"
      ~printer:string_of_int 1 (List.length sep_limit_lines);
    let sep_lim = (find_guard_work_summary lines).gw_separator_limits in
    assert_equal ~msg:"separator_limits must stay capped at 4"
      ~printer:string_of_int 4 sep_lim;
    (* A fresh budget still finds the simple separator. *)
    with_guard_search_budget (make_guard_search_budget ()) (fun () ->
        match separating_guard ~variables:(VarSet.singleton i) ~live:live_pos
                ~forbidden:simple_forbidden ~fuel:(ref 100)
                ~accept:(fun forms -> Some forms) dummy_loc with
        | Some (_ :: _) -> ()
        | _ -> assert_failure "fresh guarded budget must still find a simple separator");
    (* A fourth separator limit on the last 3-variable subset of a 4-variable
       [sparse_separating_guard] search must not record an intervention during
       empty-tail backtracking, while a subsequent check does. *)
    let l = VNam (Int_sort, "l") in
    let heavy_ijkl =
      numeric_formula
        "i=0 ∧ 0≤j ∧ j≤10 ∧ 0≤k ∧ k≤10 ∧ 0≤l ∧ l≤10 \
         ∧ j+k≤15 ∧ j+l≤15 ∧ k+l≤15 ∧ j+k+l≤20 ∧ -1 j+k≤5" in
    let live_ijkl = List.map (fun s -> satisfiable_exn (numeric_formula s)) [
      "i=0 ∧ j= -10 ∧ k= -10 ∧ l= -10";
      "i=0 ∧ j=20 ∧ k=20 ∧ l=20";
    ] in
    let q4 = make_q ~unis:[] [i; j; k; l] in
    let bvs4 = vars_of_list [i; j; k; l] in
    let last_budget = make_guard_search_budget () in
    let (), last_lines = Trace.capture (fun () ->
        with_guard_search_budget last_budget (fun () ->
            for attempt = 1 to 3 do
              let fuel = ref 100 in
              let res = separating_guard ~variables:vars3 ~live:live3
                  ~forbidden:heavy_forbidden ~fuel ~accept:(fun forms -> Some forms) dummy_loc in
              assert_equal ~msg:(Printf.sprintf "pre-cap call %d hits the row cap" attempt) None res
            done;
            ignore (negation_elim q4 ~bvs:bvs4 ~verif_cns:live_ijkl [heavy_ijkl, dummy_loc]);
            assert_bool "fourth separator limit on the last subset must not record intervention"
              (not (guard_budget_intervened last_budget));
            let fuel_next = ref 100 in
            let skipped_next = separating_guard ~variables:(VarSet.singleton i) ~live:live_pos
                ~forbidden:simple_forbidden ~fuel:fuel_next
                ~accept:(fun forms -> Some forms) dummy_loc in
            assert_equal ~msg:"fifth check after last-subset fourth limit must be skipped"
              None skipped_next;
            assert_bool "fifth check after last-subset fourth limit must record intervention"
              (guard_budget_intervened last_budget));
        trace_guard_search_budget last_budget) in
    let last_sl = (find_guard_work_summary last_lines).gw_separator_limits in
    assert_equal ~msg:"last-subset search must hit the fourth separator limit"
      ~printer:string_of_int 4 last_sl);
  "#472: failed probes keep guard-budget work monotonic and mark on a later limit" >:: (fun () ->
    let n = VNam (Int_sort, "n") and k = VNam (Int_sort, "k") and m = VNam (Int_sort, "m") in
    let q = make_q ~unis:[m] [n; k; m] in
    let bvs = vars_of_list [n; k] in
    (* [given] has both lower and upper bounds on [k] and [n], so
       [fixed_for_retry]'s [constants] probe derives Fourier-Motzkin rows and
       charges positive guard work without fixing any variable to a constant. *)
    let probe_brs = [
      true, [], [], numeric_formula "0≤k ∧ k≤n ∧ n≤10";
      true, [], numeric_formula "0≤n", numeric_formula "m≤0 ∧ 1≤m";
    ] in
    let second_brs = [
      true, [], numeric_formula "0≤n", numeric_formula "n≤5";
    ] in
    let run_probe () =
      match abd q ~bvs ~xbvs:[] ~upward_of:q.upward_of ~nonparam_vars:VarSet.empty
              ~discard:[] probe_brs with
      | exception Terms.Suspect _ -> ()
      | _ -> assert_failure "probe_brs must fail with Suspect after fixed_for_retry finds no constants" in
    let run_second () =
      ignore (abd q ~bvs ~xbvs:[] ~upward_of:q.upward_of ~nonparam_vars:VarSet.empty
                ~discard:[] second_brs) in
    let measure f =
      let budget = make_guard_search_budget () in
      let (), lines = Trace.capture (fun () ->
          with_guard_search_budget budget f;
          trace_guard_search_budget budget) in
      (find_guard_work_summary lines).gw_used in
    let w_probe, probe_reached =
      TestFixtures.reached_during (fun () -> measure run_probe) in
    let w_probe_disabled =
      Strategy.without ["fixed_for_retry"] (fun () -> measure run_probe) in
    assert_bool "failed fixed_for_retry probe must charge strictly more guard work than disabled"
      (w_probe > w_probe_disabled);
    assert_bool "failed fixed_for_retry probe without budget stop leaves switch unreached"
      (not (List.memq Strategy.fixed_for_retry probe_reached));
    let w_second = Strategy.without [] (fun () -> measure run_second) in
    assert_bool "second operation must charge positive guard work" (w_second > 0);
    let combined_limit = max w_probe w_second in
    assert_bool "combined limit must fit each operation individually but not both together"
      (combined_limit < w_probe + w_second);
    let saved_work = !guard_abduction_work in
    guard_abduction_work := combined_limit;
    Fun.protect ~finally:(fun () -> guard_abduction_work := saved_work) (fun () ->
        let b1 = make_guard_search_budget () in
        let (), reached1 =
          TestFixtures.reached_during (fun () -> with_guard_search_budget b1 run_probe) in
        assert_bool "probe fits alone under combined_limit" (not (guard_budget_intervened b1));
        assert_bool "probe alone leaves fixed_for_retry unreached"
          (not (List.memq Strategy.fixed_for_retry reached1));
        let b2 = make_guard_search_budget () in
        Strategy.without [] (fun () -> with_guard_search_budget b2 run_second);
        assert_bool "second operation fits alone under combined_limit"
          (not (guard_budget_intervened b2));
        let shared = make_guard_search_budget () in
        let hit_limit, reached_shared =
          TestFixtures.reached_during (fun () ->
              try
                with_guard_search_budget shared (fun () ->
                    run_probe ();
                    run_second ());
                false
              with Guard_search_limit _ -> true) in
        assert_bool "running both on one budget must hit Guard_search_limit (no work refund)"
          hit_limit;
        assert_bool "shared budget must record intervention on work limit"
          (guard_budget_intervened shared);
        assert_bool "contributing probe must be marked reached when shared budget stops"
          (List.memq Strategy.fixed_for_retry reached_shared);
        (* Refusing the probe's very first positive charge (at [w_probe_disabled])
           also marks the probe and records intervention. *)
        guard_abduction_work := w_probe_disabled;
        let first_refusal = make_guard_search_budget () in
        let hit_first, reached_first =
          TestFixtures.reached_during (fun () ->
              try
                with_guard_search_budget first_refusal run_probe;
                false
              with Guard_search_limit _ -> true) in
        assert_bool "refusing the probe's first positive charge must raise Guard_search_limit"
          hit_first;
        assert_bool "first-charge refusal must record budget intervention"
          (guard_budget_intervened first_refusal);
        assert_bool "first-charge refusal must mark fixed_for_retry reached"
          (List.memq Strategy.fixed_for_retry reached_first)));
  "#694: solved-form constant extraction preserves entailment under disjunction" >:: (fun () ->
    let i = VNam (Int_sort, "i") and k = VNam (Int_sort, "k") in
    let k_eq_0 = numeric_formula "k = 0" in
    let box = "0 ≤ i ∧ i ≤ 1 ∧ 0 ≤ k ∧ k ≤ 4" in
    let const_binding v eqs =
      match MonMap.find_opt (Coord.of_var v) eqs with
      | Some ([], c, _) -> Some c
      | _ -> None in
    let is_const v n eqs =
      match const_binding v eqs with
      | Some c -> Num.eq_num c (Num.num_of_int n)
      | None -> false in
    let collect_arm_eqs st =
      let arms = ref [] in
      (* Returning false asks [state_has_case] to visit every feasible arm. *)
      let _ = state_has_case (fun arm_eqs _ -> arms := arm_eqs :: !arms; false) st in
      List.rev !arms in
    (* 1. Conjunction: opposing bounds force k = 0 in outer eqs. *)
    let (eqs_conj, _, _, _) as st_conj = satisfiable_exn (numeric_formula (box ^ " ∧ k ≤ 0")) in
    assert_bool "conjunction must bind k = 0" (is_const k 0 eqs_conj);
    assert_bool "conjunction must entail k = 0" (implies_cnj st_conj k_eq_0);
    (* 2. Inconsistent arm (constant-refuted, direct and two-pass implicit equality). *)
    List.iter (fun (label, extra) ->
        let (eqs, _, _, _) as st =
          satisfiable_exn (numeric_formula (box ^ " ∧ " ^ extra)) in
        assert_bool (label ^ ": outer eqs must bind k = 0") (is_const k 0 eqs);
        assert_bool (label ^ ": outer eqs must bind i = 0") (is_const i 0 eqs);
        assert_bool (label ^ ": premise must entail k = 0") (implies_cnj st k_eq_0))
      ["direct flag zero", "i = 0 ∧ min(k, 1 + -i) ≤ 0";
       "two-pass implicit flag zero", "i ≤ 0 ∧ min(k, 1 + -i) ≤ 0"];
    (* 3. Inconsistent arm without pinning i: semantically entailed, safely omitted from outer eqs. *)
    List.iter (fun (label, src) ->
        let (eqs, _, _, _) as st = satisfiable_exn (numeric_formula src) in
        assert_bool (label ^ ": premise must entail k = 0") (implies_cnj st k_eq_0);
        assert_bool (label ^ ": outer eqs omits k when i is unpinned")
          (const_binding k eqs = None))
      ["half-bound flag", box ^ " ∧ 2 i ≤ 1 ∧ min(k, 1 + -i) ≤ 0";
       "nonpos flag without lower bound", "i ≤ 0 ∧ 0 ≤ k ∧ k ≤ 4 ∧ min(k, 1 + -i) ≤ 0"];
    (* 4. Shared binding across both live disjuncts: identical arms resolve via propagate;
       disjoint live arms both force k = 0 while outer eqs stays safely incomplete. *)
    let (eqs_eq_arms, _, _, _) as st_eq_arms =
      satisfiable_exn (numeric_formula (box ^ " ∧ min(k, k) ≤ 0")) in
    assert_bool "identical live arms must bind k = 0" (is_const k 0 eqs_eq_arms);
    assert_bool "identical live arms must entail k = 0" (implies_cnj st_eq_arms k_eq_0);
    let (eqs_shared, _, _, _) as st_shared =
      satisfiable_exn (numeric_formula (box ^ " ∧ min(k + i, k + 1 + -i) ≤ 0")) in
    assert_bool "disjoint shared live arms must entail k = 0" (implies_cnj st_shared k_eq_0);
    assert_bool "disjoint shared live arms leave k absent from outer eqs"
      (const_binding k eqs_shared = None);
    let shared_arms = collect_arm_eqs st_shared in
    assert_equal ~msg:"disjoint shared live arms must have 2 feasible cases"
      ~printer:string_of_int 2 (List.length shared_arms);
    assert_bool "every feasible arm of shared case must bind k = 0"
      (List.for_all (is_const k 0) shared_arms);
    assert_bool "one shared arm binds i = 0" (List.exists (is_const i 0) shared_arms);
    assert_bool "other shared arm binds i = 1" (List.exists (is_const i 1) shared_arms);
    (* 5. One-arm negative control (both arm orders): arm-local eqs binds k = 0 in one
       feasible branch, while the other binds i = 1 with k free; returned outer eqs
       must bind neither and implies_cnj must refute k = 0. *)
    List.iter (fun (label, disj) ->
        let (eqs_one, _, _, _) as st_one =
          satisfiable_exn (numeric_formula (box ^ " ∧ " ^ disj)) in
        assert_bool (label ^ ": outer eqs must not bind k") (const_binding k eqs_one = None);
        assert_bool (label ^ ": outer eqs must not bind i") (const_binding i eqs_one = None);
        assert_bool (label ^ ": premise must not entail k = 0") (not (implies_cnj st_one k_eq_0));
        let arm_eqs = collect_arm_eqs st_one in
        assert_equal ~msg:(label ^ ": expected 2 feasible arms")
          ~printer:string_of_int 2 (List.length arm_eqs);
        assert_bool (label ^ ": one feasible arm binds k = 0 (unsound if exported globally)")
          (List.exists (is_const k 0) arm_eqs);
        assert_bool (label ^ ": other feasible arm binds i = 1 with k unbound")
          (List.exists (fun e -> is_const i 1 e && const_binding k e = None) arm_eqs))
      ["one-arm LR", "min(k, 1 + -i) ≤ 0";
       "one-arm RL", "min(1 + -i, k) ≤ 0"];
    (* 6. Entire premise inconsistent: satisfiable_exn rejects instead of returning vacuous eqs. *)
    let raised_contr =
      try
        ignore (satisfiable_exn (numeric_formula (box ^ " ∧ i = 0 ∧ min(k, 1 + -i) ≤ 0 ∧ 1 ≤ k")));
        false
      with Terms.Contradiction _ -> true in
    assert_bool "inconsistent premise must raise Contradiction" raised_contr);
  "#472: locally caught Guard_search_limit in strict_deadcode_unsat records budget intervention" >:: (fun () ->
    let m = VNam (Int_sort, "m") and j = VNam (Int_sort, "j")
    and l = VNam (Int_sort, "l")
    and n = VNam (Int_sort, "n") and k = VNam (Int_sort, "k")
    and u = VNam (Int_sort, "i") in
    let q = make_q ~unis:[u] [m; j; l; n; k; u] in
    let bvs = vars_of_list [m; j; l; n; k] in
    (* Hidden universal [i = m] keeps branch 2 out of [guard_brs] merging so
       branch 1 stays live in [validate_brs], while [strict_deadcode_unsat]
       eliminates [i] with exact integer witness [m]. Goal [m ≤ 10] has three
       valid candidates ([m ≤ 10], [j ≤ 10], [l ≤ 10]); trying the first
       recurses into [n ≤ -1] and trips [deadcode_flag], then trying later
       candidates hits [Timeout] at [abd_timeout_count = 3] and enters
       [strict_deadcode_unsat]. *)
    let brs = [
      true, [], numeric_formula "0≤k ∧ k≤n ∧ m≤j ∧ j≤l", [];
      true, [], numeric_formula "i=m ∧ m≤j ∧ j≤l", numeric_formula "n≤-1 ∧ m≤10";
    ] in
    let saved_dead = !Defs.nodeadcode
    and saved_timeout = !abd_timeout_count
    and saved_work = !guard_abduction_work in
    Defs.nodeadcode := true;
    abd_timeout_count := 2;
    Fun.protect ~finally:(fun () ->
        Defs.nodeadcode := saved_dead;
        abd_timeout_count := saved_timeout;
        guard_abduction_work := saved_work) (fun () ->
        let run_case limit =
          guard_abduction_work := limit;
          let budget = make_guard_search_budget () in
          let outcome, lines =
            Trace.capture (fun () ->
                let res =
                  Strategy.without ["unsplit_retry"; "fixed_for_retry"] (fun () ->
                      with_guard_search_budget budget (fun () ->
                          try
                            let _, ans = abd q ~bvs ~xbvs:[] ~upward_of:q.upward_of
                                ~nonparam_vars:VarSet.empty ~discard:[] brs in
                            `Ok (Format.asprintf "%a" pr_formula ans)
                          with
                          | Terms.Suspect _ -> `Suspect
                          | Guard_search_limit _ -> `Guard_limit)) in
                trace_guard_search_budget budget;
                res) in
          let used = (find_guard_work_summary lines).gw_used in
          outcome, !Defs.num_abd_timeout_flag, !deadcode_flag, guard_budget_intervened budget, used in
        (* With ample budget, strict_deadcode_unsat proves deadcode_unsat and
           clears abd_timeout_flag without budget intervention. *)
        let outcome_full, timeout_full, dead_full, intervened_full, used_full = run_case 10000 in
        (match outcome_full with
         | `Suspect -> ()
         | `Ok s -> assert_failure ("ample budget unexpectedly succeeded with: " ^ s)
         | `Guard_limit -> assert_failure "ample budget unexpectedly hit Guard_search_limit");
        assert_bool
          (Printf.sprintf "ample budget proves deadcode_unsat (timeout=%b dead=%b intervened=%b used=%d)"
             timeout_full dead_full intervened_full used_full)
          (not timeout_full);
        assert_bool "ample budget must not record intervention" (not intervened_full);
        (* Step down from [used_full - 1] to find the work threshold where
           strict_deadcode_unsat itself catches Guard_search_limit locally:
           abd still raises Suspect (not Guard_search_limit), abd_timeout_flag
           flips to true, and guard_budget_intervened becomes true. *)
        let rec find_threshold acc k =
          if k < 0 then
            assert_failure
              (Printf.sprintf
                 "could not trigger locally caught Guard_search_limit in strict_deadcode_unsat (used_full=%d): %s"
                 used_full (String.concat "; " (List.rev acc)))
          else
            match run_case k with
            | `Suspect, true, _, intervened, _ -> k, intervened
            | out, t, d, iv, u ->
              let tag = match out with `Suspect -> "S" | `Guard_limit -> "G" | `Ok _ -> "O" in
              let acc =
                if List.length acc < 20 then
                  Printf.sprintf "%d:%s(%b,%b,%b,u=%d)" k tag t d iv u :: acc
                else acc in
              find_threshold acc (k - 1) in
        let _, intervened_caught = find_threshold [] (used_full - 1) in
        assert_bool "locally caught Guard_search_limit must record guard_budget_intervened"
          intervened_caught));
  "#320: shared guard budget skips inconclusive early deadcode_unsat before rotation" >:: (fun () ->
    let x = VNam (Int_sort, "x") and y = VNam (Int_sort, "y")
    and z = VNam (Int_sort, "z") and r = VNam (Int_sort, "r") in
    let vx = Lin (1, 1, x) and vy = Lin (1, 1, y)
    and vz = Lin (1, 1, z) and vr = Lin (1, 1, r) in
    let eq a b = Eq (a, b, dummy_loc) and le a b = Leq (a, b, dummy_loc) in
    let q = make_q ~same_params:[[x; y; z]] ~unis:[r] [x; y; z; r] in
    let bvs = vars_of_list [x; y; z] in
    let guard_br = [eq vx vz; le vy (Cst (0, 1)); le (Cst (0, 1)) vr; le vr (Cst (10, 1))] in
    let brs = [
      true, [], [eq vy vz], [eq vx vy; le (Cst (1, 1)) vx];
      true, [], guard_br, [];
    ] in
    let expected = [eq vx vz; le (Cst (1, 1)) vx] in
    let saved_work = !guard_abduction_work
    and saved_nd = !Defs.nodeadcode in
    Fun.protect
      ~finally:(fun () ->
          guard_abduction_work := saved_work;
          Defs.nodeadcode := saved_nd)
      (fun () ->
        Defs.nodeadcode := true;
        let run cap =
          guard_abduction_work := cap;
          let budget = make_guard_search_budget () in
          let res, lines = Trace.capture (fun () ->
              let r =
                with_guard_search_budget budget (fun () ->
                    abd q ~bvs ~xbvs:[] ~upward_of:q.upward_of
                      ~nonparam_vars:VarSet.empty ~discard:[] brs) in
              trace_guard_search_budget budget;
              r) in
          res, find_guard_work_summary lines, guard_budget_intervened budget in
        let (_, ans), summary, intervened = run 100_000 in
        assert_bool "rotation answer must satisfy x = z and 1 <= x"
          (implies_cnj (satisfiable_exn ans) expected);
        assert_bool "rotation answer must keep the guard branch live"
          (Aux.is_right (satisfiable (ans @ guard_br)));
        assert_bool "ample budget must not intervene" (not intervened);
        (* Re-running at the exact work of the successful rotation (18) must still
           succeed; an inconclusive early deadcode_unsat check under env.guard
           would debit extra work (19) and exhaust this tight budget. *)
        let expected_work = 18 in
        assert_equal ~msg:"shared guard budget skips inconclusive early deadcode_unsat"
          ~printer:string_of_int expected_work summary.gw_used;
        let (_, tight_ans), tight_summary, tight_intervened = run expected_work in
        assert_bool "tight budget equal to rotation work must still find the answer"
          (implies_cnj (satisfiable_exn tight_ans) expected);
        assert_equal ~printer:string_of_int expected_work tight_summary.gw_used;
        assert_bool "tight budget must not intervene" (not tight_intervened)));
  "native equations must have a simultaneous integral solution" >:: (fun () ->
    let possible pre =
      sorted_result_possible ~keys:VarSet.empty ~witnesses:VarSet.empty
        ~admissions:[[]] ~post:[] (numeric_formula pre) in
    assert_bool "individually attainable rounded rows can have a fractional intersection"
      (not (possible "1≤5 i+5 l ∧ 5 i+5 l≤9 ∧ -4≤5 i + -5 l ∧ 5 i + -5 l≤4"));
    assert_bool "a free rational direction need not contain a native tuple"
      (not (possible "2 i+i1=0 ∧ 2 l+i1=1"));
    assert_bool "compatible non-unit coefficients preserve a native tuple"
      (possible "2 i+i1=0 ∧ 2 l+i1=2");
    let endpoints top =
      "2 i+i1=0 ∧ 1≤2 l+i1 ∧ 2 l+i1≤" ^ top ^
      " ∧ min(2 l+i1 + -1," ^ top ^ " + -2 l + -1 i1)≤0" in
    assert_bool "each alternative has its own equality system" (not (possible (endpoints "3")));
    assert_bool "one attainable alternative suffices" (possible (endpoints "2"));
    (* Bounded inequality-only empty lattice intersections without implied equalities. *)
    assert_bool "bounded tilted diamond without equalities has no integer point"
      (not (possible "0≤i ∧ i≤1 ∧ 1≤l ∧ 6≤3 i+4 l ∧ 3 i+4 l≤10 ∧ -5≤4 i + -3 l ∧ 4 i + -3 l≤0"));
    assert_bool "unbounded bystander coordinate does not block bounded cover"
      (not (possible "0≤i ∧ i≤1 ∧ 1≤l ∧ l≤j ∧ 6≤3 i+4 l ∧ 3 i+4 l≤10 ∧ -5≤4 i + -3 l ∧ 4 i + -3 l≤0"));
    assert_bool "lowering the tilted bound admits integer (0, 1)"
      (possible "0≤i ∧ i≤1 ∧ 1≤l ∧ 4≤3 i+4 l ∧ 3 i+4 l≤10 ∧ -5≤4 i + -3 l ∧ 4 i + -3 l≤0");
    assert_bool "lowering the lattice_guard bound admits integer (1, 1)"
      (possible "0≤i ∧ i≤2 ∧ 1≤l ∧ 10≤5 i+5 l ∧ 5 i+5 l≤19 ∧ -4≤5 i + -5 l ∧ 5 i + -5 l≤4");
    assert_bool "rational companion coordinate preserves fractional witness (3/2, 1)"
      (possible "0≤x ∧ x≤2 ∧ 1≤l ∧ 11≤5 x+5 l ∧ 5 x+5 l≤19 ∧ -4≤5 x + -5 l ∧ 5 x + -5 l≤4");
    assert_bool "rational key stays projected before the bounded integer cover"
      (not (possible "0≤x ∧ x≤1 ∧ 0≤i ∧ i≤1 ∧ 1≤l ∧ l≤x+3 ∧ 6≤3 i+4 l ∧ 3 i+4 l≤10 ∧ -5≤4 i + -3 l ∧ 4 i + -3 l≤0"));
    assert_bool "thesis-review-47 inequality pair has a 6-point l projection and no integer point"
      (not (possible "0≤8 i+7 l ∧ 8 i+7 l≤1 ∧ 2≤12 i+11 l ∧ 12 i+11 l≤3"));
    assert_bool "thin strip within the 32-point cover is excluded"
      (not (possible "0≤i ∧ i≤10 ∧ 1≤100 i + -101 l ∧ 100 i + -101 l≤60"));
    assert_bool "thin strip wider than the 32-point cap fails closed"
      (possible "0≤i ∧ i≤40 ∧ 1≤100 i + -101 l ∧ 100 i + -101 l≤60");
    assert_bool "unbounded strip fails closed (and admits (61, 60))"
      (possible "0≤i ∧ 1≤100 i + -101 l ∧ 100 i + -101 l≤60");
    assert_bool "single unpinned variable with fractional equality checks integer image"
      (not (possible "2 i=l ∧ 1≤l ∧ l≤1"));
    assert_bool "single unpinned variable with fractional equality admits even value"
      (possible "2 i=l ∧ 1≤l ∧ l≤2");
    (* Direct checks on satisfiable_sorted and its point-budget boundary. *)
    let tilted = numeric_formula
        "0≤x ∧ x≤1 ∧ 0≤i ∧ i≤1 ∧ 1≤l ∧ l≤x+3 ∧ 6≤3 i+4 l ∧ 3 i+4 l≤10 ∧ -5≤4 i + -3 l ∧ 4 i + -3 l≤0" in
    assert_bool "satisfiable_sorted refutes bounded tilted diamond with rational key"
      (not (satisfiable_sorted ~max_rows:8192 ~max_points:2 tilted));
    assert_bool "satisfiable_sorted fails closed when max_points is below cover size"
      (satisfiable_sorted ~max_rows:8192 ~max_points:1 tilted);
    assert_bool "satisfiable_sorted keeps inhabited neighbor satisfiable"
      (satisfiable_sorted ~max_rows:8192
         (numeric_formula "0≤x ∧ x≤1 ∧ 0≤i ∧ i≤1 ∧ 1≤l ∧ l≤x+3 ∧ 4≤3 i+4 l ∧ 3 i+4 l≤10 ∧ -5≤4 i + -3 l ∧ 4 i + -3 l≤0"));
    assert_bool "satisfiable_sorted refutes all-integer equations without exporting huge ratios"
      (not (satisfiable_sorted ~max_rows:8192
              (numeric_formula "i=10000000000 j ∧ j=10000000000 l ∧ 2 k=1")));
    (* Row-budget exhaustion during bounded cover branching marks Uncovered as inexact. *)
    with_search_rows 0 (fun () ->
        assert_equal Covered
          (common_result_check ~keys:VarSet.empty ~witnesses:VarSet.empty
             ~admissions:[[]] ~post:[] (numeric_formula "2 i=1 ∧ 0≤j ∧ j≤1"));
        match common_result_check ~keys:VarSet.empty ~witnesses:VarSet.empty
                ~admissions:[[]] ~post:[]
                (numeric_formula "0≤i ∧ i≤1 ∧ 1≤l ∧ 6≤3 i+4 l ∧ 3 i+4 l≤10 ∧ -5≤4 i + -3 l ∧ 4 i + -3 l≤0") with
        | Uncovered { exact = false; _ } -> ()
        | Covered -> assert_failure "expected row-budget exhaustion to fail closed"
        | Uncovered { exact = true; _ } ->
          assert_failure "row-budget exhaustion must not yield an exact Uncovered verdict"));
  "common_result_check distinguishes total and partial key unavailability" >:: (fun () ->
    let keys = VarSet.singleton (VNam (Num_sort, "x"))
    and witnesses = VarSet.singleton (VNam (Int_sort, "l")) in
    let post = numeric_formula "x≤l ∧ l≤x+n" in
    let alternatives = [
      numeric_formula "0≤l ∧ l≤0" @ post;
      numeric_formula "0≤l+2 ∧ l+2≤0" @ post;
    ] in
    let verdict admissions pre =
      common_result_check
        ~alternatives ~keys ~witnesses ~admissions:[numeric_formula admissions]
        ~post:[] (numeric_formula pre) in
    (* At state -1 and n = 1, x = -3/2 avoids both 0 and -2. *)
    assert_equal Covered (verdict "x+1≤0 ∧ 0≤x+n+1" "n=1");
    (* At state -1 and n >= 0, n <= 1 is covered while n >= 2 is not. *)
    assert_equal (Uncovered { exact = true; none_covered = false })
      (verdict "x+1≤0 ∧ 0≤x+n+1" "0≤n");
    (* Requiring x <= -2 pins -2 inside every interval [x, x+n] containing -1. *)
    assert_equal (Uncovered { exact = true; none_covered = true })
      (verdict "x+2≤0 ∧ 0≤x+n+1" "1≤n");
    (* A key available only at fractional n = 1/2 does not cover integer n in [0, 1]. *)
    let frac_post = numeric_formula "2 n=1 ∧ x≤l ∧ l≤x+1" in
    assert_equal (Uncovered { exact = true; none_covered = true })
      (common_result_check
         ~alternatives:[numeric_formula "0≤l ∧ l≤0" @ numeric_formula "x≤l ∧ l≤x+1"]
         ~keys ~witnesses ~admissions:[frac_post]
         ~post:[] (numeric_formula "0≤n ∧ n≤1")));
  "#604: numeric obligations respect witness scope and integer parity" >:: (fun () ->
    let v name = VNam (Int_sort, name) in
    let m, n, k, j = v "m", v "n", v "k", v "j" in
    let q = make_q ~unis:[n; j] [m; n; k; VNam (Num_sort, "x"); j] in
    let nf s = if s = "" then [] else numeric_formula s in
    let specializes premise body =
      let can_elim r w = not (q.uni_v w) && q.cmp_v w r = Right_of in
      specializes_rigid ~max_rows:8192 q ~is_rigid:q.uni_v ~can_elim
        (nf premise) (nf body) in
    assert_bool "chained calls supply the inputs of both packages"
      (not (specializes "0≤n ∧ n≤m ∧ 0≤j ∧ j≤k" "m=0 ∧ k=n"));
    assert_bool "an outer index cannot depend on a hidden index" (specializes "" "m=n");
    assert_bool "a local index can copy a hidden index" (not (specializes "" "k=n"));
    assert_bool "a local alias cannot narrow its source" (specializes "k=n" "k=1");
    assert_bool "a bound follows from the opening" (not (specializes "n≤m" "n≤m"));
    assert_bool "an unrelated flexible parameter may be constrained"
      (not (specializes "n≤1" "m=0"));
    assert_bool "a hidden integer may be odd" (specializes "" "2 k=n");
    assert_bool "a fixed even index has a half" (not (specializes "n=2" "2 k=n"));
    assert_bool "a premise alias cannot escape" (specializes "k=n" "m=k");
    assert_raises (Projection_limit Rows) (fun () ->
        ignore (separate_subst_charged ~charge:(row_charge (Some 0)) q
                  ~apply:false (nf "n≤k ∧ k≤m ∧ k≤j")));
    assert_bool "a fixed local cannot acquire the value of a hidden index"
      (specializes "k=0" "k=n");
    assert_bool "all bounds on a fresh local belong to its projection"
      (not (specializes "" "0≤x ∧ n≤x"));
    assert_bool "a later unrelated witness does not affect scope"
      (not (specializes "j≤0" "n≤x"));
    assert_bool "an integer lower bound admits its endpoint"
      (not (specializes "" "n≤k"));
    assert_bool "two projected regions together cover the premise"
      (not (specializes "" "n≤x ∧ min(x + -2 n, x)≤0"));
    let implies = implies_projected ~max_rows:8192 ~keep_vars:(VarSet.singleton n) in
    assert_bool "projection retains parity" (not (implies [] (nf "2 k=n")));
    assert_bool "an integral definition is enough" (implies [] (nf "k=n+1"));
    assert_bool "a rational half always exists" (implies [] (nf "2 x=n")));
  "#604: package inputs preserve earlier witnesses one opening at a time" >:: (fun () ->
    let v name = VNam (Int_sort, name) in
    let q = make_q ~unis:(List.map v ["n"; "j"; "l"; "i"])
        (List.map v ["n"; "k"; "j"; "m"; "l"; "i"]) in
    let can_elim r w = not (q.uni_v w) && q.cmp_v w r = Right_of in
    let specializes premise body =
      specializes_rigid ~max_rows:8192 q ~is_rigid:q.uni_v ~can_elim
        (numeric_formula premise) (numeric_formula body) in
    assert_bool "three nonconstant output lengths"
      (not (specializes "0≤n ∧ n≤1 ∧ 0≤j ∧ j≤k ∧ 0≤l ∧ l≤m" "k=n ∧ m=j"));
    assert_bool "an unrelated interval has its own witnesses"
      (not (specializes "0≤n ∧ 0≤j ∧ j≤k ∧ 0≤l ∧ l≤i" "k=n"));
    assert_bool "two inputs to the same opening are supplied together"
      (not (specializes "k≤l ∧ l≤m" "k=n ∧ m=n"));
    assert_bool "the last call cannot require a positive intermediate length"
      (specializes "0≤n ∧ n≤1 ∧ 0≤j ∧ j≤k ∧ 1≤l ∧ l≤m" "k=n ∧ m=j"));
  "#604: conflicting numeric extensions do not imply each other" >:: (fun () ->
    let implies = implies_projected ~max_rows:8192 ~keep_vars:VarSet.empty
        (numeric_formula "n=0") in
    assert_bool "visible contradiction" (not (implies (numeric_formula "n=1")));
    assert_bool "contradiction with a private index"
      (not (implies (numeric_formula "n=1 ∧ k=0"))));
  "#128: quantified_clauses_valid handles alternating prefixes and guarded sibling clauses" >:: (fun () ->
    let v name = VNam (Int_sort, name) in
    let vs names = vars_of_list (List.map v names) in
    let nf s = if s = "" then [] else numeric_formula s in
    (* Shape 1: ∀m. ∃k. ∀n. ∃j. (0 <= n <= 2) => m <= k <= m + n. *)
    let post1 = nf "min(j, m + -k)≤0 ∧ min(j, k + -m + -n)≤0 ∧ 1≤j" in
    let prefix1 = [Forall (vs ["m"]); Exists (vs ["k"]); Forall (vs ["n"]); Exists (vs ["j"])] in
    assert_bool "∀m ∃k ∀n ∃j holds with k = m"
      (quantified_clauses_valid ~prefix:prefix1 [nf "0≤n ∧ n≤2", post1]);
    assert_bool "n = -1 leaves no k in [m, m + n]"
      (not (quantified_clauses_valid ~prefix:prefix1 [nf "-1≤n ∧ n≤2", post1]));
    assert_bool "unbounded negative n fails"
      (not (quantified_clauses_valid ~prefix:prefix1 [nf "n≤2", post1]));
    let promoted1 = [Exists (vs ["k"]); Forall (vs ["m"; "n"]); Exists (vs ["j"])] in
    assert_bool "no single k works for every m"
      (not (quantified_clauses_valid ~prefix:promoted1 [nf "0≤n ∧ n≤2", post1]));
    assert_bool "∀m ∃k ∀n. k = m + n is false"
      (not (quantified_clauses_valid
              ~prefix:[Forall (vs ["m"]); Exists (vs ["k"]); Forall (vs ["n"])]
              [nf "0≤n ∧ n≤2", nf "k=m+n"]));
    (* Closed/strict boundary preservation across nested alternations. *)
    assert_bool "outer guard 0 <= m stays factored while k = m witnesses [0, 1]"
      (quantified_clauses_valid
         ~prefix:[Forall (vs ["m"]); Exists (vs ["k"]); Forall (vs ["n"])]
         [nf "0≤m ∧ 0≤n ∧ n≤1", nf "k≤m ∧ m≤k+n"]);
    assert_bool "strictly tighter bound m + 1 <= k + n fails at n = 0"
      (not (quantified_clauses_valid
              ~prefix:[Forall (vs ["m"]); Exists (vs ["k"]); Forall (vs ["n"])]
              [nf "0≤m ∧ 0≤n ∧ n≤1", nf "k≤m ∧ m+1≤k+n"]));
    (* Shape 2: shared outer witness k across guarded sibling arms. *)
    let prefix2 = [Exists (vs ["k"]); Forall (vs ["n1"; "n2"])] in
    let arm1 = nf "n1≤5", nf "k≤5 ∧ n1≤max(k, 3)" in
    let arm2 = nf "n2≤5", nf "k≤5 ∧ n2≤max(k, 3)" in
    assert_bool "k = 5 satisfies both guarded sibling arms"
      (quantified_clauses_valid ~prefix:prefix2 [nf "", nf "k≤5"; arm1; arm2]);
    assert_bool "n2 <= 6 refutes k <= 5 on the second arm"
      (not (quantified_clauses_valid ~prefix:prefix2
              [nf "", nf "k≤5"; arm1; nf "n2≤6", nf "k≤5 ∧ n2≤max(k, 3)"]));
    let inc1 = nf "0≤n1 ∧ n1≤1", nf "n1≤k" in
    let inc2 = nf "0≤n2 ∧ n2≤0", nf "k≤n2" in
    assert_bool "each incompatible arm alone has a witness"
      (quantified_clauses_valid ~prefix:[Exists (vs ["k"]); Forall (vs ["n1"])] [inc1] &&
       quantified_clauses_valid ~prefix:[Exists (vs ["k"]); Forall (vs ["n2"])] [inc2]);
    assert_bool "jointly k >= 1 and k <= 0 is empty"
      (not (quantified_clauses_valid ~prefix:prefix2 [inc1; inc2]));
    (* Combined Shape 1 + Shape 2: ∀m ∃k ∀n1,n2 ∃j1,j2. *)
    let comb_prefix = [Forall (vs ["m"]); Exists (vs ["k"]);
                       Forall (vs ["n1"; "n2"]); Exists (vs ["j1"; "j2"])] in
    let c1 = nf "0≤n1 ∧ n1≤2", nf "min(j1, m + -k)≤0 ∧ min(j1, k + -m + -n1)≤0 ∧ 1≤j1" in
    let c2 = nf "0≤n2 ∧ n2≤3", nf "min(j2, m + -k)≤0 ∧ min(j2, k + -m + -n2)≤0 ∧ 1≤j2" in
    assert_bool "k = m satisfies both arms under ∀m ∃k ∀n1,n2"
      (quantified_clauses_valid ~prefix:comb_prefix [c1; c2]);
    assert_bool "negative n2 refutes combined Shape 1 + Shape 2"
      (not (quantified_clauses_valid ~prefix:comb_prefix
              [c1; nf "-1≤n2 ∧ n2≤3", snd c2]));
    (* Shared late witness under disjoint vs overlapping outer guards. *)
    let late_prefix = [Forall (vs ["m"]); Exists (vs ["k"])] in
    assert_bool "disjoint outer guards let k vary per region"
      (quantified_clauses_valid ~prefix:late_prefix
         [nf "0≤m ∧ m≤4", nf "k=0"; nf "6≤m ∧ m≤10", nf "k=10"]);
    assert_bool "overlapping outer guards fail at m = 5"
      (not (quantified_clauses_valid ~prefix:late_prefix
              [nf "0≤m ∧ m≤6", nf "k=0"; nf "4≤m ∧ m≤10", nf "k=10"]));
    (* Budget and precondition checks. *)
    assert_raises (Projection_limit Rows) (fun () ->
        ignore (quantified_clauses_valid ~max_rows:3 ~prefix:prefix1
                  [nf "0≤n ∧ n≤2", post1]));
    let many_arms =
      "n1=n2 ∧ min(k1, n1)≤0 ∧ min(k2, n2)≤0 ∧ min(k3, n1)≤0 ∧ min(k4, n2)≤0" in
    assert_raises (Projection_limit Rows) (fun () ->
        ignore (quantified_clauses_valid ~max_rows:6
                  ~prefix:[Forall (vs ["n1"; "n2"]); Exists (vs ["k1"; "k2"; "k3"; "k4"])]
                  [nf "", nf many_arms]));
    assert_raises (Invalid_argument "NumQuery.quantified_clauses_valid: admission variable not bound by Forall")
      (fun () ->
        ignore (quantified_clauses_valid ~prefix:[Exists (vs ["k"])] [nf "k≤5", nf "k≤5"]));
    assert_raises (Invalid_argument "NumQuery.quantified_clauses_valid: post variable not bound in prefix")
      (fun () ->
        ignore (quantified_clauses_valid ~prefix:[Forall (vs ["m"])] [nf "0≤m", nf "k≤m"]));
    assert_raises (Invalid_argument "NumQuery.quantified_clauses_valid: overlapping quantifier blocks")
      (fun () ->
        ignore (quantified_clauses_valid ~prefix:[Forall (vs ["m"]); Exists (vs ["m"])] [])));
  "an extremum arm can settle the last private witness" >:: (fun () ->
    let hidden = VarSet.singleton (VNam (Int_sort, "m")) in
    let cells = project_exists ~vars:hidden
        (numeric_formula "m=max(0,k) ∧ min(m+j,l)≤0 ∧ min(j + -m,-l)≤0") in
    assert_equal ~printer:string_of_int 2 (List.length cells);
    List.iter (fun cell ->
        assert_equal ~printer:string_of_int 2 (List.length (List.filter
              (function Subopti _ -> true | _ -> false) cell));
        assert_bool "the projected witness is private"
          (VarSet.is_empty (VarSet.inter hidden (fvs_formula cell)))) cells);
  "a min/max projection can have one linear cell across two arms" >:: (fun () ->
    let vars = VarSet.singleton (VNam (Int_sort, "j")) in
    let project ?(admission=[]) phi =
      project_single_cell ~vars ~admission (numeric_formula phi) in
    let assert_domain expected = function
      | None -> assert_failure "the projection has no single cell"
      | Some cell ->
        let expected = numeric_formula expected in
        assert_bool "the cell implies the expected domain"
          (implies_cnj (satisfiable_exn cell) expected);
        assert_bool "the expected domain implies the cell"
          (implies_cnj (satisfiable_exn expected) cell) in
    assert_domain "i ≤ 5" (project "i ≤ max(j,3) ∧ j ≤ 5");
    assert_domain "-4 ≤ i ∧ i ≤ 3"
      (project "i ≤ j ∧ j ≤ i + 2 ∧ -2 ≤ j ∧ j ≤ 3 ∧ min(j,1 + -j) ≤ 0");
    assert_equal None (project "i ≤ j ∧ j ≤ i + 1/2 ∧ min(j,1 + -j) ≤ 0");
    assert_domain "i ≤ 0"
      (project ~admission:(numeric_formula "i ≤ 1/4")
         "i ≤ j ∧ j ≤ i + 1/2 ∧ min(j,1 + -j) ≤ 0");
    assert_domain "i ≤ 0 ∧ 1 ≤ k"
      (project ~admission:(numeric_formula "1 ≤ k") "j = k ∧ min(i,j) ≤ 0"));
  "projection and cell equivalence use the same row budget" >:: (fun () ->
    let vars = VarSet.singleton (VNam (Int_sort, "j")) in
    let post = numeric_formula "i ≤ j ∧ j ≤ 5" in
    ignore (project_exists ~max_rows:2 ~vars post);
    assert_raises (Projection_limit Rows) (fun () ->
        ignore (project_single_cell ~max_rows:2 ~vars ~admission:[] post)));
  "integer elimination projects equal floor quotients" >:: (fun () ->
    let vars = VarSet.singleton (VNam (Int_sort, "n")) in
    List.iter (fun d ->
        let band = numeric_formula
            (Printf.sprintf "%d k≤n ∧ n≤%d k+%d ∧ %d j≤n ∧ n≤%d j+%d"
               d d (d - 1) d d (d - 1)) in
        let goal = numeric_formula "k=j" in
        let proves = function
          | [cell] -> implies_cnj (satisfiable_exn cell) goal
          | _ -> assert_failure "expected one nonempty projected cell" in
        assert_bool "the rounded projection implies equality over the rationals"
          (proves (project_exists ~round_int:true ~vars band));
        assert_bool "the rational projection admits unequal quotients"
          (not (proves (project_exists ~vars band)))) [2; 4]);
  "integer elimination retains fractional mixed bounds" >:: (fun () ->
    let vars = VarSet.singleton (VNam (Int_sort, "j")) in
    let check premise point = match project_exists ~round_int:true ~vars (numeric_formula premise) with
      | [cell] ->
        assert_bool "the fractional boundary point survives elimination"
          (is_right (satisfiable ~round_int:true (cell @ numeric_formula point)))
      | _ -> assert_failure "expected one nonempty projected cell" in
    check "7/4+x≤j ∧ j≤n" "n=2 ∧ x=1/4";
    check "7/4≤j ∧ j≤x" "x=2";
    check "7/4≤j+x ∧ j+x≤y" "y=7/4 ∧ x=3/4");
  "integer elimination rounds weak and strict bounds in the right direction" >:: (fun () ->
    let checked s = satisfiable ~round_int:true (numeric_formula s) in
    let lower = satisfiable_exn ~round_int:true (numeric_formula "7/4≤n") in
    assert_bool "the normalized state gives the lower bound two"
      (implies_cnj lower (numeric_formula "2≤n"));
    assert_bool "there is no integer in [5/4, 7/4]" (not (is_right (checked "5/4≤n ∧ 4 n≤7")));
    assert_bool "the lower bound rounds to minus one" (is_right (checked "-7/4≤n ∧ n=-1"));
    assert_bool "the upper bound rounds to minus two" (not (is_right (checked "n≤-7/4 ∧ n=-1")));
    assert_bool "the linear relaxation can still miss a parity contradiction"
      (is_right (checked "2 k=2 m+1"));
    let proves premise conclusion =
      implies_cnj ~round_int:true (satisfiable_exn (numeric_formula premise))
        (numeric_formula conclusion) in
    assert_bool "the integer midpoint is at least the lower input"
      (proves "2 m≤i+l ∧ i+l≤2 m+1 ∧ 0≤l ∧ l≤i" "l≤m");
    assert_bool "the strict proof rounds the bounds of its cached premise"
      (proves "1/2≤n ∧ n+k≤7/4" "k≤0");
    assert_bool "a positive fractional value is still possible for x"
      (not (proves "x≤1/2" "x≤0")));
  "integer elimination rounds stored bounds after substitution" >:: (fun () ->
    let first = numeric_formula "z≤n ∧ n≤z+1" in
    let second = numeric_formula "z=2 k+1/2" in
    let old = satisfiable_exn ~round_int:true first in
    let incremental = satisfiable_exn ~round_int:true ~state:old second in
    let batch = satisfiable_exn ~round_int:true (first @ second) in
    let goal = numeric_formula "n=2 k+1" in
    List.iter (fun state ->
        assert_bool "the new equation pins both sides to the same integer"
          (implies_cnj state goal)) [incremental; batch];
    let band = numeric_formula "m≤3 n ∧ 3 n≤m+1" in
    let dividend = numeric_formula "m=3 k+1" in
    let old = satisfiable_exn ~round_int:true band in
    assert_bool "both bounds round inward after the substitution"
      (not (is_right (satisfiable ~round_int:true ~state:old dividend)));
    assert_bool "solving the same conjunction in one batch is also inconsistent"
      (not (is_right (satisfiable ~round_int:true (band @ dividend)))));
  "project private admission witnesses onto shared coordinates" >:: (fun () ->
    let hidden = vars_of_list [VNam (Int_sort, "j"); VNam (Int_sort, "l")] in
    let check domain expected =
      let cells = project_exists ~vars:hidden (numeric_formula domain) in
      let want = numeric_formula expected and impossible = numeric_formula "1<=0" in
      List.iter (fun cell ->
          assert_bool "private variables do not escape"
            (VarSet.is_empty (VarSet.inter hidden (fvs_formula cell)));
          match satisfiable cell with Left _ -> () | Right state ->
            assert_bool "an admitted cell respects every restriction" (implies_cnj state want)) cells;
      assert_bool "the cells cover every legal tuple"
        (not (conditional_satisfiable want (List.map (fun cell -> cell,impossible) cells))) in
    check "i<=2 j ∧ 2 j<=k" "i<=k";
    check "2 j=i ∧ j+j=k" "i=k";
    check "j+l=i ∧ j + -l=k ∧ 0<=j" "0<=i+k";
    check "j=k ∧ min(j+1,1 + -j)<=0" "min(k+1,1 + -k)<=0";
    check "j=max(i,k) ∧ l<=j ∧ j<=l ∧ l<=1" "i<=1 ∧ k<=1";
    check "j+1<=l ∧ l<=j" "1<=0");
  "conditional openings retain strict fractional countermodels" >:: (fun () ->
    let possible pre guards =
      let blocked = numeric_formula "1<=0" in
      conditional_satisfiable (numeric_formula pre)
        (List.map (fun guard -> numeric_formula guard,blocked) guards) in
    assert_bool "some rational is strictly between zero and one half"
      (possible "0<=i ∧ 2 i<=1" ["i<=0";"1<=2 i"]);
    assert_bool "at the common boundary an opening is admitted"
      (not (possible "0<=i ∧ i<=1" ["i<=0";"0<=i"]));
    assert_bool "a failed equality can have either sign"
      (possible "2 i=1" ["i=0"] && possible "2 i=(-1)" ["i=0"]);
    assert_bool "a failed disjunctive inequality violates both sides"
      (possible "i=1" ["min(i,2 + -i)<=0"] &&
       not (possible "i=0" ["min(i,2 + -i)<=0"]));
    List.iter (fun n -> assert_equal (n<>2)
        (possible ("i=" ^ string_of_int n) ["i=max(1,2)"])) [0;1;2;3];
    assert_bool "each opening can choose its own private witness"
      (conditional_satisfiable [] [[],numeric_formula "i=0"; [],numeric_formula "j=1"]));
  "a change of pivot preserves the other equations" >:: (fun () ->
    let input = numeric_formula "n1=n2+n3 ∧ n1=n4+n5 ∧ n2<=n5" in
    let all = fvs_formula input in
    List.iter (fun keep -> List.iter (fun apply ->
      let _, sb, residual = separate_subst q ~keep ~bvs:all ~apply input in
      let output = VarMap.fold (fun v t phi -> Eq (Lin (1,1,v), t, dummy_loc) :: phi)
          sb residual in
      assert_bool "retained equations and bindings imply the original constraints"
        (implies_cnj (satisfiable_exn output) input);
      assert_bool "the separated constraints accept every original solution"
        (implies_cnj (satisfiable_exn input) output)) [false; true])
      [VarSet.empty; fvs_formula (numeric_formula "n1=n3"); all]);
  "an integer pivot with a fractional solution stays an equation" >:: (fun () ->
    let input = numeric_formula "2 k = n ∧ k <= 3" in
    let k = VNam (Int_sort, "k") and n = VNam (Int_sort, "n") in
    let keep = VarSet.singleton n in
    List.iter (fun apply ->
        let _, sb, residual = separate_subst q ~keep ~apply input in
        assert_bool "the substitution does not bind k" (not (VarMap.mem k sb));
        assert_bool "the residual still relates k to n"
          (List.exists (function
               | Eq (a, b, _) -> VarSet.equal (fvs_formula [Eq (a, b, dummy_loc)])
                                   (vars_of_list [k; n])
               | _ -> false) residual))
      [false; true]);
  "#739 residual" >::: (
    let low = string_of_int min_int in
    let v s =
      let sort = if String.contains (var_letters Num_sort) s.[0] then Num_sort else Int_sort in
      VNam (sort,s) in
    let check ?(keep=[]) ?(apply=true) ?image parts =
      (String.concat " and " parts ^ if apply then " applied" else " retained") >:: (fun () ->
          let keep = vars_of_list (List.map v keep) in
          let input = List.concat_map numeric_formula parts in
          let equivalent = TestFixtures.assert_subst_equiv (String.concat " and " parts) input in
          let sb, nsb, rem = separate_subst empty_q ~keep ~apply input in
          assert_bool "no kept variable published" (VarSet.for_all (fun v -> not (VarMap.mem v sb)) keep);
          assert_equal (VarMap.cardinal sb) (VarMap.cardinal nsb);
          equivalent sb rem;
          Option.iter (fun image ->
              let same a b = match flatten ~cmp_v:compare a, flatten ~cmp_v:compare b with
                | Eq_w x, Eq_w y | Leq_w x, Leq_w y -> equal_w ~cmp_v:compare x y
                | _ -> false in
              assert_bool "exact source scale" (List.exists (same (List.hd (numeric_formula image))) rem))
            image;
          let sb', _, rem', kinds = separate_subst_classified empty_q ~keep ~apply input in
          assert_equal rem rem';
          assert_equal (List.filter (function Eq _ -> true | _ -> false) rem) (List.map snd kinds);
          equivalent sb' rem';
          let again, _, residual = separate_subst_charged ~charge:ignore empty_q ~keep ~apply
              (sort_of_subst sb @ rem) in
          equivalent again residual) in
    let half = "1/2 = " ^ low ^ " x" in
    [
      check ~apply:false ~image:half [half];
      check ~image:half [half];
      check ~keep:["i"] ["2/3 i = " ^ low ^ " j"];
      check ~keep:["k"] ["k = 1 ∧ 2/3 k = " ^ low ^ " x"];
      check ~keep:["k"] ["k = 1 ∧ 2/3 k ≤ " ^ low ^ " x"];
      check ~apply:false ["2/3 = " ^ low ^ " y"; "y = x"];
      check ["2/3 = " ^ low ^ " y"; "y = x"];
      check ~apply:false ["2/3 = " ^ low ^ " z"; "y = x ∧ x = z"];
      check ["2/3 = " ^ low ^ " z"; "y = x ∧ x = z"];
      check ~image:("1/4 = " ^ low ^ " x") ["1/2 = " ^ low ^ " y"; "y = 2 x"];
      check ["y = x ∧ 1/2 ≤ " ^ low ^ " x ∧ " ^ low ^ " x ≤ 1/2"];
      check ["y = x ∧ 1/2 ≤ " ^ low ^ " x ∧ " ^ low ^ " y ≤ 1/2"];
      check ~keep:["k"] ~image:("1/2 k + 1 ≤ " ^ low ^ " x")
        ["k = 1 ∧ l = 1 ∧ 1/2 k + l ≤ " ^ low ^ " x"];
      check ~keep:["k";"l"] ["k = 1 ∧ l = k + 1 ∧ 1/3 l = " ^ low ^ " x"];
      check ["y = -2 x ∧ 1/2 ≤ " ^ low ^ " y"];
      check ["y = 1 ∧ 1/2 x ≤ " ^ low ^ " y"];
      check ["z = x - y ∧ 1/2 ≤ " ^ low ^ " z"];
      check ~keep:["x";"y"] ~image:("1/4 + " ^ low ^ " y ≤ " ^ low ^ " x")
        ["z = 2 x - 2 y ∧ 1/2 ≤ " ^ low ^ " z"];
      check ~keep:["x";"y"] ~apply:false ~image:("1/2 ≤ " ^ low ^ " z")
        ["z = 2 x - 2 y ∧ 1/2 ≤ " ^ low ^ " z"];
      check ~keep:["x";"y"] ~image:("1/4 + " ^ low ^ " y ≤ " ^ string_of_int (min_int / 2) ^ " x")
        ["z = 2 x - 2 y ∧ 1/2 + " ^ low ^ " x ≤ " ^ low ^ " z"];
      check ~image:("1/4 x ≤ " ^ low) ["y = 2 ∧ 1/2 x ≤ " ^ low ^ " y"];
      check ["y = 0 ∧ 1/2 x + " ^ low ^ " y ≤ " ^ low ^ " z"];
    ]);
  "#1030 recovery" >::: (
    let low = string_of_int min_int and high = string_of_int max_int in
    let k61 = string_of_int (-(min_int / 2)) and k60 = string_of_int (-(min_int / 4)) in
    let flat s = match flatten_formula ~cmp_v:compare (numeric_formula s) with
      | [Eq_w w] -> true, w
      | [Leq_w w] -> false, w
      | _ -> assert_failure ("expected one comparison: " ^ s) in
    (* Asserting the result itself shows which check refused, where the
       overflow raised later by separation would not. *)
    let detail ?(solved = true) cnj candidate =
      let equ, (vars, _, _ as row) = flat candidate in
      let eqs, _, _, _ =
        if solved then solve ~cnj ~cmp_v:compare ~cmp_w:(order_rows compare) (fun _ -> false)
        else empty_state in
      source_scale_detail ~cmp_v:compare cnj eqs ~equ
        (mult Num.(!/1 // abs_num (snd (List.hd vars))) row) in
    let rec orders = function
      | [] -> [[]]
      | cnj ->
        List.concat_map (fun a ->
            List.map (fun rest -> a :: rest) (orders (List.filter (fun b -> b != a) cnj)))
          cnj in
    (* Pruning and abduction consult the conjunction with no solved state. *)
    let outcomes source image =
      List.concat_map (fun cnj -> [detail cnj image; detail ~solved:false cnj image])
        (orders (numeric_formula source)) in
    let recovers name source image =
      name >:: (fun () ->
          let equ, expected = flat image in
          let same = equal_w ~cmp_v:compare in
          let rows = List.map (function
              | Scale_recovered w -> w
              | Scale_miss -> assert_failure "missed"
              | Scale_blocked _ -> assert_failure "blocked") (outcomes source image) in
          let first = List.hd rows in
          assert_bool "the source's scale"
            (same expected first || equ && same expected (mult !/(-1) first));
          assert_bool "one row, with one orientation, for every order"
            (List.for_all (same first) rows)) in
    let misses name source image =
      name >:: (fun () ->
          List.iter (function
              | Scale_miss -> ()
              | Scale_recovered _ -> assert_failure "recovered"
              | Scale_blocked _ -> assert_failure "blocked") (outcomes source image)) in
    let half = "1/2 = " ^ low ^ " z" in
    let quarter = "1/4 + " ^ low ^ " y = " ^ low ^ " x" in
    let cycle = "z ≤ w ∧ w ≤ 2 x - 2 y ∧ 2 x - 2 y ≤ z" in
    (* Two rows that pin [v] to a constant through a slack variable. *)
    let pin v slack c = v ^ " + " ^ slack ^ " = " ^ c ^ " ∧ " ^ v ^ " - " ^ slack ^ " = " ^ c in
    let third = "1/3 = " ^ low ^ " x" in
    let assembled = "y = " ^ k61 ^ " x ∧ " ^ pin "y" "z" "-1/6" in
    [
      recovers "assembled constant" (assembled ^ " ∧ " ^ k61 ^ "/3 = " ^ low ^ " y") third;
      recovers "displaced zero" ("z = 0 ∧ y = 4 x + z ∧ 4/3 + z = " ^ low ^ " y") third;
      recovers "three-step cycle" (cycle ^ " ∧ " ^ half) quarter;
      recovers "four-step cycle"
        ("z ≤ z1 ∧ z1 ≤ w ∧ w ≤ 2 x - 2 y ∧ 2 x - 2 y ≤ z ∧ " ^ half) quarter;
      recovers "differently scaled cycle"
        ("2 z ≤ w ∧ w ≤ 4 x - 4 y ∧ x - y ≤ 1/2 z ∧ " ^ half) quarter;
      recovers "cancelling combination that is not a chain"
        ("z ≤ 2 x - 2 y + w ∧ z ≤ 2 x - 2 y - w ∧ 2 x - 2 y ≤ z ∧ " ^ half) quarter;
      recovers "opposite bounds through a cycle"
        (cycle ^ " ∧ 1/2 ≤ " ^ low ^ " z ∧ " ^ low ^ " z ≤ 1/2") quarter;
      recovers "one bound through a cycle"
        (cycle ^ " ∧ 1/2 ≤ " ^ low ^ " z") ("1/4 + " ^ low ^ " y ≤ " ^ low ^ " x");
      recovers "opposite bounds on pinned coordinates"
        ("y = 2 y1 ∧ " ^ assembled ^ " ∧ " ^ k61 ^ "/3 ≤ " ^ low ^ " y ∧ " ^
         low ^ " y1 ≤ " ^ k60 ^ "/3") third;
      recovers "surviving mark beside cancelled marks"
        ("z = 2 x - 2 y ∧ w = 2 y - 2 x ∧ z1 = 2 x1 ∧ 1/2 i = " ^
         low ^ " z + " ^ low ^ " w + " ^ low ^ " z1") ("1/4 i = " ^ low ^ " x1");
      recovers "source equations in opposite orientations"
        ("z = 2 x - 2 y ∧ z = 2 w ∧ " ^ half ^ " ∧ " ^ low ^ " w = 1/4") quarter;
      (* The rows fix both [x] and [y], so [min_int] could stand at either.
         Only at [x] does the other coefficient split into two integers. *)
      recovers "smaller entry fits where the larger does not"
        ("z = 1/2 ∧ w = 1/2 ∧ w = 2 y ∧ z + w = x + 2 y ∧ 1/2 + " ^ low ^ " z + " ^ high ^ " w = 0")
        ("1/2 + " ^ low ^ " x + " ^ high ^ " y + " ^ high ^ " y = 0");
      recovers "unsplit row wins over one with twice min_int"
        ("z = 4 y ∧ " ^ low ^ " x + " ^ string_of_int (min_int / 2) ^ " z = 1/2 ∧ " ^
         string_of_int (min_int / 2) ^ " x + " ^ low ^ " y = 1/4")
        (string_of_int (min_int / 2) ^ " x + " ^ low ^ " y = 1/4");
      misses "open chain" ("z ≤ w ∧ w ≤ 2 x - 2 y ∧ " ^ half) quarter;
      misses "cycle with slack"
        ("z ≤ w ∧ w ≤ 2 x - 2 y + 1 ∧ 2 x - 2 y ≤ z ∧ " ^ half) quarter;
      misses "source and candidate pinned by separate rows"
        (pin "w" "w1" "-1/6" ^ " ∧ " ^ pin "x" "x1" "-1/6" ^ " ∧ " ^ k61 ^ "/3 = " ^ low ^ " w")
        (k61 ^ "/3 = " ^ low ^ " x");
      misses "one bound cannot witness an equation through a cycle"
        (cycle ^ " ∧ 1/2 ≤ " ^ low ^ " z ∧ " ^ high ^ " x - " ^ high ^ " y = -x + y - 1/4")
        quarter;
      misses "one bound cannot witness an equation on pinned coordinates"
        (assembled ^ " ∧ " ^ k61 ^ "/3 ≤ " ^ low ^ " y") third;
      misses "two bounds in one direction cannot witness an equation"
        ("z = 2 x - 2 y ∧ z = 2 w ∧ 1/2 ≤ " ^ low ^ " z ∧ 1/4 ≤ " ^ low ^ " w") quarter;
      misses "a repeated bound on a pinned coordinate has one direction"
        (assembled ^ " ∧ " ^ k61 ^ "/3 ≤ " ^ low ^ " y ∧ " ^ k61 ^ "/3 ≤ " ^ low ^ " y") third;
      (* The rows imply the equation already, and fix both bounds without
         the candidate, so nothing gives the bounds a direction. *)
      recovers "bounds on separately pinned coordinates"
        ("y = 2 y1 ∧ " ^ assembled ^ " ∧ " ^ k61 ^ "/3 ≤ " ^ low ^ " y ∧ " ^
         k60 ^ "/3 ≤ " ^ low ^ " y1") third;
      misses "opposite direction of a bound"
        (cycle ^ " ∧ 1/2 ≤ " ^ low ^ " z") (low ^ " x ≤ 1/4 + " ^ low ^ " y");
      misses "mark lost when the source's own terms combine"
        ("z = 2 x ∧ w + z = 0 ∧ 1/2 - z = " ^ low ^ " z + w") ("1/4 = " ^ low ^ " x");
      misses "source out of range before replacement"
        ("z = 2 x ∧ w = 0 ∧ 1/2 - 2 w = " ^ low ^ " z + " ^ high ^ " w") ("1/4 = " ^ low ^ " x");
      misses "perturbed mark through a cycle"
        (cycle ^ " ∧ 1/2 - 2 x + 2 y = " ^ low ^ " z")
        ("1/2 - 2 x + 2 y = " ^ low ^ " x + " ^ low ^ " x - " ^ low ^ " y - " ^ low ^ " y");
      misses "perturbed mark beside redundant rows"
        ("z = 2 x - 2 y ∧ x - y + w = -1/10 ∧ x - y - w = -1/10 ∧ " ^
         high ^ "/5 - 2 x + 2 y = " ^ low ^ " z")
        (k61 ^ "/5 = " ^ low ^ " x - " ^ low ^ " y");
      misses "cancelled marks beside redundant rows"
        ("z = 2 x - 2 y ∧ w = 2 y - 2 x ∧ " ^ pin "i" "z1" "1/6" ^ " ∧ " ^
         high ^ " i = -i + " ^ k61 ^ "/3 + " ^ low ^ " z + " ^ low ^ " w")
        (high ^ " i + i = " ^ k61 ^ "/3");
      "tight inequalities past the row limit leave equations in use" >:: (fun () ->
          let v s = Lin (1, 1, VNam (Num_sort, s)) in
          let q = v "a" in
          let fan = List.concat (List.init 100 (fun n ->
              [Leq (v (Printf.sprintf "l%d" n), q, dummy_loc);
               Leq (q, v (Printf.sprintf "r%d" n), dummy_loc)])) in
          let outcome binding = detail (numeric_formula (binding ^ " ∧ " ^ half) @ fan) quarter in
          assert_bool "an equation still binds"
            (match outcome "z = 2 x - 2 y" with Scale_recovered _ -> true | _ -> false);
          assert_bool "a cycle does not"
            (outcome cycle = Scale_miss));
      "the row limit falls in one place for every order of the bounds" >:: (fun () ->
          let v s = Lin (1, 1, VNam (Num_sort, s)) in
          let q = v "a" in
          let lower = List.init 100 (fun n -> Leq (v (Printf.sprintf "l%d" n), q, dummy_loc)) in
          (* The tightest of these bounds makes the others redundant. *)
          let upper = List.init 100 (fun n -> Leq (q, Add [v "r"; Cst (n, 1)], dummy_loc)) in
          let cnj = numeric_formula (cycle ^ " ∧ " ^ half) in
          List.iter (fun bounds ->
              assert_bool "the cycle still binds"
                (match detail ~solved:false (cnj @ bounds) quarter with
                 | Scale_recovered _ -> true | _ -> false))
            [lower @ upper; lower @ List.rev upper; List.rev upper @ lower; upper @ lower]);
    ]);
  "#959 residual" >::: (
    let low = string_of_int min_int in
    let half_low = string_of_int (min_int / 2) in
    let high = string_of_int max_int in
    let v s =
      let sort = if String.contains (var_letters Num_sort) s.[0] then Num_sort else Int_sort in
      VNam (sort, s) in
    let check_eq name ?(keep = []) ~image parts =
      name >:: (fun () ->
          let keep = vars_of_list (List.map v keep) in
          let input = List.concat_map numeric_formula parts in
          let equivalent = TestFixtures.assert_subst_equiv name input in
          let expected = List.hd (numeric_formula image) in
          let same a b = match flatten ~cmp_v:compare a, flatten ~cmp_v:compare b with
            | Eq_w x, Eq_w y ->
              equal_w ~cmp_v:compare x y || equal_w ~cmp_v:compare x (mult !/(-1) y)
            | Leq_w x, Leq_w y -> equal_w ~cmp_v:compare x y
            | _ -> false in
          List.iter (fun apply ->
              let sb, nsb, rem = separate_subst empty_q ~keep ~apply input in
              assert_bool "no kept variable published"
                (VarSet.for_all (fun u -> not (VarMap.mem u sb)) keep);
              assert_equal (VarMap.cardinal sb) (VarMap.cardinal nsb);
              equivalent sb rem;
              assert_bool "exact source scale" (List.exists (same expected) rem);
              let sb', _, rem', kinds = separate_subst_classified empty_q ~keep ~apply input in
              assert_equal rem rem';
              assert_equal (List.filter (function Eq _ -> true | _ -> false) rem)
                (List.map snd kinds);
              equivalent sb' rem';
              let again, _, residual = separate_subst_charged ~charge:ignore empty_q ~keep ~apply
                  (sort_of_subst sb @ rem) in
              equivalent again residual)
            [false; true]) in
    let check_refused name ?(keep = []) parts =
      name >:: (fun () ->
          let keep = vars_of_list (List.map v keep) in
          let input = List.concat_map numeric_formula parts in
          List.iter (fun apply ->
              TestFixtures.assert_overflow
                (fun () -> ignore (separate_subst empty_q ~keep ~apply input)))
            [false; true]) in
    [
      check_eq "unit affine equation"
        ~image:("1/2 + " ^ low ^ " y = " ^ low ^ " x")
        ["z = x - y ∧ 1/2 = " ^ low ^ " z"];
      check_eq "unit affine equation keep x y" ~keep:["x"; "y"]
        ~image:("1/2 + " ^ low ^ " y = " ^ low ^ " x")
        ["z = x - y ∧ 1/2 = " ^ low ^ " z"];
      check_eq "unit affine opposite bounds"
        ~image:("1/2 + " ^ low ^ " y = " ^ low ^ " x")
        ["z = x - y ∧ 1/2 ≤ " ^ low ^ " z ∧ " ^ low ^ " z ≤ 1/2"];
      check_eq "unit affine opposite bounds keep x y" ~keep:["x"; "y"]
        ~image:("1/2 + " ^ low ^ " y = " ^ low ^ " x")
        ["z = x - y ∧ 1/2 ≤ " ^ low ^ " z ∧ " ^ low ^ " z ≤ 1/2"];
      check_eq "doubled affine equation"
        ~image:("1/4 + " ^ low ^ " y = " ^ low ^ " x")
        ["z = 2 x - 2 y ∧ 1/2 = " ^ low ^ " z"];
      check_eq "doubled affine equation keep x y" ~keep:["x"; "y"]
        ~image:("1/4 + " ^ low ^ " y = " ^ low ^ " x")
        ["z = 2 x - 2 y ∧ 1/2 = " ^ low ^ " z"];
      check_eq "doubled affine opposite bounds"
        ~image:("1/4 + " ^ low ^ " y = " ^ low ^ " x")
        ["z = 2 x - 2 y ∧ 1/2 ≤ " ^ low ^ " z ∧ " ^ low ^ " z ≤ 1/2"];
      check_eq "doubled affine opposite bounds keep x y" ~keep:["x"; "y"]
        ~image:("1/4 + " ^ low ^ " y = " ^ low ^ " x")
        ["z = 2 x - 2 y ∧ 1/2 ≤ " ^ low ^ " z ∧ " ^ low ^ " z ≤ 1/2"];
      check_eq "asymmetric affine equation" ~keep:["x"; "y"]
        ~image:("1/4 + " ^ low ^ " y = " ^ half_low ^ " x")
        ["z = x - 2 y ∧ 1/2 = " ^ low ^ " z"];
      check_eq "two-sided affine binding" ~keep:["x"; "y"]
        ~image:("1/4 + " ^ low ^ " y = " ^ low ^ " x")
        ["z + 2 y = 2 x ∧ 1/2 = " ^ low ^ " z"];
      check_eq "reversed bound order" ~keep:["x"; "y"]
        ~image:("1/4 + " ^ low ^ " y = " ^ low ^ " x")
        ["z = 2 x - 2 y ∧ " ^ low ^ " z ≤ 1/2 ∧ 1/2 ≤ " ^ low ^ " z"];
      check_eq "chained affine bindings" ~keep:["x"; "y"]
        ~image:("1/4 + " ^ low ^ " y = " ^ low ^ " x")
        ["z = w - y ∧ w = 2 x - y ∧ 1/2 = " ^ low ^ " z"];
      check_eq "non-constant fractional source" ~keep:["w"; "x"; "y"]
        ~image:("1/4 w + " ^ low ^ " y = " ^ low ^ " x")
        ["z = 2 x - 2 y ∧ 1/2 w = " ^ low ^ " z"];
      check_eq "alias survives fitting solved constant"
        ~image:("1/3 = " ^ low ^ " x")
        ["y = 4 x ∧ 4/3 = " ^ low ^ " y"];
      check_eq "alias survives redundant root equation"
        ~image:("1/4 = " ^ low ^ " x")
        ["y = 2 x ∧ 1/2 = " ^ low ^ " y ∧ " ^ string_of_int (max_int - 1) ^ " x + y = -1/4"];
      check_eq "alias survives redundant root equation first"
        ~image:("1/4 = " ^ low ^ " x")
        [string_of_int (max_int - 1) ^ " x + y = -1/4 ∧ y = 2 x ∧ 1/2 = " ^ low ^ " y"];
      check_eq "multi-term binding survives redundant root equation" ~keep:["x"; "y"]
        ~image:("1/4 + " ^ low ^ " y = " ^ low ^ " x")
        ["z = 2 x - 2 y ∧ 1/2 = " ^ low ^ " z ∧ " ^
         string_of_int (max_int - 1) ^ " x + z = " ^ string_of_int (max_int - 1) ^ " y - 1/4"];
      check_eq "multi-term binding survives redundant root equation first" ~keep:["x"; "y"]
        ~image:("1/4 + " ^ low ^ " y = " ^ low ^ " x")
        [string_of_int (max_int - 1) ^ " x + z = " ^ string_of_int (max_int - 1) ^ " y - 1/4 ∧ " ^
         "z = 2 x - 2 y ∧ 1/2 = " ^ low ^ " z"];
      check_eq "alias survives redundant constant binding"
        ~image:("1/3 = " ^ low ^ " x")
        ["y = 4 x ∧ 4/3 = " ^ low ^ " y ∧ y = -1/" ^ string_of_int (-(min_int / 4) * 3)];
      check_eq "alias above the height of a redundant constant"
        ~image:("268435456/2147483649 = " ^ low ^ " x")
        ["y = 8589934592 x ∧ 2305843009213693952/2147483649 = " ^ low ^
         " y ∧ y = -1/4294967298"];
      check_eq "alias survives constant reached through an intermediate binding"
        ~image:("1/3 = " ^ low ^ " x")
        ["x3 = x ∧ y = 4 x ∧ y + x3 - x = -1/" ^ string_of_int (-(min_int / 4) * 3) ^
         " ∧ 4/3 = " ^ low ^ " y"];
      check_eq "opposite affine bounds witness binding" ~keep:["x"; "y"]
        ~image:("1/4 + " ^ low ^ " y = " ^ low ^ " x")
        ["z ≤ 2 x - 2 y ∧ 2 x - 2 y ≤ z ∧ 1/2 = " ^ low ^ " z"];
      check_eq "differently scaled opposite affine bounds witness binding" ~keep:["x"; "y"]
        ~image:("1/4 + " ^ low ^ " y = " ^ low ^ " x")
        ["z ≤ 2 x - 2 y ∧ x - y ≤ 1/2 z ∧ 1/2 = " ^ low ^ " z"];
      "integer-summand equation fallback stays publishable" >:: (fun () ->
          let keep = vars_of_list (List.map v ["x1"; "x2"; "x3"]) in
          let input = numeric_formula
              ("z = " ^ low ^ " x1 + 1/2 w + " ^ high ^ " y ∧ w = 2 x3 ∧ y = 2 x2") in
          let equivalent = TestFixtures.assert_subst_equiv "integer-summand fallback" input in
          List.iter (fun apply ->
              let sb, _, rem = separate_subst empty_q ~keep ~apply input in
              equivalent sb rem)
            [false; true]);
      check_eq "split candidate survives oversized source image" ~keep:["z"; "x1"; "x2"; "x3"]
        ~image:("z = " ^ half_low ^ " x1 + x3 + " ^ high ^ " x2 + " ^ high ^ " x2")
        ["2 z = " ^ low ^ " x1 + 1/2 w + " ^ high ^ " y ∧ w = 4 x3 ∧ y = 4 x2"];
      check_eq "constant assembled from two affine rows"
        ~image:("1/3 = " ^ low ^ " x")
        ["y = 2305843009213693952 x ∧ 2305843009213693952/3 = " ^ low ^
         " y ∧ y + z = -1/6 ∧ y - z ≤ -1/6 ∧ -1/6 ≤ y - z"];
      check_eq "solved zero displaced by an affine pivot"
        ~image:("1/3 = " ^ low ^ " x")
        ["z = 0 ∧ y = 4 x + z ∧ 4/3 + z = " ^ low ^ " y"];
      check_eq "#1030 three-step cycle witnesses binding" ~keep:["x"; "y"]
        ~image:("1/4 + " ^ low ^ " y = " ^ low ^ " x")
        ["z ≤ w ∧ w ≤ 2 x - 2 y ∧ 2 x - 2 y ≤ z ∧ 1/2 = " ^ low ^ " z"];
      "cancelling nonlinear bindings survive affine recovery" >:: (fun () ->
          let keep = vars_of_list (List.map v ["x"; "y"]) in
          let input = numeric_formula
              ("z = x + y*y ∧ w = y*y ∧ 1/2 + " ^ low ^ " w ≤ " ^ low ^ " z") in
          let sb, _, rem = separate_subst empty_q ~keep ~apply:true input in
          let expected = List.hd (numeric_formula ("1/2 ≤ " ^ low ^ " x")) in
          let same a b = match flatten ~cmp_v:compare a, flatten ~cmp_v:compare b with
            | Leq_w x, Leq_w y -> equal_w ~cmp_v:compare x y
            | _ -> false in
          assert_bool "recovers 1/2 <= min_int x" (List.exists (same expected) rem);
          TestFixtures.assert_subst_equiv "cancelling nonlinear bindings" input sb rem);
      "implies_projected stays inconclusive on blocked fractional reconstruction" >:: (fun () ->
          let keep_vars = vars_of_list (List.map v ["x"; "y"]) in
          let goal = numeric_formula ("z = 2 x - 2 y ∧ 1/" ^ high ^ " = " ^ low ^ " z") in
          assert_bool "implies_projected returns false rather than raising NoAnswer"
            (not (NumQuery.implies_projected ~max_rows:8192 ~keep_vars [] goal)));
      check_refused "unpublishable doubled denominator equation"
        ["z = 2 x - 2 y ∧ 1/" ^ high ^ " = " ^ low ^ " z"];
      check_refused "unpublishable doubled denominator equation keep x y" ~keep:["x"; "y"]
        ["z = 2 x - 2 y ∧ 1/" ^ high ^ " = " ^ low ^ " z"];
      check_refused "unpublishable doubled denominator opposite bounds" ~keep:["x"; "y"]
        ["z = 2 x - 2 y ∧ 1/" ^ high ^ " ≤ " ^ low ^ " z ∧ " ^ low ^ " z ≤ 1/" ^ high];
      check_refused "unpublishable affine constant offset" ~keep:["x"; "y"]
        ["z = 2 x - 2 y + 1 ∧ 1/2 = " ^ low ^ " z"];
    ]);
  "separate_subst retains an equation when its solved RHS exceeds max_int" >:: (fun () ->
    let i = VNam (Int_sort, "i") and j = VNam (Int_sort, "j") in
    let offset = string_of_int min_int in
    List.iter (fun (source, keep) ->
        let input = numeric_formula source in
        List.iter (fun apply ->
            let _, sb, residual =
              separate_subst q ~bvs:(vars_of_list [i; j]) ~keep ~apply input in
            assert_bool "the equation stays out of the substitution" (VarMap.is_empty sb);
            assert_equal ~printer:string_of_int 1 (List.length residual);
            assert_bool "the residual implies the input"
              (implies_cnj (satisfiable_exn residual) input);
            assert_bool "the input implies the residual"
              (implies_cnj (satisfiable_exn input) residual))
          [false; true])
      ["i + " ^ offset ^ " = j", VarSet.singleton j;
       "j*k + " ^ offset ^ " = i", VarSet.empty]);
  "separate_subst repivots through oversized intermediate coefficients" >:: (fun () ->
    let c = max_int - max_int mod 3 in
    let input = numeric_formula
        (Printf.sprintf "z1 = x + -y + -w + -%d ∧ z2 = y + -2 x ∧ z3 = w + -y" c) in
    let bvs = vars_of_list (List.map (fun name -> VNam (Num_sort, name))
                              ["z1"; "z2"; "z3"]) in
    let _, sb, residual = separate_subst q ~bvs ~apply:true input in
    assert_equal ~printer:string_of_int 3 (VarMap.cardinal sb);
    assert_equal ~printer:string_of_int 0 (List.length residual);
    let output = VarMap.fold (fun v t phi -> Eq (Lin (1,1,v), t, dummy_loc) :: phi)
        sb residual in
    assert_bool "the substitution implies the input"
      (implies_cnj (satisfiable_exn output) input);
    assert_bool "the input implies the substitution"
      (implies_cnj (satisfiable_exn input) output));
  "separate_subst preserves integer aliases across mixed 2 y = n equations" >:: (fun () ->
    let assert_well_sorted sb =
      VarMap.iter (fun v t ->
          assert_bool (Format.asprintf "ill-sorted binding %s := %a" (var_str v) pr_term t)
            (subsort (term_sort t) (var_sort v))) sb in
    let assert_equivalent input sb residual =
      let output = VarMap.fold (fun v t phi -> Eq (Lin (1,1,v), t, dummy_loc) :: phi)
          sb residual in
      assert_bool "output implies input" (implies_cnj (satisfiable_exn output) input);
      assert_bool "input implies output" (implies_cnj (satisfiable_exn input) output) in
    (* 1. Repivoting must leave an integer variable free of a rational RHS. *)
    let y = VNam (Num_sort, "y") and i = VNam (Int_sort, "i")
    and n = VNam (Int_sort, "n") and m = VNam (Int_sort, "m") in
    let input1 = numeric_formula "2 y = n ∧ i = n ∧ m = n ∧ y <= 2" in
    List.iter (fun apply ->
        let _, sb, residual = separate_subst q ~bvs:(vars_of_list [y; i; n]) ~apply input1 in
        assert_well_sorted sb;
        assert_equivalent input1 sb residual;
        assert_bool "y is eliminated in terms of the integer representative" (VarMap.mem y sb);
        let eliminated_ints = List.filter (fun v -> VarMap.mem v sb) [i; n; m] in
        assert_equal ~printer:string_of_int 2 (List.length eliminated_ints))
      [false; true];
    (* 2. Even when y is kept, integer aliases recover against one retained 2 y equation. *)
    let input2 = numeric_formula "n = 2 y ∧ i = 2 y ∧ m = 2 y + 1" in
    List.iter (fun apply ->
        let _, sb, residual = separate_subst q ~keep:(VarSet.singleton y) ~apply input2 in
        assert_well_sorted sb;
        assert_equivalent input2 sb residual;
        let eliminated_ints = List.filter (fun v -> VarMap.mem v sb) [i; n; m] in
        assert_equal ~printer:string_of_int 2 (List.length eliminated_ints);
        assert_equal ~printer:string_of_int 1 (List.length residual))
      [false; true];
    (* 3. Integer aliases sharing a fractional integer RHS recover against one representative. *)
    let k = VNam (Int_sort, "k") and j = VNam (Int_sort, "j") in
    let input3 = numeric_formula "2 k = n ∧ 2 m = n ∧ 2 j = n + 2" in
    List.iter (fun apply ->
        let _, sb, residual = separate_subst q ~keep:(VarSet.singleton n) ~apply input3 in
        assert_well_sorted sb;
        assert_equivalent input3 sb residual;
        let eliminated_ints = List.filter (fun v -> VarMap.mem v sb) [k; m; j] in
        assert_equal ~printer:string_of_int 2 (List.length eliminated_ints);
        assert_equal ~printer:string_of_int 1 (List.length residual))
      [false; true];
    (* 4. no_csts with a kept rational equal to 0 does not bind an integer variable to it. *)
    let x = VNam (Num_sort, "x") in
    let input4 = numeric_formula "x = 0 ∧ n = 0" in
    let _, sb, residual =
      separate_subst q ~no_csts:true ~keep:(VarSet.singleton x) ~apply:true input4 in
    assert_well_sorted sb;
    assert_equivalent input4 sb residual;
    assert_bool "n is not bound to rational x" (not (VarMap.mem n sb));
    (* 5. Recovery keeps defining equations for excluded universal/avoided variables. *)
    let rank v = if v = y then 0 else if v = i then 1 else 2 in
    let q_uni_n = {
      q with
      uni_v = (fun v -> v = n);
      cmp_v = (fun a b ->
          if a = b then Same_quant
          else if rank a < rank b then Left_of else Right_of);
    } in
    let input5 = numeric_formula "i = 2 y ∧ n = 2 y" in
    let _, sb, residual =
      separate_subst q_uni_n ~keep_uni:false ~apply:true input5 in
    assert_well_sorted sb;
    assert_bool "universal n is not dropped into sb" (not (VarMap.mem n sb));
    assert_equivalent input5 sb residual;
    (* 6. Excluded sort-valid bindings (avoid or universal with keep_uni=false)
       keep their defining equations in the residual instead of vanishing. *)
    let input6 = numeric_formula "2 y = n" in
    List.iter (fun apply ->
        let _, sb, residual =
          separate_subst q ~avoid:(VarSet.singleton y) ~bvs:(VarSet.singleton y)
            ~apply input6 in
        assert_well_sorted sb;
        assert_bool "avoided y is not bound in sb" (not (VarMap.mem y sb));
        assert_equivalent input6 sb residual)
      [false; true];
    let q_uni_y = { q with uni_v = (fun v -> v = y) } in
    List.iter (fun apply ->
        let _, sb, residual =
          separate_subst q_uni_y ~keep_uni:false ~bvs:(VarSet.singleton y)
            ~apply input6 in
        assert_well_sorted sb;
        assert_bool "universal y is not bound in sb" (not (VarMap.mem y sb));
        assert_equivalent input6 sb residual)
      [false; true]);
  "instance_opening and cycle_alias refuse fractional integer witnesses" >:: (fun () ->
    let k = VNam (Int_sort, "k") and y = VNam (Num_sort, "y") in
    let open_with hidden s =
      instance_opening ~premise:(numeric_formula "0<=n") ~hidden:(VarSet.singleton hidden)
        (numeric_formula s) dummy_loc in
    assert_equal None (open_with k "2 k = n ∧ 0<=k");
    assert_bool "rational witness accepts 2 y = n"
      (Option.is_some (open_with y "2 y = n ∧ 0<=y"));
    assert_bool "integer witness accepts k = 2 n"
      (Option.is_some (open_with k "k = 2 n ∧ 0<=k"));
    assert_equal None (open_with k "1/2 n <= k ∧ -1/2 n <= k");
    assert_bool "rational abs accepts 1/2 n"
      (Option.is_some (open_with y "1/2 n <= y ∧ -1/2 n <= y"));
    assert_bool "integer abs accepts n"
      (Option.is_some (open_with k "n <= k ∧ -n <= k"));
    (* Chained affine definition simplifies 2 y = n ∧ k = 2 y to k := n. *)
    assert_bool "chained affine witness simplifies k = 2 y to k = n"
      (Option.is_some
         (instance_opening ~premise:(numeric_formula "0<=n")
            ~hidden:(vars_of_list [y; k])
            (numeric_formula "2 y = n ∧ k = 2 y ∧ 0<=k") dummy_loc));
    let alias hidden s =
      cycle_alias ~premise:(numeric_formula "0<=n ∧ n<=4") ~hidden:(VarSet.singleton hidden)
        (numeric_formula s) dummy_loc in
    assert_bool "integer alias refuses 2 k = n" (not (alias k "2 k = n"));
    assert_bool "integer alias refuses 2 k <= n ∧ n <= 2 k" (not (alias k "2 k <= n ∧ n <= 2 k"));
    assert_bool "integer alias refuses 2 k <= 1 ∧ 1 <= 2 k" (not (alias k "2 k <= 1 ∧ 1 <= 2 k"));
    assert_bool "rational alias accepts 2 y = n" (alias y "2 y = n");
    assert_bool "integer alias accepts k = n + 1" (alias k "k = n + 1");
    (* Two-sided integer bounds with an all-integer lower or upper side project exactly. *)
    assert_bool "integer alias accepts bounded affine k in [n, n + 1]"
      (alias k "n <= k ∧ k <= n + 1");
    assert_bool "integer alias accepts multi-lower bounded k in [max(0, n), n + 1]"
      (alias k "0 <= k ∧ n <= k ∧ k <= n + 1");
    assert_bool "integer alias accepts rational lower bound with integer upper bound"
      (cycle_alias ~premise:(numeric_formula "0<=x ∧ x<=n")
         ~hidden:(VarSet.singleton k)
         (numeric_formula "x <= k ∧ k <= n") dummy_loc);
    assert_bool "integer alias refuses rational squeeze x <= k <= x"
      (not (cycle_alias ~premise:(numeric_formula "0<=x ∧ x<=1")
              ~hidden:(VarSet.singleton k)
              (numeric_formula "x <= k ∧ k <= x") dummy_loc));
    (* Eliminating rational hidden intermediates uncovers exact integer bounds. *)
    assert_bool "rational hidden intermediate projects before integer elimination"
      (cycle_alias ~premise:(numeric_formula "0<=n ∧ n<=4")
         ~hidden:(vars_of_list [y; k])
         (numeric_formula "n <= y ∧ y <= k ∧ k <= y + 1") dummy_loc);
    assert_bool "rational hidden intermediate still refuses fractional integer squeeze"
      (not (cycle_alias ~premise:(numeric_formula "0<=n ∧ n<=4")
              ~hidden:(vars_of_list [y; k])
              (numeric_formula "1 <= 2 y ∧ 2 y <= 1 ∧ y <= k ∧ k <= y") dummy_loc));
    (* Piecewise integral witness k = |n| on [-1, 1] stays accepted. *)
    assert_bool "integer alias accepts piecewise k = |n| on [-1, 1]"
      (cycle_alias ~premise:(numeric_formula "-1<=n ∧ n<=1")
         ~hidden:(VarSet.singleton k)
         (numeric_formula "n<=k ∧ -n<=k ∧ k<=1") dummy_loc);
    (* One-sided integer slack stays exact in unbounded replay projection. *)
    let i = VNam (Int_sort, "i") and j = VNam (Int_sort, "j") in
    let guard = numeric_formula "0<=i" in
    let step = [Add [Lin (1,1,i); Cst (1,1)]; Lin (1,1,j)] in
    let domain = numeric_formula
        "0<=i ∧ l=65536 i ∧ m=65536 l ∧ n=65536 m ∧ k=65536 n ∧ j<=k ∧ i<=i2" in
    assert_bool "one-sided integer slack projects without overflowing machine ints"
      (Cycles.replay_cycle ~params:[i; j] ~guard ~fields:[step] domain dummy_loc);
    (* Non-monotonic VarSet order still finds one-sided integer slacks across a chain,
       even with fractional coefficients that prevent two-sided integer elimination. *)
    let l = VNam (Int_sort, "l") and m = VNam (Int_sort, "m") in
    let chain_hidden = vars_of_list [i; j; k; l; m] in
    assert_bool "non-monotonic lower-bounded integer chain projects to cover every n"
      (cycle_alias ~premise:(numeric_formula "0<=n") ~hidden:chain_hidden
         (numeric_formula "2 i<=3 j ∧ 2 j<=3 k ∧ 2 k<=3 l ∧ 2 l<=3 m ∧ 2 m<=3 n") dummy_loc);
    assert_bool "reversed non-monotonic integer chain projects to cover every n"
      (cycle_alias ~premise:(numeric_formula "0<=n") ~hidden:chain_hidden
         (numeric_formula "2 m<=3 l ∧ 2 l<=3 k ∧ 2 k<=3 j ∧ 2 j<=3 i ∧ 2 i<=3 n") dummy_loc);
    (* Premise equalities establish divisibility for integer witnesses. *)
    assert_equal (Some [k, Opening_eq (Lin (1, 1, m))])
      (instance_opening ~premise:(numeric_formula "n = 2 m ∧ 0 <= m")
         ~hidden:(VarSet.singleton k)
         (numeric_formula "2 k = n ∧ 0 <= k") dummy_loc);
    assert_bool "premise evenness n = 2 m lets cycle_alias accept 2 k = n"
      (cycle_alias ~premise:(numeric_formula "n = 2 m ∧ 0 <= m")
         ~hidden:(VarSet.singleton k)
         (numeric_formula "2 k = n") dummy_loc);
    assert_bool "premise evenness n = 2 m lets cycle_alias accept 2 k <= n ∧ n <= 2 k"
      (cycle_alias ~premise:(numeric_formula "n = 2 m ∧ 0 <= m")
         ~hidden:(VarSet.singleton k)
         (numeric_formula "2 k <= n ∧ n <= 2 k") dummy_loc);
    assert_equal None
      (instance_opening ~premise:(numeric_formula "n = 2 m + 1 ∧ 0 <= m")
         ~hidden:(VarSet.singleton k)
         (numeric_formula "2 k = n") dummy_loc);
    assert_bool "premise oddness n = 2 m + 1 still refuses 2 k = n"
      (not (cycle_alias ~premise:(numeric_formula "n = 2 m + 1 ∧ 0 <= m")
              ~hidden:(VarSet.singleton k)
              (numeric_formula "2 k = n") dummy_loc));
    (* Shared row budget stops exponential blowup across repeated integer eliminations:
       4 hidden integers each with 5 independent lower bounds give 21 initial rows
       (shared limit 441), while eliminating all 4 would yield 5^4 = 625 facets. *)
    let ks = List.init 4 (fun idx -> VNam (Int_sort, Printf.sprintf "k%d" idx)) in
    let t = VNam (Int_sort, "n") in
    let lower_bounds = List.concat (List.mapi (fun idx kv ->
        List.init 5 (fun j ->
            let xv = VNam (Int_sort, Printf.sprintf "i%d_%d" idx j) in
            Leq (Lin (1, 1, xv), Lin (1, 1, kv), dummy_loc))) ks) in
    let sum_bound = Leq (Add (List.map (fun kv -> Lin (1, 1, kv)) ks), Lin (1, 1, t), dummy_loc) in
    let bounded_out =
      try
        ignore (Linear.project_cycle_domain ~preserve_int:true (vars_of_list ks)
                  (sum_bound :: lower_bounds) dummy_loc);
        false
      with Not_found -> true in
    assert_bool "shared row budget caps exponential integer elimination" bounded_out);
  "combine branch equations across two result indices" >:: (fun () ->
    let graph = numeric_formula "n2=n1+n3" in
    let targets = fvs_formula (numeric_formula "n1=n2") in
    let check branches expected =
      let branches = List.map (fun text -> [], numeric_formula text) branches in
      let preserve = fvs_formula graph in
      let _, _, result, _ = disjelim q ~target_vs:targets ~preserve
          ~bvs:VarSet.empty ~param_bvs:(VarSet.diff preserve targets)
          ~guess:false ~initstep:false branches in
      assert_bool "every branch establishes the inferred equations"
        (List.for_all (fun (_, br) -> implies_cnj (satisfiable_exn br) result) branches);
      assert_equal expected (implies_cnj (satisfiable_exn result) graph) in
    let base = "n1=n3 ∧ n2=2 n3" and step = "n1=n3+1 ∧ n2=2 n3+1" in
    check [base; step] true;
    check [step; base] true;
    check [base; step; "n1=n3+2 ∧ n2=2 n3+3"] false);

  "sort-directed complements and redundancy checks" >:: (fun () ->
    let check formula expected = match numeric_formula formula with
      | [atom] ->
        let actual = Option.map (fun a -> Format.asprintf "%a" pr_atom a) (int_complement atom)
        and expected = Option.map (fun s -> Format.asprintf "%a" pr_atom
            (List.hd (numeric_formula s))) expected in
        assert_equal expected actual
      | _ -> assert_failure "expected one comparison" in
    check "n≤0" (Some "1≤n");
    check "x≤0" None;
    check "n≤x" None;
    let keeps guard cmp =
      prune_redundant q ~guard:(numeric_formula guard) ~initstep:false
        (numeric_formula cmp) <> [] in
    assert_bool "default pruning preserves bounds used by rational elimination"
      (keeps "n≤1/2" "1/2 n≤0");
    let saved = !strong_int_pruning in
    Fun.protect ~finally:(fun () -> strong_int_pruning := saved) (fun () ->
        strong_int_pruning := true;
        assert_bool "the weakening heuristic can discard an adjacent integer bound"
          (not (keeps "n≤1" "1/2 n≤0"));
        assert_bool "a two-unit violation survives after clearing denominators"
          (keeps "n≤2" "1/2 n≤0");
        assert_bool "a mixed row admits a strict fractional counterexample"
          (keeps "n+x≤1/2" "1/2 n+1/2 x≤0")));

  "stronger pruning uses the margin on integer extrema" >:: (fun () ->
    let keeps guard goal =
      prune_redundant q ~guard:(numeric_formula guard)
        ~allow_weakening:true ~initstep:true (numeric_formula goal) <> [] in
    let saved = !strong_int_pruning in
    Fun.protect ~finally:(fun () -> strong_int_pruning := saved) (fun () ->
        strong_int_pruning := false;
        assert_bool "default pruning keeps the equality at the maximum"
          (keeps "0≤j ∧ j≤1 ∧ 0≤k ∧ k≤1 ∧ 0≤n ∧ n≤1" "n=max(j,k)");
        strong_int_pruning := true;
        assert_bool "the integer unit margin can discard that equality"
          (not (keeps "0≤j ∧ j≤1 ∧ 0≤k ∧ k≤1 ∧ 0≤n ∧ n≤1" "n=max(j,k)"));
        assert_bool "the rational equality still matters"
          (keeps "0≤y ∧ y≤1 ∧ 0≤z ∧ z≤1 ∧ 0≤x ∧ x≤1" "x=max(y,z)")));

  "hull reconstruction retains a rational face on integer coordinates" >:: (fun () ->
    let bound = numeric_formula "n≤0" in
    let branch = numeric_formula "n≤0 ∧ n≤k ∧ k≤1/2" in
    let vs = fvs_formula branch in
    let saved = !strong_int_pruning in
    let _,_,result,_ =
      Fun.protect ~finally:(fun () -> strong_int_pruning := saved) (fun () ->
          strong_int_pruning := true;
          disjelim q ~target_vs:vs ~preserve:vs
            ~bvs:VarSet.empty ~param_bvs:VarSet.empty ~guess:false ~initstep:false [[],branch]) in
    assert_bool "n = 1/4 at k = 1/2 violates a face of the rational hull"
      (implies_cnj (satisfiable_exn result) bound));

  "generalize two rational endpoints" >:: (fun () ->
    let bounds = numeric_formula "1/2<=n1 ∧ n1<=3/2" in
    let vs = fvs_formula bounds in
    let branches = List.map (fun s -> [], numeric_formula s) ["n1=1/2"; "n1=3/2"] in
    let _, _, result, _ = disjelim q ~target_vs:vs ~preserve:vs
        ~bvs:VarSet.empty ~param_bvs:VarSet.empty ~guess:false ~initstep:false branches in
    assert_bool "both endpoints fit the inferred interval"
      (List.for_all (fun (_, br) -> implies_cnj (satisfiable_exn br) result) branches);
    assert_bool "inferred interval fits the caller" (implies_cnj (satisfiable_exn result) bounds));

  "#89: printed index sums omit additive zero" >:: (fun () ->
    let open NumDefs in
    let zero = Cst (0, 1) in
    let k = Lin (1, 1, VNam (Int_sort, "k")) in
    let check expected term =
      assert_equal ~printer:Fun.id expected (Format.asprintf "@[<hov>%a@]" pr_term term);
      assert_equal ~printer:Fun.id expected (Format.asprintf "%a" pr_term term) in
    check "k" (Add [zero; Add [k; Cst (0, 2)]]);
    check "0" (Add [zero; Add []; zero]);
    check "1 + k" (Add [Cst (1, 1); zero; k]));

  "printed extrema preserve the coefficient of the isolated variable" >:: (fun () ->
    let check source =
      let input = numeric_formula source in
      let written = Format.asprintf "%a" NumDefs.pr_formula input in
      let parsed = numeric_formula written in
      assert_bool written (implies_cnj (satisfiable_exn input) parsed);
      assert_bool written (implies_cnj (satisfiable_exn parsed) input) in
    List.iter check ["3 n1<=max(n2,n3)"; "min(n2,n3)<=2 n1";
                     "(2/3) n1=min(n2,n3)"; "(-2/3) n1=max(n2,n3)"]);

  "extremum at a universal result index" >:: (fun () ->
    let q = {q with uni_v = (fun _ -> true)} in
    let goal = numeric_formula "n2<=max(n1+20,0)" in
    let vars = NumDefs.fvs_formula goal in
    let rejected =
      try ignore (holds q VarSet.empty empty_state goal); false
      with Terms.Contradiction _ -> true in
    assert_bool "the caller bound restricts an arbitrary result" rejected;
    let _, demand = abductive_holds q ~bvs:vars empty_state goal in
    assert_bool "Split receives the caller bound"
      (implies_cnj (satisfiable_exn demand) goal);
    ignore (holds q VarSet.empty empty_state
              (numeric_formula "n1<=max(2 n1,0)")));

  "guard pruning keeps cases outside normalized extrema" >:: (fun () ->
    let check premise guard consequence =
      let premise = numeric_formula premise and goal = numeric_formula "0<=j" in
      let live = true, [], premise, goal in
      let guarded = true, [], numeric_formula guard,
          numeric_formula consequence in
      let _, answer = abd q ~bvs:(fvs_formula goal) ~xbvs:[]
          ~upward_of:q.upward_of ~nonparam_vars:VarSet.empty ~discard:[]
          [live; guarded] in
      assert_bool guard (implies_cnj (satisfiable_exn (premise @ answer)) goal) in
    (* Report discarded cases immediately so a kept-dead retry cannot mask
       a branch pruned by an unrecorded extremum bound. *)
    let force = !force_nodeadcode in
    force_nodeadcode := true;
    Fun.protect ~finally:(fun () ->
        force_nodeadcode := force) (fun () ->
        check "1<=i" "min(1,i)<=0" "i<=0";
        check "i<=-1" "0=max(i,-1)" "0<=i"));

  "normalized extremum bounds reach numeric abduction" >:: (fun () ->
    let check_empty premise_str conclusion_str =
      let premise = numeric_formula premise_str
      and goal = numeric_formula conclusion_str in
      let _, answer = abd q ~bvs:(fvs_formula (premise @ goal)) ~xbvs:[]
          ~upward_of:q.upward_of ~nonparam_vars:VarSet.empty ~discard:[]
          [true, [], premise, goal] in
      assert_equal ~msg:(premise_str ^ " ==> " ^ conclusion_str)
        ~printer:(fun f -> Format.asprintf "%a" pr_formula f)
        [] answer in
    check_empty "min(1,i)<=0" "i<=0";
    check_empty "0=max(0,i)" "i<=0";
    check_empty "n1=n2 ∧ n1=max(n2,i)" "i<=n1";
    check_empty "min(i+1,i)<=0" "i<=0";
    check_empty "n1=1 ∧ min(n1,i)<=0" "i<=0";
    (* A stronger conclusion than the normalized bound still requires a precondition. *)
    let prem = numeric_formula "min(1,i)<=0" and goal = numeric_formula "i+1<=0" in
    let _, answer = abd q ~bvs:(fvs_formula (prem @ goal)) ~xbvs:[]
        ~upward_of:q.upward_of ~nonparam_vars:VarSet.empty ~discard:[]
        [true, [], prem, goal] in
    assert_bool "stronger goal needs a non-empty precondition" (answer <> []);
    assert_bool "precondition together with premise entails stronger goal"
      (implies_cnj (satisfiable_exn (prem @ answer)) goal));

  "normalized extremum tautologies do not over-strengthen affine goals" >:: (fun () ->
    (* Constant tautologies from collapsed exact extrema — directly or after
       applying an accumulated branch equality — must not enter candidate
       generation and over-strengthen an unrelated affine goal. *)
    let prem_taut = numeric_formula "0=max(i,-1) ∧ k<=j"
    and goal_taut = numeric_formula "j<=2" in
    let _, ans_taut = abd q ~bvs:(fvs_formula (prem_taut @ goal_taut)) ~xbvs:[]
        ~upward_of:q.upward_of ~nonparam_vars:VarSet.empty ~discard:[]
        [true, [], prem_taut, goal_taut] in
    assert_bool "unrelated j<=2 is not strengthened to j<=0"
      (implies_cnj (satisfiable_exn goal_taut) ans_taut &&
       implies_cnj (satisfiable_exn ans_taut) goal_taut);
    let b_eq = true, [], [], numeric_formula "i=-1"
    and b_zero = true, [], numeric_formula "0=max(0,i) ∧ k<=j", goal_taut in
    let bvs_eq = vars_of_map (fun (_, _, p, c) -> fvs_formula (p @ c)) [b_eq; b_zero] in
    let _, ans_eq = abd q ~bvs:bvs_eq ~xbvs:[]
        ~upward_of:q.upward_of ~nonparam_vars:VarSet.empty ~discard:[]
        [b_eq; b_zero] in
    let expected_eq = numeric_formula "i=-1 ∧ j<=2" in
    assert_bool "accumulated i=-1 does not turn 0=max(0,i) into j<=0"
      (implies_cnj (satisfiable_exn expected_eq) ans_eq &&
       implies_cnj (satisfiable_exn ans_eq) expected_eq));

  "normalized extremum bounds reach validation under nodeadcode" >:: (fun () ->
    (* Validation sees normalized extremum bounds and rejects a candidate that kills a branch. *)
    with_nodeadcode true (fun () ->
        let prem1 = numeric_formula "min(1,i)<=0"
        and concl1 = numeric_formula "i<=j"
        and prem2 = numeric_formula "0<=k" in
        let local_vs = fvs_formula prem2 in
        let qk = {q with cmp_v = (fun _ _ -> Same_params);
                         uni_v = (fun v -> VarSet.mem v local_vs)} in
        let bvs = fvs_formula concl1 in
        let run req =
          let b1 = true, [], prem1, concl1 in
          let b2 = true, [], prem2, numeric_formula req in
          abd qk ~bvs ~xbvs:[] ~upward_of:qk.upward_of ~nonparam_vars:VarSet.empty
            ~discard:[] [b1; b2] in
        deadcode_flag := false;
        let rejected =
          try ignore (run "1<=i"); false
          with Terms.Suspect _ -> !deadcode_flag in
        assert_bool "1<=i kills the min(1,i)<=0 branch under nodeadcode" rejected;
        let _, answer = run "0<=i" in
        assert_bool "0<=i keeps the min(1,i)<=0 branch live and satisfies its goal"
          (implies_cnj (satisfiable_exn (prem1 @ answer)) concl1);
        assert_bool "0<=i satisfies the second branch"
          (implies_cnj (satisfiable_exn (prem2 @ answer))
             (numeric_formula "0<=i"))));

  "validation checks dead code on premise-only variables under nodeadcode" >:: (fun () ->
    with_nodeadcode true (fun () ->
        (* Direct premise-only kill: i appears only in b1's premise, not in 0<=j. *)
        let prem1 = numeric_formula "min(1,i)<=0"
        and concl1 = numeric_formula "0<=j"
        and prem2 = numeric_formula "0<=k" in
        let local_vs = fvs_formula prem2 in
        let qk = {q with uni_v = (fun v -> VarSet.mem v local_vs)} in
        let run req =
          let concl2 = numeric_formula req in
          let bvs = fvs_formula (concl1 @ concl2) in
          abd qk ~bvs ~xbvs:[] ~upward_of:qk.upward_of ~nonparam_vars:VarSet.empty
            ~discard:[] [true, [], prem1, concl1; true, [], prem2, concl2] in
        deadcode_flag := false;
        let rejected =
          try
            let _, answer = run "1<=i" in
            assert_failure
              (Printf.sprintf
                 "expected dead-code rejection, got answer (%s) killing prem1=%b"
                 (Format.asprintf "%a" pr_formula answer)
                 (not (Aux.is_right (satisfiable (prem1 @ answer)))))
          with Terms.Suspect _ -> !deadcode_flag in
        assert_bool "1<=i kills min(1,i)<=0 under nodeadcode even when i is premise-only" rejected;
        let _, answer = run "0<=i" in
        assert_bool "0<=i keeps min(1,i)<=0 live and satisfies 0<=j"
          (implies_cnj (satisfiable_exn (prem1 @ answer)) concl1);
        assert_bool "0<=i satisfies the second branch"
          (implies_cnj (satisfiable_exn (prem2 @ answer)) (numeric_formula "0<=i"));
        (* Under -allow_dead_code, 1<=i is allowed even though it kills prem1. *)
        nodeadcode := false;
        let _, dead_ans = run "1<=i" in
        assert_bool "1<=i makes prem1 unsatisfiable under -allow_dead_code"
          (not (Aux.is_right (satisfiable (prem1 @ dead_ans))));
        assert_bool "1<=i satisfies the second branch under -allow_dead_code"
          (implies_cnj (satisfiable_exn (prem2 @ dead_ans)) (numeric_formula "1<=i"));
        (* Transitive multi-step kill: k<=i keeps i<=0 live, then 1<=k kills i<=0
           without naming i in the newly added atom. *)
        let t_prem1 = numeric_formula "i<=0"
        and t_prem2 = numeric_formula "0<=m"
        and t_concl2 = numeric_formula "k<=i"
        and t_prem3 = numeric_formula "0<=l" in
        let t_local = fvs_formula (t_prem2 @ t_prem3) in
        let qt = {q with cmp_v = (fun _ _ -> Same_params);
                         uni_v = (fun v -> VarSet.mem v t_local)} in
        let run_trans req =
          let t_concl3 = numeric_formula req in
          let bvs = fvs_formula (concl1 @ t_concl2 @ t_concl3) in
          abd qt ~bvs ~xbvs:[] ~upward_of:qt.upward_of ~nonparam_vars:VarSet.empty
            ~discard:[]
            [true, [], t_prem1, concl1;
             true, [], t_prem2, t_concl2;
             true, [], t_prem3, t_concl3] in
        nodeadcode := true;
        deadcode_flag := false;
        let rejected_trans =
          try
            let _, answer = run_trans "1<=k" in
            assert_failure
              (Printf.sprintf
                 "expected transitive dead-code rejection, got answer (%s) killing i<=0=%b"
                 (Format.asprintf "%a" pr_formula answer)
                 (not (Aux.is_right (satisfiable (t_prem1 @ answer)))))
          with Terms.Suspect _ -> !deadcode_flag in
        assert_bool "k<=i and 1<=k transitively kill i<=0 under nodeadcode" rejected_trans;
        let _, ok_trans = run_trans "0<=k" in
        assert_bool "0<=k keeps i<=0 live and satisfies 0<=j"
          (implies_cnj (satisfiable_exn (t_prem1 @ ok_trans)) concl1);
        assert_bool "0<=k satisfies k<=i"
          (implies_cnj (satisfiable_exn (t_prem2 @ ok_trans)) t_concl2);
        assert_bool "0<=k satisfies 0<=k"
          (implies_cnj (satisfiable_exn (t_prem3 @ ok_trans)) (numeric_formula "0<=k"));
        (* Avoidable dead branch: 1<=i would kill i<=0, so abduction keeps i<=0 live
           by constraining k instead. *)
        let a_prem2 = numeric_formula "k<=i"
        and a_concl2 = numeric_formula "1<=i" in
        let a_bvs = fvs_formula (t_prem1 @ concl1 @ a_prem2 @ a_concl2) in
        let qa = {q with cmp_v = (fun _ _ -> Same_params)} in
        let _, avoid_ans = abd qa ~bvs:a_bvs ~xbvs:[] ~upward_of:qa.upward_of
            ~nonparam_vars:VarSet.empty ~discard:[]
            [true, [], t_prem1, concl1; true, [], a_prem2, a_concl2] in
        assert_bool "avoidable dead branch stays live and satisfies 0<=j"
          (implies_cnj (satisfiable_exn (t_prem1 @ avoid_ans)) concl1);
        assert_bool "live alternative satisfies k<=i ==> 1<=i"
          (implies_cnj (satisfiable_exn (a_prem2 @ avoid_ans)) a_concl2)));

  "#237: premise-only validation peeling preserves dead-code detection" >:: (fun () ->
    with_nodeadcode true (fun () ->
        let concl1 = numeric_formula "0<=j" in
        (* Under [Same_params], [make_cmp] sorts variable names in reverse
           alphabetical order, so naming premise variables [n1]/[n2] and free
           RHS variables [i]/[k] guarantees [eqs] pivots on the premise
           variables ([n1 -> i], [n2 -> i], [n1 -> i + k]) and exercises both
           peeling and shared-RHS retention directly. *)
        let run_case prem1 extra_brs =
          let local_vs =
            List.fold_left (fun acc (p, _) -> VarSet.union acc (fvs_formula p))
              VarSet.empty extra_brs in
          let qc = {q with cmp_v = (fun _ _ -> Same_params);
                           uni_v = (fun v -> VarSet.mem v local_vs)} in
          let bvs =
            List.fold_left (fun acc (_, c) -> VarSet.union acc (fvs_formula c))
              (fvs_formula concl1) extra_brs in
          let brs =
            (true, [], prem1, concl1) ::
            List.map (fun (p, c) -> true, [], p, c) extra_brs in
          abd qc ~bvs ~xbvs:[] ~upward_of:qc.upward_of ~nonparam_vars:VarSet.empty
            ~discard:[] brs in
        let assert_dead msg prem1 extra_brs =
          deadcode_flag := false;
          let rejected =
            try
              let _, ans = run_case prem1 extra_brs in
              assert_failure
                (Printf.sprintf "%s: expected dead-code rejection, got %s"
                   msg (Format.asprintf "%a" pr_formula ans))
            with Terms.Suspect _ -> !deadcode_flag in
          assert_bool msg rejected in
        (* 1. Shared free RHS variable: n1 = i and n2 = i pivot on n1, n2 and kill n1<=0 /\ 1<=n2. *)
        assert_dead "shared RHS equations kill premise-only n1<=0 /\\ 1<=n2"
          (numeric_formula "n1<=0 ∧ 1<=n2")
          [numeric_formula "0<=m", numeric_formula "n1=i";
           numeric_formula "0<=l", numeric_formula "n2=i"];
        (* 2. Equation linked to inequality: n1 = i and 1 <= i kill n1 <= 0. *)
        assert_dead "equation linked to inequality kills premise-only n1<=0"
          (numeric_formula "n1<=0")
          [numeric_formula "0<=m", numeric_formula "n1=i";
           numeric_formula "0<=l", numeric_formula "1<=i"];
        (* 3. Equation linked only to [suboptis]: n1 = i and min(1 - i, 1 - k) <= 0
              leave [ineqs] empty; under premise n1 = 0 /\ k = 0 both arms become 1 <= 0. *)
        assert_dead "equation linked to subopti kills premise-only n1=0 /\\ k=0"
          (numeric_formula "n1=0 ∧ k=0")
          [numeric_formula "0<=m", numeric_formula "n1=i";
           numeric_formula "0<=l", numeric_formula "min(1 + -i, 1 + -k) <= 0"];
        (* 4. Triangular free-RHS equations stay live: n1 = i + k, n2 = i pivot on n1, n2
              and peel in two passes, leaving n1<=0 /\ 1<=n2 live. *)
        deadcode_flag := false;
        let tri_prem = numeric_formula "n1<=0 ∧ 1<=n2" in
        let _, tri_ans =
          run_case tri_prem
            [numeric_formula "0<=m", numeric_formula "n1=i+k";
             numeric_formula "0<=l", numeric_formula "n2=i"] in
        assert_bool "triangular free-RHS equations keep premise live and satisfy 0<=j"
          (implies_cnj (satisfiable_exn (tri_prem @ tri_ans)) concl1);
        (* 5. Multi-disjunct premise: killing one disjunct keeps the branch live.
              Give the second branch a longer premise so min(i,k)<=0 is abduced first
              and 1<=i is checked against both disjuncts in [validate]. *)
        let disj_prem = numeric_formula "min(i,k)<=0" in
        let _, disj_ans =
          run_case disj_prem
            [numeric_formula "0<=m ∧ 0<=m2 ∧ 0<=m3", numeric_formula "1<=i"] in
        assert_bool "killing one disjunct of min(i,k)<=0 keeps branch live"
          (implies_cnj (satisfiable_exn (disj_prem @ disj_ans)) concl1);
        (* 6. Multi-disjunct premise: killing both disjuncts rejects under nodeadcode. *)
        assert_dead "killing both disjuncts of min(i,k)<=0 rejects"
          disj_prem
          [numeric_formula "0<=m ∧ 0<=m2 ∧ 0<=m3", numeric_formula "1<=i";
           numeric_formula "0<=l ∧ 0<=l2 ∧ 0<=l3", numeric_formula "1<=k"];
        (* 7. Nonlinear candidate falls back to full validation and kills i = 0. *)
        assert_dead "nonlinear candidate i * k = 1 kills premise-only i = 0"
          (numeric_formula "i=0")
          [numeric_formula "0<=m", numeric_formula "i * k = 1"]));

  "#259: abd_simple passes optin and suboptin variables to validate" >:: (fun () ->
    with_nodeadcode true (fun () ->
        let assert_suspect msg ~unis brs expected_concl =
          deadcode_flag := false;
          match run_brs ~unis brs with
          | _, ans ->
            assert_failure
              (Printf.sprintf "%s: expected Suspect refusal, got %s"
                 msg (Format.asprintf "%a" pr_formula ans))
          | exception Terms.Suspect (goal, _) ->
            let goal_num =
              Aux.map_some (function Terms.A (Num_atom a) -> Some a | _ -> None) goal in
            assert_equal ~msg:(msg ^ ": unexpected suspect goal atom count")
              ~printer:string_of_int
              (List.length expected_concl) (List.length goal_num);
            assert_bool (msg ^ ": suspect goal matches failing extremum branch")
              (implies_cnj (satisfiable_exn goal_num) expected_concl &&
               implies_cnj (satisfiable_exn expected_concl) goal_num) in
        (* 1. Subopti_w: branch B (1<=i /\ 0<=k ==> k=0) is discharged by A0
           (min(i,k)<=0); A's Subopti_w min(1-k,i)<=0 contradicts B's conclusion
           k=0 while B's inequality premise still passes solve without splitting. *)
        let sub_unis = fvs_formula (numeric_formula "0<=m ∧ 0<=m2 ∧ 0<=m3") in
        let sub_bad_concl = numeric_formula "min(1 + -k, i) <= 0" in
        assert_suspect "Subopti_w contradicting non-recursive conclusion is refused"
          ~unis:sub_unis
          [[], numeric_formula "min(i, k) <= 0";
           numeric_formula "1 <= i ∧ 0 <= k", numeric_formula "k = 0";
           numeric_formula "0 <= m ∧ 0 <= m2 ∧ 0 <= m3", sub_bad_concl]
          sub_bad_concl;
        let _, sub_ok = run_brs ~unis:sub_unis
            [[], numeric_formula "min(i, k) <= 0";
             numeric_formula "1 <= i ∧ 0 <= k", numeric_formula "k = 0";
             numeric_formula "0 <= m ∧ 0 <= m2 ∧ 0 <= m3", numeric_formula "min(-k, i) <= 0"] in
        assert_bool "Subopti_w neighbour keeps B live (1<=i /\\ k=0)"
          (Aux.is_right (satisfiable (sub_ok @ numeric_formula "1 <= i ∧ k = 0")));
        assert_bool "Subopti_w neighbour implies both extrema"
          (implies_cnj (satisfiable_exn sub_ok) (numeric_formula "min(i, k) <= 0 ∧ min(-k, i) <= 0"));
        (* 2. Opti_w: branch B (m<=0 ==> 1<=n) is discharged by A0 (1<=max(n,m));
           A's Opti_w 0=max(n,k) adds n<=0, contradicting B's conclusion 1<=n. *)
        let opt_unis = fvs_formula (numeric_formula "0<=j1 ∧ 0<=j2") in
        let opt_bad_concl = numeric_formula "0 = max(n, k)" in
        assert_suspect "Opti_w contradicting non-recursive conclusion is refused"
          ~unis:opt_unis
          [[], numeric_formula "1 <= max(n, m)";
           numeric_formula "m <= 0", numeric_formula "1 <= n";
           numeric_formula "0 <= j1 ∧ 0 <= j2", opt_bad_concl]
          opt_bad_concl;
        let _, opt_ok = run_brs ~unis:opt_unis
            [[], numeric_formula "1 <= max(n, m)";
             numeric_formula "m <= 0", numeric_formula "1 <= n";
             numeric_formula "0 <= j1 ∧ 0 <= j2", numeric_formula "0 = max(n + -1, k)"] in
        assert_bool "Opti_w neighbour keeps B live (n=1 /\\ m=0 /\\ k=0)"
          (Aux.is_right (satisfiable (opt_ok @ numeric_formula "n = 1 ∧ m = 0 ∧ k = 0")));
        assert_bool "Opti_w neighbour implies both extrema"
          (implies_cnj (satisfiable_exn opt_ok) (numeric_formula "1 <= max(n, m) ∧ 0 = max(n + -1, k)"));
        (* 3. Rotated/aliased Opti_w: both B (l <= 0 /\ n1 = 2 ==> 4 <= m) and
           B2 (j2 <= 0 ==> 4 <= n1) are discharged by A0 (with 1 <= m <= 4,
           2 <= n1 <= 4, n <= m) without adding lower bounds above 2. Branch A
           runs with empty eqs_i (staying unsplit): B refutes m <= n1 (since
           n1 = 2 conflicts with 4 <= m), forcing m <= n which derives implicit
           equality n -> m in eqs_acc. Every rotation of 0 = max(n1 - 2, n1 - 2 + k)
           with c <> -1 contradicts B or B2, while rotation c = -1 yields raw
           Opti_w (n - 2, n - 2 + k) with no implicit equality (1 <= m <= 2)
           and raw variables {n, k} disjoint from B ({m}) and B2 ({n1}).
           solve_scoped rewrites n -> m onto m <= 2, contradicting B (4 <= m)
           only when eqs_acc-substituted variables reach validate. *)
        let v name = VNam (Int_sort, name) in
        let alias_params = [v "m"; v "l"; v "n"; v "n1"; v "k"; v "j2"]
        and alias_unis = [v "j1"; v "j3"] in
        let q_alias =
          make_q ~same_params:[alias_params] ~unis:alias_unis
            (alias_params @ alias_unis) in
        let bvs_alias = vars_of_list alias_params in
        let run_alias brs =
          abd q_alias ~bvs:bvs_alias ~xbvs:[] ~upward_of:q_alias.upward_of
            ~nonparam_vars:VarSet.empty ~discard:[]
            (List.map (fun (p, c) -> true, [], p, c) brs) in
        let alias_a0 =
          numeric_formula
            "1 <= m ∧ m <= 4 ∧ 2 <= n1 ∧ n1 <= 4 ∧ n <= m ∧ 4 <= max(m, l) ∧ 4 <= max(n1, j2)" in
        let alias_bad_concl =
          numeric_formula "m <= n ∧ 0 = max(n1 + -2, n1 + -2 + k)" in
        (match run_alias
                 [[], alias_a0;
                  numeric_formula "l <= 0 ∧ n1 = 2", numeric_formula "4 <= m";
                  numeric_formula "j2 <= 0", numeric_formula "4 <= n1";
                  numeric_formula "n1 = n ∧ 0 <= j1 ∧ 0 <= j3", alias_bad_concl] with
         | _, ans ->
           assert_failure
             (Printf.sprintf
                "aliased rotated Opti_w: expected Suspect refusal, got %s"
                (Format.asprintf "%a" pr_formula ans))
         | exception Terms.Suspect _ -> ());
        let _, alias_ok = run_alias
            [[], alias_a0;
             numeric_formula "l <= 0 ∧ n1 = 2", numeric_formula "4 <= m";
             numeric_formula "j2 <= 0", numeric_formula "4 <= n1";
             numeric_formula "n1 = n ∧ 0 <= j1 ∧ 0 <= j3",
             numeric_formula "m <= n ∧ 0 = max(n1 + -4, n1 + -4 + k)"] in
        assert_bool "aliased Opti_w neighbour keeps B live (m=4 /\\ l=0 /\\ n=4 /\\ n1=2 /\\ j2=4 /\\ k=2)"
          (Aux.is_right (satisfiable
                           (alias_ok @ numeric_formula "m = 4 ∧ l = 0 ∧ n = 4 ∧ n1 = 2 ∧ j2 = 4 ∧ k = 2")));
        assert_bool "aliased Opti_w neighbour keeps B2 live (m=4 /\\ l=4 /\\ n=4 /\\ n1=4 /\\ j2=0 /\\ k=0)"
          (Aux.is_right (satisfiable
                           (alias_ok @ numeric_formula "m = 4 ∧ l = 4 ∧ n = 4 ∧ n1 = 4 ∧ j2 = 0 ∧ k = 0")));
        (* 4. Under -allow_dead_code, validate confirms premise satisfiability
           across remaining extrema before rejecting a conclusion contradiction:
           the unreachable branch B in opti_bad is accepted, while a live branch
           (0 <= m ==> 1 <= n, satisfiable at m=1, n=0, k=0) is still refused. *)
        nodeadcode := false;
        let _, dead_ok = run_brs ~unis:opt_unis
            [[], numeric_formula "1 <= max(n, m)";
             numeric_formula "m <= 0", numeric_formula "1 <= n";
             numeric_formula "0 <= j1 ∧ 0 <= j2", opt_bad_concl] in
        assert_bool "-allow_dead_code accepts Opti_w when B is unreachable behind extrema"
          (implies_cnj (satisfiable_exn dead_ok) (numeric_formula "1 <= max(n, m) ∧ 0 = max(n, k)"));
        assert_suspect "-allow_dead_code still refuses Opti_w against a live branch conclusion"
          ~unis:opt_unis
          [[], numeric_formula "1 <= max(n, m)";
           numeric_formula "0 <= m", numeric_formula "1 <= n";
           numeric_formula "0 <= j1 ∧ 0 <= j2", opt_bad_concl]
          opt_bad_concl));

  "#607: the premise keeps each extremum bound once across passes" >:: (fun () ->
    let cmp_v = make_cmp q in
    let cmp_w = order_rows cmp_v in
    let cnj = numeric_formula
        "x <= y ∧ y <= x ∧ min(y + -x + 1, z) <= 0 ∧ 0 = max(i, j)" in
    let { state = (eqs, _, optis, suboptis); extremum_bounds = bounds; _ } =
      solve_get_eqn ~use_quants:Ignore_viol ~cnj ~cmp_v ~cmp_w q.uni_v in
    let eqn, expected, _, _ =
      split_flatten ~cmp_v (numeric_formula "x = y ∧ i <= 0 ∧ j <= 0 ∧ z <= 0") in
    assert_bool "the opposite bounds identify x and y"
      (List.for_all (fun w -> zero_p (subst_w ~cmp_v eqs w)) eqn);
    assert_equal 1 (List.length optis);
    assert_equal [] suboptis;
    assert_equal ~printer:string_of_int 3 (List.length bounds);
    assert_bool "z is forced on the second pass while the Opti stays live"
      (List.for_all (fun w -> List.exists (equal_w ~cmp_v w) bounds) expected));

  "#327: solve keeps the first copy of each remaining extremum" >::: (
    let run () =
      let x = VNam (Num_sort, "x") and x1 = VNam (Num_sort, "x1") in
      let cmp_v = make_cmp (make_q ~unis:[] [x; x1]) in
      let cmp_w = order_rows cmp_v in
      let _, _, optis, suboptis = split_flatten ~cmp_v (numeric_formula
          "0 = max(x, y) ∧ 0 = max(z, w) ∧ min(x, y) <= 0 ∧ min(z, w) <= 0") in
      let cnj = numeric_formula
          "x1 = x ∧ 0 = max(y, x1) ∧ min(y, x1) <= 0 ∧
           0 = max(x, y) ∧ min(x, y) <= 0" in
      let _, _, kept_optis, kept_suboptis =
        solve ~cmp_v ~cmp_w q.uni_v ~optis ~suboptis ~cnj in
      optis, kept_optis, suboptis, kept_suboptis in
    let check wrap expected kept =
      let print pairs =
        Format.asprintf "%a" pr_w_formula (List.map wrap pairs) in
      assert_equal ~printer:print expected kept in
    [
      "Opti" >:: (fun () ->
        let optis, kept_optis, _, _ = run () in
        check (fun pair -> Opti_w pair) optis kept_optis);
      "Subopti" >:: (fun () ->
        let _, _, suboptis, kept_suboptis = run () in
        check (fun pair -> Subopti_w pair) suboptis kept_suboptis);
    ]);

  "#327: a refuted duplicate extremum reports both guard calls" >:: (fun () ->
    let call start =
      let pos pos_cnum = { Lexing.dummy_pos with pos_cnum } in
      make_loc (pos start) (pos (start + 1)) in
    let guard call text =
      List.map (fun atom ->
          replace_loc_atom (at_guard_use call (atom_loc atom)) atom)
        (numeric_formula text) in
    let cnj = numeric_formula "1 <= x ∧ 1 <= y" @
      guard (call 10) "min(x, y) <= 0" @ guard (call 20) "min(y, x) <= 0" in
    match satisfiable_exn cnj with
    | _ -> assert_failure "both arms of the guard are impossible"
    | exception Terms.Contradiction (Num_sort, "Incompatible numeric alternatives", _, loc) ->
      assert_equal ~printer:string_of_int 2 (List.length (guard_calls loc)));

  "#607: a forced Opti equality guards the same branch as an explicit one" >:: (fun () ->
    with_nodeadcode true (fun () ->
        let unis = fvs_formula (numeric_formula "n = m ∧ m = j") in
        let check prem =
          let _, ans = run_brs ~unis
              [numeric_formula "n = 0", numeric_formula "k <= 0";
               numeric_formula prem, numeric_formula "0 <= j"] in
          assert_bool prem
            (implies_cnj (satisfiable_exn ans) (numeric_formula "k <= 0")) in
        check "n = 0 ∧ m = 0 ∧ 1 <= k ∧ 0 <= j";
        check "0 = max(n, m + -1) ∧ m = 0 ∧ 1 <= k ∧ 0 <= j"));

  "#331: shared conclusion-validation matrix" >:::
    List.map (fun (c : validate_case_361) ->
        c.test_name >:: (fun () ->
            let parse_opt s = if s = "" then [] else numeric_formula s in
            let parse_brs = List.map (fun (p, q) -> parse_opt p, numeric_formula q) in
            with_nodeadcode true (fun () ->
                let unis = fvs_formula (numeric_formula c.unis_str) in
                List.iter (fun (msg, brs) ->
                    deadcode_flag := false;
                    match run_brs ~unis (parse_brs brs) with
                    | _, ans ->
                      assert_failure
                        (Printf.sprintf "%s: expected Suspect, got %s"
                           msg (Format.asprintf "%a" pr_formula ans))
                    | exception Terms.Suspect _ -> ())
                  c.refusal_cases;
                let _, ok_ans = run_brs ~unis (parse_brs c.ok_branches) in
                assert_bool c.live_label
                  (Aux.is_right (satisfiable (ok_ans @ numeric_formula c.live_witness)));
                Option.iter (fun (msg, formula) ->
                    assert_bool msg
                      (implies_cnj (satisfiable_exn ok_ans) (numeric_formula formula)))
                  c.implied_check)))
      cases_361;

  "#237: Mon.compare matches Stdlib.compare" >:: (fun () ->
    let vars = [
      VNam (Int_sort, "i"); VNam (Int_sort, "n");
      VNam (Num_sort, "x"); VNam (Type_sort, "a");
      VNam (Order_sort, "o"); VNam (Lattice_sort, "e");
      VId (Int_sort, -1); VId (Int_sort, 0); VId (Int_sort, 7);
      VId (Num_sort, 0); VId (Type_sort, 1);
      VId (Order_sort, 2); VId (Lattice_sort, 3);
    ] in
    let mons =
      [] ::
      List.map (fun v -> [v]) vars @
      [[VNam (Int_sort, "i"); VNam (Int_sort, "n")];
       [VNam (Int_sort, "i"); VId (Int_sort, 0)];
       [VId (Int_sort, 0); VId (Int_sort, 7)];
       [VId (Int_sort, 0); VId (Int_sort, 0); VId (Int_sort, 7)]] in
    let sign x = if x < 0 then -1 else if x > 0 then 1 else 0 in
    List.iter (fun m1 ->
        assert_equal ~printer:string_of_bool (List.length m1 >= 2) (Mon.is_nonlin m1);
        List.iter (fun m2 ->
            assert_equal ~printer:string_of_int
              (sign (Stdlib.compare m1 m2))
              (sign (Mon.compare m1 m2)))
          mons)
      mons);

  "#237: substitution preserves pivot order under non-transitive cmp_v" >:: (fun () ->
    with_nodeadcode true (fun () ->
        let vi = VNam (Int_sort, "i")
        and vj = VNam (Int_sort, "j")
        and vk = VNam (Int_sort, "k")
        and vm = VNam (Int_sort, "m") in
        (* Cyclic oracle [i Right_of j Right_of k Right_of i]; [make_cmp]
           linearizes it into a strict total order so both rows share a pivot. *)
        let cmp_v v1 v2 =
          if v1 = v2 then Same_params
          else match v1, v2 with
            | a, b when (a = vi && b = vj) || (a = vj && b = vk) || (a = vk && b = vi) ->
              Right_of
            | a, b when (a = vj && b = vi) || (a = vk && b = vj) || (a = vi && b = vk) ->
              Left_of
            | _ -> Same_params in
        let q_cyc = {q with cmp_v; uni_v = (fun v -> v = vm)} in
        (* Group [i + (j + k)] so flattening visits [j], [k], then [i]; after
           removing [j = 0], [i + k <= 0] and [1 <= k + i] share the same pivot
           under [make_cmp]'s linearized total order and derive a contradiction. *)
        let prem1 =
          Leq (Add [Lin (1, 1, vi); Add [Lin (1, 1, vj); Lin (1, 1, vk)]],
               Cst (0, 1), dummy_loc) ::
          numeric_formula "1 <= k + i"
        and concl1 = numeric_formula "0 <= n"
        and prem2 = numeric_formula "0 <= m"
        and concl2 = numeric_formula "j = 0" in
        let bvs = fvs_formula (concl1 @ concl2) in
        deadcode_flag := false;
        let rejected =
          try
            let _, ans =
              abd q_cyc ~bvs ~xbvs:[] ~upward_of:q_cyc.upward_of
                ~nonparam_vars:VarSet.empty ~discard:[]
                [true, [], prem1, concl1; true, [], prem2, concl2] in
            assert_failure
              (Printf.sprintf
                 "expected contradiction after j=0 under cyclic cmp_v, got %s"
                 (Format.asprintf "%a" pr_formula ans))
          with Terms.Suspect _ -> !deadcode_flag in
        assert_bool "j=0 kills i+j+k<=0 /\\ 1<=k+i under non-transitive cmp_v"
          rejected));

  "#246: make_cmp enforces strict total order across cyclic, partial, and total oracles" >:: (fun () ->
    let sign x = if x < 0 then -1 else if x > 0 then 1 else 0 in
    let assert_strict_total_order label cmp vars =
      List.iter (fun a ->
          assert_equal ~msg:(label ^ ": irreflexive") 0 (cmp a a);
          let a_copy =
            match a with
            | VNam (s, name) -> VNam (s, String.cat name "")
            | VId (s, i) -> VId (s, i) in
          assert_equal ~msg:(label ^ ": equal copy") 0 (cmp a a_copy))
        vars;
      List.iter (fun a ->
          List.iter (fun b ->
              let cab = cmp a b and cba = cmp b a in
              assert_equal ~msg:(label ^ ": antisymmetric")
                (- (sign cab)) (sign cba);
              if a <> b then
                assert_bool (label ^ ": distinct vars compare nonzero") (cab <> 0);
              List.iter (fun c ->
                  if cab < 0 && cmp b c < 0 then
                    assert_bool (label ^ ": transitive") (cmp a c < 0))
                vars)
            vars)
        vars in
    let vi = VNam (Int_sort, "i")
    and vj = VNam (Int_sort, "j")
    and vk = VNam (Int_sort, "k")
    and vn133 = VNam (Int_sort, "n133")
    and vn336 = VNam (Int_sort, "n336")
    and vn338 = VNam (Int_sort, "n338") in
    (* 1. Cyclic oracle [i Right_of j Right_of k Right_of i] under different arrival orders. *)
    let q_cyc = {
      q with
      cmp_v = (fun v1 v2 ->
          if v1 = v2 then Same_params
          else match v1, v2 with
            | a, b when (a = vi && b = vj) || (a = vj && b = vk) || (a = vk && b = vi) ->
              Right_of
            | a, b when (a = vj && b = vi) || (a = vk && b = vj) || (a = vi && b = vk) ->
              Left_of
            | _ -> Same_params);
    } in
    List.iter (fun arrival ->
        let cmp = make_cmp q_cyc in
        ignore (List.sort cmp arrival);
        assert_strict_total_order "cyclic" cmp [vi; vj; vk])
      [[vi; vj; vk]; [vj; vk; vi]; [vk; vi; vj]];
    (* 2. Oracle shaped like the prenexize allvars/quant cycle [n133 < n338 < n336 < n133]. *)
    let q_allvars_cyc = {
      q with
      cmp_v = (fun v1 v2 ->
          if v1 = v2 then Same_params
          else match v1, v2 with
            | a, b when a = vn133 && b = vn338 -> Right_of
            | a, b when a = vn338 && b = vn133 -> Left_of
            | a, b when a = vn336 && b = vn133 -> Right_of
            | a, b when a = vn133 && b = vn336 -> Left_of
            | _ -> Same_quant);
    } in
    let cmp_ac = make_cmp q_allvars_cyc in
    assert_strict_total_order "allvars-shaped cycle" cmp_ac [vn338; vn336; vn133];
    (* 3. Non-antisymmetric oracle. *)
    let q_nonanti = {
      q with
      cmp_v = (fun v1 v2 -> if v1 = v2 then Same_quant else Left_of);
    } in
    let cmp_na = make_cmp q_nonanti in
    assert_strict_total_order "non-antisymmetric" cmp_na [vi; vj; vk];
    (* 4. Acyclic partial order [k Left_of i] with incomparable [j] and ["i" < "j" < "k"]:
       reverse-name tie-breaking cycles on raw [q.cmp_v], while [make_cmp] extends
       the partial order without reversing [k Left_of i] for all 3! arrival orders. *)
    let q_partial = {
      q with
      cmp_v = (fun v1 v2 ->
          if v1 = vk && v2 = vi then Left_of
          else if v1 = vi && v2 = vk then Right_of
          else Same_quant);
    } in
    let perms = [
      [vi; vj; vk]; [vi; vk; vj]; [vj; vi; vk];
      [vj; vk; vi]; [vk; vi; vj]; [vk; vj; vi];
    ] in
    List.iter (fun arrival ->
        let cmp = make_cmp q_partial in
        ignore (List.sort cmp arrival);
        assert_strict_total_order "partial order" cmp [vi; vj; vk];
        assert_bool "partial order keeps explicit k Left_of i (i before k)"
          (cmp vi vk < 0))
      perms;
    (* 5. Total preorder agreement, including >16 variables to exercise array growth. *)
    let many_vs =
      List.init 25 (fun idx -> VNam (Int_sort, Printf.sprintf "n%02d" idx)) in
    let q_tot = make_q ~unis:[] many_vs in
    let raw_tot v1 v2 =
      match q_tot.cmp_v v1 v2 with
      | Left_of -> 1
      | Right_of -> -1
      | Same_params | Same_quant -> compare v2 v1 in
    let cmp_tot = make_cmp q_tot in
    assert_strict_total_order "total preorder (25 vars)" cmp_tot many_vs;
    List.iter (fun a ->
        List.iter (fun b ->
            assert_equal ~msg:"agrees with raw total preorder"
              (sign (raw_tot a b)) (sign (cmp_tot a b)))
          many_vs)
      many_vs;
    (* 6. Infer.prenexize + same_as keeps cmp_v transitive against unquantified vars. *)
    let anchor = VNam (Int_sort, "t237") in
    let cn =
      Infer.Ex (VarSet.singleton anchor,
        Infer.All (VarSet.singleton vn133, Infer.And [])) in
    let q_prenex, _ = Infer.prenexize cn in
    q_prenex.same_as vn338 anchor;
    assert_equal ~msg:"same_as copy stays Left_of unquantified fresh var"
      Left_of (q_prenex.cmp_v vn338 vn336);
    assert_equal ~msg:"unquantified fresh var stays Right_of same_as copy"
      Right_of (q_prenex.cmp_v vn336 vn338);
    let cmp_pr = make_cmp q_prenex in
    assert_strict_total_order "prenexize + same_as" cmp_pr [anchor; vn338; vn336; vn133]);

  "#246: separate_subst sort tie-break and cyclic re-pivoting terminate" >:: (fun () ->
    let vx = VNam (Num_sort, "x")
    and vn = VNam (Int_sort, "n")
    and vi = VNam (Int_sort, "i")
    and vj = VNam (Int_sort, "j")
    and vk = VNam (Int_sort, "k") in
    (* Within one quantifier block, separate_subst eliminates rational [x] before integer [n]. *)
    let q_same = {q with cmp_v = (fun _ _ -> Same_quant)} in
    let _, num_sb, residual =
      separate_subst q_same ~keep:VarSet.empty ~bvs:VarSet.empty ~apply:true
        (numeric_formula "2 * x = n") in
    assert_bool "rational x eliminated before integer n" (VarMap.mem vx num_sb);
    assert_bool "integer n not bound to fractional term" (not (VarMap.mem vn num_sb));
    assert_equal ~msg:"no residual equation after eliminating x" [] residual;
    (* Cyclic oracle in holds, simplify, and separate_subst terminates and preserves semantics. *)
    let q_cyc = {
      q with
      cmp_v = (fun v1 v2 ->
          if v1 = v2 then Same_params
          else match v1, v2 with
            | a, b when (a = vi && b = vj) || (a = vj && b = vk) || (a = vk && b = vi) ->
              Right_of
            | a, b when (a = vj && b = vi) || (a = vk && b = vj) || (a = vi && b = vk) ->
              Left_of
            | _ -> Same_params);
    } in
    let coupled = numeric_formula "i = j + k ∧ j = k + 1 ∧ i + j <= 10 ∧ k + i <= 3" in
    let _, simplified = simplify q_cyc VarSet.empty coupled in
    let st_orig = satisfiable_exn coupled
    and st_simp = satisfiable_exn simplified in
    assert_bool "cyclic simplify preserves models"
      (implies_cnj st_orig simplified && implies_cnj st_simp coupled);
    let st_holds = holds q_cyc VarSet.empty empty_state coupled in
    assert_bool "cyclic holds entails k <= 1" (implies_cnj st_holds (numeric_formula "k <= 1"));
    let _, cyc_sb, cyc_rem =
      separate_subst q_cyc ~keep:VarSet.empty ~bvs:VarSet.empty ~apply:true
        (numeric_formula "i = j + k ∧ j = k + 1 ∧ k = 0") in
    assert_bool "cyclic separate_subst terminates and produces substitution"
      (not (VarMap.is_empty cyc_sb) || cyc_rem <> []));

  "#246: imported state rekeys across comparator and partial-order extensions" >:: (fun () ->
    let vi = VNam (Int_sort, "i")
    and vj = VNam (Int_sort, "j")
    and vk = VNam (Int_sort, "k")
    and vm = VNam (Int_sort, "m") in
    (* 1. [satisfiable ~state] and [implies_cnj] on a state built by [holds] under a different order. *)
    let q_ord = make_q ~unis:[] [vk; vj; vi; vm] in
    let st_holds = holds q_ord VarSet.empty empty_state (numeric_formula "m <= i + j + k") in
    (match satisfiable ~state:st_holds (numeric_formula "i = 0 ∧ j + k + 1 <= m") with
     | Left _ -> ()
     | Right _ ->
       assert_failure "expected contradiction extending holds state under state_cmp_v");
    assert_bool "implies_cnj matches holds state regardless of monomial order"
      (implies_cnj st_holds (numeric_formula "m <= k + j + i"));
    (* 2. Incremental [holds] under a partial-order oracle whose fresh closure ranks [i, j] differently. *)
    let q_part = {
      q with
      cmp_v = (fun v1 v2 ->
          if v1 = v2 then Same_quant
          else if v1 = vm then Right_of
          else if v2 = vm then Left_of
          else if v1 = vi && v2 = vk then Right_of
          else if v1 = vk && v2 = vi then Left_of
          else Same_quant);
    } in
    let st_part = holds q_part VarSet.empty empty_state (numeric_formula "k <= j ∧ m = i + j") in
    let contradicted =
      try ignore (holds q_part VarSet.empty st_part (numeric_formula "m = i + j + 1")); false
      with Terms.Contradiction _ -> true in
    assert_bool "extending partial-order holds state detects contradiction" contradicted;
    (* 3. [empty_q] fast path matches reverse variable name order. *)
    let cmp_empty = make_cmp empty_q in
    assert_equal ~msg:"empty_q matches reverse name order"
      (compare vj vi) (cmp_empty vi vj);
    (* 4. Reusing one [make_cmp] closure across incremental [holds] and
       [abductive_holds] calls preserves both results and contradictions. *)
    let cmp_part = make_cmp q_part in
    let st_shared = holds ~cmp_v:cmp_part q_part VarSet.empty empty_state
        (numeric_formula "k <= j ∧ m = i + j") in
    let st_shared, viol =
      abductive_holds ~cmp_v:cmp_part q_part ~bvs:(vars_of_list [vi; vj])
        st_shared (numeric_formula "i <= j") in
    assert_equal ~msg:"no quantifier violation for non-universal variables" [] viol;
    let shared_contr =
      try ignore (abductive_holds ~cmp_v:cmp_part q_part ~bvs:VarSet.empty
                    st_shared (numeric_formula "m = i + j + 1")); false
      with Terms.Contradiction _ -> true in
    assert_bool "shared comparator still detects contradiction" shared_contr);

  "pruning keeps bounds that fail on an equality face" >:: (fun () ->
    let check premise conclusion redundant =
      let guard = numeric_formula premise and goal = numeric_formula conclusion in
      let kept = prune_redundant q ~guard ~initstep:false goal in
      assert_equal ~msg:conclusion ~printer:string_of_bool redundant (kept = []);
      let entails = try implies_cnj (satisfiable_exn (guard @ kept)) goal
        with Terms.Contradiction _ -> true in
      assert_bool "the pruned formula still entails the goal under its guard" entails in
    check "n1=0" "min(1,2)<=n1" false;
    check "n1=0" "min(-1,2)<=n1" true;
    check "n1=max(n2,n3)" "n1+1<=max(n2,n3)" false;
    check "n1=max(n2,n3)" "n1+1<=max(n2,n3+1)" false;
    check "n1=max(n2,n3)" "n1<=max(n2+1,n3+1)" true;
    check "n1=min(n2,n3)" "min(n2,n3)<=n1+ -1" false);

  "initial generalization may forget an extremum that pruning must keep" >:: (fun () ->
    let f = numeric_formula
      "n2=min(n1,0) ∧ n2=max(0,n2) ∧ n2=max(0,n1) ∧ n2=min(n2,0) ∧ n2=max(n2,n1)" in
    let exact = prune_redundant q ~initstep:true f
    and general = prune_redundant q ~allow_weakening:true ~initstep:true f in
    assert_bool "exact simplification preserves both equalities"
      (implies_cnj (satisfiable_exn exact) (numeric_formula "n1=0 ∧ n2=0"));
    assert_bool "every supplier satisfies the proposed generalization"
      (implies_cnj (satisfiable_exn f) general);
    assert_bool "the early summary also admits positive equal arguments"
      (implies_cnj (satisfiable_exn (numeric_formula "n1=1 ∧ n2=1")) general));

  "widen against every supplier on the public interface" >:: (fun () ->
    let old = numeric_formula "n1<=n2 ∧ n2<=max(n1+20,0)" in
    let summary = numeric_formula "n1<=n2" in
    let public = NumDefs.fvs_formula old in
    let check interface branches expected =
      let result = converge q ~initstep:false
          ~suppliers:(interface, List.map numeric_formula branches) old summary in
      assert_equal ~printer:string_of_bool expected
        (implies_cnj (satisfiable_exn result) old) in
    let base = "n2=n1" and left = "n2<=n1+19" and right = "n2<=0" in
    check public [base; left; right] true;
    check public [base; left; "n2<=n1+21"] false;
    check public [base; "0<=n1"] false;
    check public [] false;
    check VarSet.empty [base; left; right] false);

  "a stalled jump narrows the cap on its existing interface" >:: (fun () ->
    let old = numeric_formula "n1<=max(n2+20,n3)"
    and tighter = numeric_formula "n1<=max(n3,n2+19)"
    and other = numeric_formula "n4<=max(n1,n3)" in
    let check recover_caps interface expected =
      let result = converge q ~recover_caps ~initstep:false
          ~suppliers:(interface, []) old (tighter @ other) in
      let state = satisfiable_exn result in
      assert_equal ~printer:string_of_bool expected (implies_cnj state tighter);
      assert_bool "an unrelated witness stays out" (not (implies_cnj state other)) in
    check false (fvs_formula old) false;
    check true (fvs_formula old) true;
    check true VarSet.empty false);

  "keep a supplier extremum only when every branch proves it" >:: (fun () ->
    let cap = numeric_formula "n1<=max(n2+19,0)" in
    let preserve = fvs_formula cap in
    let target_vs = fvs_formula (numeric_formula "n1=0")
    and param_bvs = fvs_formula (numeric_formula "n2=0") in
    let check extra expected =
      let branches = ["n1=0"; "0<=n1 ∧ n1<=max(n2+19,0)"] @ extra in
      let _, _, result, _ = disjelim q ~target_vs ~preserve ~param_bvs
          ~bvs:VarSet.empty ~guess:false ~initstep:false
          (List.map (fun s -> [], numeric_formula s) branches) in
      assert_equal ~printer:string_of_bool expected
        (implies_cnj (satisfiable_exn result) cap) in
    check [] true;
    check ["n1=1"] false);

  "instantiate caller thresholds on the supplier result" >:: (fun () ->
    let cap = numeric_formula "n1<=max(n2+19,0)" in
    let target_vs = fvs_formula (numeric_formula "n1=0")
    and param_bvs = fvs_formula (numeric_formula "n2=0") in
    let check extra expected =
      let branches = ["n1=0"; "0<=n1 ∧ n1<=n2+19"] @ extra in
      let _, _, result, _ = disjelim q ~target_vs ~preserve:(fvs_formula cap)
          ~previous:(numeric_formula "n8<=max(n9+20,0)") ~param_bvs
          ~bvs:VarSet.empty ~guess:false ~initstep:false
          (List.map (fun s -> [], numeric_formula s) branches) in
      assert_bool "no caller-local variable escapes"
        (VarSet.subset (fvs_formula result) (fvs_formula cap));
      assert_equal ~printer:string_of_bool expected
        (implies_cnj (satisfiable_exn result) cap) in
    check [] true;
    check ["n1=1"] false);

  "extrema on ground inputs" >:: (fun () ->
    let goals = List.map (fun (text, holds) -> text, numeric_formula text, holds)
        ["n1 = max(n2,n3)", (fun x y z -> x = max y z);
         "n1 = min(n2,n3)", (fun x y z -> x = min y z);
         "n1 <= max(n2,n3)", (fun x y z -> x <= max y z);
         "min(n2,n3) <= n1", (fun x y z -> min y z <= x)] in
    for x = -2 to 2 do
      for y = -2 to 2 do
        for z = -2 to 2 do
          let given = Printf.sprintf "n1=%d ∧ n2=%d ∧ n3=%d" x y z in
          let st = satisfiable_exn (numeric_formula given) in
          List.iter (fun (text, goal, holds) ->
            assert_equal ~msg:(given ^ " implies " ^ text) ~printer:string_of_bool
              (holds x y z) (implies_cnj st goal)) goals
        done
      done
    done);

  "extrema under substitutions" >:: (fun () ->
    let feasible batches =
      try
        ignore (List.fold_left (fun state batch ->
          satisfiable_exn ~state (numeric_formula batch)) empty_state batches);
        true
      with Terms.Contradiction _ -> false in
    let values = "n1=0 ∧ n2=2 ∧ n3=1" in
    List.iter (fun (atom, expected) ->
      List.iter (fun batches ->
        assert_equal ~msg:(String.concat " then " batches) ~printer:string_of_bool
          expected (feasible batches))
        [[values ^ " ∧ " ^ atom]; [values;atom]; [atom;values]])
      ["min(n1,n2)<=n3", true; "n3<=max(n1,n2)", true;
       "n1+1<=max(n1,n1)", false; "min(n2,n3)<=n1", false;
       "n1=min(n1,n2)", true; "n1=max(n1,n2)", false]);

  "joint feasibility of extremum alternatives" >:: (fun () ->
    let possible batches = List.fold_left (fun state batch ->
        match state with
        | Aux.Left _ -> state
        | Aux.Right state -> satisfiable ~state (numeric_formula batch))
        (Aux.Right empty_state) batches |> Aux.is_right in
    let corners = ["1<=max(n1,n2)"; "1<=max(-n1,n2)";
                   "1<=max(n1,-n2)"; "1<=max(-n1,-n2)"] in
    List.iter (fun atoms ->
        assert_bool "no common choice" (not (possible [String.concat " ∧ " atoms]));
        assert_bool "incremental, either order" (not (possible atoms || possible (List.rev atoms))))
      [corners; ["n3=max(n1,n2)"; "n1+1<=n3"; "n2+1<=n3"]];
    List.iter (fun missing -> assert_bool "any three corners have a witness"
        (possible (List.filter ((<>) missing) corners))) corners);
  "an early counterexample among many extrema" >:: (fun () ->
    let rec constraints n acc =
      if n = 0 then acc else
        let atom = Printf.sprintf "min(n%d,n%d)<=n%d" (3*n) (3*n+1) (3*n+2) in
        constraints (n-1) (atom :: acc) in
    let st = satisfiable_exn (numeric_formula (String.concat " ∧ " (constraints 30 []))) in
    assert_bool "the independent n1 is unrestricted"
      (not (implies_cnj st (numeric_formula "n1<=0"))));

  "extrema across alternatives" >:: (fun () ->
    List.iter (fun (given, goal, expected) ->
      let st = satisfiable_exn (numeric_formula given) in
      assert_equal ~msg:(given ^ " implies " ^ goal) ~printer:string_of_bool
        expected (implies_cnj st (numeric_formula goal)))
      ["min(n1,n2) <= n3 ∧ n3+1 <= n2", "n1 <= n3", true;
       "min(n1,n2) <= n3", "n1 <= n3", false;
       "n1+n2=0 ∧ n3=0", "min(n1,n2) <= n3", true;
       "n1+n2=0 ∧ n3=0", "n3 <= max(n1,n2)", true;
       "n1+n2=0 ∧ n3= -1", "min(n1,n2) <= n3", false;
       "n1<=n3 ∧ n2<=n3", "n3=max(n1,n2)", false;
       "n1=0 ∧ n1+n2<=2 n3 ∧ n2=max(n3,n1)", "n2=n1+n3", true;
       "n1<=n2 ∧ n2<=n3 ∧ n3<=n1 ∧ n4<=n1 ∧ n2<=n4", "n4=n3", true;
       "n1<=n2 ∧ n2<=n3 ∧ n1<=n3", "n1=n3", false]);

  "a capped check gives up where elimination creates thousands of rows" >:: (fun () ->
    (* A state from a guard search of kept_tap (driver 28), saved before
       the guard-variable limit of #42. Adding the side created 2,263 rows
       and took 16 s when implied rows were found by subtraction. *)
    let state = satisfiable_exn (numeric_formula (
       "0 = n192 + n193 ∧ n191 + n194 ≤ 0 ∧ 6 n190 + n191 + n194 ≤ 0 ∧ " ^
       "5 n190 + n191 + n194 ≤ 0 ∧ n190 + n191 + n194 ≤ 0 ∧ " ^
       "n191 + 5 n192 + n194 ≤ 0 ∧ 5 n189 + n191 + 5 n192 + n194 ≤ 0 ∧ " ^
       "6 n188 + 5 n189 + n191 + 5 n192 + n194 ≤ 0 ∧ " ^
       "5 n188 + 5 n189 + n191 + 5 n192 + n194 ≤ 0 ∧ " ^
       "4 n188 + 5 n189 + n191 + 5 n192 + n194 ≤ 0 ∧ " ^
       "2 n188 + 5 n189 + n191 + 5 n192 + n194 ≤ 0 ∧ " ^
       "n188 + 5 n189 + n191 + 5 n192 + n194 ≤ 0 ∧ " ^
       "n191 + 5 n192 + n194 ≤ n189 ∧ 6 n188 + n191 + 5 n192 + n194 ≤ n189 ∧ " ^
       "5 n188 + n191 + 5 n192 + n194 ≤ n189 ∧ " ^
       "4 n188 + n191 + 5 n192 + n194 ≤ n189 ∧ " ^
       "2 n188 + n191 + 5 n192 + n194 ≤ n189 ∧ " ^
       "n188 + n191 + 5 n192 + n194 ≤ n189 ∧ " ^
       "6 n190 + n191 + 5 n192 + n194 ≤ 0 ∧ " ^
       "5 n189 + 6 n190 + n191 + 5 n192 + n194 ≤ 0 ∧ " ^
       "6 n188 + 5 n189 + 6 n190 + n191 + 5 n192 + n194 ≤ 0 ∧ " ^
       "5 n188 + 5 n189 + 6 n190 + n191 + 5 n192 + n194 ≤ 0 ∧ " ^
       "4 n188 + 5 n189 + 6 n190 + n191 + 5 n192 + n194 ≤ 0 ∧ " ^
       "2 n188 + 5 n189 + 6 n190 + n191 + 5 n192 + n194 ≤ 0 ∧ " ^
       "n188 + 5 n189 + 6 n190 + n191 + 5 n192 + n194 ≤ 0 ∧ " ^
       "6 n190 + n191 + 5 n192 + n194 ≤ n189 ∧ " ^
       "6 n188 + 6 n190 + n191 + 5 n192 + n194 ≤ n189 ∧ " ^
       "5 n188 + 6 n190 + n191 + 5 n192 + n194 ≤ n189 ∧ " ^
       "4 n188 + 6 n190 + n191 + 5 n192 + n194 ≤ n189 ∧ " ^
       "2 n188 + 6 n190 + n191 + 5 n192 + n194 ≤ n189 ∧ " ^
       "n188 + 6 n190 + n191 + 5 n192 + n194 ≤ n189 ∧ " ^
       "5 n190 + n191 + 5 n192 + n194 ≤ 0 ∧ n190 + n191 + 5 n192 + n194 ≤ 0 ∧ " ^
       "n191 + 4 n192 + n194 ≤ 0 ∧ 6 n190 + n191 + 4 n192 + n194 ≤ 0 ∧ " ^
       "5 n190 + n191 + 4 n192 + n194 ≤ 0 ∧ n190 + n191 + 4 n192 + n194 ≤ 0 ∧ " ^
       "n191 + n194 ≤ n192 ∧ 5 n189 + n191 + n194 ≤ n192 ∧ " ^
       "6 n188 + 5 n189 + n191 + n194 ≤ n192 ∧ " ^
       "5 n188 + 5 n189 + n191 + n194 ≤ n192 ∧ " ^
       "4 n188 + 5 n189 + n191 + n194 ≤ n192 ∧ " ^
       "2 n188 + 5 n189 + n191 + n194 ≤ n192 ∧ " ^
       "n188 + 5 n189 + n191 + n194 ≤ n192 ∧ n191 + n194 ≤ n189 + n192 ∧ " ^
       "6 n188 + n191 + n194 ≤ n189 + n192 ∧ " ^
       "5 n188 + n191 + n194 ≤ n189 + n192 ∧ " ^
       "4 n188 + n191 + n194 ≤ n189 + n192 ∧ " ^
       "2 n188 + n191 + n194 ≤ n189 + n192 ∧ " ^
       "n188 + n191 + n194 ≤ n189 + n192 ∧ 6 n190 + n191 + n194 ≤ n192 ∧ " ^
       "5 n189 + 6 n190 + n191 + n194 ≤ n192 ∧ " ^
       "6 n188 + 5 n189 + 6 n190 + n191 + n194 ≤ n192 ∧ " ^
       "5 n188 + 5 n189 + 6 n190 + n191 + n194 ≤ n192 ∧ " ^
       "4 n188 + 5 n189 + 6 n190 + n191 + n194 ≤ n192 ∧ " ^
       "2 n188 + 5 n189 + 6 n190 + n191 + n194 ≤ n192 ∧ " ^
       "n188 + 5 n189 + 6 n190 + n191 + n194 ≤ n192 ∧ " ^
       "6 n190 + n191 + n194 ≤ n189 + n192 ∧ " ^
       "6 n188 + 6 n190 + n191 + n194 ≤ n189 + n192 ∧ " ^
       "5 n188 + 6 n190 + n191 + n194 ≤ n189 + n192 ∧ " ^
       "4 n188 + 6 n190 + n191 + n194 ≤ n189 + n192 ∧ " ^
       "2 n188 + 6 n190 + n191 + n194 ≤ n189 + n192 ∧ " ^
       "n188 + 6 n190 + n191 + n194 ≤ n189 + n192 ∧ " ^
       "5 n190 + n191 + n194 ≤ n192 ∧ n190 + n191 + n194 ≤ n192 ∧ 1 ≤ n191 ∧ " ^
       "1 ≤ n188")) in
    let side = numeric_formula "1 ≤ n194" in
    assert_raises (Projection_limit Rows)
      (fun () -> satisfiable ~max_rows:1000 ~state side);
    (* The state bounds n194 by -n191 ≤ -1. *)
    assert_bool "the uncapped check refutes the side"
      (not (Aux.is_right (satisfiable ~state side))));

  "#328: abd_branches bounds guard implication across branches" >:: (fun () ->
    (* Each ordered pair of upper bounds costs a strict projection row.
       Splitting one premise takes the same 512 branches to 513 cases.
       The last branch also requires an independent bound on z. *)
    let run premise =
      let bounds = List.init 510 (fun i ->
          Printf.sprintf "x <= %d" i, "y <= 0") in
      let budget = GuardBudget.make_guard_search_budget () in
      let ans = GuardBudget.with_guard_search_budget budget
          (row_test_abduction (bounds @ [premise, "y <= 0"; "", "z <= 0"])) in
      let expected = numeric_formula "y <= 0 ∧ z <= 0" in
      assert_bool "all goals survive the cap"
        (implies_cnj (satisfiable_exn ans) expected &&
         implies_cnj (satisfiable_exn expected) ans);
      guard_work_used budget in
    let at_limit = run "x <= 510"
    and over_limit = run "x <= 510 ∧ w = min(0, w1)" in
    assert_bool (Printf.sprintf "expected pairwise work at 512, got %d" at_limit)
      (at_limit >= 511 * 510);
    assert_bool (Printf.sprintf "expected bounded work at 513, got %d" over_limit)
      (over_limit < 10 * 513));

  "#328: guards prune impossible arms above the cap" >:: (fun () ->
    let bounds = List.init 510 (fun i ->
        Printf.sprintf "x <= %d" i, "x <= 513") in
    List.iter (fun guard ->
        let ans = row_test_abduction
            (bounds @ ["0 = min(i, 1 + -i)", "i <= 0"; guard, "i <= 0"]) () in
        assert_equal ~msg:guard ~printer:(Terms.pr_to_str pr_formula)
          (numeric_formula "i <= 0") ans)
      [""; "i <= 1"]);

  "#654: abd_branches skips the guard scan when allowance is zero" >:: (fun () ->
    (* Each redundant branch [x <= 0 |- x <= 1] charges one strict row in
       [guard_implies] during the guard scan and two rows inside [abd_simple].
       At 130,816 surviving cases the allowance [(261,632 - n) / (n - 1)] is 1,
       so the scan runs and keeps the single unconditional guard [i <= 0] that
       prunes the impossible [i = 1] arm of [0 = min(i, 1 - i)].
       At 130,817 surviving cases the allowance is 0, so the scan is skipped
       and the enclosing guard-work budget stays available for abduction. *)
    let redundant = true, [], numeric_formula "x <= 0", numeric_formula "x <= 1" in
    let guard_br = true, [], [], numeric_formula "i <= 0" in
    let split_br =
      true, [], numeric_formula "0 = min(i, 1 + -i)", numeric_formula "i <= 0" in
    let public = fvs_formula (numeric_formula "x <= 0 ∧ i <= 0") in
    let run_budgeted branches =
      let budget = GuardBudget.make_guard_search_budget () in
      let ans =
        GuardBudget.with_guard_search_budget budget (fun () ->
            snd (abd q ~bvs:public ~xbvs:[] ~upward_of:q.upward_of
                   ~nonparam_vars:VarSet.empty ~discard:[] branches)) in
      ans, guard_work_used budget, GuardBudget.guard_budget_intervened budget in
    let fit_fillers = 130_813 in
    let ans_fit, used_fit, intervened_fit =
      run_budgeted (List.init fit_fillers (fun _ -> redundant) @ [split_br; guard_br]) in
    assert_equal ~msg:"130,816 cases still keep one guard to prune i = 1"
      ~printer:(Terms.pr_to_str pr_formula)
      (numeric_formula "i <= 0") ans_fit;
    assert_bool "default budget should not intervene at 130,816" (not intervened_fit);
    assert_bool
      (Printf.sprintf "expected scan plus abduction work >= %d at 130,816, got %d"
         (3 * fit_fillers) used_fit)
      (used_fit >= 3 * fit_fillers);
    let skip_fillers = 130_816 in
    (* 300,000 covers abduction alone (2 * 130,816 rows). A guard scan
       would raise the cost to 3 * 130,816 rows. *)
    let ans_skip, used_skip, intervened_skip =
      with_ref GuardBudget.guard_abduction_work 300_000 (fun () ->
          run_budgeted (List.init skip_fillers (fun _ -> redundant) @ [guard_br])) in
    assert_equal ~msg:"130,817 cases still abduce i <= 0"
      ~printer:(Terms.pr_to_str pr_formula)
      (numeric_formula "i <= 0") ans_skip;
    assert_bool "skipping the zero-allowance scan leaves budget for abduction"
      (not intervened_skip);
    assert_bool
      (Printf.sprintf "expected 130,817 work (%d) to drop by at least 130,000 below 130,816 (%d)"
         used_skip used_fit)
      (used_fit - used_skip >= 130_000));

  "row limit stops the discarded-case replay" >:: (fun () ->
    (* The answer makes the first premise dead. The final replay still
       has to establish that fact before returning the answer. *)
    assert_abduction_row_limit ~check:"abd_branches.check_discarded" ~limit:1 ~used:1
      ["i+k<=k ∧ i+k+1<=2", "0<=i+j"; "", "1<=2 i"] (numeric_formula "1<=2 i"));

  "row limit stops numeric candidate validation" >:: (fun () ->
    assert_abduction_row_limit ~check:"abd_branches.validate" ~limit:2 ~used:2
      ["", "j<=0 ∧ -j<=2"; "-k<=2", "i+j+1<=2 ∧ 0<=-k ∧ j<=1"]
      (numeric_formula "k<=0 ∧ j<=0 ∧ -j<=2 ∧ i<=1"));

  "row limit stops preparing answer validation" >:: (fun () ->
    assert_abduction_row_limit ~check:"abd_branches.validation" ~limit:0 ~used:0
      ["", "2<=2 i"; "i+j<=i+1", "j+k+1<=-k ∧ -i=-i"; "-k<=2 j", "2 k<=2 i"]
      (numeric_formula "k+1<=0 ∧ 1<=i"));

  "row limit stops the strict abduction implication" >:: (fun () ->
    (* With a linear premise, only the strict solve spends projection rows. *)
    assert_abduction_row_limit ~check:"abd_simple.initial_implies" ~limit:0 ~used:0
      ["0<=i", "0<=i"] []);

  "row limit in a kept-dead retry preserves the first rejection" >:: (fun () ->
    (* Two identical split-extremum branches discard each other's i = 1 case
       against j <= 0; replaying the discarded case fails. Keeping it in the
       retry adds i <= j (bounding i above by j <= 0), which pairs with the
       lower-bound branch on i to exceed the row limit. *)
    let split_branch =
      true, [], numeric_formula "0=min(i, 1 + -i) ∧ 0<=j", numeric_formula "i<=j" in
    let branches =
      [split_branch;
       split_branch;
       true, [], numeric_formula "0<=i ∧ i<=2", numeric_formula "j<=0";
       true, [], numeric_formula "k<=i ∧ m<=i ∧ l<=i", numeric_formula "j<=0"] in
    let public = vars_of_list (List.map (fun v -> VNam (Int_sort, v)) ["i"; "j"; "k"; "m"; "l"]) in
    let q_params = {q with cmp_v = (fun _ _ -> Same_params)} in
    let run () = abd q_params ~bvs:public ~xbvs:[] ~upward_of:q.upward_of
        ~nonparam_vars:VarSet.empty ~discard:[] branches in
    let rejection disabled = Strategy.without disabled (fun () ->
        with_search_rows 2 (fun () -> Trace.capture (fun () ->
            match run () with
            | _ -> assert_failure "abduction returned an answer"
            | exception Terms.Contradiction (Num_sort, msg, _, _) -> msg))) in
    let first, first_lines = rejection ["keep_discarded_retry"] in
    assert_bool first (String.starts_with ~prefix:"A branch discarded as dead code" first);
    assert_bool ("pass 1 hit a row limit:\n" ^ String.concat "\n" first_lines)
      (not (List.exists (String.starts_with ~prefix:"TRACE num_limit ") first_lines));
    let retried, lines = rejection [] in
    assert_equal ~printer:Fun.id first retried;
    assert_row_stop ~check:"abd_branches.validate" ~used:2 ~limit:2 lines;
    let _, answer = run () in
    assert_bool "the default budget lets the retry establish the answer"
      (implies_cnj (satisfiable_exn answer) (numeric_formula "i<=j ∧ j<=0")));

  "row limit in the unsplit retry preserves the first rejection" >:: (fun () ->
    (* Splitting lets the witness equation stand on its own. The unsplit
       retry has to project with both that equation and the minimum. *)
    assert_retry_row_stop ~retry:"unsplit_retry" ~disabled:["fixed_for_retry"; "keep_discarded_retry"]
      ~check:"abd_simple.loop_implies" ~limit:1 ~used:1
      ["0 <= k", "m = 2 ∧ min(2 k,m) <= 0"; "n+1 <= 2", "1 <= -1"]);

  "row limit in the constant retry preserves the first rejection" >:: (fun () ->
    (* Fixing n at zero turns the middle premise into opposite bounds on m.
       The contradictory equation on j and l lets guard pruning drop that
       branch before validation on the direct pass without adding j or l to
       the constant map. *)
    assert_retry_row_stop ~retry:"fixed_for_retry" ~disabled:["unsplit_retry"; "keep_discarded_retry"]
      ~check:"abd_branches.prepare" ~limit:0 ~used:0
      ["", "n = min(0,0) ∧ j = l"; "j = l + 1 ∧ m + n <= k ∧ 0 <= m + -n", "";
       "k = -k", "m = 2 ∧ m = min(n+1,n)"]);

  "row limit stops ranking more general candidates" >:: (fun () ->
    let saved = !more_general in
    more_general := true;
    Fun.protect ~finally:(fun () -> more_general := saved) (fun () ->
        assert_abduction_row_limit ~check:"abd_simple.rank" ~limit:3 ~used:3
          ["2 j<=k ∧ i<=i+j+1", "0<=j ∧ 0<=k+1";
           "min(2,j+k+1)<=i+1 ∧ i+j<=-i", "j+k+1<=j"; "", "i+j+1<=j"]
          (numeric_formula "2<=j ∧ i+1<=0")));

  "row limit leaves a cyclic implication unproved" >:: (fun () ->
    let i = VNam (Int_sort, "i") in
    let guard = numeric_formula "0<=i" in
    let run () = Cycles.replay_cycle ~params:[i] ~guard ~fields:[] guard dummy_loc in
    let proved, lines = with_search_rows 0 (fun () -> Trace.capture run) in
    assert_bool "the exhausted replay has no proof" (not proved);
    assert_row_stop ~check:"replay_cycle.implies" ~used:0 ~limit:0 lines;
    assert_bool "one row establishes the implication" (with_search_rows 1 run));

  "cyclic replay charges the whole prefix before each pivot (#608)" >:: (fun () ->
    let x = VNam (Num_sort, "x") in
    (* The solver visits the lower bounds in increasing order. Each
       forces a pivot, with zero, one and two earlier rows respectively. *)
    let domain = numeric_formula "3 <= x ∧ 2 <= x ∧ 1 <= x" in
    let run () = Cycles.replay_cycle ~params:[x] ~guard:[] ~fields:[] domain dummy_loc in
    let proved, lines = with_search_rows 3 (fun () -> Trace.capture run) in
    assert_bool "the last pivot needs two rows" (not proved);
    assert_row_stop ~check:"replay_cycle.implies" ~used:2 ~limit:3 lines;
    assert_bool "four rows cover all three pivots" (with_search_rows 4 run);
    (* With no fields, word closure checks feasibility twice, once
       before replay and once when selecting replay's parent cells. *)
    let close () = Cycles.word_cycle_guard ~params:[x] ~guard:domain ~fields:[] dummy_loc in
    assert_equal Cycles.Outside_directions (with_ref abd_timeout_count 7 close);
    assert_bool "eight steps cover both feasibility checks"
      (match with_ref abd_timeout_count 8 close with Cycles.Cycle_guard _ -> true | _ -> false));

  "switched-axis rational cyclic replay stays within a tight row budget (#336)" >:: (fun () ->
    let params = List.map (fun n -> VNam (Num_sort, n)) ["x"; "y"; "z"; "w"] in
    let field terms = List.map (fun s -> match numeric_formula ("x1=" ^ s) with
        | [Eq (_, term, _)] -> term | _ -> assert false) terms in
    let fields = List.map field [
      ["3/5 x + -4/5 y"; "4/5 x + 3/5 y"; "z"; "2 w"];
      ["x"; "y"; "-z"; "2 w"];
    ] in
    let guard = numeric_formula "x + z <= 1 + w" in
    let domain_rows = [
      "1 <= w";
      "x + z <= 1 + w";
      "3/5 x + -4/5 y + z <= 1 + 2 w";
      "x + -z <= 1 + 2 w";
      "-7/25 x + -24/25 y + z <= 1 + 4 w";
      "3/5 x + -4/5 y + -z <= 1 + 4 w";
      "-117/125 x + -44/125 y + z <= 1 + 8 w";
      "-7/25 x + -24/25 y + -z <= 1 + 8 w";
      "-117/125 x + -44/125 y + -z <= 1 + 16 w";
      "-527/625 x + 336/625 y + z <= 1 + 16 w";
      "-527/625 x + 336/625 y + -z <= 1 + 32 w";
      "-237/3125 x + 3116/3125 y + z <= 1 + 32 w";
    ] in
    let domain = numeric_formula (String.concat " ∧ " domain_rows) in
    let run () = Cycles.replay_cycle ~params ~guard ~fields domain dummy_loc in
    let pinned_budget = 1461 in
    let proved, lines = with_search_rows pinned_budget (fun () -> Trace.capture run) in
    assert_bool "switched-axis replay succeeds within the pinned budget" proved;
    assert_equal ~printer:string_of_int 0
      (List.length (List.filter (String.starts_with ~prefix:"TRACE num_limit") lines));
    let stopped, stop_lines = with_search_rows (pinned_budget - 1) (fun () -> Trace.capture run) in
    assert_bool "one step under budget stops replay" (not stopped);
    assert_row_stop ~check:"replay_cycle.implies"
      ~used:(pinned_budget - 1) ~limit:(pinned_budget - 1) stop_lines;
    let incomplete = numeric_formula (String.concat " ∧ " (List.rev (List.tl (List.rev domain_rows)))) in
    assert_bool "dropping the final word guard breaks closure"
      (not (Cycles.replay_cycle ~params ~guard ~fields incomplete dummy_loc));
    (* Each implication check gets its own budget, matching [check]. *)
    let x = VNam (Num_sort, "x") and y = VNam (Num_sort, "y") in
    assert_bool "guard and identity field each get a fresh one-row budget"
      (with_search_rows 1 (fun () ->
           Cycles.replay_cycle ~params:[x] ~guard:(numeric_formula "x <= 0")
             ~fields:[[Lin (1, 1, x)]] (numeric_formula "x <= 0") dummy_loc));
    (* Exhausting the unprojected budget on a hidden index still tries projection. *)
    assert_bool "projected proof succeeds after unprojected replay hits a tight budget"
      (with_search_rows 2 (fun () ->
           Cycles.replay_cycle ~params:[x] ~guard:(numeric_formula "0 <= x")
             ~fields:[[Add [Lin (1, 1, x); Cst (1, 1)]]]
             (numeric_formula "0 <= x ∧ y = x + 1") dummy_loc));
    (* Non-linear / extremum guards still fall back to [check] when [cycle_rows] raises [Not_found]. *)
    assert_bool "extremum guard falls back to check and accepts a valid domain"
      (Cycles.replay_cycle ~params:[x; y] ~guard:(numeric_formula "min(x, y) <= 0")
         ~fields:[] (numeric_formula "x <= 0 ∧ 0 <= y") dummy_loc);
    assert_bool "extremum guard falls back to check and rejects an invalid domain"
      (not (Cycles.replay_cycle ~params:[x; y] ~guard:(numeric_formula "min(x, y) <= 0")
              ~fields:[] (numeric_formula "1 <= x ∧ 1 <= y") dummy_loc)));

  "a capped check answers as the uncapped one or not at all" >:: (fun () ->
    (* Random conjunctions over four variables, solved in two batches.
       Under every cap a check either raises [Projection_limit] or returns
       what the uncapped check returns. A check that completes under a cap
       completes under every larger one. *)
    let rand = Random.State.make [|43|] in
    let var i = VNam (Int_sort, "n" ^ string_of_int i) in
    let term () =
      Add (Cst (Random.State.int rand 9 - 4, 1) ::
           List.init (1 + Random.State.int rand 3) (fun _ ->
               Lin (Random.State.int rand 7 - 3, 1, var (Random.State.int rand 4)))) in
    let atom () = match Random.State.int rand 8 with
      | 0 -> Eq (term (), term (), dummy_loc)
      | 1 -> Opti (term (), term (), dummy_loc)
      | 2 -> Subopti (term (), term (), dummy_loc)
      | _ -> Leq (term (), term (), dummy_loc) in
    let outcome ?max_rows batches =
      match List.fold_left (fun state batch -> match state with
          | Aux.Left _ -> state
          | Aux.Right state -> satisfiable ?max_rows ~state batch)
          (Aux.Right empty_state) batches with
      | Aux.Left _ -> `Unsat
      | Aux.Right st -> `Sat (Format.asprintf "%a" pr_formula (formula_of_state st))
      | exception Projection_limit _ -> `Gave_up in
    let gave_up = ref 0 and completed = ref 0 in
    for _ = 1 to 300 do
      let batches = List.init 2 (fun _ ->
          List.init (2 + Random.State.int rand 6) (fun _ -> atom ())) in
      let full = outcome batches in
      let finished = ref false in
      for max_rows = 0 to 30 do
        match outcome ~max_rows batches with
        | `Gave_up ->
          assert_bool "a larger cap gives up again" (not !finished);
          incr gave_up
        | answer ->
          assert_bool "a capped answer is the uncapped one" (answer = full);
          finished := true; incr completed
      done
    done;
    assert_bool "some checks give up" (!gave_up > 0);
    assert_bool "some capped checks complete" (!completed > 0));

  "convex hull: basic cst" >::
    (fun () ->
      skip_if !debug "debug";
      Terms.reset_state ();
      Infer.reset_state ();
      (* try *)
      try
        Printexc.record_backtrace true;
        let brs = Parser.cn_branches Lexer.token
	  (Lexing.from_string " ⟹ n1 = n2 ∧ n3 <= n2 + 2
|  ⟹ n1 = n2 ∧ n3 <= n2
|  ⟹ n1 = n2 ∧ n3 <= n2 + 1") in
        let brs = List.map (fun (_, c) -> [], sort_formula c) brs in
        let preserve = List.fold_left
            (fun vs (_, br) -> VarSet.union vs (fvs_formula br))
            VarSet.empty brs in
        let bvs = VarSet.empty in
        let param_bvs = VarSet.empty in
        let vs, _, ans, _ = disjelim q ~target_vs:preserve
            ~guess:false ~initstep:false ~preserve ~param_bvs ~bvs brs in
        let ans = prune_redundant q ~initstep:true ans in
        ignore (Format.flush_str_formatter ());
        Format.fprintf Format.str_formatter "@[<2>∃%a.@ %a@]"
          (pr_sep_list "," pr_tyvar) vs pr_formula ans;
        assert_equal ~printer:(fun x -> x)
          "∃. n2 = n1 ∧ n3 ≤ n1 + 2"
          (Format.flush_str_formatter ())
      with (Report_toplevel _ | Terms.Contradiction _) as exn ->
        ignore (Format.flush_str_formatter ());
        Terms.pr_exception Format.str_formatter exn;
        assert_failure (Format.flush_str_formatter ())
      (* with exn ->
        Printexc.print_backtrace stdout;
        assert_failure (Printexc.to_string exn) *)
    );

  "convex hull: basic equations 1" >::
    (fun () ->
      skip_if !debug "debug";
      Terms.reset_state ();
      Infer.reset_state ();
      let old_max_subopti_postcond = !max_subopti_postcond in
      (* try *)
      try
        Printexc.record_backtrace true;
        let brs = Parser.cn_branches Lexer.token
	  (Lexing.from_string " ⟹ n1 = n3 ∧ n2 = n3
|  ⟹ n1 = n4 ∧ n2 = n4") in
        let brs = List.map (fun (_, c) -> [], sort_formula c) brs in
        let preserve = List.fold_left
            (fun vs (_, br) -> VarSet.union vs (fvs_formula br))
            VarSet.empty brs in
        let bvs = VarSet.empty in
        let param_bvs = VarSet.empty in
        max_subopti_postcond := 10;
        let vs, _, ans, _ = disjelim q ~target_vs:preserve
            ~guess:false ~initstep:false ~preserve ~bvs ~param_bvs brs in
        let ans = prune_redundant q ~initstep:false ans in
        max_subopti_postcond := old_max_subopti_postcond;
        ignore (Format.flush_str_formatter ());
        Format.fprintf Format.str_formatter "@[<2>∃%a.@ %a@]"
          (pr_sep_list "," pr_tyvar) vs pr_formula ans;
        assert_equal ~printer:(fun x -> x)
          "∃. n2 = n1 ∧ min (n3, n4)≤n2 ∧ n2≤max (n3, n4)"
          (Format.flush_str_formatter ())
      with (Report_toplevel _ | Terms.Contradiction _) as exn ->
        max_subopti_postcond := old_max_subopti_postcond;
        ignore (Format.flush_str_formatter ());
        Terms.pr_exception Format.str_formatter exn;
        assert_failure (Format.flush_str_formatter ())
      (* with exn ->
        Printexc.print_backtrace stdout;
        assert_failure (Printexc.to_string exn) *)
    );

  "convex hull: basic equations 2" >::
    (fun () ->
      skip_if !debug "debug";
      Terms.reset_state ();
      Infer.reset_state ();
      let old_max_subopti_postcond = !max_subopti_postcond in
      try
        Printexc.record_backtrace true;
        let brs = Parser.cn_branches Lexer.token
	  (Lexing.from_string " ⟹ n3 = n1 ∧ n4 = n1
|  ⟹ n3 = n2 ∧ n4 = n2") in
        let brs = List.map (fun (_, c) -> [], sort_formula c) brs in
        let preserve = List.fold_left
            (fun vs (_, br) -> VarSet.union vs (fvs_formula br))
            VarSet.empty brs in
        let bvs = VarSet.empty in
        let param_bvs = VarSet.empty in
        max_subopti_postcond := 10;
        let vs, _, ans, _ = disjelim q ~target_vs:preserve
            ~guess:false ~initstep:false ~preserve ~bvs ~param_bvs brs in
        let ans = prune_redundant q ~initstep:false ans in
        max_subopti_postcond := old_max_subopti_postcond;
        ignore (Format.flush_str_formatter ());
        Format.fprintf Format.str_formatter "@[<2>∃%a.@ %a@]"
          (pr_sep_list "," pr_tyvar) vs pr_formula ans;
        assert_equal ~printer:(fun x -> x)
          "∃. n4 = n3 ∧ n3≤max (n1, n2) ∧ min (n1, n2)≤n3"
          (Format.flush_str_formatter ())
      with (Report_toplevel _ | Terms.Contradiction _) as exn ->
        max_subopti_postcond := old_max_subopti_postcond;
        ignore (Format.flush_str_formatter ());
        Terms.pr_exception Format.str_formatter exn;
        assert_failure (Format.flush_str_formatter ())
      (* with exn ->
        Printexc.print_backtrace stdout;
        assert_failure (Printexc.to_string exn) *)
    );

  "convex hull: basic sides" >::
    (fun () ->
      skip_if !debug "debug";
      Terms.reset_state ();
      Infer.reset_state ();
      (* try *)
      try
        Printexc.record_backtrace true;
        let brs = Parser.cn_branches Lexer.token
	  (Lexing.from_string " ⟹ n1 <= n2 ∧ 0 <= n1 ∧ n2 <= 1
|  ⟹ n2 <= n1 + 2 ∧ 2 <= n2 ∧ n1 <= 1") in
        let brs = List.map (fun (_, c) -> [], sort_formula c) brs in
        let preserve = List.fold_left
            (fun vs (_, br) -> VarSet.union vs (fvs_formula br))
            VarSet.empty brs in
        let bvs = VarSet.empty in
        let param_bvs = VarSet.empty in
        let vs, _, ans, _ = disjelim q ~target_vs:preserve
            ~guess:false ~initstep:false ~preserve ~bvs ~param_bvs brs in
        ignore (Format.flush_str_formatter ());
        Format.fprintf Format.str_formatter "@[<2>∃%a.@ %a@]"
          (pr_sep_list "," pr_tyvar) vs pr_formula ans;
        assert_equal ~printer:(fun x -> x)
          "∃. 0 ≤ n1 ∧ n1 ≤ 1 ∧ n1 ≤ n2 ∧ n2 ≤ n1 + 2"
          (Format.flush_str_formatter ())
      with (Report_toplevel _ | Terms.Contradiction _) as exn ->
        ignore (Format.flush_str_formatter ());
        Terms.pr_exception Format.str_formatter exn;
        assert_failure (Format.flush_str_formatter ())
      (* with exn ->
        Printexc.print_backtrace stdout;
        assert_failure (Printexc.to_string exn) *)
    );

  "convex hull: basic angle" >::
    (fun () ->
      skip_if !debug "debug";
      Terms.reset_state ();
      Infer.reset_state ();
      let old_disjelim_rotations = !disjelim_rotations in
      (* try *)
      try
        Printexc.record_backtrace true;
        disjelim_rotations := 3;
        let brs = Parser.cn_branches Lexer.token
	  (Lexing.from_string " ⟹ n1 <= n2 ∧ 0 <= n1 ∧ n2 <= 1
|  ⟹ n2 <= n1 ∧ 2 <= n2 ∧ n1 <= 3") in
        let brs = List.map (fun (_, c) -> [], sort_formula c) brs in
        let preserve = List.fold_left
            (fun vs (_, br) -> VarSet.union vs (fvs_formula br))
            VarSet.empty brs in
        let bvs = VarSet.empty in
        let param_bvs = VarSet.empty in
        let vs, _, ans, _ = disjelim q ~target_vs:preserve
            ~guess:false ~initstep:false ~preserve ~bvs ~param_bvs brs in
        disjelim_rotations := old_disjelim_rotations;
        ignore (Format.flush_str_formatter ());
        Format.fprintf Format.str_formatter "@[<2>∃%a.@ %a@]"
          (pr_sep_list "," pr_tyvar) vs pr_formula ans;
        assert_equal ~printer:(fun x -> x)
          "∃. 0 ≤ n1 ∧ n1 ≤ 3 ∧ 2 n1 ≤ 3 n2 ∧ 3 n2 ≤ 2 n1 + 3"
          (Format.flush_str_formatter ())
      with (Report_toplevel _ | Terms.Contradiction _) as exn ->
        disjelim_rotations := old_disjelim_rotations;
        ignore (Format.flush_str_formatter ());
        Terms.pr_exception Format.str_formatter exn;
        assert_failure (Format.flush_str_formatter ())
      (* with exn ->
        Printexc.print_backtrace stdout;
        assert_failure (Printexc.to_string exn) *)
    );

  "#603: flatten a long sum without merging each prefix" >:: (fun () ->
    let n = 256 in
    let v i = VId (Int_sort, i) in
    let key i = Coord.of_var (v i) in
    let terms = List.init n (fun i -> Lin (1, 1, v i)) in
    let comparisons = ref 0 in
    let cmp_v x y = incr comparisons; compare x y in
    let row = flatten_term ~cmp_v dummy_loc
        (Add (terms @ [Add [Lin (-1, 1, v 0); Cst (3, 1)]])) in
    assert_equal (List.init (n-1) (fun i -> key (i+1), !/1), !/3, dummy_loc) row;
    assert_bool (Printf.sprintf "used %d variable comparisons" !comparisons)
      (!comparisons < 16 * n));

  "#603: a disjoint substitution shares the equation map" >:: (fun () ->
    let v i = VId (Int_sort, i) in
    let key i = Coord.of_var (v i) in
    let eqs = MonMap.singleton (key 0) ([key 1, !/1], !/0, dummy_loc) in
    let sb = MonMap.singleton (key 2) ([], !/0, dummy_loc) in
    let kept, popped = apply_sb_to_eqs ~cmp_v:compare ~sb eqs in
    assert_bool "untouched equations were rebuilt" (kept == eqs);
    assert_equal [] popped);

  "#1110: merging a few rows into a long worklist indexes only the rows they meet" >:: (fun () ->
    let x = Array.init 16 (fun i -> VId (Num_sort, i)) in
    let cmp_w = order_rows state_cmp_v in
    let row coeffs c = norm_w ~cmp_v:state_cmp_v
        (List.map (fun (i, k) -> Coord.of_var x.(i), Num.num_of_int k) coeffs, Num.num_of_int c, dummy_loc) in
    (* The definition: a row goes when one other row implies it. Of equal
       rows, the new one stays, or the earlier of two new ones. *)
    let implies (b, d, _) (a, c, _) = compare_comb a b = 0 && Num.le_num c d in
    let plain l1 l2 =
      let l2 = List.filter (fun e -> not (List.exists (fun r -> implies r e) l1)) l2 in
      let l1 = List.filter (fun e -> not (List.exists (fun r -> implies r e) l2)) l1 in
      let l1 = List.rev (List.fold_left (fun kept e ->
          if List.exists (fun r -> implies r e) kept then kept else e :: kept) [] l1) in
      List.merge cmp_w l1 l2 in
    let rng = Random.State.make [| 1110; 2 |] in
    let int lo hi = lo + Random.State.int rng (hi - lo + 1) in
    let shared = ref 0 in
    for _ = 1 to 500 do
      let rows n = List.sort cmp_w (List.init (int 1 n) (fun _ ->
          row (List.filter (fun (_, k) -> k <> 0) [0, int 0 2; 1, int 1 2]) (int (-3) 3))) in
      let l1 = rows 4 and l2 = rows 12 in
      let merged = merge_one_nonredund ~cmp_w l1 l2 in
      if List.length merged < List.length l1 + List.length l2 then incr shared;
      assert_equal ~printer:string_of_int (List.length (plain l1 l2)) (List.length merged);
      (* The very same rows, so equal ones are told apart too. *)
      List.iter2 (fun a b -> assert_bool "another row" (a == b)) (plain l1 l2) merged
    done;
    assert_bool "some rows were dropped" (!shared > 100);
    let n = 4096 in
    let digits i = List.init 12 (fun b -> b, 1 + (i lsr b) land 1) in
    let worklist = List.sort cmp_w (List.init n (fun i -> row (digits i) 0)) in
    let fresh = [row [12, 1; 13, 1] 0] in
    let before = Gc.minor_words () in
    let merged = merge_one_nonredund ~cmp_w fresh worklist in
    let words = (Gc.minor_words () -. before) /. float n in
    assert_equal ~printer:string_of_int (n + 1) (List.length merged);
    assert_bool (Printf.sprintf "%.0f words allocated for a row of the worklist" words)
      (words < 120.));
  "#603: colliding variable bits leave unrelated rows alone" >:: (fun () ->
    let v i = VId (Num_sort, i) in
    let key i = Coord.of_var (v i) in
    let x = (key 1) and y = (key (1 + Sys.int_size)) in
    let eqs = MonMap.singleton (key 0) ([y, !/1], !/0, dummy_loc) in
    let sb = MonMap.singleton x ([], !/5, dummy_loc) in
    let kept, popped = apply_sb_to_eqs ~cmp_v:compare ~sb eqs in
    assert_bool "a collision rewrote the map" (kept == eqs);
    assert_equal [] popped);

  "#603: fractional substitutions keep coefficients and the source span" >:: (fun () ->
    let v i = Coord.of_var (VId (Num_sort, i)) in
    let loc = at_guard_use dummy_loc dummy_loc in
    let x = v 0 and y = v 1 and z = v 2 in
    let half = Num.(!/1 // !/2) in
    let values = [!/0; !/1; !/(-1); half; !/min_int; Num.(!/max_int */ !/2)] in
    List.iter (fun k ->
        List.iter (fun c ->
            let sb = MonMap.singleton x ([z, !/(-1)], c, dummy_loc) in
            let check vars =
              let ms, d, lc = subst_w ~cmp_v:compare sb (vars, !/0, loc) in
              assert_equal loc lc;
              assert_equal ~cmp:Num.eq_num Num.(k */ c) d;
              assert_equal ~cmp:Num.eq_num Num.(k */ !/(-1)) (List.assoc z ms) in
            check [x, k];
            check [x, k; y, !/1]) values)
      [!/1; !/(-1); half; !/min_int]);

  "#603: pivots, factors and exact products pop in map order" >:: (fun () ->
    let v i = VId (Int_sort, i) in
    let key i = Coord.of_var (v i) in
    let const i = [], !/i, dummy_loc in
    let product i j = Coord.of_vars [v i; v j] in
    let row m = [m, !/1], !/0, dummy_loc in
    let last = Sys.int_size in
    let eqs = monmap_of_assoc
        ((product 300 300, const 9) ::
         (key 0, row (product 200 200)) ::
         (key 1, row (product 200 201)) ::
         List.init last (fun i -> key (i+2), const (i+2))) in
    let sb = monmap_of_assoc
        [key 200, const 2; product 200 201, const 7; key 300, const 1;
         key (last-1), const 0; key last, const 0] in
    let kept, popped = apply_sb_to_eqs ~cmp_v:compare ~sb eqs in
    assert_equal [const 8; const last; const (last-1)] popped;
    assert_equal (const 4) (MonMap.find (key 0) kept);
    assert_equal (const 7) (MonMap.find (key 1) kept);
    assert_equal last (MonMap.cardinal kept);
    assert_equal (const (last+1)) (MonMap.find (key (last+1)) kept));

  "#603: a shared RHS updates a dense set of rows" >:: (fun () ->
    let v i = VId (Num_sort, i) in
    let key i = Coord.of_var (v i) in
    let n = 2 * Sys.int_size in
    let eqs = monmap_of_assoc (List.init n (fun i ->
        key i, ([key (n + i mod 2), !/1], !/0, dummy_loc))) in
    let sb = MonMap.singleton (key (n+1)) ([], !/5, dummy_loc) in
    let kept, popped = apply_sb_to_eqs ~cmp_v:compare ~sb eqs in
    assert_equal [] popped;
    for i = 0 to n-1 do
      let expected = if i mod 2 = 0 then MonMap.find (key i) eqs
        else [], !/5, dummy_loc in
      assert_equal expected (MonMap.find (key i) kept)
    done);

  "#600" >::: product_tests;

  "#149: polynomial substitution, cancellation, and whole-row re-solving" >:: (fun () ->
    (* Variable substitution distributes through products. *)
    let st = satisfiable_exn (numeric_formula "n = k + 1 ∧ l = n * m") in
    assert_bool "n = k + 1 ∧ l = n * m implies l = k * m + m"
      (implies_cnj st (numeric_formula "l = k * m + m"));
    (* Degree-2 monomial pivot cancellation detects contradiction. *)
    (match satisfiable (numeric_formula "n * m = k ∧ k = n * m + 1") with
     | Aux.Left (Terms.Contradiction _) -> ()
     | Aux.Left exn -> assert_failure ("unexpected exn: " ^ Printexc.to_string exn)
     | Aux.Right _ -> assert_failure "expected contradiction on n*m = k ∧ k = n*m + 1");
    (* Whole-row reconstruction catches factor substitution creating the old pivot.
       Under state_cmp_v (reverse name order), k < j < i, so k*i*i pivots first and
       j = i*i pivots on j, rewriting the RHS of k*i*i = k*j + 1 into k*i*i + 1. *)
    let st0 = satisfiable_exn (numeric_formula "k * i * i = k * j + 1") in
    (match satisfiable ~state:st0 (numeric_formula "j = i * i") with
     | Aux.Left (Terms.Contradiction _) -> ()
     | Aux.Left exn -> assert_failure ("unexpected exn: " ^ Printexc.to_string exn)
     | Aux.Right _ ->
       assert_failure "expected contradiction after j = i*i turns k*i*i = k*j + 1 into 0 = 1");
    (* Same check for an inequality bound whose RHS matches the old pivot. *)
    let st1 = satisfiable_exn (numeric_formula "k * j + 1 ≤ k * i * i") in
    (match satisfiable ~state:st1 (numeric_formula "j = i * i") with
     | Aux.Left (Terms.Contradiction _) -> ()
     | Aux.Left exn -> assert_failure ("unexpected exn: " ^ Printexc.to_string exn)
     | Aux.Right _ ->
       assert_failure "expected contradiction after j = i*i turns k*j + 1 <= k*i*i into 1 <= 0");
    (* Higher degree monomials cancel, shared products unify equalities, and
       separate_subst retains composite equations. *)
    let st3 = satisfiable_exn (numeric_formula "n = k + 1 ∧ l = n * m * i") in
    assert_bool "degree 3 distribution"
      (implies_cnj st3 (numeric_formula "l = k * m * i + m * i"));
    let st_shared = satisfiable_exn (numeric_formula "n * m = i ∧ n * m = j") in
    assert_bool "shared product n*m = i ∧ n*m = j implies i = j"
      (implies_cnj st_shared (numeric_formula "i = j"));
    let _, _, residual =
      separate_subst q ~keep:VarSet.empty ~apply:true (numeric_formula "n * m = 1") in
    assert_bool "purely composite equation n * m = 1 stays in residual"
      (implies_cnj (satisfiable_exn residual) (numeric_formula "n * m = 1"));
    (* Re-pivoting a nonlinear bound whose rewritten RHS sorts ahead of its old
       pivot avoids cyclic bounds in trans_affine. *)
    let st_ord = satisfiable_exn (numeric_formula "m * k ≤ m * j") in
    let st_ord = satisfiable_exn ~state:st_ord (numeric_formula "j = i * i") in
    let st_ord = satisfiable_exn ~state:st_ord (numeric_formula "m * i * i ≤ m * k") in
    let st_ord = satisfiable_exn ~state:st_ord (numeric_formula "m * i * i * i ≤ m * i * i") in
    assert_bool "cyclic bound avoided and equality derived"
      (implies_cnj st_ord (numeric_formula "m * i * i = m * k"));
    (* Reconstructed equations in elim are reduced against retained pivots. *)
    let st_red = satisfiable_exn (numeric_formula "m * l = 1 ∧ m * i = 0 ∧ l = k + i") in
    assert_bool "m*l = 1 ∧ m*i = 0 ∧ l = k + i implies m*k = 1"
      (implies_cnj st_red (numeric_formula "m * k = 1"));
    (* Disjoint binomials charge 60 retained terms and skip Cartesian expansion. *)
    let rec mk_binomials idx acc =
      if idx = 0 then acc else
      let v = VNam (Int_sort, "n" ^ string_of_int idx) in
      mk_binomials (idx - 1) (NumDefs.Add [NumDefs.Lin (1, 1, v); NumDefs.Cst (1, 1)] :: acc) in
    let blowup = NumDefs.Mul (mk_binomials 30 []) in
    (match satisfiable ~max_rows:1 [NumDefs.Eq (blowup, NumDefs.Cst (0, 1), dummy_loc)] with
     | _ -> assert_failure "expected the row limit on 30-binomial storage with max_rows=1"
     | exception Projection_limit Rows -> ());
    (match flatten_term ~cmp_v:compare dummy_loc blowup with
     | [P ([], fs), _], _, _ -> assert_equal 30 (List.length fs)
     | _ -> assert_failure "expected one coordinate with 30 factors");
    ignore (satisfiable_exn [NumDefs.Eq (blowup, NumDefs.Cst (0, 1), dummy_loc)]);
    (match NumDefs.poly_of_term blowup with
     | _ -> assert_failure "expected the expansion limit on 30-binomial poly_of_term"
     | exception Projection_limit Expansion -> ()));

  "#149: projection exact vs necessary consequence, and nonlinear observation guard" >:: (fun () ->
    let n = VNam (Int_sort, "n") in
    let vars = VarSet.singleton n in
    (* Exact projection (default) refuses an eliminated variable inside a product. *)
    (match project_exists ~vars (numeric_formula "0 ≤ k ∧ n * m = k") with
     | _ -> assert_failure "expected Nonlinear_elimination for exact projection"
     | exception Nonlinear_elimination -> ());
    (* Necessary-consequence mode drops the product row and keeps remaining bounds. *)
    let weak = project_exists ~exact:false ~vars (numeric_formula "0 ≤ k ∧ n * m = k") in
    assert_equal ~printer:string_of_int 1 (List.length weak);
    assert_bool "weak projection keeps 0 <= k"
      (implies_cnj (satisfiable_exn (List.hd weak)) (numeric_formula "0 ≤ k"));
    (* Linear substitution removes the variable from the product before projection. *)
    let linear_elim = project_exists ~vars (numeric_formula "n = 2 ∧ n * m = k") in
    assert_equal ~printer:string_of_int 1 (List.length linear_elim);
    assert_bool "n = 2 ∧ n * m = k projects to 2 * m = k"
      (implies_cnj (satisfiable_exn (List.hd linear_elim)) (numeric_formula "2 m = k"));
    (* A free nonlinear observation such as x*x = -1 raises Nonlinear_elimination
       rather than claiming a witness exists. *)
    let pre = numeric_formula "x * x = -1" in
    (match common_result_possible ~keys:VarSet.empty ~witnesses:VarSet.empty
             ~admissions:[[]] ~post:[] pre with
     | _ -> assert_failure "expected Nonlinear_elimination on x*x = -1"
     | exception Nonlinear_elimination -> ());
    (match common_result_check ~keys:VarSet.empty ~witnesses:VarSet.empty
             ~admissions:[[]] ~post:[] pre with
     | _ -> assert_failure "expected Nonlinear_elimination on x*x = -1"
     | exception Nonlinear_elimination -> ());
    (* Oversized product coefficient fails cleanly with Coefficient_overflow on source export. *)
    let big = numeric_formula "10000000000 n * 10000000000 m = k" in
    (match separate_subst q ~keep:VarSet.empty ~apply:true big with
     | _ -> assert_failure "expected coefficient overflow on oversized polynomial term"
     | exception Coefficient_overflow _ -> ()));

  "#179: abd projects rigid pattern indices out of Subopti goals" >:: (fun () ->
    let v name = VNam (Int_sort, name) in
    let assert_abd_fails msg q ~bvs branches =
      match run_abd q ~bvs branches with
      | ans ->
        assert_failure (msg ^ ": unexpectedly returned " ^
                        Format.asprintf "%a" pr_formula ans)
      | exception (Terms.Suspect _ | Terms.NoAnswer _ | Terms.Contradiction _) -> () in
    (* Outer witness k before rigid pattern index n: projects n <= 5 into 5 <= k,
       combining with k <= 5 to fix k = 5. *)
    let q_outer = make_q ~unis:[v "n"] [v "k"; v "n"] in
    let ans_outer = run_abd q_outer ~bvs:VarSet.empty
        ["", "k ≤ 5"; "n ≤ 5", "n ≤ max(k, 3)"] in
    let st_outer = satisfiable_exn ans_outer in
    assert_bool "outer-first answer implies k = 5"
      (implies_cnj st_outer (numeric_formula "k = 5"));
    assert_bool "k = 5 implies outer-first answer"
      (implies_cnj (satisfiable_exn (numeric_formula "k = 5")) ans_outer);
    assert_bool "outer-first answer and premise entail goal"
      (implies_cnj (satisfiable_exn (ans_outer @ numeric_formula "n ≤ 5"))
         (numeric_formula "n ≤ max(k, 3)"));
    (* Two sibling branches sharing the outer witness k. *)
    let q_two = make_q ~unis:[v "n1"; v "n2"] [v "k"; v "n1"; v "n2"] in
    let ans_two = run_abd q_two ~bvs:VarSet.empty
        ["", "k ≤ 5"; "n1 ≤ 5", "n1 ≤ max(k, 3)"; "n2 ≤ 5", "n2 ≤ max(k, 3)"] in
    let st_two = satisfiable_exn ans_two in
    assert_bool "two-branch outer-first answer implies k = 5"
      (implies_cnj st_two (numeric_formula "k = 5"));
    assert_bool "two-branch answer entails both arms"
      (implies_cnj (satisfiable_exn (ans_two @ numeric_formula "n1 ≤ 5"))
         (numeric_formula "n1 ≤ max(k, 3)") &&
       implies_cnj (satisfiable_exn (ans_two @ numeric_formula "n2 ≤ 5"))
         (numeric_formula "n2 ≤ max(k, 3)"));
    (* Reversed order: inner witness k after pattern index n keeps k <= 5 and
       the unresolved extremum n <= max(k, 3) so k may still vary with n
       (checked downstream by [SearchChecks.Make.check_hidden_extrema]). *)
    let q_inner = make_q ~unis:[v "n"] [v "n"; v "k"] in
    let ans_inner = run_abd q_inner ~bvs:VarSet.empty
        ["", "k ≤ 5"; "n ≤ 5", "n ≤ max(k, 3)"] in
    let expected_inner = numeric_formula "k ≤ 5 ∧ n ≤ max(k, 3)" in
    assert_bool "inner-first answer implies k <= 5 and n <= max(k, 3)"
      (implies_cnj (satisfiable_exn ans_inner) expected_inner);
    assert_bool "k <= 5 and n <= max(k, 3) imply inner-first answer"
      (implies_cnj (satisfiable_exn expected_inner) ans_inner);
    assert_bool "inner-first answer and premise entail goal"
      (implies_cnj (satisfiable_exn (ans_inner @ numeric_formula "n ≤ 5"))
         (numeric_formula "n ≤ max(k, 3)"));
    (* Reflected decreasing-arm case: 5 <= n and 5 <= k with min(k, 7) <= n
       projects 5 <= n into k <= 5, fixing k = 5. *)
    let ans_decr = run_abd q_outer ~bvs:VarSet.empty
        ["", "5 ≤ k"; "5 ≤ n", "min(k, 7) ≤ n"] in
    let st_decr = satisfiable_exn ans_decr in
    assert_bool "decreasing-arm answer implies k = 5"
      (implies_cnj st_decr (numeric_formula "k = 5"));
    assert_bool "k = 5 implies decreasing-arm answer"
      (implies_cnj (satisfiable_exn (numeric_formula "k = 5")) ans_decr);
    assert_bool "decreasing-arm answer and premise entail goal"
      (implies_cnj (satisfiable_exn (ans_decr @ numeric_formula "5 ≤ n"))
         (numeric_formula "min(k, 7) ≤ n"));
    assert_abd_fails "decreasing-arm rejects 6 <= k with 5 <= n"
      q_outer ~bvs:VarSet.empty ["", "6 ≤ k"; "5 ≤ n", "min(k, 7) ≤ n"];
    assert_abd_fails "upper bound n <= 5 cannot justify min(k, 7) <= n"
      q_outer ~bvs:VarSet.empty ["", "5 ≤ k"; "n ≤ 5", "min(k, 7) ≤ n"];
    (* Negative controls: wrong-direction lower bound, n <= 6 conflict, and unbounded n. *)
    assert_abd_fails "lower bound 5 <= n cannot justify n <= max(k, 3)"
      q_outer ~bvs:VarSet.empty ["", "k ≤ 5"; "5 ≤ n", "n ≤ max(k, 3)"];
    assert_abd_fails "n <= 6 conflicts with k <= 5"
      q_outer ~bvs:VarSet.empty ["", "k ≤ 5"; "n ≤ 6", "n ≤ max(k, 3)"];
    assert_abd_fails "unbounded n cannot justify n <= max(k, 3)"
      q_outer ~bvs:VarSet.empty ["", "k ≤ 5"; "", "n ≤ max(k, 3)"];
    (* Parametric bound n <= m projects to m <= max(k, 3) when m is in bvs. *)
    let q_param = make_q ~unis:[v "m"; v "n"] [v "m"; v "k"; v "n"] in
    let ans_param = run_abd q_param ~bvs:(VarSet.singleton (v "m"))
        ["", "k ≤ 5"; "n ≤ m", "n ≤ max(k, 3)"] in
    assert_bool "parametric projection implies m <= max(k, 3)"
      (implies_cnj (satisfiable_exn ans_param) (numeric_formula "m ≤ max(k, 3)"));
    assert_bool "parametric answer and premise entail goal"
      (implies_cnj (satisfiable_exn (ans_param @ numeric_formula "n ≤ m"))
         (numeric_formula "n ≤ max(k, 3)"));
    (* Alternating ∀m. ∃k. ∀n preserves m (Left_of k) and eliminates only n. *)
    let ans_alt = run_abd q_param ~bvs:VarSet.empty
        ["0 ≤ n ∧ n ≤ 2", "m ≤ k ∧ k ≤ max(m + n, m + -1)"] in
    assert_bool "alternating prefix solves k = m"
      (implies_cnj (satisfiable_exn ans_alt) (numeric_formula "k = m"));
    assert_abd_fails "alternating prefix rejects -1 <= n <= 2"
      q_param ~bvs:VarSet.empty
      ["-1 ≤ n ∧ n ≤ 2", "m ≤ k ∧ k ≤ max(m + n, m + -1)"];
    (* Opposite-sign piecewise disjunction 0 <= n <= 10 => (n <= k \/ 6 <= n) yields k = 6. *)
    let ans_pw = run_abd q_outer ~bvs:VarSet.empty
        ["", "k ≤ 6"; "0 ≤ n ∧ n ≤ 10", "min(n + -k, 6 + -n) ≤ 0"] in
    assert_bool "piecewise disjunction fixes k = 6"
      (implies_cnj (satisfiable_exn ans_pw) (numeric_formula "k = 6"));
    assert_abd_fails "piecewise disjunction rejects k <= 5 over rationals"
      q_outer ~bvs:VarSet.empty
      ["", "k ≤ 5"; "0 ≤ n ∧ n ≤ 10", "min(n + -k, 6 + -n) ≤ 0"];
    (* Many unrelated parameter bounds do not exhaust the candidate budget
       before trying a sufficient witness-only bound 5 <= k. *)
    let params = List.init 160 (fun i -> v ("m" ^ string_of_int i)) in
    let q_many = make_q ~unis:(v "n" :: params) (v "k" :: params @ [v "n"]) in
    let bvs_many = vars_of_list params in
    let many_prem =
      Leq (Lin (1, 1, v "n"), Cst (5, 1), dummy_loc) ::
      List.map (fun m -> Leq (Lin (1, 1, v "n"), Lin (1, 1, m), dummy_loc)) params in
    let _, ans_many = abd q_many ~bvs:bvs_many ~xbvs:[] ~upward_of:q_many.upward_of
        ~nonparam_vars:VarSet.empty ~discard:[]
        [true, [], [], numeric_formula "k ≤ 5";
         true, [], many_prem, numeric_formula "n ≤ max(k, 3)"] in
    assert_bool "witness-only bound 5 <= k is found ahead of 160 parameter bounds"
      (implies_cnj (satisfiable_exn ans_many) (numeric_formula "k = 5")));

  "#183" >::: (
    let mk_var prefix i = VNam (Num_sort, prefix ^ string_of_int i) in
    (* Each atom encodes y_i = min(0, x_i): arms add only equations and one-sided
       bounds, so exploring all 2^k cases combines zero opposite bounds. *)
    let optis k =
      List.init k (fun i ->
          let y = Lin (1, 1, mk_var "y" i) in
          Opti (y, Add [y; Lin (-1, 1, mk_var "x" i)], dummy_loc)) in
    (* max(0, y_0, y_0 - x_0) = 0 implies min(-y_0, x_0 - y_0) <= 0 only across
       the zero arms, and checking that combines zero opposite bounds. *)
    let neg_sub0 =
      Subopti (Lin (-1, 1, mk_var "y" 0),
               Add [Lin (-1, 1, mk_var "y" 0); Lin (1, 1, mk_var "x" 0)], dummy_loc) in
    [
      "project_exists charges extremum branch visits against max_rows" >:: (fun () ->
        let ys k = vars_of_list (List.init k (mk_var "y")) in
        (* 2^(k+1) - 2 = 14 arm visits for k = 3. *)
        let cells3 = project_exists ~max_rows:14 ~vars:(ys 3) (optis 3) in
        assert_equal ~printer:string_of_int 8 (List.length cells3);
        assert_raises (Projection_limit Rows) (fun () ->
            ignore (project_exists ~max_rows:13 ~vars:(ys 3) (optis 3)));
        assert_raises (Projection_limit Rows) (fun () ->
            ignore (project_exists ~max_rows:20 ~vars:(ys 12) (optis 12))));

      "satisfiable and satisfiable_exn charge extremum branch visits against max_rows" >:: (fun () ->
        (* A feasible path visits k arms with zero opposite-bound combinations. *)
        assert_bool "12 feasible extrema fit in max_rows=12"
          (Aux.is_right (satisfiable ~max_rows:12 (optis 12)));
        assert_raises (Projection_limit Rows) (fun () ->
            ignore (satisfiable ~max_rows:11 (optis 12)));
        ignore (satisfiable_exn ~max_rows:12 (optis 12));
        assert_raises (Projection_limit Rows) (fun () ->
            ignore (satisfiable_exn ~max_rows:11 (optis 12))));

      "implies_cnj charges extremum branch visits against max_rows" >:: (fun () ->
        let st3 = satisfiable_exn (optis 3) in
        assert_bool "implication over 3 extrema fits in max_rows=14"
          (implies_cnj ~max_rows:14 st3 [neg_sub0]);
        assert_raises (Projection_limit Rows) (fun () ->
            ignore (implies_cnj ~max_rows:13 st3 [neg_sub0]));
        let st12 = satisfiable_exn (optis 12) in
        assert_raises (Projection_limit Rows) (fun () ->
            ignore (implies_cnj ~max_rows:20 st12 [neg_sub0])));

      "conditional_satisfiable charges extremum branch visits against max_rows" >::: (
        let suboptis k =
          List.init k (fun i ->
              Subopti (Lin (1, 1, mk_var "x" i), Lin (1, 1, mk_var "y" i), dummy_loc)) in
        let impossible = [Leq (Cst (1, 1), Cst (0, 1), dummy_loc)] in
        [
          "sparse Subopti self-cover" >:: (fun () ->
            (* For 3 sparse Subopti atoms checked against themselves, arm visits add
               3 + 3 * 14 = 45, plus derived rows and the possible step, well under 150. *)
            assert_bool "3-extremum self-cover finishes within budget"
              (not (conditional_satisfiable ~max_rows:150 (suboptis 3) [suboptis 3, impossible]));
            (* For 5 sparse Subopti atoms checked against all 5 atoms, derived rows
               plus the possible step stay under 400 without branch charging, while
               charging extremum arm visits adds 5 + 5 * 62 = 315 and exceeds 400. *)
            assert_raises (Projection_limit Rows) (fun () ->
                ignore (conditional_satisfiable ~max_rows:400 (suboptis 5) [suboptis 5, impossible])));
          "sparse Opti zero-row cover" >:: (fun () ->
            (* For 12 sparse Opti atoms covering neg_sub0, leaf proofs derive 0 rows
               across all 4096 leaves (only 1 possible step without branch charging). *)
            assert_raises (Projection_limit Rows) (fun () ->
                ignore (conditional_satisfiable ~max_rows:20 (optis 12) [[neg_sub0], impossible])));
        ]);
    ]);

  "#252" >::: (
    let mk_var prefix i = VNam (Num_sort, prefix ^ string_of_int i) in
    let optis k =
      List.init k (fun i ->
          let y = Lin (1, 1, mk_var "y" i) in
          Opti (y, Add [y; Lin (-1, 1, mk_var "x" i)], dummy_loc)) in
    let suboptis k =
      List.init k (fun i ->
          Subopti (Lin (1, 1, mk_var "x" i), Lin (1, 1, mk_var "y" i), dummy_loc)) in
    (* Omitting [used] requires the trace to report exactly zero rows spent. *)
    let assert_limit ?expected_loc ?(used=0) ~expected_msg ~check ~limit f =
      let outcome, lines =
        with_search_rows limit (fun () ->
            Trace.capture (fun () ->
                try Ok (ignore (f ())) with
                | Terms.NoAnswer (Num_sort, msg, _, loc) when msg = expected_msg ->
                  Option.iter (fun expected -> assert_equal expected loc) expected_loc;
                  Error ())) in
      assert_equal ~msg:("expected row-budget refusal at " ^ check) (Error ()) outcome;
      assert_row_stop ~check ~used ~limit lines in
    let assert_no_limit ~check ~limit f =
      let res, lines = with_search_rows limit (fun () -> Trace.capture f) in
      let prefix = Printf.sprintf "TRACE num_limit check=%s " check in
      assert_bool ("unexpected limit trace for " ^ check)
        (not (List.exists (String.starts_with ~prefix) lines));
      res in
    [
      "#607: forced equations resolve extrema before charging choices" >:: (fun () ->
        (* Pinning i forces k on the next pass. Only then does each
           disjunction reduce to its bound on j. *)
        let run = row_test_abduction
            ["0 <= i ∧ i <= 0 ∧ 0 = max(i + -1, k) ∧ \
              min(k + 1, j) <= 0 ∧ min(k + 1, j1) <= 0 ∧ min(k + 1, j2) <= 0",
             "j <= 0 ∧ j1 <= 0 ∧ j2 <= 0"] in
        let ans = assert_no_limit ~check:"abd_branches.choices" ~limit:8 run in
        assert_equal ~printer:(Terms.pr_to_str pr_formula) [] ans);

      "abd_branches charges case-split rows and refuses past limit" >:: (fun () ->
        let vx = mk_var "x" 0 in
        let goal = [Leq (Lin (1, 1, vx), Cst (5, 1), dummy_loc)] in
        let run_k k () =
          let prem = goal @ optis k in
          let bvs = fvs_formula prem in
          snd (abd q ~bvs ~xbvs:[] ~upward_of:q.upward_of
                 ~nonparam_vars:VarSet.empty ~discard:[]
                 [true, [], prem, goal]) in
        (* 3 independent Opti atoms -> 3 * 2^3 = 24 arm picks. *)
        assert_limit ~expected_msg:abd_projection_limit_msg
          ~check:"abd_branches.choices" ~limit:23 (run_k 3);
        let ans = assert_no_limit ~check:"abd_branches.choices" ~limit:24 (run_k 3) in
        assert_equal ~printer:(Terms.pr_to_str pr_formula) [] ans;
        (* 10, 12, and 13 independent Opti atoms -> 10,240 / 49,152 / 106,496 > default 8,192. *)
        assert_limit ~expected_msg:abd_projection_limit_msg
          ~check:"abd_branches.choices" ~limit:!search_max_rows (run_k 10);
        assert_limit ~expected_msg:abd_projection_limit_msg
          ~check:"abd_branches.choices" ~limit:!search_max_rows (run_k 12);
        assert_limit ~expected_msg:abd_projection_limit_msg
          ~check:"abd_branches.choices" ~limit:!search_max_rows (run_k 13);
        (* Upfront refusal must not spuriously debit an active guard budget. *)
        let saved_work = !guard_abduction_work in
        guard_abduction_work := 100;
        Fun.protect ~finally:(fun () -> guard_abduction_work := saved_work) (fun () ->
            with_guard_search_budget (make_guard_search_budget ()) (fun () ->
                assert_limit ~expected_msg:abd_projection_limit_msg
                  ~check:"abd_branches.choices" ~limit:!search_max_rows (run_k 13))));

      "abd_branches choice cost handles int overflow without wrapping" >:: (fun () ->
        let vx = mk_var "x" 0 in
        let goal = [Leq (Lin (1, 1, vx), Cst (5, 1), dummy_loc)] in
        let prem = goal @ optis 65 in
        let bvs = fvs_formula prem in
        let run () =
          snd (abd q ~bvs ~xbvs:[] ~upward_of:q.upward_of
                 ~nonparam_vars:VarSet.empty ~discard:[]
                 [true, [], prem, goal]) in
        assert_limit ~expected_msg:abd_projection_limit_msg
          ~check:"abd_branches.choices" ~limit:!search_max_rows run;
        let saved_work = !guard_abduction_work in
        guard_abduction_work := 100;
        Fun.protect ~finally:(fun () -> guard_abduction_work := saved_work) (fun () ->
            with_guard_search_budget (make_guard_search_budget ()) (fun () ->
                let outcome, lines =
                  with_search_rows max_int (fun () ->
                      Trace.capture (fun () ->
                          try Ok (ignore (run ())) with
                          | Terms.NoAnswer (Num_sort, msg, _, _) when msg = abd_projection_limit_msg ->
                            Error ())) in
                assert_equal ~msg:"overflow at max_int limit must refuse locally before guard budget"
                  (Error ()) outcome;
                assert_row_stop ~check:"abd_branches.choices" ~used:0 ~limit:max_int lines)));

      "prune_redund charges keep_nonredund_subopti choices" >:: (fun () ->
        let f3 = suboptis 3 in
        (* 3 independent Subopti atoms -> 2^(3+1) - 2 = 14 expansion visits. *)
        assert_limit ~expected_msg:case_split_limit_msg
          ~check:"prune_redund.suboptis" ~limit:13
          (fun () -> prune_redundant q ~initstep:false f3);
        let kept = assert_no_limit ~check:"prune_redund.suboptis" ~limit:14
            (fun () -> prune_redundant q ~initstep:false f3) in
        assert_equal ~printer:string_of_int 3 (List.length kept);
        assert_limit ~expected_msg:case_split_limit_msg
          ~check:"prune_redund.suboptis" ~limit:!search_max_rows
          (fun () -> prune_redundant q ~initstep:false (suboptis 13)));

      "prune_redund charges keep_nonredund_opti choices" >:: (fun () ->
        let f3 = optis 3 in
        (* 3 independent Opti atoms -> 2^(3+1) - 2 = 14 expansion visits. *)
        assert_limit ~expected_msg:case_split_limit_msg
          ~check:"prune_redund.optis" ~limit:13
          (fun () -> prune_redundant q ~initstep:false f3);
        let kept = assert_no_limit ~check:"prune_redund.optis" ~limit:14
            (fun () -> prune_redundant q ~initstep:false f3) in
        assert_equal ~printer:string_of_int 3 (List.length kept);
        assert_limit ~expected_msg:case_split_limit_msg
          ~check:"prune_redund.optis" ~limit:!search_max_rows
          (fun () -> prune_redundant q ~initstep:false (optis 13)));

      "prune_redund charges guard-only atom choices and propagates through callers" >:: (fun () ->
        let vx = mk_var "x" 0 in
        let linear = [Leq (Lin (1, 1, vx), Cst (5, 1), dummy_loc)] in
        let guard3 = optis 3 in
        (* No optis/suboptis in formula skips sites 2 and 3; site 4 needs 14 visits. *)
        assert_limit ~expected_msg:case_split_limit_msg
          ~check:"prune_redund.atoms" ~limit:13
          (fun () -> prune_redundant q ~guard:guard3 ~initstep:false linear);
        let kept = assert_no_limit ~check:"prune_redund.atoms" ~limit:14
            (fun () -> prune_redundant q ~guard:guard3 ~initstep:false linear) in
        assert_equal ~printer:string_of_int 1 (List.length kept);
        let guard13 = optis 13 in
        assert_limit ~expected_msg:case_split_limit_msg
          ~check:"prune_redund.atoms" ~limit:!search_max_rows
          (fun () -> prune_redundant q ~guard:guard13 ~initstep:false linear);
        (* Public callers of prune_redund propagate NoAnswer cleanly. *)
        assert_limit ~expected_msg:case_split_limit_msg
          ~check:"prune_redund.atoms" ~limit:!search_max_rows
          (fun () -> simplify q ~guard:guard13 VarSet.empty linear);
        assert_limit ~expected_msg:case_split_limit_msg
          ~check:"prune_redund.atoms" ~limit:!search_max_rows
          (fun () -> converge q ~guard:guard13 ~initstep:false linear linear);
        assert_limit ~expected_msg:case_split_limit_msg
          ~check:"prune_redund.optis" ~limit:!search_max_rows
          (fun () -> negation_elim q ~bvs:(fvs_formula guard13) ~verif_cns:[] [guard13, dummy_loc]);
        (* Empty candidate inequalities skip the guard case split even with 13 extrema. *)
        let empty = assert_no_limit ~check:"prune_redund.atoms" ~limit:!search_max_rows
            (fun () -> prune_redundant q ~guard:guard13 ~initstep:false []) in
        assert_equal ~printer:(Terms.pr_to_str pr_formula) [] empty;
        (* Repeated guard extrema are deduplicated and budgeted in validation too. *)
        let dup_guard =
          numeric_formula "-1 ≤ x0 ∧ x0 ≤ 1" @ List.concat (List.init 20 (fun _ -> optis 1)) in
        let pruned_dup = assert_no_limit ~check:"prune_redund.entails" ~limit:!search_max_rows
            (fun () ->
               prune_redundant q ~guard:dup_guard ~initstep:false
                 (numeric_formula "x0 ≤ 2 y0 + 1")) in
        assert_equal ~printer:(Terms.pr_to_str pr_formula) [] pruned_dup);

      "disjelim charges branch case-split rows and refuses past limit" >:: (fun () ->
        let vx = mk_var "x" 0 in
        let target = VarSet.singleton vx in
        let run_k k () =
          let br = Leq (Lin (1, 1, vx), Cst (5, 1), dummy_loc) :: optis k in
          disjelim q ~target_vs:target ~preserve:target ~bvs:target
            ~param_bvs:VarSet.empty ~guess:false ~initstep:false
            [[], br] in
        (* 3 independent Opti atoms -> 2^(3+1) - 2 = 14 expansion visits. *)
        assert_limit ~expected_msg:case_split_limit_msg
          ~check:"disjelim.choices" ~limit:13 (run_k 3);
        let _, _, ans, _ = assert_no_limit ~check:"disjelim.choices" ~limit:14 (run_k 3) in
        assert_bool "disjelim keeps x <= 5 within budget"
          (implies_cnj (satisfiable_exn ans) [Leq (Lin (1, 1, vx), Cst (5, 1), dummy_loc)]);
        (* Duplicate extrema are deduplicated before splitting (crossing_caps). *)
        let dup_br = Leq (Lin (1, 1, vx), Cst (5, 1), dummy_loc) :: optis 3 @ optis 3 in
        ignore (assert_no_limit ~check:"disjelim.choices" ~limit:14 (fun () ->
            disjelim q ~target_vs:target ~preserve:target ~bvs:target
              ~param_bvs:VarSet.empty ~guess:false ~initstep:false
              [[], dup_br]));
        assert_limit ~expected_msg:case_split_limit_msg
          ~check:"disjelim.choices" ~limit:!search_max_rows (run_k 13));

      "#29: disjelim bounds the projection of each extremum choice" >:: (fun () ->
        (* Both choices fit at two. In the x arm, x <= 0 and x <= y
           each pair with all three lower bounds on x. *)
        let extremum = numeric_formula "min (x, y) ≤ 0" in
        let expected_loc = atom_loc (List.hd extremum) in
        let br = numeric_formula "z1 ≤ x ∧ z2 ≤ x ∧ z3 ≤ x" @ extremum in
        let target = VarSet.remove (VNam (Num_sort, "x")) (fvs_formula br) in
        let run prem () =
          disjelim q ~target_vs:target ~preserve:target ~bvs:target
            ~param_bvs:VarSet.empty ~guess:false ~initstep:false [prem, br] in
        let check = "disjelim.region" in
        assert_limit ~expected_loc ~expected_msg:case_split_limit_msg ~check ~limit:2 (run []);
        ignore (assert_no_limit ~check ~limit:6 (run []));
        (* Projecting the premise adds one more row to this choice. *)
        let prem = numeric_formula "z1 ≤ x ∧ x ≤ z2" in
        assert_limit ~expected_loc ~expected_msg:case_split_limit_msg ~check
          ~used:6 ~limit:6 (run prem);
        ignore (assert_no_limit ~check ~limit:7 (run prem)));

      "#29: LP pending-row reducer drops multi-row implications and respects stratification" >:: (fun () ->
        let v name = VNam (Num_sort, name) in
        let vx = v "x" and vy = v "y" and vw1 = v "w1" and vw2 = v "w2" and vz = v "z" in
        let rank_of = function
          | a when a = vx -> 0
          | a when a = vy -> 1
          | a when a = vw1 -> 2
          | a when a = vw2 -> 3
          | a when a = vz -> 4
          | _ -> 5 in
        let cmp_v a b =
          let c = compare (rank_of a) (rank_of b) in
          if c <> 0 then c else compare a b in
        let cmp_m = cmp_mon cmp_v in
        let cmp_w = order_rows cmp_v in
        let rows_of s =
          let _, leqs, _, _ = split_flatten ~cmp_v (numeric_formula s) in
          List.sort cmp_w leqs in
        let cand = rows_of "w1 + w2 ≤ 2 y" in
        let prems = rows_of "w1 ≤ y ∧ w2 ≤ y" in
        (* Scale-only single-row dominance keeps multi-row consequence. *)
        let r_scale = NumLinear.make_pending_reducer ~mode:NumLinear.Scale_only ~pivot_budget:10_000 () in
        let new_s, _ = r_scale ~cmp_m MonMap.empty cand prems in
        assert_equal ~printer:string_of_int 1 (List.length new_s);
        (* LP modes drop w1 + w2 <= 2 y given w1 <= y and w2 <= y. *)
        List.iter (fun mode ->
            let stats = NumLinear.make_lp_reduce_stats () in
            let r = NumLinear.make_pending_reducer ~mode ~pivot_budget:10_000 ~stats () in
            let new', old' = r ~cmp_m MonMap.empty cand prems in
            assert_equal ~printer:string_of_int 0 (List.length new');
            assert_equal ~printer:string_of_int 2 (List.length old');
            assert_bool "LP recorded dropped incoming row" (stats.lp_dropped_new = 1);
            (* Dropping either premise makes w1 + w2 <= 2 y survive. *)
            let new_w1, _ = r ~cmp_m MonMap.empty cand (rows_of "w1 ≤ y") in
            let new_w2, _ = r ~cmp_m MonMap.empty cand (rows_of "w2 ≤ y") in
            assert_equal ~printer:string_of_int 1 (List.length new_w1);
            assert_equal ~printer:string_of_int 1 (List.length new_w2))
          [NumLinear.Lp_pending; NumLinear.Lp_with_ineqs];
        (* Stratification: bounds stored under x < y must never prune y <= z. *)
        let _, ineqs_xy, _, _ =
          solve ~cnj:(numeric_formula "y ≤ x ∧ x ≤ z") ~cmp_v ~cmp_w (fun _ -> false) in
        let ineqs_only_x = MonMap.filter (fun m _ -> m = Coord.of_var vx) ineqs_xy in
        let r_strat = NumLinear.make_pending_reducer ~mode:NumLinear.Lp_with_ineqs ~pivot_budget:10_000 () in
        let new_yz, _ = r_strat ~cmp_m ineqs_only_x (rows_of "y ≤ z") [] in
        assert_equal ~printer:string_of_int 1 (List.length new_yz);
        (* allow_premise_row: excluding rows mentioning dropped parameter w3
           prevents 2 w3 <= x and x <= w3 (both keyed by x) from pruning x <= 0. *)
        let vp = v "w3" in
        let allow_no_p w = not (VarSet.mem vp (fvs_w w)) in
        let cmp_hxp a b =
          let r = function
            | u when u = vx -> 0
            | u when u = vy -> 1
            | u when u = vp -> 2
            | _ -> 3 in
          let c = compare (r a) (r b) in
          if c <> 0 then c else compare a b in
        let cmp_m_hxp = cmp_mon cmp_hxp and cmp_w_hxp = order_rows cmp_hxp in
        let rows_hxp s =
          let _, leqs, _, _ = split_flatten ~cmp_v:cmp_hxp (numeric_formula s) in
          List.sort cmp_w_hxp leqs in
        let _, ineqs_hxp, _, _ =
          solve ~cnj:(numeric_formula "2 w3 ≤ x ∧ x ≤ w3")
            ~cmp_v:cmp_hxp ~cmp_w:cmp_w_hxp (fun _ -> false) in
        let ineqs_only_h = MonMap.filter (fun m _ -> m = Coord.of_var vx) ineqs_hxp in
        let r_no_p =
          NumLinear.make_pending_reducer ~mode:NumLinear.Lp_with_ineqs ~pivot_budget:10_000
            ~allow_premise_row:allow_no_p () in
        let kept_h0, _ = r_no_p ~cmp_m:cmp_m_hxp ineqs_only_h (rows_hxp "x ≤ 0") [] in
        assert_equal ~printer:string_of_int 1 (List.length kept_h0);
        let r_with_p =
          NumLinear.make_pending_reducer ~mode:NumLinear.Lp_with_ineqs ~pivot_budget:10_000 () in
        let pruned_h0, _ = r_with_p ~cmp_m:cmp_m_hxp ineqs_only_h (rows_hxp "x ≤ 0") [] in
        assert_equal ~printer:string_of_int 0 (List.length pruned_h0);
        (* Unexportable premise must not prune an exportable bound. *)
        let huge = Num.num_of_int max_int in
        let huge_sq = Num.(huge */ huge) in
        let unexportable_row = [Coord.of_var vx, !/1; Coord.of_var vz, Num.(!/(-1) // huge_sq)], !/0, dummy_loc in
        assert_bool "constructed premise is unexportable" (not (can_expand_w unexportable_row));
        let r_exp =
          NumLinear.make_pending_reducer ~mode:NumLinear.Lp_with_ineqs ~pivot_budget:10_000 () in
        let kept_x0, _ =
          r_exp ~cmp_m MonMap.empty (rows_of "x ≤ 0") (unexportable_row :: rows_of "z ≤ 0") in
        assert_equal ~printer:string_of_int 1 (List.length kept_x0));

      "#29: LP pending-row reducer cuts downstream projection pairings under tight row limit" >:: (fun () ->
        let v name = VNam (Num_sort, name) in
        let vx = v "x" and vy = v "y" and vw1 = v "w1" and vw2 = v "w2"
        and vz1 = v "z1" and vz2 = v "z2" and vz3 = v "z3" in
        let rank_of = function
          | a when a = vx -> 0
          | a when a = vy -> 1
          | a when a = vw1 -> 2
          | a when a = vw2 -> 3
          | a when a = vz1 -> 4
          | a when a = vz2 -> 5
          | a when a = vz3 -> 6
          | _ -> 7 in
        let cmp_v a b =
          let c = compare (rank_of a) (rank_of b) in
          if c <> 0 then c else compare a b in
        let cmp_w = order_rows cmp_v in
        let cnj =
          numeric_formula "w1 + w2 ≤ 2 x ∧ x ≤ y ∧ w1 ≤ y ∧ w2 ≤ y ∧ y ≤ z1 ∧ y ≤ z2 ∧ y ≤ z3" in
        let count_solve ?reduce_pending ?limit () =
          let used = ref 0 in
          let charge =
            match limit with
            | None -> fun n -> used := !used + n
            | Some lim ->
              let ch = row_charge (Some lim) in
              fun n -> used := !used + n; ch n in
          let sol = solve ~charge ?reduce_pending ~cnj ~cmp_v ~cmp_w (fun _ -> false) in
          !used, sol in
        let base_rows, base_sol = count_solve () in
        List.iter (fun mode ->
            let reducer () =
              NumLinear.make_pending_reducer ~mode ~pivot_budget:10_000 () in
            let lp_rows, lp_sol = count_solve ~reduce_pending:(reducer ()) () in
            assert_bool
              (Printf.sprintf "expected LP rows (%d) < baseline rows (%d)" lp_rows base_rows)
              (lp_rows < base_rows);
            (* Negative control: baseline exhausts [lp_rows], while LP succeeds. *)
            assert_raises (Projection_limit Rows) (fun () ->
                ignore (count_solve ~limit:lp_rows ()));
            ignore (count_solve ~reduce_pending:(reducer ()) ~limit:lp_rows ());
            (* Mutual implication of solved polyhedra. *)
            let f_base = ans_to_num_formula base_sol in
            let f_lp = ans_to_num_formula lp_sol in
            assert_bool "baseline implies LP result"
              (implies_cnj (satisfiable_exn f_base) f_lp);
            assert_bool "LP result implies baseline"
              (implies_cnj (satisfiable_exn f_lp) f_base))
          [NumLinear.Lp_pending; NumLinear.Lp_with_ineqs]);

      "#29: LP pending-row reducer soundness, boundaries, fuel fallback, and fresh IDs" >:: (fun () ->
        let v name = VNam (Num_sort, name) in
        let vx = v "x" and vy = v "y" and vw1 = v "w1" and vw2 = v "w2" and vz = v "z" in
        let rank_of = function
          | a when a = vx -> 0
          | a when a = vy -> 1
          | a when a = vw1 -> 2
          | a when a = vw2 -> 3
          | a when a = vz -> 4
          | _ -> 5 in
        let cmp_v a b =
          let c = compare (rank_of a) (rank_of b) in
          if c <> 0 then c else compare a b in
        let cmp_m = cmp_mon cmp_v in
        let cmp_w = order_rows cmp_v in
        let rows_of s =
          let _, leqs, _, _ = split_flatten ~cmp_v (numeric_formula s) in
          List.sort cmp_w leqs in
        let mk_reducer ?(pivot_budget = 10_000) ?stats () =
          NumLinear.make_pending_reducer ~mode:NumLinear.Lp_with_ineqs
            ~pivot_budget ?stats () in
        (* Positive scalar duplicates and strictly tighter incoming row. *)
        let r = mk_reducer () in
        let new1, old1 = r ~cmp_m MonMap.empty (rows_of "2 w1 ≤ 2 y") (rows_of "w1 ≤ y") in
        assert_equal ~printer:string_of_int 0 (List.length new1);
        assert_equal ~printer:string_of_int 1 (List.length old1);
        let new2, old2 = r ~cmp_m MonMap.empty (rows_of "2 w1 + 4 ≤ 2 y") (rows_of "w1 + 1 ≤ y") in
        assert_equal ~printer:string_of_int 1 (List.length new2);
        assert_equal ~printer:string_of_int 0 (List.length old2);
        (* Back-pruning: incoming strong premises drop weaker pending row. *)
        let new3, old3 = r ~cmp_m MonMap.empty (rows_of "w1 ≤ y ∧ w2 ≤ y") (rows_of "w1 + w2 ≤ 2 y") in
        assert_equal ~printer:string_of_int 2 (List.length new3);
        assert_equal ~printer:string_of_int 0 (List.length old3);
        (* Implicit equalities survive LP reduction. *)
        let eq_cnj = numeric_formula "x ≤ y ∧ y ≤ z ∧ z ≤ x" in
        let eqs_lp, _, _, _ =
          solve ~reduce_pending:(mk_reducer ()) ~cnj:eq_cnj ~cmp_v ~cmp_w (fun _ -> false) in
        assert_equal ~printer:string_of_int 2 (MonMap.cardinal eqs_lp);
        (* Fractional coefficients and unbounded directions stay equivalent. *)
        let frac_cnj = numeric_formula "(1/3) x + (1/2) y ≤ 1 ∧ w1 ≤ x ∧ y ≤ w2 ∧ w1 + w2 ≤ 2 z" in
        let base_sol = solve ~cnj:frac_cnj ~cmp_v ~cmp_w (fun _ -> false) in
        let lp_sol =
          solve ~reduce_pending:(mk_reducer ()) ~cnj:frac_cnj ~cmp_v ~cmp_w (fun _ -> false) in
        assert_bool "base implies lp (fractional/unbounded)"
          (implies_cnj (satisfiable_exn (ans_to_num_formula base_sol))
             (ans_to_num_formula lp_sol));
        assert_bool "lp implies base (fractional/unbounded)"
          (implies_cnj (satisfiable_exn (ans_to_num_formula lp_sol))
             (ans_to_num_formula base_sol));
        (* Contradictory system still raises Contradiction. *)
        let contra_cnj = numeric_formula "w1 ≤ y ∧ w2 ≤ y ∧ 2 y + 1 ≤ w1 + w2" in
        assert_bool "contradiction still raised"
          (try ignore (solve ~reduce_pending:(mk_reducer ()) ~cnj:contra_cnj
                         ~cmp_v ~cmp_w (fun _ -> false)); false
           with Terms.Contradiction _ -> true);
        (* Fuel exhaustion retains unresolved candidates and bypasses later calls. *)
        let low_stats = NumLinear.make_lp_reduce_stats () in
        let r_low = mk_reducer ~pivot_budget:1 ~stats:low_stats () in
        let new_low, _ = r_low ~cmp_m MonMap.empty (rows_of "w1 + w2 ≤ 2 y") (rows_of "w1 ≤ y ∧ w2 ≤ y") in
        assert_equal ~printer:string_of_int 1 (List.length new_low);
        assert_bool "exhaustion recorded" (low_stats.budget_exhausted > 0);
        let calls_after_exhaust = low_stats.calls in
        let new_low2, _ = r_low ~cmp_m MonMap.empty (rows_of "w1 + w2 ≤ 2 y") (rows_of "w1 ≤ y ∧ w2 ≤ y") in
        assert_equal ~printer:string_of_int 1 (List.length new_low2);
        assert_equal ~printer:string_of_int calls_after_exhaust low_stats.calls;
        (* Scale variable never aliases an input VId equal to the next fresh ID. *)
        let next_fresh = Terms.preserving_fresh_ids (fun () -> Terms.fresh_num_var ()) in
        let row_ge0 = [Coord.of_var next_fresh, !/(-1)], !/0, dummy_loc in
        let row_le1 = [Coord.of_var next_fresh, !/1], !/(-1), dummy_loc in
        let kept_fresh, _ =
          (mk_reducer ()) ~cmp_m:(cmp_mon compare) MonMap.empty [row_le1] [row_ge0] in
        assert_equal ~printer:string_of_int 1 (List.length kept_fresh);
        (* strict:true and round_int:true bypass reduce_pending on satisfiable
           pairings that invoke reduce_pending in ordinary mode. *)
        let ord_stats = NumLinear.make_lp_reduce_stats () in
        let pair_cnj = numeric_formula "y ≤ x ∧ x ≤ z" in
        ignore (solve ~reduce_pending:(mk_reducer ~stats:ord_stats ())
                  ~cnj:pair_cnj ~cmp_v ~cmp_w (fun _ -> false));
        assert_bool "ordinary mode invokes reduce_pending on satisfiable pairing"
          (ord_stats.calls > 0);
        let strict_stats = NumLinear.make_lp_reduce_stats () in
        ignore (solve ~strict:true ~reduce_pending:(mk_reducer ~stats:strict_stats ())
                  ~cnj:pair_cnj ~cmp_v ~cmp_w (fun _ -> false));
        assert_equal ~printer:string_of_int 0 strict_stats.calls;
        let eqs0, ineqs0, _, _ =
          solve ~cnj:(numeric_formula "x ≤ 0") ~cmp_v ~cmp_w (fun _ -> false) in
        assert_bool "strict mode still refutes x <= 0 and -x < 0"
          (try ignore (solve ~strict:true ~reduce_pending:(mk_reducer ())
                         ~eqs:eqs0 ~ineqs:ineqs0 ~ineqn:(rows_of "0 ≤ x")
                         ~cmp_v ~cmp_w (fun _ -> false)); false
           with Terms.Contradiction _ -> true);
        let vn1 = VNam (Int_sort, "n1") and vn2 = VNam (Int_sort, "n2")
        and vn3 = VNam (Int_sort, "n3") in
        let cmp_int a b =
          let r = function
            | u when u = vn1 -> 0
            | u when u = vn2 -> 1
            | u when u = vn3 -> 2
            | _ -> 3 in
          let c = compare (r a) (r b) in
          if c <> 0 then c else compare a b in
        let cmp_w_int = order_rows cmp_int in
        let int_pair_cnj = numeric_formula "n2 ≤ n1 ∧ n1 ≤ n3" in
        let int_ord_stats = NumLinear.make_lp_reduce_stats () in
        ignore (solve ~round_int:false ~reduce_pending:(mk_reducer ~stats:int_ord_stats ())
                  ~cnj:int_pair_cnj ~cmp_v:cmp_int ~cmp_w:cmp_w_int (fun _ -> false));
        assert_bool "ordinary integer pairing invokes reduce_pending"
          (int_ord_stats.calls > 0);
        let round_stats = NumLinear.make_lp_reduce_stats () in
        ignore (solve ~round_int:true ~reduce_pending:(mk_reducer ~stats:round_stats ())
                  ~cnj:int_pair_cnj ~cmp_v:cmp_int ~cmp_w:cmp_w_int (fun _ -> false));
        assert_equal ~printer:string_of_int 0 round_stats.calls;
        (* Nonlinear rows pass through untouched. *)
        let nonlin = rows_of "x * y ≤ 0" in
        let new_nl, old_nl =
          (mk_reducer ()) ~cmp_m MonMap.empty nonlin (rows_of "x ≤ 0 ∧ y ≤ 0") in
        assert_equal ~printer:string_of_int 1 (List.length new_nl);
        assert_equal ~printer:string_of_int 2 (List.length old_nl);
        (* Fresh identifier counter is preserved across LP calls. *)
        let before = Terms.preserving_fresh_ids (fun () -> Terms.fresh_num_var ()) in
        ignore ((mk_reducer ()) ~cmp_m MonMap.empty (rows_of "w1 + w2 ≤ 2 y") (rows_of "w1 ≤ y ∧ w2 ≤ y"));
        let after = Terms.preserving_fresh_ids (fun () -> Terms.fresh_num_var ()) in
        assert_equal before after);

      "#29: disjelim restores bounds lost by dropped-parameter filtering or unexportable premises" >:: (fun () ->
        let v name = VNam (Num_sort, name) in
        let vw = v "w" and vz = v "z" and vy = v "y" and vx = v "x"
        and vx1 = v "x1" and vx2 = v "x2" and vx3 = v "x3" in
        let order_vars = [vw; vz; vy; vx; vx1; vx2; vx3] in
        let rank_of u =
          let rec find i = function
            | [] -> 99
            | h :: t -> if h = u then i else find (i + 1) t in
          find 0 order_vars in
        let q_ord =
          { empty_q with
            cmp_v = (fun a b ->
              let c = compare (rank_of a) (rank_of b) in
              if c < 0 then Right_of else if c > 0 then Left_of else Same_params) } in
        let z_le_0 = numeric_formula "z ≤ 0" in
        let check_first_region ~label ~preserve ~param_bvs br =
          let bvs = VarSet.union preserve param_bvs in
          let _, _, _, regions =
            disjelim q_ord ~target_vs:preserve ~preserve ~bvs ~param_bvs
              ~guess:false ~initstep:false [[], br] in
          match regions with
          | [] -> assert_failure (label ^ ": expected at least one live region")
          | reg :: _ ->
            assert_bool (label ^ ": returned region must imply z <= 0")
              (implies_cnj (satisfiable_exn reg) z_le_0) in
        let all_except_w = vars_of_list [vz; vy; vx; vx1; vx2; vx3] in
        (* 1. Dropped parameter after implicit substitution (y = x, x unpreserved). *)
        check_first_region
          ~label:"dropped parameter after substitution"
          ~preserve:(VarSet.remove vx all_except_w)
          ~param_bvs:(VarSet.singleton vx)
          (numeric_formula "z ≤ w ∧ min (w, x1) ≤ 0 ∧ z ≤ y ∧ y ≤ 0 ∧ x ≤ y ∧ min (y, x2) ≤ x");
        (* 2. Pivot normalization creating an unexportable 1/M^2 coefficient. *)
        check_first_region
          ~label:"pivot normalization"
          ~preserve:all_except_w
          ~param_bvs:VarSet.empty
          (numeric_formula
             "z ≤ w ∧ min (w, x1) ≤ 0 ∧ min (3000000000 z, x2) ≤ (1/3000000000) y ∧ min (y, x3) ≤ 0");
        (* 3. Coefficient growth under implicit substitution y = (1/M) x. *)
        check_first_region
          ~label:"coefficient growth under substitution"
          ~preserve:all_except_w
          ~param_bvs:VarSet.empty
          (numeric_formula
             "z ≤ w ∧ min (w, x1) ≤ 0 ∧ z ≤ (1/3000000000) y ∧ y ≤ 0 ∧ (1/3000000000) x ≤ y ∧ min (y, x2) ≤ (1/3000000000) x");
        (* 4. Stronger unexportable bound y <= -M^2 replacing stored y <= 0. *)
        check_first_region
          ~label:"replacement by stronger unexportable bound"
          ~preserve:all_except_w
          ~param_bvs:VarSet.empty
          (numeric_formula
             "z ≤ w ∧ min (w, x1) ≤ 0 ∧ z ≤ y ∧ y ≤ 0 ∧ min ((1/3000000000) y + 3000000000, x3) ≤ 0"));

      "#29: disjelim fallback retries share the per-choice row budget" >:: (fun () ->
        let v name = VNam (Num_sort, name) in
        let vx = v "x" and vw = v "w" in
        let check = "disjelim.region" in
        (* Branch retry: 8 pairings on the LP solve plus 8 on the fallback retry
           exceed limit 8 when both share the same per-choice counter. *)
        let extremum = numeric_formula "min (x, y) ≤ 0" in
        let expected_loc = atom_loc (List.hd extremum) in
        let br_retry =
          numeric_formula "z1 ≤ x ∧ z2 ≤ x ∧ z3 ≤ x ∧ z4 ≤ x ∧ z1 ≤ 0 ∧ w ≤ 0" @
          extremum in
        let preserve_br =
          VarSet.diff (fvs_formula br_retry) (vars_of_list [vx; vw]) in
        let param_br = VarSet.singleton vw in
        let bvs_br = VarSet.union preserve_br param_br in
        let run_br () =
          disjelim q ~target_vs:preserve_br ~preserve:preserve_br
            ~bvs:bvs_br ~param_bvs:param_br ~guess:false ~initstep:false
            [[], br_retry] in
        assert_limit ~expected_loc ~expected_msg:case_split_limit_msg ~check
          ~used:8 ~limit:8 run_br;
        ignore (assert_no_limit ~check ~limit:16 run_br);
        (* Premise retry: branch spends 2 rows, LP premise spends 1 and drops a
           duplicate, then fallback premise spends a 4th row, exceeding limit 3. *)
        let br_prem = numeric_formula "z4 ≤ x" @ extremum in
        let prem_retry = numeric_formula "z1 ≤ x ∧ x ≤ z2 ∧ z1 ≤ z2 ∧ z3 ≤ 0 ∧ w ≤ 0" in
        let preserve_pr =
          VarSet.diff
            (VarSet.union (fvs_formula br_prem) (fvs_formula prem_retry))
            (vars_of_list [vx; vw]) in
        let param_pr = VarSet.singleton vw in
        let bvs_pr = VarSet.union preserve_pr param_pr in
        let run_pr () =
          disjelim q ~target_vs:preserve_pr ~preserve:preserve_pr
            ~bvs:bvs_pr ~param_bvs:param_pr ~guess:false ~initstep:false
            [prem_retry, br_prem] in
        assert_limit ~expected_loc ~expected_msg:case_split_limit_msg ~check
          ~used:3 ~limit:3 run_pr;
        ignore (assert_no_limit ~check ~limit:4 run_pr));

      "zero extrema charge nothing even when search_max_rows is zero" >:: (fun () ->
        let vx = mk_var "x" 0 in
        let linear = [Leq (Lin (1, 1, vx), Cst (5, 1), dummy_loc)] in
        let target = VarSet.singleton vx in
        let kept = assert_no_limit ~check:"prune_redund.atoms" ~limit:0
            (fun () -> prune_redundant q ~initstep:false linear) in
        assert_equal ~printer:string_of_int 1 (List.length kept);
        (* With no choice, even a premise that pairs bounds has no split budget. *)
        let prem = numeric_formula "0 ≤ x ∧ x ≤ 1" in
        let _, _, ans, _ = assert_no_limit ~check:"disjelim.choices" ~limit:0
            (fun () ->
               disjelim q ~target_vs:target ~preserve:target ~bvs:target
                 ~param_bvs:VarSet.empty ~guess:false ~initstep:false
                 [prem, linear]) in
        assert_bool "linear disjelim succeeds at limit=0"
          (implies_cnj (satisfiable_exn ans) linear));
    ]);

  "#184: cross-branch witness preference respects source provenance" >:: (fun () ->
    let v sort name = VNam (sort, name) in
    let vx = v Num_sort "x" and vz = v Num_sort "z"
    and vy = v Num_sort "y" and vy1 = v Num_sort "y1" and vy2 = v Num_sort "y2"
    and vn = v Int_sort "n" and vw = v Num_sort "w" in
    let run_abd_traced q ~bvs branches =
      Trace.capture (fun () -> run_abd q ~bvs branches) in
    let has_witness_order lines =
      let needle = "TRACE num_abd witness-order " in
      let n = String.length needle in
      List.exists (fun s ->
          String.length s >= n && String.sub s 0 n = needle) lines in
    (* 1. Earlier-branch source extremum survives in the accumulator and
       promotes x <= y ahead of derived 1/4 <= y in the later branch. *)
    let q_early = make_q ~unis:[vx] [vx; vy] in
    let ans_early, lines_early = run_abd_traced q_early ~bvs:(VarSet.singleton vx)
        ["", "min(y, 1 + -y) ≤ 0";
         "x ≤ 1/4", "y ≤ x + 1/2 ∧ x ≤ y"] in
    assert_bool "earlier-branch source extremum triggers witness-order"
      (has_witness_order lines_early);
    assert_bool "earlier-branch answer keeps x <= y"
      (implies_cnj (satisfiable_exn ans_early) (numeric_formula "x ≤ y"));
    assert_bool "earlier-branch answer still admits x = 0, y = 0"
      (Aux.is_right (satisfiable (ans_early @ numeric_formula "x = 0 ∧ y = 0")));
    (* 2. Later-branch source extremum connected through a witness alias
       promotes x <= y in both alias directions. *)
    let q_late = make_q ~unis:[vn; vx] [vn; vx; vy1; vy; vy2] in
    let bvs_late = vars_of_list [vn; vx] in
    let check_late label alias_eqn extremum witness_zero =
      let ans_late, lines_late = run_abd_traced q_late ~bvs:bvs_late
          ["x ≤ 1/4", "y ≤ x + 1/2 ∧ x ≤ y";
           "x ≤ 1/4 ∧ 0 ≤ n ∧ n ≤ 1", alias_eqn ^ " ∧ " ^ extremum] in
      assert_bool (label ^ ": later-branch source extremum triggers witness-order")
        (has_witness_order lines_late);
      assert_bool (label ^ ": later-branch answer keeps x <= y")
        (implies_cnj (satisfiable_exn ans_late) (numeric_formula "x ≤ y"));
      assert_bool (label ^ ": later-branch answer still admits x = 0, y = 0")
        (Aux.is_right (satisfiable (ans_late @ numeric_formula ("x = 0 ∧ y = 0 ∧ " ^ witness_zero)))) in
    check_late "right-alias" "y2 = y" "min(y2, 1 + -y2) ≤ 0" "y2 = 0";
    check_late "left-alias" "y1 = y" "min(y1, 1 + -y1) ≤ 0" "y1 = 0";
    (* 2b. Cross-branch alias chain: an earlier branch eliminates y2 -> y while
       a pending branch equates y2 = y1 with an extremum on y1. Solving the
       pending equations against eqs_acc0 connects y and y1. *)
    let ans_chain, lines_chain = run_abd_traced q_late ~bvs:bvs_late
        ["", "y2 = y";
         "x ≤ 1/4", "y ≤ x + 1/2 ∧ x ≤ y";
         "x ≤ 1/4 ∧ 0 ≤ n ∧ n ≤ 1", "y2 = y1 ∧ min(y1, 1 + -y1) ≤ 0"] in
    assert_bool "cross-branch alias chain triggers witness-order"
      (has_witness_order lines_chain);
    assert_bool "cross-branch alias chain keeps x <= y"
      (implies_cnj (satisfiable_exn ans_chain) (numeric_formula "x ≤ y"));
    assert_bool "cross-branch alias chain admits x = 0, y = y1 = y2 = 0"
      (Aux.is_right (satisfiable
                       (ans_chain @ numeric_formula "x = 0 ∧ y = 0 ∧ y1 = 0 ∧ y2 = 0")));
    (* 3. Negative control: a search-generated Subopti_w from guard_choice in
       the accumulator shares private witness y, but must not trigger
       witness-order in a later branch when no source extremum exists, even if
       an intervening branch repeats that pair under a premise that proves it. *)
    let q_gen = make_q ~same_params:[[vn; vx; vz]]
        ~unis:[vn; vx; vz; vw] [vn; vx; vz; vy; vw] in
    let bvs_gen = vars_of_list [vn; vx; vz] in
    let saved_guard = !guard_choice in
    let run_gen branches =
      Fun.protect ~finally:(fun () -> guard_choice := saved_guard) (fun () ->
          guard_choice := Recover;
          run_abd_traced q_gen ~bvs:bvs_gen branches) in
    let ans_gen, lines_gen = run_gen
        ["w ≤ 0 ∧ w ≤ z", "w ≤ y";
         "0 ≤ z ∧ z ≤ 1/4 ∧ x ≤ 1/4", "x ≤ y"] in
    let has_subopti ans =
      List.exists (function Subopti _ -> true | _ -> false) ans in
    assert_bool "guard_choice synthesized a search-generated Subopti_w"
      (has_subopti ans_gen);
    assert_bool "search-generated Subopti_w must not trigger witness-order"
      (not (has_witness_order lines_gen));
    assert_bool "without a source extremum, derived 1/4 <= y stays preferred"
      (implies_cnj (satisfiable_exn ans_gen) (numeric_formula "1/4 ≤ y"));
    let ans_skip, lines_skip = run_gen
        ["w ≤ 0 ∧ w ≤ z", "w ≤ y";
         "0 ≤ y ∧ 0 ≤ z ∧ z ≤ 1", "min(-y, z + -y) ≤ 0";
         "0 ≤ z ∧ z ≤ 1/4 ∧ x ≤ 1/4 ∧ 0 ≤ n", "x ≤ y"] in
    assert_bool "guard_choice synthesized a search-generated Subopti_w before skip"
      (has_subopti ans_skip);
    assert_bool "premise-discharged repeat must not relabel generated Subopti_w"
      (not (has_witness_order lines_skip));
    assert_bool "after premise-discharged repeat, derived 1/4 <= y stays preferred"
      (implies_cnj (satisfiable_exn ans_skip) (numeric_formula "1/4 ≤ y"));
    (* 4. Negative control: a source extremum discharged by its own premise
       does not trigger witness-order whether it runs before or after x <= y. *)
    let q_disch = make_q ~unis:[vx; vz] [vx; vz; vy] in
    let bvs_disch = vars_of_list [vx; vz] in
    let check_disch label branches =
      let ans_disch, lines_disch = run_abd_traced q_disch ~bvs:bvs_disch branches in
      assert_bool (label ^ ": discharged extremum does not enter the answer")
        (not (has_subopti ans_disch));
      assert_bool (label ^ ": discharged extremum does not trigger witness-order")
        (not (has_witness_order lines_disch));
      assert_bool (label ^ ": without a live source extremum, derived 1/4 <= y stays preferred")
        (implies_cnj (satisfiable_exn ans_disch) (numeric_formula "1/4 ≤ y")) in
    check_disch "earlier"
      ["1 ≤ y", "min(y, 1 + -y) ≤ 0";
       "0 ≤ z ∧ x ≤ 1/4", "x ≤ y"];
    check_disch "later"
      ["x ≤ 1/4", "x ≤ y";
       "0 ≤ z ∧ 1 ≤ y", "min(y, 1 + -y) ≤ 0"]);

  "no_scope_viol uses structural equality on repeated VNam in Subopti_w" >:: (fun () ->
    let fresh_z () = VNam (Num_sort, String.make 1 'z') in
    let z1 = fresh_z () and z2 = fresh_z () in
    assert_bool "two VNam allocations must be physically distinct" (z1 != z2 && z1 = z2);
    let q_z = make_q ~unis:[z1] [z1] in
    assert_equal Same_quant (q_z.cmp_v z1 z2);
    let goal =
      [Subopti (Lin (1, 1, z1),
                Add [Cst (1, 1); Lin (-1, 1, z2)], dummy_loc)] in
    let _, ans = abd q_z ~bvs:(VarSet.singleton z1) ~xbvs:[]
        ~upward_of:q_z.upward_of ~nonparam_vars:VarSet.empty ~discard:[]
        [true, [], [], goal] in
    assert_bool "abduction accepts Subopti_w with repeated VNam under Same_quant"
      (implies_cnj (satisfiable_exn ans) goal &&
       implies_cnj (satisfiable_exn goal) ans));

  "hidden-witness fallback" >::: (
    let open Invargent_search in
    let i = VNam (Int_sort, "i") and n = VNam (Int_sort, "n")
    and m = VNam (Int_sort, "m") in
    let q = make_q ~same_params:[[i; n]] ~unis:[i; n; m] [i; n; m] in
    let cmp_v = make_cmp q in
    let rows s = split_flatten ~cmp_v (numeric_formula s) in
    let attempt_in ctx ?(skip=0) ?(validate=fun _ _ -> ()) prem goal =
      let _, ineqn, _, _ = rows prem in
      NumAbdSimple.abd_simple ctx ~deadcode_unsat:(fun _ -> false)
        ~round_int:false ~samples:[] ~shared_br_vars:VarSet.empty
        ~qcmp_v:q.cmp_v ~cmp_w:(order_rows cmp_v) ~orig_ren:(Hashtbl.create 0)
        ~upward_of:q.upward_of cmp_v q.uni_v ~bvs:(vars_of_list [i; n])
        ~xbvs:[] ~nonparam_vars:VarSet.empty ~branch_source_extrema:[]
        ~discard:[] ~validation:[] ~validate skip
        (empty_state, [], [], Ints.empty) (0, ([], ([], ineqn), rows goal)) in
    let attempt ?skip ?validate env prem goal =
      attempt_in (NumEnv.new_ctx ~nodeadcode:false env) ?skip ?validate prem goal in
    let answer result =
      match result with
      | JointAbd.Solved ((st, _, _, _), _) -> formula_of_state st
      | JointAbd.Unsolved -> assert_failure "base premise left unsolved"
      | JointAbd.Out_of_budget -> assert_failure "base premise out of budget" in
    let check ?skip prem goal =
      let run () = attempt ?skip (SearchWiring.num_env ()) prem goal in
      let base = answer (Strategy.without ["hidden_witness_bounds"] run) in
      let actual, reached = TestFixtures.reached_during run in
      assert_bool "a completed premise was tried"
        (List.memq Strategy.hidden_witness_bounds reached);
      assert_equal ~printer:(Terms.pr_to_str pr_formula) base (answer actual) in
    [
      (* No integer [m] lies between 1/3 and 2/3, so the search looks past the first
         answer and then returns it. The next branches need the fuel that this cost. *)
      "#1474: a retry gets back the fuel of the answers after the first" >:: (fun () ->
        let run prem =
          Strategy.without ["hidden_witness_bounds"] (fun () ->
            let ctx = NumEnv.new_ctx ~nodeadcode:false (SearchWiring.num_env ()) in
            Option.get (NumEnv.with_retry_pool ctx ~kind:"test" ~limit:1000 (fun () ->
              let ans = answer (attempt_in ctx prem "i≤m") in
              ans, fst (Option.get (NumEnv.retry_pool_usage ctx))))) in
        let first, used = run "1≤3 m ∧ 3 m≤5 ∧ n≤2 m"
        and ans, used_past = run "1≤3 m ∧ 3 m≤2 ∧ n≤2 m" in
        assert_equal ~printer:(Terms.pr_to_str pr_formula) first ans;
        assert_equal ~printer:string_of_int used used_past);
      "derived rows" >:: (fun () ->
        let check prem expected =
          let _, ineqn, _, _ = rows prem in
          let _, bounds, _, _ =
            solve ~cmp_v ~cmp_w:(order_rows cmp_v) q.uni_v ~ineqn in
          let derived = NumCands.complete_hidden_witness_bounds
              ~spend_first:ignore ~cmp_v ~hidden_witness:((=) m)
              ~d_ineqs:(NumCands.complete_ineqs ~cmp_v bounds) bounds in
          let _, wanted, _, _ = rows expected in
          List.iter (fun row ->
              assert_bool (Format.asprintf "missing %a" pr_ineq row)
                (List.exists (equal_w ~cmp_v row) derived)) wanted in
        check "n ≤ i ∧ 2 m ≤ i + n ∧ i + n ≤ 2 m + 1" "m ≤ i ∧ n ≤ m";
        check "0 ≤ n ∧ 2 m ≤ n ∧ n ≤ 2 m + 1" "0 ≤ m");
      "failed preparation contributes to a later guard stop" >:: (fun () ->
        let budget = make_guard_search_budget () in
        let (), reached = TestFixtures.reached_during (fun () ->
            with_guard_search_budget budget (fun () ->
                let env = SearchWiring.num_env () in
                let guard = Option.get env.guard in
                let knobs = {env.knobs with abd_candidates_count = 1} in
                (* The first pair spends the last unit. The second hits the
                   local candidate limit. The base needs no candidates. *)
                guard.spend_work Guard_other_rows (!guard_abduction_work - 1);
                let result = attempt {env with knobs}
                    "0 ≤ n ∧ n ≤ 2 m + 1 ∧ 0 ≤ i ∧ i ≤ 2 m + 1" "0 ≤ 0" in
                assert_equal [] (answer result);
                assert_bool "no premise was proposed"
                  (not (List.memq Strategy.hidden_witness_bounds (Strategy.reached ())));
                match guard.spend_work Guard_other_rows 1 with
                | () -> assert_failure "refunded a failed probe"
                | exception Guard_search_limit _ -> ())) in
        assert_bool "later refusal attributes the probe"
          (guard_budget_intervened budget && List.memq Strategy.hidden_witness_bounds reached));
      "a step timeout is inconclusive" >:: (fun () ->
        let env = SearchWiring.num_env () in
        let knobs = {env.knobs with abd_timeout_count = 1} in
        (* Completion proves the goal but needs one more step to return.
           The base candidate 1 ≤ n fails validation against n = 0. *)
        let validate _ st =
          ignore (satisfiable_exn ~state:st (numeric_formula "n = 0")) in
        let run () = attempt ~validate {env with knobs}
            "0 ≤ n ∧ n ≤ 2 m + 1" "0 ≤ m" in
        assert_equal ~msg:"base refusal" JointAbd.Unsolved
          (Strategy.without ["hidden_witness_bounds"] run);
        assert_equal ~msg:"completed premise timed out" JointAbd.Out_of_budget
          (Strategy.without [] run));
      "contradiction with the goal" >:: (fun () ->
        (* The base admits n = i = 1 and m = 1/2. Completion adds 1 ≤ m,
           which contradicts the goal only when the two are solved together. *)
        check "1 ≤ n ∧ n ≤ 2 m ∧ 2 m ≤ i" "i ≤ 1");
      "unsolved after skipping a solution" >:: (fun () ->
        (* Completion proves the goal outright. The base has two answers,
           1 ≤ i and 1 ≤ n, so the original skip must survive the retry. *)
        check ~skip:1 "0 ≤ n ∧ n ≤ 2 m + 1 ∧ i ≤ 2 m + 1" "0 ≤ m");
    ]);

  "hidden-witness premise completion derives inductive bounds and rounds integer witnesses" >:: (fun () ->
    let int_v s = VNam (Int_sort, s) and num_v s = VNam (Num_sort, s) in
    let vi = int_v "i" and vl = int_v "l" and vn = int_v "n" and vm = int_v "m" in
    let q_bs = make_q ~same_params:[[vi; vl; vn]] ~unis:[vi; vl; vn; vm] [vi; vl; vn; vm] in
    let bvs_bs = vars_of_list [vi; vl; vn] in
    let bsearch_prem = "l ≤ i ∧ 2 m ≤ i + l ∧ i + l ≤ 2 m + 1" in
    let equiv a b =
      let fa = numeric_formula a and fb = b in
      implies_cnj (satisfiable_exn fa) fb && implies_cnj (satisfiable_exn fb) fa in
    let run_with_discard ?(discard=[]) q ~bvs prem concl =
      snd (abd q ~bvs ~xbvs:[] ~upward_of:q.upward_of
             ~nonparam_vars:VarSet.empty
             ~discard:(List.map numeric_formula discard)
             [true, [], numeric_formula prem, numeric_formula concl]) in
    (* 1. Plain pass-1 upper bound with empty discard: default derives m <= i
       and abduces i + 1 <= n; with the switch off, abduction returns only
       (1/2) i + (1/2) l + 1 <= n. *)
    let ans_hi = run_with_discard q_bs ~bvs:bvs_bs bsearch_prem "m + 1 ≤ n" in
    assert_bool "default pass 1 abduces i + 1 <= n" (equiv "i + 1 ≤ n" ans_hi);
    let ans_half = Strategy.without ["hidden_witness_bounds"] (fun () ->
        run_with_discard q_bs ~bvs:bvs_bs bsearch_prem "m + 1 ≤ n") in
    assert_bool "with switch off, pass 1 abduces only (1/2) i + (1/2) l + 1 <= n"
      (equiv "i + l + 2 ≤ 2 n" ans_half);
    (* 2. Negative control for the discard-only rule: discarding the half-sum
       atom with hidden_witness_bounds off leaves no candidate (Suspect),
       whereas default still abduces i + 1 <= n. *)
    let ans_disc = run_with_discard ~discard:["i + l + 2 ≤ 2 n"]
        q_bs ~bvs:bvs_bs bsearch_prem "m + 1 ≤ n" in
    assert_bool "with switch on, discarding the half-sum still reaches i + 1 <= n"
      (equiv "i + 1 ≤ n" ans_disc);
    (match Strategy.without ["hidden_witness_bounds"] (fun () ->
         ignore (run_with_discard ~discard:["i + l + 2 ≤ 2 n"]
                   q_bs ~bvs:bvs_bs bsearch_prem "m + 1 ≤ n")) with
     | () -> assert_failure "expected Suspect when discarding the sole 1-step candidate"
     | exception Terms.Suspect _ -> ());
    (* 3. Integer-rounded witness combination: l <= i and i + l <= 2 m + 1
       round 2 l - 2 m - 1 <= 0 to l <= m, so 0 <= m abduces 0 <= l. *)
    let ans_lo = run_with_discard q_bs ~bvs:bvs_bs bsearch_prem "0 ≤ m" in
    assert_bool "default pass 1 abduces 0 <= l from 0 <= m" (equiv "0 ≤ l" ans_lo);
    let ans_lo_off = Strategy.without ["hidden_witness_bounds"] (fun () ->
        run_with_discard q_bs ~bvs:bvs_bs bsearch_prem "0 ≤ m") in
    assert_bool "with switch off, 0 <= l and l <= i do not satisfy the rational answer"
      (not (implies_cnj (satisfiable_exn (numeric_formula "0 ≤ l ∧ l ≤ i")) ans_lo_off));
    (* 4. Single-variable integer-rounded witness bound (fft loop n2 n4):
       0 <= n and n <= 2 m + 1 derive 0 <= m without strengthening 0 <= n. *)
    let q_fft = make_q ~unis:[vn; vm] [vn; vm] in
    let bvs_fft = VarSet.singleton vn in
    let ans_fft = run_with_discard q_fft ~bvs:bvs_fft
        "0 ≤ n ∧ 2 m ≤ n ∧ n ≤ 2 m + 1" "0 ≤ m" in
    assert_equal ~printer:(Terms.pr_to_str pr_formula) [] ans_fft;
    let ans_fft_off = Strategy.without ["hidden_witness_bounds"] (fun () ->
        run_with_discard q_fft ~bvs:bvs_fft
          "0 ≤ n ∧ 2 m ≤ n ∧ n ≤ 2 m + 1" "0 ≤ m") in
    assert_bool "with switch off, halving 0 <= n strengthens to 1 <= n"
      (equiv "1 ≤ n" ans_fft_off);
    (* 5. Rational witness boundary: Num_sort witnesses still combine rationally
       (z <= y -> y + 1 <= w) but never round 2 x - 2 z - 1 <= 0 to x <= z. *)
    let vx = num_v "x" and vy = num_v "y" and vz = num_v "z" and vw = num_v "w" in
    let q_rat = make_q ~same_params:[[vx; vy; vw]] ~unis:[vx; vy; vw; vz] [vx; vy; vw; vz] in
    let bvs_rat = vars_of_list [vx; vy; vw] in
    let rat_prem = "x ≤ y ∧ 2 z ≤ x + y ∧ x + y ≤ 2 z + 1" in
    let ans_rat_hi = run_with_discard q_rat ~bvs:bvs_rat rat_prem "z + 1 ≤ w" in
    assert_bool "rational witness still derives y + 1 <= w"
      (equiv "y + 1 ≤ w" ans_rat_hi);
    let ans_rat_lo = run_with_discard q_rat ~bvs:bvs_rat rat_prem "0 ≤ z" in
    assert_bool "rational witness does not round 2 x - 1 <= 2 z to x <= z"
      (not (implies_cnj (satisfiable_exn (numeric_formula "0 ≤ x ∧ x ≤ y")) ans_rat_lo));
    (* 6. Contradiction fallback: a rationally nonempty interval with no integer
       point (1 <= 3 m <= 2) keeps both bounds in d_ineqs0, contradicts after
       rounding to 1 <= m <= 0, and falls back to the original premise. *)
    let q_dead = make_q ~unis:[vn; vm] [vn; vm] in
    let ans_dead = run_with_discard q_dead ~bvs:(VarSet.singleton vn)
        "1 ≤ 3 m ∧ 3 m ≤ 2" "m ≤ n" in
    assert_bool "integer-empty interval falls back to the rational bound 2/3 <= n"
      (equiv "2 ≤ 3 n" ans_dead);
    (* 7. Budget fallback: tight candidate or row limits preserve the original
       branch attempt when optional completion on a scaled witness would
       exhaust either limit. *)
    let q_tight = make_q ~unis:[vn; vm] [vn; vm] in
    let ans_cand0 =
      with_ref abd_candidates_count 0 (fun () ->
          run_with_discard q_tight ~bvs:(VarSet.singleton vn)
            "2 m ≤ n + 1 ∧ n ≤ 0" "2 m ≤ n + 1") in
    assert_equal ~printer:(Terms.pr_to_str pr_formula) [] ans_cand0;
    let ans_rows1 =
      with_ref search_max_rows 1 (fun () ->
          run_with_discard q_tight ~bvs:(VarSet.singleton vn)
            "2 m ≤ n + 1 ∧ n ≤ 0" "2 m ≤ n + 1") in
    assert_equal ~printer:(Terms.pr_to_str pr_formula) [] ans_rows1;
    (* 8. Unit-coefficient hidden-witness bounds are left untouched so constant
       parameter bounds do not over-specialize relational preconditions
       (avl_tree.merge and #179). *)
    let q_unit = make_q ~same_params:[[vl; vn]] ~unis:[vl; vn; vm] [vl; vn; vm] in
    let ans_unit = run_with_discard q_unit ~bvs:(vars_of_list [vl; vn])
        "l ≤ m + 1 ∧ 1 ≤ l" "n ≤ m + 3" in
    assert_bool "unit-coefficient witness keeps relational n <= l + 2 instead of n <= 3"
      (equiv "n ≤ l + 2" ans_unit));

  "numeric flag snapshots preserve nonnumeric and deadcode flags" >:: (fun () ->
    let saved = Defs.save_solver_flags () in
    Fun.protect ~finally:(fun () -> Defs.restore_solver_flags saved) (fun () ->
        let early = {Defs.empty_solver_flags with term_fail = true; num_fail = true} in
        Defs.restore_solver_flags early;
        let snapshot = Defs.save_solver_flags () in
        assert_equal ~msg:"save all solver flags" early snapshot;
        Defs.clear_num_abd_flags ();
        assert_equal ~msg:"clear_num_abd_flags preserves nonnumeric flags"
          {early with num_fail = false} (Defs.save_solver_flags ());
        let ctx = Invargent_search.NumEnv.new_ctx ~nodeadcode:true (SearchWiring.num_env ()) in
        ctx.flags.deadcode <- false;
        ctx.flags.num_fail <- true;
        let num_snap = Invargent_search.NumEnv.save_flags ctx in
        ctx.flags.deadcode <- true;
        ctx.flags.num_fail <- false;
        ctx.flags.num_timeout <- true;
        Invargent_search.NumEnv.restore_abd_flags ctx num_snap;
        assert_equal ~msg:"restore_abd_flags preserves deadcode while restoring numeric flags"
          (true, true, false)
          (ctx.flags.deadcode, ctx.flags.num_fail, ctx.flags.num_timeout)));

  "#315: Native_num_sort.abd reports clean num_fail even on early refusal" >:: (fun () ->
    with_nodeadcode true (fun () ->
        let vn = VNam (Int_sort, "n") in
        let q = make_q ~unis:[vn] [vn] in
        let bvs = VarSet.singleton vn in
        (* 1. Contradictory premise raises Contradiction before branch search runs. *)
        (match abd_result q ~bvs ~xbvs:[] ~upward_of:q.upward_of
                 ~nonparam_vars:VarSet.empty ~discard:[]
                 [true, [], numeric_formula "n = 0 ∧ n = 1", numeric_formula "0 ≤ n"] with
         | Ok _ -> assert_failure "expected Contradiction on unsatisfiable premise"
         | Error (Terms.Contradiction _, flags) ->
           assert_bool "early Contradiction must report clean num_fail"
             (not flags.num_fail)
         | Error (exn, _) -> raise exn);
        (* 2. Empty branch list succeeds with clean num_fail. *)
        (match abd_result q ~bvs ~xbvs:[] ~upward_of:q.upward_of
                 ~nonparam_vars:VarSet.empty ~discard:[] [] with
         | Error (exn, _) -> raise exn
         | Ok ((_, ans), flags) ->
           assert_equal ~printer:(Terms.pr_to_str pr_formula) [] ans;
           assert_bool "empty branch list must report clean num_fail"
             (not flags.num_fail));
        (* 3. Local-universal rotation stays available when discard mentions a
           downstream existential that the rotation can bind (k = 0 => m = 0). *)
        let vk = VNam (Int_sort, "k") and vm = VNam (Int_sort, "m") in
        let q_rot = make_q ~unis:[vk] [vk; vm] in
        let _, ans_rot = abd q_rot ~bvs:VarSet.empty ~xbvs:[]
            ~upward_of:q_rot.upward_of ~nonparam_vars:VarSet.empty
            ~discard:[numeric_formula "m = 0"]
            [true, [], numeric_formula "k = 0", numeric_formula "m = 0"] in
        assert_bool "rotation proves k = 0 => m = 0 without implying discarded m = 0"
          (implies_cnj (satisfiable_exn (numeric_formula "k = 0" @ ans_rot))
             (numeric_formula "m = 0") &&
           not (implies_cnj (satisfiable_exn ans_rot) (numeric_formula "m = 0")))));

  "#383: the seeded failure probe counts a dead extremum case and keeps its sibling" >:: (fun () ->
    (* The empty-premise branch forces x = k and seeds the failure probe.
       The premise min(k, 5 - i) ≤ 0 splits into one case per arm:
       k ≤ 0 and 5 ≤ i. The probe's candidate i ≤ 0 kills the 5 ≤ i case
       and leaves the k ≤ 0 case live, so the case counter accepts it.
       A zero fail budget stops the main search. Since the probe finds the
       failing branch solvable, num_fail reports a budget stop.
       Rejecting the candidate at its first dead case would make the probe
       call the branch unsolvable and clear the flag. *)
    let saved_fail_timeout = !abd_fail_timeout_count in
    Fun.protect ~finally:(fun () ->
        abd_fail_timeout_count := saved_fail_timeout) (fun () ->
        with_nodeadcode true (fun () ->
            abd_fail_timeout_count := 0;
            let branch prem concl =
              (if prem = "" then [] else numeric_formula prem), numeric_formula concl in
            match run_brs_result ~unis:VarSet.empty
                    [branch "" "x = k";
                     branch "min(k, 5 + -i) ≤ 0" "i ≤ 0";
                     branch "i ≤ 9" "1 ≤ x";
                     branch "j ≤ 0" "j ≤ i"] with
            | Ok _ -> assert_failure "expected the zero fail budget to stop abduction"
            | Error (Terms.Suspect _, flags) ->
              assert_bool "a solvable failing branch keeps num_fail set"
                flags.num_fail
            | Error (exn, _) -> raise exn)));

  "#349: probe_joint suspends an active GuardBudget and NumQuery entry points" >:: (fun () ->
    let saved_flags = Defs.save_solver_flags ()
    and saved_fail_timeout = !abd_fail_timeout_count
    and saved_work = !GuardBudget.guard_abduction_work in
    Fun.protect ~finally:(fun () ->
        GuardBudget.guard_abduction_work := saved_work;
        abd_fail_timeout_count := saved_fail_timeout;
        Defs.restore_solver_flags saved_flags) (fun () ->
        with_nodeadcode true (fun () ->
            abd_fail_timeout_count := 0;
            (* Measure work spent by the #383 case when probe_joint suspends the
               active budget, then re-run capped at that exact work count so any
               un-suspended probe debit would raise Guard_search_limit. *)
            let branch prem concl =
              (if prem = "" then [] else numeric_formula prem), numeric_formula concl in
            let branches = [
              branch "" "x = k";
              branch "min(k, 5 + -i) ≤ 0" "i ≤ 0";
              branch "i ≤ 9" "1 ≤ x";
              branch "j ≤ 0" "j ≤ i";
            ] in
            let run_with_cap cap =
              GuardBudget.guard_abduction_work := cap;
              let budget = GuardBudget.make_guard_search_budget () in
              GuardBudget.with_guard_search_budget budget (fun () ->
                  (match run_brs ~unis:VarSet.empty branches with
                   | _ -> assert_failure "expected Suspect on zero fail budget"
                   | exception Terms.Suspect _ -> ());
                  assert_bool "active guard hooks remain installed after probe_joint"
                    (Option.is_some (GuardBudget.active_guard_hooks ()));
                  assert_bool "outer budget not intervened during suspended probe"
                    (not (GuardBudget.guard_budget_intervened budget)));
              let _, lines =
                Trace.capture ~search:true ~answers:false (fun () ->
                    GuardBudget.trace_guard_search_budget budget) in
              (find_guard_work_summary lines).gw_used in
            let used = run_with_cap 100_000 in
            (* Main search with fail_timeout=0 spends 27 units before probe_joint;
               any probe debit against the outer budget raises Guard_search_limit
               at cap=27 and increases [used] above 27. *)
            assert_equal ~printer:string_of_int 27 used;
            let used_tight = run_with_cap 27 in
            assert_equal ~printer:string_of_int 27 used_tight));
    (* Direct pinning of extracted NumQuery procedures. *)
    let vk = VNam (Int_sort, "k") in
    let vx = VNam (Num_sort, "x") and vy = VNam (Num_sort, "y") in
    (match NumQuery.project_single_cell ~max_rows:64 ~vars:(VarSet.singleton vk)
             ~admission:[] (numeric_formula "0 ≤ k ∧ k ≤ n") with
     | None -> assert_failure "expected single-cell projection of 0 <= k <= n"
     | Some cell ->
       assert_bool "projected cell eliminates hidden variable k"
         (not (VarSet.mem vk (fvs_formula cell)));
       let expected = numeric_formula "0 ≤ n" in
       assert_bool "projected cell implies 0 <= n"
         (implies_cnj (satisfiable_exn cell) expected);
       assert_bool "0 <= n implies projected cell"
         (implies_cnj (satisfiable_exn expected) cell));
    assert_equal true
      (NumQuery.quantified_clauses_valid ~max_rows:64
         ~prefix:[NumQuery.Forall (VarSet.singleton vx); NumQuery.Exists (VarSet.singleton vy)]
         [numeric_formula "0 ≤ x", numeric_formula "x ≤ y"]);
    (try
       ignore (NumQuery.quantified_clauses_valid ~caller:"Custom.check"
                 ~prefix:[NumQuery.Forall (VarSet.singleton vx);
                          NumQuery.Exists (VarSet.singleton vx)] []);
       assert_failure "expected Invalid_argument for overlapping blocks"
     with Invalid_argument msg ->
       assert_bool "custom caller prefix preserved"
         (String.starts_with ~prefix:"Custom.check:" msg));
    assert_equal (NumQuery.Uncovered { exact = true; none_covered = true })
      (NumQuery.common_result_check ~max_rows:64
         ~keys:(VarSet.singleton vk) ~witnesses:VarSet.empty
         ~admissions:[numeric_formula "0 ≤ k ∧ k ≤ n"]
         ~post:(numeric_formula "0 ≤ k")
         (numeric_formula "0 ≤ n"));
    assert_equal NumQuery.Covered
      (NumQuery.common_result_check ~max_rows:64
         ~keys:(VarSet.singleton vk) ~witnesses:VarSet.empty
         ~admissions:[numeric_formula "0 ≤ k ∧ k ≤ n"]
         ~post:(numeric_formula "1 ≤ k")
         (numeric_formula "0 ≤ n"));
    assert_equal true
      (NumQuery.common_result_possible
         ~keys:(VarSet.singleton vk) ~witnesses:VarSet.empty
         ~admissions:[numeric_formula "0 ≤ k ∧ k ≤ n"]
         ~post:(numeric_formula "0 ≤ k")
         (numeric_formula "0 ≤ n"));
    assert_equal false
      (NumQuery.common_result_possible
         ~keys:(VarSet.singleton vk) ~witnesses:VarSet.empty
         ~admissions:[numeric_formula "0 ≤ k ∧ k ≤ n"]
         ~post:(numeric_formula "1 ≤ k")
         (numeric_formula "0 ≤ n")));

  "integer_observation_possible clears positive denominators before rounding (#696)" >:: (fun () ->
    (* Rational key x, rational intermediate y, single Int_sort observation n. *)
    let keys = VarSet.singleton (VNam (Num_sort, "x")) in
    let post = numeric_formula "x ≤ -1" in
    let check ~admissions pre =
      let admissions = List.map numeric_formula admissions in
      let pre = numeric_formula pre in
      let rat =
        NumQuery.common_result_possible ~keys ~witnesses:VarSet.empty
          ~admissions ~post pre in
      let int_res =
        NumQuery.common_result_check ~max_rows:64 ~keys ~witnesses:VarSet.empty
          ~admissions ~post pre in
      rat, int_res in
    let assert_exact_uncovered msg (rat, int_res) =
      assert_bool (msg ^ " (rational)") rat;
      match int_res with
      | NumQuery.Uncovered { exact = true; _ } -> ()
      | _ -> assert_failure (msg ^ ": expected exact Uncovered") in
    let assert_covered ~expected_rat msg (rat, int_res) =
      assert_equal ~msg:(msg ^ " (rational)") expected_rat rat;
      assert_equal ~msg:(msg ^ " (integer)") NumQuery.Covered int_res in
    (* Family 1: isolated variable-row failure (a = +-2/3, c = 0, d_max = 1). *)
    let refute_2y0 = ["x = -1"; "x = 0 ∧ 2 y = 0"] in
    let closed_only = ["x = -1"] in
    assert_exact_uncovered "isolated upper strict [-3/2, 0)"
      (check ~admissions:refute_2y0 "n = 3 y ∧ -1 ≤ 2 y ∧ y ≤ 0");
    assert_exact_uncovered "isolated upper closed [-3/2, 0]"
      (check ~admissions:closed_only "n = 3 y ∧ -1 ≤ 2 y ∧ y ≤ 0");
    assert_covered ~expected_rat:false "isolated open endpoint {0} strict"
      (check ~admissions:refute_2y0 "n = 3 y ∧ y = 0");
    assert_exact_uncovered "isolated open endpoint {0} closed"
      (check ~admissions:closed_only "n = 3 y ∧ y = 0");
    assert_covered ~expected_rat:true "isolated upper open-both (-1, 0)"
      (check ~admissions:["x = -1"; "x = 0 ∧ 2 y = 0"; "x = 0 ∧ 3 y = -1"]
         "n = 3 y ∧ -1 ≤ 3 y ∧ y ≤ 0");
    assert_exact_uncovered "isolated upper control [-2, 0)"
      (check ~admissions:refute_2y0 "n = 3 y ∧ -2 ≤ 3 y ∧ y ≤ 0");
    assert_exact_uncovered "isolated lower strict (0, 3/2]"
      (check ~admissions:refute_2y0 "n = 3 y ∧ 0 ≤ y ∧ 2 y ≤ 1");
    assert_exact_uncovered "isolated lower closed [0, 3/2]"
      (check ~admissions:closed_only "n = 3 y ∧ 0 ≤ y ∧ 2 y ≤ 1");
    assert_covered ~expected_rat:true "isolated lower open-both (0, 1)"
      (check ~admissions:["x = -1"; "x = 0 ∧ 2 y = 0"; "x = 0 ∧ 3 y = 1"]
         "n = 3 y ∧ 0 ≤ y ∧ 3 y ≤ 1");
    assert_exact_uncovered "isolated lower control (0, 2]"
      (check ~admissions:refute_2y0 "n = 3 y ∧ 0 ≤ y ∧ 3 y ≤ 2");
    (* Family 2: minimal denominator-2 integer open endpoint (a = +-1/2, c = 0). *)
    let refute_y0 = ["x = -1"; "x = 0 ∧ y = 0"] in
    assert_exact_uncovered "minimal den2 upper strict [-1, 0)"
      (check ~admissions:refute_y0 "n = 2 y ∧ -1 ≤ 2 y ∧ 2 y ≤ 0");
    assert_exact_uncovered "minimal den2 lower strict (0, 1]"
      (check ~admissions:refute_y0 "n = 2 y ∧ 0 ≤ 2 y ∧ 2 y ≤ 1");
    (* Family 3: nonzero integer open endpoint p0 = 1 (a = +-1/2, c = -+1/2). *)
    let refute_y_half = ["x = -1"; "x = 0 ∧ y = 1/2"] in
    assert_exact_uncovered "nonzero upper strict [0, 1)"
      (check ~admissions:refute_y_half "n = 2 y ∧ 0 ≤ 2 y ∧ 2 y ≤ 1");
    assert_exact_uncovered "nonzero lower strict (1, 2]"
      (check ~admissions:refute_y_half "n = 2 y ∧ 1 ≤ 2 y ∧ 2 y ≤ 2");
    (* Family 4: isolated constant-denominator row (a = +-1, c = -1/2, d_max = 1). *)
    assert_exact_uncovered "const-den upper strict [-1/2, 1/2)"
      (check ~admissions:refute_y_half "n = y ∧ -1 ≤ 2 y ∧ 2 y ≤ 1");
    assert_exact_uncovered "const-den lower strict (-1/2, 1/2]"
      (check ~admissions:["x = -1"; "x = 0 ∧ y = -1/2"]
         "n = y ∧ -1 ≤ 2 y ∧ 2 y ≤ 1"));

]


let () =
  let executable = Filename.basename Sys.executable_name in
  let chop f =
    try Filename.chop_extension f with Invalid_argument _ -> f in
  let executable = chop (chop executable) in
  if executable = "NumLogicTest"
  then ignore (OUnit.run_test_tt ~verbose:true tests)
