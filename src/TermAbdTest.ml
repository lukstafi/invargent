(** Multi-sort term abduction tests for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)
open OUnit
open Defs
open Terms
open Invargent_search

module Term = TermAbd.Make (SearchWiring.Native_sorts)
module MS = Sorts.Make (SearchWiring.Native_sorts)

let debug = ref (* true *)false

let contains = Aux.contains

let cmp_v v1 v2 = Same_quant
let uni_v v = v=VNam (Type_sort, "tx")
              || v=VNam (Type_sort, "ty")
let q = {cmp_v; uni_v; same_as = (fun _ _ -> ()); checkpoint = (fun () () -> ());
         upward_of = (fun _ _ -> false); b_renaming = (fun _ -> VarMap.empty)}

let p_formula s = Parser.formula Lexer.token (Lexing.from_string s)

let br_simple lhs rhs =
  let lhs = unify ~use_quants:false q lhs in
  let {cnj_typ=rhs; _} = unify ~use_quants:false q rhs in
  lhs, rhs

(* Enumerate candidate [skip] by feeding earlier answers into [discard]. *)
let abd_typ_nth ?(validation=[]) ?(dissociate=false) ?(discard=[]) skip lhs rhs =
  let settings = SearchWiring.settings_of_globals () in
  let rec loop n disc =
    let flags = ref empty_solver_flags in
    match
      Term.abd_typ settings q ~bvs:VarSet.empty ~dissociate
        ~validation ~neg_validate:(fun _ -> 0) ~discard:disc ~flags
        [lhs, rhs]
    with
    | _, _, vs, ans_typ, _ ->
      if n = 0 then Some ans_typ
      else loop (n - 1) ((vs, ans_typ) :: disc)
    | exception (NoAnswer _ | Contradiction _ | Suspect _) -> None in
  loop skip discard

let test_simple lhs_m rhs_m ?(validation=[]) skip res =
  let lhs = p_formula lhs_m and rhs = p_formula rhs_m in
  let lhs, rhs = br_simple lhs rhs in
  let ans =
    match abd_typ_nth ~validation skip lhs rhs with
    | None -> "none"
    | Some ans_typ -> pr_to_str pr_formula (to_formula ans_typ) in
  let msg = "["^string_of_int skip^"] "^lhs_m^" ⟹ "^rhs_m in
  assert_equal ~printer:(fun x -> x) ~msg res ans

let num_of phi = Aux.map_some (function A (Num_atom a) -> Some a | _ -> None) phi

let run_host_abd ?premise ?(rigid_params=VarSet.empty) ?(iter_no=0) ?(discard=SearchWiring.Host.no_discard)
    q ~bvs ~xbvs ~upward_of ~nonparam_vars brs negs =
  let settings = SearchWiring.settings_of_globals () in
  let call : Sort.abd_call = {
    bvs;
    rigid_params; under_contract = false;
    xbvs = List.map (fun (id, vs) -> Problem.Pred.make ~kind:Invariant id, vs) xbvs;
    orig_ren = Hashtbl.create 4;
    b_of_v = Fun.id;
    upward_of;
    nonparam_vars;
    allow_fractional = (fun _ -> false);
    round = iter_no;
    trace_site = "main";
    recover_caller = false;
    dissociate = false;
    any_negatives = negs <> [];
    neg_before_abd = settings.neg_before_abd; settle_types = Fun.id;
  } in
  let inputs = List.map (fun (is_nonrec, chi_pos, prem, concl) ->
      Problem.{
        is_nonrec;
        chi_pos = List.map (fun (id, ren) -> Problem.Pred.make ~kind:Invariant id, ren) chi_pos;
        prem;
        concl;
      }) brs in
  let negs = List.map (fun (cell, loc) ->
      Sort.{cell; premise = Option.value ~default:cell premise; loc}) negs in
  SearchWiring.Host.abd
    ~settings
    ~sort_negatives:true ~call_inputs:[] q call ~discard inputs negs

let host_abd_exn ?premise ?rigid_params ?iter_no ?discard q ~bvs ~xbvs ~upward_of ~nonparam_vars brs negs =
  match run_host_abd ?premise ?rigid_params ?iter_no ?discard q ~bvs ~xbvs ~upward_of ~nonparam_vars brs negs with
  | Ok (res, flags) -> res, flags
  | Error (exn, _) -> raise exn

let owner_scope i m n =
  let q_nested =
    {q with
     cmp_v = (fun a b ->
         if a = i && (b = m || b = n) then Left_of
         else if (a = m || a = n) && b = i then Right_of
         else Same_quant);
     upward_of = (fun _ _ -> true)} in
  q_nested, VarSet.of_list [i; m; n], VarSet.singleton i

let tests = "TermAbd" >::: [

  "discard the same index shape in both term representations" >:: (fun () ->
    let index = VNam (Num_sort, "i") and order = VNam (Order_sort, "o") in
    let v = VNam (Type_sort, "a") in
    let binding leaf = VarMap.singleton v (TCons (CNam "Carrier", [leaf]), dummy_loc) in
    let offered = TVar index and numeric = num (NumDefs.Lin (1,1,index)) in
    let ordered = Alien (Order_term (OrderDefs.OVar order)) in
    let rejected proposal cut =
      abd_typ_nth ~dissociate:true ~discard:[[], binding cut] 0
        (sep_formulas []) (binding proposal) = None in
    assert_bool "numeric variable versus arithmetic term" (rejected offered numeric);
    assert_bool "order variable versus order term" (rejected (TVar order) ordered);
    assert_bool "different index sorts" (not (rejected offered ordered)));

  "validate an input with an indirect type cycle" >:: (fun () ->
    Terms.reset_state ();
    Infer.reset_state ();
    let sb = (unify ~use_quants:false q (p_formula "ta = (Box tb)")).cnj_typ in
    let validation = [fvs_sb sb, { MS.empty_state with Sort.typ = sb }] in
    test_simple "ta = ta" "tb = (Wrap ta)" ~validation 0 "none");

  "#1208: dropping a candidate does not assume the partial answer again" >:: (fun () ->
    (* [unify] asks [cmp_v] to orient each equation between two variables.
       The first branch puts [equations] of them into the partial answer. The
       premise of the second branch offers as many candidates to drop, and
       only the work it adds is counted. *)
    let oriented equations =
      let eq i = Eqty (TVar (VId (Type_sort, 2*i)), TVar (VId (Type_sort, 2*i+1)), dummy_loc) in
      let eqs first = List.init equations (fun i -> eq (first + i)) in
      let first = br_simple [] (eqs 0)
      and second = br_simple (eqs equations) [eq (2*equations)] in
      let solve answers brs =
        let asked = ref 0 in
        let q = {q with cmp_v = (fun v w -> incr asked; cmp_v v w)} in
        let _, _, _, ans, _ =
          Term.abd_typ (SearchWiring.settings_of_globals ()) q
            ~bvs:VarSet.empty ~dissociate:false ~validation:[]
            ~neg_validate:(fun _ -> 0) ~discard:[]
            ~flags:(ref empty_solver_flags) brs in
        assert_equal ~msg:"the answer has the conclusions and no premise"
          ~printer:string_of_int answers (VarMap.cardinal ans);
        !asked in
      solve (equations + 1) [first; second] - solve equations [first] in
    let once = oriented 40 and twice = oriented 80 in
    assert_bool
      (Printf.sprintf
         "expected under 3 times the oriented equations for twice the premise, got %d and %d"
         once twice)
      (twice < 3 * once));

  "#1208: the premises kept for backtracking share their index facts" >:: (fun () ->
    (* Every conclusion is kept, so at the last candidate the search holds the
       premises of all the earlier ones. [neg_validate] is called twice per
       candidate, and its last call measures them. *)
    let equations = 100 and bounds = 300 in
    let live bounds =
      let eq i = Eqty (TVar (VId (Type_sort, 2*i)), TVar (VId (Type_sort, 2*i+1)), dummy_loc) in
      let bound i = A (Num_atom NumDefs.(
          Leq (Cst (0,1), Lin (1,1,VId (Num_sort, 2*equations+i)), dummy_loc))) in
      let br = br_simple (List.init bounds bound) (List.init equations eq) in
      let words () = Gc.full_major (); (Gc.stat ()).Gc.live_words in
      let before = words () and calls = ref 0 and last = ref 0 in
      let _, _, _, ans, _ =
        Term.abd_typ (SearchWiring.settings_of_globals ()) q
          ~bvs:VarSet.empty ~dissociate:false ~validation:[]
          ~neg_validate:(fun _ ->
              incr calls;
              if !calls = 2 * equations then last := words ();
              0)
          ~discard:[] ~flags:(ref empty_solver_flags) [br] in
      assert_equal ~printer:string_of_int equations (VarMap.cardinal ans);
      assert_equal ~printer:string_of_int (2 * equations) !calls;
      !last - before in
    let without = live 0 and with_bounds = live bounds in
    assert_bool
      (Printf.sprintf "%d numeric facts add %d live words to %d"
         bounds (with_bounds - without) without)
      (with_bounds - without < 100 * bounds));

  "an impossible interval yields no local restriction" >:: (fun () ->
    Terms.reset_state ();
    Infer.reset_state ();
    (* In state_dependent_interval, the child key equals m at both states.
       Its interval [m,m+2] meets [2,4] exactly when 0 <= m <= 4.
       Isolate the negative proposal from the positive search. *)
    let old_no_num_abduction = !SearchConfig.no_num_abduction in
    SearchConfig.no_num_abduction := true;
    Fun.protect ~finally:(fun () -> SearchConfig.no_num_abduction := old_no_num_abduction) @@ fun () ->
    let keys = p_formula
        ("0 ≤ i ∧ i ≤ 1 ∧ min(i, 1 + -i) ≤ 0 ∧ " ^
         "m = max(-1, 24 i + -19)") in
    let guard = p_formula "0 ≤ m ∧ m ≤ 4" in
    let (_, _, (_, answer)), _ =
      host_abd_exn q ~bvs:(VarSet.singleton (VNam (Int_sort, "i"))) ~xbvs:[]
        ~upward_of:q.upward_of ~nonparam_vars:VarSet.empty
        [true, [], [], keys] [keys @ guard, dummy_loc] in
    assert_equal ~printer:(pr_to_str pr_formula) [] answer);

  "mixed impossible and live guards keep only the live bound at neg_num" >:: (fun () ->
    (* With [no_num_abduction = true], this test isolates the partition and
       per-atom pruning stage in [neg_num]; full search and post-search
       revalidation are covered by the tests below. *)
    let check bvs_names =
      Terms.reset_state ();
      Infer.reset_state ();
      let old_no_num_abduction = !SearchConfig.no_num_abduction in
      SearchConfig.no_num_abduction := true;
      Fun.protect ~finally:(fun () -> SearchConfig.no_num_abduction := old_no_num_abduction) @@ fun () ->
      let keys = p_formula
          ("0 ≤ i ∧ i ≤ 1 ∧ min(i, 1 + -i) ≤ 0 ∧ " ^
           "m = max(-1, 24 i + -19) ∧ 0 ≤ n ∧ n ≤ 3") in
      let impossible = p_formula "0 ≤ m ∧ m ≤ 4" in
      let live = p_formula "2 ≤ n" in
      let bvs = List.fold_left (fun s name -> VarSet.add (VNam (Int_sort, name)) s)
          VarSet.empty bvs_names in
      let (_, _, (_, answer)), _ =
        host_abd_exn q ~bvs ~xbvs:[] ~upward_of:q.upward_of ~nonparam_vars:VarSet.empty
          [true, [], [], keys] [keys @ impossible, dummy_loc; keys @ live, dummy_loc] in
      let ans_num = num_of answer in
      let m_var = VNam (Int_sort, "m") in
      assert_bool ("answer should not mention m: " ^ pr_to_str pr_formula answer)
        (not (VarSet.mem m_var (NumDefs.fvs_formula ans_num)));
      assert_bool "answer must exclude the live guard"
        (not (Aux.is_right (NumLogic.satisfiable (ans_num @ num_of (keys @ live)))));
      List.iter (fun state ->
          assert_bool ("answer must admit " ^ state)
            (Aux.is_right (NumLogic.satisfiable (ans_num @ num_of (keys @ p_formula state)))))
        ["i = 0 ∧ n = 0"; "i = 1 ∧ n = 0"] in
    check ["i"];
    check ["i"; "n"]);

  "an unneeded parameter bound from an impossible guard is trimmed after search" >:: (fun () ->
    let domain = p_formula "0 ≤ i ∧ i ≤ 1 ∧ min(i, 1 + -i) ≤ 0" in
    (* 1/3 <= i <= 2/3 contradicts i in {0, 1}, but survives linear simplify.
       Negation elimination proposes a bound on parameter i; post-search
       revalidation must restore both admitted states. *)
    let impossible = p_formula "1 ≤ 3 i ∧ 3 i ≤ 2" in
    let i_var = VNam (Int_sort, "i") in
    let check xbvs brs =
      Terms.reset_state ();
      Infer.reset_state ();
      let (_, _, (_, answer)), _ =
        host_abd_exn q ~bvs:(VarSet.singleton i_var) ~xbvs
          ~upward_of:q.upward_of ~nonparam_vars:VarSet.empty
          brs [domain @ impossible, dummy_loc] in
      let ans_num = num_of answer in
      let ans_state = NumLogic.satisfiable_exn ans_num in
      List.iter (fun point ->
          assert_bool ("answer must still admit " ^ point ^ "; got " ^ pr_to_str pr_formula answer)
            (Aux.is_right (NumLogic.satisfiable ~state:ans_state (num_of (p_formula point)))))
        ["i = 0"; "i = 1"] in
    let owned_i = [1, VarSet.singleton i_var] in
    (* Premise already supplies the domain, so no restriction on i is needed,
       both with empty xbvs and with i owned by a Split scope. *)
    check [] [true, [], domain, p_formula "0 ≤ i"];
    check owned_i [true, [], domain, p_formula "0 ≤ i"];
    (* Positive obligation requires 0 <= i while the domain branch keeps both
       states live; a hint i <= 0 merges with 0 <= i into i = 0 during search
       and must be relaxed back to 0 <= i. *)
    check owned_i [true, [], [], p_formula "0 ≤ i"; true, [], domain, []]);

  "revalidation keeps an owned bound when only a private witness implies it" >:: (fun () ->
    Terms.reset_state ();
    Infer.reset_state ();
    let i_var = VNam (Int_sort, "i")
    and m_var = VNam (Int_sort, "m")
    and n_var = VNam (Int_sort, "n") in
    let q_nested, bvs, scope_i = owner_scope i_var m_var n_var in
    let live_guard = p_formula "1 ≤ i ∧ 0 ≤ n" in
    let ((_, _, (_, answer)), _), lines =
      Trace.capture (fun () ->
          host_abd_exn q_nested ~bvs ~xbvs:[1, scope_i]
            ~upward_of:q_nested.upward_of ~nonparam_vars:VarSet.empty
            [true, [], [], p_formula "i ≤ m ∧ m ≤ 1 ∧ i ≤ 1 ∧ n ≤ -1";
             true, [], p_formula "i = -2 ∧ m = -2 ∧ n = -1", p_formula "i ≤ m"]
            [live_guard, dummy_loc]) in
    assert_bool ("answer-stage revalidation must run; trace was:\n" ^ String.concat "\n" lines)
      (List.exists (fun l ->
           contains l "TRACE neg_num " &&
           contains l "stage=answer " &&
           contains l "live=1 dead=0 ") lines);
    let ans_num = num_of answer in
    let owned_atoms = List.filter (fun a -> VarSet.subset (NumDefs.fvs_atom a) scope_i) ans_num in
    assert_bool ("owner scope for i must still imply i <= 1; got " ^ pr_to_str pr_formula answer)
      (NumLogic.implies_cnj (NumLogic.satisfiable_exn owned_atoms) (num_of (p_formula "i ≤ 1")));
    assert_bool ("answer must exclude the live guard; got " ^ pr_to_str pr_formula answer)
      (not (Aux.is_right (NumLogic.satisfiable (ans_num @ num_of live_guard))));
    assert_bool ("answer must admit i = 1, m = 1, n = -1; got " ^ pr_to_str pr_formula answer)
      (Aux.is_right (NumLogic.satisfiable (ans_num @ num_of (p_formula "i = 1 ∧ m = 1 ∧ n = -1")))));

  "unrelated owner scopes do not exhaust revalidation budget" >:: (fun () ->
    let extra_scopes =
      List.init 200 (fun k ->
          k + 2, VarSet.singleton (VNam (Int_sort, "k" ^ string_of_int k))) in
    let i_var = VNam (Int_sort, "i") and n_var = VNam (Int_sort, "n") in
    let scope_i = VarSet.singleton i_var in
    let bvs = VarSet.add n_var scope_i in
    let live_guard = p_formula "1 ≤ i ∧ 0 ≤ n" in
    Terms.reset_state ();
    Infer.reset_state ();
    let ((_, _, (_, answer)), _), lines =
      Trace.capture (fun () ->
          host_abd_exn q ~bvs ~xbvs:((1, scope_i) :: extra_scopes)
            ~upward_of:q.upward_of ~nonparam_vars:VarSet.empty
            [true, [], [], p_formula "0 ≤ i ∧ -1 ≤ i ∧ -2 ≤ i ∧ -3 ≤ i ∧ n ≤ -1"]
            [live_guard, dummy_loc]) in
    assert_bool ("answer-stage revalidation must run; trace was:\n" ^ String.concat "\n" lines)
      (List.exists (fun l ->
           contains l "TRACE neg_num " &&
           contains l "stage=answer " &&
           contains l "live=1 dead=0 ") lines);
    let ans_num = num_of answer in
    let ans_state = NumLogic.satisfiable_exn ans_num in
    assert_bool ("answer must exclude the live guard; got " ^ pr_to_str pr_formula answer)
      (not (Aux.is_right (NumLogic.satisfiable ~state:ans_state (num_of live_guard))));
    List.iter (fun point ->
        assert_bool ("answer must still admit " ^ point ^ "; got " ^ pr_to_str pr_formula answer)
          (Aux.is_right (NumLogic.satisfiable ~state:ans_state (num_of (p_formula point)))))
      ["i = 0 ∧ n = -1"; "i = 1 ∧ n = -1"]);

  "owner-scope preservation still runs alongside many unrelated scopes" >:: (fun () ->
    let extra_scopes =
      List.init 200 (fun k ->
          k + 2, VarSet.singleton (VNam (Int_sort, "k" ^ string_of_int k))) in
    Terms.reset_state ();
    Infer.reset_state ();
    let i_var = VNam (Int_sort, "i")
    and m_var = VNam (Int_sort, "m")
    and n_var = VNam (Int_sort, "n") in
    let q_nested, bvs, scope_i = owner_scope i_var m_var n_var in
    let live_guard = p_formula "1 ≤ i ∧ 0 ≤ n" in
    let ((_, _, (_, answer)), _), lines =
      Trace.capture (fun () ->
          host_abd_exn q_nested ~bvs
            ~xbvs:((1, scope_i) :: extra_scopes)
            ~upward_of:q_nested.upward_of ~nonparam_vars:VarSet.empty
            [true, [], [], p_formula "i ≤ m ∧ m ≤ 1 ∧ i ≤ 1 ∧ n ≤ -1";
             true, [], p_formula "i = -2 ∧ m = -2 ∧ n = -1", p_formula "i ≤ m"]
            [live_guard, dummy_loc]) in
    assert_bool ("answer-stage revalidation must run; trace was:\n" ^ String.concat "\n" lines)
      (List.exists (fun l ->
           contains l "TRACE neg_num " &&
           contains l "stage=answer " &&
           contains l "live=1 dead=0 ") lines);
    let ans_num = num_of answer in
    let owned_atoms =
      List.filter (fun a -> VarSet.subset (NumDefs.fvs_atom a) scope_i) ans_num in
    assert_bool ("owner scope for i must still imply i <= 1; got " ^ pr_to_str pr_formula answer)
      (NumLogic.implies_cnj (NumLogic.satisfiable_exn owned_atoms) (num_of (p_formula "i ≤ 1")));
    assert_bool ("answer must exclude the live guard; got " ^ pr_to_str pr_formula answer)
      (not (Aux.is_right (NumLogic.satisfiable (ans_num @ num_of live_guard))));
    assert_bool ("answer must admit i = 1, m = 1, n = -1; got " ^ pr_to_str pr_formula answer)
      (Aux.is_right (NumLogic.satisfiable (ans_num @ num_of (p_formula "i = 1 ∧ m = 1 ∧ n = -1")))));

  "mixed impossible parameter hint and live guard keep only the live bound" >:: (fun () ->
    Terms.reset_state ();
    Infer.reset_state ();
    let bvs = VarSet.add (VNam (Int_sort, "n")) (VarSet.singleton (VNam (Int_sort, "i"))) in
    let domain = p_formula "0 ≤ i ∧ i ≤ 1 ∧ min(i, 1 + -i) ≤ 0 ∧ 0 ≤ n" in
    let impossible = p_formula "1 ≤ 3 i ∧ 3 i ≤ 2" in
    let live = p_formula "1 ≤ n" in
    let (_, _, (_, answer)), _ =
      host_abd_exn q ~bvs ~xbvs:[] ~upward_of:q.upward_of ~nonparam_vars:VarSet.empty
        [true, [], domain, p_formula "0 ≤ i ∧ 0 ≤ n"]
        [domain @ impossible, dummy_loc; domain @ live, dummy_loc] in
    let ans_num = num_of answer in
    assert_bool "answer must exclude the live guard"
      (not (Aux.is_right (NumLogic.satisfiable (ans_num @ num_of (domain @ live)))));
    List.iter (fun point ->
        assert_bool ("answer must admit " ^ point ^ "; got " ^ pr_to_str pr_formula answer)
          (Aux.is_right (NumLogic.satisfiable (ans_num @ num_of (p_formula point)))))
      ["i = 0 ∧ n = 0"; "i = 1 ∧ n = 0"]);

  "a live negative atom made redundant by a positive obligation is trimmed" >:: (fun () ->
    Terms.reset_state ();
    Infer.reset_state ();
    let n_var = VNam (Int_sort, "n") in
    let pos = p_formula "2 ≤ n ∧ 0 ≤ m ∧ m ≤ 6 ∧ l = 0" in
    let guard = p_formula "n ≤ 0 ∧ m + l ≤ 4" in
    let (_, _, (_, answer)), _ =
      host_abd_exn q ~bvs:(VarSet.singleton n_var) ~xbvs:[]
        ~upward_of:q.upward_of ~nonparam_vars:VarSet.empty
        [true, [], [], pos] [guard, dummy_loc] in
    let ans_num = num_of answer in
    assert_bool "answer must exclude the guard"
      (not (Aux.is_right (NumLogic.satisfiable (ans_num @ num_of guard))));
    assert_bool ("answer must admit n = 2, m = 0, l = 0; got " ^ pr_to_str pr_formula answer)
      (Aux.is_right (NumLogic.satisfiable (ans_num @ num_of (p_formula "n = 2 ∧ m = 0 ∧ l = 0")))));

  "a conflicting dead-guard hint does not block a solvable live guard" >:: (fun () ->
    Terms.reset_state ();
    Infer.reset_state ();
    let i_var = VNam (Int_sort, "i") in
    let domain = p_formula "0 ≤ i ∧ i ≤ 1 ∧ min(i, 1 + -i) ≤ 0" in
    let impossible = p_formula "1 ≤ 3 i ∧ 3 i ≤ 2" in
    let live_high = p_formula "1 ≤ i" in
    let live_low = p_formula "i ≤ 0" in
    List.iter (fun (live, kept_point) ->
        Terms.reset_state ();
        Infer.reset_state ();
        let (_, _, (_, answer)), _ =
          host_abd_exn q ~bvs:(VarSet.singleton i_var) ~xbvs:[]
            ~upward_of:q.upward_of ~nonparam_vars:VarSet.empty
            [true, [], domain, p_formula "0 ≤ i"]
            [domain @ impossible, dummy_loc; domain @ live, dummy_loc] in
        let ans_num = num_of answer in
        assert_bool "answer must exclude the live guard"
          (not (Aux.is_right (NumLogic.satisfiable (ans_num @ num_of (domain @ live)))));
        assert_bool ("answer must admit " ^ kept_point)
          (Aux.is_right (NumLogic.satisfiable (ans_num @ num_of (p_formula kept_point)))))
      [live_high, "i = 0"; live_low, "i = 1"]);

  "a conflicting live negative proposal falls back to positive obligations unless discarded" >:: (fun () ->
    let n_var = VNam (Int_sort, "n") in
    let bvs = VarSet.singleton n_var in
    Terms.reset_state ();
    Infer.reset_state ();
    let saved_flags = Defs.save_solver_flags () in
    Defs.clear_solver_flags ();
    Fun.protect
      ~finally:(fun () -> Defs.restore_solver_flags saved_flags)
      (fun () ->
         (* Positive branch forces n = 1 while the negative branch also carries n = 1,
            so neg_num proposes n <= 0. Falling back to the positive branch keeps n = 1
            and leaves solver budget flags clear. *)
         let ((_, _, (_, answer)), flags), lines =
           Trace.capture (fun () ->
               host_abd_exn q ~bvs ~xbvs:[] ~upward_of:q.upward_of ~nonparam_vars:VarSet.empty
                 [true, [], [], p_formula "n = 1"]
                 [p_formula "n = 1", dummy_loc]) in
         assert_bool ("the search must propose a guard; trace was:\n" ^ String.concat "\n" lines)
           (List.exists (fun l -> contains l "stage=search ") lines);
         assert_bool "no guard is synthesized again when no clause is refuted"
           (not (List.exists (fun l -> contains l "stage=retry ") lines));
         let ans_num = num_of answer in
         assert_bool ("expected n = 1; got " ^ pr_to_str pr_formula answer)
           (NumLogic.implies_cnj (NumLogic.satisfiable_exn ans_num) (num_of (p_formula "n = 1")));
         assert_bool "num timeout flag should stay clear" (not flags.num_timeout);
         assert_bool "num candidates flag should stay clear" (not flags.num_candidates);
         assert_bool "num fail flag should stay clear" (not flags.num_fail);
         (* When the valid negative guard itself is in discard, do not drop
            search_neg to manufacture an unguarded answer. *)
         let disc_guard =
           match SearchWiring.Host.cut Num_sort (p_formula "1 ≤ n") SearchWiring.Host.no_discard with
           | Some (_, d) -> d
           | None -> assert_failure "expected cut to add 1 <= n" in
         let rejected =
           match run_host_abd ~discard:disc_guard q ~bvs ~xbvs:[] ~upward_of:q.upward_of
                   ~nonparam_vars:VarSet.empty
                   [true, [], [], []]
                   [p_formula "n ≤ 0", dummy_loc] with
           | Error (NoAnswer (Num_sort, msg, _, _), _) -> msg = NumSort.abduction_failed_msg
           | _ -> false in
         assert_bool "discarded negative guard must fail rather than drop search_neg" rejected;
         (* Stale global budget flags must not leak into the returned flags of a
            fresh ordinary numerical abduction failure. *)
         let k_var = VNam (Int_sort, "k") in
         let q_k = {q with uni_v = (fun v -> v = k_var)} in
         Defs.num_abd_timeout_flag := true;
         let stale_rejected, stale_flags =
           match run_host_abd q_k ~bvs ~xbvs:[] ~upward_of:q_k.upward_of
                   ~nonparam_vars:VarSet.empty
                   [true, [], p_formula "k = 0", p_formula "n = 1";
                    true, [], p_formula "k = 1", p_formula "n = 2"]
                   [p_formula "n = 1", dummy_loc] with
           | Error (NoAnswer (Num_sort, msg, _, _), fl) when msg = NumSort.abduction_failed_msg -> true, fl
           | _ -> false, empty_solver_flags in
         assert_bool "conflicting positive branches must still fail" stale_rejected;
         assert_bool "stale timeout flag must not leak onto current failure"
           (not stale_flags.num_timeout);
         (* A clean later abduction also reports clear flags on success. *)
         let (_, _, (_, ok_answer)), ok_flags =
           host_abd_exn q ~bvs ~xbvs:[] ~upward_of:q.upward_of ~nonparam_vars:VarSet.empty
             [true, [], [], p_formula "n = 1"] [] in
         assert_bool ("expected n = 1; got " ^ pr_to_str pr_formula ok_answer)
           (NumLogic.implies_cnj (NumLogic.satisfiable_exn (num_of ok_answer)) (num_of (p_formula "n = 1")));
         assert_bool "clean abduction must report clear timeout flag on success"
           (not ok_flags.num_timeout);
         (* A rounded retry that stops at its budget (pool exhaustion or local cap)
            must block the positive-only fallback even when the rational failure
            left its flags clear. *)
         let saved_to = !GuardBudget.abd_timeout_count in
         GuardBudget.abd_timeout_count := 1;
         Fun.protect
           ~finally:(fun () -> GuardBudget.abd_timeout_count := saved_to)
           (fun () ->
              let retry_blocked =
                match run_host_abd q ~bvs ~xbvs:[] ~upward_of:q.upward_of ~nonparam_vars:VarSet.empty
                        [true, [], [], p_formula "n = 1"]
                        [p_formula "n = 1", dummy_loc] with
                | Error (NoAnswer (Num_sort, msg, _, _), _) -> msg = NumSort.abduction_failed_msg
                | _ -> false in
              assert_bool "budget-stopped rounded retry must block positive-only fallback"
                retry_blocked)));

  "#1243: revalidation weakens the answer over the proposal that gave it" >:: (fun () ->
    Terms.reset_state ();
    Infer.reset_state ();
    let var x = VNam (Int_sort, x) in
    let m_var = var "m" and n_var = var "n" in
    (* The branch refutes [k ≤ i]. The guards of the two clauses with it, one
       over the rigid [m], are in the first proposal only. *)
    let ((_, _, (_, answer)), _), lines =
      Trace.capture (fun () ->
          host_abd_exn q ~rigid_params:(VarSet.singleton m_var)
            ~bvs:(VarSet.of_list [var "i"; var "j"; n_var])
            ~xbvs:[1, VarSet.singleton n_var]
            ~upward_of:q.upward_of ~nonparam_vars:VarSet.empty
            [true, [], [], p_formula "i ≤ n ∧ i ≤ -3 ∧ 0 ≤ k"]
            [p_formula "1 ≤ n ∧ m ≤ j ∧ k ≤ i", dummy_loc;
             p_formula "n ≤ 0", dummy_loc;
             p_formula "k ≤ i ∧ 0 ≤ j", dummy_loc]) in
    assert_bool ("the retry must run; trace was:\n" ^ String.concat "\n" lines)
      (List.exists (fun l -> contains l "stage=retry ") lines);
    assert_bool ("answer must keep 1 ≤ n; got " ^ pr_to_str pr_formula answer)
      (NumLogic.implies_cnj (NumLogic.satisfiable_exn (num_of answer)) (num_of (p_formula "1 ≤ n"))));

  "integer-impossible dead guard skips negation_elim without conflicting hints (#245)" >:: (fun () ->
    Terms.reset_state ();
    Infer.reset_state ();
    let i_var = VNam (Int_sort, "i") and j_var = VNam (Int_sort, "j") in
    let bvs = VarSet.add j_var (VarSet.singleton i_var) in
    let domain = p_formula
        ("0 ≤ i ∧ i ≤ 2 ∧ 0 ≤ l ∧ " ^
         "min(l, 11 + -5 i + -5 l) ≤ 0 ∧ min(l, 5 i + 5 l + -19) ≤ 0 ∧ " ^
         "min(l, -4 + -5 i + 5 l) ≤ 0 ∧ min(l, 5 i + -5 l + -4) ≤ 0") in
    let guard = p_formula "1 ≤ l ∧ l ≤ j" in
    let ((_, _, (_, answer)), _), lines =
      Trace.capture (fun () ->
          host_abd_exn q ~bvs ~xbvs:[] ~upward_of:q.upward_of ~nonparam_vars:VarSet.empty
            [true, [], domain, p_formula "0 ≤ i ∧ i ≤ 2 ∧ 0 ≤ j"]
            [domain @ guard, dummy_loc]) in
    let ans_num = num_of answer in
    assert_bool ("answer must admit i = 2 and j = 2; got " ^ pr_to_str pr_formula answer)
      (Aux.is_right (NumLogic.satisfiable (ans_num @ num_of (p_formula "i = 2 ∧ j = 2"))));
    assert_bool
      ("dead integer-impossible guard must emit kept=[] dropped=[]; trace was:\n" ^
       String.concat "\n" lines)
      (List.exists (fun l ->
           String.length l >= 14 && String.sub l 0 14 = "TRACE neg_num " &&
           contains l "live=0 dead=1 " &&
           contains l "kept=[] " &&
           contains l "dropped=[] ") lines));

  "neg_num prefers a premise-killing guard over a conclusion-refuting negation (#323)" >:: (fun () ->
    let n_var = VNam (Int_sort, "n") and m_var = VNam (Int_sort, "m") in
    let bvs = VarSet.add m_var (VarSet.singleton n_var) in
    let saved_nodeadcode = !Defs.nodeadcode in
    Defs.nodeadcode := false;
    Fun.protect ~finally:(fun () -> Defs.nodeadcode := saved_nodeadcode) (fun () ->
        let check label q_case brs premise neg =
          Terms.reset_state ();
          Infer.reset_state ();
          let (_, _, (_, answer)), _ =
            host_abd_exn ~premise q_case ~bvs ~xbvs:[] ~upward_of:q_case.upward_of ~nonparam_vars:VarSet.empty
              brs [neg, dummy_loc] in
          let ans_num = num_of answer in
          let msg = label ^ ": got " ^ pr_to_str pr_formula answer in
          assert_bool (msg ^ " must exclude the negative guard")
            (not (Aux.is_right (NumLogic.satisfiable (ans_num @ num_of neg))));
          assert_bool (msg ^ " must imply n ≤ 0")
            (NumLogic.implies_cnj (NumLogic.satisfiable_exn ans_num) (num_of (p_formula "n ≤ 0")));
          assert_bool (msg ^ " must admit n = 0 ∧ m = 1")
            (Aux.is_right (NumLogic.satisfiable (ans_num @ num_of (p_formula "n = 0 ∧ m = 1")))) in
        (* Direct branch premises. *)
        check "direct premises" q
          [true, [], p_formula "1 ≤ n", p_formula "m = n";
           true, [], p_formula "n ≤ 0", p_formula "m = 1"]
          (p_formula "1 ≤ n") (p_formula "1 ≤ n ∧ m = n");
        (* Local guard variables bound by an enclosing unconditional branch,
           matching Infer's lowering of [if 1 <= n]. *)
        let q_enc =
          {q with cmp_v = (fun v1 v2 ->
               match VarSet.mem v1 bvs, VarSet.mem v2 bvs with
               | true, false -> Left_of
               | false, true -> Right_of
               | _ -> Same_quant)} in
        check "enclosing guard bindings" q_enc
          [true, [], [], p_formula "k = n ∧ l = 1 ∧ i = k + 1 ∧ j = 1";
           true, [], p_formula "l ≤ k", p_formula "m = k";
           true, [], p_formula "i ≤ j", p_formula "m = 1"]
          (p_formula "l ≤ k") (p_formula "k = n ∧ l = 1 ∧ i = k + 1 ∧ j = 1 ∧ l ≤ k ∧ m = k")));

  "simple abduction: eval" >::
    (fun () ->
       skip_if !debug "debug";
      let lhs1 = "(Term td) = ta ∧ Int = td" and rhs1 = "tb = Int" in
      Terms.reset_state ();
      Infer.reset_state ();
      try
        (* [discard]-filtered enumeration skips candidates implied by earlier
           answers (such as [td = Int ∧ tb = Int], implied by [tb = td]). *)
        test_simple lhs1 rhs1 0 "tb = td";
        test_simple lhs1 rhs1 1 "td = tb";
        test_simple lhs1 rhs1 2 "tb = Int";
        test_simple lhs1 rhs1 3 "ta = (Term tb)";
        test_simple lhs1 rhs1 4 "none";
      with (Defs.Report_toplevel _ | Terms.Contradiction _) as exn ->
        ignore (Format.flush_str_formatter ());
        Terms.pr_exception Format.str_formatter exn;
        assert_failure (Format.flush_str_formatter ())
    );

  "simple abduction: avoid subst" >::
    (fun () ->
       skip_if !debug "debug";
      let lhs1 = "tx = F(ty) ∧ ta = A" and rhs1 = "tb = G(ta)" in
      Terms.reset_state ();
      Infer.reset_state ();
      try
        test_simple lhs1 rhs1 0 "tb = (G ta)";
        test_simple lhs1 rhs1 1 "tb = (G A)";
        test_simple lhs1 rhs1 2 "none";
      with (Defs.Report_toplevel _ | Terms.Contradiction _) as exn ->
        ignore (Format.flush_str_formatter ());
        Terms.pr_exception Format.str_formatter exn;
        assert_failure (Format.flush_str_formatter ())
    );

  "term abduction: params" >::
    (fun () ->
       skip_if !debug "debug";
      Terms.reset_state ();
      Infer.reset_state ();
      try
        let lhs0, rhs0 =
          [], p_formula "tA = ((Ty tB, Ty tC) → Bool)" in
        let lhs1 = [] and rhs1 =
          p_formula "tD = ((Ty Int, Ty Int) → Bool)" in
        let lhs0, rhs0 = br_simple lhs0 rhs0 in
        let lhs1, rhs1 = br_simple lhs1 rhs1 in
        let vA = VNam (Type_sort, "tA") in
        let bvs = VarSet.singleton vA in
        let ans =
          let flags = ref empty_solver_flags in
          try let _, _, _, ans_typ, _ =
                Term.abd_typ (SearchWiring.settings_of_globals ()) q ~bvs ~dissociate:false
                  ~validation:[]
                  ~neg_validate:(fun _ -> 0) ~discard:[] ~flags
                  [lhs0, rhs0; lhs1, rhs1] in
              pr_to_str pr_formula (to_formula ans_typ)
          with NoAnswer _ | Suspect _ -> "none" in
        assert_equal ~printer:(fun x -> x)
          "tD = ((Ty Int, Ty Int) → Bool) ∧
tA = ((Ty tB, Ty tC) → Bool)" ans
      with (Defs.Report_toplevel _ | Terms.Contradiction _) as exn ->
        ignore (Format.flush_str_formatter ());
        Terms.pr_exception Format.str_formatter exn;
        assert_failure (Format.flush_str_formatter ())
    );

  "order abduction across local equalities and negative guard exclusion" >:: (fun () ->
    Terms.reset_state ();
    Infer.reset_state ();
    let poset = match OrderDefs.build_poset [
        ["Public"; "Internal"; "Secret"]; ["Internal"; "Audit"]] with
      | Ok p -> p | Error m -> assert_failure m in
    OrderDefs.with_order poset @@ fun () ->
    let o = VNam (Order_sort, "o") and p = VNam (Order_sort, "p")
    and o1 = VNam (Order_sort, "o1") and p1 = VNam (Order_sort, "p1") in
    let lc = Defs.dummy_loc in
    let q_ord = {
      cmp_v = (fun a b ->
          if a = b then Same_quant
          else if (a = o || a = p) && (b = o1 || b = p1) then Left_of
          else if (b = o || b = p) && (a = o1 || a = p1) then Right_of
          else Same_quant);
      uni_v = (fun x -> x = o || x = p);
      same_as = (fun _ _ -> ()); checkpoint = (fun () () -> ());
      upward_of = (fun _ _ -> true);
      b_renaming = (fun _ -> VarMap.empty);
    } in
    let br_concl = [
      A (Order_atom (OrderDefs.Leq (OrderDefs.OVar o1, OrderDefs.OVar p1, lc)));
      Eqty (TVar o1, TVar o, lc);
      Eqty (TVar p1, TVar p, lc);
    ] in
    let (_, _, (_, ans)), _ =
      host_abd_exn q_ord ~bvs:(VarSet.of_list [o; p]) ~xbvs:[] ~upward_of:(fun _ _ -> true)
        ~nonparam_vars:VarSet.empty ~iter_no:2
        [(true, [], [], br_concl)] [] in
    let sep = sep_formulas ans in
    assert_bool "abduced o <= p"
      (List.exists (OrderDefs.eq_atom (OrderDefs.Leq (OrderDefs.OVar o, OrderDefs.OVar p, lc)))
         sep.cnj_ord);
    (* Negative guard exclusion on incomparable Secret and Audit. *)
    let (_, _, (_, neg_ans)), _ =
      host_abd_exn q_ord ~bvs:(VarSet.singleton o) ~xbvs:[] ~upward_of:(fun _ _ -> true)
        ~nonparam_vars:VarSet.empty ~iter_no:2
        [(true, [], [Eqty (TVar o, Alien (Order_term (OrderDefs.Const "Public")), lc)], []);
         (true, [], [Eqty (TVar o, Alien (Order_term (OrderDefs.Const "Internal")), lc)], [])]
        [([Eqty (TVar o, Alien (Order_term (OrderDefs.Const "Secret")), lc)], lc);
         ([Eqty (TVar o, Alien (Order_term (OrderDefs.Const "Audit")), lc)], lc)] in
    let sep_neg = sep_formulas neg_ans in
    let st = OrderLogic.satisfiable_exn poset sep_neg.cnj_ord in
    assert_bool "excludes Secret"
      (not (Aux.is_right (OrderLogic.satisfiable poset ~state:st
                        [OrderDefs.Eq (OrderDefs.OVar o, OrderDefs.Const "Secret", lc)])));
    assert_bool "excludes Audit"
      (not (Aux.is_right (OrderLogic.satisfiable poset ~state:st
                        [OrderDefs.Eq (OrderDefs.OVar o, OrderDefs.Const "Audit", lc)])));
    assert_bool "admits Internal"
      (Aux.is_right (OrderLogic.satisfiable poset ~state:st
                   [OrderDefs.Eq (OrderDefs.OVar o, OrderDefs.Const "Internal", lc)])));

  "lattice abduction across local equalities and negative join exclusion" >:: (fun () ->
    Terms.reset_state ();
    Infer.reset_state ();
    let poset = match LatticeDefs.build_poset [["IO"]; ["Exn"]; ["Net"]] with
      | Ok p -> p | Error m -> assert_failure m in
    LatticeDefs.with_lattice poset @@ fun () ->
    let e = VNam (Lattice_sort, "e") and f = VNam (Lattice_sort, "f")
    and e1 = VNam (Lattice_sort, "e1") and f1 = VNam (Lattice_sort, "f1") in
    let lc = Defs.dummy_loc in
    let q_lat = {
      cmp_v = (fun a b ->
          if a = b then Same_quant
          else if (a = e || a = f) && (b = e1 || b = f1) then Left_of
          else if (b = e || b = f) && (a = e1 || a = f1) then Right_of
          else Same_quant);
      uni_v = (fun x -> x = e || x = f);
      same_as = (fun _ _ -> ()); checkpoint = (fun () () -> ());
      upward_of = (fun _ _ -> true);
      b_renaming = (fun _ -> VarMap.empty);
    } in
    let br_concl = [
      A (Lattice_atom (LatticeDefs.Leq (LatticeDefs.LVar e1, LatticeDefs.LVar f1, lc)));
      Eqty (TVar e1, TVar e, lc);
      Eqty (TVar f1, TVar f, lc);
    ] in
    let (_, _, (_, ans)), _ =
      host_abd_exn q_lat ~bvs:(VarSet.of_list [e; f]) ~xbvs:[] ~upward_of:(fun _ _ -> true)
        ~nonparam_vars:VarSet.empty ~iter_no:2
        [(true, [], [], br_concl)] [] in
    let sep = sep_formulas ans in
    assert_bool "abduced e <= f"
      (LatticeLogic.implies_atom poset (LatticeLogic.satisfiable_exn poset sep.cnj_lat)
         (LatticeDefs.Leq (LatticeDefs.LVar e, LatticeDefs.LVar f, lc)));

    (* Negative guard exclusion on Net yields e <= IO join Exn. *)
    let (_, _, (_, neg_ans)), _ =
      host_abd_exn q_lat ~bvs:(VarSet.singleton e) ~xbvs:[] ~upward_of:(fun _ _ -> true)
        ~nonparam_vars:VarSet.empty ~iter_no:2
        [(true, [], [Eqty (TVar e, Alien (Lattice_term (LatticeDefs.Const "IO")), lc)], []);
         (true, [], [Eqty (TVar e, Alien (Lattice_term (LatticeDefs.Const "Exn")), lc)], [])]
        [([Eqty (TVar e, Alien (Lattice_term (LatticeDefs.Const "Net")), lc)], lc)] in
    let sep_neg = sep_formulas neg_ans in
    let st = LatticeLogic.satisfiable_exn poset sep_neg.cnj_lat in
    assert_bool "excludes Net"
      (not (Aux.is_right (LatticeLogic.satisfiable poset ~state:st
                        [LatticeDefs.Eq (LatticeDefs.LVar e, LatticeDefs.Const "Net", lc)])));
    assert_bool "admits IO join Exn"
      (Aux.is_right (LatticeLogic.satisfiable poset ~state:st
                   [LatticeDefs.Eq (LatticeDefs.LVar e,
                      LatticeDefs.Join (LatticeDefs.Const "IO", LatticeDefs.Const "Exn"), lc)])));

]


let () =
  let executable = Filename.basename Sys.executable_name in
  let chop f =
    try Filename.chop_extension f with Invalid_argument _ -> f in
  let executable = chop (chop executable) in
  if executable = "TermAbdTest"
  then ignore (OUnit.run_test_tt ~verbose:true tests)
