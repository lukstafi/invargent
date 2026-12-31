(** Tests for the order sort ({!Invargent_search.OrderSort})
    and the shared joint loop ({!Invargent_search.JointAbd}) (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open OUnit
open Defs
open OrderDefs
open Invargent_search

module N = OrderSort.Make (struct let poset = OrderDefs.current_order end)

let loc = dummy_loc
let v name = VNam (Order_sort, name)
let ov name = OVar (v name)
let c name = Const name
let leq a b = Leq (a, b, loc)
let eq a b = Eq (a, b, loc)

let at k = { dummy_loc with
             beg_pos = { Lexing.dummy_pos with pos_cnum = k };
             end_pos = { Lexing.dummy_pos with pos_cnum = k + 1 } }

let poset_exn chains =
  match build_poset chains with
  | Ok p -> p
  | Error msg -> assert_failure ("build_poset failed: " ^ msg)

let make_q ?(upward_of = fun _ _ -> false) ~cmp_v ~uni_v () =
  { cmp_v; uni_v; same_as = (fun _ _ -> ()); checkpoint = (fun () () -> ()); upward_of;
    b_renaming = (fun _ -> VarMap.empty) }

let pr_formula f = Format.asprintf "%a" OrderDefs.pr_formula f
let pr_loc lc = Printf.sprintf "%d..%d" lc.beg_pos.pos_cnum lc.end_pos.pos_cnum

let describe_exn = function
  | Terms.Contradiction (s, m, _, lc) -> Printf.sprintf "Contradiction(%s, %s, %s)" (sort_str s) m (pr_loc lc)
  | Terms.NoAnswer (s, m, _, lc) -> Printf.sprintf "NoAnswer(%s, %s, %s)" (sort_str s) m (pr_loc lc)
  | Terms.Suspect (_, lc) -> Printf.sprintf "Suspect(%s)" (pr_loc lc)
  | exn -> raise exn

let pr_flags (f : solver_flags) =
  Printf.sprintf "{order_timeout=%b; order_fail=%b}" f.order_timeout f.order_fail

let posets = lazy [
  "relay", poset_exn [["A"; "C"]; ["A"; "D"]; ["B"; "C"]; ["B"; "D"]];
  "wide", poset_exn [["A"; "C"]; ["A"; "D"]; ["B"; "C"]; ["B"; "E"]; ["F"; "D"]; ["F"; "E"]];
  "diamond", poset_exn [["Lo"; "A"; "Hi"]; ["Lo"; "B"; "Hi"]];
  "chain", poset_exn [["Low"; "Mid"; "High"]];
  "two chains", poset_exn [["X"; "Y"]; ["Z"]];
]

let vars = [v "o1"; v "o2"; v "o3"; v "o4"]

let pick rng l = List.nth l (Random.State.int rng (List.length l))

let gen_atom rng terms k =
  let u = pick rng terms and w = pick rng terms in
  if Random.State.int rng 5 = 0 then Eq (u, w, at k) else Leq (u, w, at k)

let gen_formula rng terms ~counter ~max_len =
  List.init (Random.State.int rng (max_len + 1)) (fun _ ->
      incr counter; gen_atom rng terms (10 * !counter))

(* Brute-force finite-domain oracle. *)
let brute_force_sat poset cnj =
  let vs = VarSet.elements (fvs_formula cnj) in
  let n = poset_size poset in
  let eval env = function
    | Bot -> 0
    | Top -> n - 1
    | Const s -> Option.get (poset_const_id poset s)
    | OVar x -> List.assoc x env in
  let check env = List.for_all (function
      | Leq (a, b, _) -> poset_leq_id poset (eval env a) (eval env b)
      | Eq (a, b, _) -> eval env a = eval env b) cnj in
  let rec assign env = function
    | [] -> check env
    | x :: rest -> List.exists (fun i -> assign ((x, i) :: env) rest) (List.init n Fun.id) in
  assign [] vs

let call ?(dissociate = false) ?(upward_of = fun _ _ -> false) bvs : Sort.abd_call = {
  bvs; rigid_params = VarSet.empty; under_contract = false; xbvs = []; orig_ren = Hashtbl.create 1; b_of_v = Fun.id; upward_of;
  nonparam_vars = VarSet.empty; allow_fractional = (fun _ -> false); round = 2;
  trace_site = "test"; recover_caller = false; dissociate; neg_before_abd = true; settle_types = Fun.id;
  any_negatives = false;
}

(* The #385 shape: [foreign ≤ bridge] and [bridge ≤ owned] derive
   [foreign ≤ owned], whose two universals tie, while the existential bridge
   lies to the right of both. *)
let tie_q tie ~owned ~foreign ~bridge =
  make_q ~uni_v:(fun x -> x = owned || x = foreign)
    ~cmp_v:(fun a b ->
        if a = b then Same_quant
        else if a = bridge then Right_of
        else if b = bridge then Left_of
        else tie) ()

(* Both name orders: the owned variable sorts first, then last. *)
let name_orders = ["owned first", ("a", "b"); "owned last", ("b", "a")]

let tie_case tie f =
  List.iter (fun (order, (owned, foreign)) ->
      let owned = v owned and foreign = v foreign and bridge = v "z" in
      let q = tie_q tie ~owned ~foreign ~bridge in
      let lower = Leq (OVar foreign, OVar bridge, at 10)
      and upper = Leq (OVar bridge, OVar owned, at 20) in
      f ~order ~q ~owned ~foreign ~lower ~upper)
    name_orders

let ties = ["Same_quant", Same_quant; "Same_params", Same_params]

type script = {
  id : int;
  on_empty : int list;
  on_nonempty : int list;
  timeout_on_empty : bool;
  timeout_on_nonempty : bool;
  probe_exn : exn option;
}

let script ?(timeout_on_empty = false) ?(timeout_on_nonempty = false)
    ?probe_exn id on_empty on_nonempty =
  { id; on_empty; on_nonempty; timeout_on_empty; timeout_on_nonempty; probe_exn }

(* One branch attempt. [seen] records the branches tried on a non-empty
   accumulator, so a probe can be told apart from a first attempt. *)
let scripted ~seen ~discard acc br =
  if acc <> [] then Hashtbl.replace seen br.id ();
  if acc = [] && discard = [] && Hashtbl.mem seen br.id then
    Option.iter raise br.probe_exn;
  if (acc = [] && br.timeout_on_empty) || (acc <> [] && br.timeout_on_nonempty) then
    `Timeout
  else
    let cands = if acc = [] then br.on_empty else br.on_nonempty in
    match List.find_opt (fun a -> not (List.exists (List.mem a) discard)) cands with
    | None -> `None
    | Some a -> `Some (a :: acc)

let new_joint ~limit brs =
  let seen = Hashtbl.create 4 in
  let timeout = ref false and fail = ref false and stops = ref [] in
  let note = function
    | JointAbd.Timeout -> timeout := true
    | Timeout_cleared -> timeout := false
    | Failed -> fail := true in
  let res =
    try
      Ok (JointAbd.run ~sort:Order_sort ~limit ~observe:(fun s -> stops := s :: !stops) ~note
            ~taut:(fun acc -> acc = []) ~cut:Fun.id
            ~attempt:(fun ~discard ~validation acc br ->
                match scripted ~seen ~discard acc br with
                | `Timeout -> JointAbd.Out_of_budget
                | `None -> JointAbd.Unsolved
                | `Some acc -> JointAbd.Solved (acc, validation))
            ~refuse:(fun _ -> Exit) ~discard:[] ~validation:() [] brs)
    with Exit -> Error "refused" in
  (res, !fail, !timeout), !stops

let pr_joint (res, fail, timeout) =
  Printf.sprintf "%s fail=%b timeout=%b"
    (match res with
     | Ok ans -> "[" ^ String.concat ";" (List.map string_of_int ans) ^ "]"
     | Error e -> e) fail timeout

let pr_probe = function
  | JointAbd.Resolved -> "resolved" | Inconclusive -> "inconclusive" | Not_run -> "not run"

let tests = "OrderSort" >::: [

  "order sort SAT matches brute-force oracle on generated inputs" >:: (fun () ->
      let rng = Random.State.make [| 349; 2026; 1210 |] in
      List.iter (fun (name, poset) ->
          OrderDefs.with_order poset (fun () ->
              let consts = List.init (poset_size poset) (poset_term_of_id poset) in
              let terms = List.map (fun x -> OVar x) vars @ consts in
              let counter = ref 0 in
              for _ = 1 to 40 do
                let cnj = gen_formula rng terms ~counter ~max_len:6 in
                let ctx what = Printf.sprintf "%s on %s: %s" what name (pr_formula cnj) in
                let expected = brute_force_sat poset cnj in
                assert_equal ~msg:(ctx "satisfiable vs brute force") expected
                  (Aux.is_right (N.satisfiable cnj));
                assert_equal ~msg:(ctx "forced search vs brute force") expected
                  (N.has_finite_model ~force_search:true poset cnj)
              done))
        (Lazy.force posets));

  "order sort handles relay gap, diamond closure, #318 backtracking, and widening" >:: (fun () ->
      let relay = poset_exn [["A"; "C"]; ["A"; "D"]; ["B"; "C"]; ["B"; "D"]] in
      let shared = poset_exn [["A"; "M"; "C"]; ["A"; "M"; "D"]; ["B"; "M"; "C"]; ["B"; "M"; "D"]] in
      let gap = [leq (c "A") (ov "o"); leq (c "B") (ov "o");
                 leq (ov "o") (c "C"); leq (ov "o") (c "D")] in
      OrderDefs.with_order relay (fun () ->
          assert_bool "relay gap refused" (not (Aux.is_right (N.satisfiable gap))));
      OrderDefs.with_order shared (fun () ->
          assert_bool "shared twin accepted" (Aux.is_right (N.satisfiable gap)));
      let diamond = poset_exn [["Lo"; "A"; "Hi"]; ["Lo"; "B"; "Hi"]] in
      OrderDefs.with_order diamond (fun () ->
          let prem = [leq (c "Lo") (ov "o"); leq (ov "o") (c "A"); leq (ov "o") (c "B")] in
          match N.satisfiable prem with
          | Aux.Left _ -> assert_failure "diamond premise is satisfiable"
          | Aux.Right st ->
            assert_bool "closure implies Lo <= o" (N.implies_cnj st [leq (c "Lo") (ov "o")]);
            assert_bool "closure declines o <= Lo" (not (N.implies_cnj st [leq (ov "o") (c "Lo")])));
      (* The two-branch backtracking case of #318, and the case that has
         only quantifier-violating answers. *)
      let chain = poset_exn [["Low"; "Mid"; "High"]] in
      OrderDefs.with_order chain (fun () ->
          let o_pkg = v "o1" and o_call = v "o2" in
          let q = make_q ~uni_v:(fun x -> x = o_pkg) ~upward_of:(fun _ _ -> true)
              ~cmp_v:(fun a b -> if a = b then Same_quant
                       else if a = o_pkg then Left_of else Right_of) () in
          let prem = [leq (c "Low") (OVar o_pkg); leq (OVar o_pkg) (c "High")] in
          let brs_ok =
            [(true, [], prem, [leq (OVar o_pkg) (OVar o_call)]);
             (true, [], prem, [leq (OVar o_call) (OVar o_pkg)])] in
          (match N.abd ~settings:Settings.default q (call ~upward_of:q.upward_of VarSet.empty)
                   ~discard:[] ~negatives:[] brs_ok with
           | Ok ((_, ans), flags) ->
             assert_equal ~printer:pr_flags empty_solver_flags flags;
             let st = N.holds q VarSet.empty N.empty_state ans in
             assert_bool "two-branch #318 entails o_pkg = o_call"
               (N.implies_cnj st [eq (OVar o_pkg) (OVar o_call)])
           | Error (exn, _) -> assert_failure (describe_exn exn));
          let brs_bad =
            [(true, [], prem, [eq (OVar o_pkg) (OVar o_call); leq (c "High") (OVar o_call)])] in
          (match N.abd ~settings:Settings.default q (call ~upward_of:q.upward_of VarSet.empty)
                   ~discard:[] ~negatives:[] brs_bad with
           | Error (Terms.NoAnswer (Order_sort, _, _, _), _) -> ()
           | Ok _ -> assert_failure "expected refusal on quantifier-violating #318 case"
           | Error (exn, _) -> assert_failure (describe_exn exn)));
      (* Widening keeps the weaker old bound and drops the stronger one. *)
      let p = poset_exn [["Public"; "Internal"; "Secret"]] in
      OrderDefs.with_order p (fun () ->
          let o = v "o" in
          let q = make_q ~uni_v:(fun x -> x = o) ~cmp_v:(fun _ _ -> Same_quant) () in
          let old_cnj = [leq (c "Internal") (OVar o); leq (c "Secret") (OVar o)] in
          let new_cnj = [leq (c "Internal") (OVar o)] in
          let conv = N.converge q ~initstep:false old_cnj new_cnj in
          assert_equal ~printer:pr_formula [leq (c "Internal") (OVar o)] conv));

  "#385: every maximal universal decides, in either name order" >:: (fun () ->
      OrderDefs.with_order OrderDefs.empty_poset (fun () ->
          List.iter (fun (tie_name, tie) ->
              tie_case tie (fun ~order ~q ~owned ~foreign ~lower ~upper ->
                  let ctx what = Printf.sprintf "%s, %s, %s" tie_name order what in
                  let only_owned = VarSet.singleton owned
                  and both = VarSet.of_list [owned; foreign] in
                  assert_bool (ctx "candidate refused with only owned allowed")
                    (N.validate_candidate q ~bvs:only_owned [lower; upper] = None);
                  assert_bool (ctx "candidate accepted with both allowed")
                    (N.validate_candidate q ~bvs:both [lower; upper] <> None);
                  assert_bool (ctx "lower edge alone is legal")
                    (N.validate_candidate q ~bvs:only_owned [lower] <> None);
                  assert_bool (ctx "upper edge alone is legal")
                    (N.validate_candidate q ~bvs:only_owned [upper] <> None);
                  let refused f = match f () with
                    | _ -> false
                    | exception Terms.Contradiction (Order_sort, "Order quantifier violation", _, _) -> true in
                  assert_bool (ctx "holds refuses with only owned allowed")
                    (refused (fun () -> N.holds q only_owned N.empty_state [lower; upper]));
                  assert_bool (ctx "holds accepts with both allowed")
                    (not (refused (fun () -> N.holds q both N.empty_state [lower; upper])));
                  assert_bool (ctx "abductive_holds refuses with only owned allowed")
                    (refused (fun () -> N.abductive_holds q ~bvs:only_owned N.empty_state [lower; upper]));
                  let _, more = N.abductive_holds q ~bvs:both N.empty_state [lower; upper] in
                  assert_equal ~msg:(ctx "abductive_holds collects the derived edge once")
                    ~printer:pr_formula [Leq (OVar foreign, OVar owned, loc_union (at 10) (at 20))] more;
                  let st, more = N.abductive_holds q ~bvs:VarSet.empty N.empty_state [lower] in
                  assert_equal ~msg:(ctx "existential maximum is not collected") ~printer:pr_formula [] more;
                  assert_bool (ctx "and stays in the state") (N.implies_cnj st [lower])))
            ties));

  "the joint loop handles scripted backtracking, timeouts, and probes" >:: (fun () ->
      let check msg limit brs expected =
        assert_equal ~msg ~printer:pr_joint expected (fst (new_joint ~limit brs)) in
      check "individually unsolvable branch" 10
        [script 1 [1; 2; 3; 4] []; script 2 [] []]
        (Error "refused", false, false);
      check "both solvable past the limit" 10
        [script 1 [1] []; script 2 [2] []]
        (Error "refused", false, false);
      check "tautology stop at limit 0" 0
        [script 1 [] []]
        (Error "refused", false, false);
      check "timeout on a non-empty accumulator, discard, clean probe" 10
        [script 1 [1] []; script ~timeout_on_nonempty:true 2 [] []]
        (Error "refused", false, false);
      check "probe out of budget" 1
        [script 1 [1; 2; 3; 4] []; script ~timeout_on_empty:true 2 [] []]
        (Error "refused", true, true);
      let probe_raises probe_exn =
        [script 1 [1; 2; 3; 4] []; script ~probe_exn 2 [] []] in
      check "probe runs into a limit" 1
        (probe_raises (NumDefs.Projection_limit NumDefs.Rows))
        (Error "refused", true, false);
      assert_raises ~msg:"any other exception escapes the probe (#1293)"
        (Failure "probe failure") (fun () ->
            new_joint ~limit:1 (probe_raises (Failure "probe failure")));
      check "solved directly" 10
        [script 1 [1] [1]; script 2 [2] [2]]
        (Ok [2; 1], false, false);
      (* Branch 1 runs out of budget on the empty accumulator; branch 2 seeds
         the accumulator, and the revisit then solves branch 1. The answer
         keeps the timeout evidence, and the loop reports no stop. *)
      let retried, stops = new_joint ~limit:10
          [script ~timeout_on_empty:true 1 [] [1]; script 2 [2] []] in
      assert_equal ~msg:"retry after a timeout" ~printer:pr_joint (Ok [1; 2], false, true) retried;
      assert_equal ~msg:"no stop after a successful retry" 0 (List.length stops));

  "the joint loop reports its stop" >:: (fun () ->
      let stop brs = match snd (new_joint ~limit:1 brs) with
        | [s] -> s
        | l -> assert_failure (Printf.sprintf "expected one stop, got %d" (List.length l)) in
      let s = stop [script 1 [1; 2; 3; 4] []; script 2 [] []] in
      assert_equal ~msg:"fail count" 2 s.fails;
      assert_equal ~msg:"limit" 1 s.limit;
      assert_equal ~msg:"clean probe" ~printer:pr_probe JointAbd.Resolved s.probe;
      let s = stop [script 1 [1; 2; 3; 4] []; script ~timeout_on_empty:true 2 [] []] in
      assert_equal ~msg:"probe out of budget" ~printer:pr_probe JointAbd.Inconclusive s.probe;
      let s = stop [script 1 [] []] in
      assert_equal ~msg:"tautology stop without cut runs no probe" ~printer:pr_probe JointAbd.Not_run s.probe;
      assert_equal ~msg:"no stop on success" 0
        (List.length (snd (new_joint ~limit:1 [script 1 [1] [1]]))));

  "order flags do not leak between calls" >:: (fun () ->
      OrderDefs.with_order (poset_exn [["Low"; "Mid"; "High"]]) (fun () ->
          let o = v "o1" and p = v "o2" in
          let q = make_q ~uni_v:(fun _ -> false) ~upward_of:(fun _ _ -> true)
              ~cmp_v:(fun a b -> if a = b then Same_quant else if a = o then Left_of else Right_of) () in
          let settings = { Settings.default with order_abd_steps = 1; order_abd_fails = 0 } in
          let abd brs = N.abd ~settings q (call ~upward_of:q.upward_of (VarSet.of_list [o; p]))
              ~discard:[] ~negatives:[] brs in
          let failing = [(true, [], [], [leq (c "High") (OVar o); leq (OVar o) (c "Low")])] in
          (match abd failing with
           | Error (_, flags) -> assert_bool "the failing call reports a diagnostic"
                                   (flags.order_timeout || flags.order_fail)
           | Ok _ -> assert_failure "expected a refusal");
          List.iter (fun brs -> match abd brs with
              | Ok (_, flags) ->
                assert_equal ~printer:pr_flags Defs.empty_solver_flags flags
              | Error (exn, _) -> assert_failure (describe_exn exn))
            [[(true, [], [], [])];
             [(true, [], [], [leq (OVar o) (OVar p)])]]));

  "the installed order sort respects Settings budgets rather than globals" >:: (fun () ->
      OrderDefs.with_order (poset_exn [["Low"; "Mid"; "High"]]) (fun () ->
          let o = v "o1" and p = v "o2" in
          let q = make_q ~uni_v:(fun _ -> false) ~upward_of:(fun _ _ -> true)
              ~cmp_v:(fun a b -> if a = b then Same_quant else if a = o then Left_of else Right_of) () in
          let prem = N.formula_of_sort [leq (OVar o) (c "Mid")]
          and concl = N.formula_of_sort [leq (OVar o) (OVar p)] in
          let solves settings =
            match List.find_opt (fun (Sort.Sort (module S)) -> S.sort = Order_sort)
                    SearchWiring.native_sorts with
            | None -> assert_failure "no order sort installed"
            | Some (Sort.Sort (module S)) ->
              Result.is_ok
                (S.abd ~settings q (call ~upward_of:q.upward_of (VarSet.of_list [o; p]))
                   ~discard:[] ~negatives:[]
                   [(true, [], S.sort_formula prem, S.sort_formula concl)]) in
          let saved_steps = !SearchConfig.order_abd_timeout
          and saved_fails = !SearchConfig.order_abd_fail in
          Fun.protect ~finally:(fun () ->
              SearchConfig.order_abd_timeout := saved_steps;
              SearchConfig.order_abd_fail := saved_fails) (fun () ->
              let tight = { Settings.default with order_abd_steps = 0; order_abd_fails = 0 } in
              SearchConfig.order_abd_timeout := 1000;
              SearchConfig.order_abd_fail := 10;
              assert_bool "a zero-step budget in the settings refuses" (not (solves tight));
              SearchConfig.order_abd_timeout := 0;
              SearchConfig.order_abd_fail := 0;
              assert_bool "a zero-step budget in SearchConfig does not override Settings.default"
                (solves Settings.default))));
]
