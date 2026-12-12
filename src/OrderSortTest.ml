(** Tests for the new library's order sort ({!Invargent_search.OrderSort})
    and the shared joint loop ({!Invargent_search.JointAbd}) (#349).

    The native sort is compared with the old one behind the same signature
    ({!SearchAdapters.Order_sort}) on generated and hand-written inputs, and
    the joint loop with [Joint.JointAbduction] on scripted branches. The one
    intended difference, the #385 check of every maximal universal, has its
    own tests.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open OUnit
open Defs
open OrderDefs
open Invargent_search

module N = OrderSort.Make (struct let poset = OrderDefs.current_order end)
module O = SearchAdapters.Order_sort

let loc = dummy_loc
let v name = VNam (Order_sort, name)
let ov name = OVar (v name)
let c name = Const name
let leq a b = Leq (a, b, loc)
let eq a b = Eq (a, b, loc)

(* A distinct location per generated atom, so location handling is compared
   too. *)
let at k = { dummy_loc with
             beg_pos = { Lexing.dummy_pos with pos_cnum = k };
             end_pos = { Lexing.dummy_pos with pos_cnum = k + 1 } }

let poset_exn chains =
  match build_poset chains with
  | Ok p -> p
  | Error msg -> assert_failure ("build_poset failed: " ^ msg)

let make_q ?(upward_of = fun _ _ -> false) ~cmp_v ~uni_v () =
  { cmp_v; uni_v; same_as = (fun _ _ -> ()); upward_of;
    b_renaming = (fun _ -> VarMap.empty) }

let pr_formula f = Format.asprintf "%a" OrderDefs.pr_formula f
let pr_loc lc = Printf.sprintf "%d..%d" lc.beg_pos.pos_cnum lc.end_pos.pos_cnum

(* Exceptions compared by sort, message and location. *)
let describe_exn = function
  | Terms.Contradiction (s, m, _, lc) -> Printf.sprintf "Contradiction(%s, %s, %s)" (sort_str s) m (pr_loc lc)
  | Terms.NoAnswer (s, m, _, lc) -> Printf.sprintf "NoAnswer(%s, %s, %s)" (sort_str s) m (pr_loc lc)
  | Terms.Suspect (_, lc) -> Printf.sprintf "Suspect(%s)" (pr_loc lc)
  | exn -> raise exn

let outcome f = match f () with
  | x -> Ok x
  | exception ((Terms.Contradiction _ | Terms.NoAnswer _ | Terms.Suspect _) as exn) ->
    Error (describe_exn exn)

let pr_outcome pr = function
  | Ok x -> "Ok " ^ pr x
  | Error e -> "Error " ^ e

let pr_flags (f : solver_flags) =
  Printf.sprintf "{order_timeout=%b; order_fail=%b}" f.order_timeout f.order_fail

let pr_bindings bindings =
  String.concat "; " (List.map (fun (x, (t, lc)) ->
      Format.asprintf "%s:=%a@%s" (var_str x) Terms.pr_ty t (pr_loc lc))
      bindings)

let posets = lazy [
  "relay", poset_exn [["A"; "C"]; ["A"; "D"]; ["B"; "C"]; ["B"; "D"]];
  "wide", poset_exn [["A"; "C"]; ["A"; "D"]; ["B"; "C"]; ["B"; "E"]; ["F"; "D"]; ["F"; "E"]];
  "diamond", poset_exn [["Lo"; "A"; "Hi"]; ["Lo"; "B"; "Hi"]];
  "chain", poset_exn [["Low"; "Mid"; "High"]];
  "two chains", poset_exn [["X"; "Y"]; ["Z"]];
]

let vars = [v "o1"; v "o2"; v "o3"; v "o4"]

(* Quantifier prefix without ties: o1 < o2 < o3 < o4. *)
let rank x =
  let rec go i = function [] -> 99 | y :: ys -> if x = y then i else go (i + 1) ys in
  go 0 vars
let strict_cmp a b =
  let ra = rank a and rb = rank b in
  if ra < rb then Left_of else if ra > rb then Right_of
  else if a = b then Same_quant
  else Same_quant

let pick rng l = List.nth l (Random.State.int rng (List.length l))
let subset rng l = List.filter (fun _ -> Random.State.bool rng) l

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

let with_old_budgets ~steps ~fails f =
  let saved_steps = !OrderS.abd_timeout_count and saved_fails = !OrderS.abd_fail_timeout_count in
  OrderS.abd_timeout_count := steps;
  OrderS.abd_fail_timeout_count := fails;
  Fun.protect f ~finally:(fun () ->
      OrderS.abd_timeout_count := saved_steps;
      OrderS.abd_fail_timeout_count := saved_fails)

let call ?(dissociate = false) ?(upward_of = fun _ _ -> false) bvs : Sort.abd_call = {
  bvs; rigid_params = VarSet.empty; xbvs = []; orig_ren = Hashtbl.create 1; b_of_v = Fun.id; upward_of;
  nonparam_vars = VarSet.empty; allow_fractional = (fun _ -> false); round = 2;
  trace_site = "test"; recover_caller = false; dissociate; neg_before_abd = true;
  any_negatives = false;
}

let agree ~msg ~printer native old =
  assert_equal ~msg ~printer old native

(* Every operation of the two implementations on one generated input. *)
let compare_operations rng poset_name poset =
  let consts = List.init (poset_size poset) (poset_term_of_id poset) in
  let terms = List.map (fun x -> OVar x) vars @ consts in
  let counter = ref 0 in
  let formula max_len = gen_formula rng terms ~counter ~max_len in
  let unis = subset rng vars in
  let q = make_q ~cmp_v:strict_cmp ~uni_v:(fun x -> List.mem x unis)
      ~upward_of:(if Random.State.bool rng then fun _ _ -> true else fun _ _ -> false) () in
  let cnj = formula 6 in
  let ctx what = Printf.sprintf "%s on %s: %s" what poset_name (pr_formula cnj) in
  (* Satisfiability, against each other and the oracle. *)
  let sat_n = N.satisfiable cnj and sat_o = O.satisfiable cnj in
  agree ~msg:(ctx "satisfiable") ~printer:string_of_bool
    (Aux.is_right sat_n) (Aux.is_right sat_o);
  assert_equal ~msg:(ctx "satisfiable vs brute force") (brute_force_sat poset cnj)
    (Aux.is_right sat_n);
  assert_equal ~msg:(ctx "forced search vs brute force") (brute_force_sat poset cnj)
    (N.has_finite_model ~force_search:true poset cnj);
  (match sat_n, sat_o with
   | Aux.Right st_n, Aux.Right st_o ->
     List.iter (fun a ->
         agree ~msg:(ctx ("implies_cnj " ^ pr_formula [a])) ~printer:string_of_bool
           (N.implies_cnj st_n [a]) (O.implies_cnj st_o [a]))
       (formula 4)
   | Aux.Left e_n, Aux.Left e_o ->
     agree ~msg:(ctx "satisfiable failure") ~printer:Fun.id (describe_exn e_n) (describe_exn e_o)
   | _ -> ());
  (* Quantifier-scoped checks, in one step and in two. *)
  let half1, half2 = List.partition (fun _ -> Random.State.bool rng) cnj in
  let avs = VarSet.of_list (subset rng vars) in
  agree ~msg:(ctx "holds") ~printer:(pr_outcome (fun () -> ""))
    (outcome (fun () -> ignore (N.holds q avs (N.holds q avs N.empty_state half1) half2)))
    (outcome (fun () -> ignore (O.holds q avs (O.holds q avs O.empty_state half1) half2)));
  let bvs = VarSet.of_list (subset rng vars) in
  let ab_n () =
    let st, m1 = N.abductive_holds q ~bvs N.empty_state half1 in
    let _, m2 = N.abductive_holds q ~bvs st half2 in m1, m2 in
  let ab_o () =
    let st, m1 = O.abductive_holds q ~bvs O.empty_state half1 in
    let _, m2 = O.abductive_holds q ~bvs st half2 in m1, m2 in
  agree ~msg:(ctx "abductive_holds")
    ~printer:(pr_outcome (fun (m1, m2) -> pr_formula m1 ^ " / " ^ pr_formula m2))
    (outcome ab_n) (outcome ab_o);
  (* Substitution separation under every option combination. *)
  let pr_sep (sb, rem) = pr_bindings sb ^ " | " ^ pr_formula rem in
  let norm (sb, rem) = VarMap.bindings sb, rem in
  List.iter (fun avoid -> List.iter (fun keep_uni -> List.iter (fun no_csts ->
      List.iter (fun keep -> List.iter (fun bvs -> List.iter (fun apply ->
          agree ~msg:(ctx "separate_subst") ~printer:pr_sep
            (norm (N.separate_subst q ~avoid ~keep_uni ~no_csts ~keep ~bvs ~apply cnj))
            (norm (O.separate_subst q ~avoid ~keep_uni ~no_csts ~keep ~bvs ~apply cnj)))
          [false; true])
          [VarSet.empty; VarSet.singleton (v "o3")])
          [VarSet.empty; VarSet.singleton (v "o2")])
        [false; true]) [false; true])
    [VarSet.empty; VarSet.singleton (v "o1")];
  let keep = VarSet.of_list (subset rng vars) and sbvs = VarSet.of_list (subset rng vars) in
  agree ~msg:(ctx "solved_form") ~printer:pr_sep
    (norm (N.solved_form q ~keep ~bvs:sbvs cnj)) (norm (O.solved_form q ~keep ~bvs:sbvs cnj));
  (* Projection from a mixed formula with order-sorted [Eqty]. *)
  let mixed =
    Terms.Eqty (Terms.TVar (v "o1"), Terms.TVar (v "o2"), at 7)
    :: Terms.Eqty (Terms.TVar (VNam (Type_sort, "t")), Terms.TCons (Terms.CNam "Int", []), at 8)
    :: N.formula_of_sort cnj in
  agree ~msg:(ctx "project") ~printer:pr_formula (N.project mixed) (O.project mixed);
  agree ~msg:(ctx "sort_formula") ~printer:pr_formula (N.sort_formula mixed) (O.sort_formula mixed);
  (* Simplification, pruning and widening, with and without a guard. *)
  let guard = if Random.State.bool rng then None else Some (formula 2) in
  let localvs = if Random.State.bool rng then None else Some (VarSet.of_list (subset rng vars)) in
  let keepvs = if Random.State.bool rng then None else Some (VarSet.of_list (subset rng vars)) in
  let elimvs = VarSet.of_list (subset rng vars) in
  agree ~msg:(ctx "simplify") ~printer:(pr_outcome (fun (_, f) -> pr_formula f))
    (outcome (fun () -> N.simplify q ?keepvs ?localvs ?guard elimvs cnj))
    (outcome (fun () -> O.simplify q ?keepvs ?localvs ?guard elimvs cnj));
  let initstep = Random.State.bool rng in
  agree ~msg:(ctx "prune_redundant") ~printer:pr_formula
    (N.prune_redundant q ?localvs ?guard ~initstep cnj)
    (O.prune_redundant q ?localvs ?guard ~initstep cnj);
  let newer = formula 4 in
  agree ~msg:(ctx "converge") ~printer:pr_formula
    (N.converge q ?localvs ?guard ~initstep cnj newer)
    (O.converge q ?localvs ?guard ~initstep cnj newer);
  (* Negation elimination over verification states of either side. *)
  let verif = List.filter (fun f -> brute_force_sat poset f) [formula 2; formula 2] in
  let states sat = List.filter_map (fun f ->
      match sat f with Aux.Right st -> Some st | Aux.Left _ -> None) verif in
  let guards = List.init (Random.State.int rng 3) (fun i -> formula 2, at (1000 + i)) in
  let nbvs = VarSet.of_list (subset rng vars) in
  agree ~msg:(ctx "negation_elim") ~printer:pr_formula
    (N.negation_elim q ~bvs:nbvs ~upward_of:q.upward_of
       ~verif_cns:(states (fun f -> N.satisfiable f)) guards)
    (O.negation_elim q ~bvs:nbvs ~upward_of:q.upward_of
       ~verif_cns:(states (fun f -> O.satisfiable f)) guards);
  (* Abduction, under the default budgets and under tight ones. *)
  let brs = List.init (1 + Random.State.int rng 3) (fun _ ->
      true, [], formula 3, formula 2) in
  let discard = if Random.State.int rng 3 = 0 then [formula 2] else [] in
  let negatives = if Random.State.int rng 3 = 0 then [formula 2, at 2000] else [] in
  let acall = call ~upward_of:q.upward_of (VarSet.of_list (subset rng vars)) in
  let pr_abd = pr_outcome (fun ((_, f), flags) -> pr_formula f ^ " " ^ pr_flags flags) in
  let abd_result r = match r with
    | Ok ans -> Ok ans
    | Error (exn, flags) -> Error (describe_exn exn ^ " " ^ pr_flags flags) in
  List.iter (fun (steps, fails) ->
      let settings = { Settings.default with order_abd_steps = steps; order_abd_fails = fails } in
      agree ~msg:(ctx (Printf.sprintf "abd (steps %d, fails %d)" steps fails)) ~printer:pr_abd
        (abd_result (N.abd ~settings q acall ~discard ~negatives brs))
        (with_old_budgets ~steps ~fails (fun () ->
             abd_result (O.abd ~settings q acall ~discard ~negatives brs))))
    [1000, 10; 2, 1; 1, 0];
  (* Generalization, keeping each live branch's index. *)
  let dbrs = List.init (1 + Random.State.int rng 3) (fun _ -> formula 2, formula 2) in
  let target_vs = VarSet.of_list (subset rng vars) in
  let preserve = VarSet.union target_vs (VarSet.of_list (subset rng vars)) in
  let pr_dis = pr_outcome (fun (_, _, f, regions) ->
      pr_formula f ^ " regions " ^ String.concat ", " (List.map (fun (i, r) ->
          string_of_int i ^ ":" ^ pr_formula r) regions)) in
  let dis_result r = Result.map_error (fun (exn, _) -> describe_exn exn) r in
  agree ~msg:(ctx "disjelim") ~printer:pr_dis
    (dis_result (N.disjelim q ~target_vs ~preserve ~bvs:VarSet.empty ~param_bvs:VarSet.empty
                   ~guess:false ~initstep:false dbrs))
    (dis_result (O.disjelim q ~target_vs ~preserve ~bvs:VarSet.empty ~param_bvs:VarSet.empty
                   ~guess:false ~initstep:false dbrs))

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

(* Scripted branches for comparing the joint loops, as in the [Joint] mock
   of [InvarGenTTest]. *)
type script = {
  id : int;
  on_empty : int list;
  on_nonempty : int list;
  timeout_on_empty : bool;
  timeout_on_nonempty : bool;
  raise_on_probe : bool;
}

let script ?(timeout_on_empty = false) ?(timeout_on_nonempty = false)
    ?(raise_on_probe = false) id on_empty on_nonempty =
  { id; on_empty; on_nonempty; timeout_on_empty; timeout_on_nonempty; raise_on_probe }

(* One branch attempt. [seen] records the branches tried on a non-empty
   accumulator, so a probe can be told apart from a first attempt. *)
let scripted ~seen ~discard acc br =
  if acc <> [] then Hashtbl.replace seen br.id ();
  if acc = [] && discard = [] && br.raise_on_probe && Hashtbl.mem seen br.id then
    failwith "probe failure"
  else if (acc = [] && br.timeout_on_empty) || (acc <> [] && br.timeout_on_nonempty) then
    `Timeout
  else
    let cands = if acc = [] then br.on_empty else br.on_nonempty in
    match List.find_opt (fun a -> not (List.exists (List.mem a) discard)) cands with
    | None -> `None
    | Some a -> `Some (a :: acc)

(* The old loop: answer or refusal, failure flag, timeout flag. *)
let old_joint ~limit brs =
  let seen = Hashtbl.create 4 in
  let fail_flag = ref false and fail_timeout = ref limit in
  let module P = struct
    type accu = int list
    type args = unit
    type answer = int list
    type discarded = int list
    type branch = script
    type br_state = unit
    type validation = (VarSet.t * br_state) list
    let abd_fail_timeout = fail_timeout
    let abd_fail_flag = fail_flag
    let abd_simple () ~discard ~validation ~validate:_ ~neg_validate:_ acc br =
      match scripted ~seen ~discard acc br with
      | `Timeout -> Defs.num_abd_timeout_flag := true; None
      | `None -> None
      | `Some acc -> Some (acc, validation)
    let extract_ans acc = acc
    let discard_ans acc = acc
    let concl_of_br _ = []
    let is_taut ans = ans = []
    let pr_branch ppf br = Format.fprintf ppf "br%d" br.id
    let pr_ans ppf _ = Format.fprintf ppf "ans"
  end in
  let module J = Joint.JointAbduction (P) in
  let saved = Defs.save_solver_flags () in
  Fun.protect ~finally:(fun () -> Defs.restore_solver_flags saved) (fun () ->
      Defs.clear_solver_flags ();
      let res =
        try Ok (J.abd () ~discard:[] [] ~validate:(fun _ _ -> ()) ~neg_validate:(fun _ -> 0) [] brs)
        with Terms.Suspect _ -> Error "refused" in
      res, !fail_flag, !Defs.num_abd_timeout_flag)

(* The shared loop on the same script, with the stop it reports. *)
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

  "native order sort agrees with the old one on generated inputs" >:: (fun () ->
      let rng = Random.State.make [| 349; 2026; 1210 |] in
      List.iter (fun (name, poset) ->
          OrderDefs.with_order poset (fun () ->
              for _ = 1 to 40 do compare_operations rng name poset done))
        (Lazy.force posets));

  "native order sort agrees with the old one on the old sort's test inputs" >:: (fun () ->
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
          let run brs = (fun r -> match r with
              | Ok ((_, f), flags) -> Ok (pr_formula f ^ " " ^ pr_flags flags)
              | Error (exn, flags) -> Error (describe_exn exn ^ " " ^ pr_flags flags)) in
          List.iter (fun brs ->
              agree ~msg:"#318 case" ~printer:(pr_outcome Fun.id)
                (run brs (N.abd ~settings:Settings.default q (call ~upward_of:q.upward_of VarSet.empty)
                            ~discard:[] ~negatives:[] brs))
                (run brs (O.abd ~settings:Settings.default q (call ~upward_of:q.upward_of VarSet.empty)
                            ~discard:[] ~negatives:[] brs)))
            [[(true, [], prem, [leq (OVar o_pkg) (OVar o_call)]);
              (true, [], prem, [leq (OVar o_call) (OVar o_pkg)])];
             [(true, [], prem, [eq (OVar o_pkg) (OVar o_call); leq (c "High") (OVar o_call)])]]);
      (* Widening keeps the weaker old bound and drops the stronger one. *)
      let p = poset_exn [["Public"; "Internal"; "Secret"]] in
      OrderDefs.with_order p (fun () ->
          let o = v "o" in
          let q = make_q ~uni_v:(fun x -> x = o) ~cmp_v:(fun _ _ -> Same_quant) () in
          let old_cnj = [leq (c "Internal") (OVar o); leq (c "Secret") (OVar o)] in
          let new_cnj = [leq (c "Internal") (OVar o)] in
          let conv = N.converge q ~initstep:false old_cnj new_cnj in
          agree ~msg:"converge" ~printer:pr_formula conv (O.converge q ~initstep:false old_cnj new_cnj);
          assert_equal ~printer:pr_formula [leq (c "Internal") (OVar o)] conv));

  "#385: every maximal universal decides, in either name order" >:: (fun () ->
      OrderDefs.with_order OrderDefs.empty_poset (fun () ->
          List.iter (fun (tie_name, tie) ->
              tie_case tie (fun ~order ~q ~owned ~foreign ~lower ~upper ->
                  let ctx what = Printf.sprintf "%s, %s, %s" tie_name order what in
                  let only_owned = VarSet.singleton owned
                  and both = VarSet.of_list [owned; foreign] in
                  (* Candidate validation. *)
                  assert_bool (ctx "candidate refused with only owned allowed")
                    (N.validate_candidate q ~bvs:only_owned [lower; upper] = None);
                  assert_bool (ctx "candidate accepted with both allowed")
                    (N.validate_candidate q ~bvs:both [lower; upper] <> None);
                  assert_bool (ctx "lower edge alone is legal")
                    (N.validate_candidate q ~bvs:only_owned [lower] <> None);
                  assert_bool (ctx "upper edge alone is legal")
                    (N.validate_candidate q ~bvs:only_owned [upper] <> None);
                  (* The residual. *)
                  let refused f = match f () with
                    | _ -> false
                    | exception Terms.Contradiction (Order_sort, "Order quantifier violation", _, _) -> true in
                  assert_bool (ctx "holds refuses with only owned allowed")
                    (refused (fun () -> N.holds q only_owned N.empty_state [lower; upper]));
                  assert_bool (ctx "holds accepts with both allowed")
                    (not (refused (fun () -> N.holds q both N.empty_state [lower; upper])));
                  (* Moving a constraint into the predicate. *)
                  assert_bool (ctx "abductive_holds refuses with only owned allowed")
                    (refused (fun () -> N.abductive_holds q ~bvs:only_owned N.empty_state [lower; upper]));
                  let _, more = N.abductive_holds q ~bvs:both N.empty_state [lower; upper] in
                  assert_equal ~msg:(ctx "abductive_holds collects the derived edge once")
                    ~printer:pr_formula [Leq (OVar foreign, OVar owned, loc_union (at 10) (at 20))] more;
                  (* An edge whose maximal variable is the existential bridge
                     is neither checked nor collected. *)
                  let st, more = N.abductive_holds q ~bvs:VarSet.empty N.empty_state [lower] in
                  assert_equal ~msg:(ctx "existential maximum is not collected") ~printer:pr_formula [] more;
                  assert_bool (ctx "and stays in the state") (N.implies_cnj st [lower])))
            ties;
          (* The old sort decides the Same_quant tie by name: it accepts in
             exactly one order. *)
          let old_accepts = List.map (fun (_, (owned, foreign)) ->
              let owned = v owned and foreign = v foreign and bridge = v "z" in
              let q = tie_q Same_quant ~owned ~foreign ~bridge in
              match O.abductive_holds q ~bvs:(VarSet.singleton owned) O.empty_state
                      [Leq (OVar foreign, OVar bridge, at 10); Leq (OVar bridge, OVar owned, at 20)] with
              | _ -> true
              | exception Terms.Contradiction _ -> false) name_orders in
          assert_equal ~msg:"old sort accepts in one name order only"
            ~printer:(fun l -> String.concat "," (List.map string_of_bool l))
            [true; false] old_accepts));

  "the joint loop matches the old one on scripted branches" >:: (fun () ->
      let cases = [
        "individually unsolvable branch", 10, [script 1 [1; 2; 3; 4] []; script 2 [] []];
        "both solvable past the limit", 10, [script 1 [1] []; script 2 [2] []];
        "tautology stop at limit 0", 0, [script 1 [] []];
        "timeout on a non-empty accumulator, discard, clean probe", 10,
        [script 1 [1] []; script ~timeout_on_nonempty:true 2 [] []];
        "probe out of budget", 1,
        [script 1 [1; 2; 3; 4] []; script ~timeout_on_empty:true 2 [] []];
        "probe raises", 1,
        [script 1 [1; 2; 3; 4] []; script ~raise_on_probe:true 2 [] []];
        "retry succeeds after a timeout", 10,
        [script ~timeout_on_empty:true 1 [] [1]; script 2 [2] []];
        "solved directly", 10, [script 1 [1] [1]; script 2 [2] [2]];
      ] in
      List.iter (fun (name, limit, brs) ->
          agree ~msg:name ~printer:pr_joint (fst (new_joint ~limit brs)) (old_joint ~limit brs))
        cases;
      (* Branch 1 runs out of budget on the empty accumulator; branch 2 seeds
         the accumulator, and the revisit then solves branch 1. The answer
         keeps the timeout evidence, and the loop reports no stop. *)
      let retried, stops = new_joint ~limit:10
          [script ~timeout_on_empty:true 1 [] [1]; script 2 [2] []] in
      assert_equal ~msg:"retry after a timeout" ~printer:pr_joint (Ok [1; 2], false, true) retried;
      assert_equal ~msg:"no stop after a successful retry" 0 (List.length stops);
      (* Seeded scripts cover the paths the named cases miss. *)
      let rng = Random.State.make [| 25; 349 |] in
      for i = 1 to 300 do
        let n = 1 + Random.State.int rng 4 in
        let cands () = List.init (Random.State.int rng 3) (fun _ -> 1 + Random.State.int rng 5) in
        let brs = List.init n (fun id ->
            script ~timeout_on_empty:(Random.State.int rng 6 = 0)
              ~timeout_on_nonempty:(Random.State.int rng 4 = 0)
              ~raise_on_probe:(Random.State.int rng 8 = 0) id (cands ()) (cands ())) in
        let limit = Random.State.int rng 4 in
        agree ~msg:(Printf.sprintf "script %d" i) ~printer:pr_joint
          (fst (new_joint ~limit brs)) (old_joint ~limit brs)
      done);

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

  "the installed order sort is the native one" >:: (fun () ->
      (* A solvable goal. A budget of zero candidate steps refuses it. Only
         the native sort takes its budget from the settings, so the outcome
         follows the settings exactly when the installed sort is native. *)
      OrderDefs.with_order (poset_exn [["Low"; "Mid"; "High"]]) (fun () ->
          let o = v "o1" and p = v "o2" in
          let q = make_q ~uni_v:(fun _ -> false) ~upward_of:(fun _ _ -> true)
              ~cmp_v:(fun a b -> if a = b then Same_quant else if a = o then Left_of else Right_of) () in
          let prem = N.formula_of_sort [leq (OVar o) (c "Mid")]
          and concl = N.formula_of_sort [leq (OVar o) (OVar p)] in
          let solves settings =
            match List.find_opt (fun (Sort.Sort (module S)) -> S.sort = Order_sort)
                    SearchAdapters.sorts with
            | None -> assert_failure "no order sort installed"
            | Some (Sort.Sort (module S)) ->
              Result.is_ok
                (S.abd ~settings q (call ~upward_of:q.upward_of (VarSet.of_list [o; p]))
                   ~discard:[] ~negatives:[]
                   [(true, [], S.sort_formula prem, S.sort_formula concl)]) in
          let tight = { Settings.default with order_abd_steps = 0; order_abd_fails = 0 } in
          with_old_budgets ~steps:1000 ~fails:10 (fun () ->
              assert_bool "a zero-step budget in the settings refuses" (not (solves tight)));
          with_old_budgets ~steps:0 ~fails:0 (fun () ->
              assert_bool "a zero-step budget in the old references does not"
                (solves Settings.default))));
]
