(** Disjunction elimination tests for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)
open OUnit
open Defs
open Terms
open Aux

let debug = ref (* true *)false

let cmp_v v1 v2 = Same_quant
let uni_v v = v=VNam (Type_sort, "tx")
              || v=VNam (Type_sort, "ty")
let q = {cmp_v; uni_v; same_as = (fun _ _ -> ()); checkpoint = (fun () () -> ());
         upward_of = (fun _ _ -> false); b_renaming = (fun _ -> VarMap.empty)}

let test_case msg test result =
  Terms.reset_state ();
  Infer.reset_state ();
  let target = VNam (Type_sort, "ta") in
  let to_delta = hvsubst_formula (VarMap.singleton target delta) in
  let from_delta = hvsubst_formula (VarMap.singleton delta target) in
  try
    Printexc.record_backtrace true;
    let brs = Parser.cn_branches Lexer.token
      (Lexing.from_string test) in
    let res = SearchWiring.Host.disjelim
        ~settings:(SearchWiring.settings_of_globals ())
        q ~previous:[] ~initstep:false
        ~bvs:VarSet.empty ~param_bvs:VarSet.empty
        ~up_of_anchor:(fun _ -> true) ~do_num:true ~guess:true
        ~residuum:[]
        (List.map (fun (p, c) -> to_delta p, to_delta (p @ c)) brs) in
    let _, _, (vs, ans), _ = match res with
      | Ok r -> r
      | Error (exn, _) -> raise exn in
    let ans = from_delta ans in
    ignore (Format.flush_str_formatter ());
    Format.fprintf Format.str_formatter "@[<2>∃%a.@ %a@]"
      (pr_sep_list "," pr_tyvar) vs pr_formula ans;
    assert_equal ~msg ~printer:(fun x -> x)
      result
      (Format.flush_str_formatter ());
  with (Report_toplevel _ | Contradiction _) as exn ->
    ignore (Format.flush_str_formatter ());
    Terms.pr_exception Format.str_formatter exn;
    assert_failure (Format.flush_str_formatter ())

let tests = "TermDisjElim" >::: [

  "basic" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "abstract arg" " ⟹ ta = F A
| ⟹ ta = F B" "∃t1. ta = (F t1)";
       test_case "infer eq" " ⟹ ta = A ∧ tb = A
| ⟹ ta = B ∧ tb = B" "∃. ta = tb";
       test_case "abstract bigger" " ⟹ ta = G (A, C)
| ⟹ ta = G (B, C)" "∃t1. ta = (G (t1, C))";
       test_case "abstract & infer" " ⟹ ta = G (A, C) ∧ C = tb
| ⟹ ta = G (B, D) ∧ D = tb" "∃t1. ta = (G (t1, tb))";
    );

  "simplified eval" >::
    (fun () ->
       skip_if !debug "debug";
       test_case "eval" " (Term tf) = tc ∧ Int = tf ⟹ td = Int ∧ ta = (Term te → td) ∧ tc = (Term te)
| (Term tg) = tc ∧ Bool = tg ⟹ td = Bool ∧
    ta1 = (Term Int → Int) ∧ ta = (Term te → td) ∧ tc = (Term te)
| (Term ta3) = tc ∧ Int = ta3 ⟹ td = Int ∧
    ta9 = (Term Int → Int) ∧ ta6 = (Term Int → Int) ∧ ta = (Term te → td) ∧ tc = (Term te)
| (Term tc5) = tc ∧ (tc6, tc7) = tc5 ⟹ td = (tc8, tc9) ∧ td1 = td3 ∧
    td1 = (Term tc6 → tc8) ∧ td3 = (Term tc7 → tc9) ∧ ta = (Term te →
    td) ∧ tc = (Term te)"
        "∃. ta = (Term te → td)"
    );

  "order generalization over incomparable upper bounds" >::
    (fun () ->
       Terms.reset_state ();
       Infer.reset_state ();
       let poset = match OrderDefs.build_poset [
           ["Public"; "Internal"; "Secret"; "HighA"];
           ["Secret"; "HighB"];
           ["Internal"; "Audit"; "HighA"];
           ["Audit"; "HighB"]] with
         | Ok p -> p | Error m -> assert_failure m in
       OrderDefs.with_order poset @@ fun () ->
       let target = delta in
       let lc = dummy_loc in
       let br1 = [Eqty (TVar target,
                        TCons (CNam "Level", [Alien (Order_term (OrderDefs.Const "Secret"))]),
                        lc)] in
       let br2 = [Eqty (TVar target,
                        TCons (CNam "Level", [Alien (Order_term (OrderDefs.Const "Audit"))]),
                        lc)] in
       let _, _, (vs, ans), _ = match SearchWiring.Host.disjelim
           ~settings:(SearchWiring.settings_of_globals ())
           q ~previous:[] ~initstep:true
           ~bvs:VarSet.empty ~param_bvs:VarSet.empty
           ~up_of_anchor:(fun _ -> true) ~do_num:true ~guess:true ~residuum:[]
           [([], br1); ([], br2)] with
         | Ok r -> r | Error (exn, _) -> raise exn in
       let ord_var = match List.find_opt (fun v -> var_sort v = Order_sort) vs with
         | Some v -> v
         | None -> assert_failure ("expected generalized order variable in: " ^ pr_to_str pr_formula ans) in
       let sep = sep_formulas ans in
       let st = OrderLogic.satisfiable_exn (OrderDefs.current_order ()) sep.cnj_ord in
       assert_bool "Internal <= o"
         (OrderLogic.implies_cnj (OrderDefs.current_order ()) st [OrderDefs.Leq (OrderDefs.Const "Internal", OrderDefs.OVar ord_var, lc)]);
       assert_bool "o <= HighA"
         (OrderLogic.implies_cnj (OrderDefs.current_order ()) st [OrderDefs.Leq (OrderDefs.OVar ord_var, OrderDefs.Const "HighA", lc)]);
       assert_bool "o <= HighB"
         (OrderLogic.implies_cnj (OrderDefs.current_order ()) st [OrderDefs.Leq (OrderDefs.OVar ord_var, OrderDefs.Const "HighB", lc)]);

       (* Mixed order+numeric: an order-unsatisfiable branch does not weaken numeric summary. *)
       let n = VNam (Int_sort, "n") in
       let dead_br = [
         Eqty (TVar target, TCons (integertype, [Alien (Num_term (NumDefs.Cst (1, 1)))]), lc);
         A (Order_atom (OrderDefs.Leq (OrderDefs.Const "HighA", OrderDefs.Const "Public", lc)));
       ] in
       let live_br = [
         Eqty (TVar target, TCons (integertype, [Alien (Num_term (NumDefs.Cst (0, 1)))]), lc);
         A (Order_atom (OrderDefs.Leq (OrderDefs.Const "Public", OrderDefs.Const "HighA", lc)));
       ] in
       let _, _, (_, mixed_ans), _ = match SearchWiring.Host.disjelim
           ~settings:(SearchWiring.settings_of_globals ())
           q ~previous:[] ~initstep:true
           ~bvs:VarSet.empty ~param_bvs:VarSet.empty
           ~up_of_anchor:(fun _ -> true) ~do_num:true ~guess:true ~residuum:[]
           [([], dead_br); ([], live_br)] with
         | Ok r -> r | Error (exn, _) -> raise exn in
       let expected_zero =
         Eqty (TVar target, TCons (integertype, [Alien (Num_term (NumDefs.Cst (0, 1)))]), lc) in
       let sep_m = sep_formulas mixed_ans in
       ignore n;
       assert_bool ("expected exact Integer 0, got: " ^ pr_to_str pr_formula mixed_ans)
         (List.exists (fun a -> eq_atom a expected_zero) mixed_ans
          || (match VarMap.find_opt target sep_m.cnj_typ with
              | Some (TCons (c, [Alien (Num_term (NumDefs.Cst (0, 1)))]), _) when c = integertype -> true
              | Some (TCons (c, [TVar nv]), _) when c = integertype ->
                NumLogic.implies_cnj (NumLogic.satisfiable_exn sep_m.cnj_num)
                  [NumDefs.Eq (NumDefs.Lin (1, 1, nv), NumDefs.Cst (0, 1), lc)]
              | _ -> false)));

  "lattice join/meet generalization and all-dead 3-sort joint liveness" >::
    (fun () ->
       Terms.reset_state ();
       Infer.reset_state ();
       let poset = match LatticeDefs.build_poset [["Read"]; ["Write"]; ["Admin"]] with
         | Ok p -> p | Error m -> assert_failure m in
       LatticeDefs.with_lattice poset @@ fun () ->
       let target = delta in
       let lc = dummy_loc in
       let br1 = [Eqty (TVar target,
                        TCons (CNam "Cap", [Alien (Lattice_term (LatticeDefs.Const "Read"))]),
                        lc)] in
       let br2 = [Eqty (TVar target,
                        TCons (CNam "Cap", [Alien (Lattice_term (LatticeDefs.Const "Write"))]),
                        lc)] in
       let _, _, (vs, ans), _ = match SearchWiring.Host.disjelim
           ~settings:(SearchWiring.settings_of_globals ())
           q ~previous:[] ~initstep:true
           ~bvs:VarSet.empty ~param_bvs:VarSet.empty
           ~up_of_anchor:(fun _ -> true) ~do_num:true ~guess:true ~residuum:[]
           [([], br1); ([], br2)] with
         | Ok r -> r | Error (exn, _) -> raise exn in
       let lat_var = match List.find_opt (fun v -> var_sort v = Lattice_sort) vs with
         | Some v -> v
         | None -> assert_failure ("expected generalized lattice variable in: " ^ pr_to_str pr_formula ans) in
       let sep = sep_formulas ans in
       let st = LatticeLogic.satisfiable_exn (LatticeDefs.current_lattice ()) sep.cnj_lat in
       assert_bool "e <= Read join Write"
         (LatticeLogic.implies_cnj (LatticeDefs.current_lattice ()) st [LatticeDefs.Leq (LatticeDefs.LVar lat_var,
             LatticeDefs.Join (LatticeDefs.Const "Read", LatticeDefs.Const "Write"), lc)]);
       assert_bool "Read meet Write <= e"
         (LatticeLogic.implies_cnj (LatticeDefs.current_lattice ()) st [LatticeDefs.Leq (
             LatticeDefs.Meet (LatticeDefs.Const "Read", LatticeDefs.Const "Write"),
             LatticeDefs.LVar lat_var, lc)]);

       (* All-dead joint liveness: branch 1 is numerically impossible,
          branch 2 is lattice-impossible -> live_triples is empty, so
          TermDisjElim returns empty alien summaries instead of restoring dead branches. *)
       let dead_num_br = [
         Eqty (TVar target, TCons (CNam "Cap", [Alien (Lattice_term (LatticeDefs.Const "Read"))]), lc);
         A (Num_atom (NumDefs.Leq (NumDefs.Cst (1, 1), NumDefs.Cst (0, 1), lc)));
       ] in
       let dead_lat_br = [
         Eqty (TVar target, TCons (CNam "Cap", [Alien (Lattice_term (LatticeDefs.Const "Write"))]), lc);
         A (Lattice_atom (LatticeDefs.Leq (LatticeDefs.Const "Admin", LatticeDefs.Const "Read", lc)));
       ] in
       let _, _, (_, dead_ans), dsj_brs = match SearchWiring.Host.disjelim
           ~settings:(SearchWiring.settings_of_globals ())
           q ~previous:[] ~initstep:true
           ~bvs:VarSet.empty ~param_bvs:VarSet.empty
           ~up_of_anchor:(fun _ -> true) ~do_num:true ~guess:true ~residuum:[]
           [([], dead_num_br); ([], dead_lat_br)] with
         | Ok r -> r | Error (exn, _) -> raise exn in
       let sep_dead = sep_formulas dead_ans in
       assert_equal [] sep_dead.cnj_num;
       assert_equal [] sep_dead.cnj_ord;
       assert_equal [] sep_dead.cnj_lat;
       assert_equal [] dsj_brs);

  "an open arm keeps the indices in scope only on request (#1243)" >:: (fun () ->
      Terms.reset_state ();
      Infer.reset_state ();
      let lc = dummy_loc in
      let open_ty = VNam (Type_sort, "open")
      and inner = VNam (Int_sort, "inner") in
      let q = { q with uni_v = (fun v -> v = inner) } in
      let integer t = TCons (integertype, [t]) in
      let run ?keep_indices index =
        match SearchWiring.Host.disjelim
            ~settings:(SearchWiring.settings_of_globals ())
            q ~previous:[] ~initstep:false
            ~bvs:VarSet.empty ~param_bvs:VarSet.empty
            ~up_of_anchor:(fun v -> v <> inner) ~do_num:true ~guess:true
            ?keep_indices ~residuum:[]
            [[], [Eqty (tdelta, TVar open_ty, lc)];
             [], [Eqty (tdelta, integer index, lc)]] with
        | Error (exn, _) -> raise exn
        | Ok (dissociated, abd, _, _) ->
          dissociated, List.find_map (function
              | Eqty (TVar v, TCons (_, [t]), _) when v = open_ty -> Some t
              | _ -> None) abd in
      let three = num (NumDefs.Cst (3, 1)) in
      let fresh = function
        | Some (TVar v) -> v <> inner
        | Some (Alien (Num_term (NumDefs.Lin (1, 1, v)))) -> v <> inner
        | _ -> false in
      let dissociated, index = run three in
      assert_bool "a constant is dissociated" (dissociated && fresh index);
      let dissociated, index = run ~keep_indices:true three in
      assert_bool "a constant is kept" (not dissociated && index = Some three);
      let dissociated, index = run ~keep_indices:true (TVar inner) in
      assert_bool "a variable out of scope is not" (not dissociated && fresh index));

  "an open arm takes an index in scope of another arm on request (#1355)" >:: (fun () ->
      Terms.reset_state ();
      Infer.reset_state ();
      let lc = dummy_loc in
      let open_ty = VNam (Type_sort, "open")
      and inner = VNam (Int_sort, "inner")
      and outer = VNam (Int_sort, "outer") in
      let q = { q with uni_v = (fun v -> v = inner) } in
      let arm t = [], [Eqty (tdelta, t, lc)] in
      let integer v = TCons (integertype, [TVar v]) in
      let run ~keep_indices =
        match SearchWiring.Host.disjelim
            ~settings:(SearchWiring.settings_of_globals ())
            q ~previous:[] ~initstep:false
            ~bvs:VarSet.empty ~param_bvs:VarSet.empty
            ~up_of_anchor:(fun v -> v <> inner) ~do_num:true ~guess:true
            ~keep_indices ~residuum:[]
            [arm (integer inner); arm (TVar open_ty); arm (integer outer)] with
        | Error (exn, _) -> raise exn
        | Ok (dissociated, abd, _, _) ->
          dissociated, List.exists (function
              | Eqty (TVar v, t, _) -> v = open_ty && t = integer outer
              | _ -> false) abd in
      let printer (dissociated, taken) =
        Printf.sprintf "dissociated %b, taken %b" dissociated taken in
      assert_equal ~printer (true, false) (run ~keep_indices:false);
      assert_equal ~printer (false, true) (run ~keep_indices:true));

]
