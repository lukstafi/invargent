(** Adapters plugging the existing index sort solvers and legacy numeric
    checks into {!Invargent_search} (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Defs
open Terms
open Invargent_search

(* Compile-time proof that both [NumLogic] and [NumS] implement the kept
   numeric primitives signature as they stand, with no wrapper. *)
module _ : Sort.NUM = NumLogic
module _ : Sort.NUM = NumS

(* Snapshot, clear, run [f], capture the diagnostic flags fired during [f],
   and restore the outer global flags so no ref leaks across adapter calls. *)
let with_captured_flags f =
  let saved = Defs.save_solver_flags () in
  let saved_lat_fail = !LatticeS.abd_fail_flag in
  Defs.clear_solver_flags ();
  LatticeS.abd_fail_flag := false;
  let restore () =
    Defs.restore_solver_flags saved;
    LatticeS.abd_fail_flag := saved_lat_fail in
  Fun.protect ~finally:restore (fun () ->
      try
        let res = f () in
        let fired = Defs.save_solver_flags () in
        Ok (res, fired)
      with
      | (NoAnswer _ | Contradiction _ | Suspect _) as exn ->
        let fired = Defs.save_solver_flags () in
        Error (exn, fired))

let to_int_xbvs xbvs =
  List.map (fun (p, vs) -> Problem.Pred.id p, vs) xbvs

let to_int_abd_branches brs =
  List.map (fun (is_nonrec, chi_pos, prem, concl) ->
      is_nonrec,
      List.map (fun (p, ren) -> Problem.Pred.id p, ren) chi_pos,
      prem, concl) brs

let captured_disjelim f =
  Result.map fst (with_captured_flags f)

(* The legacy finite sorts' abduction behind the shared preparation, with
   their joint loop's [Suspect] translated where it is raised. *)
let finite_abd ~name ~sort ~subformula ~satisfiable ~negation_elim ~abduct
    q (call : Sort.abd_call) ~negatives brs =
  with_captured_flags (fun () ->
      FiniteAbd.abd ~satisfiable ~subformula
        ~negation_elim:(fun ~verif_cns negs ->
            negation_elim q ~bvs:call.bvs ~upward_of:call.upward_of ~verif_cns negs)
        ~abduct:(fun ~verif_cns brs ->
            try abduct ~verif_cns brs
            with Suspect (_, lc) -> raise (NoAnswer (sort, name ^ " abduction failed", None, lc)))
        ~dissociate:call.dissociate ~negatives brs)

module Num_sort : Sort.S
  with type atom = NumDefs.atom
   and type state = NumS.state = struct
  let check_premise = false
  let sort = Num_sort
  let handles_sort = is_numeric_sort

  type atom = NumDefs.atom
  type formula = atom list
  type state = NumS.state

  let empty_state = NumS.empty_state
  let part sep = sep.cnj_num
  let sort_formula =
    Aux.map_some (function A (Num_atom a) -> Some a | _ -> None)
  let project f = NumS.sort_formula (List.filter (fun a -> handles_sort (atom_sort a)) f)
  let formula_of_sort = NumS.formula_of_sort
  let hvsubst_formula sb = List.map (NumDefs.hvsubst_atom sb)

  let satisfiable_sorted f =
    Aux.is_right (NumS.satisfiable f) &&
    NumS.satisfiable_sorted ~max_rows:!NumS.search_max_rows f

  let finite_equiv = None
  let make_cmp q_ops = Some (NumS.make_cmp q_ops)

  let satisfiable ?charge_label ?state f =
    match charge_label with
    | None -> NumS.satisfiable ?state f
    | Some label ->
      try NumS.satisfiable_charged ~charge:(NumS.traced_row_charge label) ?state f
      with NumS.Projection_limit _ -> Aux.Left Sort.Charge_limit

  let implies_cnj state f = NumS.implies_cnj state f
  let holds ?cmp_v q avs st f = NumS.holds ?cmp_v q avs st f
  let abductive_holds ?cmp_v q ~bvs st f = NumS.abductive_holds ?cmp_v q ~bvs st f

  let separate_subst q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply f =
    let sb, nsb, rem =
      NumS.separate_subst q ?no_csts ?avoid ?keep ?keep_uni ?bvs ~apply f in
    let rem =
      if apply then List.map (NumDefs.nsubst_atom nsb) rem else rem in
    sb, rem

  let solved_form q ~keep ~bvs f =
    let sb, nsb, rem = NumS.separate_subst q ~no_csts:true ~keep ~bvs ~apply:false
        (NumS.transitive_cl q f) in
    let rest_vs = NumDefs.fvs_formula rem in
    let keep_binding v vs =
      not !DisjElim.drop_csts || not (VarSet.is_empty vs) || not (VarSet.mem v rest_vs) in
    let sb = VarMap.filter (fun v (t, _) -> keep_binding v (fvs_typ t)) sb in
    let nsb = VarMap.filter (fun v t -> keep_binding v (NumDefs.fvs_term t)) nsb in
    let rem = List.map (NumDefs.nsubst_atom nsb) rem in
    sb, List.filter (fun a -> not (NumDefs.taut_atom_or_undir_opti a)) rem

  let simplify = NumS.simplify

  let prune_redundant q ?localvs ?guard ~initstep f =
    NumS.prune_redundant q ~allow_weakening:initstep ?localvs ?guard ~initstep f

  let negation_elim q ~bvs ~upward_of:_ ~verif_cns negs =
    NumS.negation_elim q ~bvs ~verif_cns negs

  let abd ~settings:_ q (call : Sort.abd_call) ~discard ~negatives brs =
    with_captured_flags (fun () ->
        Abduction.abd_num q ~bvs:call.bvs ~xbvs:(to_int_xbvs call.xbvs)
          ~orig_ren:call.orig_ren ~b_of_v:call.b_of_v ~upward_of:call.upward_of
          ~nonparam_vars:call.nonparam_vars ~iter_no:call.round ~trace_site:call.trace_site
          ~recover_caller:call.recover_caller ~allow_fractional:call.allow_fractional
          ~dissociate:call.dissociate ~neg_before_abd:call.neg_before_abd ~any_negatives:call.any_negatives
          ~discard ~negatives (to_int_abd_branches brs))

  let disjelim q ?previous ~target_vs ~preserve ~bvs ~param_bvs ~guess ~initstep
      brs =
    captured_disjelim (fun () ->
      NumS.disjelim_indexed q ?previous ~target_vs ~preserve ~bvs ~param_bvs
        ~guess ~initstep brs)

  let converge q ?recover_caps ?localvs ?guard ?suppliers ~initstep c1 c2 =
    NumS.converge q ?recover_caps ?localvs ?guard ?suppliers ~initstep c1 c2
end

module Order_sort : Sort.S
  with type atom = OrderDefs.atom
   and type state = OrderS.state = struct
  let check_premise = true
  let sort = Order_sort
  let handles_sort s = s = Order_sort

  type atom = OrderDefs.atom
  type formula = atom list
  type state = OrderS.state

  let empty_state = OrderS.empty_state
  let part sep = sep.cnj_ord
  let sort_formula =
    Aux.map_some (function A (Order_atom a) -> Some a | _ -> None)
  let project f = OrderS.sort_formula (List.filter (fun a -> handles_sort (atom_sort a)) f)
  let formula_of_sort = OrderS.formula_of_sort
  let hvsubst_formula sb = List.map (OrderDefs.hvsubst_atom sb)

  let satisfiable_sorted f = Aux.is_right (OrderS.satisfiable f)
  let finite_equiv = None
  let make_cmp _ = None

  let satisfiable ?charge_label:_ ?state f = OrderS.satisfiable ?state f
  let implies_cnj state f = OrderS.implies_cnj state f
  let holds ?cmp_v:_ = OrderS.holds
  let abductive_holds ?cmp_v:_ = OrderS.abductive_holds

  let separate_subst q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply f =
    let sb, _, rem =
      OrderS.separate_subst q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply f in
    sb, rem

  let solved_form q ~keep ~bvs f =
    let sb, subst, rem = OrderS.separate_subst q ~no_csts:true ~keep ~bvs ~apply:false f in
    let subst = VarMap.map (fun t -> t, dummy_loc) subst in
    let rem = List.map (OrderDefs.osubst_atom subst) rem in
    sb, List.filter (fun a -> not (OrderDefs.taut_atom a)) rem

  let simplify = OrderS.simplify
  let prune_redundant = OrderS.prune_redundant

  let negation_elim q ~bvs ~upward_of ~verif_cns negs =
    OrderS.negation_elim q ~bvs ~upward_of ~verif_cns negs

  let abd ~settings:_ q (call : Sort.abd_call) ~discard ~negatives brs =
    finite_abd ~name:"order" ~sort ~subformula:OrderDefs.subformula
      ~satisfiable:(fun f -> OrderS.satisfiable f) ~negation_elim
      ~abduct:(fun ~verif_cns brs ->
          OrderS.abd q ~bvs:call.bvs ~xbvs:(to_int_xbvs call.xbvs)
            ~upward_of:call.upward_of ~nonparam_vars:call.nonparam_vars ~discard ~verif_cns
            (to_int_abd_branches brs))
      q call ~negatives brs

  let disjelim q ?previous:_ ~target_vs ~preserve ~bvs:_ ~param_bvs:_ ~guess:_
      ~initstep brs =
    captured_disjelim (fun () ->
      let avs, abd_f, ans, opts =
        OrderS.disjelim q ~target_vs ~preserve ~initstep brs in
      avs, abd_f, ans,
      Aux.mapi_some (fun idx opt -> Option.map (fun f -> idx, f) opt) opts)

  let converge q ?recover_caps:_ ?localvs ?guard ?suppliers:_ ~initstep c1 c2 =
    OrderS.converge q ?localvs ?guard ~initstep c1 c2
end

module Lattice_sort : Sort.S
  with type atom = LatticeDefs.atom
   and type state = LatticeS.state = struct
  let check_premise = true
  let sort = Lattice_sort
  let handles_sort s = s = Lattice_sort

  type atom = LatticeDefs.atom
  type formula = atom list
  type state = LatticeS.state

  let empty_state = LatticeS.empty_state
  let part sep = sep.cnj_lat
  let sort_formula =
    Aux.map_some (function A (Lattice_atom a) -> Some a | _ -> None)
  let project f = LatticeS.sort_formula (List.filter (fun a -> handles_sort (atom_sort a)) f)
  let formula_of_sort = LatticeS.formula_of_sort
  let hvsubst_formula sb = List.map (LatticeDefs.hvsubst_atom sb)

  let satisfiable_sorted f = Aux.is_right (LatticeS.satisfiable f)
  let finite_equiv = Some (fun f1 f2 -> LatticeS.equiv_formula f1 f2)
  let make_cmp _ = None

  let satisfiable ?charge_label:_ ?state f = LatticeS.satisfiable ?state f
  let implies_cnj state f = LatticeS.implies_cnj state f
  let holds ?cmp_v:_ = LatticeS.holds
  let abductive_holds ?cmp_v:_ = LatticeS.abductive_holds

  let separate_subst q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply f =
    let sb, _, rem =
      LatticeS.separate_subst q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply f in
    sb, rem

  let solved_form q ~keep ~bvs f =
    let sb, subst, rem = LatticeS.separate_subst q ~no_csts:true ~keep ~bvs ~apply:false f in
    let subst = VarMap.map (fun t -> t, dummy_loc) subst in
    let rem = List.map (LatticeDefs.lsubst_atom subst) rem in
    sb, List.filter (fun a -> not (LatticeDefs.taut_atom a)) rem

  let simplify = LatticeS.simplify
  let prune_redundant = LatticeS.prune_redundant

  let negation_elim q ~bvs ~upward_of ~verif_cns negs =
    LatticeS.negation_elim q ~bvs ~upward_of ~verif_cns negs

  let abd ~settings:_ q (call : Sort.abd_call) ~discard ~negatives brs =
    finite_abd ~name:"lattice" ~sort ~subformula:LatticeDefs.subformula
      ~satisfiable:(fun f -> LatticeS.satisfiable f) ~negation_elim
      ~abduct:(fun ~verif_cns brs ->
          LatticeS.abd q ~bvs:call.bvs ~xbvs:(to_int_xbvs call.xbvs)
            ~upward_of:call.upward_of ~nonparam_vars:call.nonparam_vars ~discard ~verif_cns
            (to_int_abd_branches brs))
      q call ~negatives brs

  let disjelim q ?previous:_ ~target_vs ~preserve ~bvs:_ ~param_bvs:_ ~guess:_
      ~initstep brs =
    captured_disjelim (fun () ->
      let avs, abd_f, ans, opts =
        LatticeS.disjelim q ~target_vs ~preserve ~initstep brs in
      avs, abd_f, ans,
      Aux.mapi_some (fun idx opt -> Option.map (fun f -> idx, f) opt) opts)

  let converge q ?recover_caps:_ ?localvs ?guard ?suppliers:_ ~initstep c1 c2 =
    LatticeS.converge q ?localvs ?guard ~initstep c1 c2
end

let strategy_of_num = function
  | NumEnv.Unsplit_retry -> Strategy.unsplit_retry
  | Fixed_for_retry -> Strategy.fixed_for_retry
  | Keep_discarded_retry -> Strategy.keep_discarded_retry
  | Hidden_witness_bounds -> Strategy.hidden_witness_bounds
  | Recover_caller -> Strategy.recover_caller
  | Supplier_pass -> Strategy.supplier_pass

let trace_retry_mode = function
  | NumEnv.Direct -> Trace.Direct
  | Const_global -> Trace.Const_global
  | Const_local -> Trace.Const_local

let trace_split_mode = function
  | NumEnv.Unsplit -> Trace.Unsplit
  | Split -> Trace.Split
  | Unsplit_fallback -> Trace.Unsplit_fallback

let emit_num_event = function
  | NumEnv.Abd { iter_no; site; retry; split; kept_dead; round_int; retry_budget } ->
    Trace.num_abd ~iter_no ~site ~retry:(trace_retry_mode retry)
      ~split:(trace_split_mode split) ~kept_dead ~round_int ?retry_budget ()
  | NumEnv.Limit { check; used; limit } ->
    Trace.num_limit check used limit
  | NumEnv.Retry { kind; used; limit; exhausted } ->
    Trace.num_retry ~kind ~used ~limit ~exhausted
  | NumEnv.Neg { iter_no; site; stage; live; dead; kept; dropped } ->
    if Trace.enabled () then
      Trace.neg_num ~iter_no ~site ~stage ~live ~dead
        ~kept:(pr_to_str NumDefs.pr_formula kept)
        ~dropped:(pr_to_str NumDefs.pr_formula dropped)
  | NumEnv.Proved { iter_no; site; goals } ->
    if Trace.enabled () then
      Trace.num_proved ~iter_no ~site ~goals:(pr_to_str NumDefs.pr_formula goals)
  | NumEnv.Witness_order { source; displaced } ->
    if Trace.enabled () then
      Trace.emit ("TRACE num_abd witness-order source=[" ^ Trace.one_line source ^
                  "] displaced=[" ^ Trace.one_line displaced ^ "]")

let num_env () : NumEnv.t =
  let guard =
    Option.map (fun (b : GuardBudget.guard_hooks) : NumEnv.guard_hooks -> {
        spend_work = b.spend_work;
        separator_limit = b.separator_limit;
        separator_skip = b.separator_skip;
        projection_exhausted = b.projection_exhausted;
        push_probe = (fun s -> b.push_probe (strategy_of_num s));
        pop_probe = b.pop_probe;
      }) (GuardBudget.active_guard_hooks ()) in
  {
    knobs = {
      abd_rotations = !SearchConfig.num_abd_rotations;
      abd_prune_at = !SearchConfig.num_abd_prune_at;
      abd_timeout_count = !GuardBudget.abd_timeout_count;
      abd_candidates_count = !SearchConfig.num_abd_candidates_count;
      search_max_rows = !GuardBudget.search_max_rows;
      abd_fail_timeout_count = !SearchConfig.num_abd_fail_timeout_count;
      disjelim_rotations = !SearchConfig.disjelim_rotations;
      strong_int_pruning = !SearchConfig.strong_int_pruning;
      passing_ineq_trs = !SearchConfig.passing_ineq_trs;
      subopti_of_cst = !SearchConfig.subopti_of_cst;
      revert_csts = !SearchConfig.revert_csts;
      discard_penalty = !SearchConfig.discard_penalty;
      more_general = !SearchConfig.num_more_general;
      affine_penalty = !SearchConfig.affine_penalty;
      reward_constrn = !SearchConfig.reward_constrn;
      complexity_penalty = !SearchConfig.complexity_penalty;
      nonparam_vars_penalty = !SearchConfig.nonparam_vars_penalty;
      prefer_bound_to_local = !SearchConfig.prefer_bound_to_local;
      prefer_bound_to_outer = !SearchConfig.prefer_bound_to_outer;
      only_off_by_1 = !SearchConfig.only_off_by_1;
      concl_abd_penalty = !SearchConfig.concl_abd_penalty;
      complexity_scale = !SearchConfig.complexity_scale;
      max_opti_postcond = !SearchConfig.max_opti_postcond;
      max_subopti_postcond = !SearchConfig.max_subopti_postcond;
      drop_csts = !SearchConfig.drop_csts;
      no_num_abduction = !SearchConfig.no_num_abduction;
      force_nodeadcode = !Defs.force_nodeadcode;
    };
    fits = {
      affine = !Proposer.affine_search;
      joint = !Proposer.joint_search;
      guard = !Proposer.guard_choice;
    };
    guard;
    strategy_enabled = (fun s -> Strategy.is_enabled (strategy_of_num s));
    strategy_on = (fun s -> Strategy.on (strategy_of_num s));
    traced = Trace.enabled;
    on_event = emit_num_event;
    on_validate = None;
    quietly = {
      NumEnv.quietly = fun f -> fst (Trace.capture ~search:false ~answers:false f)
    };
  }

module Native_num_sort =
  NumSort.Make (NumLogic) (struct let env = num_env end)

(* Compile-time proof that the native numeric sort satisfies [Sort.S]. *)
module _ : Sort.S = Native_num_sort

let shadow_enabled =
  match Sys.getenv_opt "INVARGENT_NUM_SHADOW" with
  | Some "1" -> true
  | _ -> false

let shadow_counts : (string, int) Hashtbl.t = Hashtbl.create 16
let shadow_skipped : (string, int) Hashtbl.t = Hashtbl.create 4

let record_shadow_call op =
  let cur = Option.value ~default:0 (Hashtbl.find_opt shadow_counts op) in
  Hashtbl.replace shadow_counts op (cur + 1)

let record_shadow_skip op =
  let cur = Option.value ~default:0 (Hashtbl.find_opt shadow_skipped op) in
  Hashtbl.replace shadow_skipped op (cur + 1)

let () =
  if shadow_enabled then
    match Sys.getenv_opt "INVARGENT_NUM_SHADOW_LOG" with
    | Some path when path <> "" ->
      at_exit (fun () ->
          let entries =
            Hashtbl.fold (fun k v acc -> (k, v) :: acc) shadow_counts []
            |> List.sort (fun (a, _) (b, _) -> String.compare a b) in
          let skips =
            Hashtbl.fold (fun k v acc -> (k, v) :: acc) shadow_skipped []
            |> List.sort (fun (a, _) (b, _) -> String.compare a b) in
          let fmt xs =
            String.concat "," (List.map (fun (k, v) -> Printf.sprintf "%s=%d" k v) xs) in
          if entries <> [] || skips <> [] then
            let oc = open_out_gen [Open_creat; Open_append; Open_wronly] 0o644 path in
            Fun.protect ~finally:(fun () -> close_out_noerr oc) (fun () ->
                Printf.fprintf oc "compared:%s skipped:%s\n" (fmt entries) (fmt skips)))
    | _ -> ()

let strip_trace_time line =
  (* Strip trailing " t=0.123s" elapsed-time suffix added by Trace. *)
  let len = String.length line in
  if len < 5 || line.[len - 1] <> 's' then line
  else
    match String.rindex_from_opt line (len - 2) ' ' with
    | Some idx when idx + 3 < len && line.[idx + 1] = 't' && line.[idx + 2] = '=' ->
      String.sub line 0 idx
    | _ -> line

let exn_eq e1 e2 =
  match e1, e2 with
  | Terms.Contradiction (s1, m1, t1, lc1), Terms.Contradiction (s2, m2, t2, lc2) ->
    s1 = s2 && m1 = m2 && t1 = t2 && lc1 = lc2
  | Terms.NoAnswer (s1, m1, t1, lc1), Terms.NoAnswer (s2, m2, t2, lc2) ->
    s1 = s2 && m1 = m2 && t1 = t2 && lc1 = lc2
  | Terms.Suspect (f1, lc1), Terms.Suspect (f2, lc2) ->
    f1 = f2 && lc1 = lc2
  | Sort.Charge_limit, Sort.Charge_limit -> true
  | NumLogic.Projection_limit l1, NumLogic.Projection_limit l2 -> l1 = l2
  | NumLogic.Nonlinear_elimination, NumLogic.Nonlinear_elimination -> true
  | _ -> Printexc.to_string e1 = Printexc.to_string e2

let exn_pp = function
  | Terms.Contradiction (s, msg, _, lc) ->
    Printf.sprintf "Contradiction(%s,%s,%s)" (sort_str s) msg (pr_to_str pr_loc lc)
  | Terms.NoAnswer (s, msg, _, lc) ->
    Printf.sprintf "NoAnswer(%s,%s,%s)" (sort_str s) msg (pr_to_str pr_loc lc)
  | Terms.Suspect (f, lc) ->
    Printf.sprintf "Suspect(%s,%s)" (pr_to_str pr_formula f) (pr_to_str pr_loc lc)
  | Sort.Charge_limit -> "Charge_limit"
  | NumLogic.Projection_limit lim ->
    Printf.sprintf "Projection_limit(%s)" (NumDefs.solver_size_limit_msg lim)
  | NumLogic.Nonlinear_elimination -> "Nonlinear_elimination"
  | e -> Printexc.to_string e

let exact_w_eq (comb1, c1, lc1) (comb2, c2, lc2) =
  Num.eq_num c1 c2 && lc1 = lc2 &&
  List.length comb1 = List.length comb2 &&
  List.for_all2 (fun (m1, n1) (m2, n2) -> m1 = m2 && Num.eq_num n1 n2) comb1 comb2

let exact_affine_eq a1 a2 =
  NumLogic.CombMap.equal
    (fun (c1, lc1) (c2, lc2) -> Num.eq_num c1 c2 && lc1 = lc2)
    a1 a2

let exact_state_eq (eqs1, ineqs1, optis1, suboptis1) (eqs2, ineqs2, optis2, suboptis2) =
  NumDefs.MonMap.equal exact_w_eq eqs1 eqs2 &&
  NumDefs.MonMap.equal
    (fun (l1, r1) (l2, r2) -> exact_affine_eq l1 l2 && exact_affine_eq r1 r2)
    ineqs1 ineqs2 &&
  List.length optis1 = List.length optis2 &&
  List.for_all2 (fun (a1, b1) (a2, b2) -> exact_w_eq a1 a2 && exact_w_eq b1 b2) optis1 optis2 &&
  List.length suboptis1 = List.length suboptis2 &&
  List.for_all2 (fun (a1, b1) (a2, b2) -> exact_w_eq a1 a2 && exact_w_eq b1 b2) suboptis1 suboptis2

let state_pp st = pr_to_str NumLogic.pr_state st

let atom_pp = function
  | NumDefs.Eq (_, _, lc) as a ->
    Printf.sprintf "Eq(%s)@%s" (pr_to_str NumDefs.pr_atom a) (pr_to_str pr_loc lc)
  | NumDefs.Leq (_, _, lc) as a ->
    Printf.sprintf "Leq(%s)@%s" (pr_to_str NumDefs.pr_atom a) (pr_to_str pr_loc lc)
  | NumDefs.Opti (_, _, lc) as a ->
    Printf.sprintf "Opti(%s)@%s" (pr_to_str NumDefs.pr_atom a) (pr_to_str pr_loc lc)
  | NumDefs.Subopti (_, _, lc) as a ->
    Printf.sprintf "Subopti(%s)@%s" (pr_to_str NumDefs.pr_atom a) (pr_to_str pr_loc lc)

let formula_pp f = String.concat " ∧ " (List.map atom_pp f)

let subst_eq sb1 sb2 = VarMap.equal ( = ) sb1 sb2

let subst_pp sb =
  VarMap.bindings sb
  |> List.map (fun (v, (t, lc)) ->
      Printf.sprintf "%s:=%s@%s" (var_str v) (pr_to_str pr_ty t) (pr_to_str pr_loc lc))
  |> String.concat ";"

let outcome_eq eq a b =
  match a, b with
  | Ok x, Ok y -> eq x y
  | Error e1, Error e2 -> exn_eq e1 e2
  | _ -> false

let outcome_pp pp = function
  | Ok v -> "Ok:" ^ pp v
  | Error e -> "Err:" ^ exn_pp e

let snapshot_obs_modes () =
  let read mode = match !mode with
    | NumDefs.Observe r -> Some !r
    | Ordinary | Recover -> None in
  read NumS.affine_search, read NumS.joint_search, read NumS.guard_choice

let obs_str = function
  | None -> "-"
  | Some NumDefs.Unseen -> "Unseen"
  | Some NumDefs.Redundant -> "Redundant"
  | Some NumDefs.Possible -> "Possible"

let obs_triple_str (a, j, g) =
  Printf.sprintf "(%s,%s,%s)" (obs_str a) (obs_str j) (obs_str g)

let with_shadow_oracle f =
  let saved_obs mode = match !mode with
    | NumDefs.Observe r -> Some (r, !r)
    | Ordinary | Recover -> None in
  let restore_obs = function
    | Some (r, v) -> r := v
    | None -> () in
  let o_aff = saved_obs NumS.affine_search
  and o_jnt = saved_obs NumS.joint_search
  and o_grd = saved_obs NumS.guard_choice in
  let restore () =
    restore_obs o_aff;
    restore_obs o_jnt;
    restore_obs o_grd in
  Fun.protect ~finally:restore (fun () ->
      Terms.preserving_fresh_ids (fun () ->
          let traced = Trace.enabled () in
          let (res, reached), lines =
            Trace.capture ~search:traced ~answers:false (fun () ->
                Strategy.preserving_reached (fun () ->
                    try Ok (f ()) with exn -> Error exn)) in
          let reached_names =
            List.map (fun (s : Strategy.t) -> s.name) reached
            |> List.sort String.compare in
          res, reached_names, List.map strip_trace_time lines, snapshot_obs_modes ()))

let check_shadow_outcomes op ~eq ~pp native_res oracle_res =
  if not (outcome_eq eq native_res oracle_res) then
    failwith (Printf.sprintf "INVARGENT_NUM_SHADOW mismatch in %s:\n  native: %s\n  oracle: %s"
                op (outcome_pp pp native_res) (outcome_pp pp oracle_res))

let equal_residual (f1 : NumDefs.formula) (f2 : NumDefs.formula) = f1 = f2

let check_shadow_state s1 s2 =
  check_shadow_outcomes "state" ~eq:exact_state_eq ~pp:state_pp (Ok s1) (Ok s2)

let check_shadow_formula (f1 : NumDefs.formula) (f2 : NumDefs.formula) =
  check_shadow_outcomes "formula" ~eq:equal_residual ~pp:formula_pp (Ok f1) (Ok f2)

let shadow_compare ?(filter_native_trace = fun _ -> true) op ~eq ~pp ~native ~oracle =
  if not shadow_enabled then native ()
  else (
    record_shadow_call op;
    let oracle_res, oracle_reached, oracle_trace, oracle_obs = with_shadow_oracle oracle in
    let native_trace = ref [] in
    let traced = Trace.enabled () in
    let tee line =
      if traced then native_trace := strip_trace_time line :: !native_trace in
    let before_reached = List.map (fun (s : Strategy.t) -> s.name) (Strategy.reached ()) in
    let native_res =
      Trace.with_tee tee (fun () ->
          try Ok (native ()) with exn -> Error exn) in
    let native_obs = snapshot_obs_modes () in
    let after_reached = List.map (fun (s : Strategy.t) -> s.name) (Strategy.reached ()) in
    let native_new_reached =
      List.filter (fun name -> not (List.mem name before_reached)) after_reached
      |> List.sort String.compare in
    let oracle_new_reached =
      List.filter (fun name -> not (List.mem name before_reached)) oracle_reached
      |> List.sort String.compare in
    check_shadow_outcomes op ~eq ~pp native_res oracle_res;
    if native_obs <> oracle_obs then
      failwith (Printf.sprintf "INVARGENT_NUM_SHADOW observe mismatch in %s:\n  native: %s\n  oracle: %s"
                  op (obs_triple_str native_obs) (obs_triple_str oracle_obs));
    if native_new_reached <> oracle_new_reached then
      failwith (Printf.sprintf "INVARGENT_NUM_SHADOW reached mismatch in %s:\n  native: [%s]\n  oracle: [%s]"
                  op (String.concat "," native_new_reached) (String.concat "," oracle_new_reached));
    let n_lines = List.filter filter_native_trace (List.rev !native_trace) in
    if n_lines <> oracle_trace then
      failwith (Printf.sprintf "INVARGENT_NUM_SHADOW trace mismatch in %s:\n  native: [%s]\n  oracle: [%s]"
                  op (String.concat " | " n_lines) (String.concat " | " oracle_trace));
    match native_res with
    | Ok v -> v
    | Error exn -> raise exn)

let is_num_joint_trace line =
  String.starts_with ~prefix:"TRACE joint sort=num " line

let flags_pp (f : Defs.solver_flags) =
  Printf.sprintf "{dead=%b,nt=%b,nc=%b,nf=%b,tt=%b,tf=%b,ot=%b,of=%b}"
    f.deadcode f.num_timeout f.num_candidates f.num_fail
    f.term_timeout f.term_fail f.order_timeout f.order_fail

(* Pair each native split comparator with its own persistent oracle comparator
   in an unhashed ephemeron bucket (physical identity): OCaml's [Hashtbl.hash]
   traverses closure environments, which mutate as [make_cmp] assigns ranks,
   and keeping one oracle comparator preserves its arrival-order history across
   the split's [holds] and [abductive_holds] calls. *)
let cmp_pairs :
  (var_name -> var_name -> int, var_name -> var_name -> int)
    Ephemeron.K1.Bucket.t =
  Ephemeron.K1.Bucket.make ()

let oracle_cmp_opt = function
  | None -> None
  | Some cmp ->
    match Ephemeron.K1.Bucket.find cmp_pairs cmp with
    | Some oracle_cmp -> Some oracle_cmp
    | None ->
      failwith
        "INVARGENT_NUM_SHADOW: comparator was not created by Shadow_num_sort.make_cmp"

module Shadow_num_sort : Sort.S
  with type atom = NumDefs.atom
   and type state = NumLogic.state = struct
  include Native_num_sort

  let make_cmp q_ops =
    if not shadow_enabled then Native_num_sort.make_cmp q_ops
    else
      let native_cmp = NumLogic.make_cmp q_ops in
      let oracle_cmp = NumS.make_cmp q_ops in
      Ephemeron.K1.Bucket.add cmp_pairs native_cmp oracle_cmp;
      Some native_cmp

  let satisfiable ?charge_label ?state f =
    shadow_compare "satisfiable"
      ~eq:(fun a b -> match a, b with
          | Aux.Right s1, Aux.Right s2 -> exact_state_eq s1 s2
          | Aux.Left e1, Aux.Left e2 -> exn_eq e1 e2
          | _ -> false)
      ~pp:(function Aux.Right st -> "R:" ^ state_pp st | Aux.Left e -> "L:" ^ exn_pp e)
      ~native:(fun () -> Native_num_sort.satisfiable ?charge_label ?state f)
      ~oracle:(fun () -> Num_sort.satisfiable ?charge_label ?state f)

  let satisfiable_sorted f =
    shadow_compare "satisfiable_sorted" ~eq:( = ) ~pp:string_of_bool
      ~native:(fun () -> Native_num_sort.satisfiable_sorted f)
      ~oracle:(fun () -> Num_sort.satisfiable_sorted f)

  let implies_cnj st f =
    shadow_compare "implies_cnj" ~eq:( = ) ~pp:string_of_bool
      ~native:(fun () -> Native_num_sort.implies_cnj st f)
      ~oracle:(fun () -> Num_sort.implies_cnj st f)

  let holds ?cmp_v q avs st f =
    let oracle_cmp = if shadow_enabled then oracle_cmp_opt cmp_v else cmp_v in
    shadow_compare "holds" ~eq:exact_state_eq ~pp:state_pp
      ~native:(fun () -> Native_num_sort.holds ?cmp_v q avs st f)
      ~oracle:(fun () -> Num_sort.holds ?cmp_v:oracle_cmp q avs st f)

  let abductive_holds ?cmp_v q ~bvs st f =
    let oracle_cmp = if shadow_enabled then oracle_cmp_opt cmp_v else cmp_v in
    shadow_compare "abductive_holds"
      ~eq:(fun (s1, m1) (s2, m2) -> exact_state_eq s1 s2 && equal_residual m1 m2)
      ~pp:(fun (st', more) -> state_pp st' ^ "||" ^ formula_pp more)
      ~native:(fun () -> Native_num_sort.abductive_holds ?cmp_v q ~bvs st f)
      ~oracle:(fun () -> Num_sort.abductive_holds ?cmp_v:oracle_cmp q ~bvs st f)

  let separate_subst q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply f =
    shadow_compare "separate_subst"
      ~eq:(fun (sb1, r1) (sb2, r2) -> subst_eq sb1 sb2 && equal_residual r1 r2)
      ~pp:(fun (sb, rem) -> subst_pp sb ^ "||" ^ formula_pp rem)
      ~native:(fun () ->
          Native_num_sort.separate_subst q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply f)
      ~oracle:(fun () ->
          Num_sort.separate_subst q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply f)

  let solved_form q ~keep ~bvs f =
    shadow_compare "solved_form"
      ~eq:(fun (sb1, r1) (sb2, r2) -> subst_eq sb1 sb2 && equal_residual r1 r2)
      ~pp:(fun (sb, rem) -> subst_pp sb ^ "||" ^ formula_pp rem)
      ~native:(fun () -> Native_num_sort.solved_form q ~keep ~bvs f)
      ~oracle:(fun () -> Num_sort.solved_form q ~keep ~bvs f)

  let simplify q ?keepvs ?localvs ?guard elimvs f =
    shadow_compare "simplify"
      ~eq:(fun (v1, a1) (v2, a2) -> v1 = v2 && equal_residual a1 a2)
      ~pp:(fun (vs, ans) ->
          String.concat "," (List.map var_str vs) ^ "||" ^ formula_pp ans)
      ~native:(fun () -> Native_num_sort.simplify q ?keepvs ?localvs ?guard elimvs f)
      ~oracle:(fun () -> Num_sort.simplify q ?keepvs ?localvs ?guard elimvs f)

  let prune_redundant q ?localvs ?guard ~initstep f =
    shadow_compare "prune_redundant" ~eq:equal_residual ~pp:formula_pp
      ~native:(fun () -> Native_num_sort.prune_redundant q ?localvs ?guard ~initstep f)
      ~oracle:(fun () -> Num_sort.prune_redundant q ?localvs ?guard ~initstep f)

  let converge q ?recover_caps ?localvs ?guard ?suppliers ~initstep c1 c2 =
    shadow_compare "converge" ~eq:equal_residual ~pp:formula_pp
      ~native:(fun () ->
          Native_num_sort.converge q ?recover_caps ?localvs ?guard ?suppliers ~initstep c1 c2)
      ~oracle:(fun () ->
          Num_sort.converge q ?recover_caps ?localvs ?guard ?suppliers ~initstep c1 c2)

  let negation_elim q ~bvs ~upward_of ~verif_cns negs =
    if shadow_enabled && GuardBudget.active_guard_hooks () <> None then (
      record_shadow_skip "negation_elim";
      Native_num_sort.negation_elim q ~bvs ~upward_of ~verif_cns negs)
    else
      shadow_compare "negation_elim" ~eq:equal_residual ~pp:formula_pp
        ~native:(fun () ->
            Native_num_sort.negation_elim q ~bvs ~upward_of ~verif_cns negs)
        ~oracle:(fun () ->
            Num_sort.negation_elim q ~bvs ~upward_of ~verif_cns negs)

  let disjelim q ?previous ~target_vs ~preserve ~bvs ~param_bvs ~guess ~initstep
      brs =
    let disjelim_eq a b = match a, b with
      | Ok (avs1, abd1, cnj1, brs1), Ok (avs2, abd2, cnj2, brs2) ->
        avs1 = avs2 && equal_residual abd1 abd2 && equal_residual cnj1 cnj2 &&
        List.length brs1 = List.length brs2 &&
        List.for_all2 (fun (i1, f1) (i2, f2) -> i1 = i2 && equal_residual f1 f2)
          brs1 brs2
      | Error (e1, fl1), Error (e2, fl2) -> exn_eq e1 e2 && fl1 = fl2
      | _ -> false in
    let disjelim_pp = function
      | Ok (avs, abd, cnj, brs) ->
        Printf.sprintf "Ok([%s]|%s|%s|[%s])"
          (String.concat "," (List.map var_str avs))
          (formula_pp abd) (formula_pp cnj)
          (String.concat ";" (List.map (fun (i, f) ->
               Printf.sprintf "%d:%s" i (formula_pp f)) brs))
      | Error (e, fl) -> Printf.sprintf "Error:%s@%s" (exn_pp e) (flags_pp fl) in
    shadow_compare "disjelim" ~eq:disjelim_eq ~pp:disjelim_pp
      ~native:(fun () ->
          Native_num_sort.disjelim q ?previous ~target_vs ~preserve ~bvs
            ~param_bvs ~guess ~initstep brs)
      ~oracle:(fun () ->
          Num_sort.disjelim q ?previous ~target_vs ~preserve ~bvs
            ~param_bvs ~guess ~initstep brs)

  let abd ~settings q call ~discard ~negatives brs =
    let has_r6_mixed_sort_diff =
      List.exists (fun (_, _, prem, concl) ->
          List.exists (fun a ->
              Abduction.is_integral_num_atom a &&
              not (NumDefs.is_integral_atom a) &&
              not (call.Sort.allow_fractional a)) (prem @ concl)) brs in
    if shadow_enabled &&
       (GuardBudget.active_guard_hooks () <> None || has_r6_mixed_sort_diff) then (
      record_shadow_skip "abd";
      Native_num_sort.abd ~settings q call ~discard ~negatives brs)
    else
      let abd_eq a b = match a, b with
        | Ok ((vs1, f1), fl1), Ok ((vs2, f2), fl2) ->
          vs1 = vs2 && equal_residual f1 f2 && fl1 = fl2
        | Error (e1, fl1), Error (e2, fl2) ->
          exn_eq e1 e2 && fl1 = fl2
        | _ -> false in
      let abd_pp = function
        | Ok ((vs, f), fl) ->
          Printf.sprintf "Ok([%s]|%s)@%s"
            (String.concat "," (List.map var_str vs))
            (formula_pp f) (flags_pp fl)
        | Error (e, fl) ->
          Printf.sprintf "Error:%s@%s" (exn_pp e) (flags_pp fl) in
      (* Align the shadow oracle with R6's normalized integrality on
         unnormalized integral sums and with the caller's [settings.nodeadcode],
         while leaving standalone [Num_sort.abd] untouched as the legacy oracle. *)
      let oracle_call = {
        call with
        Sort.allow_fractional =
          (fun a -> call.Sort.allow_fractional a || NumDefs.is_integral_atom a);
      } in
      (* R1 intentionally emits [TRACE joint sort=num ...] on numeric joint
         stops, which the legacy [Joint.JointAbduction] loop never emits. *)
      shadow_compare "abd"
        ~filter_native_trace:(fun line -> not (is_num_joint_trace line))
        ~eq:abd_eq ~pp:abd_pp
        ~native:(fun () ->
            Native_num_sort.abd ~settings q call ~discard ~negatives brs)
        ~oracle:(fun () ->
            let saved_nd = !Defs.nodeadcode in
            Defs.nodeadcode := settings.Settings.nodeadcode;
            Fun.protect ~finally:(fun () -> Defs.nodeadcode := saved_nd) (fun () ->
                Num_sort.abd ~settings q oracle_call ~discard ~negatives brs))
end

module Native_order_sort = OrderSort.Make (struct
    let poset = OrderDefs.current_order
  end)

module Native_lattice_sort = LatticeSort.Make (struct
    let poset = LatticeDefs.current_lattice
  end)

(* Order [Num; Order; Lattice] is load-bearing: it matches the blamed-sort
   priority in [Invariants.check_neg_clause] and the atom ordering in
   [Invariants.simplify], [Invariants.converge], and [Infer.separate_subst].
   All three entries are native modules in [Invargent_search]; [Num_sort],
   [Order_sort], and [Lattice_sort] above are the differential oracles the
   tests compare them with. *)
module Sort_list = struct
  let sorts : Sort.packed list = [
    (if shadow_enabled then Sort.Sort (module Shadow_num_sort)
     else Sort.Sort (module Native_num_sort));
    Sort.Sort (module Native_order_sort);
    Sort.Sort (module Native_lattice_sort);
  ]
end

let sorts = Sort_list.sorts

module Host = TermHost.Make (Sort_list) (struct
  let phantom_family name =
    Option.value ~default:[] (Hashtbl.find_opt Infer.phantom_enumeration name)
end)

let live_view (q : Quantifier.t) =
  Invariants.make_q_view
    ~op:q.op
    ~positive_b:q.positive_b
    ~is_chiK:q.is_chiK
    ~add_b_vs_of:q.add_b_vs_of
    ~b_vs:q.b_vs
    ~b_qvs:q.b_qvs
    ~b_renaming:q.b_renaming
    ~add_bchi:q.add_bchi
    ~chiK_anchor:q.chiK_anchor
    ~get_recbvs:q.get_recbvs
    ~param_renaming:q.param_renaming
    ~find_b:q.find_b
    ~find_b_of_v:q.find_b_of_v
    ~find_chi:q.find_chi
    ~allbvs:q.allbvs
    ~allchi:q.allchi
    ~negbs:q.negbs
    ~recover_escaping:q.recover_escaping

let raw_branches brs =
  List.map (fun (br : Problem.raw_branch) ->
      br.is_nonrec, br.prem, br.concl) brs

let chi_subst_of_map m =
  List.map (fun (p, ans) -> Problem.Pred.id p, ans)
    (Problem.Pred.Map.bindings m)

module Legacy : Sort.LEGACY with type proposal = Invariants.export = struct
  type proposal = Invariants.export

  let is_solver_limit = Invariants.is_solver_limit_with

  let allow_fractional (brs : Problem.raw_branch list) =
    let written_frac =
      Aux.concat_map (fun (br : Problem.raw_branch) ->
          Aux.map_some (function
              | A (Num_atom ((NumDefs.Eq _ | NumDefs.Leq _) as a))
                when not (NumDefs.is_integral_atom a) -> Some a
              | _ -> None)
            (br.prem @ br.concl))
        brs in
    if written_frac = [] then fun _ -> false
    else fun a -> List.exists (NumDefs.eq_atom a) written_frac

  let check_recursive_guards q chi_rec brs preds =
    Invariants.check_recursive_guards (live_view q) chi_rec
      (raw_branches brs) (List.map Problem.Pred.id preds)

  let check_hidden_extrema q ~can_export ~written ~brs ~rol ~sol ~residual =
    match
      Invariants.check_hidden_extrema_live (live_view q) ~can_export ~written
        ~brs:(raw_branches brs)
        ~rol:(chi_subst_of_map rol)
        ~sol:(chi_subst_of_map sol)
        residual
    with
    | Invariants.Covered None -> Ok None
    | Invariants.Covered (Some num_formula) ->
      Ok (Some (NumS.formula_of_sort num_formula))
    | Invariants.Export proposal -> Error proposal
end

let trace_joint_stop (stop : JointAbd.stop) =
  if Trace.enabled () then
    let limit =
      if stop.limit = max_int then "unbounded"
      else string_of_int stop.limit in
    Trace.emit (Printf.sprintf "TRACE joint sort=%s fails=%d limit=%s probe=%s"
                  (sort_str stop.sort) stop.fails limit
                  (match stop.probe with
                   | JointAbd.Resolved -> "resolved"
                   | Inconclusive -> "inconclusive"
                   | Not_run -> "not-run"))

let settings_of_globals () : Settings.t = {
  term_abd_steps = !SearchConfig.term_abd_timeout;
  term_abd_fails = !SearchConfig.term_abd_fail;
  order_abd_steps = !SearchConfig.order_abd_timeout;
  order_abd_fails = !SearchConfig.order_abd_fail;
  on_joint_stop = trace_joint_stop;
  on_solve_begin = Trace.solve_begin;
  on_pass = Trace.pass;
  answers_traced = Trace.answers_enabled;
  on_answer = (fun ~round ~kind pred_id text ->
      let kind = match kind with
        | Settings.Pre -> Trace.Pre
        | Settings.Post -> Trace.Post in
      Trace.answer ~iter_no:round ~kind pred_id text);
  on_solve_end = Trace.solve_end;
  more_general = !SearchConfig.term_more_general;
  richer_answers = !SearchConfig.richer_answers;
  prefer_guess = !SearchConfig.prefer_guess;
  revert_cst = !SearchConfig.revert_cst;
  guess_eqs_nonvar = !SearchConfig.guess_eqs_nonvar;
  neg_before_abd = !SearchConfig.neg_before_abd;
  more_existential = !SearchConfig.more_existential;
  sort_negatives_after =
    (let n = !SearchConfig.num_neg_since in
     if !OCaml.drop_assert_false || n = max_int then n else n + 1);
  guessing = SearchConfig.disj_step.(4) - SearchConfig.disj_step.(2);
  before_forcing = SearchConfig.disj_step.(3) - SearchConfig.disj_step.(2);
  widen_after = SearchConfig.disj_step.(5);
  budget = !SearchConfig.iterations_timeout;
  early_postcond_abd = !SearchConfig.early_postcond_abd;
  use_prior_discards = !SearchConfig.use_prior_discards;
  check_negatives = !SearchConfig.neg_constrns;
  pure_lattice_bypass = !SearchConfig.pure_lattice_budget_bypass;
  nodeadcode = !Defs.nodeadcode;
  supplier_pass = (fun () -> Strategy.is_enabled Strategy.supplier_pass);
}
