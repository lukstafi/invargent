(** Adapters plugging the existing index sort solvers and legacy numeric
    checks into {!Invargent_search} (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Defs
open Terms
open Invargent_search

(* Compile-time proof that [NumS] implements the kept numeric primitives
   signature as it stands, with no wrapper. *)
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

module Native_order_sort = OrderSort.Make (struct
    let poset = OrderDefs.current_order
  end)

module Native_lattice_sort = LatticeSort.Make (struct
    let poset = LatticeDefs.current_lattice
  end)

(* Order [Num; Order; Lattice] is load-bearing: it matches the blamed-sort
   priority in [Invariants.check_neg_clause] and the atom ordering in
   [Invariants.simplify], [Invariants.converge], and [Infer.separate_subst].
   The order and lattice entries are the new library's own sorts; [Order_sort]
   and [Lattice_sort] above are the differential oracles the tests compare
   them with. *)
module Sort_list = struct
  let sorts : Sort.packed list = [
    Sort.Sort (module Num_sort);
    Sort.Sort (module Native_order_sort);
    Sort.Sort (module Native_lattice_sort);
  ]
end

let sorts = Sort_list.sorts

module Host = TermHost.Make (Sort_list) (struct
  let phantom_family name =
    Option.value ~default:[] (Hashtbl.find_opt Infer.phantom_enumeration name)
end)

module Legacy : Sort.LEGACY = struct
  let is_solver_limit = Invariants.is_solver_limit_with

  let allow_fractional (brs : Problem.raw_branch list) =
    let written_frac =
      Aux.concat_map (fun (br : Problem.raw_branch) ->
          Aux.map_some (function
              | A (Num_atom ((NumDefs.Eq _ | NumDefs.Leq _) as a))
                when not (Abduction.is_integral_num_atom a) -> Some a
              | _ -> None)
            (br.prem @ br.concl))
        brs in
    if written_frac = [] then fun _ -> false
    else fun a -> List.exists (NumDefs.eq_atom a) written_frac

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

  let check_recursive_guards q chi_rec brs preds =
    Invariants.check_recursive_guards (live_view q) chi_rec
      (raw_branches brs) (List.map Problem.Pred.id preds)

  let check_hidden_extrema q ~written ~brs ~rol ~sol ~residual =
    match
      Invariants.check_hidden_extrema_live (live_view q) ~written
        ~brs:(raw_branches brs)
        ~rol:(chi_subst_of_map rol)
        ~sol:(chi_subst_of_map sol)
        residual
    with
    | None -> None
    | Some num_formula -> Some (NumS.formula_of_sort num_formula)
end

module Search_impl = Search.Make (Sort_list) (NumS) (Host) (Legacy)

let trace_joint_stop (stop : JointAbd.stop) =
  if Trace.enabled () then
    Trace.emit (Printf.sprintf "TRACE joint sort=%s fails=%d limit=%d probe=%s"
                  (sort_str stop.sort) stop.fails stop.limit
                  (match stop.probe with
                   | JointAbd.Resolved -> "resolved"
                   | Inconclusive -> "inconclusive"
                   | Not_run -> "not-run"))

let settings_of_globals () : Settings.t = {
  term_abd_steps = !Abduction.timeout_count;
  term_abd_fails = !Abduction.fail_timeout_count;
  order_abd_steps = !OrderS.abd_timeout_count;
  order_abd_fails = !OrderS.abd_fail_timeout_count;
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
  more_general = !Abduction.more_general;
  richer_answers = !Abduction.richer_answers;
  prefer_guess = !Abduction.prefer_guess;
  revert_cst = !Abduction.revert_cst;
  guess_eqs_nonvar = !Abduction.guess_eqs_nonvar;
  neg_before_abd = !Abduction.neg_before_abd;
  more_existential = !DisjElim.more_existential;
  sort_negatives_after =
    (let n = !Abduction.num_neg_since in
     if !OCaml.drop_assert_false || n = max_int then n else n + 1);
  guessing = Invariants.disj_step.(4) - Invariants.disj_step.(2);
  before_forcing = Invariants.disj_step.(3) - Invariants.disj_step.(2);
  widen_after = Invariants.disj_step.(5);
  budget = !Invariants.timeout_count;
  early_postcond_abd = !Invariants.early_postcond_abd;
  use_prior_discards = !Invariants.use_prior_discards;
  check_negatives = !Invariants.neg_constrns;
  pure_lattice_bypass = !Invariants.pure_lattice_budget_bypass;
  nodeadcode = !Defs.nodeadcode;
  supplier_pass = (fun () -> Strategy.is_enabled Strategy.supplier_pass);
}

let solve ?settings ?(check_only = []) ?(arms = []) ?on_unreachable_arm
    ?written ~uses_pos_assertions q_ops new_ex_types exty_res_chi brs =
  let settings = match settings with
    | Some s -> s
    | None -> settings_of_globals () in
  Invariants.with_assertion_settings ~uses_pos_assertions (fun () ->
      match
        Search_impl.solve ~settings ~check_only ~arms ?on_unreachable_arm
          ?written q_ops new_ex_types exty_res_chi brs
      with
      | Ok res ->
        List.iter (fun (name, scheme) -> Hashtbl.replace sigma name scheme)
          res.packages;
        Defs.restore_solver_flags res.flags;
        Invariants.last_solve_pass := res.last_round;
        res.q_ops, res.residual, res.sol
      | Error (failure, last_round) ->
        Defs.restore_solver_flags failure.flags;
        Invariants.last_solve_pass := last_round;
        raise failure.exn)
