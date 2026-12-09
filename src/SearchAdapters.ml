(** Adapters plugging the existing sort solvers, [Abduction], [DisjElim], and
    legacy numeric checks into {!Invargent_search} (#349).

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

module Num_sort : Sort.S
  with type atom = NumDefs.atom
   and type state = NumS.state = struct
  let sort = Num_sort
  let handles_sort = is_numeric_sort

  type atom = NumDefs.atom
  type formula = atom list
  type state = NumS.state

  let empty_state = NumS.empty_state
  let part sep = sep.cnj_num
  let sort_formula =
    Aux.map_some (function A (Num_atom a) -> Some a | _ -> None)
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
      with NumS.Projection_limit -> Aux.Left Sort.Charge_limit

  let implies_cnj state f = NumS.implies_cnj state f
  let holds ?cmp_v q avs st f = NumS.holds ?cmp_v q avs st f
  let abductive_holds ?cmp_v q ~bvs st f = NumS.abductive_holds ?cmp_v q ~bvs st f

  let separate_subst q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply f =
    let sb, nsb, rem =
      NumS.separate_subst q ?no_csts ?avoid ?keep ?keep_uni ?bvs ~apply f in
    let rem =
      if apply then List.map (NumDefs.nsubst_atom nsb) rem else rem in
    sb, rem

  let simplify = NumS.simplify

  let prune_redundant q ?localvs ?guard ~initstep f =
    NumS.prune_redundant q ~allow_weakening:initstep ?localvs ?guard ~initstep f

  let negation_elim q ~bvs ~upward_of:_ ~verif_cns negs =
    NumS.negation_elim q ~bvs ~verif_cns negs

  let abd q ~bvs ~xbvs ~upward_of ~nonparam_vars ~discard ~verif_cns:_ brs =
    with_captured_flags (fun () ->
        NumS.abd q ~bvs ~xbvs:(to_int_xbvs xbvs) ~upward_of ~nonparam_vars
          ~discard (to_int_abd_branches brs))

  let disjelim q ?previous ~target_vs ~preserve ~bvs ~param_bvs ~guess ~initstep
      brs =
    NumS.disjelim_indexed q ?previous ~target_vs ~preserve ~bvs ~param_bvs
      ~guess ~initstep brs

  let converge q ?recover_caps ?localvs ?guard ?suppliers ~initstep c1 c2 =
    NumS.converge q ?recover_caps ?localvs ?guard ?suppliers ~initstep c1 c2
end

module Order_sort : Sort.S
  with type atom = OrderDefs.atom
   and type state = OrderS.state = struct
  let sort = Order_sort
  let handles_sort s = s = Order_sort

  type atom = OrderDefs.atom
  type formula = atom list
  type state = OrderS.state

  let empty_state = OrderS.empty_state
  let part sep = sep.cnj_ord
  let sort_formula =
    Aux.map_some (function A (Order_atom a) -> Some a | _ -> None)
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

  let simplify = OrderS.simplify
  let prune_redundant = OrderS.prune_redundant

  let negation_elim q ~bvs ~upward_of ~verif_cns negs =
    OrderS.negation_elim q ~bvs ~upward_of ~verif_cns negs

  let abd q ~bvs ~xbvs ~upward_of ~nonparam_vars ~discard ~verif_cns brs =
    with_captured_flags (fun () ->
        OrderS.abd q ~bvs ~xbvs:(to_int_xbvs xbvs) ~upward_of ~nonparam_vars
          ~discard ~verif_cns (to_int_abd_branches brs))

  let disjelim q ?previous:_ ~target_vs ~preserve ~bvs:_ ~param_bvs:_ ~guess:_
      ~initstep brs =
    let avs, abd_f, ans, opts =
      OrderS.disjelim q ~target_vs ~preserve ~initstep brs in
    avs, abd_f, ans,
    Aux.mapi_some (fun idx opt -> Option.map (fun f -> idx, f) opt) opts

  let converge q ?recover_caps:_ ?localvs ?guard ?suppliers:_ ~initstep c1 c2 =
    OrderS.converge q ?localvs ?guard ~initstep c1 c2
end

module Lattice_sort : Sort.S
  with type atom = LatticeDefs.atom
   and type state = LatticeS.state = struct
  let sort = Lattice_sort
  let handles_sort s = s = Lattice_sort

  type atom = LatticeDefs.atom
  type formula = atom list
  type state = LatticeS.state

  let empty_state = LatticeS.empty_state
  let part sep = sep.cnj_lat
  let sort_formula =
    Aux.map_some (function A (Lattice_atom a) -> Some a | _ -> None)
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

  let simplify = LatticeS.simplify
  let prune_redundant = LatticeS.prune_redundant

  let negation_elim q ~bvs ~upward_of ~verif_cns negs =
    LatticeS.negation_elim q ~bvs ~upward_of ~verif_cns negs

  let abd q ~bvs ~xbvs ~upward_of ~nonparam_vars ~discard ~verif_cns brs =
    with_captured_flags (fun () ->
        LatticeS.abd q ~bvs ~xbvs:(to_int_xbvs xbvs) ~upward_of ~nonparam_vars
          ~discard ~verif_cns (to_int_abd_branches brs))

  let disjelim q ?previous:_ ~target_vs ~preserve ~bvs:_ ~param_bvs:_ ~guess:_
      ~initstep brs =
    let avs, abd_f, ans, opts =
      LatticeS.disjelim q ~target_vs ~preserve ~initstep brs in
    avs, abd_f, ans,
    Aux.mapi_some (fun idx opt -> Option.map (fun f -> idx, f) opt) opts

  let converge q ?recover_caps:_ ?localvs ?guard ?suppliers:_ ~initstep c1 c2 =
    LatticeS.converge q ?localvs ?guard ~initstep c1 c2
end

(* Order [Num; Order; Lattice] is load-bearing: it matches the blamed-sort
   priority in [Invariants.check_neg_clause] and the atom ordering in
   [Invariants.simplify], [Invariants.converge], and [Infer.separate_subst]. *)
module Sort_list = struct
  let sorts : Sort.packed list = [
    Sort.Sort (module Num_sort);
    Sort.Sort (module Order_sort);
    Sort.Sort (module Lattice_sort);
  ]
end

module Host : Sort.HOST with type discard = Abduction.discarded = struct
  type discard = Abduction.discarded

  let no_discard = Invariants.empty_dl
  let is_empty_discard d = d = Invariants.empty_dl

  let cut orig_sort more_discard discard =
    let sort, s_discard =
      Invariants.discard_of_sep ~empty_disc:Invariants.empty_disc
        orig_sort (sep_formulas more_discard) in
    if s_discard = Invariants.empty_disc then None
    else Some (sort, Invariants.add_discard sort s_discard discard)

  let sort_discards sort (discard : discard) =
    match sort with
    | Int_sort | Num_sort -> List.map NumS.formula_of_sort discard.at_num
    | Order_sort -> List.map OrderS.formula_of_sort discard.at_ord
    | Lattice_sort -> List.map LatticeS.formula_of_sort discard.at_lat
    | Type_sort -> []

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

  let abd q ~bvs ~xbvs ~orig_ren ~b_of_v ~upward_of ~nonparam_vars
      ~allow_fractional ~round
      ~trace_site ~recover_caller ~discard brs neg_cns =
    let raw_brs = List.map (fun (br : Problem.abd_branch) ->
        br.is_nonrec,
        List.map (fun (p, ren) -> Problem.Pred.id p, ren) br.chi_pos,
        br.prem, br.concl) brs in
    match
      with_captured_flags (fun () ->
          Abduction.abd q ~bvs ~xbvs:(to_int_xbvs xbvs) ~orig_ren
            ~b_of_v ~upward_of ~nonparam_vars ~allow_fractional ~iter_no:round
            ~trace_site ~recover_caller ~discard raw_brs neg_cns)
    with
    | Ok (res, flags) -> Ok (res, flags)
    | Error (exn, flags) ->
      let sort = match exn with
        | NoAnswer (s, _, _, _) | Contradiction (s, _, _, _) -> s
        | _ -> Type_sort in
      Error Problem.{ sort; exn; flags; limit = is_solver_limit flags exn }

  let disjelim q ?previous_type ~previous ~bvs ~param_bvs ~up_of_anchor ~do_num
      ~guess ~initstep ~residuum cnjs =
    let previous =
      NumS.sort_formula
        (List.rev (List.filter (fun a -> atom_sort a = Num_sort) previous)) in
    match
      with_captured_flags (fun () ->
          DisjElim.disjelim q ?previous_type ~previous ~bvs ~param_bvs
            ~up_of_anchor ~do_num ~guess ~initstep ~residuum cnjs)
    with
    | Ok (res, _flags) -> Ok res
    | Error (exn, flags) ->
      let sort = match exn with
        | NoAnswer (s, _, _, _) | Contradiction (s, _, _, _) -> s
        | _ -> Type_sort in
      Error Problem.{ sort; exn; flags; limit = is_solver_limit flags exn }
end

module Legacy : Sort.LEGACY = struct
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
    Invariants.check_recursive_guards_live (live_view q) chi_rec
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

let settings_of_globals () : Settings.t = {
  guessing = Invariants.disj_step.(4) - Invariants.disj_step.(2);
  before_forcing = Invariants.disj_step.(3) - Invariants.disj_step.(2);
  widen_after = Invariants.disj_step.(5);
  budget = !Invariants.timeout_count;
  early_postcond_abd = !Invariants.early_postcond_abd;
  use_prior_discards = !Invariants.use_prior_discards;
  check_negatives = !Invariants.neg_constrns;
  pure_lattice_bypass = !Invariants.pure_lattice_budget_bypass;
  nodeadcode = !Defs.nodeadcode;
  supplier_pass = (fun () -> Strategy.on Strategy.supplier_pass);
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
