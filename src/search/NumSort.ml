(** Native numeric sort over {!Sort.S} and {!Sort.NUM} (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Defs
open Terms

module type ENV = sig
  val env : unit -> NumEnv.t
end

module Make_core
    (Prim : Sort.NUM
       with type state = NumLogic.state
        and type size_limit = NumDefs.size_limit)
    (E : ENV) = struct
  let check_premise = false
  let sort = Num_sort
  let handles_sort = is_numeric_sort

  type atom = NumDefs.atom
  type formula = atom list
  type state = NumLogic.state

  let empty_state = Prim.empty_state
  let part sep = sep.cnj_num

  let sort_formula =
    Aux.map_some (function A (Num_atom a) -> Some a | _ -> None)

  let of_homogeneous = NumLogic.sort_formula

  let project f =
    of_homogeneous (List.filter (fun a -> handles_sort (atom_sort a)) f)

  let formula_of_sort = NumLogic.formula_of_sort
  let hvsubst_formula sb = List.map (NumDefs.hvsubst_atom sb)

  let satisfiable_sorted f =
    let env = E.env () in
    Aux.is_right (Prim.satisfiable f) &&
    NumLogic.satisfiable_sorted ~max_rows:env.knobs.search_max_rows f

  let finite_equiv = None
  let make_cmp q_ops = Some (NumLogic.make_cmp q_ops)

  let satisfiable ?charge_label ?state f =
    match charge_label with
    | None -> Prim.satisfiable ?state f
    | Some label ->
      let env = E.env () in
      try
        NumLogic.satisfiable_charged
          ~charge:(NumEnv.traced_row_charge env label) ?state f
      with NumLogic.Projection_limit _ -> Aux.Left Sort.Charge_limit

  let implies_cnj state f = Prim.implies_cnj state f

  let holds ?cmp_v q avs (state : state) cnj : state =
    let cmp_v = match cmp_v with Some c -> c | None -> NumLogic.make_cmp q in
    let cmp_w = NumLogic.order_rows cmp_v in
    let eqs, ineqs, optis, suboptis = NumLogic.rekey_state ~cmp_v ~cmp_w state in
    let state, _, _, _, _ =
      NumLogic.solve_scoped ~use_quants:(NumLogic.Fail_viol avs)
        ~eqs ~ineqs ~optis ~suboptis ~cnj ~cmp_v ~cmp_w q.uni_v in
    state

  let abductive_holds ?cmp_v q ~bvs (state : state) cnj =
    let cmp_v = match cmp_v with Some c -> c | None -> NumLogic.make_cmp q in
    let cmp_w = NumLogic.order_rows cmp_v in
    let eqs, ineqs, optis, suboptis = NumLogic.rekey_state ~cmp_v ~cmp_w state in
    let state, _, _, _, quant_viol_cnj =
      NumLogic.solve_scoped ~use_quants:(NumLogic.Store_viol bvs)
        ~eqs ~ineqs ~optis ~suboptis ~cnj ~cmp_v ~cmp_w q.uni_v in
    state, NumLogic.expand_formula quant_viol_cnj

  let separate_subst q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply f =
    let sb, nsb, rem =
      NumSubst.separate_subst q ?no_csts ?avoid ?keep ?keep_uni ?bvs ~apply f in
    let rem =
      if apply then List.map (NumDefs.nsubst_atom nsb) rem else rem in
    sb, rem

  let transitive_cl = NumSubst.transitive_cl

  let solved_form q ~keep ~bvs f =
    NumSubst.solved_form (E.env ()) q ~keep ~bvs f

  let simplify q ?keepvs ?localvs ?guard elimvs cnj =
    NumPrune.simplify (E.env ()) q ?keepvs ?localvs ?guard elimvs cnj

  let prune_redundant q ?localvs ?guard ~initstep f =
    NumPrune.prune_redundant (E.env ()) q ~allow_weakening:initstep
      ?localvs ?guard ~initstep f

  let negation_elim q ~bvs ~upward_of:_ ~verif_cns negs =
    NumNeg.negation_elim
      ~satisfiable:(fun ?state f -> Prim.satisfiable ?state f)
      ~implies_cnj:(fun st f -> Prim.implies_cnj st f)
      (E.env ()) q ~bvs ~verif_cns negs

  let disjelim q ?previous ~target_vs ~preserve ~bvs ~param_bvs ~guess ~initstep
      brs =
    try
      Ok (NumDisjElim.disjelim_indexed (E.env ()) q ?previous
            ~target_vs ~preserve ~bvs ~param_bvs ~guess ~initstep brs)
    with (NoAnswer _ | Contradiction _ | Suspect _) as exn ->
      Error (exn, empty_solver_flags)

  let converge q ?recover_caps ?localvs ?guard ?suppliers ~initstep c1 c2 =
    NumPrune.converge (E.env ()) q ?recover_caps ?localvs ?guard ?suppliers
      ~initstep c1 c2
end
