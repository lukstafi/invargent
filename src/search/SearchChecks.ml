(** Native post-convergence and recursive-guard numeric checks (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Defs
open Terms
open Aux

let hidden_extremum_budget = 12
let default_hidden_extremum_rows = 20_000
let hidden_extremum_budget_msg =
  "Too many min/max requirements on hidden indices to verify"

(* Explicit iteration and numeric budget stops; term-abduction step timeouts
   are excluded because discarding the only valid type can spin term search. *)
let is_solver_limit (flags : Defs.solver_flags) = function
  | NoAnswer (Type_sort, "Answers do not converge", _, _) -> true
  | NoAnswer (Num_sort, msg, _, _) ->
    msg = NumLogic.abd_projection_limit_msg
    || msg = NumLogic.case_split_limit_msg
    || msg = NumDefs.guard_search_limit_msg
    || msg = NumDefs.guard_projection_limit_msg
    || (msg = NumSort.abduction_failed_msg
        && (flags.num_timeout || flags.num_candidates || flags.num_fail))
  | Contradiction (Num_sort, msg, _, _) -> msg = hidden_extremum_budget_msg
  | _ -> false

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

type export = {
  owner : var_name;
  guard : NumDefs.formula;
  instantiated : NumDefs.formula;
  refusal : exn;
}

type extremum_check =
  | Covered of NumDefs.formula option
  | Export of export

(* Reject a recursive predicate whose unconditionally reached self-calls leave
   the recession cone of its unconditional linear guards. Only equations forced
   by the original branches are used, never tentative aliases from [sol1]. *)
let check_recursive_guards (q : Quantifier.t) chi_rec
    (branches : Problem.raw_branch list) (preds : Problem.Pred.t list) =
  preserving_fresh_ids @@ fun () ->
  let max_rows = 4096 in
  let rec template_of_typ slots = function
    | TVar v when is_numeric_sort (var_sort v) ->
      let s = fresh_var (var_sort v) in
      slots := s :: !slots;
      TVar s
    | Alien (Num_term t) ->
      let s = fresh_var (NumDefs.term_sort t) in
      slots := s :: !slots;
      TVar s
    | TVar v when var_sort v = Order_sort ->
      TVar (fresh_var Order_sort)
    | Alien (Order_term _) ->
      TVar (fresh_var Order_sort)
    | TVar v when var_sort v = Lattice_sort ->
      TVar (fresh_var Lattice_sort)
    | Alien (Lattice_term _) ->
      TVar (fresh_var Lattice_sort)
    | TVar _ ->
      TVar (fresh_typ_var ())
    | TCons (c, args) ->
      TCons (c, List.map (template_of_typ slots) args)
    | Fun (t1, t2) ->
      Fun (template_of_typ slots t1, template_of_typ slots t2) in
  let instantiate_template ty =
    let slots = ref [] in
    let ty = template_of_typ slots ty in
    ty, List.rev !slots in
  let check_chi chi_id =
    if not (Hashtbl.mem chi_rec chi_id) then () else
    let b = match List.filter (not % q.positive_b) (q.find_b chi_id) with
      | [b] -> b
      | _ -> raise Exit in
    let b_root = VarSet.singleton b in
    let candidates = map_some (fun (br : Problem.raw_branch) ->
        let prem = br.prem and concl = br.concl in
        let has_self = List.exists (function
            | PredVarU (i, TVar v, _) -> i = chi_id && v = b
            | _ -> false) prem in
        let plain_prem = List.for_all (function
            | PredVarU (i, TVar v, _) -> i = chi_id && v = b
            | PredVarU _ | PredVarB _ | A (Order_atom _) | CFalse _ -> false
            | _ -> true) prem in
        if not (has_self && plain_prem) then None else
        let extra_prem = List.filter (function
            | PredVarU (i, TVar v, _) when i = chi_id && v = b -> false
            | NotEx _ -> false
            | _ -> true) prem in
        Some (extra_prem, concl)) branches in
    let q_protect protected =
      let cmp_v v1 v2 =
        let c1 = VarSet.mem v1 protected and c2 = VarSet.mem v2 protected in
        if c1 && c2 then Same_quant
        else if c1 then Left_of
        else if c2 then Right_of
        else q.op.Defs.cmp_v v1 v2 in
      { q.op with cmp_v } in
    let non_pred_atoms = List.filter (function
        | PredVarU _ | PredVarB _ | NotEx _ -> false
        | _ -> true) in
    let unify_state raw_atoms =
      let u =
        try unify ~use_quants:false (q_protect b_root) raw_atoms
        with Contradiction _ -> raise Exit in
      if u.cnj_ord <> [] || u.cnj_lat <> [] then raise Exit;
      match NumLogic.satisfiable ~max_rows u.cnj_num with
      | Left _ -> raise Exit
      | Right num_state ->
        let protected =
          VarMap.fold (fun v (t, _) acc ->
              VarSet.add v (VarSet.union (fvs_typ t) acc))
            u.cnj_typ (VarSet.union b_root (NumDefs.fvs_formula u.cnj_num)) in
        u.cnj_typ, u.cnj_num, num_state, protected in
    let rec fixpoint accepted pending raw_atoms ty_sb num_cn num_state protected =
      let newly_accepted, still_pending = List.partition (fun (extra_prem, _) ->
          try
            let u = unify ~use_quants:false (q_protect protected)
                (subst_formula ty_sb extra_prem) in
            if u.cnj_ord <> [] || u.cnj_lat <> [] then false
            else if VarMap.exists (fun v _ -> VarSet.mem v protected) u.cnj_typ then false
            else
              let residual = NumQuery.residual_premise_guards ~protected u.cnj_num in
              residual = [] || NumLogic.implies_cnj ~max_rows num_state residual
          with Contradiction _ | NumLogic.Projection_limit _ -> false) pending in
      if newly_accepted = [] then accepted, raw_atoms, ty_sb, num_cn else
      let more_atoms = concat_map (fun (extra_prem, concl) ->
          extra_prem @ non_pred_atoms concl) newly_accepted in
      let raw_atoms = more_atoms @ raw_atoms in
      let ty_sb, num_cn, num_state, protected = unify_state raw_atoms in
      fixpoint (newly_accepted @ accepted) still_pending raw_atoms ty_sb num_cn num_state protected in
    let uncond, guarded = List.partition (fun (extra_prem, _) -> extra_prem = []) candidates in
    if uncond = [] then () else
    let seed_atoms = concat_map (fun (_, concl) -> non_pred_atoms concl) uncond in
    let ty_sb0, num_cn0, num_state0, protected0 = unify_state seed_atoms in
    let accepted, raw_atoms, ty_sb, guard_num =
      fixpoint uncond guarded seed_atoms ty_sb0 num_cn0 num_state0 protected0 in
    let guard_linear = NumLogic.linear_atoms guard_num in
    if guard_linear = [] then () else
    let b_ty = subst_typ ty_sb (TVar b) in
    let from_ty, slots_from = instantiate_template b_ty in
    if slots_from = [] then () else
    let from_eq = Eqty (TVar b, from_ty, dummy_loc) in
    let guard_with_slots =
      match
        try Some (unify ~use_quants:false (q_protect b_root) (from_eq :: raw_atoms))
        with Contradiction _ -> None
      with
      | None -> raise Exit
      | Some u -> NumLogic.linear_atoms u.cnj_num in
    List.iter (fun (_, concl) ->
        List.iter (function
            | PredVarU (i, TVar b', pred_loc) when i = chi_id && b' <> b ->
              let to_ty, slots_to = instantiate_template b_ty in
              let params = List.combine slots_from slots_to in
              let to_eq = Eqty (TVar b', to_ty, dummy_loc) in
              (match
                 try Some (unify ~use_quants:false (q_protect b_root)
                             (to_eq :: from_eq :: raw_atoms))
                 with Contradiction _ -> None
               with
               | None -> ()
               | Some u ->
                 match NumQuery.refutes_recursive_step ~max_rows ~params
                         ~guard:guard_with_slots u.cnj_num with
                 | None -> ()
                 | Some conflict_loc ->
                   let eq_locs = map_some (function
                       | Eqty (TVar v, _, lc) when v = b' -> Some lc
                       | Eqty (_, TVar v, lc) when v = b' -> Some lc
                       | _ -> None) concl in
                   let call_loc =
                     match find_map (fun lc -> match lc.call_guards with
                         | ((beg_pos, end_pos), _) :: _ -> Some (make_loc beg_pos end_pos)
                         | [] -> None) eq_locs with
                     | Some lc -> lc
                     | None ->
                       match List.find_opt (fun lc -> lc <> dummy_loc) eq_locs with
                       | Some lc -> lc
                       | None -> pred_loc in
                   let origins =
                     let raw = match conflict_loc.call_guards with
                       | _ :: _ -> List.map snd conflict_loc.call_guards
                       | [] ->
                         if conflict_loc = dummy_loc then []
                         else [Some (conflict_loc.beg_pos, conflict_loc.end_pos)] in
                     match List.filter ((<>) None) raw with
                     | _ :: _ as known -> unique_sorted known
                     | [] -> [None] in
                   let loc =
                     if call_loc = dummy_loc then conflict_loc else
                     let use = call_loc.beg_pos, call_loc.end_pos in
                     { call_loc with
                       call_guards = List.map (fun origin -> use, origin) origins } in
                   raise (Contradiction (Num_sort,
                       "Recursive call leaves the guard domain", None, loc)))
            | _ -> ()) concl) accepted in
  List.iter (fun pred ->
      try check_chi (Problem.Pred.id pred)
      with Exit | NumLogic.Projection_limit _ -> ()) preds

let check_rigid_inhabited ~max_rows loc phi =
  (match List.find_opt (function CFalse _ -> true | _ -> false) phi with
   | Some (CFalse lc) ->
     raise (Contradiction (Type_sort, "The written precondition is false", None, lc))
   | _ -> ());
  let sep = Terms.unify ~use_quants:false empty_q phi in
  if sep.cnj_num <> [] then
    NumQuery.check_num_inhabited ~max_rows loc sep.cnj_num;
  if sep.cnj_ord <> [] then
    ignore (OrderLogic.satisfiable_exn (OrderDefs.current_order ()) sep.cnj_ord);
  if sep.cnj_lat <> [] then
    ignore (LatticeLogic.satisfiable_exn (LatticeDefs.current_lattice ()) sep.cnj_lat);
  sep

(* [vs] with every set of [groups] that shares a variable with it, directly
   or through other sets. *)
let rec component groups vs =
  let vs' = List.fold_left (fun vs group ->
      if VarSet.disjoint vs group then vs else VarSet.union vs group) vs groups in
  if VarSet.equal vs vs' then vs else component groups vs'

(* A branch whose premise can hold, with its premise and conclusion solved. *)
let live_branch (q : Quantifier.t) ~max_rows ~rol ~sol residual (br : Problem.raw_branch) =
  let is_uni v = q.op.uni_v v in
  let ex_fvs_atom a = VarSet.filter (fun v -> not (is_uni v)) (fvs_atom a) in
  let usable_res =
    List.filter (function
        | PredVarU _ | PredVarB _ | NotEx _ | RetType _ | CFalse _ -> false
        | _ -> true)
      residual in
  let pull_ex_residual seed =
    let reach = component (List.map ex_fvs_atom usable_res) seed in
    if VarSet.is_empty reach then []
    else
      List.filter (fun a -> not (VarSet.is_empty (VarSet.inter reach (ex_fvs_atom a))))
        usable_res in
  let ord_poset = OrderDefs.current_order () in
  let lat_poset = LatticeDefs.current_lattice () in
  let prem0 = Quantifier.sb_formula_pred ~readonly:true q false rol sol br.prem in
  let concl0 = Quantifier.sb_formula_pred ~readonly:true q true rol sol br.concl in
  let prem_ex_seed =
    VarSet.filter (fun v -> not (is_uni v)) (fvs_formula prem0) in
  let pulled_prem = pull_ex_residual prem_ex_seed in
  let prem_full = prem0 @ pulled_prem in
  let concl_ex_seed =
    VarSet.filter (fun v -> not (is_uni v)) (fvs_formula concl0) in
  let pulled_concl = pull_ex_residual concl_ex_seed in
  let all_concl = concl0 @ pulled_concl in
  let sep_prem_opt =
    try Some (Terms.unify ~use_quants:false empty_q prem_full)
    with Contradiction _ -> None in
  match sep_prem_opt with
  | None -> None
  | Some sep_prem0 ->
    let sep_concl0 =
      Terms.unify ~use_quants:false empty_q
        (subst_formula sep_prem0.cnj_typ all_concl) in
    let ex_ty_sb =
      VarMap.filter (fun v _ -> not (is_uni v)) sep_concl0.cnj_typ in
    let sep_prem, sep_concl =
      if VarMap.is_empty ex_ty_sb then sep_prem0, sep_concl0
      else
        match
          try Some (Terms.unify ~use_quants:false empty_q (subst_formula ex_ty_sb prem_full))
          with Contradiction _ -> None
        with
        | None -> sep_prem0, sep_concl0
        | Some sp ->
          sp, Terms.unify ~use_quants:false empty_q (subst_formula sp.cnj_typ all_concl) in
    let live_prem =
      (sep_prem.cnj_num = []
       || (Aux.is_right (NumLogic.satisfiable ~max_rows sep_prem.cnj_num)
           && NumLogic.satisfiable_sorted ~max_rows sep_prem.cnj_num))
      && (sep_prem.cnj_ord = []
          || Aux.is_right (OrderLogic.satisfiable ord_poset sep_prem.cnj_ord))
      && (sep_prem.cnj_lat = []
          || Aux.is_right (LatticeLogic.satisfiable lat_poset sep_prem.cnj_lat)) in
    if live_prem then Some (concl0, sep_prem, sep_concl) else None

let check_rigid_branches (q : Quantifier.t) ~max_rows ~integer_witnesses ~brs ~rol ~sol residual =
    let is_uni v = q.op.uni_v v in
    let is_linear_num = function
      | (NumDefs.Eq _ | NumDefs.Leq _) as a -> not (NumDefs.is_nonlinear_atom a)
      | NumDefs.Opti _ | NumDefs.Subopti _ -> false in
    (* Eliminate existentials before universals, and within each quantifier
       block eliminate [Num_sort] before [Int_sort] (matching [NumLogic.ml])
       so mixed equations like [2*y = i] resolve [y] into [i] instead of
       rewriting an integer parameter into a rational one. *)
    let num_cmp_v v1 v2 =
      if v1 = v2 then 0
      else
        let u1 = is_uni v1 and u2 = is_uni v2 in
        if u1 <> u2 then (if u1 then 1 else -1)
        else
          let n1 = var_sort v1 = Num_sort and n2 = var_sort v2 = Num_sort in
          if n1 <> n2 then (if n1 then -1 else 1)
          else compare v1 v2 in
    let num_cmp_w = NumLogic.order_rows num_cmp_v in
    let charge = NumLogic.row_charge (Some max_rows) in
    (* Narrow fail-closed integer-witness check on rigid branches:
       validate exact congruences only when an existential [Int_sort] witness
       is fixed by one pure-integer equation (with integer-coefficient
       existential shifts only) or bounded by parallel pure-integer universal
       bounds (or trivially inhabited by an exact integer endpoint or width >= 1).
       Any other existential [Int_sort] shape (non-parallel fractional bounds,
       real universals or real existentials in integer equations, coupled
       fractional integer equations, or conclusion extrema/nonlinear atoms over
       existential integers) needs [witnessed], and fails closed without it
       rather than accepting on rational reasoning alone. *)
    let check_int_divisibility ~witnessed ~lin_prem ~lin_concl ~extra_concl =
      let eqs, ineqs, _, _ =
        if lin_concl = [] then NumLogic.MonMap.empty, NumLogic.MonMap.empty, [], []
        else
          try
            NumLogic.solve ~round_int:true ~charge ~cnj:(lin_prem @ lin_concl)
              ~cmp_v:num_cmp_v ~cmp_w:num_cmp_w (fun _ -> false)
          with NumDefs.Projection_limit _ ->
            raise (NoAnswer (Num_sort, "Residual numeric constraint exceeded projection limit",
                             None, Terms.formula_loc (NumLogic.formula_of_sort lin_concl))) in
      let all_int_lin mons =
        List.for_all (function (NumLogic.V [v], _) -> var_sort v = Int_sort | _ -> false) mons in
      let all_int_uni mons =
        List.for_all (function
            | (NumLogic.V [v], _) -> is_uni v && var_sort v = Int_sort
            | _ -> false)
          mons in
      let is_exact_int_w (mons, _, _ as w) =
        all_int_lin mons
        && Num.eq_num (NumLogic.denom_w w) (Num.Int 1)
        && List.for_all (function
            | (NumLogic.V [v], c) -> is_uni v || Num.eq_num (Num.abs_num c) (Num.Int 1)
            | _ -> false) mons in
      let fail_unsupported lc =
        raise (NoAnswer (Num_sort,
                         "Residual integer witness constraint is outside supported congruence shapes",
                         None, lc)) in
      let need_witness k lc = if not (witnessed k) then fail_unsupported lc in
      let lcm_big a b =
        if Big_int.eq_big_int a Big_int.zero_big_int then b
        else if Big_int.eq_big_int b Big_int.zero_big_int then a
        else
          Big_int.mult_big_int
            (Big_int.div_big_int a (Big_int.gcd_big_int a b)) b in
      let check_congruence ~d ~max_r ~d_w lc =
        let ce_exists =
          try
            let d_rhs = NumLogic.expand_w d_w in
            let q_v = fresh_var Int_sort and r_v = fresh_var Int_sort in
            let d_q = NumLogic.expand_mon_term d (NumLogic.Coord.of_var q_v) in
            let max_r_t = NumLogic.expand_w ([], max_r, lc) in
            let ce =
              NumDefs.Eq (d_rhs, NumDefs.add d_q (NumDefs.Lin (1, 1, r_v)), lc)
              :: NumDefs.Leq (NumDefs.Cst (1, 1), NumDefs.Lin (1, 1, r_v), lc)
              :: NumDefs.Leq (NumDefs.Lin (1, 1, r_v), max_r_t, lc)
              :: lin_prem in
            NumLogic.satisfiable_sorted_charged ~charge ~on_limit:true ce
          with NumDefs.Coefficient_overflow _ | NumDefs.Projection_limit _ -> true in
        if ce_exists then
          raise (NoAnswer (Num_sort,
                           "Residual integer divisibility constraint not implied by branch premise",
                           None, lc)) in
      let same_mons_list m1 m2 =
        List.length m1 = List.length m2
        && List.for_all2 (fun (a, ca) (b, cb) -> a = b && Num.eq_num ca cb) m1 m2 in
      NumLogic.MonMap.iter (fun m (mons, cst, lc) ->
          match NumLogic.Coord.as_var m with
          | Some k when not (is_uni k) && var_sort k = Int_sort ->
            let uni_mons, ex_mons =
              List.partition (function (NumLogic.V [v], _) -> is_uni v | _ -> false) mons in
            if not (List.for_all (function (NumLogic.V [_], _) -> true | _ -> false) mons)
               || not (all_int_uni uni_mons)
               || not (List.for_all (function
                   | (NumLogic.V [v], c) -> var_sort v = Int_sort && Num.is_integer_num c
                   | _ -> false) ex_mons)
            then need_witness k lc else
            let w_uni = uni_mons, cst, lc in
            let d = NumLogic.denom_w w_uni in
            if Num.gt_num d (Num.Int 1) then
              let d_w = NumLogic.mult d w_uni in
              let max_r = Num.sub_num d (Num.Int 1) in
              check_congruence ~d ~max_r ~d_w lc
          | _ -> ())
        eqs;
      NumLogic.MonMap.iter (fun m (wl, wr) ->
          match NumLogic.Coord.as_var m with
          | Some k when not (is_uni k) && var_sort k = Int_sort ->
            NumLogic.CombMap.iter (fun mons_l (cst_l, lc_l) ->
                NumLogic.CombMap.iter (fun mons_r (cst_r, _lc_r) ->
                    let w_l = mons_l, cst_l, lc_l in
                    let w_r = mons_r, cst_r, lc_l in
                    if is_exact_int_w w_l || is_exact_int_w w_r then ()
                    else if same_mons_list mons_l mons_r && all_int_uni mons_l then (
                      let gap = Num.sub_num cst_r cst_l in
                      if Num.ge_num gap (Num.Int 1) then ()
                      else if Num.ge_num gap (Num.Int 0) then (
                        let d_l = Num.big_int_of_num (NumLogic.denom_w w_l) in
                        let d_r = Num.big_int_of_num (NumLogic.denom_w w_r) in
                        let d_num = Num.num_of_big_int (lcm_big d_l d_r) in
                        if Num.gt_num d_num (Num.Int 1) then
                          let c = Num.mult_num d_num gap in
                          let max_r = Num.sub_num (Num.sub_num d_num (Num.Int 1)) c in
                          if Num.ge_num max_r (Num.Int 1) then
                            let d_w = NumLogic.mult d_num w_l in
                            check_congruence ~d:d_num ~max_r ~d_w lc_l)
                      else need_witness k lc_l)
                    else need_witness k lc_l)
                  wr)
              wl
          | _ -> ())
        ineqs;
      (* For conclusion extrema mentioning an existential [Int_sort] witness
         (after substituting exact universal integer equations), allow only
         pure-[Int_sort] integer-constant arms with at most one existential
         integer variable and unit coefficient [+/-1]; fail closed on every
         other conclusion extremum (such as [n = min(2*k, 4*k)] or
         [0 = min(k + j, k - j)]). Nonlinear [Eq]/[Leq] conclusions stay
         outside this check as in round 1. *)
      let concl_extrema =
        List.filter (function NumDefs.Opti _ | NumDefs.Subopti _ -> true | _ -> false)
          extra_concl in
      if concl_extrema <> [] then (
        (* Substitute every solved existential equation (both [Num_sort] and
           [Int_sort], e.g. [x = 2*j + n] or [k = 2*j + n]) into conclusion
           extrema before checking [unit_int_arm]. Also compute connected
           components of existential variables across [lin_concl @ concl_extrema]
           and fail closed whenever a conclusion extremum lies in a component
           containing both an existential [Num_sort] and an existential
           [Int_sort] variable. *)
        let ex_eqs =
          NumLogic.MonMap.filter (fun m _ ->
              match NumLogic.Coord.as_var m with
              | Some v -> not (is_uni v)
              | None -> false)
            eqs in
        let ex_int_in_vs vs =
          VarSet.exists (fun v -> not (is_uni v) && var_sort v = Int_sort) vs in
        let ex_num_in_vs vs =
          VarSet.exists (fun v -> not (is_uni v) && var_sort v = Num_sort) vs in
        let uni_pinned =
          NumLogic.MonMap.fold (fun m (mons, _, _) acc ->
              match NumLogic.Coord.as_var m with
              | Some v when not (is_uni v)
                         && List.for_all (function (NumLogic.V [u], _) -> is_uni u | _ -> false) mons ->
                VarSet.add v acc
              | _ -> acc)
            eqs VarSet.empty in
        let ex_vars_of_atom a =
          VarSet.filter (fun v -> not (is_uni v) && not (VarSet.mem v uni_pinned))
            (NumDefs.fvs_atom a) in
        let all_concl_ex_atoms =
          List.map ex_vars_of_atom (lin_concl @ concl_extrema) in
        (* Check whether an allowed extremum witness [k] participates in any
           inequality in [ineqs] coupled to another existential variable with a
           non-unit coefficient, fractional constant, non-Int sort, or multiple
           other existentials. *)
        let coupled_ineq_unsupported k =
          let bad_bound (mons, cst) =
            let exs =
              List.filter (function (NumLogic.V [v], _) -> not (is_uni v) | _ -> false) mons in
            if exs = [] then false
            else
              not (Num.is_integer_num cst)
              || List.length exs > 1
              || not (List.for_all (function
                  | (NumLogic.V [v], c) when var_sort v = Int_sort && Num.is_integer_num c ->
                    is_uni v || Num.eq_num (Num.abs_num c) (Num.Int 1)
                  | _ -> false) mons) in
          let side_bad side =
            NumLogic.CombMap.exists (fun mons (cst, _) -> bad_bound (mons, cst)) side in
          let side_mentions_k_bad side =
            NumLogic.CombMap.exists (fun mons (cst, _) ->
                List.exists (function (NumLogic.V [v], _) -> v = k | _ -> false) mons
                && bad_bound (mons, cst))
              side in
          NumLogic.MonMap.exists (fun m (wl, wr) ->
              match NumLogic.Coord.as_var m with
              | Some v when v = k -> side_bad wl || side_bad wr
              | Some v when not (is_uni v) ->
                side_mentions_k_bad wl || side_mentions_k_bad wr
              | _ -> false)
            ineqs in
        let unit_int_arm (mons, cst, _) =
          Num.is_integer_num cst
          && List.for_all (function
              | (NumLogic.V [v], c) when var_sort v = Int_sort && Num.is_integer_num c ->
                is_uni v || (Num.eq_num (Num.abs_num c) (Num.Int 1)
                             && not (coupled_ineq_unsupported v))
              | _ -> false) mons
          && List.length
               (List.filter (function (NumLogic.V [v], _) -> not (is_uni v) | _ -> false) mons) <= 1 in
        List.iter (fun a ->
            let lc = Terms.formula_loc (NumLogic.formula_of_sort [a]) in
            let comp = component all_concl_ex_atoms (ex_vars_of_atom a) in
            if ex_num_in_vs comp && ex_int_in_vs comp then
              fail_unsupported lc;
            if NumDefs.is_nonlinear_atom a then (
              if ex_int_in_vs
                   (VarSet.filter (fun v -> not (NumLogic.MonMap.mem (NumLogic.Coord.of_var v) ex_eqs))
                      (NumDefs.fvs_atom a))
              then fail_unsupported lc)
            else
              match NumLogic.flatten ~cmp_v:num_cmp_v a with
              | NumLogic.Opti_w (w1, w2) | NumLogic.Subopti_w (w1, w2) ->
                let w1' = NumLogic.subst_w ~cmp_v:num_cmp_v ex_eqs w1 in
                let w2' = NumLogic.subst_w ~cmp_v:num_cmp_v ex_eqs w2 in
                if (ex_int_in_vs (NumLogic.fvs_w w1') || ex_int_in_vs (NumLogic.fvs_w w2'))
                   && not (unit_int_arm w1' && unit_int_arm w2')
                then fail_unsupported lc
              | _ -> ())
          concl_extrema) in
    let ord_poset = OrderDefs.current_order () in
    let lat_poset = LatticeDefs.current_lattice () in
    let branches = List.map (fun br ->
        lazy (live_branch q ~max_rows ~rol ~sol residual br)) brs in
    (* Whether [k] and the existential indices tied to it have values that meet
       every branch. A value serves all the branches that mention it, and it
       depends only on the indices around it. *)
    let witnessed =
      let answers = Hashtbl.create 4 in
      let decide k =
        let live = List.filter_map (fun branch ->
            Option.map (fun (_, sep_prem, sep_concl) ->
                List.filter is_linear_num sep_prem.cnj_num, sep_concl.cnj_num)
              (Lazy.force branch)) branches in
        let existentials a = VarSet.filter (fun v -> not (is_uni v)) (NumDefs.fvs_atom a) in
        let mentions vs a = not (VarSet.disjoint vs (NumDefs.fvs_atom a)) in
        let tied = List.concat_map (fun (_, concl) -> List.map existentials concl) live in
        let inner = component tied (VarSet.singleton k) in
        let around v =
          is_uni v && VarSet.for_all (Quantifier.upward_of q v) inner in
        (* Values that meet the conclusion meet the branch, whatever its premise
           says of them. *)
        let live = List.filter_map (fun (prem, concl) ->
            let prem = List.filter (fun a -> not (mentions inner a)) prem in
            match List.filter (mentions inner) concl with
            | [] -> None
            | concl -> Some (prem, concl)) live in
        let among prem a = List.exists (NumDefs.eq_atom a) prem in
        (* The values are built from the clauses, so the facts only have to
           hold. A premise of some clauses also selects the bounds to meet. *)
        let facts = match live with
          | [] -> []
          | (prem, _) :: rest ->
            List.filter (fun a -> List.for_all (fun (prem, _) -> among prem a) rest) prem in
        let clauses = List.concat_map (fun (prem, concl) ->
            let prem = List.filter (fun a ->
                not (among facts a) && VarSet.for_all around (NumDefs.fvs_atom a)) prem in
            List.map (fun a -> prem, a) concl) live in
        inner,
        List.for_all (fun (_, a) ->
            VarSet.for_all around (VarSet.diff (NumDefs.fvs_atom a) inner)) clauses
        && integer_witnesses ~facts ~inner clauses in
      fun k ->
        match Hashtbl.find_opt answers k with
        | Some answer -> answer
        | None ->
          let inner, answer = decide k in
          VarSet.iter (fun v -> Hashtbl.replace answers v answer) inner;
          answer in
    List.iter (fun branch ->
        match Lazy.force branch with
        | None -> ()
        | Some (concl0, sep_prem, sep_concl) ->
            let keep_vars =
              VarSet.filter is_uni
                (VarSet.union
                   (VarSet.union (NumDefs.fvs_formula sep_prem.cnj_num)
                      (NumDefs.fvs_formula sep_concl.cnj_num))
                   (VarSet.union
                      (VarSet.union (OrderDefs.fvs_formula sep_prem.cnj_ord)
                         (OrderDefs.fvs_formula sep_concl.cnj_ord))
                      (VarSet.union (LatticeDefs.fvs_formula sep_prem.cnj_lat)
                         (LatticeDefs.fvs_formula sep_concl.cnj_lat)))) in
            if sep_concl.cnj_ord <> [] then (
              let st_prem = OrderLogic.satisfiable_exn ord_poset sep_prem.cnj_ord in
              let st_concl =
                OrderLogic.satisfiable_exn ord_poset (sep_prem.cnj_ord @ sep_concl.cnj_ord) in
              if not (OrderLogic.implies_projected ~poset:ord_poset ~keep_vars st_prem st_concl)
              then
                raise (NoAnswer (Order_sort,
                                 "Residual order obligation has no witness under branch premise",
                                 None, OrderLogic.formula_loc sep_concl.cnj_ord)));
            if sep_concl.cnj_lat <> [] then (
              let st_prem = LatticeLogic.satisfiable_exn lat_poset sep_prem.cnj_lat in
              let st_concl = LatticeLogic.satisfiable_exn lat_poset sep_concl.cnj_lat in
              if not (LatticeLogic.implies_projected lat_poset ~keep_vars st_prem st_concl)
              then
                raise (NoAnswer (Lattice_sort,
                                 "Residual lattice obligation has no witness under branch premise",
                                 None, LatticeLogic.formula_loc sep_concl.cnj_lat)));
            if sep_concl.cnj_num <> [] then
              let lin_prem = List.filter is_linear_num sep_prem.cnj_num in
              let lin_concl = List.filter is_linear_num sep_concl.cnj_num in
              (* Inspect conclusion extrema from the branch's own obligation
                 [concl0] rather than solver-synthesized residual disjunctions
                 pulled from unrelated calls. *)
              let sep_direct =
                Terms.unify ~use_quants:false empty_q
                  (subst_formula sep_prem.cnj_typ concl0) in
              let extra_concl =
                List.filter (fun a -> not (is_linear_num a)) sep_direct.cnj_num in
              check_int_divisibility ~witnessed ~lin_prem ~lin_concl ~extra_concl)
      branches

let rec mentions_index = function
  | TCons (_, ts) -> List.exists mentions_index ts
  | Fun (a, b) -> mentions_index a || mentions_index b
  | t -> not (typ_is_type t)

(* A constructor can need an integer where the answer has a rational index: a
   branch then concludes [k = t] for an existential integer [k], and its
   premise lets [t] be a fraction. The indices to read as integers are those of
   the invariants and postconditions that such terms mention. Reading one as an
   integer puts the same demand on every call that instantiates it, and on every
   arm of its postcondition, so the set grows until each demand is met.

   A demand on parameters alone is met when it holds whatever the arguments
   are. The published scheme then quantifies [k] and states the parameters by
   it, as in [∀k. List (a, 1/2 k)] (see [Infer.restore_private_integers]). *)
let integer_indices (q : Quantifier.t) ~max_rows ~rigid_params ~brs ~rol ~sol residual =
  let bound answers = Problem.Pred.Map.fold (fun _ (vs, _) acc ->
      List.fold_left (fun acc v ->
          if var_sort v = Num_sort && not (VarSet.mem v rigid_params)
          then VarSet.add v acc else acc) acc vs) answers in
  let indices = bound sol (bound rol VarSet.empty) in
  if VarSet.is_empty indices then VarSet.empty else
  (* The names below serve the test alone, and must not shift later ones. *)
  preserving_fresh_ids @@ fun () ->
  let instance_of = Hashtbl.create 16 in
  Hashtbl.iter (fun _ -> VarMap.iter (fun index v ->
      if VarSet.mem index indices then Hashtbl.replace instance_of v index))
    q.b_renaming;
  let params = Quantifier.bparams q in
  let published = List.fold_left (fun acc b ->
      if q.is_chiK (q.find_chi b) then acc
      else VarSet.union acc (Hashtbl.find q.b_vs b)) VarSet.empty q.negbs in
  let given v = q.op.uni_v v || VarSet.mem v params in
  let charge = NumLogic.row_charge (Some max_rows) in
  let branches = List.filter_map (fun (br : Problem.raw_branch) ->
      match live_branch q ~max_rows ~rol ~sol residual br with
      | exception Contradiction _ -> None
      | None -> None
      | Some (concl0, prem, concl) ->
        let own = fvs_formula
            (subst_formula concl.cnj_typ (subst_formula prem.cnj_typ concl0)) in
        (* Whether the premise says more of an index than the invariant does. *)
        let conditional = List.exists (function
            | PredVarU _ -> false
            | Eqty (t1, t2, _) -> mentions_index t1 || mentions_index t2
            | _ -> true) br.prem in
        Some (conditional, own, prem.cnj_num, concl.cnj_num)) brs in
  let as_integer = Hashtbl.create 16 and named = Hashtbl.create 16 in
  let integer v =
    try Hashtbl.find as_integer v
    with Not_found ->
      let w = fresh_var Int_sort in
      Hashtbl.add as_integer v w; Hashtbl.add named w v; w in
  let original v = try Hashtbl.find named v with Not_found -> v in
  (* Eliminate the witnesses first. Then a premise states a rational index by
     integers where it can, and only the others are left to blame. *)
  let rank stated v =
    match given (original v) || VarSet.mem v stated, var_sort v with
    | false, Num_sort -> 0
    | false, _ -> 1
    | true, Num_sort -> if Hashtbl.mem instance_of v then 3 else 2
    | true, _ -> 4 in
  let linear a = not (NumDefs.is_nonlinear_atom a) in
  (* The rows [k = t] of the equations in [cnj], for the integer witnesses.
     A term leaves out what the bounds in [facts] fix. *)
  let witnessed ?(stated = VarSet.empty) ?(facts = []) cnj counts =
    let rank = rank stated in
    let cmp_v v w = compare (rank v, v) (rank w, w) in
    let cmp_w = NumLogic.order_rows cmp_v in
    let cnj =
      List.filter (function
          | NumDefs.Eq _ | NumDefs.Leq _ as a -> linear a
          | _ -> false) facts
      @ List.filter (function NumDefs.Eq _ as a -> linear a | _ -> false) cnj in
    match NumLogic.solve ~round_int:true ~charge ~cnj ~cmp_v ~cmp_w (fun _ -> false) with
    | exception Contradiction _ -> []
    | eqs, _, _, _ ->
      List.filter_map (fun (m, row) ->
          match NumLogic.Coord.as_var m with
          | Some k when rank k = 1 && counts k row -> Some (k, row)
          | _ -> None) (NumLogic.MonMap.bindings eqs) in
  (* Whether [t] can be a fraction. A rational variable that is left in [t]
     has no fixed value. Without one, a fraction is at least [step] away from
     any integer. *)
  let fraction_possible ~on_limit facts (_, _, loc as row) =
    VarSet.exists (fun v -> var_sort v = Num_sort) (NumLogic.fvs_w row)
    ||
    let t = NumLogic.expand_w row in
    let step = Num.div_num (Num.Int 1)
        (Num.max_num (Num.Int 2) (NumLogic.denom_w row)) in
    let below = NumLogic.Coord.of_var (fresh_var Int_sort) in
    let above c = NumLogic.expand_w ([below, Num.Int 1], c, loc) in
    NumLogic.satisfiable_sorted_charged ~charge ~on_limit
      (NumDefs.Leq (above step, t, loc)
       :: NumDefs.Leq (t, above (Num.sub_num (Num.Int 1) step), loc)
       :: facts) in
  (* The indices that each unmet demand mentions, with [integers] read as
     integers. A demand that the test cannot decide mentions none, so no set
     of integers meets it. *)
  let unmet integers =
    let renamed = Hashtbl.fold (fun v index acc ->
        if VarSet.mem index integers then VarMap.add v (integer v) acc else acc)
        instance_of VarMap.empty in
    let as_read = List.map (NumDefs.hvsubst_atom renamed) in
    let branches = List.map (fun (conditional, own, prem, concl) ->
        conditional, own, as_read prem, as_read concl) branches in
    (* The witnesses that the published scheme quantifies. *)
    let stated = List.concat_map (fun (conditional, own, _, concl) ->
        if conditional then [] else witnessed concl (fun k row ->
            VarSet.mem k own
            && VarSet.for_all (fun v -> VarSet.mem (original v) published)
              (NumLogic.fvs_w row))) branches in
    let own_stated = vars_of_list (List.map fst stated) in
    let stated = List.map (fun (k, (_, _, loc as row)) ->
        NumDefs.Eq (NumDefs.Lin (1, 1, k), NumLogic.expand_w row, loc)) stated in
    List.concat_map (fun (_, own, prem, concl) ->
        let facts = stated @ prem in
        witnessed ~stated:own_stated ~facts concl (fun k row ->
            VarSet.mem (original k) own
            && fraction_possible ~on_limit:true facts row)
        |> List.map (fun (_, row) ->
            if not (fraction_possible ~on_limit:false facts row) then VarSet.empty else
            VarSet.fold (fun v blamed ->
                match Hashtbl.find_opt instance_of v with
                | Some index when given v -> VarSet.add index blamed
                | _ -> blamed) (NumLogic.fvs_w row) VarSet.empty)) branches in
  let rec grow integers =
    match unmet integers with
    | [] -> integers
    | needs ->
      let blamed = List.fold_left VarSet.union integers needs in
      if VarSet.equal blamed integers then VarSet.empty else grow blamed in
  grow VarSet.empty

module Make (L : sig val sorts : Sort.packed list end) = struct
  module MS = Sorts.Make (L)

  let owner_predicate (q : Quantifier.t) b =
    PredVarU (q.find_chi b, TVar b, dummy_loc)

  let check_hidden_extrema_num (q : Quantifier.t) ~row_budget ~allow_export
      ~can_export ~rigid_params ~rigid_precond ~written ~(brs : Problem.raw_branch list) ~rol ~sol residual =
    let owners = List.filter (fun b -> not (q.is_chiK (q.find_chi b))) q.negbs in
    let owned b = Hashtbl.find q.b_vs b in
    let params = List.fold_left (fun vs b -> VarSet.union vs (owned b))
        VarSet.empty owners in
    let is_public v = VarSet.mem v params || q.uni_v v in
    let hidden a = VarSet.filter (fun v -> not (is_public v))
        (NumDefs.fvs_atom a) in
    let extremum = function
      | NumDefs.Opti _ | NumDefs.Subopti _ -> true | _ -> false in
    let rec group vs post rest =
      let joined, rest = List.partition
          (fun a -> not (VarSet.is_empty (VarSet.inter vs (hidden a)))) rest in
      if joined = [] then vs, post, rest
      else group (List.fold_left (fun vs a -> VarSet.union vs (hidden a)) vs joined)
          (joined @ post) rest in
    let instance b = Quantifier.sb_atom_pred q false rol sol (owner_predicate q b) in
    let invariant_of bs = (solve ~use_quants:false q.op (concat_map instance bs)).cnj_num in
    let solved_residual = solve ~use_quants:false q.op residual in
    let ty_res = to_formula solved_residual.cnj_typ in
    let residual = solved_residual.cnj_num in
    let align_written b =
      let solved = solve ~use_quants:false q.op (ty_res @ instance b) in
      let shape = subst_typ solved.cnj_typ (TVar b) in
      let interface = fvs_typ shape in
      let keep = VarSet.inter interface (owned b) in
      let pre = match written with
        | Some (id, ty, pre) when id = q.find_chi b ->
          let pre = (solve ~use_quants:false q.op
                       (Eqty (shape, ty, formula_loc pre) :: pre)).cnj_num in
          let _, _, pre = NumLogic.separate_subst q.op ~keep ~apply:true pre in
          pre
        | _ -> [] in
      keep, pre in
    let written_bounds_of =
      let table = Hashtbl.create 2 in
      fun b ->
        match Hashtbl.find_opt table b with
        | Some pre -> pre
        | None ->
          let pre =
            if written = None then []
            else
              try
                let keep, pre = align_written b in
                if pre = [] then []
                else
                  let extra_vs = VarSet.diff (NumDefs.fvs_formula pre) keep in
                  let pre =
                    if VarSet.is_empty extra_vs then pre
                    else
                      let sb = VarSet.fold (fun v m ->
                          VarMap.add v (freshen_var v) m) extra_vs VarMap.empty in
                      List.map (NumDefs.hvsubst_atom sb) pre in
                  (match NumLogic.satisfiable ~max_rows:row_budget
                           (invariant_of [b] @ pre) with
                   | Left _ -> []
                   | Right _ -> pre)
              with Contradiction _ | NumLogic.Projection_limit _ -> []
                 | NumDefs.Coefficient_overflow _ -> [] in
          Hashtbl.add table b pre;
          pre in
    let relevant_written seeds pre =
      let rec collect vs acc rest =
        let joined, rest = List.partition
            (fun a -> not (VarSet.is_empty (VarSet.inter vs (NumDefs.fvs_atom a)))) rest in
        if joined = [] then acc
        else
          let vs = List.fold_left (fun vs a ->
              VarSet.union vs (NumDefs.fvs_atom a)) vs joined in
          collect vs (joined @ acc) rest in
      let conn = collect seeds [] pre in
      if List.length (List.filter extremum conn) > hidden_extremum_budget then
        List.filter (fun a -> not (extremum a)) conn
      else conn in
    let rigid_bounds =
      if VarSet.is_empty rigid_params || rigid_precond = [] then []
      else
        try (solve ~use_quants:false q.op rigid_precond).cnj_num
        with Contradiction _ | NumLogic.Projection_limit _ -> [] in
    let owner_invariant keys =
      let matching = List.filter
          (fun b -> not (VarSet.is_empty (VarSet.inter keys (owned b)))) owners in
      let base = invariant_of matching in
      let seeds = VarSet.union keys (NumDefs.fvs_formula base) in
      let rigid_written =
        if rigid_bounds = [] || VarSet.is_empty (VarSet.inter seeds rigid_params) then []
        else relevant_written seeds rigid_bounds in
      base @ rigid_written @ concat_map (fun b -> relevant_written seeds (written_bounds_of b)) matching in
    let is_num_live prem_num =
      let adm = owner_invariant (NumDefs.fvs_formula prem_num) @ prem_num in
      Aux.is_right (NumLogic.satisfiable adm) in
    let num_eqs = List.filter (function NumDefs.Eq _ -> true | _ -> false) in
    let aliases = num_eqs residual in
    let numeric phi =
      try Some (solve ~use_quants:false q.op phi).cnj_num with Contradiction _ -> None in
    (* Shared lazy branch table preserving [Quantifier.sb_formula_pred] order,
       since [Quantifier.matchup_vars] mutates [q]. *)
    let clauses = lazy (
      let invariant =
        try Some (MS.satisfiable q MS.empty_state (concat_map instance owners))
        with Contradiction _ -> None in
      List.map (fun (br : Problem.raw_branch) ->
          let raw_prem = br.prem and concl = br.concl in
          let prem = Quantifier.sb_formula_pred q false rol sol raw_prem in
          let unconditional =
            match invariant with
            | None -> false
            | Some invariant ->
              try MS.implies q invariant prem
              with Contradiction _ -> false in
          raw_prem, prem, unconditional,
          Quantifier.sb_formula_pred q true rol sol concl) brs) in
    let ty_eqs = List.filter (function Eqty _ -> true | _ -> false) in
    let ty_vars_of a =
      VarSet.filter (fun v -> var_sort v = Type_sort) (fvs_atom a) in
    let outer_concls_of rows raw_prem =
      concat_map (fun (p, _, _, c) ->
          if subformula p raw_prem && not (subformula raw_prem p) then c else []) rows in
    let prem_solved_of rows raw_prem prem =
      try Some (solve ~use_quants:false q.op
                  (ty_res @ ty_eqs (outer_concls_of rows raw_prem) @ prem))
      with Contradiction _ -> None in
    let prem_num_of rows raw_prem prem =
      match prem_solved_of rows raw_prem prem with
      | None -> None
      | Some s -> Some s.cnj_num in
    let anchor_shared_ty ~public_vars new_ty_lists =
      let ty_counts = List.fold_left (fun acc new_ty ->
          let tvs = List.fold_left (fun s a ->
              VarSet.union s (ty_vars_of a)) VarSet.empty new_ty in
          VarSet.fold (fun v m ->
              let n = match VarMap.find_opt v m with Some n -> n | None -> 0 in
              VarMap.add v (n + 1) m) tvs acc)
        VarMap.empty new_ty_lists in
      let needs_anchor a =
        VarSet.exists (fun v ->
            (match VarMap.find_opt v ty_counts with Some n -> n >= 2 | None -> false) ||
            VarSet.exists (fun u -> q.cmp_v v u = Left_of) public_vars)
          (ty_vars_of a) in
      let kept_per_branch = List.map (List.filter needs_anchor) new_ty_lists in
      let kept_all = List.concat kept_per_branch in
      if kept_all = [] then
        Some (VarSet.empty, VarMap.empty, List.map (fun _ -> []) new_ty_lists)
      else
        try
          let base_ty = solved_residual.cnj_typ in
          let solved = solve ~use_quants:false q.op (ty_res @ kept_all) in
          let extra_req = ref VarSet.empty in
          let anchors = ref VarMap.empty in
          let anchored_eqs = VarMap.fold (fun a (t, loc) acc ->
              if VarMap.mem a base_ty then acc
              else
                let num_vs = VarSet.filter
                    (fun v -> is_numeric_sort (var_sort v)) (fvs_typ t) in
                let fresh_sb = VarSet.fold (fun v sb ->
                    let fv = freshen_var v in
                    extra_req := VarSet.add fv !extra_req;
                    anchors := VarMap.add fv a !anchors;
                    VarMap.add v (TVar fv, loc) sb) num_vs VarMap.empty in
                let t = if VarMap.is_empty fresh_sb then t
                  else subst_typ fresh_sb t in
                Eqty (TVar a, t, loc) :: acc) solved.cnj_typ [] in
          let anchored_sb =
            (solve ~use_quants:false q.op (ty_res @ anchored_eqs)).cnj_typ in
          let link_nums = List.map (fun kept ->
              if kept = [] then []
              else (solve ~use_quants:false ~sb:anchored_sb q.op kept).cnj_num)
            kept_per_branch in
          Some (!extra_req, !anchors, link_nums)
        with Contradiction _ -> None in
    let public_vars_of nums_of rows_used =
      let add_pub acc f =
        VarSet.union acc (VarSet.filter is_public (NumDefs.fvs_formula f)) in
      List.fold_left (fun acc ((_, _, prem_num, _, _) as row) ->
          add_pub (add_pub acc prem_num) (nums_of row))
        (add_pub VarSet.empty aliases) rows_used in
    let obligations = lazy (
      let rows = Lazy.force clauses in
      match numeric (concat_map (fun (_, _, u, c) -> if u then c else []) rows) with
      | None -> None
      | Some facts ->
        let live_rows = map_some (fun (raw_prem, prem, _, concl) ->
            match prem_solved_of rows raw_prem prem with
            | None -> None
            | Some solved_prem ->
              let prem_typ = solved_prem.cnj_typ in
              let concl_solved =
                if concl = [] then Some ([], [], [])
                else
                  let prem_only = match numeric (ty_res @ ty_eqs prem) with
                    | None -> [] | Some c -> c in
                  match solve ~use_quants:false ~sb:prem_typ q.op concl with
                  | exception Contradiction _ -> None
                  | full ->
                    let concl_num = List.filter (fun a ->
                        not (List.exists (NumDefs.eq_atom a) prem_only))
                      full.cnj_num in
                    let new_ty = VarMap.fold (fun a (t, loc) acc ->
                        if VarMap.mem a prem_typ then acc
                        else Eqty (TVar a, t, loc) :: acc) full.cnj_typ [] in
                    Some (full.cnj_num, concl_num, new_ty) in
              Some (raw_prem, prem, solved_prem.cnj_num, concl, concl_solved))
          rows in
        let build_with rows_used =
          let public_vars = public_vars_of (fun (_, _, _, _, cs) ->
              match cs with None -> [] | Some (full_num, _, _) -> full_num) rows_used in
          let new_ty_lists = List.map (fun (_, _, _, _, cs) ->
              match cs with None -> [] | Some (_, _, new_ty) -> new_ty) rows_used in
          match anchor_shared_ty ~public_vars new_ty_lists with
          | None -> None
          | Some (_, oblig_anchors, link_nums) ->
            let has_concl_contra = ref false in
            let all_l2_parts = ref [] in
            let branch_obligs =
              List.map2 (fun (raw_prem, prem, prem_num, concl, cs) link_num ->
                  let oblig_opt = match cs with
                    | None -> has_concl_contra := true; None
                    | Some (full_num, concl_num, new_ty) ->
                      all_l2_parts := (full_num @ link_num) :: !all_l2_parts;
                      Some (concl_num @ link_num, new_ty) in
                  raw_prem, prem, prem_num, concl, oblig_opt)
                rows_used link_nums in
            let all_l2 = List.concat (List.rev !all_l2_parts) in
            let all_rel = concat_map (fun (_, _, _, _, ob) ->
                match ob with None -> [] | Some (nums, _) -> nums) branch_obligs in
            Some (all_l2 @ aliases, all_rel @ aliases, oblig_anchors,
                  !has_concl_contra, branch_obligs, facts @ aliases) in
        match build_with live_rows with
        | Some _ as res -> res
        | None ->
          build_with (List.filter (fun (_, _, prem_num, _, _) -> is_num_live prem_num) live_rows)) in
    let scope_var anchors v =
      match VarMap.find_opt v anchors with Some a -> a | None -> v in
    let build_quant_prefix ~anchors ~all_keys ~all_witnesses =
      let univ_keys = VarSet.filter is_public all_keys in
      let non_pub_keys = VarSet.diff all_keys univ_keys in
      let inner, outer = VarSet.partition
          (fun w -> not (VarSet.exists (fun u -> q.cmp_v (scope_var anchors w) u = Left_of) univ_keys))
          all_witnesses in
      let promoted =
        (if VarSet.is_empty outer then [] else [NumQuery.Exists outer]) @
        (if VarSet.is_empty all_keys then [] else [NumQuery.Forall all_keys]) @
        (if VarSet.is_empty inner then [] else [NumQuery.Exists inner]) in
      if VarSet.is_empty all_witnesses || VarSet.is_empty univ_keys then
        promoted, promoted, inner
      else
        let by_after =
          VarSet.fold (fun w acc ->
              let sw = scope_var anchors w in
              let after = VarSet.filter (fun u -> q.cmp_v sw u = Left_of) univ_keys in
              let rec insert = function
                | [] -> [after, VarSet.singleton w]
                | (s, ws) :: rest when VarSet.equal s after -> (s, VarSet.add w ws) :: rest
                | item :: rest -> item :: insert rest in
              insert acc)
            all_witnesses [] in
        let groups = List.sort (fun (s1, _) (s2, _) ->
            compare (VarSet.cardinal s2) (VarSet.cardinal s1)) by_after in
        let rec is_nested = function
          | [] | [_] -> true
          | (s1, _) :: ((s2, _) :: _ as rest) ->
            VarSet.subset s2 s1 && is_nested rest in
        if not (is_nested groups) then promoted, promoted, inner
        else
          let push_forall vs acc =
            if VarSet.is_empty vs then acc else NumQuery.Forall vs :: acc in
          let push_exists vs acc =
            if VarSet.is_empty vs then acc else NumQuery.Exists vs :: acc in
          let rec build prev_keys acc = function
            | [] -> List.rev (push_forall (VarSet.union prev_keys non_pub_keys) acc)
            | [(s, ws)] when VarSet.is_empty s ->
              let acc = push_forall (VarSet.union prev_keys non_pub_keys) acc in
              List.rev (push_exists ws acc)
            | (s, ws) :: rest ->
              let slice = VarSet.diff prev_keys s in
              let acc = push_forall slice acc in
              let acc = push_exists ws acc in
              build s acc rest in
          build univ_keys [] groups, promoted, inner in
    let has_alternation prefix =
      let foralls = List.fold_left (fun n -> function
          | NumQuery.Forall _ -> n + 1 | NumQuery.Exists _ -> n) 0 prefix in
      foralls >= 2 in
    let with_owner_admission ?(dedup_extra = false) (witnesses_i, extra_admission, post_i) =
      let keys_i = VarSet.diff (NumDefs.fvs_formula post_i) witnesses_i in
      let base_keys_i = VarSet.union keys_i (NumDefs.fvs_formula extra_admission) in
      let owner_admission = owner_invariant base_keys_i in
      let extra_admission =
        if dedup_extra then
          List.filter (fun a -> not (List.exists (NumDefs.eq_atom a) owner_admission))
            extra_admission
        else extra_admission in
      witnesses_i, owner_admission @ extra_admission, post_i in
    let witness_vars clauses =
      List.fold_left (fun acc (ws, _, _) -> VarSet.union acc ws) VarSet.empty clauses in
    let admission_mentions_witness witnesses clauses =
      List.exists (fun (_, adm, _) ->
          not (VarSet.disjoint witnesses (NumDefs.fvs_formula adm))) clauses in
    let check_quantified_clauses ?(anchors = VarMap.empty) clauses_list =
      let all_witnesses = witness_vars clauses_list in
      if admission_mentions_witness all_witnesses clauses_list then Some false
      else if List.exists (fun (_, _, post_i) ->
          List.length (List.filter extremum post_i) > hidden_extremum_budget) clauses_list
      then None
      else
        let active = List.filter (fun (_, _, post_i) -> post_i <> []) clauses_list in
        if active = [] then Some true
        else
          let post_vars = List.fold_left (fun acc (_, _, p) ->
              VarSet.union acc (NumDefs.fvs_formula p)) VarSet.empty active in
          let active_witnesses = VarSet.inter all_witnesses post_vars in
          let all_keys = VarSet.diff
              (List.fold_left (fun acc (_, adm, p) ->
                   VarSet.union acc (VarSet.union (NumDefs.fvs_formula adm)
                                       (NumDefs.fvs_formula p)))
                 VarSet.empty active)
              active_witnesses in
          let exact, promoted, inner =
            build_quant_prefix ~anchors ~all_keys ~all_witnesses:active_witnesses in
          let run_qe prefix pairs =
            try Some (NumQuery.quantified_clauses_valid
                        ~max_rows:row_budget ~prefix pairs)
            with NumLogic.Projection_limit _ | NumLogic.Nonlinear_elimination -> None
               | NumDefs.Coefficient_overflow _ -> None in
          match active with
          | [_, admission, post] ->
            let fast =
              try Some (NumQuery.common_result_possible ~keys:all_keys
                          ~witnesses:inner ~admissions:[admission] ~post [])
              with NumLogic.Nonlinear_elimination -> None in
            if fast = Some true || not (has_alternation exact) then fast
            else run_qe exact [admission, post]
          | _ ->
            let pairs = List.map (fun (_, adm, post) -> adm, post) active in
            if has_alternation exact then
              match run_qe promoted pairs with
              | Some true -> Some true
              | Some false -> run_qe exact pairs
              | None -> None
            else run_qe exact pairs in
    let witnessed ?(anchors = VarMap.empty) ?(extra_admission = []) witnesses post =
      check_quantified_clauses ~anchors
        [with_owner_admission ~dedup_extra:true (witnesses, extra_admission, post)] in
    let outer_eq_subst rows raw_prem prem =
      let outer_concls = outer_concls_of rows raw_prem in
      match numeric (ty_res @ ty_eqs prem @ outer_concls) with
      | None -> VarMap.empty
      | Some outer_num ->
        let eqs = num_eqs outer_num in
        if eqs = [] then VarMap.empty
        else
          let keep = VarSet.filter is_public (NumDefs.fvs_formula eqs) in
          try
            let _, nsb, _ = NumLogic.separate_subst q.op ~keep ~apply:false eqs in
            nsb
          with Contradiction _ -> VarMap.empty in
    let check_branch_obligations oblig_anchors required branch_obligs =
      let rows = Lazy.force clauses in
      let relevant = List.filter (fun (_, _, _, concl, oblig_opt) ->
          if concl = [] then false else
          match oblig_opt with
          | None -> true
          | Some (nums, _) ->
            List.exists (fun a ->
                not (VarSet.is_empty (VarSet.inter required (hidden a)))) nums)
        branch_obligs in
      let relevant_live = List.filter
          (fun (_, _, prem_num, _, _) -> is_num_live prem_num) relevant in
      if relevant_live = [] then Some true
      else
        let required =
          VarSet.filter (fun v -> not (VarMap.mem v oblig_anchors)) required in
        let public_vars = public_vars_of (fun (_, _, _, _, oblig_opt) ->
            match oblig_opt with None -> [] | Some (nums, _) -> nums) relevant_live in
        let joint_ty_opt =
          let new_ty_lists = List.map (fun (_, _, _, _, oblig_opt) ->
              match oblig_opt with None -> [] | Some (_, new_ty) -> new_ty)
            relevant_live in
          anchor_shared_ty ~public_vars new_ty_lists in
        match joint_ty_opt with
        | None -> Some false
        | Some (extra_required, anchors, link_nums) ->
          let required = VarSet.union required extra_required in
          let relevant_with_links = List.combine relevant_live link_nums in
          let raw_clauses = List.map (fun ((raw_prem, prem, prem_num, _, _), _) ->
              let active_concl = concat_map (fun (p, _, _, c) ->
                  if subformula p raw_prem then c else []) rows in
              let active_links = concat_map (fun ((p, _, _, _, _), ln) ->
                  if subformula p raw_prem then ln else []) relevant_with_links in
              match numeric (ty_res @ ty_eqs prem @ active_concl) with
              | None ->
                let contra = [NumDefs.Leq (Cst (1, 1), Cst (0, 1), dummy_loc)] in
                raw_prem, prem_num, VarSet.empty, contra, VarMap.empty
              | Some concl_num ->
                let required_b, post_b, _ =
                  group required [] (concl_num @ active_links @ aliases) in
                let nsb =
                  VarMap.filter (fun v t ->
                      not (VarSet.exists (fun u -> q.cmp_v (scope_var anchors v) u = Left_of)
                             (NumDefs.fvs_term t)))
                    (outer_eq_subst rows raw_prem prem) in
                raw_prem, prem_num, required_b, post_b, nsb)
            relevant_with_links in
          let witness_counts = List.fold_left (fun acc (_, _, req_b, _, _) ->
              VarSet.fold (fun v m ->
                  let n = match VarMap.find_opt v m with Some n -> n | None -> 0 in
                  VarMap.add v (n + 1) m) req_b acc)
            VarMap.empty raw_clauses in
          let shared_witness v =
            match VarMap.find_opt v witness_counts with Some n -> n >= 2 | None -> false in
          let prepared = List.map (fun (raw_prem, prem_num, required_b, post_b, nsb) ->
              let subst = if VarMap.is_empty nsb then fun f -> f
                else List.map (NumDefs.nsubst_atom nsb) in
              let prem_num = subst prem_num in
              let kept_eqs = VarMap.fold (fun v t acc ->
                  if VarSet.mem v required_b && shared_witness v then
                    NumDefs.Eq (Lin (1, 1, v), t, dummy_loc) :: acc
                  else acc) nsb [] in
              let post_b = kept_eqs @ subst post_b in
              let required_b = VarSet.inter required_b (NumDefs.fvs_formula post_b) in
              raw_prem, with_owner_admission (required_b, prem_num, post_b))
            raw_clauses in
          let clauses_prepared = List.map snd prepared in
          let all_witnesses = witness_vars clauses_prepared in
          if admission_mentions_witness all_witnesses clauses_prepared then Some false
          else
            let is_chain = List.for_all (fun (p1, _) ->
                List.for_all (fun (p2, _) -> subformula p1 p2 || subformula p2 p1)
                  prepared) prepared in
            let has_outer_witness =
              match clauses_prepared with
              | [] | [_] -> false
              | _ ->
                let all_public = VarSet.filter is_public
                    (List.fold_left (fun acc (_, adm, post) ->
                         VarSet.union acc (VarSet.union (NumDefs.fvs_formula adm)
                                             (NumDefs.fvs_formula post)))
                       VarSet.empty clauses_prepared) in
                VarSet.exists (fun w ->
                    VarSet.exists (fun u -> q.cmp_v (scope_var anchors w) u = Left_of) all_public)
                  all_witnesses in
            if is_chain && not has_outer_witness then
              let combine acc verdict = match acc, verdict with
                | Some false, _ | _, Some false -> Some false
                | None, _ | _, None -> None
                | Some true, Some true -> Some true in
              List.fold_left (fun acc clause ->
                  if acc = Some false then acc
                  else combine acc (check_quantified_clauses ~anchors [clause]))
                (Some true) clauses_prepared
            else
              check_quantified_clauses ~anchors clauses_prepared in
    let keeps_live_branches cell =
      let rows = Lazy.force clauses in
      List.for_all (fun (raw_prem, prem, _, _) ->
          match prem_num_of rows raw_prem prem with
          | None -> true
          | Some prem_num ->
            let sb = outer_eq_subst rows raw_prem prem in
            let subst = List.map (NumDefs.nsubst_atom sb) in
            let prem_sub = subst prem_num in
            let cell_sub = subst cell in
            let seeds = VarSet.union (NumDefs.fvs_formula prem_sub)
                (NumDefs.fvs_formula cell_sub) in
            let owner_written = concat_map (fun b ->
                if List.exists (function PredVarU (_, TVar b', _) -> b' = b | _ -> false) raw_prem
                then relevant_written seeds (written_bounds_of b) else []) owners in
            match NumLogic.satisfiable (owner_written @ prem_sub) with
            | Left _ -> true
            | Right state ->
              match NumLogic.satisfiable ~state cell_sub with
              | Left _ -> false | Right _ -> true) rows in
    let exception No_export in
    let proposal witnesses post keys refusal =
      match List.filter (fun b -> VarSet.subset keys (owned b)) owners with
      | [b] when allow_export () ->
        (try
           let keep, written = align_written b in
           let base = invariant_of [b] in
           let admission = base @ written in
           let admitted_keys = VarSet.union keys (NumDefs.fvs_formula admission) in
           if not (VarSet.subset admitted_keys keep) ||
              not (VarSet.is_empty (VarSet.inter admitted_keys witnesses)) ||
              VarSet.exists (fun w ->
                  VarSet.exists (fun u -> q.cmp_v w u = Left_of) admitted_keys) witnesses
           then raise No_export;
           match NumQuery.project_single_cell ~max_rows:10000 ~vars:witnesses ~admission post with
           | Some cell ->
             let state = NumLogic.satisfiable_exn (base @ cell) in
             let cell = cell @ List.filter (fun a -> not (NumLogic.implies_cnj state [a])) written in
             if witnessed ~extra_admission:cell witnesses post <> Some true ||
                not (keeps_live_branches cell)
             then raise No_export;
             let renaming = Hashtbl.find q.b_renaming b in
             let inverse = VarSet.fold (fun v inverse ->
                 let formals = VarMap.filter (fun _ w -> v = w) renaming in
                 match VarSet.elements (varmap_domain formals) with
                 | [formal] -> VarMap.add v formal inverse
                 | [] when not (VarMap.mem v renaming) -> inverse
                 | _ -> raise No_export) (NumDefs.fvs_formula cell) VarMap.empty in
             let guard = List.map (NumDefs.hvsubst_atom inverse) cell in
             Some (Export { owner = b; guard; instantiated = cell; refusal })
           | _ -> None
         with No_export | NumLogic.Projection_limit _ | NumLogic.Nonlinear_elimination | Contradiction _ -> None
            | NumDefs.Coefficient_overflow _ -> None)
      | _ -> None in
    let exception Proposed of extremum_check in
    let rec check ~fallback replaced kept atoms =
      match List.find_opt
              (fun a -> (extremum a || not fallback) && not (VarSet.is_empty (hidden a)))
              atoms with
      | None -> replaced, kept @ atoms
      | Some seed ->
        let witnesses, post, rest = group (hidden seed) [] atoms in
        let keys = VarSet.diff (NumDefs.fvs_formula post) witnesses in
        let loc = match List.filter (fun l -> l <> dummy_loc)
                          (List.map NumDefs.atom_loc (seed :: post)) with
          | l :: _ -> l | [] -> dummy_loc in
        let fail msg = raise (Contradiction (Num_sort, msg, None, loc)) in
        let verdict = if VarSet.is_empty keys then Some true else witnessed witnesses post in
        let refuse () =
          let refusal = Contradiction (Num_sort, NumDefs.hidden_extremum_msg, None, loc) in
          match if fallback && can_export && verdict = Some false
                then proposal witnesses post keys refusal else None with
          | Some export -> raise (Proposed export)
          | None -> raise refusal in
        match verdict with
        | Some true -> check ~fallback replaced (post @ kept) rest
        | first ->
        match if fallback then Lazy.force obligations else None with
        | None ->
          if first = None then fail hidden_extremum_budget_msg else refuse ()
        | Some (all_l2, all_rel, oblig_anchors, has_concl_contra, branch_obligs, facts) ->
          let fallback_verdict =
            match if has_concl_contra then Some false
                  else
                    let req_l2, post_all, _ = group witnesses [] all_l2 in
                    witnessed ~anchors:oblig_anchors req_l2 post_all with
            | Some true -> Some true
            | Some false | None ->
              let required, _, _ = group witnesses [] all_rel in
              check_branch_obligations oblig_anchors required branch_obligs in
          match fallback_verdict with
          | Some true ->
            let _, facts, _ = group witnesses [] facts in
            check ~fallback true (facts @ kept) rest
          | None -> fail hidden_extremum_budget_msg
          | Some false -> refuse () in
    match check ~fallback:true false [] residual with
    | false, _ -> Covered None
    | true, replaced ->
      (* A replacement can join hidden-index groups that passed separately, so
         recheck the combined residual unconditionally before it reaches the
         negative branches. *)
      ignore (check ~fallback:false false [] replaced);
      Covered (Some replaced)
    | exception Proposed export -> export

  let check_hidden_extrema q ?(row_budget = default_hidden_extremum_rows)
      ?(allow_export = fun () -> true) ~can_export
      ?(rigid_params = VarSet.empty) ?(rigid_precond = [])
      ~written ~brs ~rol ~sol residual =
    match
      check_hidden_extrema_num q ~row_budget ~allow_export ~can_export
        ~rigid_params ~rigid_precond ~written ~brs ~rol ~sol residual
    with
    | Covered None -> Ok None
    | Covered (Some num_formula) -> Ok (Some (NumLogic.formula_of_sort num_formula))
    | Export proposal -> Error proposal

  let check_hidden_extrema_clauses ?(row_budget = default_hidden_extremum_rows)
      q_ops ~owners ~brs sol residual =
    let has_pred phi = List.exists (function
        | PredVarU _ | PredVarB _ -> true | _ -> false) phi in
    if List.exists (fun (prem, concl) -> has_pred prem || has_pred concl) brs then
      invalid_arg "SearchChecks.check_hidden_extrema_clauses: uninstantiated predicate variable";
    let q, _ = Quantifier.create q_ops in
    List.iter (fun (chi, b, params) ->
        q.add_bchi b chi ~posi:false ~chiK:false;
        let rvs = List.fold_left (fun acc v -> VarMap.add v v acc)
            VarMap.empty params in
        q.add_b_vs_of b rvs) owners;
    let brs = List.map (fun (prem, concl) ->
        { Problem.is_nonrec = true; prem; concl }) brs in
    match
      check_hidden_extrema_num q ~row_budget ~allow_export:(fun () -> false)
        ~can_export:false ~rigid_params:VarSet.empty ~rigid_precond:[]
        ~written:None ~brs ~rol:Problem.Pred.Map.empty ~sol residual
    with
    | Covered replaced -> replaced
    | Export _ -> assert false
end
