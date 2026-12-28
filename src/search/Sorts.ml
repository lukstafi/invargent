(** Cross-sort operations implemented as folds over a list of {!Sort.packed}
    modules (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Defs
open Terms
open Aux
open Problem

exception Inconsistent_proposal of sort * exn

type finite_snapshot = {
  rol : (int * formula) list;
  sol : (int * formula) list;
  discards : (sort * formula list) list;
}

type finite_history = finite_snapshot list

let empty_finite_history = []

module Make (L : sig val sorts : Sort.packed list end) = struct
  let empty_state : Sort.solver_state = {
    typ = VarMap.empty;
    sorts =
      List.map (fun (Sort.Sort (module S)) ->
          Sort.State ((module S), S.empty_state))
        L.sorts;
  }

  let make_cmps q_ops =
    List.map (fun (Sort.Sort (module S)) -> S.make_cmp q_ops) L.sorts

  let holds ?cmps (q : Quantifier.t) ~avs (st : Sort.solver_state) cnj =
    let sep = Terms.solve ~use_quants:true ~sb:st.typ q.op cnj in
    let cmps = match cmps with
      | Some cs -> cs
      | None -> List.map (fun _ -> None) st.sorts in
    let sorts = List.map2 (fun (Sort.State ((module S), s_st)) cmp_v ->
        let part = S.part sep in
        if part = [] then Sort.State ((module S), s_st)
        else Sort.State ((module S), S.holds ?cmp_v q.op avs s_st part))
        st.sorts cmps in
    { Sort.typ = sep.cnj_typ; sorts }

  let extend ?charge_label (st : Sort.solver_state) sep =
    let sorts = List.map (fun (Sort.State ((module S), s_st)) ->
        match S.satisfiable ?charge_label ~state:s_st (S.part sep) with
        | Aux.Right s_st' -> Sort.State ((module S), s_st')
        | Aux.Left exn -> raise exn)
        st.sorts in
    { Sort.typ = sep.cnj_typ; sorts }

  let solve_premise (q : Quantifier.t) (st : Sort.solver_state) cnj =
    (match List.find_opt (function CFalse _ -> true | _ -> false) cnj with
     | Some (CFalse lc) ->
       raise (Contradiction (Type_sort, "Contradiction from false premise", None, lc))
     | _ -> ());
    Terms.solve ~use_quants:false ~sb:st.typ q.op cnj

  let satisfiable ?charge_label q st cnj =
    extend ?charge_label st (solve_premise q st cnj)

  let replace_sort ~sort (st : Sort.solver_state) formula =
    let sorts = List.map (fun (Sort.State ((module S), s_st) as entry) ->
        if not (S.handles_sort sort) then entry
        else
          match S.satisfiable (S.sort_formula formula) with
          | Aux.Right s_st' -> Sort.State ((module S), s_st')
          | Aux.Left exn -> raise exn)
        st.sorts in
    { st with sorts }

  let implies (q : Quantifier.t) (st : Sort.solver_state) cnj =
    let sep = Terms.solve ~use_quants:false q.op (subst_formula st.typ cnj) in
    let res =
      Terms.solve ~use_quants:false ~sb:st.typ q.op (to_formula sep.cnj_typ) in
    VarMap.is_empty sep.cnj_typ
    && List.for_all (fun (Sort.State ((module S), s_st)) ->
        S.part res = [] && S.implies_cnj s_st (S.part sep))
      st.sorts

  let abductive_holds ?cmps (q : Quantifier.t) ~avs:_ ~bvs (st : Sort.solver_state) cnj =
    let sep = Terms.solve ~use_quants:true ~sb:st.typ q.op cnj in
    let cmps = match cmps with
      | Some cs -> cs
      | None -> List.map (fun _ -> None) st.sorts in
    let sorts, old_parts, more_parts =
      List.fold_right2
        (fun (Sort.State ((module S), s_st)) cmp_v (st_acc, old_acc, more_acc) ->
           let cnj_s = S.part sep in
           if cnj_s = [] then
             Sort.State ((module S), s_st) :: st_acc, old_acc, more_acc
           else
             let s_st', derived_s = S.abductive_holds ?cmp_v q.op ~bvs s_st cnj_s in
             let cnj_terms = S.formula_of_sort cnj_s in
             let derived_terms = S.formula_of_sort derived_s in
             let old_s, more_s =
               List.partition (fun c -> List.exists (Terms.eq_atom c) cnj_terms)
                 derived_terms in
             Sort.State ((module S), s_st') :: st_acc,
             old_s @ old_acc,
             more_s @ more_acc)
        st.sorts cmps ([], [], []) in
    { Sort.typ = sep.cnj_typ; sorts }, old_parts, more_parts

  let satisfiable_sorted sep =
    List.for_all (fun (Sort.Sort (module S)) ->
        let part = S.part sep in
        part = [] || S.satisfiable_sorted part) L.sorts

  let check_neg_clause (q : Quantifier.t) ans (cnj, loc) =
    if List.exists (function CFalse _ -> true | _ -> false) (ans @ cnj) then ()
    else
    try
      let sep = unify ~use_quants:false q.op (ans @ cnj) in
      let all_empty = List.for_all (fun (Sort.Sort (module S)) ->
          S.part sep = []) L.sorts in
      if all_empty then
        raise (NoAnswer (Type_sort, Problem.reachable_assert_msg, None, loc));
      if satisfiable_sorted sep then
        let blamed_sort =
          match List.find_opt (fun (Sort.Sort (module S)) ->
              S.part sep <> []) L.sorts with
          | Some (Sort.Sort (module S)) -> S.sort
          | None -> Type_sort in
        raise (NoAnswer (blamed_sort, Problem.reachable_assert_msg, None, loc))
    with Contradiction _ -> ()

  let separate_sep_subst ?(avoid = VarSet.empty) ?keep ?bvs
      ?(keep_uni = false) ?(keep_on_overflow = false) ~apply q sep =
    let filter sb =
      if keep_uni && VarSet.is_empty avoid then sb
      else
        VarMap.filter
          (fun v _ -> not (VarSet.mem v avoid) && (keep_uni || not (q.uni_v v)))
          sb in
    let sb_ty = filter sep.cnj_typ in
    let more_sb, rem_parts =
      List.fold_right (fun (Sort.Sort (module S)) (sb_acc, rem_acc) ->
          let part = S.part sep in
          let sb_s, rem_s =
            try
              S.separate_subst q ~avoid ?keep ~keep_uni ?bvs ~apply part
            with NumDefs.Coefficient_overflow _ when keep_on_overflow ->
              VarMap.empty, part in
          let sb_s = filter sb_s in
          varmap_merge sb_s sb_acc,
          S.formula_of_sort rem_s @ rem_acc)
        L.sorts (VarMap.empty, []) in
    let sb = update_sb ~more_sb sb_ty in
    sb, rem_parts @ subst_formula more_sb sep.cnj_so

  let separate_subst ?avoid ?keep ?bvs ?(keep_uni = false)
      ?(keep_on_overflow = false) ~apply q phi =
    separate_sep_subst ?avoid ?keep ?bvs ~keep_uni ~keep_on_overflow ~apply q
      (Terms.solve ~use_quants:false q phi)

  let strat (q : Quantifier.t) bvs b ans =
    let (_, ans_r), ans = fold_map
        (fun (pvs, ans_r) c ->
           let vs = VarSet.elements (VarSet.diff (fvs_atom c) pvs) in
           let vs = List.filter (fun v -> q.cmp_v b v = Left_of) vs in
           let loc = atom_loc c in
           let is_uni v = q.uni_v v && not (VarSet.mem v bvs) in
           if List.exists is_uni vs then (
             let bad = List.find is_uni vs in
             raise (NoAnswer
                      (var_sort bad, "Escaping universal variable",
                       Some (TVar b, TVar bad), loc)));
           let avs = List.map freshen_var vs in
           let ans_r =
             add_to_varmap
               (List.map2 (fun a v -> v, (TVar a, loc)) avs vs)
               ans_r in
           (VarSet.union pvs (vars_of_list vs), ans_r),
           (avs, subst_atom ans_r c))
        (VarSet.empty, VarMap.empty) ans in
    let avs, ans_l = List.split ans in
    List.concat avs, ans_l, ans_r

  let split ?(rigid_params = VarSet.empty) do_postcond ~avs ans ~bvs (q : Quantifier.t) =
    let cmp_v v1 v2 =
      let a = q.cmp_v v1 v2 in
      if a <> Same_quant then a
      else
        let c1 = VarSet.mem v1 q.allbvs
        and c2 = VarSet.mem v2 q.allbvs in
        if c1 && c2 then Same_quant
        else if c1 then Left_of
        else if c2 then Right_of
        else Same_quant in
    let negbs =
      if do_postcond then q.negbs
      else List.filter (fun b -> not (q.is_chiK (q.find_chi b))) q.negbs in
    let negbs = List.rev negbs in
    let rec loop ~context ~avs ~bvs ans discard sol =
      let ans0, ab_eqs = List.partition
          (function
            | Eqty (TVar a, TVar b, _)
              when not (q.uni_v a) && VarSet.mem b q.allbvs &&
                   cmp_v a b = Right_of -> false
            | Eqty (TVar b, TVar a, _)
              when not (q.uni_v a) && VarSet.mem b q.allbvs &&
                   cmp_v a b = Right_of -> false
            | _ -> true) ans in
      let ans_cand = List.map
          (fun b ->
             let xbvs = VarSet.add b (Hashtbl.find q.b_vs b) in
             let postcond = q.is_chiK (q.find_chi b) in
             let ans = List.filter
                 (fun c ->
                    let cvs = fvs_atom c in
                    let prim_constr_v = prim_constr_var c in
                    let xbvs_prim_constr =
                      match prim_constr_v with
                      | None -> false
                      | Some v -> VarSet.mem v xbvs in
                    VarSet.exists (fun cv -> VarSet.mem cv xbvs) cvs &&
                    VarSet.for_all
                      (fun cv ->
                         not (q.uni_v cv) || VarSet.mem cv xbvs ||
                         Some cv <> prim_constr_v &&
                         (if postcond || VarSet.mem cv bvs then
                            xbvs_prim_constr && (VarSet.mem cv bvs || VarSet.mem cv rigid_params) ||
                            q.cmp_v cv b = Left_of
                          else
                            (* A variable of an enclosing written type, or one
                               that an enclosing package or match arm opened
                               (#1290). The prefix also puts variables of
                               sibling definitions before [b], so its order
                               does not show what is in scope. *)
                            Quantifier.upward_of q cv b))
                      cvs)
                 ans0 in
             b, ans)
          negbs in
      let init_res = List.filter
          (fun c -> not (List.exists (List.memq c % snd) ans_cand)) ans0 in
      (* Share one per-sort variable order across this pass's [holds] and
         per-atom [abductive_holds] calls; [q.add_b_vs_of] only runs after. *)
      let cmps = make_cmps q.op in
      let avs_rigid = VarSet.union avs rigid_params in
      let bvs_rigid = VarSet.union bvs rigid_params in
      let init_state =
        try holds ~cmps q ~avs:avs_rigid empty_state init_res
        with Contradiction _ as e -> raise (convert e) in
      let (context, _, ans_res), ans_ps_and_more =
        fold_map
          (fun acc (b, ans) ->
             let acc, pairs =
               fold_map
                 (fun (context, state, ans_res) c ->
                    try
                      let state', old_ans, more_ans =
                        abductive_holds ~cmps q ~avs:avs_rigid ~bvs:bvs_rigid state [c] in
                      let more_ans =
                        List.filter (fun a -> not (implies q context [a]))
                          more_ans in
                      let context = satisfiable q context old_ans in
                      let ans_res =
                        if old_ans = [] then c :: ans_res else ans_res in
                      (context, state', ans_res), (old_ans, more_ans)
                    with Contradiction _ ->
                      let context = satisfiable q context [c] in
                      (context, state, ans_res), ([c], []))
                 acc ans in
             let old_l, more_l = List.split pairs in
             acc, ((b, List.concat old_l), List.concat more_l))
          (context, init_state, init_res) ans_cand in
      let ans_ps, more_ans = List.split ans_ps_and_more in
      let more_ans = List.concat more_ans in
      let ans_res = more_ans @ ans_res in
      let more_discard = concat_map snd ans_ps in
      let bvs, ans_strat =
        fold_map
          (fun bvs (b, ans_p) ->
             let avs_p, ans_l, ans_r = strat q bvs b ans_p in
             q.add_b_vs_of b (varmap_of_assoc (List.map (fun v -> v, v) avs_p));
             let bvs = add_vars avs_p bvs in
             let ans0 = List.assoc b sol in
             let ans = ans0 @ ans_l in
             let avs0 = VarSet.inter avs (fvs_formula ans) in
             let avs_b = VarSet.union avs0 (vars_of_list avs_p) in
             bvs, ((b, avs_b), (b, ans), (avs_p, ans_r)))
          bvs ans_ps in
      let avss, sol', more = split3 ans_strat in
      let nvs = List.fold_left
          (fun acc (_, bvs_i) -> VarSet.union acc bvs_i) VarSet.empty avss in
      let _, ans_rs = List.split more in
      let avss = List.map
          (fun (b, avs_b) ->
             let lbs = List.filter
                 (fun b' -> q.cmp_v b b' = Right_of) negbs in
             let uvs = List.fold_left VarSet.union VarSet.empty
                 (List.map (flip List.assoc avss) lbs) in
             VarSet.diff avs_b uvs)
          avss in
      let ans_p = varmap_concat ans_rs in
      let ans_res = to_formula ans_p @ subst_formula ans_p ans_res in
      let avsl = List.map VarSet.elements avss in
      let ans_res = ab_eqs @ ans_res in
      if not (VarSet.is_empty nvs) || more_ans <> [] then
        let avs = VarSet.diff avs
            (List.fold_left VarSet.union VarSet.empty avss) in
        let ans_res', discard', sol' =
          loop ~context ~avs ~bvs ans_res (more_discard @ discard) sol' in
        ans_res', discard',
        List.map2
          (fun avs_i (b, (avs', ans')) -> b, (avs_i @ avs', ans')) avsl sol'
      else
        ans_res, more_discard @ discard,
        List.map2 (fun avs_i (b, ans_i) -> b, (avs_i, ans_i)) avsl sol' in
    let solT = List.map (fun b -> b, []) negbs in
    loop ~context:empty_state ~avs:(vars_of_list avs) ~bvs ans [] solT

  let simplify q_ops ~bvs ?keepvs ?guard ?initstep (vs, cnj) =
    let vs = vars_of_list vs in
    let cmp_v v1 v2 =
      let c1 = VarSet.mem v1 vs and c2 = VarSet.mem v2 vs in
      if c1 && c2 then Same_params
      else if c1 then Right_of
      else if c2 then Left_of
      else q_ops.Defs.cmp_v v1 v2 in
    let q = { q_ops with cmp_v } in
    let sep = unify ~use_quants:false q cnj in
    let ty_ans = sep.cnj_typ in
    let sb, ty_ans = VarMap.partition
        (fun v -> function
          | (TVar v2, _)
            when q_ops.cmp_v v v2 = Same_params &&
                 (VarSet.mem v vs || VarSet.mem v2 vs) &&
                 not (VarSet.mem v vs && VarSet.mem v2 vs) -> true
          | _ -> false) ty_ans in
    let sb = List.map
        (function
          | v, (TVar v2, _) as sv
            when q_ops.cmp_v v v2 = Same_params &&
                 VarSet.mem v2 vs &&
                 not (VarSet.mem v vs) -> sv
          | v, (TVar v2, lc) -> v2, (TVar v, lc)
          | _ -> assert false)
        (varmap_to_assoc sb) in
    let sb = varmap_of_assoc sb in
    let ty_ans = subst_sb ~sb ty_ans in
    let ty_sb, ty_ans = VarMap.partition
        (fun v -> function
          | (TVar v2, _)
            when VarSet.mem v vs && VarSet.mem v2 vs && v < v2 -> true
          | _ -> false) ty_ans in
    let ty_sb = List.map
        (function
          | v, (TVar v2, lc) -> v2, (TVar v, lc)
          | _ -> assert false)
        (varmap_to_assoc ty_sb) in
    let ty_sb = varmap_of_assoc ty_sb in
    let ty_ans = update_sb ~more_sb:ty_sb ty_ans in
    let ty_ans, keepvs' =
      match keepvs with
      | None -> ty_ans, VarSet.empty
      | Some keepvs ->
        VarMap.filter (fun v _ -> VarSet.mem v keepvs) ty_ans, keepvs in
    let guard_sep = map_opt guard sep_formulas in
    let localvs =
      match initstep with
      | None | Some true -> None
      | Some false -> Some vs in
    let keep_for_sep = VarSet.diff keepvs' vs in
    (* Only [vs] can be eliminated. An equation that binds any other variable
       constrains that variable, so it stays in the answer (#1235). *)
    let outer = VarSet.diff (fvs_formula cnj) vs in
    let alien_sb, surviving, sort_atoms =
      List.fold_right
        (fun (Sort.Sort (module S)) (sb_acc, surv_acc, atoms_acc) ->
           let s_sb, s_ans =
             S.separate_subst q ~avoid:outer ~keep:keep_for_sep ~bvs ~no_csts:true
               ~apply:true (S.part sep) in
           let guard_s = map_opt guard_sep S.part in
           let s_surv, s_ans' =
             S.simplify q ?keepvs ?localvs ?guard:guard_s VarSet.empty s_ans in
           varmap_merge s_sb sb_acc,
           s_surv @ surv_acc,
           S.formula_of_sort s_ans' @ atoms_acc)
        L.sorts (VarMap.empty, [], []) in
    let ty_ans = subst_sb ~sb:alien_sb ty_ans in
    let ty_sb, ty_ans =
      match keepvs with
      | Some keepvs ->
        VarMap.partition
          (fun v _ -> VarSet.mem v vs || not (VarSet.mem v keepvs)) ty_ans
      | None ->
        VarMap.partition (fun v _ -> VarSet.mem v vs) ty_ans in
    let ans = to_formula ty_ans @ sort_atoms in
    let vs = VarSet.inter (add_vars surviving vs) (fvs_formula ans) in
    varmap_merge ty_sb alien_sb, (vs, ans)

  let converge q_ops ~occupied ~fresh ~initstep ?guard ~branches ~check_only
      ~recover_caps (vs1, cnj1) (vs2, cnj2) =
    let sep1 =
      try unify ~use_quants:false q_ops cnj1
      with Contradiction (sort, _, _, _) as exn ->
        raise (Inconsistent_proposal (sort, exn)) in
    let sep2 = unify ~use_quants:false q_ops cnj2 in
    let recover_param c_ty cnj =
      try
        match
          List.find
            (function Eqty (t1, t2, _) -> t1 = tdelta' || t2 = tdelta'
                    | _ -> false) cnj
        with
        | Eqty (TVar v, tpar, lc) when v = delta' ->
          tpar, lc, VarMap.remove delta' c_ty
        | Eqty (tpar, TVar v, lc) when v = delta' ->
          tpar, lc, VarMap.remove delta' c_ty
        | _ -> assert false
      with Not_found -> TCons (tuple, []), dummy_loc, c_ty in
    let tpar_old, _, c1_ty = recover_param sep1.cnj_typ cnj1 in
    let tpar_new, lc_new, c2_ty = recover_param sep2.cnj_typ cnj2 in
    assert (sep1.cnj_so = []);
    assert (sep2.cnj_so = []);
    let pms_old = fvs_typ tpar_old and pms_new = fvs_typ tpar_new in
    let vs_old = VarSet.diff (vars_of_list vs1) pms_old in
    let vs_new = VarSet.diff (VarSet.inter fresh (vars_of_list vs2)) pms_new in
    let pair old_v new_v (used, names as acc) =
      if var_sort old_v = var_sort new_v &&
         VarSet.mem old_v vs_old && VarSet.mem new_v vs_new &&
         not (VarSet.mem old_v used || VarMap.mem new_v names)
      then VarSet.add old_v used, VarMap.add new_v old_v names
      else acc in
    (* Witness-naming heuristics stay over the shared sort term constructors;
       they are the one remaining sort case analysis in [Sorts]. *)
    let rec match_types old_ty new_ty acc =
      match old_ty, new_ty with
      | TVar v, TVar w when var_sort v = var_sort w -> pair v w acc
      | TVar v, Alien (Num_term (NumDefs.Lin (a, b, w)))
        when is_numeric_sort (var_sort v) && a = b -> pair v w acc
      | Alien (Num_term (NumDefs.Lin (a, b, v))), TVar w
        when is_numeric_sort (var_sort w) && a = b -> pair v w acc
      | Alien (Num_term (NumDefs.Lin (a, b, v))),
        Alien (Num_term (NumDefs.Lin (c, d, w)))
        when a <> 0 && c <> 0
             && NumDefs.equal_ratio (NumDefs.ratio_of_pair a b)
                  (NumDefs.ratio_of_pair c d) -> pair v w acc
      | TVar v, Alien (Order_term (OrderDefs.OVar w))
        when var_sort v = Order_sort -> pair v w acc
      | Alien (Order_term (OrderDefs.OVar v)), TVar w
        when var_sort w = Order_sort -> pair v w acc
      | Alien (Order_term (OrderDefs.OVar v)),
        Alien (Order_term (OrderDefs.OVar w)) -> pair v w acc
      | TVar v, Alien (Lattice_term (LatticeDefs.LVar w))
        when var_sort v = Lattice_sort -> pair v w acc
      | Alien (Lattice_term (LatticeDefs.LVar v)), TVar w
        when var_sort w = Lattice_sort -> pair v w acc
      | Alien (Lattice_term (LatticeDefs.LVar v)),
        Alien (Lattice_term (LatticeDefs.LVar w)) -> pair v w acc
      | TCons (f, xs), TCons (g, ys)
        when f = g && List.length xs = List.length ys ->
        List.fold_left2 (fun acc x y -> match_types x y acc) acc xs ys
      | Fun (x, y), Fun (x', y') -> match_types y y' (match_types x x' acc)
      | _ -> acc in
    let match_bindings compare_values old_map new_map acc =
      VarMap.fold (fun v value acc ->
          if VarMap.mem v old_map then
            compare_values (VarMap.find v old_map) value acc
          else acc) new_map acc in
    let acc = match_bindings (fun (t, _) (u, _) -> match_types t u) c1_ty c2_ty
        (VarSet.union occupied (fvs_formula cnj2), VarMap.empty) in
    let outer_equations locals atoms =
      varmap_of_assoc (map_some NumDefs.(function
        | Eq (Lin (a, b, v), Lin (c, d, w), _) when a <> 0 && c <> 0 ->
          let ratio = div_ratio (ratio_of_pair c d) (ratio_of_pair a b) in
          if VarSet.mem w locals && not (VarSet.mem v locals) then
            Some (v, (ratio, w))
          else if VarSet.mem v locals && not (VarSet.mem w locals) then
            Some (w, (inv_ratio ratio, v))
          else None
        | _ -> None) atoms) in
    let _, names = match_bindings
        (fun (a, v) (b, w) acc ->
           if NumDefs.equal_ratio a b then pair v w acc else acc)
        (outer_equations (vars_of_list vs1) sep1.cnj_num)
        (outer_equations (vars_of_list vs2) sep2.cnj_num) acc in
    let rename v = try VarMap.find v names with Not_found -> v in
    let c2_ty = VarMap.fold (fun v (t, loc) sb ->
        VarMap.add (rename v) (hvsubst_typ names t, loc) sb)
        c2_ty VarMap.empty in
    let vs2 = vars_of_list (List.map rename vs2) in
    let localvs = VarSet.diff vs2 pms_new in
    let guard_sep = map_opt guard sep_formulas in
    let public_vars types params =
      VarSet.union (fvs_typ params) (fvs_typ (subst_typ types tdelta)) in
    let interface =
      VarSet.inter (public_vars c1_ty tpar_old) (public_vars c2_ty tpar_new) in
    let branch_seps = lazy (List.map sep_formulas branches) in
    let sort_atoms =
      concat_map (fun (Sort.Sort (module S)) ->
          let c1_s = S.part sep1 in
          let c2_s = S.hvsubst_formula names (S.part sep2) in
          let guard_s = map_opt guard_sep S.part in
          let c_s =
            if check_only then
              S.prune_redundant q_ops ~localvs ?guard:guard_s ~initstep c2_s
            else
              let s_branches =
                List.map (fun bsep -> S.hvsubst_formula names (S.part bsep))
                  (Lazy.force branch_seps) in
              S.converge q_ops ~recover_caps ~localvs ?guard:guard_s
                ~suppliers:(interface, s_branches) ~initstep c1_s c2_s in
          S.formula_of_sort c_s)
        L.sorts in
    let res = to_formula c2_ty @ sort_atoms in
    let res_vs = fvs_formula res in
    let res_pms = VarSet.elements (VarSet.inter pms_new res_vs) in
    let res_tpar = TCons (tuple, List.map (fun v -> TVar v) res_pms) in
    names, res_tpar,
    (VarSet.elements (VarSet.inter res_vs vs2),
     Eqty (tdelta', res_tpar, lc_new) :: res)

  let finite_sorts_of_list () =
    List.filter (fun (Sort.Sort (module S)) -> S.finite_equiv <> None) L.sorts

  let pure_finite_parts ~enabled ~dissoc_abdsj ~dropped_from_sol
      ~rol1 ~rol2 ~sol1 ~sol2 =
    if not enabled || dissoc_abdsj || dropped_from_sol then None
    else
      let finite_sorts = finite_sorts_of_list () in
      if finite_sorts = [] then None
      else
        let is_finite_atom a =
          let s = atom_sort a in
          List.exists (fun (Sort.Sort (module S)) -> S.handles_sort s)
            finite_sorts in
        let non_finite_part phi =
          List.filter (fun a -> not (is_finite_atom a)) phi in
        let map_pair_for_all f m2 m1 =
          let b2 = Pred.Map.bindings m2 and b1 = Pred.Map.bindings m1 in
          List.length b2 = List.length b1 &&
          List.for_all2 (fun (p2, (_, a2)) (p1, (_, a1)) ->
              Pred.equal p2 p1 && f a2 a1) b2 b1 in
        let non_fin_same_sol =
          map_pair_for_all (fun a2 a1 ->
              subformula (non_finite_part a2) (non_finite_part a1))
            sol2 sol1 in
        let non_fin_same_rol =
          map_pair_for_all (fun a2 a1 ->
              let n1 = non_finite_part a1 and n2 = non_finite_part a2 in
              subformula n2 n1 && subformula n1 n2)
            rol2 rol1 in
        if not (non_fin_same_sol && non_fin_same_rol) then None
        else
          let has_atoms =
            List.exists (fun (Sort.Sort (module S)) ->
                Pred.Map.exists (fun _ (_, a) -> S.sort_formula a <> []) rol2 ||
                Pred.Map.exists (fun _ (_, a) -> S.sort_formula a <> []) sol2)
              finite_sorts in
          if not has_atoms then None else Some finite_sorts

  let is_pure_finite_step ~enabled ~dissoc_abdsj ~dropped_from_sol
      ~rol1 ~rol2 ~sol1 ~sol2 =
    pure_finite_parts ~enabled ~dissoc_abdsj ~dropped_from_sol
      ~rol1 ~rol2 ~sol1 ~sol2 <> None

  let has_new_finite_discard ~sort ~prev ~next =
    match
      List.find_opt
        (fun (Sort.Sort (module S)) ->
           S.handles_sort sort && S.finite_equiv <> None)
        L.sorts
    with
    | None -> false
    | Some (Sort.Sort (module S)) ->
      match S.finite_equiv with
      | None -> false
      | Some eq ->
        let prev_s = List.map S.sort_formula prev in
        let next_s = List.map S.sort_formula next in
        List.exists (fun f -> not (List.exists (eq f) prev_s)) next_s

  let pure_finite_progress ~enabled ~history ~dissoc_abdsj ~dropped_from_sol
      ~rol1 ~rol2 ~sol1 ~sol2 ~sort_discards =
    match
      pure_finite_parts ~enabled ~dissoc_abdsj ~dropped_from_sol
        ~rol1 ~rol2 ~sol1 ~sol2
    with
    | None -> false, history
    | Some finite_sorts ->
      let snap = {
        rol = List.map (fun (p, (_, a)) -> Pred.id p, a)
            (Pred.Map.bindings rol2);
        sol = List.map (fun (p, (_, a)) -> Pred.id p, a)
            (Pred.Map.bindings sol2);
        discards = List.map (fun (Sort.Sort (module S)) ->
            S.sort, sort_discards S.sort) finite_sorts;
      } in
      let equiv_terms (Sort.Sort (module S)) f1 f2 =
        match S.finite_equiv with
        | None -> true
        | Some eq -> eq (S.sort_formula f1) (S.sort_formula f2) in
      let same_list s_mod r1 r2 =
        List.length r1 = List.length r2 &&
        List.for_all2 (fun (i1, f1) (i2, f2) ->
            i1 = i2 && equiv_terms s_mod f1 f2) r1 r2 in
      let same_discards s_mod d1 d2 =
        List.for_all (fun f1 -> List.exists (equiv_terms s_mod f1) d2) d1 &&
        List.for_all (fun f2 -> List.exists (equiv_terms s_mod f2) d1) d2 in
      let same_snap a b =
        List.for_all (fun (Sort.Sort (module S) as s_mod) ->
            let d1 = List.assoc S.sort a.discards
            and d2 = List.assoc S.sort b.discards in
            same_discards s_mod d1 d2 &&
            same_list s_mod a.rol b.rol &&
            same_list s_mod a.sol b.sol)
          finite_sorts in
      if List.exists (same_snap snap) history then false, history
      else true, snap :: history
end
