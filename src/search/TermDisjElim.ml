(** Disjunction elimination for terms with indexed arguments.
    Released under the GNU General Public Licence (version 2 or higher).
    (C) Lukasz Stafiniak 2013–2026. *)

open Defs
open Terms
open Aux

let antiunif ~more_existential q ~bvs ts =
  let is_uni =
    if more_existential then q.uni_v
    else (fun v -> q.uni_v v && not (VarSet.mem v bvs)) in
  let rec aux usb gsb = function
    | [] -> assert false
    | t::ts when List.for_all ((=) t) ts-> [], t, usb, gsb
    | TCons (n, t1s)::ts when List.for_all
          (function TCons (n2, _) when n2=n -> true | _ -> false) ts ->
      let vs, ss, usb, gsb = auxn usb gsb
          (t1s::List.map
               (function TCons (_, tks) -> tks | _ -> assert false) ts) in
      vs, TCons (n, ss), usb, gsb
    | Fun (t1, t2)::ts when List.for_all
          (function Fun _ -> true | _ -> false) ts ->
      let vs1, s1, usb, gsb = aux usb gsb
          (t1::List.map
               (function Fun (tk1, _) -> tk1 | _ -> assert false) ts) in
      let vs2, s2, usb, gsb = aux usb gsb
          (t2::List.map
               (function Fun (_, tk2) -> tk2 | _ -> assert false) ts) in
      vs1 @ vs2, Fun (s1, s2), usb, gsb
    | t::_ as ts when not (typ_is_type t) ->
      let sort =
        if typ_sort t = Int_sort && List.exists (fun u -> typ_sort u = Num_sort) ts
        then Num_sort else typ_sort t in
      let x = fresh_var sort in

      [x], TVar x, usb, (ts, x)::gsb
    | t::_ as ts ->
      try [], TVar (List.assoc ts gsb), usb, gsb
      with Not_found ->
        let n =
          find_map (function TCons (n, _) -> Some n | _ -> None) ts in
        let tn =
          try Some (List.find (function TCons _ -> true | _ -> false) ts)
          with Not_found -> None in
        let b = find_map
            (function TVar v when is_uni v -> Some v | _ -> None)
            ts in
        if n <> None && List.for_all
             (function TCons _ as t2 when Some t2=tn -> true
                     | TVar v -> not (is_uni v) | _ -> false) ts
        then
          let t = unsome tn in
          let more_sb = map_some
            (function
              | TVar v -> Some (v, (t, dummy_loc))
              | _ -> None)
            ts in
          let more_sb = varmap_of_assoc more_sb in
          let usb = update_sb ~more_sb usb in
          [], t, usb, gsb
        else if n <> None && List.for_all
             (function TCons (n2, _) when Some n2=n -> true
                     | TVar v -> not (is_uni v) | _ -> false) ts
        then
          let n, args = unsome
              (find_map (function TCons (n, a) -> Some (n,a)
                                | _ -> None) ts) in
          let usb, avs = List.fold_left
              (fun (sb, avs as acc) -> function
                 | TVar v ->
                   let vs = List.map
                       (fun t -> fresh_var (typ_sort t)) args in
                   let t = TCons (n, List.map (fun v->TVar v) vs) in
                   let usb =
                     update_sb
                       ~more_sb:(VarMap.singleton v (t, dummy_loc))
                       usb in
                   let avs = vs @ avs in
                   usb, avs
                 | _ -> acc)
              (usb, []) ts in
          let ts = List.map (subst_typ usb) ts in
          let vs', g, usb, gsb = aux usb gsb ts in
          avs @ vs', g, usb, gsb
        else if n = None && not more_existential &&
                (b = None && List.for_all
                  (function TVar v -> not (is_uni v) | _ -> false) ts
                 || List.for_all
                  (function TVar v -> Some v = b || not (q.uni_v v)
                          | _ -> false) ts)
        then
          let vars = List.map
              (function TVar v -> v | _ -> assert false) ts in
          let b = match b with
            | Some b -> b
            | None ->
              (* get the leftmost variable *)
              maximum ~leq:(fun v w -> q.cmp_v v w <> Left_of) vars in
          let tb = TVar b in
          let more_sb = map_some
            (fun v -> if v=b then None else Some (v, (tb, dummy_loc)))
            vars in
          let more_sb = varmap_of_assoc more_sb in
          let usb = update_sb ~more_sb usb in
          let ts = List.map (subst_typ usb) ts in
          aux usb gsb ts
        else
          let x = fresh_var (typ_sort t) in

          [x], TVar x, usb, (ts, x)::gsb

  and auxn usb gsb = function
    | [] -> [], [], usb, gsb
    | []::_ -> [], [], usb, gsb
    | (t1::t1s)::ts ->
      let v1s, s, usb, gsb = aux usb gsb (t1::List.map List.hd ts) in
      let vs, ss, usb, gsb = auxn usb gsb (t1s::List.map List.tl ts) in
      v1s @ vs, s::ss, usb, gsb in

  aux VarMap.empty [] ts

type equation = var_name * (typ * loc)

module EqsSet =
    Set.Make (struct type t = equation
                     let compare (v1,(t1,_)) (v2,(t2,_)) =
                       Stdlib.compare (v1,t1) (v2,t2) end)

let eqs_of_list l =
  List.fold_right EqsSet.add l EqsSet.empty

let disjelim_typ ~more_existential q ~bvs ~target brs =
  let cmp_k (v1,_) (v2,_) = compare v1 v2 in
  let brs = List.map (List.sort cmp_k) brs in
  let empty_brs = List.map (fun _ -> []) brs in
  match brs with
  | [] -> assert false
  | [br] ->
    let br = List.filter (fun (v,_) -> v = target) br in
    VarMap.empty, [], br, empty_brs
  | br::more_brs ->
    let br =
      List.filter (fun (v,_) -> v = target) br in
    let gs = List.map (fun (v,(t,lc)) -> v,([t],[lc])) br in
    let aux =
      inter_merge
        cmp_k (fun (_,(ts,lcs)) (v,(t,lc)) -> v, (t::ts,lc::lcs)) in
    let gs = List.fold_left aux gs more_brs in
    if gs = [] then VarMap.empty, [], [], empty_brs
    else
      let gs = List.map
        (fun (v,(ts,lcs)) -> v, (List.rev ts, List.rev lcs)) gs in
      let usb, gs = fold_map
        (fun usb (v,(ts,lcs)) ->
          let ts = List.map (subst_typ usb) ts in
          let gvs,gt,usb',tss = antiunif ~more_existential q ~bvs ts in
          update_sb ~more_sb:usb' usb, (v, gvs, gt, tss, lcs))
        VarMap.empty gs in
      let avs = concat_map (fun (_,vs,_,_, _) -> vs) gs in
      (* A set of sequences position-matched with branches. *)
      let eqs =
        List.map
          (fun (_,_,_,tss,lcs) ->
            let brs =
              if tss=[] then empty_brs
              else transpose_lists
                (List.map (fun (ts, v) -> List.map (fun t->v,t) ts) tss) in
            List.map (fun (eqs,lc) -> List.map (fun (v,t)->v,(t,lc)) eqs)
              (List.combine brs lcs))
          gs in
      let eqs = List.map List.concat (transpose_lists eqs) in
      let vbrs = List.map
        (fun br ->
          map_some                  (* allow reversed equation *)
            (function (_,(TVar v as t,lc)) -> Some (v,(t,lc))
            | _ -> None) br
          @ br) brs in
      let vbrs = List.map2 (@) eqs vbrs in
      let eqvs = List.map
        (fun br ->
          let eqs = collect
            (List.map (fun (v,(t,lc)) -> t,(v,lc)) br) in
          concat_map
            (fun (_,vs) -> List.map
              (fun ((v1,lc1),(v2,lc2)) -> v1, (TVar v2, loc_union lc1 lc2))
              (triangle vs)) eqs)
        vbrs in
      let ty_ans = List.map
        (fun (v,vs,u,_, lcs) ->
          v, (u, List.fold_left loc_union dummy_loc lcs)) gs in
      let ty_ans = List.map
          (function
            | v1, (TVar v2, lc) as sv ->
              if q.cmp_v v1 v2 = Left_of then v2, (TVar v1, lc)
              else sv
            | sv -> sv) ty_ans in
      let eqvs = List.map eqs_of_list eqvs in
      let eqv_ans = EqsSet.elements
        (List.fold_left EqsSet.inter (List.hd eqvs) (List.tl eqvs)) in
      let induced = List.map (List.filter_map (fun (v, (t, lc)) ->
          if typ_is_type t then None else Some (Eqty (TVar v, t, lc)))) eqs in
      usb, avs, ty_ans @ eqv_ans, induced

(* Whether the facts of an arm give the index [t] an integer value. Solving
   eliminates the rational variables first, so one that is left in [t] is free
   to be a fraction. An equation between integers is left out, since it can
   turn an integer into a fraction of another, [n] into [k/2] for [2 n = k]. *)
let integer_index facts t =
  let between_integers = function
    | NumDefs.Eq _ as a ->
      VarSet.for_all (fun v -> var_sort v = Int_sort) (NumDefs.fvs_atom a)
    | _ -> false in
  let cmp_v = NumLogic.state_cmp_v in
  is_numeric_sort (typ_sort t) &&
  try
    match NumLogic.satisfiable (List.filter (not % between_integers) facts) with
    | Left _ -> false
    | Right (eqs, _, _, _) ->
      NumLogic.integer_w (NumLogic.subst_w ~cmp_v eqs
                            (NumLogic.flatten_term ~cmp_v dummy_loc (NumLogic.num_of t)))
  with NumDefs.Projection_limit _ -> false

(* Whether the equations [facts] tie the index [t] to an integer variable, such
   as the index that a constructor takes. A literal index is such a variable
   too, with an equation of its own that gives its value. It ties nothing,
   since a literal also has the rational sort. *)
let tied_to_integer facts t =
  let literals = List.fold_left (fun acc -> function
      | NumDefs.(Eq (Cst _, Lin (_, _, v), _) | Eq (Lin (_, _, v), Cst _, _)) ->
        VarSet.add v acc
      | _ -> acc) VarSet.empty facts in
  let rec linked vs =
    let vs' = List.fold_left (fun vs -> function
        | NumDefs.Eq _ as a when not (VarSet.disjoint vs (NumDefs.fvs_atom a)) ->
          VarSet.union vs (NumDefs.fvs_atom a)
        | _ -> vs) vs facts in
    if VarSet.equal vs vs' then vs else linked vs' in
  VarSet.exists (fun v -> var_sort v = Int_sort && not (VarSet.mem v literals))
    (linked (fvs_typ t))

let dissociate ~keep cnj_typ =
  let alien_vs = ref [] in
  let alien_eqs = ref VarMap.empty in
  let rec purge = function
    | t when not (typ_is_type t) && keep t -> t
    | t when not (typ_is_type t) ->
      let n = fresh_var (typ_sort t) in
      (* Alien vars become abduction answer vars. *)
      alien_eqs :=
        VarMap.add n (subst_typ !alien_eqs t, dummy_loc) !alien_eqs;
      alien_vs := n :: !alien_vs;
      TVar n
    | TCons (n, tys) -> TCons (n, List.map purge tys)
    | Fun (t1, t2) -> Fun (purge t1, purge t2)
    | TVar _ as t -> t
    | Alien _ -> assert false in
  let res = map_in_subst purge cnj_typ in
  !alien_vs, !alien_eqs, res

(* Keep a bare payload index when another field has been reconstructed from
   it. Matching constructor positions chooses a basis for the current
   equations. It introduces no equality with a variable from the old pass. *)
let rec previous_indices old_ty new_ty indices =
  let bare_index = function
    | TVar v when is_numeric_sort (var_sort v) -> Some v
    | Alien (Num_term (NumDefs.Lin (1, 1, v))) -> Some v
    | _ -> None in
  match old_ty, new_ty with
  | TCons (c, xs), TCons (d, ys) when c = d && List.length xs = List.length ys ->
    List.fold_left2 (fun acc x y -> previous_indices x y acc) indices xs ys
  | _ ->
    match bare_index old_ty, bare_index new_ty with
    | Some _, Some v -> VarSet.add v indices
    | _ -> indices

(* Any sort can split a live branch into several indexed regions.
   When the first sort returns an empty list, seed one empty formula per
   live branch, then take the Cartesian product of regions at each branch
   index with each later sort in each sort's order. *)
let join_regions count = function
  | [] -> []
  | first :: others ->
    let regions =
      if first <> [] then first else List.init count (fun i -> i, []) in
    List.fold_left (fun regions indexed ->
        let by_branch = Array.make count [] in
        List.iter (fun (i, f) -> by_branch.(i) <- f :: by_branch.(i)) (List.rev indexed);
        List.concat_map (fun (i, f) ->
            List.map (fun next -> i, f @ next) by_branch.(i)) regions)
      regions others |> List.map snd

module Make (L : sig val sorts : Sort.packed list end) = struct
  let simplify q ?previous_type ~target ~param_bvs vs ty_ans parts =
    let target_rhs = map_some
        (fun (v,(t,_)) -> if v = target then Some t else None) ty_ans in
    let target_vs =
      VarSet.add target (fvs_typs target_rhs) in
    let ty_ans = List.map
        (function
          | v, (TVar v2, lc)
            when VarSet.mem v param_bvs && not (VarSet.mem v2 param_bvs) ->
            v2, (TVar v, lc)
          | sv -> sv)
        ty_ans in
    let ty_sb, ty_ans = List.partition
        (fun (v,_) -> not (VarSet.mem v target_vs) || List.mem v vs)
        ty_ans in
    let ty_ans = assoc_to_formula ty_ans in
    let bvs = VarSet.union target_vs param_bvs in
    let keep = VarSet.diff param_bvs target_vs in
    let keep = match previous_type, target_rhs with
      | Some old_ty, [new_ty] ->
        let locals = VarSet.filter (fun v -> is_numeric_sort (var_sort v))
            (VarSet.inter (vars_of_list vs) target_vs) in
        let bare = VarSet.inter locals (previous_indices old_ty new_ty VarSet.empty) in
        if VarSet.subset locals bare then keep else VarSet.union bare keep
      | _ -> keep in
    let subst, remainders = List.split (List.map2 (fun (Sort.Sort (module S)) part ->
        let part_f = S.sort_formula part in
        let sb, f =
          try S.solved_form q ~keep ~bvs part_f
          with NumDefs.Coefficient_overflow _ ->
            (* Repivoting or substituting an already-writable disjunction
               answer can overflow a min_int bound; keep the incoming part
               verbatim so undirected extrema are not discarded. *)
            VarMap.empty, part_f in
        sb, S.formula_of_sort f) L.sorts parts) in
    let ty_sb = varmap_of_assoc ty_sb in
    let sb = update_sb ~more_sb:(varmap_concat subst) ty_sb in
    let target_vs =
      VarSet.add target
        (vars_of_map (fvs_typ % subst_typ sb) target_rhs) in
    let ty_ans =
      List.filter
        (function Eqty (t1, t2, _) when t1 = t2 -> false | _ -> true)
        (subst_formula sb ty_ans) in
    let ans = List.filter
        (fun c ->
           not (VarSet.disjoint target_vs (fvs_atom c)))
        (ty_ans @ List.concat remainders) in
    let ans_vs = fvs_formula ans in
    let vs = List.filter
        (fun v -> VarSet.mem v ans_vs && not (VarMap.mem v ty_sb))
        vs in

    vs, ans

  exception Sort_failure of exn * solver_flags
  let run ~settings q ?previous_type ~previous ~bvs ~param_bvs ~up_of_anchor
      ~do_num ~guess ~initstep ?(keep_indices = false) ~residuum brs =
    let target = delta in
    let brs = map_some
        (fun (prem, br) ->
           try Some (solve ~use_quants:false q prem,
                     solve ~use_quants:false q br)
           with Contradiction _ -> None) brs in
    if brs = [] then false, [], ([], []), []
    else
      let residuum =
        solve ~use_quants:false q residuum in

      (* [avs] contains variables introduced by anti-unification, also
         of sorts other than "type" *)
      let usb, avs, ty_ans, eqs =
        disjelim_typ ~more_existential:settings.Settings.more_existential q ~bvs ~target
          (List.map (fun (_, br) -> varmap_to_assoc br.cnj_typ) brs) in
      (* Anti-unification gives an index the sort of the arms' terms, and a
         rational variable can stand for an integer: [x] in an arm where
         [x = 0]. A constructor can require the integer (#1366). So the index
         is one when every arm gives an integer and one of them ties it to an
         integer variable. Without the second condition, a type whose indices
         are all rational would get integer results from [0] and [x + 1]. *)
      let integers = List.filter (fun v ->
          var_sort v = Num_sort &&
          let arms = List.map2 (fun (prem, br) eqs ->
              prem.cnj_num @ residuum.cnj_num @ br.cnj_num,
              List.find_map (function
                  | Eqty (TVar w, t, _) when w = v -> Some t
                  | _ -> None) eqs) brs eqs in
          let index test (facts, t) = Option.fold ~none:false ~some:(test facts) t in
          List.exists (index tied_to_integer) arms &&
          List.for_all (index integer_index) arms) avs in
      let usb, avs, ty_ans, eqs =
        if integers = [] then usb, avs, ty_ans, eqs else
          let rn = varmap_of_assoc
              (List.map (fun v -> v, fresh_var Int_sort) integers) in
          let rename v = try VarMap.find v rn with Not_found -> v in
          let rename_all sb = List.map (fun (v, (t, lc)) ->
              rename v, (hvsubst_typ rn t, lc)) sb in
          VarMap.map (fun (t, lc) -> hvsubst_typ rn t, lc) usb,
          List.map rename avs, rename_all ty_ans,
          List.map (hvsubst_formula rn) eqs in
      let target_vs =
        try fvs_typ (fst (List.assoc target ty_ans))
        with Not_found -> VarSet.empty in
      let in_scope v = not (List.mem v avs) && up_of_anchor v in
      let lift_vs = VarSet.filter
          (fun v -> not (List.mem v avs) && not (up_of_anchor v))
          target_vs in
      let lift_rn = List.map
          (fun v -> v, fresh_var (var_sort v))
          (VarSet.elements lift_vs) in
      let avs = map_append snd lift_rn avs in
      let lift_rn = varmap_of_assoc lift_rn in
      let ty_ans = List.map
        (fun (v, (t, lc)) ->
          (try VarMap.find v lift_rn with Not_found -> v),
          (hvsubst_typ lift_rn t, lc)) ty_ans in
      (* The answer states a constant, or a variable in scope, as it is. No
         later pass would relate the open branch's fresh variable to it. A
         variable out of scope gets a new name in the answer, and the open
         branch leaves that name unconstrained. *)
      let keep t = keep_indices && VarSet.for_all in_scope (fvs_typ t) in
      let dissoc_vs, _, usb = dissociate ~keep usb in
      let dissociated = dissoc_vs <> [] && not keep_indices in
      let empty_answer () =
        dissociated, to_formula usb,
        simplify q ?previous_type ~target ~param_bvs (dissoc_vs @ avs) ty_ans
          (List.map (fun _ -> []) L.sorts), [] in
      if not do_num then empty_answer () else
      let target_vs = fvs_typs (List.filter_map (fun (v, (t, _)) ->
          if v = target then Some t else None) ty_ans) in
      let preserve = VarSet.union target_vs (VarSet.filter up_of_anchor param_bvs) in
      let branches = List.combine brs eqs in
      let project (type a) (module S : Sort.S with type atom = a) ((prem, br), eqs) =
        let rename = S.hvsubst_formula lift_rn in
        rename (S.part prem),
        rename (S.part residuum) @ rename (S.part br) @ rename (S.project eqs) in
      let early, late = List.partition (fun (Sort.Sort (module S)) -> S.check_premise) L.sorts in
      let liveness_order = early @ late in
      let live = List.filter (fun br ->
          List.for_all (fun (Sort.Sort (module S)) ->
              let p, c = project (module S) br in is_right (S.satisfiable (p @ c)))
            liveness_order) branches in
      if live = [] then empty_answer () else
      let parts = List.map (fun (Sort.Sort (module S)) ->
          let previous = S.project (List.rev previous) in
          match S.disjelim q ~previous ~target_vs ~preserve ~bvs ~param_bvs
                  ~guess ~initstep (List.map (project (module S)) live) with
          | Error (exn, flags) -> raise (Sort_failure (exn, flags))
          | Ok (vs, abd, ans, regions) ->
            vs, S.formula_of_sort abd, S.formula_of_sort ans,
            List.map (fun (i, f) -> i, S.formula_of_sort f) regions)
          L.sorts in
      let vs = dissoc_vs @ concat_map (fun (vs, _, _, _) -> vs) parts @ avs in
      let abd = to_formula usb @ concat_map (fun (_, abd, _, _) -> abd) parts in
      dissociated, abd,
      simplify q ?previous_type ~target ~param_bvs vs ty_ans (List.map (fun (_, _, f, _) -> f) parts),
      join_regions (List.length live) (List.map (fun (_, _, _, rs) -> rs) parts)

  let disjelim ~settings q ?previous_type ~previous ~bvs ~param_bvs ~up_of_anchor
      ~do_num ~guess ~initstep ?keep_indices ~residuum brs =
    try Ok (run ~settings q ?previous_type ~previous ~bvs ~param_bvs ~up_of_anchor
              ~do_num ~guess ~initstep ?keep_indices ~residuum brs)
    with
    | Sort_failure (exn, flags) -> Error (exn, flags)
    | (NoAnswer _ | Contradiction _ | Suspect _) as exn -> Error (exn, empty_solver_flags)
end
