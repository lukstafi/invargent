(** Abduction of type equalities over the registered index sorts.
    Released under the GNU General Public Licence (version 2 or higher).
    (C) Lukasz Stafiniak 2013–2026. *)

open Aux
open Defs
open Terms

let residuum q prem concl =
  solve ~use_quants:false q (subst_formula prem (to_formula concl))

let rich_return_type_heur bvs ans cand =
  let types = VarMap.fold
    (fun v (t,_) acc -> if VarSet.mem v bvs then t::acc else acc)
    ans [] in
  let ret_vars = List.fold_left
      (fun vs t -> VarSet.union (fvs_typ (return_type t)) vs)
      VarSet.empty types in
  let arg_vars = List.fold_left
      (fun vs t -> VarSet.union
          (fvs_typ (TCons (tuple, arg_types t))) vs)
      VarSet.empty types in
  let arg_only_vars = VarSet.diff arg_vars ret_vars in
  let ret_only_vars = VarSet.diff ret_vars arg_vars in
  let sb = map_some
    (function
      | _, (TVar v2, _) as sx when VarSet.mem v2 arg_only_vars ->
        Some sx
      | v1, (TVar v2, lc) when VarSet.mem v1 arg_only_vars ->
        Some (v2, (TVar v1, lc))
      | _ -> None)
    cand in
  let sb = varmap_of_assoc sb in
  let b_sb = VarMap.filter
      (fun v _ -> not (VarSet.mem v arg_vars)) sb in
  if VarMap.is_empty sb && VarMap.is_empty b_sb then cand
  else List.map
      (function
        | v, (t, lc) as sx when VarSet.mem v bvs ->
          let t' = subst_typ b_sb t in
          if TVar v = t' then sx else v, (t', lc)
        | v, (t, lc) as sx when VarSet.mem v ret_only_vars ->
          let t' = subst_typ sb t in
          if TVar v = t' then sx else v, (t', lc)
        | v1, (TVar v2, lc) as sx when VarSet.mem v2 ret_only_vars ->
          let t' = subst_typ sb (TVar v1) in
          if TVar v2 = t' then sx else v2, (t', lc)
        | sx -> sx)
      cand

(* On a dissociated pass only the sort of an alien index is visible.
   Reinstating a numeric term can change its representation from TVar to
   Alien between the proposal and its discard. *)
let rec eq_mod_aliens left right =
  let sort = typ_sort left in
  if sort <> Type_sort then sort = typ_sort right else
  match left, right with
  | TVar v, TVar w -> v = w
  | TCons (f, xs), TCons (g, ys) ->
    f = g && List.length xs = List.length ys && List.for_all2 eq_mod_aliens xs ys
  | Fun (a,b), Fun (c,d) -> eq_mod_aliens a c && eq_mod_aliens b d
  | _ -> false

let implies_cnj mod_aliens ans c_ans =
  VarMap.for_all (fun v (t,_) ->
    try
      if mod_aliens
      then eq_mod_aliens (fst (VarMap.find v ans)) (subst_typ ans t)
      else fst (VarMap.find v ans) = subst_typ ans t
    with Not_found -> false
  ) c_ans

let implies_ans mod_aliens ans (_,c_ans) =
  implies_cnj mod_aliens ans c_ans

exception Timeout

let revert_uni (settings : Settings.t) q ~bvs ans prem cand =
  let univar v = not (VarSet.mem v bvs) && q.uni_v v in
  let u_sb = map_some
      (function
        | v2, (t, _) as sv
          when univar v2 && not (VarSet.exists univar (fvs_typ t)) ->
          Some sv
        | v1, (TVar v2, loc) when univar v2 && not (univar v1) ->
          Some (v2, (TVar v1, loc))
        | _ -> None) cand in
  let u_sb = varmap_of_assoc u_sb in
  let cand = List.map
      (fun (v, (t, lc)) ->
         let v, t =
           if univar v then
             match t with
             | TVar v2 -> v2, TVar v
             | _ -> v, t
           else v, t in
         let vs = fvs_typ t in
         let t' =
           if not (VarSet.exists univar vs) then t
           else subst_typ u_sb t in
         if TVar v = t' then (v, (t, lc))
         else (v, (t', lc)))
      cand in
  let c_sb =
    if not settings.revert_cst then []
    else map_some
        (function
          | v, (t, lc)
            when not (univar v) && VarSet.is_empty (fvs_typ t) ->
            Some (t, (v, lc))
          | _ -> None)
        prem in
  let c_sb =
    if not settings.revert_cst then []
    else concat_map
        (fun (c, avs) ->
           (* Maximum should be the leftmost here. *)
           let leq (v1,_) (v2,_) = not (q.cmp_v v1 v2 = Left_of) in
           let ov, olc = maximum ~leq avs in
           let o = TVar ov in
           map_some
             (fun (cv, lc) -> if cv=ov then None else Some (TVar cv, (o, lc)))
             avs
           @ [c, (o, olc)])
        (collect c_sb) in
  let tu_sb =
    map_some
        (function
          | v, (TVar _, _) -> None
          | v, (t, lc)
            when VarSet.exists univar (fvs_typ t) ->
            Some (t, (v, lc))
          | _ -> None)
        prem in
  let tu_sb =
    List.map
        (fun (tu, vs) ->
           (* Maximum should be the leftmost here. *)
           let leq (v1,_) (v2,_) = not (q.cmp_v v1 v2 = Left_of) in
           let ov, olc = maximum ~leq vs in
           let o = TVar ov in
           tu, (o, olc))
        (collect tu_sb) in
  let cand =
    rich_return_type_heur bvs ans cand in
  let rev_sb = List.filter
      (fun (lhs, (rhs, _)) -> not (VarSet.exists univar (fvs_typ rhs)))
      (tu_sb @ c_sb) in

  rev_sb, cand

let cand_var_eqs (settings : Settings.t) q bvs cnj_typ =
  let cands = List.filter
      (function _, (TVar _, _) when settings.guess_eqs_nonvar -> false
              | v, _ ->  VarSet.mem v bvs)
      (varmap_to_assoc cnj_typ) in
  concat_map
    (fun ((v1,(t1,lc1)), (v2,(t2,lc2))) ->
       try
         let loc = loc_union lc1 lc2 in
         (* We also rely on the substitution to build the answer --
            without it, it would still need the equations v1=t1 and v2=t2. *)
         let sb = unify ~use_quants:false q [Eqty (t1, t2, loc)] in
         (v1, (TVar v2, loc))::varmap_to_assoc sb.cnj_typ
       with Contradiction _ -> [])
    (triangle cands)

let connecteds_vs tvs sb =
  VarMap.fold
    (fun v (s, _) acc ->
       if VarSet.exists (fun v -> VarSet.mem v tvs) (fvs_typ s)
       then VarSet.add v acc else acc)
    sb tvs

(* The premise can equate several parameters of predicates, and the conclusion
   then gives one type to all of them. The search drops candidates from the front
   and keeps the last. That should be the outermost parameter: an equation on a
   parameter that a package opened is a demand on the postcondition of the
   package, which only repeats the type of an outer variable and cannot meet
   it (#1355). *)
let outermost_last q ~bvs prem cands =
  let swaps = concat_map (fun (_, equal) ->
      let last = List.hd (List.rev equal) in
      let outermost = List.fold_left (fun (v, _ as best) (w, _ as cand) ->
          if q.cmp_v w v = Left_of then cand else best) last equal in
      if outermost == last then [] else [last, outermost; outermost, last])
      (collect (List.filter_map (fun (v, (t, _) as cand) ->
           if VarSet.mem v bvs then Some ((t, subst_typ prem (TVar v)), cand)
           else None) cands)) in
  List.map (fun cand -> try List.assq cand swaps with Not_found -> cand) cands

module Make (L : sig val sorts : Sort.packed list end) = struct
  module MS = Sorts.Make (L)

  (* Even a fresh left-hand side can occur inside an existing binding. *)
  let validate q validation added_vs x t lc =
    List.map (fun (vs, (state : Sort.solver_state) as entry) ->
        if VarSet.disjoint added_vs vs then entry
        else
          let upd = unify ~use_quants:false ~sb:state.typ q [Eqty (TVar x, t, lc)] in
          VarSet.union added_vs vs, MS.extend state upd)
      validation

  type attempt =
    | Solved of (VarSet.t * (var_name list * subst)) * (VarSet.t * Sort.solver_state) list
    | Unsolved
    | Out_of_budget

  let abd_simple (settings : Settings.t) q ~obvs ~bvs ~dissociate
      ~validation ~neg_validate ~discard (vs, ans0) (prem, concl) =
    let counter = ref 0 in
    (* Whether a parameter also gets its type as written: where the premise has
       [a = Bool], a pass that is not deep gives it [a] alone. *)
    let written = ref false in
    let exception Found of VarSet.t * var_name list * subst * (VarSet.t * Sort.solver_state) list in
    let charge () =
      incr counter;
      if !counter > settings.term_abd_steps then raise Timeout in
    try
      let more_prem =
        subst_solved ~use_quants:false q ans0 ~cnj:prem.cnj_typ in
      let prem = update_sep ~typ_updated:true ~more:more_prem prem in
      let {cnj_typ=concl; _} =
        subst_solved ~use_quants:false q ans0 ~cnj:concl in
      let assume prem atoms =
        let res =
          unify ~use_quants:false q ~sb:prem.cnj_typ atoms in
        update_sep ~typ_updated:true ~more:{prem with cnj_typ = res.cnj_typ} res in
      (* The search tests whether the premise, the partial answer and the
         pending candidates imply the conclusion, and tests again after each
         candidate it drops. Every suffix of the pending candidates therefore
         carries the premise that assumes the answer and that suffix. A test
         then adds one equation and not all of them. *)
      let assume_pending ans cand =
        let base = lazy (assume prem (to_formula ans)) in
        base, List.fold_right (fun sx rest ->
            let below = match rest with [] -> base | (_, state) :: _ -> state in
            (sx, lazy (assume (Lazy.force below) (assoc_to_formula [sx]))) :: rest)
          cand [] in
      let assumed (base, pending) =
        Lazy.force (match pending with [] -> base | (_, state) :: _ -> state) in
      let implies_concl more_prem =
        let res = residuum q more_prem.cnj_typ concl in
        let cnj = update_sep ~typ_updated:true ~more:res more_prem in
        VarMap.is_empty res.cnj_typ &&
        List.for_all (fun (Sort.Sort (module S)) -> is_right (S.satisfiable (S.part cnj)))
          L.sorts in
      let touches bvs = function
        | _, (TVar y, _) when VarSet.mem y bvs -> true
        | x, _ -> VarSet.mem x bvs in
      let unpack_pending bvs ans (base, pending) =
        let rec aux acc = function
          | (sx, _) :: rest when touches bvs sx ->
            (* Only a suffix keeps its assumed premises. *)
            true, sx,
            if acc = [] then base, rest
            else assume_pending ans (List.map fst rest @ List.rev acc)
          | (sx, _) :: rest -> aux (sx :: acc) rest
          | [] -> false, fst (List.hd pending), (base, List.tl pending) in
        aux [] pending in
      let rec abstract deep c_sb repls bvs vs ans validation = function
        | [], (_, [] as pending) ->
          if implies_concl (assumed pending) then
            let _, clean_ans = cleanup q vs ans in
            if not (List.exists (implies_ans dissociate clean_ans) discard) then
              raise (Found (bvs, vs, ans, validation))
        | guess_cand, pending ->
          let is_guess_cand = guess_cand <> [] in
          let is_p, (x, (t, lc)), (_, pending as rem_cand) =
            match guess_cand with
            | [] ->
              let is_p, sx, pending = unpack_pending bvs ans pending in
              is_p, sx, ([], pending)
            | sx :: guess_cand ->
              touches bvs sx, sx, (guess_cand, pending) in
          let full_cand = List.map fst (snd pending) in
          charge ();

          let drop () =
            if implies_concl (assumed pending) then
              abstract deep c_sb repls bvs vs ans validation rem_cand in
          let generalized = if settings.revert_cst then c_subst_typ c_sb t else t in
          (* In an arm with [a = Bool], the type [a] for a parameter from outside
             the function that binds [a] fixes [a] for all calls of the function.
             The other arms are then dead. A search that follows a refused answer
             tries [Bool] first, because one choice for each such parameter would
             use up the retries (#1426). *)
          let fixes_inner =
            discard <> [] && is_p && t <> generalized &&
            VarSet.exists (fun v -> q.cmp_v x v = Left_of)
              (VarSet.diff (fvs_typ generalized) (fvs_typ t)) in
          let preferred, other =
            if fixes_inner then t, generalized else generalized, t in
          let candidate = x, (preferred, lc) in
          let keep t =
            if not settings.more_general &&
               implies_concl (assume (assumed pending) (assoc_to_formula [x, (t, lc)])) then
              try
                commit deep c_sb repls is_p bvs vs ans validation rem_cand x t lc
              with Contradiction _ -> () in
          if settings.richer_answers || (settings.prefer_guess && is_guess_cand) ||
             neg_validate (vs, add_to_varmap full_cand ans) >
             neg_validate (vs, add_to_varmap (candidate :: full_cand) ans)
          then (keep preferred; drop ())
          else (drop (); keep preferred);
          if fixes_inner || (!written && is_p && t <> generalized) then keep other;
          step deep c_sb x lc {typ_sub=t; typ_ctx=[]} repls
            is_p bvs vs ans validation rem_cand
      and commit deep c_sb repls is_p bvs vs ans validation rem_cand x t lc =
        let affected = VarSet.add x (fvs_typ t) in
        let bvs =
          if is_p then VarSet.union (VarSet.filter (not % q.uni_v) affected) bvs
          else bvs in
        let new_vs = connecteds_vs affected ans in
        let upd = unify ~bvs ~sb:ans q [Eqty (TVar x, t, lc)] in
        let validation = validate q validation new_vs x t lc in
        let guess_cand, (_, pending) = rem_cand in
        let ans = upd.cnj_typ in
        abstract deep c_sb repls bvs vs ans validation
          (guess_cand, assume_pending ans (List.map fst pending))
      and step deep c_sb x lc loc repls is_p bvs vs ans validation rem_cand =
        charge ();
        let advance ~charge_conflict loc repls vs =
          match typ_next loc with
          | Some next ->
            step deep c_sb x lc next repls is_p bvs vs ans validation rem_cand
          | None ->
            try commit deep c_sb repls is_p bvs vs ans validation rem_cand x (typ_out loc) lc
            with Contradiction _ -> if charge_conflict then charge () in
        let abstract_subterm () =
          let a = fresh_var (typ_sort loc.typ_sub) in
          advance ~charge_conflict:false {loc with typ_sub = TVar a}
            ((loc.typ_sub, a) :: repls) (a :: vs) in
        let descend () =
          if typ_is_type loc.typ_sub then
            Option.iter (fun next ->
                step deep c_sb x lc next repls is_p bvs vs ans validation rem_cand)
              (typ_up loc) in
        let preserve () = advance ~charge_conflict:true loc repls vs in
        let reuse () =
          List.iter (fun v ->
              advance ~charge_conflict:true {loc with typ_sub = TVar v} repls vs)
            (assoc_all loc.typ_sub repls) in
        if deep then (
          if settings.more_general then (abstract_subterm (); descend (); preserve ())
          else (preserve (); abstract_subterm (); descend ());
          reuse ())
      in
      if implies_concl (assume prem (to_formula ans0)) then Solved ((bvs, (vs, ans0)), validation)
      else
        let prem_n_concl =
          assume prem (to_formula concl) in
        let guess_cand = cand_var_eqs settings q bvs prem_n_concl.cnj_typ in
        let c_sb, init_cand =
          revert_uni settings q ~bvs ans0
            (varmap_to_assoc prem.cnj_typ)
            (varmap_to_assoc prem_n_concl.cnj_typ) in
        let init_cand =
          unique_sorted
            ~cmp:(fun (v1,(t1,_)) (v2,(t2,_)) ->
                let c = typ_size t2 - typ_size t1 in
                if c=0 then Stdlib.compare (v1,t1) (v2,t2) else c)
            init_cand in
        let init_cand = outermost_last q ~bvs prem.cnj_typ init_cand in
        let filter_cand = List.filter
            (fun (v,(t,_)) ->
               not (VarSet.mem v bvs) ||
               not (crosses_xparams ~cmp_v:q.cmp_v ~bvs:obvs
                      (VarSet.add v (fvs_typ t)))) in
        let init_cand = filter_cand init_cand
        and guess_cand = filter_cand guess_cand in
        let rem_cand = guess_cand, assume_pending ans0 init_cand in

        try
          if not settings.more_general
          then abstract false c_sb [] bvs vs ans0 validation rem_cand;

          (try abstract true c_sb [] bvs vs ans0 validation rem_cand
           with Timeout when not settings.more_general ->
             (* The steps can go to the types inside an arm, whose choice nothing
                depends on, before a parameter gets its written type (#1398).
                Only the deep pass varies those types, so a timeout of the
                first pass ends the search of the branch. *)
             counter := 0;
             written := true;
             abstract false c_sb [] bvs vs ans0 validation rem_cand;
             raise Timeout);
          Unsolved
        with Found (bvs, vs, ans, validation) ->
          let {cnj_typ=ans; cnj_num; cnj_so=_} =
            unify ~bvs q (to_formula ans) in
          assert (cnj_num = []);

          Solved ((bvs, cleanup q vs ans), validation)
    with
    | Contradiction _ -> Unsolved
    | Timeout -> Out_of_budget

  let joint settings q ~bvs ~dissociate ~validation ~neg_validate ~discard ~flags branches =
    let init = bvs, ([], VarMap.empty) in
    let note = function
      | JointAbd.Timeout -> flags := { !flags with term_timeout = true }
      | JointAbd.Timeout_cleared -> flags := { !flags with term_timeout = false }
      | JointAbd.Failed -> flags := { !flags with term_fail = true } in
    let attempt ~discard ~validation (bvs, ans) br =
      match abd_simple settings q ~obvs:(fst init) ~bvs ~dissociate ~neg_validate
              ~discard ~validation ans br with
      | Solved (acc, states) -> JointAbd.Solved (acc, states)
      | Unsolved -> JointAbd.Unsolved
      | Out_of_budget -> JointAbd.Out_of_budget in
    let refuse culprit =
      let concl = match culprit with Some (_, sb) -> to_formula sb | None -> [] in
      let lc = List.fold_left (fun lc a -> loc_union lc (atom_loc a)) dummy_loc concl in
      NoAnswer (Type_sort, "term abduction failed", None, lc) in
    JointAbd.run ~sort:Type_sort ~limit:settings.Settings.term_abd_fails
      ~observe:settings.on_joint_stop ~note
      ~taut:(fun (_, (_, ans)) -> VarMap.is_empty ans) ~cut:snd
      ~attempt ~refuse ~discard ~validation init branches

  let abd_typ ?(settle_types = Fun.id) settings q ~bvs ~dissociate ~validation ~neg_validate ~discard ~flags brs =
    let alien_vs = ref [] in
    let alien_eqs = ref VarMap.empty in
    let rec purge = function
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
    let brs =
      if dissociate
      then List.map
          (fun (prem,concl) ->
             {prem with cnj_typ = map_in_subst purge prem.cnj_typ},
             map_in_subst purge concl)
          brs
      else brs in
    let cand_bvs, (vs, ans) =
      joint settings q ~bvs ~dissociate ~validation ~neg_validate ~discard ~flags brs in
    let ans =
      if dissociate
      then VarMap.map (fun (t,lc) -> purge t, lc) ans
      else ans in
    let ans = settle_types ans in
    let vs = !alien_vs @ vs in
    let more_in_brs = List.map
      (fun (prem, concl) ->
        let more_prem = combine_sbs ~use_quants:false q [prem.cnj_typ; ans] in
        let more_res = residuum q more_prem.cnj_typ concl in
        if not (VarMap.is_empty more_res.cnj_typ) then
          raise (NoAnswer (Type_sort, "unproved type equality", None,
                           formula_loc (to_formula more_res.cnj_typ)));
        more_prem, more_res)
      brs in
    cand_bvs, !alien_eqs, vs, ans, more_in_brs
end
