(** Abduction for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)
let timeout_count = ref 700(* 5000 *)(* 50000 *)
let fail_timeout_count = ref (* 4 *)10
let no_alien_prem = ref true(* false *)
let guess_eqs_nonvar = ref true
let prefer_guess = ref false
let neg_before_abd = ref true
let num_neg_since = ref 1
let term_neg_since = ref (* 1 *)0
let more_general = ref false
let richer_answers = ref false
let no_num_abduction = ref false
let revert_cst = ref true
let revert_at_uni = ref true
let verif_all_brs = ref (* true *)false

open Defs
open Terms
open Aux
open Joint
(* Also depends on OCaml.ml. *)

let abd_fail_flag = Defs.term_abd_fail_flag
let abd_timeout_flag = Defs.term_abd_timeout_flag

let residuum q prem concl =
  let concl = to_formula concl in
  solve ~use_quants:false q (subst_formula prem concl)

type t_validation = (VarSet.t * (subst * NumS.state * OrderS.state * LatticeS.state)) list
(* Result remembers the invariant parameters [bvs]. *)
exception Result of VarSet.t * var_name list * subst * t_validation

let empty_q =
  {cmp_v = (fun _ _ -> Same_quant); uni_v = (fun _ -> false);
   same_as = (fun _ _ -> ());
   upward_of = (fun _ _ -> true); b_renaming = (fun _ -> VarMap.empty)}

(* TODO: optimize use of [cleanup] *)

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
          (*[* Format.printf "ret_typ_heur: %s= %a := %a@\n%!"
            (var_str v) pr_ty t pr_ty (subst_typ b_sb t);
          *]*)
          let t' = subst_typ b_sb t in
          if TVar v = t' then sx else v, (t', lc)
        | v, (t, lc) as sx when VarSet.mem v ret_only_vars ->
          (*[* Format.printf "ret_typ_heur: %s= %a := %a@\n%!"
            (var_str v) pr_ty t pr_ty (subst_typ sb t);
          *]*)
          let t' = subst_typ sb t in
          if TVar v = t' then sx else v, (t', lc)
        | v1, (TVar v2, lc) as sx when VarSet.mem v2 ret_only_vars ->
          (*[* Format.printf "ret_typ_heur: %s= %s := %a@\n%!"
            (var_str v2) (var_str v1) pr_ty
            (subst_typ sb (TVar v1)); *]*)
          let t' = subst_typ sb (TVar v1) in
          if TVar v2 = t' then sx else v2, (t', lc)
        | sx -> sx)
      cand

let rich_return_type = ref true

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

let revert_uni q ~bvs ~dissociate ans prem cand =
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
         (*[* if VarSet.exists univar vs then
           Format.printf "revert_uni: v=%s %s t=%a t'=%a@\n%!"
             (var_str v) (var_scope_str (q.cmp_v v (VarSet.choose vs)))
             pr_ty t pr_ty t'; *]*)
         if TVar v = t' then (v, (t, lc))
         else (v, (t', lc)))
      cand in
  let c_sb =
    if not !revert_cst then []
    else map_some
        (function
          | v, (t, lc)
            when not (univar v) && VarSet.is_empty (fvs_typ t) ->
            Some (t, (v, lc))
          | _ -> None)
        prem in
  let c_sb =
    if not !revert_cst then []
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
    if not !revert_at_uni then []
    else map_some
        (function
          | v, (TVar _, _) -> None
          | v, (t, lc)
            when VarSet.exists univar (fvs_typ t) ->
            Some (t, (v, lc))
          | _ -> None)
        prem in
  let tu_sb =
    if not !revert_at_uni then []
    else List.map
        (fun (tu, vs) ->
           (* Maximum should be the leftmost here. *)
           let leq (v1,_) (v2,_) = not (q.cmp_v v1 v2 = Left_of) in
           let ov, olc = maximum ~leq vs in
           let o = TVar ov in
           tu, (o, olc))
        (collect tu_sb) in
  (*[* Format.printf "revert_uni:@ prem=%a@ cand=%a@\n%!"
    pr_subst (varmap_of_assoc prem) pr_subst (varmap_of_assoc cand); *]*)
  let cand =
    if !rich_return_type
    then rich_return_type_heur bvs ans cand
    else cand in
  let rev_sb = List.filter
      (fun (lhs, (rhs, _)) -> not (VarSet.exists univar (fvs_typ rhs)))
      (tu_sb @ c_sb) in
  (*[* Format.printf "revert_uni: revert sb=@ %a@\nres=%a@\n%!"
    (pr_sep_list "; "
       (fun ppf (lhs,(rhs,_)) ->
          Format.fprintf ppf "%a:=%a" pr_ty lhs pr_ty rhs)) rev_sb
    pr_subst (varmap_of_assoc cand); *]*)
  rev_sb, cand

let cand_var_eqs q bvs cnj_typ =
  let cands = List.filter
      (function _, (TVar _, _) when !guess_eqs_nonvar -> false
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

let connected_vs target sb =
  List.fold_left
    (fun acc (v, (s, _)) ->
       if VarSet.mem target (fvs_typ s) then VarSet.add v acc else acc)
    (VarSet.singleton target) sb

let connecteds_vs tvs sb =
  VarMap.fold
    (fun v (s, _) acc ->
       if VarSet.exists (fun v -> VarSet.mem v tvs) (fvs_typ s)
       then VarSet.add v acc else acc)
    sb tvs

(* Even a fresh left-hand side can occur inside an existing binding. *)
let validate q validation added_vs x t lc =
  List.map
    (fun (br_vs, (state_typ, state_num, state_ord, state_lat) as br) ->
       if !verif_all_brs || not (VarSet.is_empty (VarSet.inter added_vs br_vs))
       then
         let upd =
           unify ~use_quants:false ~sb:state_typ q [Eqty (TVar x, t, lc)] in
         let state_num =
           NumS.satisfiable_exn ~state:state_num upd.cnj_num in
         let state_ord =
           OrderS.satisfiable_exn ~state:state_ord upd.cnj_ord in
         let state_lat =
           LatticeS.satisfiable_exn ~state:state_lat upd.cnj_lat in
         VarSet.union added_vs br_vs, (upd.cnj_typ, state_num, state_ord, state_lat)
       else br)
    validation

let assoc_to_formula sb =
  List.fold_left
    (fun acc (v, (t,loc)) -> Eqty (TVar v, t, loc)::acc) [] sb
let renaming_sb = VarMap.map (fun w -> TVar w, dummy_loc)

(* [obvs] stands for original [bvs], excluding candidates. *)
(* FIXME: ensure that only upward parameters are escaping. *)
let abd_simple q ?without_quant ~obvs ~bvs ~dissociate
    ~validation ~neg_validate ~discard skip (vs, ans0) (prem, concl) =
  let counter = ref 0 in
  let skip = ref skip in
  let skipped = ref [] in
  let allvs = ref VarSet.empty in
  try
    let more_prem =
      subst_solved ~use_quants:false q ans0 ~cnj:prem.cnj_typ in
    let prem = update_sep ~typ_updated:true ~more:more_prem prem in
    (*[* Format.printf
      "abd_simple:@ prem.num=%a@\ndiscard=%a@\n%!"
      NumDefs.pr_formula prem.cnj_num
      (pr_line_list "| " pr_subst) (List.map snd discard);
    *]*)
    let {cnj_typ=concl; _} =
      subst_solved ~use_quants:false q ans0 ~cnj:concl in
    (*[* Format.printf
      "abd_simple: skip=%d,@ bvs=@ %a;@ vs=@ %s;@ ans0=@ %a@ \
       --@\n@[<2>%a@ ⟹@ %a@]@\n%!"
      !skip pr_vars bvs (String.concat "," (List.map var_str vs))
      pr_subst ans0 pr_subst prem.cnj_typ pr_subst concl; *]*)
    let prem_and ans =
      (* TODO: optimize, don't redo work *)
      let res =
        unify ~use_quants:false q ~sb:prem.cnj_typ ans in
      {cnj_typ = res.cnj_typ; cnj_num = prem.cnj_num @ res.cnj_num;
       cnj_ord = prem.cnj_ord @ res.cnj_ord;
       cnj_lat = prem.cnj_lat @ res.cnj_lat;
       cnj_so = prem.cnj_so @ res.cnj_so} in
    let implies_concl vs ans cand =
      let more_prem = prem_and
          (assoc_to_formula cand @ to_formula ans) in
      (* Add [impl_X] for new sort [X] below. *)
      let {cnj_typ=_; cnj_num=_; cnj_ord=_; cnj_lat=_; cnj_so=_} as res =
        residuum q more_prem.cnj_typ concl in
      let cnj = update_sep ~typ_updated:true ~more:res more_prem in
      let impl_ty = VarMap.is_empty res.cnj_typ in
      let impl_num = is_right (NumS.satisfiable cnj.cnj_num) in
      let impl_ord = is_right (OrderS.satisfiable cnj.cnj_ord) in
      let impl_lat = is_right (LatticeS.satisfiable cnj.cnj_lat) in
      (*[* Format.printf "abd_simple: implies? %b impl_num=%b@ \
    #res_ty=%d@\nans=@ %a@\nmore_prem=@ %a@\nconcl=@ %a@\nres_ty=@ %a@\n%!"
        (impl_ty && impl_num) impl_num
        (VarMap.cardinal res.cnj_typ) pr_subst ans
        pr_subst more_prem.cnj_typ pr_subst concl
        pr_subst res.cnj_typ; *]*)
      impl_ty && impl_num && impl_ord && impl_lat in
    let unpack_cand reorder bvs init_cand =
      let rec aux acc cand =
        match cand with
        | (_,(TVar y,_) as sx)::cand when VarSet.mem y bvs ->
          true, sx, cand @ List.rev acc
        | (x,(t,_) as sx)::cand when VarSet.mem x bvs ->
          true, sx, cand @ List.rev acc
        | sx::cand when reorder -> aux (sx::acc) cand
        | _ ->
          false, List.hd init_cand, List.tl init_cand in
      aux [] init_cand in
    let rec abstract deep c_sb repls bvs vs ans validation = function
      | [], [] ->
        (*[* let ddepth = incr Joint.debug_dep; !Joint.debug_dep in *]*)
        (*[* Format.printf
          "abd_simple-abstract: [%d] @ repls=%a@ @ bvs=%a@ vs=%s@ ans=%a@\n%!"
          ddepth pr_subst
          (varmap_of_assoc (List.map (fun (x,y) -> y,(x,dummy_loc)) repls))
          pr_vars bvs
          (String.concat ","(List.map var_str vs))
          pr_subst ans; *]*)
        if implies_concl vs ans [] then
          let _, clean_ans = cleanup q vs ans in
          (*[* Format.printf "abd_simple-abstract:@\nclean_ans=%a@\n%!"
            pr_subst clean_ans          (* skipped=%a@\n *)
          (* (pr_line_list "|" pr_subst) !skipped *); *]*)
          allvs := add_vars vs !allvs;
          let repeated =
            try
              let (*[*old_ans*]*) _ =
                  List.find
                    (fun xs ->
                       try
                         VarMap.for_all
                           (fun x t ->
                              let t' = VarMap.find x clean_ans in
                              t' = t) xs
                       with Not_found -> false)
                    !skipped in
              (*[* Format.printf
                "skipping: [%d] ans=@ %a --@ old_ans=@ %a...@\n%!"
                ddepth pr_subst ans pr_subst old_ans; *]*)
              true
            with Not_found -> false in
          if repeated
          then (
            (*[* Format.printf "repeated: [%d] skip=%d --@ @[<2>%a@]@\n%!"
              ddepth !skip pr_subst ans; *]*)
            ())
          else if !skip > 0 then (
            skipped := clean_ans :: !skipped;
            (*[* Format.printf "skipped: [%d]@ @[<2>%a@]@\n%!" ddepth pr_subst ans; *]*)
            decr skip)
          (* TODO: optimize by passing clean_ans along with ans *)
          else if List.exists (implies_ans dissociate clean_ans) discard
          then (
            (*[* Format.printf "discarding: [%d] skip=%d --@ @[<2>%a@]@\n%!"
              ddepth !skip pr_subst ans; *]*)
            ())
          else (
            (*[* Format.printf
              "returning: [%d] skip=%d counter=%d --@\nvs=%s@ ans=@\n@[<2>%a@]@\n%!"
              ddepth !skip !counter
              (String.concat ","(List.map var_str vs))
              pr_subst ans; *]*)
            raise (Result (bvs, vs, ans, validation)))
      | guess_cand, full_cand ->
        let is_guess_cand = guess_cand <> [] in
        let is_p, (x, (t, lc) as sx), (guess_cand, full_cand as rem_cand) =
          if guess_cand = [] then
            let is_p, sx, full_cand = unpack_cand true bvs full_cand in
            is_p, sx, (guess_cand, full_cand)
          else
            let is_p, sx, guess_cand = unpack_cand false bvs guess_cand in
            is_p, sx, (guess_cand, full_cand) in
        incr counter; if !counter > !timeout_count then raise Timeout;
        (*[* let ddepth = incr Joint.debug_dep; !Joint.debug_dep in *]*)
        (*[* Format.printf
          "abd_simple-abstract: [%d] @ repls=%a@ bvs=%a@ vs=%s@ \
           ans=%a@\nx=%s@ t=%a@ #guess_cand=%d@ #full_cand=%d@\n\
           guess_cand=%a@\nfull_cand=%a@\n%!"
          ddepth pr_subst
          (varmap_of_assoc (List.map (fun (x,y) -> y,(x,dummy_loc)) repls))
          pr_vars bvs
          (String.concat ","(List.map var_str vs))
          pr_subst ans (var_str x) pr_ty t
          (List.length guess_cand) (List.length full_cand)
          pr_subst (varmap_of_assoc guess_cand)
          pr_subst (varmap_of_assoc full_cand); *]*)
        let choice1 () =
          (* Choice 1: drop premise/conclusion atom from answer *)
          if implies_concl vs ans full_cand
          then (
            (*[* Format.printf
              "abd_simple: [%d] choice 1@ drop %s = %a@\n%!"
              ddepth (var_str x) pr_ty t; *]*)
            (*[* try *]*)
              abstract deep c_sb repls bvs vs ans validation rem_cand
              (*[*; Format.printf "abd_simple: [%d] choice 1 failed@\n%!"
                ddepth; *]*)               
              (*[* with Result (bvs, vs, ans, validation) as e ->
              Format.printf "abd_simple: [%d] preserve choice 1@ %s =@ %a@ -- returned@ ans=%a@\n%!"
                ddepth (var_str x) pr_ty t pr_subst ans;
              raise e *]*) );
          (*[* Format.printf
            "abd_simple: [%d]@ recover after choice 1@ %s =@ %a@\n\
             guess_cand=%a@\nfull_cand=%a@\n%!"
            ddepth (var_str x) pr_ty t
            pr_subst (varmap_of_assoc guess_cand)
            pr_subst (varmap_of_assoc full_cand); *]*)
          () in
        let choice6 () =
          (* Choice 6: preserve atom in a "generalized" form *)
          let (c6x, (c6t, c6lc) as c6sx) =
            if !revert_cst then x, (c_subst_typ c_sb t, lc)
            else sx in
          if not !more_general && implies_concl vs ans (c6sx::full_cand)
          then (
            (*[* Format.printf
              "abd_simple: [%d]@ choice 6@ keep %s = %a@ (%s = %a)@\n%!"
              ddepth (var_str c6x) pr_ty c6t
              (var_str x) pr_ty t; *]*)
            try
              let c6vs = VarSet.add c6x (fvs_typ c6t) in
              let bvs' =
                if is_p then VarSet.union
                    (VarSet.filter (not % q.uni_v) c6vs) bvs
                else bvs in
              (* Use the answer before updating. *)
              let all_new_vs =
                if !verif_all_brs then VarSet.empty
                else connecteds_vs c6vs ans in
              let {cnj_typ=ans'; _} =
                unify ~bvs:bvs' ~sb:ans
                  q [Eqty (TVar c6x, c6t, c6lc)] in
              (*[* Format.printf
                "abd_simple: [%d] validate 6 ans'=@ %a@\n%!"
                ddepth pr_subst ans'; *]*)
              let validation =
                validate q validation all_new_vs c6x c6t c6lc in
              (*[* Format.printf "abd_simple: [%d] choice 6 OK@\n%!" ddepth; *]*)
              abstract deep c_sb repls bvs' vs ans' validation rem_cand
            with
            (*[* | Result (bvs, vs, ans, validation) as e ->
              (* FIXME: remove try-with case after debug over *)
              Format.printf "abd_simple: [%d]@ preserve choice 6@ %s =@ %a@ -- returned@ ans=%a@\n%!"
                ddepth (var_str c6x)
                pr_ty c6t pr_subst ans;
              raise e *]*)
                  | Contradiction _ (*[* as e *]*) ->
                    (*[* Format.printf
                      "abd_simple: [%d]@ invalid choice 6 reason:@\n%a@\n%!"
                      ddepth pr_exception e; *]*)
                    ());
          (*[* Format.printf
            "abd_simple: [%d]@ recover after choice 6@ %s =@ %a@\n%!"
            ddepth (var_str c6x) pr_ty c6t; *]*)
          () in
        if !richer_answers then (choice6 (); choice1 ())
        else (
          let c6sx =
            if !revert_cst then x, (c_subst_typ c_sb t, lc)
            else sx in
          if !prefer_guess && is_guess_cand ||
             (* TODO: only check if there are negative branches *)
             neg_validate (vs, add_to_varmap full_cand ans) >
             neg_validate (vs, add_to_varmap (c6sx::full_cand) ans)
          then (
            (*[* Format.printf
              "abd_simple: [%d] guess/negation=%b choice inversion@\n%!"
              ddepth (!prefer_guess && is_guess_cand); *]*)
            choice6 (); choice1 ())
          else (choice1 (); choice6 ()));
        step deep c_sb x lc {typ_sub=t; typ_ctx=[]} repls
          is_p bvs vs ans validation rem_cand
    and step deep c_sb x lc loc repls is_p bvs vs ans validation
        (_, full_cand as rem_cand) =
      incr counter; if !counter > !timeout_count then raise Timeout;
      (*[* let ddepth = incr Joint.debug_dep; !Joint.debug_dep in *]*)
      (*[* Format.printf
        "abd_simple-step: [%d] @ loc=%a@ repls=%a@ vs=%s@ ans=%a@ x=%s@ full_cand=%a@\n%!"
        ddepth pr_ty (typ_out loc) pr_subst
        (varmap_of_assoc (List.map (fun (x,y) -> y,(x,dummy_loc)) repls))
        (String.concat ","(List.map var_str vs))
        pr_subst ans (var_str x) pr_subst
        (varmap_of_assoc full_cand); *]*)
      (* Choice 2: remove subterm from answer *)
      let choice2 () =
        let a = fresh_var (typ_sort loc.typ_sub) in
        let repls' = (loc.typ_sub, a)::repls in
        (*[* Format.printf "abd_simple: [%d]@ choice 2@ repls'=@ %a@\n%!"
          ddepth pr_subst
          (varmap_of_assoc (List.map (fun (x,y) -> y,(x,dummy_loc))
                              repls')); *]*)
        let vs' = a::vs in
        let loc' = {loc with typ_sub = TVar a} in
        let t' = typ_out loc' in
        (*[* Format.printf "abd_simple: [%d]@ choice 2@ remove subterm %s =@ %a@\n%!"
          ddepth (var_str x) pr_ty t'; *]*)
        (* FIXME: add [a] to [cparams]? *)
        match typ_next loc' with (* x bound when leaving step *)
        | None ->
          (try
             let c2vs = VarSet.add x (fvs_typ t') in
             let bvs' =
               if is_p then VarSet.union
                   (VarSet.filter (not % q.uni_v) c2vs) bvs
               else bvs in
             let all_new_vs =
               if !verif_all_brs then VarSet.empty
               else connecteds_vs c2vs ans in
             let {cnj_typ=ans'; _} =
               unify ~bvs:bvs' ~sb:ans
                 q [Eqty (TVar x, t', lc)] in
             (*[* Format.printf
               "abd_simple: [%d] validate 2 ans=@ %a@\n%!" ddepth
               pr_subst ans; *]*)
             let validation =
               validate q validation all_new_vs x t' lc in
             (*[* Format.printf "abd_simple: [%d] choice 2 OK@\n%!"
               ddepth; *]*)
             abstract deep c_sb repls' bvs' vs' ans' validation rem_cand
           with Contradiction _ ->
             ())
        | Some loc' ->
          step deep c_sb x lc loc' repls' is_p bvs vs' ans
            validation rem_cand in
      (* Choice 3: try subterms of the subterm *)
      let choice3 () =
        (*[* Format.printf
          "abd_simple: [%d] approaching choice 3@ for@ %a@ @@ %s =@ %a@\n%!"
          ddepth pr_ty loc.typ_sub (var_str x) pr_ty
          (typ_out loc); *]*)
        if typ_sort loc.typ_sub = Type_sort
        then match typ_up loc with
          | None -> ()        
          | Some loc ->
            (*[* Format.printf
              "abd_simple: [%d]@ choice 3@ try subterms@\n%!" ddepth; *]*)
            step deep c_sb x lc loc repls is_p bvs vs ans
              validation rem_cand in
      (* Choice 4: preserve current premise/conclusion subterm for answer *)
      let choice4 () =
        match typ_next loc with
        | None ->
          (try
             let t = typ_out loc in
             (*[* Format.printf
               "abd_simple: [%d] trying choice 4 a=%a@ sb=@ %a@\n%!"
               ddepth pr_formula [Eqty (TVar x, t, lc)] pr_subst ans; *]*)
             let c4vs = VarSet.add x (fvs_typ t) in
             let bvs' =
               if is_p then VarSet.union
                   (VarSet.filter (not % q.uni_v) c4vs) bvs
               else bvs in 
             let all_new_vs =
               if !verif_all_brs then VarSet.empty
               else connecteds_vs c4vs ans in
             let {cnj_typ=ans; _} =
               unify ~bvs:bvs' ~sb:ans
                 q [Eqty (TVar x, t, lc)] in
             (*[* Format.printf
               "abd_simple: [%d] validate 4 ans=@ %a@\n%!"
               ddepth pr_subst ans; *]*)
             let validation =
               validate q validation all_new_vs x t lc in
             (*[* Format.printf "abd_simple: [%d] choice 4 OK@\n%!" ddepth; *]*)
             abstract deep c_sb repls bvs' vs ans
               validation rem_cand
           with Contradiction
                      (*[* (_, msg, Some (ty1, ty2), *]*) _ (*[* ) *]*) ->
             (*[*Format.printf
               "abd_simple: [%d] @ c.4 failed:@ %s@ %a@ %a@\n%!" ddepth
               msg pr_ty ty1 pr_ty ty2;
             (match ty1 with
                TVar v1 ->
                VarSet.iter (fun v2 ->
                    Format.printf
                      "q.uni_v %s=%b; q.uni_v %s=%b; q.cmp_v =%s@\n%!"
                      (var_str v1) (q.uni_v v1)
                      (var_str v2) (q.uni_v v2)
                      (var_scope_str (q.cmp_v v1 v2)))
                  (fvs_typ ty2)
              | _ -> ()); 
             Format.printf "abd_simple: [%d] choice 4 failed@\n%!"
               ddepth;
             *]*)
             incr counter;
             if !counter > !timeout_count then raise Timeout;
             ())
        | Some loc ->
          (*[* Format.printf "abd_simple: [%d] neighbor loc@\n%!" ddepth; *]*)
          step deep c_sb x lc loc repls is_p bvs vs ans
            validation rem_cand in
      (* Choice 5: match subterm with an earlier occurrence *)
      let choice5 () =
        let repl = assoc_all loc.typ_sub repls in
        (*[* Format.printf "abd_simple: [%d]@ choice 5 x=%s@ repls=@ %a@\n%!"
          ddepth (var_str x)
          pr_subst
          (varmap_of_assoc (List.map (fun (x,y) -> y,(x,dummy_loc))
                              repls)); *]*)
        (*[* Format.printf "abd_simple: [%d]@ choice 5@ sub=@ %a@ repl=@ %s@\n%!"
          ddepth pr_ty loc.typ_sub
          (String.concat ", " (List.map var_str repl)); *]*)
        List.iter
          (fun b ->
             let loc' = {loc with typ_sub = TVar b} in
             let t' = typ_out loc' in
             match typ_next loc' with
             | None ->
               (try
                  (*[* Format.printf
                    "abd_simple: [%d]@ c.5 unify x=%s@ t'=%a@ sb=@ %a@\n%!"
                    ddepth (var_str x) pr_ty t' pr_subst ans; *]*)
                  let c5vs = VarSet.add x (fvs_typ t') in
                  let bvs' =
                    if is_p then VarSet.union
                        (VarSet.filter (not % q.uni_v) c5vs) bvs
                    else bvs in
                  let all_new_vs =
                    if !verif_all_brs then VarSet.empty
                    else connecteds_vs c5vs ans in
                  let {cnj_typ=ans'; _} =
                    (*[* try *]*)
                      unify ~bvs:bvs' ~sb:ans
                        q [Eqty (TVar x, t', lc)]
                  (*[* with Terms.Contradiction _ as e ->
                    Format.printf
                      "abd_simple: [%d] @ c.5 above failed:@\n%a@\n%!" ddepth
                      pr_exception e;
                    raise e *]*) in
                  (*[* Format.printf
                    "abd_simple: [%d] validate 5 ans'=@ %a@\n%!"
                    ddepth pr_subst ans'; *]*)
                  let validation =
                  (*[*try*]*)
                    validate q validation all_new_vs x t' lc
                  (*[*with Terms.Contradiction _ as e ->
                       Format.printf
                       "abd_simple: [%d] @ c.5 validate failed:@\n%a@\n%!"
                           ddepth pr_exception e;
                         raise e *]*) in
                  (*[* Format.printf "abd_simple: choice 5 OK@\n%!"; *]*)
                  (*[* Format.printf
                    "abd_simple: [%d]@ choice 5@ match earlier %s =@ %a@\n%!"
                    ddepth (var_str x) pr_ty t'; *]*)
                  abstract deep c_sb repls bvs' vs ans'
                    validation rem_cand
                with Contradiction _ ->
                  incr counter;
                  if !counter > !timeout_count then raise Timeout;
                  ())
             | Some loc' ->
               step deep c_sb x lc loc' repls is_p bvs vs ans
                 validation rem_cand)
          repl in
      if not deep then ()
      else if !more_general
      then (choice2 (); choice3 (); choice4 (); choice5 ())
      else (choice4 (); choice2 (); choice3 (); choice5 ())
    in
    if implies_concl vs ans0 [] then Some ((bvs, (vs, ans0)), validation)
    else
      let {cnj_typ; _} as prem_n_concl =
        prem_and ((* ans @ *)to_formula concl) in
      (* FIXME: hmm... *)
      (* let cnj_typ = list_diff cnj_typ discard in *)
      let guess_cand = cand_var_eqs q bvs prem_n_concl.cnj_typ in
      let c_sb, init_cand =
        revert_uni q ~bvs ~dissociate ans0
          (varmap_to_assoc prem.cnj_typ)
          (varmap_to_assoc prem_n_concl.cnj_typ) in
      (* From longest to shortest. *)
      (* FIXME: revert to shortest-to-longest, have better idea how
         to deal with badly dropped short atoms. *)
      let init_cand =
        unique_sorted
          ~cmp:(fun (v1,(t1,_)) (v2,(t2,_)) ->
              let c = typ_size t2 - typ_size t1 in
              if c=0 then Stdlib.compare (v1,t1) (v2,t2) else c)
          init_cand in
      (*[* Format.printf
        "abd_simple: before xcrosses filtering@\ninit=@ %a@\nguess=@ %a@\n%!"
        pr_subst (varmap_of_assoc init_cand)
        pr_subst (varmap_of_assoc guess_cand); *]*)
      let filter_cand = List.filter
          (fun (v,(t,_)) ->
             not (VarSet.mem v bvs) ||
             not (crosses_xparams ~cmp_v:q.cmp_v ~bvs:obvs
                    (VarSet.add v (fvs_typ t)))) in
      let init_cand = filter_cand init_cand
      and guess_cand = filter_cand guess_cand in
      (*[* Format.printf
        "abd_simple: xcrosses filtered@\ninit=@ %a@\nguess=@ %a@\n%!"
        pr_subst (varmap_of_assoc init_cand)
        pr_subst (varmap_of_assoc guess_cand); *]*)
      try
        if not !more_general
        then abstract false c_sb [] bvs vs ans0
            validation (guess_cand, init_cand);
        (*[* Format.printf
          "abd_simple: starting full depth (choices 1-6)@\n%!"; *]*)
        abstract true c_sb [] bvs vs ans0
          validation (guess_cand, init_cand); None
      with Result (bvs, vs, ans, validation) ->
        (*[* Format.printf "abd_simple: Final validation@\n%!"; *]*)
        let {cnj_typ=ans; cnj_num; cnj_so=_} =
          unify ~bvs q (to_formula ans) in
        assert (cnj_num = []);
        (*[* Format.printf
          "abd_simple: Final validation passed@\nans=%a@\n%!"
          pr_subst ans; *]*)
        Some ((bvs, cleanup q vs ans), validation)
  with
  | Contradiction _ (*[* as e *]*) ->
    (*[* Format.printf
      "abd_simple: conflicts with premises exc=@ %a@\nskip=%d,@ vs=@ %s;@ ans0=@ %a@ --@\n@[<2>%a@ ⟹@ %a@]@\n%!"
      pr_exception e
      !skip (String.concat "," (List.map var_str vs))
      pr_subst ans0 pr_subst prem.cnj_typ pr_subst concl; *]*)
    None          (* subst_solved or implies_concl *)
  | Timeout ->
    (*[* Format.printf
      "abd_simple: TIMEOUT conflicts with premises skip=%d,@ \
       vs=@ %s;@ ans0=@ %a@ --@\n@[<2>%a@ ⟹@ %a@]@\n%!"
      !skip (String.concat "," (List.map var_str vs))
      pr_subst ans0 pr_subst prem.cnj_typ pr_subst concl; *]*)
    abd_timeout_flag := true;
    None

(* let max_skip = ref 20 *)

module TermAbd = struct
  type accu = VarSet.t * (var_name list * subst)
  type args = VarSet.t * quant_ops * bool
  type answer = var_name list * subst
  type discarded = answer
  (* premise including alien premise, conclusion *)
  type branch = sep_formula * subst
  type br_state = subst * NumS.state * OrderS.state * LatticeS.state
  type validation = t_validation

  let abd_fail_timeout = fail_timeout_count
  let abd_fail_flag = abd_fail_flag

  let abd_simple (obvs, q, dissociate) ~discard ~validation
      ~validate ~neg_validate
      (bvs, acc) br =
    abd_simple q ~obvs ~bvs ~dissociate ~validation ~neg_validate
        ~discard 0 acc br

  let extract_ans (bvs, vs_ans) = vs_ans
  let discard_ans = extract_ans

  let concl_of_br (prem, concl) = to_formula concl

  let is_taut (vs, ans) = VarMap.is_empty ans

  let pr_branch pp (prem, concl) =
    Format.fprintf pp "@[<2>%a@ ⟹@ %a@]"
      pr_subst prem.cnj_typ pr_subst concl

  let pr_ans pp (vs, ans) = pr_subst pp ans
end

module JCA = Joint.JointAbduction (TermAbd)

let abd_typ q ~bvs ?(dissociate=false) ~validation ~neg_validate ~discard
    (brs : TermAbd.branch list) =
  (*[* Format.printf "abd_typ:@ bvs=@ %a@\n%!"
    pr_vars bvs; *]*)
  abd_timeout_flag := false;
  let alien_vs = ref [] in
  let alien_eqs = ref VarMap.empty in
  let rec purge = function
    | t when typ_sort t <> Type_sort ->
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
  (*[* Format.printf "abd_typ: alien_eqs=%a@\n%!"
    pr_subst !alien_eqs; *]*)
  let validate _ _ = () in
  let cand_bvs, (vs, ans) =
    JCA.abd (bvs, q, dissociate) ~discard validation ~validate ~neg_validate
      (bvs, ([], VarMap.empty)) brs in
  (*[* Format.printf "abd_typ: result vs=%s@\nans=%a@\n%!"
    (String.concat ","(List.map var_str vs))
    pr_subst ans; *]*)
  let ans =
    if dissociate
    then VarMap.map (fun (t,lc) -> purge t, lc) ans
    else ans in
  let vs = !alien_vs @ vs in
  (*[* Format.printf "abd_typ: dissociated %b vs=%s@\nalien=@ %a@\nans=%a@\n%!"
    dissociate (String.concat ","(List.map var_str vs))
    pr_subst !alien_eqs
    pr_subst ans; *]*)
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

let abd_mockup_num q ~bvs brs =
  (* Do not change the order and no. of branches afterwards. *)
  let brs_typ, brs_num = List.split
      (map_some (fun (prem, concl) ->
           let prems_opt =
             try Some (unify ~use_quants:false q prem)
             with Contradiction _ -> None in
           match prems_opt with
           | Some prem ->
             if List.exists
                 (function CFalse _ -> true | _ -> false) prem.cnj_so
             then None
             else                          (* can raise Contradiction *)
               let {cnj_typ=concl_typ; cnj_num=concl_num; cnj_ord=concl_ord;
                    cnj_lat=concl_lat; cnj_so=concl_so} =
                 solve ~use_quants:false q concl in
               List.iter (function
                   | CFalse loc ->
                     raise (Contradiction (Type_sort,
                                           "assert false is possible", None, loc))
                   | _ -> ()) concl_so;
               if not (is_right (NumS.satisfiable concl_num))
                  || not (is_right (OrderS.satisfiable concl_ord))
                  || not (is_right (LatticeS.satisfiable concl_lat)) then None
               else Some ((prem, concl_typ),
                          (prem.cnj_num, concl_num))
           | None -> None)
          brs) in
  let verif_brs = List.map2
      (fun (prem, concl_ty) (_, concl_num) ->
         VarSet.union (fvs_sb prem.cnj_typ)
           (VarSet.union (NumDefs.fvs_formula prem.cnj_num)
              (VarSet.union (fvs_sb concl_ty)
                 (NumDefs.fvs_formula concl_num))),
         prem, concl_ty, concl_num)
      brs_typ brs_num in
  let validation =
    map_some
      (fun (br_vs, prem, concl_ty, concl_num) ->
         (* Do not use quantifiers, because premise is in the conjunction. *)
         (* TODO: after cleanup optimized in abd_simple, pass clean_ans
            and remove cleanup here *)
         try
           let {cnj_typ=sb_ty; cnj_num=ans_num; cnj_ord=ans_ord; cnj_lat=ans_lat; cnj_so=_} =
             combine_sbs q [prem.cnj_typ; concl_ty] in
           let cnj_num = ans_num @ prem.cnj_num @ concl_num in
           let cnj_ord = ans_ord @ prem.cnj_ord in
           let cnj_lat = ans_lat @ prem.cnj_lat in
           Some (br_vs, (sb_ty, NumS.satisfiable_exn cnj_num,
                         OrderS.satisfiable_exn cnj_ord,
                         LatticeS.satisfiable_exn cnj_lat))
         with Contradiction _ -> None)
      verif_brs in
  let neg_validate _ = 0 in
  try
    let cand_bvs, alien_eqs, tvs, ans_typ, more_in_brs =
      abd_typ q ~bvs ~validation ~neg_validate ~discard:[] brs_typ in
    Some (List.map2
            (fun (prem_num,concl_num) (more_p, more_c) ->
               prem_num @ more_p.cnj_num,
               concl_num @ more_c.cnj_num)
            brs_num more_in_brs)
  with Suspect _ -> None

type discarded =
  (TermAbd.answer list, NumDefs.formula list,
   OrderDefs.formula list, LatticeDefs.formula list, unit) sep_sorts

let rec trim_atoms unneeded kept = function
  | [] -> List.rev kept
  | a::rest ->
    if unneeded a (List.rev_append kept rest) then trim_atoms unneeded kept rest
    else trim_atoms unneeded (a::kept) rest

let dropped_atoms raw kept =
  let remove_one x xs =
    let rec aux acc = function
      | [] -> None
      | y::ys when NumDefs.eq_atom x y -> Some (List.rev_append acc ys)
      | y::ys -> aux (y::acc) ys in
    aux [] xs in
  let rec aux remaining acc = function
    | [] -> List.rev acc
    | a::rest ->
      match remove_one a remaining with
      | Some remaining' -> aux remaining' acc rest
      | None -> aux remaining (a::acc) rest in
  aux kept [] raw

let rec is_integral_num_term = function
  | NumDefs.Cst (i, j) | NumDefs.Lin (i, j, _) -> j <> 0 && i mod j = 0
  | NumDefs.Add ts | NumDefs.Mul ts -> List.for_all is_integral_num_term ts

let is_integral_num_atom = function
  | NumDefs.Eq (t1, t2, _) | NumDefs.Leq (t1, t2, _) ->
    is_integral_num_term t1 && is_integral_num_term t2
  | NumDefs.Opti _ | NumDefs.Subopti _ -> false

let abd q ~bvs ~xbvs ?orig_ren ?b_of_v ~upward_of ~nonparam_vars
    ?(iter_no=2) ?trace_site ?(recover_caller=false) ?(call_inputs=[])
    ?(allow_fractional=fun _ -> true) ~discard brs neg_brs =
  Defs.clear_abduction_flags ();
  let dissociate = iter_no <= 0 in
  (* Do not change the order and no. of branches afterwards. *)
  (*[* Format.printf "abd: iter_no=%d prepare branches@\n%!" iter_no; *]*)
  let brs_quads =
      map_some (fun (nonrecursive_branch, chi_pos, prem, concl) ->
           let prems_opt =
             try Some (unify ~use_quants:false q prem)
             with Contradiction _ as e ->
               if !nodeadcode then (deadcode_flag := true; raise e)
               else None in
           match prems_opt with
           | Some prem ->
             if List.exists
                 (function CFalse _ -> true | _ -> false) prem.cnj_so
             then None
             else
               let ord_prem_ok =
                 match OrderS.satisfiable prem.cnj_ord with
                 | Right _ -> true
                 | Left e ->
                   if !nodeadcode then (deadcode_flag := true; raise e)
                   else false in
               let lat_prem_ok =
                 if not ord_prem_ok then false
                 else
                   match LatticeS.satisfiable prem.cnj_lat with
                   | Right _ -> true
                   | Left e ->
                     if !nodeadcode then (deadcode_flag := true; raise e)
                     else false in
               if not lat_prem_ok then None
               else                          (* can raise Contradiction *)
                 let concl = solve ~use_quants:false q concl in
                 (*[* if concl.cnj_so <> [] then Format.printf
                     "abd-br: concl-so=%a@\n%!" pr_formula concl.cnj_so; *]*)
                 assert (concl.cnj_so = []);
                 if not (is_right (NumS.satisfiable prem.cnj_num)) then None
                 else (
                   (*[* Format.printf "br-num: prem=%a; concl=%a@\n%!"
                     NumDefs.pr_formula prem.cnj_num
                     NumDefs.pr_formula concl.cnj_num; *]*)
                   Some ((prem, concl.cnj_typ),
                         (nonrecursive_branch, chi_pos, prem.cnj_num, concl.cnj_num),
                         (nonrecursive_branch, chi_pos, prem.cnj_ord, concl.cnj_ord),
                         (nonrecursive_branch, chi_pos, prem.cnj_lat, concl.cnj_lat)))
           | None -> None)
          brs in
  let brs_typ = List.map (fun (a, _, _, _) -> a) brs_quads in
  let brs_num = List.map (fun (_, b, _, _) -> b) brs_quads in
  let brs_ord = List.map (fun (_, _, c, _) -> c) brs_quads in
  let brs_lat = List.map (fun (_, _, _, d) -> d) brs_quads in
  (* Negative constraint prior to abduction. *)
  let neg_cns_pre =
    if not !neg_before_abd || iter_no < !term_neg_since then []
    else map_some
        (fun (cnj, loc) ->
           try
             (*[* Format.printf
               "abd-neg-pre: trying neg=%a...@\n%!" pr_formula cnj;
              *]*)
             let cnj = unify ~use_quants:false q cnj in
             if not (is_right (OrderS.satisfiable cnj.cnj_ord))
                || not (is_right (LatticeS.satisfiable cnj.cnj_lat)) then None
             else Some (cnj, loc)
           with Contradiction _ -> None)
        neg_brs in
  let verif_brs = List.map
      (fun ((prem, concl_ty), (_, _, prem_num, concl_num),
            (_, _, prem_ord, concl_ord), (_, _, prem_lat, concl_lat)) ->
         VarSet.union (fvs_sb concl_ty)
           (VarSet.union (NumDefs.fvs_formula concl_num)
              (VarSet.union (OrderDefs.fvs_formula concl_ord)
                 (LatticeDefs.fvs_formula concl_lat))),
         prem, concl_ty, prem_num @ concl_num, prem_ord @ concl_ord, prem_lat @ concl_lat)
      brs_quads in
  let validation =
    map_some
      (fun (br_vs, prem, concl_ty, concl_num, concl_ord, concl_lat) ->
         try
           (* Do not use quantifiers, because premise is in the conjunction. *)
           (* TODO: after cleanup optimized in abd_simple, pass clean_ans
              and remove cleanup here *)
           let {cnj_typ=sb_ty; cnj_num=ans_num; cnj_ord=ans_ord; cnj_lat=ans_lat; cnj_so=_} =
             combine_sbs q [prem.cnj_typ; concl_ty] in
           let cnj_num = ans_num @ prem.cnj_num @ concl_num in
           let cnj_ord = ans_ord @ prem.cnj_ord @ concl_ord in
           let cnj_lat = ans_lat @ prem.cnj_lat @ concl_lat in
           Some (br_vs, (sb_ty, NumS.satisfiable_exn cnj_num,
                         OrderS.satisfiable_exn cnj_ord,
                         LatticeS.satisfiable_exn cnj_lat))
         with Contradiction _ -> None)
      verif_brs in
  (* Calls instantiate polymorphic inputs independently. Each call gets
     a separate consistency check on the candidate. *)
  let call_val_states = map_some (fun sample ->
      try
        let vs = VarSet.union (fvs_sb sample.cnj_typ)
            (VarSet.union (NumDefs.fvs_formula sample.cnj_num)
               (VarSet.union (OrderDefs.fvs_formula sample.cnj_ord)
                  (LatticeDefs.fvs_formula sample.cnj_lat))) in
        let st_num = NumS.satisfiable_exn sample.cnj_num in
        let st_ord = OrderS.satisfiable_exn sample.cnj_ord in
        let st_lat = LatticeS.satisfiable_exn sample.cnj_lat in
        Some (vs, (sample.cnj_typ, st_num, st_ord, st_lat))
      with Contradiction _ -> None) call_inputs in
  let validation = call_val_states @ validation in
  (* TODO: could be optimized too. *)
  let neg_validate (vs, ans) =
    (* Returns the number of negative constraints not contradicted by
       the answer, i.e. the closer to 0 the better. *)
    (*[* Format.printf "Abd.neg_validate: for ans=@ %a@\n%!"
      pr_subst ans; *]*)
    List.fold_left
      (fun acc (cnj, _) ->
         acc +
           try
             (*[* Format.printf
               "Abd.neg_validate: checking cnj_typ=@ %a@\n%!"
               pr_subst cnj.cnj_typ; *]*)
             ignore
               (combine_sbs ~use_quants:false q [cnj.cnj_typ; ans]);
             (*[* Format.printf "not contradicted@\n%!"; *]*)
             1
           with Contradiction _ ->
             (*[* Format.printf "success: contradicted@\n%!"; *]*)
             0)
      0 neg_cns_pre in
  let neg_term =
    (* Select [bvs] variables equated with constructors participating in
       phantom type families. Filter candidates through validation. *)
    let dsjs =
      (* TODO: For now, we conjoin multiple disjuncts rather than
         choosing one; reconsider since it might not be consistent. *)
      concat_map
        (fun (cnj, loc) ->
           map_some
             (function
               | v, (TCons (c_name, args), loc)
                 when VarSet.mem v bvs &&
                      Hashtbl.mem Infer.phantom_enumeration c_name ->
                 let enum =
                   Hashtbl.find Infer.phantom_enumeration c_name in
                 let enum =
                   List.filter
                     (fun name ->
                        try
                          ignore (validate q validation
                                    (VarSet.singleton v)
                                    v (TCons (name, [])) loc); true
                        with Contradiction _ -> false)
                     enum in
                 if enum = [] then None
                 else Some (v, (enum, loc))
               | _ -> None)
             (varmap_to_assoc cnj.cnj_typ))
        neg_cns_pre in
    (* Coordinate with other negative constraints, and select the
       unambiguous ones. *)
    let dsjs = List.map
        (function
          | v, (names, loc)::rem_names ->
            v, List.fold_left list_inter names (List.map fst rem_names), loc
          | _ -> assert false)
        (collect dsjs) in
    map_some
      (function
        | v, [name], loc -> Some (v, (TCons (name, []), loc))
        | _ -> None)
      dsjs in
  let neg_term = varmap_of_assoc neg_term in
  (*[* if !neg_before_abd && iter_no >= !term_neg_since then
    Format.printf "neg_term=%a@\n" pr_subst neg_term; *]*)
  (* We do not remove nonrecursive branches for types -- it will help
     other sorts do better validation. *)
  let cand_bvs, alien_eqs, tvs, ans_typ, more_in_brs =
    try
      abd_typ q ~bvs ~dissociate ~validation ~neg_validate
        ~discard:discard.at_typ
        ((sep_formulas [], neg_term)::brs_typ)
    with Suspect (cnj, lc) ->
      (*[* Format.printf
        "abd: fallback abd_typ loc=%a@\nsuspect=%a@\n%!"
        pr_loc lc pr_formula cnj;
       *]*)
      raise (NoAnswer (Type_sort, "term abduction failed", None, lc)) in
  (* Drop the pseudo-branch with term negation. *)
  let more_in_brs = List.tl more_in_brs in
  let verif_brs_num = List.map2
      (fun (nonrecursive_branch, chi_pos, prem, concl) (more_p, more_c) ->
         nonrecursive_branch, chi_pos, more_p.cnj_num @ prem, more_c.cnj_num @ concl)
      brs_num more_in_brs in
  let verif_brs_ord = List.map2
      (fun (nonrecursive_branch, chi_pos, prem, concl) (more_p, more_c) ->
         nonrecursive_branch, chi_pos, more_p.cnj_ord @ prem, more_c.cnj_ord @ concl)
      brs_ord more_in_brs in
  let verif_brs_lat = List.map2
      (fun (nonrecursive_branch, chi_pos, prem, concl) (more_p, more_c) ->
         nonrecursive_branch, chi_pos, more_p.cnj_lat @ prem, more_c.cnj_lat @ concl)
      brs_lat more_in_brs in
  (* OK, we can change [brs_num] now. *)
  let brs_num = List.filter
      (fun (_, _, _, concl) -> concl<>[]) verif_brs_num in
  let brs_ord = List.filter
      (fun (_, _, _, concl) -> concl<>[]) verif_brs_ord in
  let brs_lat = List.filter
      (fun (_, _, _, concl) -> concl<>[]) verif_brs_lat in
  (* Filter out negated constraints that already are contradicted. Of
     the result, use only sorts other than [Type_sort] as negated
     constraints. *)
  let neg_cns_post =
    if iter_no < !num_neg_since +
                   (if !OCaml.drop_assert_false then 0 else 1) then []
    else map_some
        (fun (cnj, loc) ->
           try
             (*[* Format.printf
               "abd-neg: trying neg=%a...@\n%!" pr_formula cnj;
              *]*)
             let cnj =
               combine_sbs ~use_quants:false q ~more_phi:cnj [ans_typ] in
             if not (is_right (OrderS.satisfiable cnj.cnj_ord))
                || not (is_right (LatticeS.satisfiable cnj.cnj_lat)) then None
             else Some (cnj, loc)
           with Contradiction _ -> None)
        neg_brs in
  let all_input a =
    let vs = NumDefs.fvs_atom a in
    not (VarSet.is_empty vs) &&
    VarSet.for_all (fun v -> VarSet.mem v bvs || q.uni_v v) vs in
  let still_excludes ~sat guards full =
    let unsat atoms guard = not (is_right (sat (atoms @ guard))) in
    let excluded = List.filter (unsat full) guards in
    fun atoms -> List.for_all (unsat atoms) excluded in
  let at_call atoms (i, rn) =
    let vars = try List.assoc i xbvs with Not_found -> VarSet.empty in
    map_some (fun atom ->
        let vs = NumDefs.fvs_atom atom in
        if VarSet.is_empty vs || not (VarSet.subset vs vars) then None
        else Some (NumDefs.hvsubst_atom rn atom)) atoms in
  let satisfies_checks ~extend ~impl state checks =
    List.for_all (fun (prem, concl) ->
        try impl (extend state prem) concl
        with Contradiction _ -> true) checks in
  (* A private call witness can imply a public input bound even when
     some public inputs admit no such witness. Split exports the owner's
     constraints. Check redundancy there before dropping an owned atom. *)
  let interface_redundant ~sat_local ~impl a atoms =
    let vs = NumDefs.fvs_atom a in
    List.for_all (fun (_, scope) ->
        not (VarSet.subset vs scope) ||
        let local = List.filter (fun x -> VarSet.subset (NumDefs.fvs_atom x) scope) atoms in
        impl (sat_local local) [a]) xbvs in
  let integer_linear = function
    | (NumDefs.Eq _ | NumDefs.Leq _) as atom ->
      VarSet.for_all (fun v -> var_sort v = Int_sort) (NumDefs.fvs_atom atom)
    | _ -> false in
  let concluded_under ?(strict=false) prem =
    concat_map
      (fun (_, _, prem2, concl2) ->
         if NumDefs.subformula prem2 prem &&
            (not strict || not (NumDefs.subformula prem prem2))
         then concl2 else [])
      verif_brs_num in
  let neg_num ~stage ans_num =
    if neg_cns_post = [] then [], [], 0, 0
    else
      (* Branches to verify disjuncts from negative
         constraints. Coalesce facts from subsumed branches. *)
      let verif_cns_num =
        map_some
          (fun (_,_,prem,_) ->
             (*[* Format.printf
               "abd-neg: verif_br prem=@ %a@\n%!" NumDefs.pr_formula
               prem; *]*)
             let allconcl = concluded_under prem in
             try
               let full = NumS.satisfiable_exn (ans_num @ prem @ allconcl) in
               let prem_st =
                 if allconcl = [] then Lazy.from_val full
                 else lazy (
                   (* Keep conclusions from strictly weaker enclosing premises
                      so local guard bindings (such as [if 1 <= n]) remain
                      connected to input variables, while excluding this
                      branch's own conclusions. *)
                   let enclosing = concluded_under ~strict:true prem in
                   NumS.satisfiable_exn (ans_num @ prem @ enclosing)) in
               Some (prem_st, full)
             with Contradiction _ -> None)
          verif_brs_num in
      (* Filter out already solved negative constraints and pure-order guards. *)
      let num_neg_cns = map_some
          (fun (c,lc)->
             let cnj = c.cnj_num in
             if cnj = [] && (c.cnj_ord <> [] || c.cnj_lat <> []) then None else
             let elimvs =
               VarSet.diff (NumDefs.fvs_formula cnj) bvs in
             try Some (cnj, snd (NumS.simplify q elimvs cnj), lc)
             with Contradiction _ -> None)
          neg_cns_post in
      (* Partition into satisfiable guards and guards that already contradict
         themselves under min/max splitting. Isolating live guards keeps an
         impossible guard from injecting local restrictions or skewing the
         separator search. *)
      let sorted_live cnj =
        NumS.satisfiable_sorted ~max_rows:!NumS.search_max_rows cnj in
      let live_neg, dead_neg =
        let rec partition live dead = function
          | [] -> List.rev live, List.rev dead
          | (orig, guard, lc) :: rest ->
            (match NumS.satisfiable (ans_num @ guard) with
             | Right st when sorted_live (ans_num @ orig) ->
               let guard_st = if ans_num = [] then Some st else None in
               partition ((orig, guard, lc, guard_st) :: live) dead rest
             | _ ->
               partition live ((orig, guard, lc) :: dead) rest) in
        partition [] [] num_neg_cns in
      let live_origs = List.map (fun (orig, _, _, _) -> orig) live_neg in
      let live_raw =
        if live_neg = [] then []
        else
          NumS.negation_elim_pre_solved q ~bvs ~verif_cns:verif_cns_num
            (List.map (fun (_, guard, lc, st) -> guard, lc, st) live_neg) in
      let live_proposal =
        if live_raw = [] then []
        else
          let excludes = still_excludes ~sat:NumS.satisfiable live_origs (ans_num @ live_raw) in
          let step1 =
            trim_atoms (fun a others ->
                not (all_input a) && excludes (ans_num @ others))
              [] live_raw in
          trim_atoms (fun a others ->
              all_input a && excludes (ans_num @ others))
            [] step1 in
      (* Guards already proved unsatisfiable by [NumS.satisfiable] or
         [sorted_live] need no exclusion; skip [NumS.negation_elim] and
         [sparse_separating_guard] on [dead_neg] so impossible guards neither
         spend separator work nor inject conflicting hints. *)
      let live_count = List.length live_neg
      and dead_count = List.length dead_neg in
      if Trace.enabled () && num_neg_cns <> [] then (
        let kept = live_proposal in
        let dropped = dropped_atoms live_raw kept in
        Trace.neg_num ~iter_no ~site:trace_site ~stage
          ~live:live_count ~dead:dead_count
          ~kept:(pr_to_str NumDefs.pr_formula kept)
          ~dropped:(pr_to_str NumDefs.pr_formula dropped));
      live_proposal, live_origs, live_count, dead_count in
  let run_num_abd = not dissociate && not !no_num_abduction in
  (* Drop integer-linear inequalities that a branch's integral premise atoms,
     the integral equations concluded under equivalent enforced premises, and
     the integral equations and inequalities concluded under strictly weaker
     enforced premises already entail over the integers and not over the
     rationals. Filtering non-integral rational atoms (such as fractional
     bounds from an earlier rational pass) out of the integer-entailment
     hypotheses keeps the fixpoint loop from dropping the goal that tightens
     them, while the vacuity guard still checks the full [hyps]. Equations
     stay in [concl], and strictly weaker premises form a strict subformula
     order, so every answer still entails the dropped goals over the
     integers. *)
  let proved_verif_brs_num, brs_num =
    if not run_num_abd then verif_brs_num, brs_num
    else
      let has_extremum =
        List.exists (function NumDefs.Opti _ | NumDefs.Subopti _ -> true | _ -> false) in
      let is_int_ineq = function
        | NumDefs.Leq _ as atom ->
          integer_linear atom && not (VarSet.is_empty (NumDefs.fvs_atom atom))
        | _ -> false in
      let enforced_verif_brs_num =
        List.filter
          (fun (nonrecursive_branch, _, _, _) ->
             NumS.branch_enforced ~iter_no nonrecursive_branch)
          verif_brs_num in
      (* Hypotheses for a branch with premise [prem]: equations and
         inequalities concluded under strictly weaker enforced premises
         (acyclic by strict subformula order, so two branches can never
         discharge each other), plus equations concluded under equivalent
         enforced premises (equations are never dropped). *)
      let hyps_under prem =
        concat_map
          (fun (_, _, prem2, concl2) ->
             if not (NumDefs.subformula prem2 prem)
             then []
             else if NumDefs.subformula prem prem2 then
               List.filter (function NumDefs.Eq _ -> true | _ -> false) concl2
             else
               List.filter (function NumDefs.Eq _ | NumDefs.Leq _ -> true | _ -> false) concl2)
          enforced_verif_brs_num in
      let charge = NumS.search_row_charge "abd.prove_integer_goals" in
      let prove_integer_goals (nonrecursive_branch, chi_pos, prem, concl as br) =
        if has_extremum prem || not (List.exists is_int_ineq concl) then br, []
        else
          let hyps = prem @ hyps_under prem in
          let int_hyps =
            List.filter
              (fun a -> is_integral_num_atom a || allow_fractional a)
              hyps in
          if int_hyps = [] then br, []
          else
            try
              match NumS.satisfiable_charged ~charge hyps with
              | Left _ -> br, []
              | Right rat_state ->
                let unproved = List.filter (fun a ->
                    is_int_ineq a && not (NumS.implies_cnj_charged ~charge rat_state [a]))
                    concl in
                if unproved = [] then br, []
                else
                  match NumS.satisfiable_charged ~charge ~round_int:true int_hyps with
                  | Left _ -> br, []
                  | Right int_state ->
                    let proved = List.filter (fun a ->
                        NumS.implies_cnj_charged ~charge ~round_int:true int_state [a])
                        unproved in
                    if proved = [] then br, []
                    else if not (NumS.satisfiable_sorted_charged ~charge ~on_limit:false hyps) then br, []
                    else
                      let kept = List.filter (fun a ->
                          not (List.exists (fun p -> p == a) proved))
                          concl in
                      (nonrecursive_branch, chi_pos, prem, kept), proved
            with
            | NumS.Projection_limit | NumS.Nonlinear_elimination -> br, []
            | Failure msg when msg = "int_of_big_int" -> br, [] in
      let proved_verif, proved_lists =
        List.split (List.map prove_integer_goals verif_brs_num) in
      let proved = List.concat proved_lists in
      if Trace.enabled () && proved <> [] then
        Trace.num_proved ~iter_no ~site:trace_site
          ~goals:(pr_to_str NumDefs.pr_formula proved);
      (* Keep branches that originally had goals, even if every goal was proved,
         so premise liveness checks still run under [!nodeadcode]. *)
      let pruned_brs =
        List.fold_right2
          (fun (_, _, _, orig_concl) proved_br acc ->
             if orig_concl <> [] then proved_br :: acc else acc)
          verif_brs_num proved_verif [] in
      proved_verif, pruned_brs in
  let live_proposal, live_origs, live_count, dead_count =
    if !neg_before_abd then neg_num ~stage:"search" []
    else [], [], 0, 0 in
  (*[* Format.printf "abd: solve for numbers@\n%!"; *]*)
  let nvs, ans_num, used_search_neg =
    if not run_num_abd then [], [], []
    else
      try
        (* [tvs] includes alien variables! *)
        let caller_checks =
          if recover_caller && neg_brs=[] then
            Some (List.map (fun (_, _, prem, concl) -> prem, concl) proved_verif_brs_num)
          else None in
        let run_abd ?(required=true) ~round_int neg_atoms =
          NumS.abd q ~bvs ~xbvs ?orig_ren ?b_of_v ~upward_of ~nonparam_vars ?caller_checks
            ~required ~discard:discard.at_num ~iter_no ?trace_site ~round_int
            (* [true] means non-recursive *)
            ((true, [], [], neg_atoms)::brs_num) in
        let saved_deadcode = !deadcode_flag in
        let hit_num_budget () =
          !NumS.abd_timeout_flag || !NumS.abd_candidates_flag || !NumS.abd_fail_flag in
        let choose round_int =
          let nvs, ans_num = run_abd ~round_int live_proposal in
          nvs, ans_num, live_proposal in
        let integer_goal = function
          | A (Num_atom atom) ->
            integer_linear atom && not (VarSet.is_empty (NumDefs.fvs_atom atom))
          | _ -> false in
        let integer_linear_problem neg_atoms =
          let linear = List.for_all integer_linear in
          linear neg_atoms &&
          List.for_all (fun (_, _, prem, concl) -> linear prem && linear concl)
            brs_num in
        (* Returns [Ok res] on success, or [Error (exn, budget_stopped)] after
           restoring the primary failure's flags for reporting. Capturing
           [budget_stopped] before restoring the rational failure's flags
           catches pool exhaustion, local budget caps, and projection limits
           hit during [abd.rounded_retry]. *)
        let solve_with neg_atoms run_fn =
          try
            Ok (run_fn false)
          with
          | Suspect (goal, _) as first
            when List.exists integer_goal goal && integer_linear_problem neg_atoms ->
            (* Keep the rounded retry for goals the pre-check cannot decide
               beforehand, namely equations between locals and goals that
               require atoms from the abduced answer. Package choices with
               extrema or rational keys keep their existing search. *)
            let rational_flags = NumS.save_abd_flags () in
            let rational_budget = hit_num_budget () in
            let failed_deadcode = !deadcode_flag in
            deadcode_flag := saved_deadcode;
            NumS.clear_abd_flags ();
            let retry_budget = ref false in
            (match NumS.with_retry_budget ~check:"abd.rounded_retry" (fun () ->
                 try Some (run_fn true)
                 with
                 | NoAnswer _ ->
                   retry_budget := true;
                   None
                 | Suspect _ | Contradiction _ ->
                   if hit_num_budget () then retry_budget := true;
                   None) with
             | Some (Some res) -> Ok res
             | outcome ->
               let budget_stopped =
                 rational_budget || !retry_budget || outcome = None in
               deadcode_flag := failed_deadcode;
               NumS.restore_abd_flags rational_flags;
               Error (first, budget_stopped))
          | (Contradiction _ | Suspect _) as exn ->
            Error (exn, hit_num_budget ()) in
        NumS.clear_abd_flags ();
        match solve_with live_proposal choose with
        | Ok res -> res
        | Error (first, budget_stopped)
          when live_proposal <> [] && discard.at_num = [] && not budget_stopped ->
          (* A negative proposal from [neg_num] can contradict the positive
             obligations (for example, negating a return-type equality forced
             by a live arm) or be mutually inconsistent across arms. When
             the positive obligations alone are solvable without hitting a
             numeric budget limit, return that answer so
             [Invariants.check_neg_clause] can name the reachable
             [assert false] at its location. Mark the probe optional so a
             projection cap there does not consume a guarded search's
             required-projection allowance. *)
          let failed_flags = NumS.save_abd_flags ()
          and failed_deadcode = !deadcode_flag in
          NumS.clear_abd_flags ();
          deadcode_flag := saved_deadcode;
          (match
             try
               solve_with [] (fun round_int ->
                   let nvs, ans_num = run_abd ~required:false ~round_int [] in
                   nvs, ans_num, [])
             with NoAnswer _ -> Error (first, true)
           with
           | Ok res -> res
           | Error _ ->
             NumS.restore_abd_flags failed_flags;
             deadcode_flag := failed_deadcode;
             raise first)
        | Error (first, _) -> raise first
      with
      | Contradiction _ as e ->
        (*[* Format.printf "abd: num dead code@\n%!"; *]*)
        raise e
      | Suspect (cnj, lc) ->
        (*[* Format.printf
          "abd: fallback NumS.abd loc=%a@\nsuspect=%a@\n%!"
          pr_loc lc pr_formula cnj;
         *]*)
        let lc =
          if lc.call_guards = [] then lc else
          (* An independent contradiction can explain the failed branch
             even when it also contains a guarded call. *)
          let atoms = map_some (function
              | A (Num_atom atom) -> Some (guard_calls (NumDefs.atom_loc atom), atom)
              | _ -> None) cnj in
          let ordinary, guarded = List.partition (fun (calls, _) -> calls = []) atoms in
          let ordinary = List.map snd ordinary in
          let satisfiable = NumS.satisfiable ~max_rows:1000 in
          try match satisfiable ordinary with
            | Left (Contradiction (_, _, _, where)) when where <> dummy_loc -> where
            | Left (Contradiction _) -> {lc with call_guards = []}
            | Right _ ->
              (match guard_calls lc with
               | _::_::_ as calls ->
                 let fails_at call =
                   (* A row derived from several calls cannot isolate one. *)
                   let local = List.filter_map (fun (uses, atom) ->
                       if uses = [call] then Some atom else None) guarded in
                   match satisfiable (ordinary @ local) with
                   | Left (Contradiction _) -> true
                   | Left exn -> raise exn
                   | Right _ -> false in
                 (match List.filter fails_at calls with
                  | [call] ->
                    {lc with call_guards = List.filter (fun (use, _) -> use = call) lc.call_guards}
                  | _ -> lc)
               | _ -> lc)
            | _ -> lc
          with NumS.Projection_limit -> lc in
        raise (NoAnswer (Num_sort, "numerical abduction failed",
                         None, lc)) in
  (* Different orders of the numeric premise cases can introduce a caller
     bound before another branch supplies the equations that prove it.
     Check the complete positive obligations before sending it to Split. *)
  let ans_num =
    if neg_brs <> [] || discard.at_num <> [] ||
       not (List.exists (function NumDefs.Subopti _ -> true | _ -> false) ans_num)
    then ans_num else
    (* Removing an input bound can preserve today's result and lose the
       same bound at a recursive call. Preserve the call obligations
       already established by the full answer, including empty conclusions. *)
    let checks =
      if not (recover_caller && Strategy.on Strategy.recover_caller)
      then List.map (fun (_, _, p, c) -> p, c) brs_num
      else
        let full = lazy (NumS.satisfiable_exn ans_num) in
        List.map (fun (_, uses, prem, concl) ->
            let obligations = concat_map (at_call ans_num) uses in
            let holds =
              if obligations = [] then [] else
              try
                let state = NumS.satisfiable_exn ~state:(Lazy.force full) prem in
                List.filter (fun atom -> NumS.implies_cnj state [atom]) obligations
              with Contradiction _ -> [] in
            prem, concl @ holds) proved_verif_brs_num in
    let sat_local cnj = NumS.satisfiable_exn cnj
    and extend state prem = NumS.satisfiable_exn ~state prem
    and impl state cnj = NumS.implies_cnj state cnj in
    let sufficient atoms = satisfies_checks ~extend ~impl (sat_local atoms) checks in
    trim_atoms (fun a others ->
        match a with
        | NumDefs.Eq _ -> false
        | _ -> interface_redundant ~sat_local ~impl a others && sufficient others)
      [] ans_num in
  (* Revalidate atoms implicated by the negative search proposal against the
     positive obligations, recursive-call obligations of kept atoms, owner
     scopes exported by Split, and original live guards. Unrelated atoms stay
     untouched. Bound optional weakening by [-num_search_rows] and a check
     budget so cleanup stays fast and falls back to the last validated answer
     on limit exhaustion. *)
  let nvs, ans_num =
    if not (!neg_before_abd && run_num_abd) || used_search_neg = [] || discard.at_num <> []
    then nvs, ans_num
    else
      let max_rows = !NumS.search_max_rows in
      let budget = ref !NumS.abd_timeout_count in
      let exception Reval_budget in
      let spend () =
        if !budget <= 0 then raise Reval_budget;
        decr budget in
      let sat ?state cnj = spend (); NumS.satisfiable ~max_rows ?state cnj in
      let sat_exn ?state cnj = spend (); NumS.satisfiable_exn ~max_rows ?state cnj in
      let impl state cnj = spend (); NumS.implies_cnj ~max_rows state cnj in
      let trace_answer final =
        if Trace.enabled () then
          let dropped = dropped_atoms ans_num final in
          Trace.neg_num ~iter_no ~site:trace_site ~stage:"answer"
            ~live:live_count ~dead:dead_count
            ~kept:(pr_to_str NumDefs.pr_formula final)
            ~dropped:(pr_to_str NumDefs.pr_formula dropped) in
      try
        match sat ans_num with
        | Left _ ->
          trace_answer ans_num;
          nvs, ans_num
        | Right full_state ->
          let excludes = still_excludes ~sat live_origs ans_num in
          let br_checks = List.map (fun (_, _, p, c) -> p, c) brs_num in
          let call_branches =
            map_some (fun (_, uses, prem, _) ->
                if uses = [] then None else Some (uses, prem))
              verif_brs_num in
          let call_states_for base_state =
            List.map (fun (uses, prem) ->
                let prem_state =
                  match sat ~state:base_state prem with
                  | Right st -> Some st
                  | Left _ -> None in
                uses, prem, prem_state)
              call_branches in
          let call_branch_states = call_states_for full_state in
          let preserves_calls_for branch_states state cand =
            List.for_all (fun (uses, prem, full_prem_state_opt) ->
                let obligations = concat_map (at_call cand) uses in
                let holds =
                  match full_prem_state_opt with
                  | Some full_prem_state ->
                    List.filter (fun atom -> impl full_prem_state [atom]) obligations
                  | None ->
                    (* Branch was unreachable under the full state; if weakening
                       reopens it, every retained call obligation of [cand]
                       must hold there. *)
                    obligations in
                if holds = [] then true
                else
                  try impl (sat_exn ~state prem) holds
                  with Contradiction _ -> true) branch_states in
          let preserves_calls state cand =
            preserves_calls_for call_branch_states state cand in
          (* Split exports only the atoms inside each owner's [xbvs] scope.
             Precompute what each owner's exported conjunction already proved
             on its own so a private witness in [cand] cannot mask a dropped
             public bound. *)
          let scope_checks =
            List.map (fun (_, scope) ->
                let in_scope atoms =
                  List.filter (fun x -> VarSet.subset (NumDefs.fvs_atom x) scope) atoms in
                let baseline = lazy (
                  let full_local = in_scope ans_num in
                  match sat full_local with
                  | Left _ -> None
                  | Right full_local_state ->
                    let local_excludes = still_excludes ~sat live_origs full_local in
                    let local_brs =
                      List.map (fun (prem, concl) ->
                          let held_opt =
                            match sat ~state:full_local_state prem with
                            | Right st ->
                              Some (List.filter (fun c -> impl st [c]) concl)
                            | Left _ -> None in
                          prem, held_opt, concl) br_checks in
                    let local_calls = call_states_for full_local_state in
                    Some (local_excludes, local_brs, local_calls)) in
                scope, in_scope, baseline)
              xbvs in
          let sat_local cnj = sat_exn cnj
          and extend state prem = sat_exn ~state prem in
          let preserves_scopes removed state cand =
            (* If a private witness still implies a removed owned atom globally,
               require that each owner's scope still implies it too. *)
            List.for_all (fun x ->
                not (impl state [x]) || interface_redundant ~sat_local ~impl x cand)
              removed &&
            let changed_fvs =
              List.filter (fun a -> not (List.exists (NumDefs.eq_atom a) cand)) ans_num @
              List.filter (fun a -> not (List.exists (NumDefs.eq_atom a) ans_num)) cand
              |> List.map NumDefs.fvs_atom in
            List.for_all (fun (scope, in_scope, baseline) ->
                (* An untouched scope has the same local conjunction as [ans_num],
                   so its baseline obligations hold by construction without
                   forcing [baseline] or spending [Reval_budget]. *)
                if not (List.exists (fun vs -> VarSet.subset vs scope) changed_fvs)
                then true
                else
                  match Lazy.force baseline with
                  | None -> true
                  | Some (local_excludes, local_brs, local_calls) ->
                    let cand_local = in_scope cand in
                    match sat cand_local with
                    | Left _ -> false
                    | Right local_state ->
                      local_excludes cand_local &&
                      List.for_all (fun (prem, held_opt, full_concl) ->
                          let needed = match held_opt with
                            | Some held -> held
                            | None -> full_concl in
                          if needed = [] then true
                          else
                            try impl (sat_exn ~state:local_state prem) needed
                            with Contradiction _ -> true) local_brs &&
                      preserves_calls_for local_calls local_state cand)
              scope_checks in
          let sufficient_cand removed cand =
            match sat cand with
            | Left _ -> false
            | Right state ->
              excludes cand &&
              satisfies_checks ~extend ~impl state br_checks &&
              preserves_calls state cand &&
              preserves_scopes removed state cand in
          let stops_implying cur_state cand_state =
            List.exists (fun h ->
                impl cur_state [h] && not (impl cand_state [h]))
              used_search_neg in
          (* Capture atoms whose individual removal from the initial answer stops
             implying a proposal atom, so two atoms jointly implying one proposal
             can both be tested. *)
          let init_implicated =
            let rec collect acc prev = function
              | [] -> acc
              | a::rest ->
                let others = List.rev_append prev rest in
                let acc =
                  match sat others with
                  | Right st when stops_implying full_state st -> a :: acc
                  | _ -> acc in
                collect acc (a::prev) rest in
            try collect [] [] ans_num
            with NumS.Projection_limit | Reval_budget -> [] in
          let relaxations = function
            | NumDefs.Eq (t1, t2, lc) as a ->
              [([], [a]);
               ([NumDefs.Leq (t1, t2, lc)], [NumDefs.Leq (t2, t1, lc)]);
               ([NumDefs.Leq (t2, t1, lc)], [NumDefs.Leq (t1, t2, lc)])]
            | a -> [([], [a])] in
          let rec pass pred kept = function
            | [] -> List.rev kept
            | a::rest ->
              if not (pred a) then pass pred (a::kept) rest
              else
                let cur = List.rev_append kept (a::rest) in
                try
                  let cur_state = sat cur in
                  let was_init = List.memq a init_implicated in
                  let rec try_relax = function
                    | [] -> pass pred (a::kept) rest
                    | (repl, removed)::more ->
                      let cand = List.rev_append kept (repl @ rest) in
                      let implicated =
                        match cur_state, sat cand with
                        | Right cs, Right cands ->
                          stops_implying cs cands || (repl = [] && was_init)
                        | _ -> false in
                      if implicated && sufficient_cand removed cand then
                        pass pred (List.rev_append repl kept) rest
                      else try_relax more in
                  try_relax (relaxations a)
                with NumS.Projection_limit | Reval_budget -> cur in
          let trimmed =
            let step1 = pass (fun a -> not (all_input a)) [] ans_num in
            pass all_input [] step1 in
          (* A strong negative proposal atom can swallow weaker positive atoms
             during search (for instance turning 0 <= i <= 1 and
             min(i, 1 - i) <= 0 into i = 1, or 0 <= m into 5 <= m), so no
             subset of [trimmed] proves the positive obligations. When [trimmed]
             still implies a local live-proposal atom, re-abduce without those
             atoms and adopt a strictly weaker answer that still excludes all
             live guards, preserves owner-scope obligations, and introduces no
             new unexportable extremum. *)
          let try_reabduce (nvs_cur, ans_cur) dropped_pool reduced_neg =
            if dropped_pool = [] then nvs_cur, ans_cur
            else
              try
                match sat ans_cur with
                | Left _ -> nvs_cur, ans_cur
                | Right cur_state ->
                  if not (List.exists (fun h -> impl cur_state [h]) dropped_pool)
                  then nvs_cur, ans_cur
                  else
                    let saved_timeout = !NumS.abd_timeout_flag
                    and saved_fail = !NumS.abd_fail_flag
                    and saved_candidates = !NumS.abd_candidates_flag
                    and saved_deadcode = !deadcode_flag in
                    let adopted = ref false in
                    let restore () =
                      NumS.abd_timeout_flag := saved_timeout;
                      NumS.abd_fail_flag := saved_fail;
                      NumS.abd_candidates_flag := saved_candidates;
                      if not !adopted then deadcode_flag := saved_deadcode in
                    Fun.protect ~finally:restore (fun () ->
                        try
                          let nvs_wo, ans_wo =
                            NumS.abd q ~bvs ~xbvs ?orig_ren ?b_of_v ~upward_of ~required:false
                              ~nonparam_vars ~discard:discard.at_num ~iter_no
                              ((true, [], [], reduced_neg)::brs_num) in
                          let introduces_hidden_extremum =
                            List.exists (function
                                | (NumDefs.Opti _ | NumDefs.Subopti _) as a ->
                                  not (all_input a) &&
                                  not (List.exists (NumDefs.eq_atom a) ans_cur)
                                | _ -> false) ans_wo in
                          match sat ans_wo with
                          | Right st_wo
                            when not introduces_hidden_extremum &&
                                 excludes ans_wo &&
                                 preserves_calls st_wo ans_wo &&
                                 preserves_scopes ans_cur st_wo ans_wo &&
                                 impl cur_state ans_wo &&
                                 not (impl st_wo ans_cur) ->
                            adopted := true;
                            nvs_wo, ans_wo
                          | _ -> nvs_cur, ans_cur
                        with Contradiction _ | Suspect _ | NoAnswer _
                           | NumS.Projection_limit | Reval_budget -> nvs_cur, ans_cur)
              with NumS.Projection_limit | Reval_budget -> nvs_cur, ans_cur in
          let live_input, live_local = List.partition all_input live_proposal in
          let nvs, trimmed = try_reabduce (nvs, trimmed) live_local live_input in
          trace_answer trimmed;
          nvs, trimmed
      with NumS.Projection_limit | Reval_budget ->
        trace_answer ans_num;
        nvs, ans_num in
  let ans_typ = to_formula ans_typ in
  let final_num =
    if not !neg_before_abd then
      let live_post, _, _, _ = neg_num ~stage:"post" ans_num in
      live_post @ ans_num
    else if run_num_abd then ans_num
    else live_proposal @ ans_num in
  let verif_cns_ord =
    let from_calls = List.map (fun (_, (_, _, st_ord, _)) -> st_ord) call_val_states in
    let from_brs = map_some (fun (_, _, prem, _) ->
        let allconcl = concat_map (fun (_, _, prem2, concl2) ->
            if OrderDefs.subformula prem2 prem then concl2 else [])
            verif_brs_ord in
        try Some (OrderS.satisfiable_exn (prem @ allconcl))
        with Contradiction _ -> None) verif_brs_ord in
    from_calls @ from_brs in
  let ord_neg_guards = map_some (fun (c, lc) ->
      if c.cnj_ord = [] then None
      else if c.cnj_num <> [] && not (is_right (NumS.satisfiable (final_num @ c.cnj_num))) then None
      else Some (c.cnj_ord, lc)) neg_cns_post in
  let ovs, final_ord =
    if dissociate then [], []
    else
      let neg_ord =
        if ord_neg_guards = [] then []
        else OrderS.negation_elim q ~bvs ~upward_of ~verif_cns:verif_cns_ord ord_neg_guards in
      if brs_ord = [] && neg_ord = [] then [], []
      else
        try
          OrderS.abd q ~bvs ~xbvs ~upward_of ~nonparam_vars
            ~discard:discard.at_ord ~verif_cns:verif_cns_ord
            ((true, [], [], neg_ord) :: brs_ord)
        with
        | Contradiction _ as e -> raise e
        | Suspect (_, lc) ->
          raise (NoAnswer (Order_sort, "order abduction failed", None, lc)) in
  let verif_cns_lat =
    let from_calls = List.map (fun (_, (_, _, _, st_lat)) -> st_lat) call_val_states in
    let from_brs = map_some (fun (_, _, prem, _) ->
        let allconcl = concat_map (fun (_, _, prem2, concl2) ->
            if LatticeDefs.subformula prem2 prem then concl2 else [])
            verif_brs_lat in
        try Some (LatticeS.satisfiable_exn (prem @ allconcl))
        with Contradiction _ -> None) verif_brs_lat in
    from_calls @ from_brs in
  let lat_neg_guards = map_some (fun (c, lc) ->
      if c.cnj_lat = [] then None
      else if c.cnj_num <> [] && not (is_right (NumS.satisfiable (final_num @ c.cnj_num))) then None
      else if c.cnj_ord <> [] && not (is_right (OrderS.satisfiable (final_ord @ c.cnj_ord))) then None
      else Some (c.cnj_lat, lc)) neg_cns_post in
  let lvs, final_lat =
    if dissociate then [], []
    else
      let neg_lat =
        if lat_neg_guards = [] then []
        else LatticeS.negation_elim q ~bvs ~upward_of ~verif_cns:verif_cns_lat lat_neg_guards in
      if brs_lat = [] && neg_lat = [] then [], []
      else
        try
          LatticeS.abd q ~bvs ~xbvs ~upward_of ~nonparam_vars
            ~discard:discard.at_lat ~verif_cns:verif_cns_lat
            ((true, [], [], neg_lat) :: brs_lat)
        with
        | Contradiction _ as e -> raise e
        | Suspect (_, lc) ->
          raise (NoAnswer (Lattice_sort, "lattice abduction failed", None, lc)) in
  cand_bvs, alien_eqs,
  (lvs @ ovs @ nvs @ tvs,
   ans_typ @ NumS.formula_of_sort final_num
   @ OrderS.formula_of_sort final_ord
   @ LatticeS.formula_of_sort final_lat)
