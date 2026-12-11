(** Substitution separation, transitive closure, and solved form for the
    native numeric sort ({!NumSort}, #349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Defs
open NumDefs
open Num
open Aux
open NumLogic

let separate_subst_aux q ~no_csts ~avoid ~keep ~keep_uni ~bvs ~apply cnj =
  (* Within one quantifier block, eliminate rational variables before
     integer ones so mixed equations like [2 y = n] stay sort-valid. *)
  let within v1 v2 =
    match var_sort v1, var_sort v2 with
    | Num_sort, Int_sort -> -1
    | Int_sort, Num_sort -> 1
    | _ -> compare v2 v1 in
  let base_cmp = make_cmp ~within q in
  let cmp_v v1 v2 =
    let c1 = VarSet.mem v1 keep and c2 = VarSet.mem v2 keep in
    if c1 <> c2 then (if c1 then 1 else -1)
    else base_cmp v1 v2 in
  let cmp_w = order_rows cmp_v in
  let eqs, _, _, _ = solve ~cnj ~cmp_v ~cmp_w q.uni_v in
  let single_eqs, comp_eqs =
    partition_map
      (function
        | [v], w -> Left (v, w)
        | m, w -> Right (m, w))
      (MonMap.bindings eqs) in
  let c_eqn, single_eqs =
    if no_csts then
      partition_map
        (function
          | v, ([], cst, lc) -> Left (cst, (v, lc))
          | eq -> Right eq)
        single_eqs
    else [], single_eqs in
  let c_eqn = collect ~cmp_k:Num.compare_num c_eqn in
  let leq (v1, _) (v2, _) =
    if VarSet.mem v1 keep = VarSet.mem v2 keep then cmp_v v1 v2 >= 0
    else VarSet.mem v2 keep in
  let c_eqs =
    concat_map
      (fun (cst, vars) ->
         let ov, olc = maximum ~leq vars in
         let o = [[ov], !/1] in
         map_some
           (fun (cv, lc) ->
              if cv = ov then None else Some (cv, (o, !/0, lc)))
           vars
         @ [ov, ([], cst, olc)])
      c_eqn in
  let rows = c_eqs @ single_eqs in
  let eqs, retained =
    List.partition (fun (v, _) -> not (VarSet.mem v keep)) rows in
  let can_subst v =
    not (VarSet.mem v avoid) && (keep_uni || not (q.uni_v v)) in
  let eqs = repivot_subst ~cmp_v ~can_subst ~keep ~bvs (varmap_of_assoc eqs) in
  let eqs_ok, held = VarMap.partition subsort_w eqs in
  let eqs_ok, excluded_ok = VarMap.partition (fun v _ -> can_subst v) eqs_ok in
  let held_sorted =
    List.sort (fun (v1, _) (v2, _) -> cmp_v v2 v1) (varmap_to_assoc held) in
  let retained_held, recovered, _ =
    List.fold_left (fun (kept_rows, rec_sb, pivot_sb) (v, w) ->
        let (vars', cst', loc' as w') = subst_w ~cmp_v pivot_sb w in
        if integer_w w' && can_subst v then
          kept_rows, VarMap.add v w' rec_sb, pivot_sb
        else
          let pivot_sb =
            let can_pivot (m, c) =
              (not (Mon.is_int m) || not (Num.is_integer_num c)) &&
              (match Mon.as_var m with
               | Some u ->
                 not (List.exists (fun (m', _) -> m' <> m && Mon.has_var u m') vars')
               | None -> true) in
            match List.find_opt can_pivot vars' with
            | None -> pivot_sb
            | Some (m, _) ->
              let row = ([v], !/(-1)) :: vars', cst', loc' in
              let _, rhs_m = extract_v_subst m row in
              let rhs_m = norm_w ~cmp_v rhs_m in
              MonMap.add m rhs_m
                (MonMap.map (subst_one ~cmp_v (m, rhs_m)) pivot_sb) in
          (v, w) :: kept_rows, rec_sb, pivot_sb)
      ([], VarMap.empty, MonMap.empty) held_sorted in
  (* Later pivots can shrink oversized coefficients, so check range only when
     publishing the finished bindings. *)
  let eqs, oversized = VarMap.partition (fun _ -> row_fits_int)
      (varmap_merge eqs_ok recovered) in
  let sb = VarMap.map (fun (_, _, lc as w) -> expand_w w, lc) eqs in
  let retained =
    retained @ varmap_to_assoc excluded_ok @ List.rev retained_held
    @ varmap_to_assoc oversized in
  let eqs_mon =
    VarMap.fold (fun v w acc -> MonMap.add [v] w acc) eqs MonMap.empty in
  let expand_residual row =
    match expand_atom_opt true row with
    | Some eq -> eq
    | None -> failwith "int_of_big_int" in
  let expand_binding m lc w =
    if row_fits_int w then
      Eq (expand_mon_term !/1 m, expand_w w, lc)
    else
      expand_residual (diff ~cmp_v w ([m, !/1], !/0, lc)) in
  let more_single = List.map (fun (v, (_, _, lc as w)) ->
      expand_binding [v] lc w) retained in
  let more_comp = map_some (fun (m, (_, _, lc as w)) ->
      if List.for_all (fun v -> not (VarMap.mem v eqs)) m then
        Some (expand_binding m lc (subst_w ~cmp_v eqs_mon w))
      else
        let row =
          norm_w ~cmp_v
            (subst_w ~cmp_v eqs_mon (diff ~cmp_v ([m, !/1], !/0, lc) w)) in
        if zero_p row then None
        else
          let integral = norm_by_lcd row in
          if row_fits_sides integral then
            let lhs, rhs = expand_sides integral in
            Some (Eq (lhs, rhs, lc))
          else Some (expand_residual row)) comp_eqs in
  let more = more_single @ more_comp in
  if not apply then
    sb, more @ List.filter (function Eq _ -> false | _ -> true) cnj
  else
    let _, ineqn, optis, suboptis = split_flatten ~cmp_v cnj in
    let ineqn = List.map (norm_by_lcd % subst_w ~cmp_v eqs_mon) ineqn in
    let optis = List.map (subst_2w ~cmp_v eqs_mon) optis in
    let suboptis = List.map (subst_2w ~cmp_v eqs_mon) suboptis in
    let ineqn = List.filter
        (function [], cst, _ when cst <=/ !/0 -> false | _ -> true)
        ineqn in
    let phi_num = cnj_to_num_formula ([], ineqn, optis, suboptis) in
    sb, more @ phi_num

let separate_subst q ?(no_csts = false)
    ?(avoid = VarSet.empty) ?(keep = VarSet.empty) ?(keep_uni = true)
    ?(bvs = VarSet.empty) ~apply cnj =
  let sb, phi =
    separate_subst_aux q ~no_csts ~avoid ~keep ~keep_uni ~bvs ~apply cnj in
  VarMap.map (fun (t, lc) -> Terms.num t, lc) sb,
  VarMap.map (fun (t, _) -> t) sb,
  phi

let unexpand_cst lhs rhs loc =
  let unpack = function
    | Cst (i, j) -> [], !/i // !/j
    | (Lin _ | Mul _) as t -> [t], !/0
    | Add ts ->
      match List.rev ts with
      | Cst (i, j) :: vars -> vars, !/i // !/j
      | vars -> vars, !/0 in
  let lhs_vars, lhs_cst = unpack lhs in
  let rhs_vars, rhs_cst = unpack rhs in
  let lhs = if lhs_vars = [] then Cst (0, 1) else Add lhs_vars in
  let rhs = if rhs_vars = [] then Cst (0, 1) else Add rhs_vars in
  lhs, rhs, lhs_cst -/ rhs_cst, loc

let add_cst t j k =
  assert (k > 0);
  match t with
  | Add ts -> Add (ts @ [Cst (j, k)])
  | t -> Add [t; Cst (j, k)]

let expand_of_cst_opt lhs rhs cst =
  let left () =
    Option.map (fun (j, k) -> add_cst lhs j k, rhs) (source_fraction_opt cst)
  and right () =
    Option.map (fun (j, k) -> lhs, add_cst rhs j k)
      (source_fraction_opt (minus_num cst)) in
  match sign_num cst with
  | 0 -> Some (lhs, rhs)
  | s when s > 0 ->
    (match left () with
     | Some _ as r -> r
     | None -> right ())
  | _ ->
    (match right () with
     | Some _ as r -> r
     | None -> left ())

let cst_fits_expand cst =
  num_fits_int cst || num_fits_int (minus_num cst)

let transitive_cl q cnj =
  let cmp_v = make_cmp q in
  let eqs, ineqs, other =
    List.fold_left (fun (eqs, ineqs, other) a ->
        match a with
        | Eq (t1, t2, loc) ->
          let (_, _, cst, _ as e1) = unexpand_cst t1 t2 loc in
          let e2 = unexpand_cst t2 t1 loc in
          let other = if cst_fits_expand cst then other else a :: other in
          e2 :: e1 :: eqs, ineqs, other
        | Leq (t1, t2, loc) ->
          let (_, _, cst, _ as e) = unexpand_cst t1 t2 loc in
          let other = if cst_fits_expand cst then other else a :: other in
          eqs, e :: ineqs, other
        | a -> eqs, ineqs, a :: other)
      ([], [], []) cnj in
  let eqs = List.rev eqs and ineqs = List.rev ineqs and other = List.rev other in
  let eqs = ineq_transitive_cl ~cmp_v eqs in
  let cmp_v v1 v2 = Stdlib.compare v1 v2 in
  let ineqs = ineq_transitive_cl ~cmp_v ineqs in
  let cnj = Hashtbl.fold
      (fun (i, j) (cst, lc) cnj ->
         if i < j then
           match expand_of_cst_opt i j cst with
           | Some (lhs, rhs) -> Eq (lhs, rhs, lc) :: cnj
           | None -> cnj
         else cnj)
      eqs [] in
  let cnj = Hashtbl.fold
      (fun (i, j) (cst, lc) cnj ->
         match expand_of_cst_opt i j cst with
         | Some (lhs, rhs) -> Leq (lhs, rhs, lc) :: cnj
         | None ->
           match representable_lower_bound cst with
           | Some rcst ->
             (match expand_of_cst_opt i j rcst with
              | Some (lhs, rhs) -> Leq (lhs, rhs, lc) :: cnj
              | None -> cnj)
           | None -> cnj)
      ineqs cnj in
  other @ cnj

let solved_form (env : NumEnv.t) q ~keep ~bvs f =
  let sb, nsb, rem =
    separate_subst q ~no_csts:true ~keep ~bvs ~apply:false (transitive_cl q f) in
  let rest_vs = NumDefs.fvs_formula rem in
  let keep_binding v vs =
    not env.knobs.drop_csts || not (VarSet.is_empty vs) || not (VarSet.mem v rest_vs) in
  let sb = VarMap.filter (fun v (t, _) -> keep_binding v (Terms.fvs_typ t)) sb in
  let nsb = VarMap.filter (fun v t -> keep_binding v (NumDefs.fvs_term t)) nsb in
  let rem = List.map (NumDefs.nsubst_atom nsb) rem in
  sb, List.filter (fun a -> not (NumDefs.taut_atom_or_undir_opti a)) rem
