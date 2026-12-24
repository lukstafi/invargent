(** Redundancy pruning, simplification, and widening for the native numeric
    sort ({!NumSort}, #349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Defs
open NumDefs
open Num
open Aux
open NumLogic

let atomic_impl ~cmp_v a b =
  let on_zero w arm = taut_w false (sum_w ~cmp_v w arm) in
  match a, b with
  | Eq_w w1, Eq_w w2 -> equal_w ~cmp_v w1 w2
  | Leq_w _, Eq_w _ -> false
  | (Eq_w w1 | Leq_w w1), Leq_w w2 ->
    taut_w false (diff ~cmp_v w2 w1)
  | (Eq_w w3 | Leq_w w3), Opti_w (w1, w2) when zero_p w2 ->
    taut_w false (diff ~cmp_v w1 w3)
  | (Eq_w w3 | Leq_w w3), Opti_w (w1, w2) when zero_p w1 ->
    taut_w false (diff ~cmp_v w2 w3)
  | Eq_w w3, Opti_w (w1, w2) ->
    equal_w ~cmp_v w1 w2 && equal_w ~cmp_v w1 w3
  | Opti_w (w1, w2), Leq_w w3 ->
    taut_w false (diff ~cmp_v w3 w1) || taut_w false (diff ~cmp_v w3 w2) ||
    taut_w false (diff ~cmp_v w3 (sum_w ~cmp_v w1 w2))
  | Leq_w _, Opti_w _ -> false
  | Opti_w _, Eq_w _ -> false
  | Opti_w (w1, w2), Opti_w (w3, w4) ->
    (equal_w ~cmp_v w1 w3 && equal_w ~cmp_v w2 w4) ||
    (equal_w ~cmp_v w2 w3 && equal_w ~cmp_v w1 w4)
  | Leq_w w1, Subopti_w (w2, w3) ->
    taut_w false (diff ~cmp_v w2 w1) ||
    taut_w false (diff ~cmp_v w3 w1)
  | Eq_w w1, Subopti_w (w2, w3) ->
    taut_w false (diff ~cmp_v w2 w1) ||
    taut_w false (diff ~cmp_v w3 w1) ||
    on_zero w1 w2 || on_zero w1 w3
  | Opti_w (w1, w2), Subopti_w (w3, w4) ->
    taut_w false (diff ~cmp_v w3 w1) ||
    taut_w false (diff ~cmp_v w4 w1) ||
    taut_w false (diff ~cmp_v w3 w2) ||
    taut_w false (diff ~cmp_v w4 w2) ||
    ((on_zero w1 w3 || on_zero w1 w4) &&
     (on_zero w2 w3 || on_zero w2 w4))
  | Subopti_w (w1, w2), Subopti_w (w3, w4) ->
    (taut_w false (diff ~cmp_v w3 w1) ||
     taut_w false (diff ~cmp_v w4 w1)) &&
    (taut_w false (diff ~cmp_v w3 w2) ||
     taut_w false (diff ~cmp_v w4 w2))
  | Subopti_w _, (Eq_w _ | Leq_w _ | Opti_w _) -> false

let prune_single_redund ~cmp_v guard_cnj cnj =
  let rec aux pareto = function
    | [] -> pareto
    | a :: cnj ->
      let cnj = List.filter (not % atomic_impl ~cmp_v a) cnj in
      if List.exists (fun b -> atomic_impl ~cmp_v b a) cnj
         || List.exists (fun b -> atomic_impl ~cmp_v b a) guard_cnj
      then aux pareto cnj
      else aux (a :: pareto) cnj in
  aux [] cnj

let project ~cmp_v ~cmp_w ineqs ineqn =
  let rec proj ineqs ineqn =
    match ineqn with
    | [] -> ineqs
    | ([], _, _) :: ineqn -> proj ineqs ineqn
    | ((m, k) :: vars, cst, loc) :: ineqn ->
      let left, right =
        try MonMap.find m ineqs
        with Not_found -> affine_empty, affine_empty in
      let ineq_l, ineq_r, more_ineqn =
        let ohs = mult (!/(-1) // k) (vars, cst, loc) in
        if k >/ !/0 then
          [], [ohs], affine_map_to_list (fun lhs -> diff ~cmp_v lhs ohs) left
        else
          [ohs], [], affine_map_to_list (fun rhs -> diff ~cmp_v ohs rhs) right in
      let more_ineqn = List.filter (function [], _, _ -> false | _ -> true) more_ineqn in
      let ineqn = merge cmp_w (List.sort cmp_w more_ineqn) ineqn in
      let ineqs =
        MonMap.add m
          (add_to_affine ~is_lhs:true ineq_l left,
           add_to_affine ~is_lhs:false ineq_r right) ineqs in
      proj ineqs ineqn in
  proj ineqs ineqn

exception Not_satisfiable

let strict_sat ~cmp_v ~cmp_w (ineqs : ineqs) ~strict:ineq ineqn =
  let rec proj strict ineqs ineqn =
    match ineqn with
    | [] -> ineqs
    | ([], cst, _) :: ineqn when strict && cst </ !/0 ->
      proj true ineqs ineqn
    | ([], cst, _) :: ineqn when not strict && cst <=/ !/0 ->
      proj false ineqs ineqn
    | ([], _, _) :: _ ->
      raise Not_satisfiable
    | ((m, k) :: vars, cst, loc) :: ineqn ->
      let left, right =
        try MonMap.find m ineqs
        with Not_found -> affine_empty, affine_empty in
      let ohs = mult (!/(-1) // k) (vars, cst, loc) in
      let ineq_l, ineq_r, more_ineqn =
        if k >/ !/0 then
          (if not strict && affine_mem ~is_lhs:false ohs right then [], [], []
           else [], [ohs], affine_map_to_list (fun lhs -> diff ~cmp_v lhs ohs) left)
        else
          (if not strict && affine_mem ~is_lhs:true ohs left then [], [], []
           else [ohs], [], affine_map_to_list (fun rhs -> diff ~cmp_v ohs rhs) right) in
      let more_ineqn = List.filter
          (function
            | ([], cst, _) when strict && cst </ !/0 -> false
            | ([], cst, _) when not strict && cst <=/ !/0 -> false
            | [], _, _ -> raise Not_satisfiable
            | _ -> true)
          more_ineqn in
      let ineqn = merge cmp_w (List.sort cmp_w more_ineqn) ineqn in
      let ineqs =
        MonMap.add m
          (add_to_affine ~is_lhs:true ineq_l left,
           add_to_affine ~is_lhs:false ineq_r right)
          ineqs in
      proj strict ineqs ineqn in
  try
    ignore (proj true (proj false ineqs ineqn) [ineq]);
    true
  with Not_satisfiable -> false

let sorted_strict_sat (env : NumEnv.t) ~cmp_v ~cmp_w ineqs
    ~strict:((vars, _, _) as row) ineqn =
  let row =
    if env.knobs.strong_int_pruning && List.for_all (fun (m, _) -> Coord.is_int m) vars then
      let vars, cst, loc = norm_by_lcd row in
      vars, cst +/ !/1, loc
    else row in
  strict_sat ~cmp_v ~cmp_w ineqs ~strict:row ineqn

let keep_nonredund ~cmp_v ~cmp_w ~check ineqs l =
  let rec loop ineqs acc drop = function
    | [] -> ineqs, acc, drop
    | a :: l ->
      if check ineqs ~strict:(mult !/(-1) a) l then
        loop (project ~cmp_v ~cmp_w ineqs [a]) (a :: acc) drop l
      else loop ineqs acc (a :: drop) l in
  loop ineqs [] [] l

let keep_nonredund_subopti env ~cmp_v ~cmp_w ineqs optis suboptis =
  let opti_subopti =
    NumEnv.case_split env "prune_redund.suboptis" ~cmp_v ~intro_cho_ineq:false
      optis suboptis in
  let rec loop cho acc implicit drop = function
    | [] -> acc, implicit, drop
    | (w1, w2 as a) :: suboptis
      when List.memq a acc ||
           List.mem_assq w1 implicit || List.mem_assq w2 implicit ->
      loop cho acc implicit drop suboptis
    | (([], _, _), _) :: suboptis
    | (_, ([], _, _)) :: suboptis ->
      loop cho acc implicit drop suboptis
    | pair :: rest when direct_opti pair = None ->
      loop cho (pair :: acc) implicit drop rest
    | (w1, w2 as a) :: suboptis ->
      let o_ineqn, dsj_pair = partition_map
          (function
            | Leq_w w when w == w1 -> Right (w1, w2)
            | Leq_w w when w == w2 -> Right (w2, w1)
            | Leq_w w when List.memq w drop -> Left []
            | Leq_w w -> Left [w]
            | Eq_w w -> Left [w; mult !/(-1) w]
            | _ -> Left [])
          cho in
      let dsj1, dsj2 as dsj_pair =
        match dsj_pair with [dsj1, dsj2] -> dsj1, dsj2 | _ -> assert false in
      let o_ineqn = List.concat o_ineqn in
      let o_case = diff ~cmp_v dsj1 dsj2 in
      let o_ineqn = o_case :: o_ineqn in
      let res =
        sorted_strict_sat env ~cmp_v ~cmp_w ineqs ~strict:(mult !/(-1) dsj1) o_ineqn in
      if not res then
        loop cho acc implicit (w1 :: w2 :: drop) suboptis
      else if not (sorted_strict_sat env ~cmp_v ~cmp_w ineqs
                     ~strict:(mult !/(-1) o_case) o_ineqn) then
        let s =
          match direct_opti dsj_pair with
          | Some (_, _, s, _, _) -> s
          | None -> assert false in
        let dsj = if s then dsj2 else dsj1 in
        loop cho acc ((dsj, a) :: implicit) drop suboptis
      else
        loop cho (a :: acc) implicit drop suboptis in
  let subopti_res, implicit_res, _ =
    List.fold_left
      (fun (acc, implicit, drop) cho ->
         let acc, implicit', drop = loop cho acc [] drop suboptis in
         let implicit, more =
           List.partition (fun (d, _) -> List.mem_assq d implicit) implicit' in
         map_append snd more acc, implicit, drop)
      (loop (List.hd opti_subopti) [] [] [] suboptis)
      (List.tl opti_subopti) in
  subopti_res, List.map fst implicit_res

let keep_nonredund_opti env ~cmp_v ~cmp_w ineqs optis suboptis =
  let opti_subopti =
    NumEnv.case_split env "prune_redund.optis" ~cmp_v ~intro_cho_ineq:false
      optis suboptis in
  let rec loop cho acc implicit drop = function
    | [] -> acc, implicit, drop
    | (w1, w2 as a) :: optis
      when List.memq a acc ||
           List.mem_assq w1 implicit || List.mem_assq w2 implicit ->
      loop cho acc implicit drop optis
    | (([], _, _), _) :: optis
    | (_, ([], _, _)) :: optis ->
      loop cho acc implicit drop optis
    | pair :: rest when direct_opti pair = None ->
      loop cho (pair :: acc) implicit drop rest
    | (w1, w2 as a) :: optis ->
      let o_ineqn, dsj_pair = partition_map
          (function
            | Leq_w w when w == w1 -> Right (w1, w2)
            | Leq_w w when w == w2 -> Right (w2, w1)
            | Eq_w w when List.memq w drop -> Left []
            | Leq_w w -> Left [w]
            | Eq_w w -> Left [w; mult !/(-1) w]
            | _ -> Left [])
          cho in
      let dsj1, dsj2 as dsj_pair =
        match dsj_pair with [dsj1, dsj2] -> dsj1, dsj2 | _ -> assert false in
      let o_ineqn = List.concat o_ineqn in
      let o_case = diff ~cmp_v dsj1 dsj2 in
      let o_ineqn' = o_case :: o_ineqn in
      let res =
        sorted_strict_sat env ~cmp_v ~cmp_w ineqs ~strict:(mult !/(-1) dsj1) o_ineqn' ||
        sorted_strict_sat env ~cmp_v ~cmp_w ineqs ~strict:dsj1 o_ineqn' in
      if not res then
        loop cho acc implicit (w1 :: w2 :: drop) optis
      else if not (sorted_strict_sat env ~cmp_v ~cmp_w ineqs
                     ~strict:(mult !/(-1) o_case) o_ineqn) then
        let s =
          match direct_opti dsj_pair with
          | Some (_, _, s, _, _) -> s
          | None -> assert false in
        let dsj = if s then dsj2 else dsj1 in
        loop cho acc ((dsj, a) :: implicit) drop optis
      else
        loop cho (a :: acc) implicit drop optis in
  let opti_res, implicit_res, _ =
    List.fold_left
      (fun (acc, implicit, drop) cho ->
         let acc, implicit', drop = loop cho acc [] drop optis in
         let implicit, more =
           List.partition (fun (d, _) -> List.mem_assq d implicit) implicit' in
         map_append snd more acc, implicit, drop)
      (loop (List.hd opti_subopti) [] [] [] optis)
      (List.tl opti_subopti) in
  opti_res, List.map fst implicit_res

let ineqn_of_eqineq_w = concat_map
    (function
      | Leq_w w -> [w]
      | Eq_w w -> [w; mult !/(-1) w]
      | _ -> [])

let prune_redund (env : NumEnv.t) ?(allow_weakening = false) ~cmp_v ~cmp_w
    guard formula =
  let cnj = split_flatten ~cmp_v formula in
  let g_eqn, g_ineqn, g_optis, g_suboptis as guard_cnj =
    split_flatten ~cmp_v guard in
  let cnj = prune_single_redund ~cmp_v
      (cnj_to_w_formula guard_cnj) (cnj_to_w_formula cnj) in
  let eqn, ineqn, optis, suboptis = split_formula cnj in
  let init_ineqn = List.concat
      (map_append (fun w -> [w; mult !/(-1) w]) (g_eqn @ eqn) [g_ineqn]) in
  let init_ineqs = project ~cmp_v ~cmp_w MonMap.empty (List.sort cmp_w init_ineqn) in
  let init_ineqs_for_subopti =
    project ~cmp_v ~cmp_w init_ineqs (List.sort cmp_w ineqn) in
  let suboptis, more_ineqn =
    if suboptis = [] then [], []
    else keep_nonredund_subopti env ~cmp_v ~cmp_w init_ineqs_for_subopti optis suboptis in
  let init_ineqs_for_opti =
    project ~cmp_v ~cmp_w init_ineqs_for_subopti (List.sort cmp_w more_ineqn) in
  let optis, more_eqn =
    if optis = [] then [], []
    else keep_nonredund_opti env ~cmp_v ~cmp_w init_ineqs_for_opti optis suboptis in
  let more_eq_ineqn =
    List.sort cmp_w (more_eqn @ List.map (mult !/(-1)) more_eqn) in
  let ineqs = project ~cmp_v ~cmp_w init_ineqs more_eq_ineqn in
  let cands = more_ineqn @ ineqn in
  let ineqn =
    if cands = [] then []
    else
      (* The guard reaches this split without passing through the solver. *)
      let split_optis = dedup_extrema (g_optis @ optis)
      and split_suboptis = dedup_extrema (g_suboptis @ suboptis) in
      let opti_subopti =
        NumEnv.case_split env "prune_redund.atoms" ~cmp_v ~intro_cho_ineq:true
          split_optis split_suboptis in
      let ineqn, _ = List.fold_left
          (fun (ineqn, cands) cho ->
             let o_ineqn = ineqn_of_eqineq_w cho in
             let ineqs = project ~cmp_v ~cmp_w ineqs o_ineqn in
             let _, more_ineqn, dropped =
               keep_nonredund ~cmp_v ~cmp_w
                 ~check:(sorted_strict_sat env ~cmp_v ~cmp_w) ineqs cands in
             more_ineqn @ ineqn, dropped)
          ([], cands) opti_subopti in
      ineqn in
  let recover = source_scale_detail ~cmp_v formula MonMap.empty in
  let candidate = cnj_to_num_formula ~recover (more_eqn @ eqn, ineqn, optis, suboptis) in
  let has_extremum =
    List.exists (function Opti _ | Subopti _ -> true | _ -> false) in
  let entails source target =
    let missing =
      List.filter (fun a -> not (List.exists (eq_atom a) source)) target in
    missing = [] ||
    let eqn, ineqn, opt, sub = split_flatten ~cmp_v missing in
    let uni_v _ = false in
    let charge = NumEnv.traced_row_charge env "prune_redund.entails" in
    try
      let eqs, ineqs, opts, subs =
        solve ~charge ~cnj:(guard @ source) ~cmp_v ~cmp_w uni_v in
      implies ~charge ~cmp_v ~cmp_w uni_v eqs ineqs opts subs eqn ineqn opt sub
    with
    | Terms.Contradiction _ -> true
    | Projection_limit _ -> false in
  if not (has_extremum guard || has_extremum formula) ||
     (allow_weakening || entails candidate formula) && entails formula candidate
  then candidate else formula

let prune_redundant env q ?(allow_weakening = false) ?localvs ?(guard = [])
    ~initstep cnj =
  let cmp_v = make_cmp q in
  let cmp_w = order_rows cmp_v in
  let more_guard, cnj =
    match localvs with
    | Some localvs when not initstep ->
      List.partition
        (fun c -> VarSet.is_empty (VarSet.inter localvs (fvs_atom c)))
        cnj
    | _ -> [], cnj in
  prune_redund env ~allow_weakening ~cmp_v ~cmp_w (more_guard @ guard) cnj

let simplify env q ?(keepvs = VarSet.empty) ?localvs ?(guard = [])
    ?(last = VarSet.empty) elimvs cnj =
  let base_cmp = make_cmp q in
  let cmp_v =
    if VarSet.is_empty last then base_cmp
    else fun v w ->
      match VarSet.mem v last, VarSet.mem w last with
      | true, false -> 1
      | false, true -> -1
      | _ -> base_cmp v w in
  let cmp_w = order_rows cmp_v in
  let eqs, ineqs, optis, suboptis = solve ~cnj ~cmp_v ~cmp_w q.uni_v in
  let recover = source_scale_detail ~cmp_v cnj eqs in
  let eqs =
    MonMap.filter (fun m _ ->
        match Coord.as_var m with
        | Some v -> VarSet.mem v keepvs || not (VarSet.mem v elimvs)
        | None -> true) eqs in
  let ans = ans_to_num_formula ~recover (eqs, ineqs, optis, suboptis) in
  let ans =
    match localvs with
    | None -> prune_redund env ~cmp_v ~cmp_w guard ans
    | Some localvs ->
      let more_guard, res = List.partition
          (fun c -> VarSet.is_empty (VarSet.inter localvs (fvs_atom c)))
          ans in
      prune_redund env ~cmp_v ~cmp_w (more_guard @ guard) res in
  let vs = VarSet.inter elimvs (fvs_formula ans) in
  VarSet.elements vs, ans

let converge env q ?(recover_caps = false) ?localvs ?(guard = []) ?suppliers
    ~initstep cnj1 cnj2 =
  let cmp_v = make_cmp q in
  let cmp_w = order_rows cmp_v in
  let eqs1, ineqs1, optis1, suboptis1 = solve ~cnj:cnj1 ~cmp_v ~cmp_w q.uni_v in
  let eqs2, ineqs2, optis2, suboptis2 = solve ~cnj:cnj2 ~cmp_v ~cmp_w q.uni_v in
  let ans1 = ans_to_num_formula ~recover:(source_scale_detail ~cmp_v cnj1 eqs1)
      (eqs1, ineqs1, optis1, suboptis1) in
  let ans2 = ans_to_num_formula ~recover:(source_scale_detail ~cmp_v cnj2 eqs2)
      (eqs2, ineqs2, optis2, suboptis2) in
  let eq2ineq = function
    | Eq (t1, t2, lc) -> [Leq (t1, t2, lc); Leq (t2, t1, lc)]
    | a -> [a] in
  let ans1 = concat_map eq2ineq ans1
  and ans2 = concat_map eq2ineq ans2 in
  let new_atoms = cnj2 @ ans2 in
  let interface, branch_states = match suppliers with
    | None -> VarSet.empty, []
    | Some (interface, branches) ->
      let branch cnj = lazy (
        try Some (solve ~cnj ~cmp_v ~cmp_w q.uni_v)
        with Terms.Contradiction _ -> None) in
      interface, List.map branch branches in
  let keep atom =
    List.exists (eq_atom atom) new_atoms ||
    let eqn, ineqn, opti, subopti = split_flatten ~cmp_v [atom] in
    let proves (eqs, ineqs, optis, suboptis) =
      implies ~cmp_v ~cmp_w q.uni_v eqs ineqs optis suboptis
        eqn ineqn opti subopti in
    proves (eqs2, ineqs2, optis2, suboptis2) ||
    (branch_states <> [] && VarSet.subset (fvs_atom atom) interface &&
     List.for_all (fun state -> match Lazy.force state with
         | Some state -> proves state
         | None -> true) branch_states) in
  let old = List.filter keep (cnj1 @ ans1) in
  let res =
    if not recover_caps then old
    else
      let smaller a b = match diff ~cmp_v a b with
        | [], c, _ -> c >/ !/0
        | _ -> false in
      let narrows (a, b) (c, d) =
        (equal_w ~cmp_v a c && smaller b d) || (equal_w ~cmp_v a d && smaller b c) ||
        (equal_w ~cmp_v b c && smaller a d) || (equal_w ~cmp_v b d && smaller a c) in
      let _, _, _, retained = split_flatten ~cmp_v old in
      let caps = List.filter (fun pair ->
          VarSet.subset (fvs_2w pair) interface && List.exists (narrows pair) retained)
          suboptis2 in
      if caps <> [] then NumEnv.strategy_mark env NumEnv.Supplier_pass;
      List.map expand_subopti caps @ old in
  let more_guard, res =
    match localvs with
    | Some localvs when not initstep ->
      List.partition
        (fun c -> VarSet.is_empty (VarSet.inter localvs (fvs_atom c)))
        res
    | _ -> [], res in
  prune_redund env ~cmp_v ~cmp_w (more_guard @ guard) res
