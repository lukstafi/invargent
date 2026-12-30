(** Candidate generation, scoring, rotation, and projection helpers for the
    native numeric abduction search ({!NumSort}, #349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Aux
open Defs
open Num
open NumDefs
open NumLogic

type t_br_state =
  (int ref * int) * (int * Terms.hvsubst) list * state * state

type t_validation = (VarSet.t * t_br_state) list

exception Omit_trans

(* Unexported, unmutated tuning constants from the legacy numeric solver. *)
let abd_discard_param_only = true
let general_reward = 2
let affine_threshold = 2
let affine_thresh_penalty = 3
let reward_locality = 3
let multi_levels_penalty = 4
let escaping_var_penalty = 4
let locality_vars_penalty = 6
let no_prem_var_penalty = 6
let no_prem_penalty_derived_only = true
let abduct_source_bonus = 0
let special_source_bonus = 7
let uplevel_penalty = 9
let discourage_upper_bound = 6
let discourage_already_bounded = 4
let upper_bound_outer_penalty = 5
let implied_by_prem_penalty = 0
let implicit_eq_penalty = 10
let encourage_not_yet_bounded = 2
let discourage_equations_1 = 4
let discourage_equations_2 = 4
let implied_ineqn_compensation = 1
let abd_scoring : [`Sum | `Min | `Max | `Avg] = `Sum

let w_complexity1 (env : NumEnv.t) bvs vars =
  let penalty = env.knobs.complexity_penalty in
  let update =
    match env.knobs.complexity_scale with
    | `Pow pow_scale ->
      fun kk -> kk ** pow_scale *. penalty
    | `LinThres (thres, step) ->
      fun kk ->
        if kk < thres then kk *. penalty
        else kk *. penalty +. step in
  int_of_float
    (List.fold_left
       (fun acc (m, k) ->
          if mon_has_any bvs m && k <>/ !/0 then
            let r = Ratio.float_of_ratio (Num.ratio_of_num k) in
            let r' =
              Ratio.float_of_ratio (Num.ratio_of_num (!/1 // k)) in
            let kk = max (abs_float r) (abs_float r') in
            acc -. update kk
          else acc)
       0. vars)

let implies_discard (env : NumEnv.t) ~cmp_v ~cmp_w uni_v ~bvs
    (eqs, ineqs, optis, suboptis) (c_eqn, c_ineqn, c_optis, c_suboptis) =
  let eqs' =
    if abd_discard_param_only
    then MonMap.filter (fun m _ -> mon_all_in bvs m) eqs
    else eqs in
  let ineqs' =
    if abd_discard_param_only
    then MonMap.filter (fun m _ -> mon_all_in bvs m) ineqs
    else ineqs in
  let c_eqn' =
    if abd_discard_param_only
    then List.filter
        (function
          | (m, _) :: _, _, _ -> mon_all_in bvs m
          | _ -> false) c_eqn
    else c_eqn in
  let c_ineqn' =
    if abd_discard_param_only
    then List.filter
        (function
          | (m, _) :: _, _, _ -> mon_all_in bvs m
          | _ -> false) c_ineqn
    else c_ineqn in
  if c_eqn' = [] && c_ineqn' = [] then
    NumEnv.search_implies env "abd_simple.implies_discard" ~cmp_v ~cmp_w uni_v
      eqs ineqs optis suboptis
      c_eqn c_ineqn c_optis c_suboptis
  else
    NumEnv.search_implies env "abd_simple.implies_discard" ~cmp_v ~cmp_w uni_v
      eqs' ineqs' optis suboptis
      c_eqn' c_ineqn' c_optis c_suboptis

let rec taut = function
  | Eq_w (vars, cst, _) -> vars = [] && cst =/ !/0
  | Leq_w (vars, cst, _) -> vars = [] && cst <=/ !/0
  | Opti_w (w1, w2) ->
    taut (Leq_w w1) && taut (Leq_w w2) &&
    (taut (Eq_w w1) || taut (Eq_w w2))
  | Subopti_w (w1, w2) ->
    taut (Leq_w w1) || taut (Leq_w w2)

let fvs_sep_w_formula (eqn, ineqn, optis, suboptis) =
  VarSet.union
    (vars_of_map fvs_w (eqn @ ineqn))
    (vars_of_map fvs_2w (optis @ suboptis))

let split_w_atom = function
  | Eq_w w -> [w], [], [], []
  | Leq_w w -> [], [w], [], []
  | Opti_w w12 -> [], [], [w12], []
  | Subopti_w w12 -> [], [], [], [w12]

let trans_w_atom ~cmp_v tr = function
  | Eq_w w -> Eq_w (sum_w ~cmp_v tr w)
  | Leq_w w -> Leq_w (sum_w ~cmp_v tr w)
  | Opti_w (w1, w2) -> Opti_w (sum_w ~cmp_v tr w1, sum_w ~cmp_v tr w2)
  | Subopti_w (w1, w2) -> Subopti_w (sum_w ~cmp_v tr w1, sum_w ~cmp_v tr w2)

(* Introduce indexes for missing variables. Keeps the exact Hashtbl insertion
   order because [abd_simple] iterates over the resulting table. *)
let complete_ineqs ~cmp_v ineqs =
  let ineqn = unsolve ineqs in
  let res = Hashtbl.create (MonMap.cardinal ineqs) in
  MonMap.iter (fun m m_ineqs -> Hashtbl.add res m m_ineqs) ineqs;
  List.iter
    (fun (vars, cst, lc) ->
       List.iter
         (fun ((m, coef), vars1) ->
            let c = mult (!/(-1) // coef) (vars1, cst, lc) in
            let lhs, rhs =
              try Hashtbl.find res m
              with Not_found -> affine_empty, affine_empty in
            if coef </ !/0 then
              Hashtbl.replace res m (affine_add ~is_lhs:true c lhs, rhs)
            else
              Hashtbl.replace res m (lhs, affine_add ~is_lhs:false c rhs))
         (one_out vars))
    ineqn;
  res

(* The lowest tier is rewritten first. A variable of a helper's opened
   postcondition means nothing outside the branch that opened it, so under a
   contract a bound moves from it to the contract's variables. The other
   direction would propose a bound that the definition cannot state. *)
let revert_uni ~cmp_v ~cmp_w ~uni_v ~bvs ?(rigid_params = VarSet.empty)
    ~nonparam_vars eqn =
  let contract = not (VarSet.is_empty rigid_params) in
  let tier v =
    if contract && VarSet.mem v nonparam_vars then 1
    else if not (uni_v v) || VarSet.mem v bvs then 3
    else if VarSet.mem v rigid_params then 2
    else 0 in
  let order v1 v2 =
    let c = compare (tier v1) (tier v2) in
    if c <> 0 then c else cmp_v v1 v2 in
  let cmp_w = order_rows order in
  let eqn = List.map (norm_w ~cmp_v:order) eqn in
  let rev_sb, _, _, _ = solve ~eqn ~cmp_v:order ~cmp_w uni_v in
  (* The caller substitutes these bindings under its own order. *)
  MonMap.map (norm_w ~cmp_v) (MonMap.filter (fun m (vars, _, _) ->
      let m_tier = List.fold_left (fun acc v -> min acc (tier v)) 3 (Coord.var_list m) in
      m_tier < 3 &&
      not (List.exists (fun (m', _) ->
          List.exists (fun v' -> tier v' <= m_tier) (Coord.var_list m')) vars)) rev_sb)

let revert_cst ~cmp_v qcmp_v uni_v eqn =
  let c_eqn, eqn = partition_map
      (function
        | [V [v], coef], cst, lc -> Left (cst // coef, (v, lc))
        | eq -> Right eq)
      eqn in
  let c_eqn = collect ~cmp_k:Num.compare_num c_eqn in
  let leq (v1, _) (v2, _) = not (qcmp_v v1 v2 = Left_of) || uni_v v1 in
  let c_eqn =
    concat_map
      (fun (cst, vars) ->
         let ov, olc = maximum ~leq vars in
         let o = [Coord.of_var ov, !/1] in
         map_some
           (fun (cv, lc) ->
              if cv = ov then None
              else
                let vs =
                  if cmp_v cv ov < 0 then [Coord.of_var cv, !/(-1); Coord.of_var ov, !/1]
                  else [Coord.of_var ov, !/1; Coord.of_var cv, !/(-1)] in
                Some (vs, !/0, lc))
           vars
         @ [(o, cst, olc)]) c_eqn in
  c_eqn @ eqn

let abd_cands (env : NumEnv.t) ~spend_first ~spend_candidate
    ~cmp_v ~qcmp_v ~cmp_w ~uni_v ~orig_ren ~upward_of
    ~bvs ?(rigid_params = VarSet.empty) ?(rigid_implied = fun _ -> false)
    ~nonparam_vars ~discard_ineqs
    ~eqs_acc0 ~ineqs_acc0 ~optis_acc ~suboptis_acc
    ~b_ineqs ~bh_ineqs ~d_ineqn ~d_ineqs
    (vars, cst, lc as w) =
  let score_bvs = VarSet.union bvs rigid_params in
  let rigid_only = VarSet.diff rigid_params bvs in
  let rigid_viol_ok a =
    if VarSet.is_empty rigid_only then true
    else
      match a with
      | Eq_w ((m, _) :: rest, _, _) | Leq_w ((m, _) :: rest, _, _) ->
        not (quant_viol uni_v cmp_v ~storeable:false bvs m rest)
        || rigid_implied a
      | Eq_w ([], _, _) | Leq_w ([], _, _) -> true
      | Opti_w _ | Subopti_w _ ->
        VarSet.disjoint (fvs_w_atom a) rigid_only
        || rigid_implied a in
  let knobs = env.knobs in
  let cands_vs =
    concat_map
      (fun ((v, coef), vars1) ->
         try
           let lhs, rhs = Hashtbl.find d_ineqs v in
           let c = mult (!/1 // abs_num coef) (vars1, cst, lc) in
           let ohs = if coef </ !/0 then lhs else rhs in
           List.map (fun d ->
               spend_first ();
               let from_d =
                 if knobs.concl_abd_penalty > 0 then
                   let v_w = [v, !/1], !/0, dummy_loc in
                   let d_w =
                     if coef </ !/0 then diff ~cmp_v d v_w
                     else diff ~cmp_v v_w d in
                   List.exists (equal_w ~cmp_v d_w) d_ineqn
                 else true in
               if coef </ !/0
               then Some from_d, norm_by_gcd (diff ~cmp_v c d)
               else Some from_d, norm_by_gcd (sum_w ~cmp_v c d))
             (affine_to_ineqn ohs)
         with Not_found -> [])
      (one_out vars) in
  let cands_cst =
    if cst =/ !/0 then []
    else map_some
        (fun (vars2, cst2, lc2) ->
           let s = sign_num cst in
           if sign_num cst2 <> s then None
           else (
             spend_first ();
             let c = mult (!/(-1) // cst) (vars, !/0, lc) in
             let d = mult (!/(-1) // cst2) (vars2, !/0, lc2) in
             if s > 0
             then Some (Some true, norm_by_gcd (diff ~cmp_v d c))
             else Some (Some true, norm_by_gcd (diff ~cmp_v c d))))
        d_ineqn in
  let cands = List.filter
      (fun (_, w) ->
         no_scope_viol ~cmp_v:qcmp_v ~upward_of ~bvs w &&
         rigid_viol_ok (Leq_w w))
      ((None, w) :: cands_cst @ cands_vs) in
  let less (x_ineqs, (_, x)) (y_ineqs, (_, y)) =
    spend_first ();
    let implies ineqs w =
      implies_ineq ~charge:(NumEnv.search_row_charge env "abd_simple.rank")
        ~cmp_v ~cmp_w ineqs w in
    implies y_ineqs x && not (implies x_ineqs y) in
  let minimal_cands =
    if knobs.more_general
    then
      let cands = List.map
          (fun (_, w as sw) ->
             spend_candidate ();
             let { state = (_, ineqs, _, _); _ } =
               solve_get_eqn ~use_quants:Ignore_viol
                 ~charge:(NumEnv.search_row_charge env "abd_simple.score")
                 ~ineqs:b_ineqs ~ineqn:[w] ~cmp_v ~cmp_w uni_v in
             ineqs, sw) cands in
      List.map snd (minimal ~less cands)
    else [] in
  let prem_vars = vars_of_map fvs_w d_ineqn in
  let down_v, skip_uplevel =
    match vars with
    | [V [v], _; V [v2], _] -> Some v, upward_of v2 v &&
                          (not knobs.only_off_by_1 || cst =/ !/1)
    | (m, _) :: _ -> Some (mon_min_var cmp_v m), false
    | _ -> assert false in
  let w_value is_orig orig_w (vars, cst, lc as w) =
    let cst_value =
      if cst =/ !/0 then 0
      else ~- (knobs.affine_penalty) -
             (if abs_num cst </ !/ affine_threshold then 0
              else affine_thresh_penalty) in
    let discard_value =
      if WSet.mem w discard_ineqs then ~- (knobs.discard_penalty) else 0 in
    let minimal =
      if List.exists (fun (_, w') -> w' == orig_w) minimal_cands
      then
        if knobs.more_general && equal_w ~cmp_v orig_w w
        then general_reward else 0
      else 0 in
    let locality =
      if not is_orig then 0
      else
        match vars with
        | [] -> 0
        | (m, _) :: tl ->
          let v = mon_min_var cmp_v m in
          let tl_vs = concat_map (fun (m2, k2) -> List.map (fun v2 -> v2, k2) (Coord.var_list m2)) tl in
          if List.for_all (fun (v2, _) -> qcmp_v v v2 = Same_params) tl_vs
             && List.for_all (fun v2 -> qcmp_v v v2 = Same_params) (Coord.var_list m)
          then reward_locality
          else
            let v_orig =
              try Hashtbl.find orig_ren v with Not_found -> v in
            (if List.exists
                (fun (v2, _) ->
                   upward_of v2 v && List.exists
                     (fun (v3, _) -> upward_of v3 v2) tl_vs) tl_vs
             then ~- multi_levels_penalty
             else 0) +
              (if List.exists
                  (fun (v2, _) ->
                     not (upward_of v2 v_orig) &&
                     qcmp_v v2 v_orig <> Same_params) tl_vs
               then ~- escaping_var_penalty
               else 0) +
              locality_vars_penalty *
                List.fold_left
                  (fun acc (v2, _) ->
                     if qcmp_v v v2 <> Same_params then acc - 1
                     else acc)
                  1 tl_vs +
              upper_bound_outer_penalty *
                List.fold_left
                  (fun acc (v2, k2) ->
                     if upward_of v2 v_orig && k2 >/ !/0 then acc - 1
                     else acc)
                  0 tl_vs +
              knobs.nonparam_vars_penalty *
                List.fold_left
                  (fun acc (v2, _) ->
                     if VarSet.mem v2 nonparam_vars then acc - 1
                     else acc)
                  0 tl_vs in
    let bound =
      match vars with
      | [v, k] ->
        let bounded =
          try
            let lhs, rhs = Hashtbl.find bh_ineqs v in
            k >/ !/0 && CombMap.exists (fun vars _ -> vars = []) lhs ||
            k </ !/0 && CombMap.exists (fun vars _ -> vars = []) rhs
          with Not_found -> false in
        if bounded then ~- discourage_already_bounded
        else encourage_not_yet_bounded
      | (v, k) :: vars1 ->
        let w' = vars1, cst, lc in
        let bounded =
          try
            let lhs, rhs = Hashtbl.find bh_ineqs v in
            k >/ !/0 &&
            affine_exists (equal_w ~cmp_v w') lhs ||
            k </ !/0 &&
            affine_exists (equal_w ~cmp_v w') rhs
          with Not_found -> false in
        if bounded then ~- discourage_equations_1 else 0
      | _ -> 0 in
    let upper_bound =
      if List.for_all (fun (_, k) -> k >/ !/0) vars
      then ~- discourage_upper_bound else 0 in
    let complexity = w_complexity1 env score_bvs vars in
    let constraining =
      List.fold_left
        (fun acc (m, k) ->
           try
             let lhs, rhs = Hashtbl.find bh_ineqs m in
             if List.exists (fun v -> VarSet.mem v score_bvs) (Coord.var_list m) &&
                (k >/ !/0 && CombMap.is_empty rhs ||
                 k </ !/0 && CombMap.is_empty lhs)
             then acc + knobs.reward_constrn
             else acc
           with Not_found -> acc)
        0 vars in
    cst_value + discard_value + locality + bound + upper_bound +
      complexity + constraining + minimal in
  let cands =
    map_some
      (fun (prem_abduced, (vars, cst, _ as w)) ->
         spend_first ();
         try
           if List.exists
               (fun d_w -> contr_w false (sum_w ~cmp_v w d_w)) d_ineqn
           then raise Omit_trans;
           let _, new_eqn, new_ineqn, _, new_viol as acc =
             solve_scoped ~use_quants:(Store_viol score_bvs)
               ~charge:(NumEnv.search_row_charge env "abd_simple.score")
               ~eqs:eqs_acc0 ~ineqs:ineqs_acc0
               ~optis:optis_acc ~suboptis:suboptis_acc
               ~ineqn:[w] ~cmp_v ~cmp_w uni_v in
           if not (List.for_all rigid_viol_ok new_viol) then raise Omit_trans;
           let score_ineqn =
             concat_map
               (function
                 | Leq_w w -> if List.memq w new_ineqn then [] else [w]
                 | Eq_w w -> [w; mult !/(-1) w]
                 | Opti_w (w1, w2) | Subopti_w (w1, w2) -> [w1; w2])
               new_viol @
             new_eqn @ List.map (mult !/(-1)) new_eqn @
             new_ineqn in
           let score_ineqn = List.fold_left
               (fun acc w ->
                  if taut_w false w || List.exists (equal_w ~cmp_v w) acc
                  then acc else w :: acc)
               [] score_ineqn in
           let scores =
             match score_ineqn with
             | hd :: tl ->
               w_value true w hd :: List.map (w_value false w) tl
             | [] -> assert false in
           let i2f = float_of_int and f2i = int_of_float in
           let special_bonus () =
             if prem_abduced = None &&
                (not knobs.only_off_by_1 || cst =/ !/1) &&
                List.tl score_ineqn = [] then
               let nonlocal_pair =
                 match vars with
                 | (V [v], _) :: (V [v2], _) :: [] -> upward_of v2 v
                 | _ -> false in
               if nonlocal_pair then special_source_bonus else 0
             else 0 in
           let implied_ineqn_correction =
             implied_ineqn_compensation *
               (List.length score_ineqn - 1) in
           let uplevel_score =
             if knobs.prefer_bound_to_outer && skip_uplevel
             then match down_v, vars with
               | Some down_v, [V [v], _; _] ->
                 if upward_of v down_v then ~- uplevel_penalty else 0
               | _, [] -> ~- uplevel_penalty
               | _ -> 0
             else 0 in
           let implied_by_prem_score =
             if List.exists
                 (fun d_w -> taut_w false (diff ~cmp_v w d_w)) d_ineqn
             then ~- implied_by_prem_penalty else 0 in
           let implicit_eq_score =
             if List.exists
                 (fun d_w -> taut_w true (sum_w ~cmp_v w d_w)) d_ineqn
             then ~- implicit_eq_penalty else 0 in
           let concl_abd_score =
             if prem_abduced = Some false then ~- (knobs.concl_abd_penalty)
             else 0 in
           let no_prem_vars_score =
             if no_prem_penalty_derived_only && prem_abduced = None
             then 0
             else if
               List.exists (fun (m, _) -> List.exists (fun v -> VarSet.mem v prem_vars) (Coord.var_list m)) vars
             then 0 else ~- no_prem_var_penalty in
           let bound_vs_local =
             if knobs.prefer_bound_to_local then special_bonus () else 0 in
           let score =
             concl_abd_score + bound_vs_local +
               uplevel_score + implied_by_prem_score +
               implicit_eq_score + no_prem_vars_score +
               (if prem_abduced = None then abduct_source_bonus else 0) +
               (if new_eqn = [] then 0 else ~- discourage_equations_2) +
               (match abd_scoring with
                | `Sum -> List.fold_left (+) 0 scores
                | `Min -> maximum ~leq:(>=) scores
                | `Max -> maximum ~leq:(<=) scores
                | `Avg ->
                  f2i (i2f (List.fold_left (+) 0 scores) /.
                         i2f (List.length new_ineqn)))
             + implied_ineqn_correction in
           Some (score, (prem_abduced = None, acc, w))
         with
         | Terms.Contradiction _ | Omit_trans -> None)
      cands in
  try [snd (List.find (fun (_, (_, _, w)) -> taut_w false w) cands)]
  with Not_found ->
    (* A candidate about an index [r] of a package demands a bound that every
       arm has to meet. When the goal is not about [r], such a candidate comes
       last. Otherwise the goal [u ≤ x] under [u ≤ r] gives [r ≤ x], which an
       arm that returns [u] does not meet (#1425). *)
    let package_indices w = VarSet.inter nonparam_vars (fvs_w w) in
    let own = package_indices w in
    let others, demands = List.partition
        (fun (_, (_, _, cand)) -> VarSet.subset (package_indices cand) own)
        (List.sort (fun (x, _) (y, _) -> compare y x) cands) in
    List.map snd (others @ demands)

let rename_w = NumLogic.rename_w

let rename_w_atom ~cmp_v sb = function
  | Eq_w w -> Eq_w (rename_w ~cmp_v sb w)
  | Leq_w w -> Leq_w (rename_w ~cmp_v sb w)
  | Opti_w (w1, w2) -> Opti_w (rename_w ~cmp_v sb w1, rename_w ~cmp_v sb w2)
  | Subopti_w (w1, w2) -> Subopti_w (rename_w ~cmp_v sb w1, rename_w ~cmp_v sb w2)

let local_split ~cmp_v ~bvs ~xbvs eqn ineqn optis suboptis =
  let leq x y =
    let c = cmp_v x y in
    if c = Same_quant then VarSet.mem x bvs else c <> Right_of in
  let pick_var vs = maximum ~leq (VarSet.elements vs) in
  let eqn = List.map (fun w -> pick_var (fvs_w w), w) eqn
  and ineqn = List.map (fun w -> pick_var (fvs_w w), w) ineqn
  and optis = List.map (fun o -> pick_var (fvs_2w o), o) optis
  and suboptis = List.map (fun o -> pick_var (fvs_2w o), o) suboptis in
  let split xvs = map_some
      (fun (v, a) -> if VarSet.mem v xvs then Some a else None) in
  List.map
    (fun (x, xvs) ->
       let x_eqn = split xvs eqn in
       let x_ineqn = split xvs ineqn in
       x, (x_eqn, x_ineqn, split xvs optis, split xvs suboptis))
    xbvs

let subst_chi ~cmp_v chi_sb pos_chi =
  List.fold_left
    (fun (acc_eqn, acc_ineqn, acc_optis, acc_suboptis)
      (i, renaming) ->
      let (eqn, ineqn, optis, suboptis) =
        try List.assoc i chi_sb
        with Not_found -> [], [], [], [] in
      let eqn = List.map (rename_w ~cmp_v renaming) eqn
      and ineqn = List.map (rename_w ~cmp_v renaming) ineqn
      and optis = List.map
          (fun (w1, w2) -> rename_w ~cmp_v renaming w1, rename_w ~cmp_v renaming w2)
          optis
      and suboptis = List.map
          (fun (w1, w2) -> rename_w ~cmp_v renaming w1, rename_w ~cmp_v renaming w2)
          suboptis in
      eqn @ acc_eqn, ineqn @ acc_ineqn,
      optis @ acc_optis, suboptis @ acc_suboptis)
    ([], [], [], []) pos_chi

let subst_chi_incr ~cmp_v ~bvs:_ ~xbvs pos_chi a =
  let leq x y = cmp_v x y >= 0 in
  let v = maximum ~leq (VarSet.elements (fvs_w_atom a)) in
  List.fold_left
    (fun acc (i, renaming) ->
       if List.exists (fun (j, xvs) -> i = j && VarSet.mem v xvs) xbvs
       then rename_w_atom ~cmp_v renaming a :: acc
       else acc)
    [] pos_chi

let validate_incr (ctx : NumEnv.ctx) ~cmp_v ~cmp_w uni_v ~bvs ~xbvs validation a =
  let added_vs = fvs_w_atom a in
  try
    let validation =
      List.map
        (fun (br_vs, ((brs_r, brs_n),
                      chi_pos, (d_eqs, d_ineqs, d_optis, d_suboptis),
                      (dc_eqs, dc_ineqs, dc_optis, dc_suboptis)) as br) ->
          let prem_state =
            try
              Right (solve ~charge:(NumEnv.validate_row_charge ctx.env "abd_simple.validate_incr")
                       ~eqs:d_eqs ~ineqs:d_ineqs
                       ~optis:d_optis ~suboptis:d_suboptis
                       ~cnj':[a]
                       ~cmp_v ~cmp_w uni_v)
            with Terms.Contradiction _ as e -> Left e in
          match prem_state with
          | Right (d_eqs, d_ineqs, d_optis, d_suboptis) ->
            let u = subst_chi_incr ~cmp_v ~bvs ~xbvs chi_pos a in
            let dc_eqs, dc_ineqs, dc_optis, dc_suboptis =
              solve ~charge:(NumEnv.validate_row_charge ctx.env "abd_simple.validate_incr")
                ~eqs:dc_eqs ~ineqs:dc_ineqs
                ~optis:dc_optis ~suboptis:dc_suboptis
                ~cnj':(a :: u)
                ~cmp_v ~cmp_w uni_v in
            (VarSet.union added_vs br_vs,
             ((brs_r, brs_n),
              chi_pos, (d_eqs, d_ineqs, d_optis, d_suboptis),
              (dc_eqs, dc_ineqs, dc_optis, dc_suboptis)))
          | Left e ->
            if ctx.nodeadcode then (
              decr brs_r;
              if !brs_r <= 0 then (ctx.flags.deadcode <- true; raise e)
              else br)
            else br)
        validation in
    List.iter (fun (_, ((brs_r, brs_n), _, _, _)) -> brs_r := brs_n)
      validation;
    validation
  with e ->
    List.iter (fun (_, ((brs_r, brs_n), _, _, _)) -> brs_r := brs_n)
      validation;
    raise e

let sample_rotations ~spend_first ~cmp_v samples premises goals =
  let fit sample rotations goal =
    spend_first ();
    match subst_w ~cmp_v sample goal with
    | [], y, _ when y <>/ !/0 ->
      MonMap.fold (fun m binding acc ->
          spend_first ();
          try match binding, MonMap.find m sample with
            | ([], x, loc), ([], x', _) when x <>/ x' ->
              let k = y // (x -/ x') in
              WSet.add ([m, k], minus_num (k */ x), loc) acc
            | _ -> acc
          with Not_found -> acc) premises rotations
    | _ -> rotations in
  List.fold_left (fun rotations sample ->
      List.fold_left (fit sample) rotations goals) WSet.empty samples

(* The row [v <= goal], which {!project_rows} sorts. The search keeps [cmp_v],
   which remembers each variable that it compares and gets slower with each one. So
   the fresh [v] of a projection must stay out of [cmp_v]: only [rank] tells it
   from the others (#1363). *)
let row_below v goal =
  let vars, cst, loc = mult !/(-1) goal in
  (Coord.of_var v, !/1) :: vars, cst, loc

let project_rows (env : NumEnv.t) ~cmp_v ~rank ~eqn ~ineqn =
  let order x y =
    let k = compare (rank x) (rank y) in
    (* Two rows can start with the same fresh variable. *)
    if k <> 0 then k else if x = y then 0 else cmp_v x y in
  let reorder = List.map (norm_w ~cmp_v:order) in
  let _, bounds, _, _ =
    solve ~charge:(NumEnv.search_row_charge env "abd_simple.solve")
      ~eqn:(reorder eqn) ~ineqn:(reorder ineqn)
      ~cmp_v:order ~cmp_w:(order_rows order) (fun _ -> false) in
  bounds

let projected_goal_bounds (env : NumEnv.t) ~cmp_v ~hidden ~eqn ~ineqn goal =
  let margin = Terms.fresh_num_var () in
  let rank v = if v = margin then 1 else if hidden v then 0 else 2 in
  let bounds = project_rows env ~cmp_v ~rank ~eqn ~ineqn:(row_below margin goal :: ineqn) in
  try let _, upper = MonMap.find (Coord.of_var margin) bounds in
    List.map (norm_w ~cmp_v) (affine_to_ineqn upper)
  with Not_found -> []

let projected_subopti_bounds (env : NumEnv.t) ~spend_first ~cmp_v ~elim ~eqn ~ineqn (g1, g2) =
  let d = Terms.fresh_num_var () in
  let rank v = if v = d then 2 else if elim v then 0 else 1 in
  match project_rows env ~cmp_v ~rank ~eqn ~ineqn:(row_below d g1 :: row_below d g2 :: ineqn) with
  | exception Terms.Contradiction _ -> `Taut
  | bounds ->
    let has_elim vs =
      List.exists (fun (m, _) -> List.exists (fun v -> v <> d && elim v) (Coord.var_list m)) vs in
    let unit_head = function
      | ((_, k) :: _, _, _) as w when abs_num k <>/ !/1 ->
        mult (!/1 // abs_num k) w
      | w -> w in
    let rec collect acc = function
      | [] -> Some (affine_to_ineqn acc)
      | (vs, cst, lc) :: rest ->
        spend_first ();
        if has_elim vs then collect acc rest
        else
          match List.assoc_opt (Coord.of_var d) vs with
          | Some slope when slope >/ !/0 ->
            let vs' = List.remove_assoc (Coord.of_var d) vs in
            if vs' = [] then
              if cst >=/ !/0 then None
              else collect acc rest
            else
              let neg = unit_head (norm_w ~cmp_v (mult !/(-1) (vs', cst, lc))) in
              collect (affine_add ~is_lhs:false neg acc) rest
          | _ -> collect acc rest in
    match collect affine_empty (unsolve bounds) with
    | None -> `Taut
    | Some rows -> `Bounds rows

let try_projected_subopti (env : NumEnv.t) ~spend_first ~cmp_v ~qcmp_v ~uni_v ~bvs
    ~eqs_acc0 ~d_eqn' ~d_ineqn' ~try_trans_a pair =
  let hidden v = uni_v v && not (VarSet.mem v bvs) in
  let goal_vs = fvs_2w pair in
  let goal_ex = VarSet.filter (fun v -> not (uni_v v)) goal_vs in
  let unguarded_hidden v =
    hidden v && not (VarSet.exists (fun e -> qcmp_v v e = Left_of) goal_ex) in
  let bad_vs = VarSet.filter unguarded_hidden goal_vs in
  if VarSet.is_empty bad_vs then false
  else
    let elim v =
      unguarded_hidden v
      || (not (VarSet.mem v bvs) && not (VarSet.mem v goal_ex) &&
          VarSet.exists (fun u -> qcmp_v u v = Left_of) bad_vs) in
    let p_eqn = List.map (subst_w ~cmp_v eqs_acc0) d_eqn'
    and p_ineqn = List.map (subst_w ~cmp_v eqs_acc0) d_ineqn' in
    match projected_subopti_bounds env ~spend_first ~cmp_v ~elim
            ~eqn:p_eqn ~ineqn:p_ineqn pair with
    | `Taut -> true
    | `Bounds rows ->
      let touches_bvs w =
        VarSet.exists (fun v -> VarSet.mem v bvs) (fvs_w w) in
      let witness_rows, param_rows =
        List.partition (fun w -> not (touches_bvs w)) rows in
      let rec try_pairs = function
        | [] -> ()
        | r1 :: rest ->
          List.iter (fun r2 ->
              spend_first ();
              try_trans_a (Subopti_w (r1, r2))) rest;
          try_pairs rest in
      try_pairs witness_rows;
      List.iter (fun r -> try_trans_a (Leq_w r)) witness_rows;
      List.iter (fun r1 ->
          List.iter (fun r2 ->
              spend_first ();
              try_trans_a (Subopti_w (r1, r2))) param_rows)
        witness_rows;
      try_pairs param_rows;
      List.iter (fun r -> try_trans_a (Leq_w r)) param_rows;
      false

let complete_hidden_witness_bounds ~spend_first ~cmp_v ~hidden_witness
    ~d_ineqs d_ineqs0 =
  let is_linear_bound (vars, _, _) =
    List.for_all (fun (m, _) -> Coord.degree m = 1) vars in
  let norm_row w = norm_by_gcd (norm_by_lcd (norm_w ~cmp_v w)) in
  let has_scaled_hidden_witness (vars, _, _) =
    List.exists (function
        | V [v], coef -> hidden_witness v && abs_num coef >/ !/1
        | _ -> false) vars in
  let d_rows = unsolve d_ineqs0 in
  let witness_seeds =
    map_some (fun w ->
        if is_linear_bound w then
          let nw = norm_row w in
          if has_scaled_hidden_witness nw then Some nw else None
        else None) d_rows in
  (* Eliminate one visible variable without introducing another. The probe
     checks the same pairs as expansion but never constructs or charges a row. *)
  let exception Limit in
  let iter_pairs remaining rows visit =
    List.iter (fun ((vars, cst, lc) as w) ->
        let vs = fvs_w w in
        List.iter (function
            | (V [u] as m), coef when not (hidden_witness u) ->
              (match Hashtbl.find_opt d_ineqs m with
               | None -> ()
               | Some (lhs, rhs) ->
                 let bounds, combine =
                   if coef >/ !/0 then lhs, sum_w ~cmp_v else rhs, diff ~cmp_v in
                 let rest = lazy (
                   mult (!/1 // abs_num coef) (List.remove_assoc m vars, cst, lc)) in
                 CombMap.iter (fun bvars (bcst, blc) ->
                     if !remaining = 0 then raise Limit;
                     decr remaining;
                     let b = bvars, bcst, blc in
                     if is_linear_bound b && VarSet.subset (fvs_w b) vs then
                       visit (fun () -> combine (Lazy.force rest) b))
                   bounds)
            | _ -> ()) vars) rows in
  let can_expand () =
    let exception Found in
    try
      iter_pairs (ref 256) witness_seeds (fun _ -> raise Found);
      false
    with Found -> true | Limit -> false in
  let rounds w = not (equal_w ~cmp_v (round_closed_row w) w) in
  if not (List.exists rounds witness_seeds || can_expand ()) then []
  else
    let max_rounds = 3 and max_derived = 64 and remaining = ref 512 in
    let seen = ref (wset_of_list (List.map norm_row d_rows)) in
    let derived = ref [] and count = ref 0 in
    let add_row w =
      if !count < max_derived && is_linear_bound w && not (taut_w false w)
         && VarSet.exists hidden_witness (fvs_w w) then
        let w = round_closed_row (norm_row w) in
        if not (taut_w false w) && VarSet.exists hidden_witness (fvs_w w)
           && not (WSet.mem w !seen) then (
          seen := WSet.add w !seen;
          derived := w :: !derived;
          incr count;
          Some w)
        else None
      else None in
    let seed_rounded =
      map_some (fun nw ->
          let rw = round_closed_row nw in
          if equal_w ~cmp_v rw nw then None
          else match add_row rw with
            | Some added when has_scaled_hidden_witness added -> Some added
            | _ -> None)
        witness_seeds in
    let rec expand round frontier =
      if round < max_rounds && frontier <> [] && !count < max_derived then (
        let next = ref [] in
        iter_pairs remaining frontier (fun derive ->
            spend_first ();
            (match add_row (derive ()) with
             | Some added when has_scaled_hidden_witness added ->
               next := added :: !next
             | _ -> ());
            if !count >= max_derived then raise Limit);
        expand (round + 1) (List.rev !next)) in
    (try expand 0 (seed_rounded @ witness_seeds) with Limit -> ());
    List.rev !derived

let joint_sample_rotations (env : NumEnv.t) ~spend_first ~cmp_v samples premises goals =
  let directions = List.map (norm_w ~cmp_v) (unsubst premises) in
  let fit acc goal =
    let known = List.filter (fun sb ->
        spend_first ();
        let vars, _, _ = subst_w ~cmp_v sb goal in
        vars = []) samples in
    if List.length known < 2 || zero_p (subst_w ~cmp_v premises goal) then acc else
    let rows =
      List.fold_left (NumDisjElim.intersect_equations ~cmp_v) (directions @ [goal]) known in
    List.fold_left (fun acc row ->
        spend_first ();
        let vars, _, _ as correction = diff ~cmp_v row goal in
        if vars <> [] && List.length vars < env.knobs.abd_prune_at &&
           zero_p (subst_w ~cmp_v premises correction)
        then WSet.add correction acc else acc) acc rows in
  List.fold_left fit WSet.empty goals
