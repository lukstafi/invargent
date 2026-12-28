(** Disjunction elimination and convex-hull generalization for the native
    numeric sort ({!NumSort}, #349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Aux
open Defs
open Num
open NumDefs
open NumLogic

let opti_postcond_reward = 5
let preserve_params = false
let preserve_only_target = false
let excuse_case_by_common = false
let abductive_disjelim = false
let primary_only_target = true
let disjelim_lp_pivot_budget = 200_000
let disjelim_lp_min_batch = 4

let w_complexity2 bvs (vars, cst, _) =
  let open Big_int in
  let ratio_size r =
    pred_big_int
      (add_big_int
         (abs_big_int (Ratio.numerator_ratio r))
         (abs_big_int (Ratio.denominator_ratio r))) in
  let cc = ratio_size (Num.ratio_of_num cst) in
  let reward = big_int_of_int opti_postcond_reward in
  List.fold_left
    (fun acc (m, k) ->
       if mon_has_any bvs m then
         sub_big_int acc (ratio_size (Num.ratio_of_num k))
       else add_big_int acc reward)
    cc vars

(* A branch substitution sends each candidate affine equation to its
   residual. Row reduction on the residuals, carrying the original rows,
   returns a basis of the combinations that vanish on this branch. *)
let intersect_equations ~cmp_v rows eqs =
  let rec kernel = function
    | [] -> []
    | (row, image) :: rest when zero_p image -> row :: kernel rest
    | (row, (vars, cst, _ as image)) :: rest ->
      let coefficient, pivot = match vars with
        | (v, k) :: _ ->
          (fun (vs, _, _) -> try List.assoc v vs with Not_found -> !/0), k
        | [] -> (fun (_, c, _) -> c), cst in
      let eliminate (other, residual as pair) =
        let k = coefficient residual in
        if k =/ !/0 then pair else
          let ratio = k // pivot in
          diff ~cmp_v other (mult ratio row), diff ~cmp_v residual (mult ratio image) in
      kernel (List.map eliminate rest) in
  kernel (List.map (fun row -> row, subst_w ~cmp_v eqs row) rows)

(* With one equation on the first branch, the intersection can only keep
   that equation or discard it. A nonzero residual on any other branch
   leaves no affine equation to add on replay. *)
let use_common_affine_fit (env : NumEnv.t) ~cmp_v first rest =
  match env.fits.affine with
  | Observe seen when !seen <> Possible ->
    let possible = match MonMap.to_seq first () with
      | Seq.Nil -> false
      | Seq.Cons ((m, rhs), tail) when Seq.is_empty tail ->
        let row = norm_w ~cmp_v (equation_of_binding m rhs) in
        w_has_nonlinear row ||
        List.for_all (fun (eqs, _) -> zero_p (subst_w ~cmp_v eqs row)) rest
      | Seq.Cons _ -> true in
    seen := (if possible then Possible else Redundant);
    false
  | _ -> NumEnv.use_affine_fit env

let ptope_mem (type k t) (module S : SideTable with type key = k and type t = t)
    ptope w_key w_c =
  match S.find_opt ptope w_key with
  | Some (c, _) -> w_c <=/ c
  | None -> false

(* A supplier can spend one allowance on different result coordinates.
   Normalize each selected one-coordinate face to coefficient +-1.
   Its inward distance is affine in the result and captured parameters. *)
let aggregate_result_caps (env : NumEnv.t) ~cmp_v ~uni_v ~result_indices ~param_bvs
    polytopes faces =
  if VarSet.cardinal result_indices < 2 then [] else
  let distance v =
    let bounds = map_some (fun (vars, _, _ as row) ->
        if w_has_nonlinear row || not (VarSet.subset (VarSet.remove v (fvs_w row)) param_bvs) then None
        else try
          let a = List.assoc (Coord.of_var v) vars in
          Some (mult (minus_num (!/1 // abs_num a)) row)
        with Not_found -> None) faces in
    match bounds with
    | [] -> None | [w] -> Some w
    | _ ->
      (* The coordinate may have both a near and a far endpoint. The
         face shared by the other suppliers identifies the common origin
         of the axis segments. Ties supply no preferred direction. *)
      let score w = List.fold_left (fun n (eqs, _) ->
          if zero_p (subst_w ~cmp_v eqs w) then n + 1 else n) 0 polytopes in
      match List.sort (fun (n, _) (m, _) -> compare m n)
              (List.map (fun w -> score w, w) bounds) with
      | (n, w) :: (m, _) :: _ when n > m -> Some w
      | _ -> None in
  match map_some distance (VarSet.elements result_indices) with
  | first :: second :: rest when NumEnv.use_affine_fit env ->
    (* Eliminate the supplier coordinates before the value of the
       objective. The projected interval has constant endpoints. *)
    let value = Terms.fresh_num_var () in
    let last a b = match a = value, b = value with
      | true, false -> 1 | false, true -> -1 | _ -> cmp_v a b in
    let maximum direction =
      let definition = diff ~cmp_v:last ([Coord.of_var value, !/1], !/0, dummy_loc) (norm_w ~cmp_v:last direction) in
      let upper (eqs, ineqs) = match subst_w ~cmp_v eqs direction with
        | [], c, _ -> c
        | _ ->
          let solved, bounds, _, _ = solve ~charge:env.count_charge ~eqn:(definition :: unsubst eqs)
              ~ineqn:(unsolve ineqs) ~cmp_v:last ~cmp_w:(order_rows last) uni_v in
          if MonMap.mem (Coord.of_var value) solved then
            match MonMap.find (Coord.of_var value) solved with [], c, _ -> c | _ -> raise Not_found
          else fst (CombMap.find [] (snd (MonMap.find (Coord.of_var value) bounds))) in
      try match List.map upper polytopes with
        | [] -> None | u :: us -> Some (List.fold_left max_num u us)
      with Not_found -> None in
    let cap_sum = function
      | a :: b :: others ->
        let total = List.fold_left (sum_w ~cmp_v) a (b :: others) in
        map_opt (maximum total) (fun endpoint -> diff ~cmp_v total ([], endpoint, dummy_loc))
      | _ -> None in
    let distances = first :: second :: rest in
    let caps = match cap_sum distances with None -> [] | Some w -> [w] in
    (* Measuring each distance in units of its own finite range recovers
       the same simplex face after rescaling separate coordinates. *)
    let scaled = map_some (fun w -> match maximum w with
        | Some u when u >/ !/0 -> Some (u, mult (!/1 // u) w)
        | _ -> None) distances in
    (match scaled with
     | (u, _) :: others when List.length scaled <> List.length distances ||
           List.exists (fun (v, _) -> u <>/ v) others ->
       (match cap_sum (List.map snd scaled) with None -> caps | Some w -> caps @ [w])
     | _ -> caps)
  | _ -> []

let disjelim_aux (env : NumEnv.t) q ~previous ~target_vs ~preserve ~bvs ~param_bvs
    ~guess ~initstep brs =
  let knobs = env.knobs in
  (* The hull has no row limit of its own, and on unrelated branches it can take
     minutes. The test of a guard report has to count that work (#1306). *)
  let count = env.count_charge in
  let solve ?(charge = count) = solve ~charge
  and implies_case ?(charge = count) = implies_case ~charge
  and implies ?(charge = count) = implies ~charge in
  let cmp_v = make_cmp q in
  (* Move preserved variables to the front of parameters but behind
     variables that should be eliminated. *)
  let cmp_v v1 v2 =
    let v1p = VarSet.mem v1 preserve and v2p = VarSet.mem v2 preserve
    and v1b = VarSet.mem v1 param_bvs and v2b = VarSet.mem v2 param_bvs in
    if      v1p && not v2p && v2b then -1
    else if v1p && not (v2p || v2b) then 1
    else if not v1p && v1b && v2p then 1
    else if not v1p && v1b && not (v2p || v2b) then 1
    else if not (v1p || v1b) && (v2p || v2b) then -1
    else cmp_v v1 v2 in
  let cmp_w = order_rows cmp_v in
  let preserved =
    if preserve_params then VarSet.union preserve param_bvs
    else if preserve_only_target then target_vs
    else preserve in
  (* Case-split on [optis]. Discard empty disjuncts. *)
  let branches = List.filter_map (fun x -> x)
      (List.mapi (fun idx (prem, br) ->
         try
           let prem = flatten_formula ~cmp_v prem in
           let recover = source_scale_detail ~cmp_v br in
           let eqs, ineqs, optis, suboptis =
             solve ~cnj:br ~cmp_v ~cmp_w q.uni_v in
           (* Splitting an already established arm can bring irrelevant
              indices into the result and change later caller abduction. *)
           let suboptis = List.filter (fun (a, b) ->
               let holds w =
                 implies_case ~cmp_v ~cmp_w q.uni_v eqs ineqs [] [w] [] [] in
               not (holds a || holds b)) suboptis in
           let dropped_after = VarSet.diff param_bvs preserved in
           let allow_premise_row w =
             VarSet.disjoint (fvs_w w) dropped_after in
           let lost_by_filter_or_export ~branch eqs ineqs =
             let has_unprojected_drop map =
               MonMap.exists (fun m _ ->
                   not (mon_all_in preserved m) &&
                   (mon_has_any dropped_after m || Coord.is_nonlin m)) map in
             has_unprojected_drop eqs || has_unprojected_drop ineqs ||
             let eqs_kept = MonMap.filter (fun m _ -> mon_all_in preserved m) eqs in
             let ineqs_kept = MonMap.filter (fun m _ -> mon_all_in preserved m) ineqs in
             let lost ~equ w =
               expandable_row ~equ w = None &&
               (not branch || source_scale_opt (recover eqs) ~equ w = None) in
             List.exists (lost ~equ:true) (unsubst eqs_kept) ||
             List.exists (lost ~equ:false) (unsolve ineqs_kept) in
           let regions = map_some
             (fun opti_subopti ->
                try
                  let o_eqn, o_ineqn, _, _ = split_formula opti_subopti in
                  Option.iter (fun observe ->
                      observe { NumEnv.branch = idx; preserved; allow_premise_row;
                                input = { state = eqs, ineqs, [], []; eqn = o_eqn;
                                          ineqn = o_ineqn; cmp_v } })
                    env.on_region;
                  (* Enumeration counts choices. Each choice also projects
                     the branch and its premise under the chosen equalities.
                     The empty product represents a branch without a split. *)
                  let charge = match opti_subopti with
                    | [] -> count
                    | _ -> NumEnv.traced_row_charge env "disjelim.region" in
                  (* Prune LP-redundant pending rows per split region. If any
                     dropped row could rely on a premise later removed by
                     [MonMap.filter] or [export_row]
                     (after implicit substitution, pivot normalization, or
                     stronger-bound replacement), fall back to an unreduced solve. *)
                  let lp_stats = match env.reducer_stats with
                    | Some stats -> stats
                    | None -> NumLinear.make_lp_reduce_stats () in
                  let lp_dropped () =
                    lp_stats.scale_dropped + lp_stats.lp_dropped_new +
                    lp_stats.lp_dropped_old in
                  let reduce_pending = match opti_subopti with
                    | [] -> None
                    | _ ->
                      Some (NumLinear.make_pending_reducer
                              ~mode:NumLinear.Lp_with_ineqs
                              ~pivot_budget:disjelim_lp_pivot_budget
                              ~min_batch:disjelim_lp_min_batch
                              ~allow_premise_row ~stats:lp_stats ()) in
                  let dropped_before = lp_dropped () in
                  let eqs', ineqs', _, _ =
                    solve ~charge ?reduce_pending ~eqs ~ineqs
                      ~eqn:o_eqn ~ineqn:o_ineqn ~cmp_v ~cmp_w q.uni_v in
                  let eqs, ineqs =
                    if lp_dropped () > dropped_before &&
                       lost_by_filter_or_export ~branch:true eqs' ineqs' then
                      let eqs, ineqs, _, _ =
                        solve ~charge ~eqs ~ineqs
                          ~eqn:o_eqn ~ineqn:o_ineqn ~cmp_v ~cmp_w q.uni_v in
                      eqs, ineqs
                    else eqs', ineqs' in
                  let cnj' = subst_w_formula ~cmp_v eqs prem in
                  let dropped_before = lp_dropped () in
                  let p_eqs', p_ineqs', p_optis', p_suboptis' =
                    solve ~charge ?reduce_pending ~cnj' ~cmp_v ~cmp_w q.uni_v in
                  let p_eqs, p_ineqs, p_optis, p_suboptis =
                    if lp_dropped () > dropped_before &&
                       lost_by_filter_or_export ~branch:false p_eqs' p_ineqs' then
                      solve ~charge ~cnj' ~cmp_v ~cmp_w q.uni_v
                    else p_eqs', p_ineqs', p_optis', p_suboptis' in
                  (* Simplify downto preserved variables. *)
                  let region_scale = recover eqs in
                  let eqs = MonMap.filter
                      (fun m _ -> mon_all_in preserved m) eqs in
                  let ineqs = MonMap.filter
                      (fun m _ -> mon_all_in preserved m) ineqs in
                  let p_eqs = MonMap.filter
                      (fun m _ -> mon_all_in preserved m) p_eqs in
                  let p_ineqs = MonMap.filter
                      (fun m _ -> mon_all_in preserved m) p_ineqs in
                  Some (idx, region_scale, ((p_eqs, p_ineqs, p_optis, p_suboptis), (eqs, ineqs)))
                with
                | Terms.Contradiction _ -> None
                | Projection_limit Rows ->
                  let loc = List.fold_left (fun loc a -> loc_union loc (w_atom_loc a))
                      dummy_loc opti_subopti in
                  NumEnv.raise_case_split_limit loc)
             (NumEnv.case_split env "disjelim.choices" ~cmp_v ~intro_cho_ineq:true
                optis suboptis) in
           if regions = [] then None else Some (regions, optis, suboptis)
         with Terms.Contradiction _ -> None)
      brs) in
  let regions, input_optis, input_suboptis = split3 branches in
  let region_idxs, scales, region_pairs = split3 (List.concat regions) in
  let verif_polytopes, polytopes = List.split region_pairs in
  (* A shared comparison needs one spelling. Keep each branch's source
     comparisons together with the bindings of its own region. *)
  let shared = source_scale_first scales in
  let candidate ~equ w =
    match expandable_row ~equ w with
    | Some _ as row -> row
    | None -> Option.map (fun _ -> w) (source_scale_opt shared ~equ w) in
  let fits w = Option.is_some (candidate ~equ:false w) in
  let validate ~equation common_eqn common_ineqn (w1, w2 as o) =
    let ineq = diff ~cmp_v w1 w2 in
    let n_ineq = mult !/(-1) ineq in
    let verif is_n is_p eqs ineqs optis suboptis =
      if is_p && not excuse_case_by_common then true
      else
        let ineqn =
          (if is_n then n_ineq else ineq) ::
            (if is_p then common_ineqn else []) in
        try
          ignore (solve ~eqs ~ineqs ~optis ~suboptis ~eqn:common_eqn ~ineqn
                    ~cmp_v ~cmp_w q.uni_v);
          true
        with Terms.Contradiction _ -> false in
    let weak_left, holds_left =
      let pn, fn =
        List.fold_left2
          (fun (pn, fn) (p_eqs, p_ineqs, p_optis, p_suboptis) (eqs, ineqs) ->
             if
               not (verif false true p_eqs p_ineqs p_optis p_suboptis) ||
               verif false false eqs ineqs [] []
             then pn + 1, fn else pn, fn + 1)
          (0, 0) verif_polytopes polytopes in
      pn >= fn, fn = 0 in
    let weak_right, holds_right =
      let pn, fn =
        List.fold_left2
          (fun (pn, fn) (p_eqs, p_ineqs, p_optis, p_suboptis) (eqs, ineqs) ->
             if
               not (verif true true p_eqs p_ineqs p_optis p_suboptis) ||
               verif true false eqs ineqs [] []
             then pn + 1, fn else pn, fn + 1)
          (0, 0) verif_polytopes polytopes in
      pn >= fn, fn = 0 in
    (* Feasible arm orderings rank candidates. A standalone arm in the
       result must hold throughout every supplier region. *)
    let select order arm =
      let eqn, ineqn = if equation then [arm], [] else [], [arm] in
      let proves (eqs, ineqs) =
        implies_case ~cmp_v ~cmp_w q.uni_v eqs ineqs eqn ineqn [] [] in
      let under_order (eqs, ineqs) =
        try
          let eqs, ineqs, _, _ =
            solve ~eqs ~ineqs ~ineqn:[order] ~cmp_v ~cmp_w q.uni_v in
          proves (eqs, ineqs)
        with Terms.Contradiction _ -> false in
      let params = fvs_w order in
      let expandable_arm = candidate ~equ:equation arm in
      if List.for_all proves polytopes then
        map_opt expandable_arm (fun arm -> Right ([], arm))
      else if initstep && expandable_arm <> None && fits order &&
          VarSet.cardinal params = 1 &&
          VarSet.subset params param_bvs && VarSet.is_empty (VarSet.inter params target_vs) &&
          List.for_all under_order polytopes
      then map_opt expandable_arm (fun arm -> Right ([order], arm))
      (* Defer mixed-parameter guesses until the result interface settles. *)
      else if guess && List.exists (fun w ->
          VarSet.cardinal (VarSet.diff (fvs_w w) target_vs) > 1) [w1; w2]
      then None else Some (Left o) in
    if weak_left && weak_right then Some (Left o)
    else if holds_left then select ineq w1
    else if holds_right then select n_ineq w2
    else None in
  (* Restore non-redundancy needed for the convex hull algorithm. *)
  let faces, equations = split_map
      (fun (eqs, ineqs) ->
         let eq_classes = collect ~cmp_k:(compare_w ~cmp_v)
             (List.map (fun (m, rhs) -> rhs, m)
                (monmap_to_assoc eqs)) in
         let eq_sides = concat_map
             (fun (rhs, lvs) ->
                let ws =
                  rhs :: List.map
                    (fun m -> [m, !/1], !/0, dummy_loc) lvs in
                let pairs = triangle ws in
                map_some (fun (w1, w2) ->
                    let w = diff ~cmp_v w1 w2 in
                    match w with
                    | [], _, _ -> None
                    | (_, k) :: _, _, _ when k </ !/0 -> Some (mult !/(-1) w)
                    | _ -> Some w)
                  pairs)
             eq_classes in
         let ineqs = unsolve ineqs in
         let faces =
           ineqs @ eq_sides @ List.map (mult !/(-1)) eq_sides in
         let _, res, _ =
           NumPrune.keep_nonredund ~cmp_v ~cmp_w
             ~check:(NumPrune.strict_sat ~cmp_v ~cmp_w) MonMap.empty faces in
         res, wset_of_list eq_sides)
      polytopes in
  let common_faces =
    match faces with
    | hd :: tl when abductive_disjelim ->
      List.fold_left WSet.inter (wset_of_list hd) (List.map wset_of_list tl)
    | _ -> WSet.empty in
  let common_equations =
    match equations with
    | hd :: tl -> WSet.elements (List.fold_left WSet.inter hd tl)
    | _ -> [] in
  (* Even a single fresh result can satisfy an affine equation with an
     input that the suppliers present in different bases. *)
  let result_indices = VarSet.filter (fun v -> is_numeric_sort (var_sort v))
      (VarSet.diff target_vs param_bvs) in
  let common_equations = match polytopes with
    | (first, _) :: rest when VarSet.cardinal result_indices >= 2 ||
        (not (VarSet.is_empty result_indices) && not (VarSet.is_empty param_bvs) &&
         use_common_affine_fit env ~cmp_v first rest) ->
      let rows = List.map (norm_w ~cmp_v) (unsubst first) in
      let common = List.fold_left (fun rows (eqs, _) ->
          intersect_equations ~cmp_v rows eqs) rows rest in
      let known, _, _, _ = solve ~eqn:common_equations ~cmp_v ~cmp_w q.uni_v in
      common_equations @ List.filter (fun row ->
          not (zero_p (subst_w ~cmp_v known row))) common
    | _ -> common_equations in
  (* Drop unrepresentable equations before redundancy checks so they neither
     fail export nor cause representable inequalities to be pruned away.
     Try both orientations so a [min_int] constant is not lost to [-min_int]. *)
  let common_equations = map_some (candidate ~equ:true) common_equations in
  let ptopes =
    if abductive_disjelim
    then List.map2
        (fun ptope ptope_faces ->
           let ptope_specific = List.filter
               (fun w -> not (WSet.mem w common_faces)) ptope_faces in
           let specif_vs = List.fold_left
               (fun vs w -> VarSet.union vs (fvs_w w))
               VarSet.empty ptope_specific in
           let common_vs =
             VarSet.diff (vars_of_map fvs_w ptope_faces) specif_vs in
           specif_vs, common_vs, ptope)
        polytopes faces
    else List.map
        (fun ptope -> VarSet.empty, VarSet.empty, ptope) polytopes in
  (* Check whether a polytope face is also a face of the resulting convex hull:
     its outside does not contain any piece of any polytope. *)
  let check prefer face =
    let ineqn = [mult !/(-1) face] in
    let face_vs = fvs_w face in
    List.for_all
      (fun (specif_vs, common_vs, (eqs, ineqs)) ->
         (abductive_disjelim && prefer &&
          not (VarSet.is_empty (VarSet.diff face_vs specif_vs)) &&
          not (VarSet.is_empty (VarSet.diff face_vs common_vs))) ||
         try ignore
               (solve ~strict:true ~eqs ~ineqs ~ineqn ~cmp_v ~cmp_w q.uni_v);
           false
         with Terms.Contradiction _ -> true)
      ptopes in
  let selected =
    List.map (List.partition (check true)) faces in
  let ridges : (w * w) list = concat_map
      (fun (sel, ptope) ->
         concat_map (fun p -> List.map (fun s -> s, p) sel) ptope)
      selected in
  let angle i j = float_of_int (i + 1) /. float_of_int (j + 1) in
  let cands = List.map
      (fun (s, p) ->
         let pre_size = w_size s + w_size p in
         let l = Array.init
             (knobs.disjelim_rotations + 1) (fun i ->
                 if i <= 1 then [||]
                 else Array.init (i - 1) (fun j ->
                     angle (j + 1) i,
                     (pre_size,
                      sum_w ~cmp_v (mult !/(j + 1) s) (mult !/i p)))) in
         let r = Array.init
             (knobs.disjelim_rotations + 1) (fun i ->
                 if i <= 1 then [||]
                 else Array.init (i - 1) (fun j ->
                     angle i (j + 1),
                     (pre_size,
                      sum_w ~cmp_v (mult !/i s) (mult !/(j + 1) p)))) in
         (1., (pre_size, sum_w ~cmp_v s p)) ::
           Array.to_list (Array.concat (Array.to_list l)) @
           Array.to_list (Array.concat (Array.to_list r)))
      ridges in
  let cands = List.map (fun angles ->
      List.map snd
        (* Select the smallest value -- less [s], more [p] in [cands] *)
        (List.sort (fun (a, _) (b, _) -> compare a b) angles)) cands in
  let result = concat_map fst selected in
  let check_res (pre_size, face) = check (w_size face < pre_size) face in
  let result = map_some
      (fun cands ->
         try Some (snd (List.find check_res cands))
         with Not_found -> None) cands
               @ result in
  let sort_w (vars, cst, loc) =
    let vars = map_reduce ~cmp_k:(cmp_mon cmp_v) (+/) (!/0) vars in
    let vars =
      List.filter (fun (_, k) -> k <>/ !/0) vars in
    vars, cst, loc in
  let result = List.map sort_w result in
  let rec idemp ineqn = function
    | e1 :: (e2 :: _ as tl) when equal_w ~cmp_v e1 e2 -> idemp ineqn tl
    | e :: tl when List.exists (fun w -> zero_p (sum_w ~cmp_v e w)) tl ->
      (* Two inequalities forming an equation. *)
      idemp ineqn
        (List.filter (fun w -> not (zero_p (sum_w ~cmp_v e w))) tl)
    | e :: tl -> idemp (e :: ineqn) tl
    | [] -> ineqn in
  (* Rather than using convex hull, we get the common equations directly.
     Keep [result] unfiltered for exact rational transitive closure below, and
     filter [ineqn] before redundancy checks so an unrepresentable face cannot
     prune a representable one. *)
  let ineqn = List.filter fits (idemp [] (List.sort nonq_cmp_w result)) in
  let check_redund face ptope =
    let eqs, ineqs, _, _ =
      solve ~eqn:common_equations ~ineqn:ptope ~cmp_v ~cmp_w q.uni_v in
    let ineqn = [mult !/(-1) face] in
    try ignore
          (solve ~strict:true ~eqs ~ineqs ~ineqn ~cmp_v ~cmp_w q.uni_v);
      false
    with Terms.Contradiction _ -> true in
  let rec nonredundant p1 = function
    | face :: p2 ->
      if check_redund face (p1 @ p2) then nonredundant p1 p2
      else nonredundant (face :: p1) p2
    | [] -> p1 in
  let ineqn = nonredundant [] ineqn in
  let ineqn = List.fold_left (fun known cap ->
      if fits cap && check false cap && not (check_redund cap known)
      then nonredundant [] (cap :: known) else known) ineqn
      (aggregate_result_caps env ~cmp_v ~uni_v:q.uni_v ~result_indices ~param_bvs polytopes ineqn) in
  (* Generating opti atoms. *)
  let brs_eqn = List.map
      (fun (_, _, (eqs, _)) ->
         let eqn = eqn_of_eqs eqs in
         eqn @ List.map (mult !/(-1)) eqn)
      ptopes in
  let (module OptS : SideTable) = choose_side_table
      (List.for_all (List.for_all row_vars_fit_sides) brs_eqn &&
       List.for_all row_vars_fit_sides result) in
  let brs_eqs = List.map (OptS.build ~cmp_v) brs_eqn in
  (* Transitive closure of resulting equations and inequalities. *)
  let result = OptS.build ~cmp_v result in
  let result = OptS.fold
      (fun w_key (cst, loc) cnj -> (w_key, cst, loc) :: cnj) result [] in
  let opt_cands = map_some
      (fun (w_key, w_cst, _ as w) ->
         let inds = mapi_some
             (fun i eqs ->
                match OptS.find_opt eqs w_key with
                | Some (e_cst, _) when e_cst =/ w_cst -> Some i
                | _ -> None)
             brs_eqs in
         if inds = [] then None
         else Some (w, ints_of_list inds))
      result in
  let allbrs =
    ints_of_list (List.mapi (fun i _ -> i) brs_eqs) in
  let optis = map_some
      (fun ((w1, inds1), (w2, inds2)) ->
         if Ints.is_empty (Ints.diff allbrs (Ints.union inds1 inds2))
         then Some (w1, w2) else None)
      (triangle opt_cands) in
  let optis = List.map
      (fun (dsj1, dsj2) ->
         OptS.unsplit ~cmp_v dsj1,
         OptS.unsplit ~cmp_v dsj2)
      optis in
  let optis =
    map_some (fun (_, ovs, _, w1, w2) ->
        if primary_only_target &&
           VarSet.is_empty (VarSet.inter ovs target_vs)
        then None
        else Some (w1, w2))
      (map_some direct_opti optis) in
  let optis, opt_eqn =
    partition_map_some
      (validate ~equation:true common_equations ineqn) optis in
  let eq_guards, more_eqn = List.split opt_eqn in
  let optis =
    List.filter can_expand_pair
      (List.map snd
         (List.sort (fun (x, _) (y, _) -> Big_int.compare_big_int y x)
            (List.map
               (fun (w1, w2 as c) ->
                  Big_int.add_big_int (w_complexity2 bvs w1) (w_complexity2 bvs w2), c)
               optis))) in
  let optis = list_take knobs.max_opti_postcond optis in
  (* Generating subopti atoms. *)
  (* Faces chain when their sides match literally: [2 n + 2 <= i] continues
     [r <= 2 n + 1] to [r <= i - 1], and [n + 1 <= (1/2) i] does not. The
     variable order decides which of the two a row is, and a contract's names
     decide the order of its variables. So chain a row over a contract's
     variables also with its denominators cleared. A row over a helper's own
     has only the scale that inference gives it. *)
  let contract_vs = VarSet.diff param_bvs bvs in
  let on_contract w = not (VarSet.disjoint (fvs_w w) contract_vs) in
  let spellings w =
    let cleared = if on_contract w then norm_by_gcd (norm_by_lcd w) else w in
    if equal_w ~cmp_v w cleared then [w] else [w; cleared] in
  let chained = List.map (concat_map spellings) faces in
  let respelled = not (List.for_all2 (fun face rows ->
      List.compare_lengths face rows = 0) faces chained) in
  (* Chaining at two scales writes one half-space as several rows, and the
     suppliers are compared row by row. So keep one row of each, with a
     leading coefficient of one or minus one. *)
  let close_at_one_scale rows =
    let (module S : SideTable) =
      choose_side_table (List.for_all row_vars_fit_sides rows) in
    S.fold (fun key (cst, lc) closed ->
        (match S.unsplit ~cmp_v (key, cst, lc) with
         | (_, k) :: _, _, _ as w -> mult (!/1 // abs_num k) w
         | w -> w) :: closed) (S.build ~cmp_v rows) [] in
  let sub_rows =
    if respelled then List.map close_at_one_scale chained else faces in
  let (module SubS : SideTable) = choose_side_table
      (List.for_all (List.for_all row_vars_fit_sides) sub_rows) in
  let ptopes_ineqs = List.map
      (if respelled then SubS.of_closed ~cmp_v else SubS.build ~cmp_v) sub_rows in
  let add_subopti_cand c suboptis =
    match c with
    | Left (([], _, _), _, _) -> suboptis
    | Left (([_], _, _), _, _)
      when initstep || knobs.subopti_of_cst = `No_sides -> suboptis
    | Left (([_, s], _, _), _, _)
      when knobs.subopti_of_cst = `Left_side && s >=/ !/0 -> suboptis
    | Left (w, _, _) ->
      if List.exists
          (function
            | Left (w2, _, _) ->
              NumPrune.atomic_impl ~cmp_v (Leq_w w2) (Leq_w w)
            | _ -> false) suboptis
      then suboptis
      else
        c :: List.filter
          (function
            | Left (w2, _, _) ->
              not (NumPrune.atomic_impl ~cmp_v (Leq_w w) (Leq_w w2))
            | Right (w2, w3, _, _, _) ->
              not (NumPrune.atomic_impl ~cmp_v (Leq_w w) (Subopti_w (w2, w3))))
          suboptis
    | Right (([_], _, _), _, _, _, _)
      when initstep || knobs.subopti_of_cst = `No_sides -> suboptis
    | Right (_, ([_], _, _), _, _, _)
      when initstep || knobs.subopti_of_cst = `No_sides -> suboptis
    | Right (([_, s], _, _), _, _, _, _)
      when knobs.subopti_of_cst = `Left_side && s >=/ !/0 -> suboptis
    | Right (_, ([_, s], _, _), _, _, _)
      when knobs.subopti_of_cst = `Left_side && s >=/ !/0 -> suboptis
    | Right (w1, w2, _, _, _) ->
      if List.exists
          (function
            | Left (w3, _, _) ->
              NumPrune.atomic_impl ~cmp_v (Leq_w w3) (Subopti_w (w1, w2))
            | Right (w3, w4, _, _, _) ->
              NumPrune.atomic_impl ~cmp_v (Subopti_w (w3, w4)) (Subopti_w (w1, w2)))
          suboptis
      then suboptis
      else
        c :: List.filter
          (function
            | Left _ -> true
            | Right (w3, w4, _, _, _) ->
              not (NumPrune.atomic_impl ~cmp_v (Subopti_w (w1, w2))
                     (Subopti_w (w3, w4))))
          suboptis in
  let suboptis =
    if ptopes_ineqs = [] then []
    else SubS.fold
        (fun w_key (cst, lc) suboptis ->
           add_subopti_cand
             (Left (SubS.unsplit ~cmp_v (w_key, cst, lc),
                    w_key, lc))
             suboptis)
        (List.hd ptopes_ineqs) [] in
  let suboptis =
    if ptopes_ineqs = [] then []
    else
      List.fold_left
        (fun suboptis ptope ->
           List.fold_left (fun suboptis ->
               function
               | Left (_, w_c, _ as w, w_key, lc) as cand ->
                 if ptope_mem (module SubS) ptope w_key w_c then cand :: suboptis
                 else SubS.fold
                     (fun w2_key (cst2, lc2) suboptis ->
                        let w2 =
                          SubS.unsplit ~cmp_v (w2_key, cst2, lc2) in
                        match direct_opti (w, w2) with
                        | Some (_, ovs, _, _, _)
                          when not (primary_only_target &&
                                    VarSet.is_empty
                                      (VarSet.inter ovs target_vs)) ->
                          (* Pick the weaker inequality. *)
                          (match diff ~cmp_v w w2 with
                           | [], cst, _ when cst <=/ !/0 ->
                             add_subopti_cand (Left (w, w_key, lc2)) suboptis
                           | [], _, _ ->
                             add_subopti_cand (Left (w2, w2_key, lc)) suboptis
                           | _ ->
                             add_subopti_cand
                               (Right (w, w2, w_key, w2_key,
                                       loc_union lc lc2))
                               suboptis)
                        | _ -> suboptis) ptope suboptis
               | Right ((_, w1_c, _ as w1),
                        (_, w2_c, _ as w2), w1_key, w2_key, lc) as cand ->
                 let aux w w_key w' w'_key
                     w3_key (cst3, lc3) suboptis =
                   let w3 =
                     SubS.unsplit ~cmp_v (w3_key, cst3, lc3) in
                   match direct_opti (w, w3) with
                   | Some (_, ovs, _, _, _)
                     when not (primary_only_target &&
                               VarSet.is_empty (VarSet.inter ovs target_vs)) ->
                     (* Pick the weaker inequality. *)
                     (match diff ~cmp_v w w3 with
                      | [], cst, _ when cst <=/ !/0 ->
                        add_subopti_cand
                          (Right (w, w', w_key, w'_key, lc3)) suboptis
                      | [], _, _ ->
                        add_subopti_cand
                          (Right (w3, w', w3_key, w'_key, lc)) suboptis
                      | _ -> suboptis)
                   | _ -> suboptis in
                 if ptope_mem (module SubS) ptope w1_key w1_c ||
                    ptope_mem (module SubS) ptope w2_key w2_c
                 then cand :: suboptis
                 else SubS.fold (aux w1 w1_key w2 w2_key) ptope
                     (SubS.fold (aux w2 w2_key w1 w1_key) ptope
                        suboptis))
             [] suboptis)
        suboptis (List.tl ptopes_ineqs) in
  let suboptis = map_some
      (function
        | Left _ -> None
        | Right (w1, w2, _, _, _) -> Some (w1, w2))
      suboptis in
  (* A pair bounds a result only when the result has the same coefficient in
     both arms, so scale the arms to a coefficient of one. *)
  let unit_result (w1, w2 as pair) =
    let shared = match direct_opti pair with
      | Some (_, vs, _, _, _) -> VarSet.inter vs target_vs
      | None -> VarSet.empty in
    match VarSet.min_elt_opt shared with
    | None -> pair
    | Some v ->
      let scale (vars, _, _ as w) =
        mult (!/1 // abs_num (List.assoc (Coord.of_var v) vars)) w in
      scale w1, scale w2 in
  let suboptis =
    if respelled then List.map unit_result suboptis else suboptis in
  let suboptis, opt_ineqn =
    partition_map_some
      (validate ~equation:false common_equations ineqn) suboptis in
  let ineq_guards, more_ineqn = List.split opt_ineqn in
  let suboptis =
    List.filter can_expand_pair
      (List.map snd
         (List.sort (fun (x, _) (y, _) -> Big_int.compare_big_int y x)
            (List.map
               (fun (w1, w2 as c) ->
                  Big_int.add_big_int (w_complexity2 bvs w1) (w_complexity2 bvs w2), c)
               suboptis))) in
  (* While choosing the package parameters, prefer a bound with the same
     arm that captures fewer indices. Later passes can use both bounds. *)
  let with_params pairs = List.map (fun pair ->
      pair, VarSet.diff (fvs_2w pair) target_vs) pairs in
  let deferred known (left, right) params =
    List.exists (fun ((a, b), other) ->
        VarSet.subset other params && not (VarSet.equal other params) &&
        (equal_w ~cmp_v a left || equal_w ~cmp_v b left ||
         equal_w ~cmp_v a right || equal_w ~cmp_v b right)) known in
  let suboptis = if not guess then suboptis else
    let known = with_params suboptis in
    map_some (fun (pair, params) ->
        if deferred known pair params then None else Some pair) known in
  (* A contract's variables and their copies in an opened package give the
     same bound many spellings. Do not let the implied ones use up the
     limit. *)
  let over_contract (w1, w2) = on_contract w1 || on_contract w2 in
  let limit = knobs.max_subopti_postcond in
  let suboptis =
    if limit > 0 && List.length suboptis > limit &&
       List.exists over_contract suboptis then
      let eqs, ineqs, _, _ =
        solve ~eqn:common_equations ~ineqn ~cmp_v ~cmp_w q.uni_v in
      let rec strongest kept = function
        | pair :: rest ->
          let implied = over_contract pair && List.exists (fun known ->
              implies ~cmp_v ~cmp_w q.uni_v eqs ineqs [] [known]
                [] [] [] [pair]) (kept @ rest) in
          strongest (if implied then kept else pair :: kept) rest
        | [] -> List.rev kept in
      strongest [] suboptis
    else suboptis in
  let suboptis = list_take limit suboptis in
  (* A supplier may already state an extremum that the face search missed.
     Only keep public bounds on the result that hold in every region. *)
  let summary = lazy (
    try Some (solve ~eqn:(more_eqn @ common_equations)
          ~ineqn:(more_ineqn @ ineqn) ~optis ~suboptis ~cmp_v ~cmp_w q.uni_v)
    with Terms.Contradiction _ -> None) in
  let supplement ?(skip = (fun _ _ -> false)) limit make_atom existing sources =
    let rec select room seen = function
      | [] -> []
      | _ when room <= 0 -> []
      | pair :: rest ->
        if not (can_expand_pair pair) then select room seen rest else
        let vs = fvs_2w pair in
        let atom = make_atom pair in
        if not (VarSet.subset vs preserved) || VarSet.is_empty (VarSet.inter vs target_vs)
           || List.exists (eq_atom atom) seen || skip pair vs then select room seen rest else
        let eqn, ineqn, opt, sub = split_flatten ~cmp_v [atom] in
        let holds (eqs, ineqs) =
          implies_case ~cmp_v ~cmp_w q.uni_v eqs ineqs eqn ineqn opt sub in
        let redundant () =
          match Lazy.force summary with
          | None -> true
          | Some (eqs, ineqs, opts, subs) ->
            implies ~cmp_v ~cmp_w q.uni_v eqs ineqs opts subs eqn ineqn opt sub in
        let seen = atom :: seen in
        if List.for_all holds polytopes && not (redundant ())
        then pair :: select (room - 1) seen rest
        else select room seen rest in
    existing @ select (limit - List.length existing) (List.map make_atom existing)
      (List.concat sources) in
  (* The previous result may contain a constant arm introduced by a use.
     Transfer only its orientation and threshold. Bind every variable in
     a proposed disjunction at the definition and replay all suppliers. *)
  let thresholds = concat_map (function
    | Subopti_w (left, right) | Opti_w (left, right) ->
      map_some (function
        | [_, k], c, _ -> Some (sign_num k, c // abs_num k)
        | _ -> None) [left; right]
    | _ -> []) (flatten_formula ~cmp_v previous) in
  let compare_threshold (sign1, c1) (sign2, c2) =
    if sign1 = sign2 then compare_num c1 c2 else compare sign1 sign2 in
  let thresholds = unique_sorted ~cmp:compare_threshold thresholds in
  let candidates =
    if thresholds = [] || List.length suboptis >= knobs.max_subopti_postcond then []
    else
      let affine_faces = WSet.elements (wset_of_list (List.concat faces)) in
      concat_map (fun (vars, _, lc as face) -> match vars with
        | [] | [_] -> []
        | _ -> concat_map (function
            | V [v], k when VarSet.mem v target_vs ->
              map_some (fun (sign, c) ->
                if sign_num k = sign then Some (([Coord.of_var v, k], abs_num k */ c, lc), face)
                else None) thresholds
            | _ -> []) vars) affine_faces in
  (* A bound deferred by the face search can also occur verbatim in a
     constructor. Use the same interface preference before filling a slot. *)
  let known = if guess then with_params suboptis else [] in
  let skip pair vs = guess && deferred known pair (VarSet.diff vs target_vs) in
  let optis = supplement knobs.max_opti_postcond expand_opti optis input_optis
  and suboptis = supplement ~skip knobs.max_subopti_postcond expand_subopti suboptis
      (input_suboptis @ [candidates]) in
  let publish = expand_atom ~recover:shared in
  let project recover poly =
    let eqn, ineqn = un_ans poly in
    let atom ~strict equ w =
      let r = if strict then source_scale_strict recover else recover in
      Option.map (expand_atom_row equ) (export_row r ~equ w) in
    map_some (atom ~strict:true true) eqn @ map_some (atom ~strict:false false) ineqn in
  List.map (publish false) (List.concat (eq_guards @ ineq_guards)),
  List.map expand_opti optis @
    List.map expand_subopti suboptis @
    List.map (publish true) (more_eqn @ common_equations) @
    List.map (publish false) (more_ineqn @ ineqn),
  List.combine region_idxs
    (List.map2 project scales polytopes)

let cleanup ~preserve cnj =
  List.filter
    (fun c ->
       VarSet.exists (fun p -> VarSet.mem p preserve) (fvs_atom c))
    cnj

let disjelim_indexed env q ?(previous = []) ~target_vs ~preserve ~bvs ~param_bvs
    ~guess ~initstep brs =
  match brs with
  | [] -> assert false
  | [br] ->
    let abd_cnj, cnj, dsj_brs =
      disjelim_aux env q ~previous ~target_vs ~preserve ~bvs ~param_bvs
        ~guess ~initstep [br; br] in
    let dsj_brs = List.map (fun (_, f) -> 0, f) dsj_brs in
    [], abd_cnj, cleanup ~preserve cnj, dsj_brs
  | _ ->
    let abd_cnj, cnj, dsj_brs =
      disjelim_aux env q ~previous ~target_vs ~preserve ~bvs ~param_bvs
        ~guess ~initstep brs in
    [], abd_cnj, cleanup ~preserve cnj, dsj_brs
