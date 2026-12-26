(** Multi-branch numeric abduction, branch validation, caller-bound recovery,
    and discarded-case verification for the native numeric sort
    ({!NumSort}, #349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Aux
open Defs
open Num
open NumDefs
open NumLogic
open NumCands

let verif_all_brs = false
let max_guard_cases = 512
let max_validate_cache = 16_384
let validate_cache_warmup = 1024

module ValidateKey = struct
  type t = {
    hash : int;
    eqs : w_subst;
    ineqs : ineqs;
    optis : optis;
    suboptis : suboptis;
    eqn : w list;
    ineqn : w list;
  }

  let hash_num = function
    | Num.Int i -> Hashtbl.hash i
    | n ->
      if Num.is_integer_num n then
        match Num.int_of_num n with
        | i -> Hashtbl.hash i
        | exception Failure _ ->
          Hashtbl.hash (Big_int.string_of_big_int (Num.big_int_of_num n))
      else
        let r = Ratio.normalize_ratio (Num.ratio_of_num n) in
        Hashtbl.hash (Ratio.string_of_ratio r)

  let mix h x = (h * 65599) + x

  let hash_comb h comb =
    List.fold_left (fun acc (m, n) ->
        mix (mix acc (Hashtbl.hash m)) (hash_num n)) h comb

  let hash_w h (comb, c, lc) =
    mix (mix (hash_comb h comb) (hash_num c)) (Hashtbl.hash lc)

  let hash_2w h (w1, w2) = hash_w (hash_w h w1) w2

  let hash_w_list h ws = List.fold_left hash_w h ws
  let hash_2w_list h ps = List.fold_left hash_2w h ps

  let hash_affine h af =
    CombMap.fold (fun comb (c, lc) acc ->
        mix (mix (hash_comb acc comb) (hash_num c)) (Hashtbl.hash lc)) af h

  let hash_ineqs ineqs =
    MonMap.fold (fun m (l, r) acc ->
        hash_affine (hash_affine (mix acc (Hashtbl.hash m)) l) r) ineqs 17

  let hash_eqs ineqs_h eqs =
    MonMap.fold (fun m w acc -> hash_w (mix acc (Hashtbl.hash m)) w) eqs ineqs_h

  let hash_eq_ineqs eqs ineqs = hash_eqs (hash_ineqs ineqs) eqs

  let hash_eqn_ineqn eqn ineqn = hash_w_list (hash_w_list 19 eqn) ineqn

  let make ~ei_hash ~eqn_hash (eqs, ineqs, optis, suboptis) eqn ineqn =
    let state_h = mix (mix ei_hash (hash_2w_list 1 optis)) (hash_2w_list 1 suboptis) in
    { hash = mix state_h eqn_hash; eqs; ineqs; optis; suboptis; eqn; ineqn }

  let hash k = k.hash

  let rec equal_list eq l1 l2 =
    l1 == l2 ||
    match l1, l2 with
    | [], [] -> true
    | x1 :: t1, x2 :: t2 -> eq x1 x2 && equal_list eq t1 t2
    | _ -> false

  let equal_comb c1 c2 =
    equal_list (fun (m1, n1) (m2, n2) -> m1 = m2 && Num.eq_num n1 n2) c1 c2

  let equal_w ((c1, k1, lc1) as w1) ((c2, k2, lc2) as w2) =
    w1 == w2 || (Num.eq_num k1 k2 && lc1 = lc2 && equal_comb c1 c2)

  let equal_2w ((a1, b1) as p1) ((a2, b2) as p2) =
    p1 == p2 || (equal_w a1 a2 && equal_w b1 b2)

  let equal_w_list l1 l2 = equal_list equal_w l1 l2
  let equal_2w_list l1 l2 = equal_list equal_2w l1 l2

  let equal_affine a1 a2 =
    a1 == a2 ||
    CombMap.equal (fun (c1, lc1) (c2, lc2) -> Num.eq_num c1 c2 && lc1 = lc2) a1 a2

  let equal k1 k2 =
    k1.hash = k2.hash &&
    equal_w_list k1.eqn k2.eqn &&
    equal_w_list k1.ineqn k2.ineqn &&
    equal_2w_list k1.optis k2.optis &&
    equal_2w_list k1.suboptis k2.suboptis &&
    (k1.eqs == k2.eqs || MonMap.equal equal_w k1.eqs k2.eqs) &&
    (k1.ineqs == k2.ineqs ||
     MonMap.equal (fun (l1, r1) (l2, r2) -> equal_affine l1 l2 && equal_affine r1 r2)
       k1.ineqs k2.ineqs)
end

module ValidateTbl = Hashtbl.Make (ValidateKey)

type validate_cached =
  | Valid_ok of state * int Lazy.t * int
  | Valid_contr of exn * int

let dummy_hash = Lazy.from_val 0

let fvs_br_prem (_, _, (d_eqn, d_ineqn), _) =
  vars_of_map (vars_of_map fvs_w) [d_eqn; d_ineqn]

let recover_caller_bound (ctx : NumEnv.ctx) q ~cmp_v ~cmp_w ~bvs ~upward_of
    ~validate ~calls checks (eqs, ineqs, optis, suboptis as answer) =
  let env = ctx.env in
  let sources = concat_map (fun (prem, _) ->
    let peq, bounds, _, pairs = split_flatten ~cmp_v prem in
    if pairs = [] then [] else
    try
      let sb, _, _, _ = solve ~charge:(NumEnv.search_row_charge env "abd_branches.recover_caller")
          ~eqs ~eqn:peq ~cmp_v ~cmp_w q.uni_v in
      let pairs = List.map (subst_2w ~cmp_v sb) pairs in
      [sb, bounds, pairs]
    with Terms.Contradiction _ -> []) checks in
  let branch state prem =
    let e, i, o, s = state in
    try
      let e, i, o, s = solve ~charge:(NumEnv.search_row_charge env "abd_branches.recover_caller")
          ~eqs:e ~ineqs:i ~optis:o ~suboptis:s ~cnj:prem
          ~cmp_v ~cmp_w q.uni_v in
      let entails =
        NumEnv.search_implies env "recover_caller_bound.branch_implies"
          ~cmp_v ~cmp_w q.uni_v e i o s in
      if entails [] [([], !/1, dummy_loc)] [] [] then None else Some entails
    with Terms.Contradiction _ -> None in
  let proves_all state =
    let proves (prem, concl) = match branch state prem with
      | None -> (match branch answer prem with None -> true | Some _ -> false)
      | Some entails ->
        let ce, ci, co, cs = split_flatten ~cmp_v concl in
        entails ce ci co cs in
    match branch state [] with
    | None -> false
    | Some _ -> List.for_all proves checks in
  let eqs_components = lazy (eq_components eqs) in
  let checked remaining bounds pairs =
    let candidate, new_eqn, new_ineqn, _, _ =
      solve_scoped ~use_quants:(Fail_viol bvs)
        ~charge:(NumEnv.search_row_charge env "abd_branches.recover_caller")
        ~eqs ~ineqs ~optis
        ~suboptis:(pairs @ remaining) ~ineqn:bounds ~cmp_v ~cmp_w q.uni_v in
    let added = VarSet.union (vars_of_map fvs_w (new_eqn @ new_ineqn @ bounds))
        (vars_of_map fvs_2w pairs) in
    if crosses_xparams ~cmp_v:q.cmp_v ~bvs (VarSet.inter added bvs)
       || not (proves_all candidate) then None
    else
      let validate_vs =
        if VarSet.is_empty added then added
        else close_vs_with_components (Lazy.force eqs_components) added in
      (validate validate_vs candidate; Some candidate) in
  let translations = lazy (concat_map (fun (uses, prem) ->
      let peq, _, _, _ = split_flatten ~cmp_v prem in
      try
        let sb, _, _, _ = solve ~charge:(NumEnv.search_row_charge env "abd_branches.recover_caller")
            ~eqs ~eqn:peq ~cmp_v ~cmp_w q.uni_v in
        List.map (fun (_, rn) -> rn, sb) uses
      with Terms.Contradiction _ -> []) (Lazy.force calls)) in
  let drift_guards (a, b as pair) =
    map_some (fun (rn, sb) ->
        let inputs = varmap_domain rn in
        if not (VarSet.subset (fvs_2w pair) inputs) then None else
        let change w = diff ~cmp_v (subst_w ~cmp_v sb (rename_w ~cmp_v rn w))
            (subst_w ~cmp_v sb w) in
        let da = change a and db = change b in
        let fixed w = not (zero_p w) && VarSet.subset (fvs_w w) inputs &&
          zero_p (change w) in
        if zero_p da && fixed db then Some (a, db)
        else if zero_p db && fixed da then Some (b, da)
        else None) (Lazy.force translations) in
  let project needed remaining shared sb supplier_bounds covers =
    let inputs = vars_of_map fvs_2w covers in
    let pivots = VarSet.diff shared inputs in
    if VarSet.is_empty inputs || VarSet.is_empty pivots ||
       not (Lazy.force needed) then None else
    let pairs = List.fold_left (fun pairs p ->
        if List.exists (equal_2w ~cmp_v p) pairs then pairs else p :: pairs)
        covers (concat_map drift_guards covers) in
    let scoped = no_scope_viol_atom ~cmp_v:q.cmp_v ~upward_of ~bvs in
    if not (List.for_all (fun p -> scoped (Subopti_w p)) pairs) then None else
    let lower = List.map (subst_w ~cmp_v sb) supplier_bounds in
    let bounds = concat_map (fun w ->
        let w = subst_w ~cmp_v sb w in
        if VarSet.is_empty (VarSet.inter pivots (fvs_w w)) then [] else
        map_some (fun endpoint ->
            let d = diff ~cmp_v w endpoint in
            let vs = fvs_w d in
            if not (VarSet.is_empty vs) && VarSet.subset vs inputs && scoped (Leq_w d)
            then Some d else None) lower) (unsolve ineqs) in
    let bounds = WSet.elements (wset_of_list bounds) in
    let old_deadcode = ctx.flags.deadcode in
    try
      let eqs, ineqs, opts, subs =
        solve ~charge:(NumEnv.search_row_charge env "abd_branches.recover_caller")
          ~ineqn:bounds ~suboptis:pairs ~cmp_v ~cmp_w q.uni_v in
      let forced w =
        NumEnv.search_implies env "recover_caller_bound.arm_implies"
          ~cmp_v ~cmp_w q.uni_v eqs ineqs opts subs [] [w] [] [] in
      let linear, disj = List.fold_right (fun (a, b as p) (ws, ps) ->
          if forced a then a :: ws, ps else if forced b then b :: ws, ps
          else ws, p :: ps) pairs (bounds, []) in
      checked remaining (WSet.elements (wset_of_list linear)) disj
    with Terms.Contradiction _ -> ctx.flags.deadcode <- old_deadcode; None in
  let rec replace kept = function
    | [] -> None
    | goal :: rest ->
      let remaining = List.rev_append kept rest in
      let needed = lazy (not (proves_all (eqs, ineqs, optis, remaining))) in
      let try_source (sb, lower, sources) =
        match direct_opti (subst_2w ~cmp_v sb goal) with
        | None -> None
        | Some (_, shared, _, g1, g2) ->
          let force (miss, target, endpoint, other) =
            match diff ~cmp_v miss endpoint with
            | [], gap, _ when gap >/ !/0 && Lazy.force needed ->
              let bounds = [diff ~cmp_v target endpoint; diff ~cmp_v target other] in
              let vs = vars_of_map fvs_w bounds in
              if VarSet.is_empty vs || not (VarSet.is_empty (VarSet.inter shared vs))
                 || not (List.for_all (no_scope_viol ~cmp_v:q.cmp_v
                                         ~upward_of ~bvs) bounds)
              then None else
                let old_deadcode = ctx.flags.deadcode in
                (try checked remaining bounds [] with Terms.Contradiction _ ->
                   ctx.flags.deadcode <- old_deadcode; None)
            | _ -> None in
          let cover p = diff ~cmp_v g1 p, diff ~cmp_v g2 p in
          let project = project needed remaining shared sb lower in
          let single (p1, p2) =
            match find_map force [g1, g2, p1, p2; g1, g2, p2, p1;
                                  g2, g1, p1, p2; g2, g1, p2, p1] with
            | Some _ as candidate -> candidate
            | None -> project [cover p1; cover p2] in
          let joint (a, b) (c, d) =
            let aligned =
              if equal_w ~cmp_v a c then Some (a, b, d)
              else if equal_w ~cmp_v a d then Some (a, b, c)
              else if equal_w ~cmp_v b c then Some (b, a, d)
              else if equal_w ~cmp_v b d then Some (b, a, c)
              else None in
            match aligned with
            | Some (floor, left, right) when not (equal_w ~cmp_v left right) ->
              find_map (fun g -> project [cover floor;
                  diff ~cmp_v g left, diff ~cmp_v g right]) [g1; g2]
            | _ -> None in
          let rec siblings = function
            | [] -> None
            | p :: ps -> match find_map (joint p) ps with
              | Some _ as candidate -> candidate
              | None -> siblings ps in
          match find_map single sources with
          | Some _ as candidate -> candidate
          | None -> siblings sources in
      match find_map try_source sources with
      | Some candidate -> Some candidate
      | None -> replace (goal :: kept) rest in
  replace [] suboptis

let rec abd_branches (ctx : NumEnv.ctx) ~on_joint_stop ?(discard_dead = true)
    ~round_int ~kept_dead ~kept_dead_budget ~split fixed_for q ~bvs
    ?(rigid_params = VarSet.empty) ?(rigid_implied = fun _ -> false) ~xbvs
    ~orig_ren ~upward_of ~nonparam_vars ~discard ?caller_checks brs =
  let env = ctx.env in
  let knobs = env.knobs in
  let brs0 = brs and discard0 = discard in
  let want_split = !split in
  split := false;
  let calls = lazy (map_some (fun (_, uses, prem, _) ->
      if uses = [] then None else Some (uses, prem)) brs) in
  NumEnv.clear_abd_flags ctx;
  let rigid_only = VarSet.diff rigid_params bvs in
  let reuse_prem_state = not (VarSet.is_empty rigid_only) in
  let cmp_v = make_cmp q in
  let branch_scales = lazy (List.map (fun (_, _, prem, concl) ->
      source_scale_detail ~cmp_v (prem @ concl)) brs0) in
  let recover_with eqs ~equ w =
    source_scale_first
      (List.map (fun recover -> recover eqs) (Lazy.force branch_scales)) ~equ w in
  let cmp_w = order_rows cmp_v in
  let brs = List.map
      (fun (_, chi_pos, prem, concl) ->
         let d_eqn, d_ineqn, d_optis, d_suboptis =
           split_flatten ~cmp_v prem in
         let fixed = fixed_for prem in
         let d_eqn = if MonMap.is_empty fixed then d_eqn else
             let used = fvs_formula prem in
             unsubst (MonMap.filter (fun m _ -> mon_all_in used m) fixed) @ d_eqn in
         try
           (* The maps used for guard implication and the rows replayed
              in validation must include the same forced equations. *)
           let { state = (d_eqs, d_ineqs, d_optis, d_suboptis);
                 implicits = forced_eqn;
                 extremum_bounds = d_extremum_bounds; _ } =
             solve_get_eqn ~charge:(NumEnv.search_row_charge env "abd_branches.prepare")
               ~cmp_v ~cmp_w q.uni_v ~use_quants:Ignore_viol
               ~eqn:d_eqn ~ineqn:d_ineqn ~optis:d_optis ~suboptis:d_suboptis in
           let eqn, ineqn, optis, suboptis = split_flatten ~cmp_v concl in
           let concl = List.map (subst_w ~cmp_v d_eqs) eqn, ineqn, optis, suboptis in
           let contr_exc = ref None in
           let res = map_some
               (fun opti_subopti ->
                  let o_eqn, o_ineqn, _, _ = split_formula opti_subopti in
                  try
                    let d_eqs, d_ineqs, _, _ =
                      solve ~charge:(NumEnv.search_row_charge env "abd_branches.prepare")
                        ~cmp_v ~cmp_w q.uni_v
                        ~eqs:d_eqs ~ineqs:d_ineqs
                        ~eqn:o_eqn ~ineqn:o_ineqn in
                    let eqn = forced_eqn @ o_eqn @ d_eqn
                    and ineqn = d_extremum_bounds @ o_ineqn @ d_ineqn in
                    Some (chi_pos, d_suboptis,
                          d_eqs, d_ineqs, (eqn, ineqn), concl)
                  with Terms.Contradiction _ as e ->
                    if ctx.nodeadcode && !contr_exc = None
                    then contr_exc := Some e;
                    None)
               (choices ~cost:choice_arm_picks_cost
                  ~charge:(NumEnv.search_row_charge env "abd_branches.choices")
                  ~cmp_v ~intro_cho_ineq:true d_optis d_suboptis) in
           if ctx.nodeadcode && res = [] && !contr_exc <> None
           then (ctx.flags.deadcode <- true; raise (unsome !contr_exc))
           else res
         with Terms.Contradiction _ as e ->
           if ctx.nodeadcode then (ctx.flags.deadcode <- true; raise e)
           else [])
      brs in
  let guard_implies eqs ineqs eqn ineqn =
    (eqn = [] && ineqn = []) ||
    implies_case ~charge:(NumEnv.search_row_charge env "abd_branches.guard_implies")
      ~cmp_v ~cmp_w q.uni_v eqs ineqs eqn ineqn [] [] in
  (* One split can reach 512 cases at the default row limit. Bound the
     combined pass by the same number of ordered pairs, even when each
     implication projects zero rows. *)
  let guard_brs =
    if not discard_dead then []
    else
      let n = List.fold_left (fun n cases -> n + List.length cases) 0 brs in
      let pairs = max_guard_cases * (max_guard_cases - 1) in
      if n <= max_guard_cases then List.concat brs
      else
        let max_guards = (pairs - n) / (n - 1) in
        if max_guards <= 0 then []
        else
          (* Spend at most n checks removing guards whose linear goals
             follow from their own premises. They add nothing to any case
             implying those premises. Each remaining guard costs n-1 checks.
             If only unconditional goals fit, they can still rule out arms.
             Omitted guards stay in the ordinary validation set. *)
          let useful (_, _, eqs, ineqs, _, (eqn, ineqn, _, _)) =
            try not (guard_implies eqs ineqs eqn ineqn)
            with Projection_limit _ -> true in
          let fits gs = List.compare_length_with gs max_guards <= 0 in
          let guards = concat_map (List.filter useful) brs in
          if fits guards then guards
          else
            let guards = List.filter (fun (_, _, _, _, premise, _) ->
                premise = ([], [])) guards in
            if fits guards then guards else [] in
  (* Without a contract the search keeps its own failures: their budget flags
     and probes decide what the later retries and hole reports do. *)
  let tests_arms = ctx.nodeadcode && ctx.under_contract in
  let has_case ~charge (eqs, ineqs, optis, suboptis) =
    (optis = [] && suboptis = []) ||
    exists_linear_case ~charge ~cmp_v ~cmp_w q.uni_v (fun _ _ -> true)
      eqs ineqs (choice_arms ~cmp_v ~intro_cho_ineq:false optis suboptis) in
  (* [None] when the rows run out before the answer is known. *)
  let within_limit test =
    try Some (test ()) with Projection_limit _ | Coefficient_overflow _ -> None in
  let new_charge () = NumEnv.traced_row_charge env "abd_branches.answerable" in
  let consistent ~charge ?eqs ?ineqs (eqn, ineqn) = within_limit (fun () ->
      match solve ~charge ?eqs ?ineqs ~eqn ~ineqn ~cmp_v ~cmp_w q.uni_v with
      | _ -> true
      | exception Terms.Contradiction _ -> false) in
  let discarded = ref [] in
  let brs = concat_map
      (fun obrs ->
         let contr_exc = ref None and answerable = ref false in
         let gathered = ref [] in
         let res = map_some
             (fun ((chi_pos, prem_suboptis,
                    d_eqs, d_ineqs, (d_eqn, d_ineqn),
                    (c_eqn, c_ineqn, c_optis, c_suboptis)) as br) ->
               try
                 let (g_eqn, g_ineqn, g_optis, g_suboptis) =
                   List.fold_left
                     (fun (g_eqn, g_ineqn, g_optis, g_suboptis as g_acc)
                       ((_, _, _, _, (d2_eqn, d2_ineqn),
                         (c2_eqn, c2_ineqn, c2_optis, c2_suboptis)) as br2) ->
                       if br == br2 then g_acc
                       else if guard_implies d_eqs d_ineqs d2_eqn d2_ineqn
                       then
                         c2_eqn @ g_eqn, c2_ineqn @ g_ineqn,
                         c2_optis @ g_optis, c2_suboptis @ g_suboptis
                       else g_acc)
                     ([], [], [], []) guard_brs in
                 let eqs, ineqs =
                   if reuse_prem_state && g_eqn = [] && g_ineqn = [] then d_eqs, d_ineqs
                   else
                     let eqs, ineqs, _, _ =
                       if reuse_prem_state then
                         solve ~charge:(NumEnv.search_row_charge env "abd_branches.prepare")
                           ~eqs:d_eqs ~ineqs:d_ineqs ~eqn:g_eqn ~ineqn:g_ineqn
                           ~cmp_v ~cmp_w q.uni_v
                       else
                         solve ~charge:(NumEnv.search_row_charge env "abd_branches.prepare")
                           ~eqn:(g_eqn @ d_eqn) ~ineqn:(g_ineqn @ d_ineqn)
                           ~cmp_v ~cmp_w q.uni_v in
                     eqs, ineqs in
                 (* Every answer implies the conclusions gathered here wherever
                    this case holds. If they contradict the branch's own
                    conclusion, every answer makes the case unreachable. The
                    solve spends no guard budget, so the search that follows
                    has the same work left. *)
                 if tests_arms && not !answerable then (
                   gathered := (eqs, ineqs, g_optis, g_suboptis) :: !gathered;
                   answerable :=
                     consistent ~charge:(new_charge ()) ~eqs ~ineqs (c_eqn, c_ineqn)
                     <> Some false);
                 let sample = match env.fits.affine with
                   | Ordinary | Observe _ -> None
                   | Recover ->
                     try let point, _, _, _ =
                           solve ~charge:(NumEnv.search_row_charge env "abd_branches.prepare")
                             ~eqs ~eqn:c_eqn ~cmp_v ~cmp_w q.uni_v in
                       Some point
                     with Terms.Contradiction _ -> None in
                 Some ((chi_pos, prem_suboptis, (d_eqn, d_ineqn),
                        (c_eqn, c_ineqn, c_optis, c_suboptis)),
                       (d_eqs, d_ineqs), sample)
               with Terms.Contradiction _ as e ->
                 discarded := (chi_pos, d_eqs, d_ineqs,
                               (d_eqn, d_ineqn),
                               (c_eqn, c_ineqn, c_optis, c_suboptis))
                              :: !discarded;
                 if ctx.nodeadcode then contr_exc := Some e;
                 None)
             obrs in
         if res = [] && ctx.nodeadcode && knobs.force_nodeadcode && !contr_exc <> None
         then (ctx.flags.deadcode <- true; raise (unsome !contr_exc))
         else if res <> [] && tests_arms && not !answerable then (
           (* Validation refuses an answer that leaves a branch no reachable
              case, so no rotation can help (#1110). *)
           let _, _, _, (eqn, ineqn, _, _) = fst3 (List.hd res) in
           (* What follows only words the refusal. It shares one allowance of
              rows, and says less when that runs out. *)
           let charge = new_charge () in
           let only keep = List.filter keep eqn, List.filter keep ineqn in
           let in_case part (eqs, ineqs, _, _) = consistent ~charge ~eqs ~ineqs part in
           let clash part =
             List.for_all (fun case -> in_case part case = Some false) !gathered in
           (* Suggest -allow_dead_code where the arm is dead already: its
              [max] and [min] cases, which the solves above leave out, can
              all contradict what holds in it. Suggest it also where an answer
              can make the arm dead, by a restriction on a parameter. *)
           let dead_already =
             List.for_all (fun case ->
                 within_limit (fun () -> has_case ~charge case) = Some false) !gathered
           and assumable =
             (* Of the conclusion, leave out what mentions the parameters in
                [bvs], or what equations tie to them here. *)
             let eqs, _, _, _ = List.hd !gathered in
             let vs = close_vs_with_components (eq_components eqs) bvs in
             let rest = only (fun w -> VarSet.disjoint vs (fvs_w w)) in
             consistent ~charge (eqn, ineqn) = Some true &&
             List.exists (fun case -> in_case rest case = Some true) !gathered in
           if dead_already || assumable then ctx.flags.deadcode <- true;
           (* Blame one call where it suffices for the contradiction. *)
           let calls_of (_, _, loc) = guard_calls loc in
           let own w = calls_of w = [] in
           let part =
             if clash (only own) then only own else
               match List.filter (fun call ->
                   clash (only (fun w -> own w || calls_of w = [call])))
                   (guard_calls (eqineq_loc_union (eqn, ineqn))) with
               | [call] -> only (fun w -> calls_of w = [call])
               | _ -> eqn, ineqn in
           raise (Terms.Contradiction
                    (Num_sort, contradictory_arm_msg, None, eqineq_loc_union part)))
         else
           let brs_n = List.length res in
           let brs_r = ref brs_n in
           let brs_live = ref false in
           List.map (fun (br, (d_eqs, d_ineqs), sample) ->
               let (_, _, (d_eqn, d_ineqn), concl) = br in
               let br_prem_nonlin =
                 List.exists w_has_nonlinear d_eqn ||
                 List.exists w_has_nonlinear d_ineqn in
               let br_components = eq_components d_eqs in
               let br_vs =
                 VarSet.diff
                   (close_vs_with_components br_components (fvs_sep_w_formula concl))
                   rigid_only in
               br, (br_vs, br_components, fvs_br_prem br,
                    br_prem_nonlin, brs_r, brs_live, brs_n, (d_eqs, d_ineqs), br), sample) res)
      brs in
  let brs, validate_brs, samples = split3 brs in
  let samples = map_some (fun entry -> entry) samples in
  let require_case ~charge eqn ineqn state =
    if not (has_case ~charge state) then
      raise (Terms.Contradiction
               (Num_sort, "Incompatible numeric alternatives", None,
                eqineq_loc_union (eqn, ineqn))) in
  (* Per-branch premise/conclusion hashes, computed lazily on the first
     cache-enabled lookup so guarded calls do not hash rows they never cache. *)
  let validate_entries =
    List.map (fun ((_, _, _, _, _, _, _, (d_eqs, d_ineqs),
                    (_, _, (d_eqn, d_ineqn), (c_eqn, c_ineqn, _, _))) as entry) ->
        entry,
        lazy (if reuse_prem_state then ValidateKey.hash_eq_ineqs d_eqs d_ineqs
              else ValidateKey.hash_eqn_ineqn d_eqn d_ineqn),
        lazy (ValidateKey.hash_eqn_ineqn c_eqn c_ineqn))
      validate_brs in
  (* Per-[abd_branches] adaptive memo of exact [solve] calls inside [validate].
     Bypassed whenever an enclosing guard budget is active so [spend_work]
     receives the exact sequence of per-debit row charges. Disables itself if
     the first [validate_cache_warmup] misses achieve under 10% hits of total
     lookups (e.g. [binary_plus_harder], where candidate states are nearly all
     distinct) so high-miss workloads avoid hashing overhead. [require_case],
     [has_case], and branch-liveness updates stay outside the memo. *)
  let validate_cache : validate_cached ValidateTbl.t = ValidateTbl.create 64 in
  let cache_active = ref true in
  let cache_hits = ref 0 in
  let cache_misses = ref 0 in
  (* Parameterized by [ctx] so [JointAbd]'s diagnostic probes bind validation
     to their own scratch context (no guard-budget debit or deadcode leak into
     the outer search). *)
  let make_validate ~(ctx : NumEnv.ctx) ~check_alternatives added_vs
      (eqs, ineqs, optis, suboptis) =
    let venv = ctx.env in
    let guarded = venv.guard <> None in
    let cand_ineqs_hash = lazy (ValidateKey.hash_ineqs ineqs) in
    let cand_ei_hash = lazy (ValidateKey.hash_eqs (Lazy.force cand_ineqs_hash) eqs) in
    let record_miss () =
      incr cache_misses;
      if !cache_misses >= validate_cache_warmup &&
         !cache_hits * 10 < !cache_hits + !cache_misses then (
        cache_active := false;
        ValidateTbl.clear validate_cache) in
    (* [join] holds the equations [eqn] in solved form if [solve_joined] is to
       add the state's equations to them. *)
    let solve_validated ?(join = lazy None) kind ~ei_hash ~eqn_hash ~charge
        ~eqs ~ineqs ~optis ~suboptis ~eqn ~ineqn =
      let solve_query ~charge =
        match Lazy.force join with
        | Some solved ->
          solve_joined ~charge ~solved ~eqs ~ineqs ~optis ~suboptis
            ~ineqn ~cmp_v ~cmp_w q.uni_v
        | None ->
          solve ~charge ~eqs ~ineqs ~optis ~suboptis
            ~eqn ~ineqn ~cmp_v ~cmp_w q.uni_v in
      let notify_validate ~hit ~rows =
        match venv.on_validate with
        | None -> ()
        | Some observe ->
          let joined = not hit && Option.is_some (Lazy.force join) in
          observe { NumEnv.kind; hit; rows; guarded; joined; input = {
              state = eqs, ineqs, optis, suboptis; eqn; ineqn; cmp_v } } in
      if guarded || not !cache_active then
        match venv.on_validate with
        | None -> solve_query ~charge, dummy_hash
        | Some _ ->
          let rows = ref 0 in
          let counted_charge n = rows := !rows + n; charge n in
          (match solve_query ~charge:counted_charge with
           | st ->
             notify_validate ~hit:false ~rows:!rows;
             st, dummy_hash
           | exception exn ->
             notify_validate ~hit:false ~rows:!rows;
             raise exn)
      else
        let key =
          ValidateKey.make ~ei_hash:(Lazy.force ei_hash)
            ~eqn_hash:(Lazy.force eqn_hash)
            (eqs, ineqs, optis, suboptis) eqn ineqn in
        match ValidateTbl.find_opt validate_cache key with
        | Some (Valid_ok (st, out_h, rows)) ->
          incr cache_hits;
          if rows > 0 then charge rows;
          notify_validate ~hit:true ~rows;
          st, out_h
        | Some (Valid_contr (e, rows)) ->
          incr cache_hits;
          if rows > 0 then charge rows;
          notify_validate ~hit:true ~rows;
          raise e
        | None ->
          let rows = ref 0 in
          let counted_charge n = rows := !rows + n; charge n in
          match solve_query ~charge:counted_charge with
          | (st_eqs, st_ineqs, _, _) as st ->
            record_miss ();
            let out_h =
              if !cache_active then
                lazy (ValidateKey.hash_eq_ineqs st_eqs st_ineqs)
              else dummy_hash in
            if !cache_active && ValidateTbl.length validate_cache < max_validate_cache then
              ValidateTbl.add validate_cache key (Valid_ok (st, out_h, !rows));
            notify_validate ~hit:false ~rows:!rows;
            st, out_h
          | exception (Terms.Contradiction _ as e) ->
            record_miss ();
            if !cache_active && ValidateTbl.length validate_cache < max_validate_cache then
              ValidateTbl.add validate_cache key (Valid_contr (e, !rows));
            notify_validate ~hit:false ~rows:!rows;
            raise e
          | exception exn ->
            record_miss ();
            notify_validate ~hit:false ~rows:!rows;
            raise exn in
    let chi_sb = lazy (
      local_split ~cmp_v:q.cmp_v ~bvs ~xbvs
        (unsubst eqs) (unsolve ineqs) optis suboptis) in
    let cand_vs = lazy (
      fvs_sep_w_formula (unsubst eqs, unsolve ineqs, optis, suboptis)) in
    let eqs_has_nonlin = lazy (
      MonMap.exists (fun m rhs -> Coord.is_nonlin m || w_has_nonlinear rhs) eqs) in
    let non_eq_state = lazy (
      if MonMap.is_empty ineqs && optis = [] && suboptis = [] then
        VarSet.empty, false
      else
        let vs =
          MonMap.fold (fun m (wl, wr) acc ->
              let acc = VarSet.union (Coord.vars m) acc in
              let add_af af a =
                CombMap.fold (fun mons _ a ->
                    List.fold_left (fun a (m', _) ->
                        VarSet.union (Coord.vars m') a) a mons) af a in
              add_af wr (add_af wl acc))
            ineqs VarSet.empty in
        let vs = List.fold_left (fun acc p -> VarSet.union (fvs_2w p) acc) vs optis in
        let vs = List.fold_left (fun acc p -> VarSet.union (fvs_2w p) acc) vs suboptis in
        let hits_key = VarSet.exists (fun v -> MonMap.mem (Coord.of_var v) eqs) vs in
        vs, hits_key) in
    let prem_check_eqs br_prem_vs br_prem_nonlin =
      let full_check () =
        if VarSet.exists (fun v -> VarSet.mem v br_prem_vs) (Lazy.force cand_vs)
        then Some eqs else None in
      if br_prem_nonlin || Lazy.force eqs_has_nonlin then full_check ()
      else
        let non_eq_vs, non_eq_hits_key = Lazy.force non_eq_state in
        if non_eq_hits_key then full_check ()
        else
          let exception Unreduced in
          try
            let rel_eqs =
              VarSet.fold (fun v acc ->
                  let key = Coord.of_var v in
                  match MonMap.find_opt key eqs with
                  | None -> acc
                  | Some (rhs, _, _ as w) ->
                    let free_rhs =
                      List.fold_left (fun s (m, k) ->
                          if MonMap.mem m eqs then raise Unreduced;
                          match m with
                          | V [u] when k <>/ !/0 &&
                                     not (VarSet.mem u br_prem_vs) &&
                                     not (VarSet.mem u non_eq_vs) ->
                            VarSet.add u s
                          | _ -> s) VarSet.empty rhs in
                    (key, w, free_rhs) :: acc) br_prem_vs [] in
            let rec peel rem =
              match rem with
              | [] -> []
              | _ ->
                let seen1 = ref VarSet.empty and seen2 = ref VarSet.empty in
                List.iter (fun (_, _, fs) ->
                    VarSet.iter (fun u ->
                        if VarSet.mem u !seen1 then seen2 := VarSet.add u !seen2
                        else seen1 := VarSet.add u !seen1) fs) rem;
                let unique = VarSet.diff !seen1 !seen2 in
                if VarSet.is_empty unique then rem
                else
                  let next = List.filter (fun (_, _, fs) ->
                      not (VarSet.exists (fun u -> VarSet.mem u unique) fs)) rem in
                  if List.length next = List.length rem then rem
                  else peel next in
            let rem = peel rel_eqs in
            if rem = [] &&
               (VarSet.is_empty non_eq_vs ||
                not (VarSet.exists (fun v -> VarSet.mem v non_eq_vs) br_prem_vs))
            then None
            else
              let eqs_sub =
                List.fold_left (fun acc (k, w, _) -> MonMap.add k w acc)
                  MonMap.empty rem in
              Some eqs_sub
          with Unreduced -> full_check () in
    let cand_eqs = eqs in
    let cand_empty =
      MonMap.is_empty eqs && MonMap.is_empty ineqs && optis = [] && suboptis = [] in
    let cand_eqn = lazy (unsubst eqs) in
    let cand_ineqn = lazy (unsolve ineqs) in
    let cand_eqn_hash =
      lazy (ValidateKey.hash_eqn_ineqn (Lazy.force cand_eqn) (Lazy.force cand_ineqn)) in
    let cand_nonlin = lazy (state_has_nonlinear (eqs, ineqs, optis, suboptis)) in
    (* A product is charged by the substitutions made into it, and joining
       makes other ones. *)
    let join_larger ~br_prem_nonlin d_eqs eqs = lazy (
      if MonMap.cardinal eqs > MonMap.cardinal d_eqs &&
         not (br_prem_nonlin || Lazy.force cand_nonlin)
      then Some eqs else None) in
    let cand_components = lazy (eq_components cand_eqs) in
    let cand_added_vs = lazy (
      VarSet.diff
        (close_vs_with_components (Lazy.force cand_components) added_vs)
        rigid_only) in
    let reset_brs () =
      List.iter (fun (_, _, _, _, brs_r, brs_live, brs_n, _, _) ->
          brs_r := brs_n; brs_live := false) validate_brs in
    try
      List.iter
        (fun ((br_vs, br_components, br_prem_vs, br_prem_nonlin,
               brs_r, brs_live, _, (d_eqs, d_ineqs),
               (chi_pos, _, (d_eqn, d_ineqn),
                (c_eqn, c_ineqn, c_optis, c_suboptis))),
              prem_state_hash, concl_hash) ->
          let touches_concl =
            verif_all_brs ||
            (not (VarSet.is_empty added_vs || VarSet.is_empty br_vs) &&
             (let known_vs =
                if Lazy.is_val cand_added_vs then Lazy.force cand_added_vs
                else added_vs in
              varset_intersects known_vs br_vs ||
              match Lazy.force cand_components with
              | None -> false
              | Some candidate ->
                let seeds = Lazy.force cand_added_vs in
                (seeds != known_vs && varset_intersects seeds br_vs) ||
                match br_components with
                | None -> false
                | Some premise -> joint_components_touch premise candidate seeds br_vs)) in
          if chi_pos <> [] || touches_concl then (
            let prem_state =
              try
                let charge = NumEnv.validate_row_charge venv "abd_branches.validate" in
                let state, prem_ei_hash =
                  if not reuse_prem_state then
                    solve_validated NumEnv.Validate_prem
                      ~ei_hash:cand_ei_hash ~eqn_hash:prem_state_hash
                      ~charge ~eqs ~ineqs ~optis ~suboptis
                      ~eqn:d_eqn ~ineqn:d_ineqn
                  else if MonMap.is_empty d_eqs && MonMap.is_empty d_ineqs then
                    (eqs, ineqs, optis, suboptis), cand_ei_hash
                  else if cand_empty then
                    (d_eqs, d_ineqs, [], []), prem_state_hash
                  else
                    solve_validated ~join:(join_larger ~br_prem_nonlin d_eqs eqs)
                      NumEnv.Validate_prem
                      ~ei_hash:prem_state_hash ~eqn_hash:cand_eqn_hash
                      ~charge ~eqs:d_eqs ~ineqs:d_ineqs ~optis ~suboptis
                      ~eqn:(Lazy.force cand_eqn) ~ineqn:(Lazy.force cand_ineqn) in
                if check_alternatives then require_case ~charge d_eqn d_ineqn state;
                Right (state, prem_ei_hash)
              with Terms.Contradiction _ as e -> Left e in
            match prem_state with
            | Right ((eqs, ineqs, optis, suboptis), prem_ei_hash) ->
              brs_live := true;
              let u_eqn, u_ineqn, u_optis, u_suboptis as u =
                if chi_pos = [] then [], [], [], []
                else subst_chi ~cmp_v (Lazy.force chi_sb) chi_pos in
              if touches_concl ||
                 (let u_vs = fvs_sep_w_formula u in
                  not (VarSet.is_empty u_vs) &&
                  (varset_intersects u_vs br_vs ||
                   (let components =
                      if eqs == cand_eqs then Lazy.force cand_components
                      else eq_components eqs in
                    varset_intersects
                      (close_vs_with_components components u_vs) br_vs)))
              then (
                try
                  let charge = NumEnv.validate_row_charge venv "abd_branches.validate" in
                  let eqn_all = if u_eqn = [] then c_eqn else u_eqn @ c_eqn
                  and ineqn_all = if u_ineqn = [] then c_ineqn else u_ineqn @ c_ineqn in
                  let eqn_hash =
                    if u_eqn = [] && u_ineqn = [] then concl_hash
                    else lazy (ValidateKey.hash_eqn_ineqn eqn_all ineqn_all) in
                  let state, _ =
                    solve_validated NumEnv.Validate_concl
                      ~ei_hash:prem_ei_hash ~eqn_hash
                      ~charge ~eqs ~ineqs
                      ~eqn:eqn_all ~ineqn:ineqn_all
                      ~optis:(optis @ u_optis @ c_optis)
                      ~suboptis:(suboptis @ u_suboptis @ c_suboptis) in
                  if check_alternatives then require_case ~charge c_eqn c_ineqn state
                with Terms.Contradiction _ as e ->
                  if ctx.nodeadcode || check_alternatives ||
                     (try
                        has_case
                          ~charge:(NumEnv.validate_row_charge venv "abd_branches.validate")
                          (eqs, ineqs, optis, suboptis)
                      with Projection_limit _ -> true)
                  then raise e)
            | Left e ->
              if ctx.nodeadcode then (
                decr brs_r;
                if !brs_r <= 0 then (ctx.flags.deadcode <- true; raise e)))
          else if ctx.nodeadcode && not !brs_live then (
            match prem_check_eqs br_prem_vs br_prem_nonlin with
            | None -> brs_live := true
            | Some eqs_sub ->
              (try
                 if not reuse_prem_state then (
                   let ei_hash =
                     if eqs_sub == eqs then cand_ei_hash
                     else lazy (ValidateKey.hash_eqs (Lazy.force cand_ineqs_hash) eqs_sub) in
                   ignore (solve_validated NumEnv.Validate_live
                             ~ei_hash ~eqn_hash:prem_state_hash
                             ~charge:(NumEnv.validate_row_charge venv "abd_branches.validate")
                             ~eqs:eqs_sub ~ineqs ~optis ~suboptis
                             ~eqn:d_eqn ~ineqn:d_ineqn))
                 else if not (MonMap.is_empty d_eqs && MonMap.is_empty d_ineqs) then (
                   let sub_eqn =
                     if eqs_sub == eqs then Lazy.force cand_eqn
                     else unsubst eqs_sub in
                   let sub_hash =
                     if eqs_sub == eqs then cand_eqn_hash
                     else lazy (ValidateKey.hash_eqn_ineqn sub_eqn (Lazy.force cand_ineqn)) in
                   ignore (solve_validated ~join:(join_larger ~br_prem_nonlin d_eqs eqs_sub)
                             NumEnv.Validate_live
                             ~ei_hash:prem_state_hash ~eqn_hash:sub_hash
                             ~charge:(NumEnv.validate_row_charge venv "abd_branches.validate")
                             ~eqs:d_eqs ~ineqs:d_ineqs ~optis ~suboptis
                             ~eqn:sub_eqn ~ineqn:(Lazy.force cand_ineqn)));
                 brs_live := true
               with Terms.Contradiction _ as e ->
                 decr brs_r;
                 if !brs_r <= 0 then (ctx.flags.deadcode <- true; raise e))))
        validate_entries;
      reset_brs ()
    with e ->
      reset_brs ();
      raise e in
  let validate = make_validate ~ctx ~check_alternatives:false in
  let check_discarded (eqs, ineqs, optis, suboptis) =
    let chi_sb = local_split ~cmp_v:q.cmp_v ~bvs ~xbvs
        (unsubst eqs) (unsolve ineqs) optis suboptis in
    List.iter
      (fun (chi_pos, d_eqs, d_ineqs, (d_eqn, d_ineqn),
            (c_eqn, c_ineqn, c_optis, c_suboptis)) ->
         match solve ~charge:(NumEnv.search_row_charge env "abd_branches.check_discarded")
                 ~eqs ~ineqs ~optis ~suboptis
                 ~eqn:(unsubst d_eqs @ d_eqn)
                 ~ineqn:(unsolve d_ineqs @ d_ineqn)
                 ~cmp_v ~cmp_w q.uni_v with
         | exception Terms.Contradiction _ -> ()
         | eqs, ineqs, optis, suboptis ->
           let u_eqn, u_ineqn, u_optis, u_suboptis =
             subst_chi ~cmp_v chi_sb chi_pos in
           let c_eqn = u_eqn @ c_eqn and c_ineqn = u_ineqn @ c_ineqn in
           if not (NumEnv.search_implies env ~round_int "abd_branches.discarded_implies"
                     ~cmp_v ~cmp_w q.uni_v
                     eqs ineqs optis suboptis
                     c_eqn c_ineqn (u_optis @ c_optis)
                     (u_suboptis @ c_suboptis))
           then raise (Terms.Contradiction
                         (Num_sort, "A branch discarded as dead code \
                                     is live and fails its requirement",
                          None, eqineq_loc_union (c_eqn, c_ineqn))))
      (List.rev !discarded) in
  let validation =
    map_some
      (fun (br_vs, _, _, _, brs_r, _, brs_n, (d_eqs, d_ineqs),
            (chi_pos, _,
             (d_eqn, d_ineqn),
             (c_eqn, c_ineqn, c_optis, c_suboptis))) ->
         try
           let (eqs, ineqs, _, _ as prem) =
             if reuse_prem_state then d_eqs, d_ineqs, [], []
             else
               solve ~charge:(NumEnv.search_row_charge env "abd_branches.validation")
                 ~eqn:d_eqn ~ineqn:d_ineqn ~cmp_v ~cmp_w q.uni_v in
           let prem_n_concl =
             solve ~charge:(NumEnv.search_row_charge env "abd_branches.validation")
               ~eqs ~ineqs
               ~eqn:c_eqn ~ineqn:c_ineqn ~optis:c_optis ~suboptis:c_suboptis
               ~cmp_v ~cmp_w q.uni_v in
           Some (br_vs, ((brs_r, brs_n), chi_pos, prem, prem_n_concl))
         with Terms.Contradiction _ -> None)
      validate_brs in
  let prem_solved_map =
    List.map (fun (_, _, _, _, _, _, _, solved, (_, _, prem, _)) -> prem, solved)
      validate_brs in
  let shared_br_vars =
    let fvs_of_br (_, _, (d_eqn, d_ineqn), (c_eqn, c_ineqn, c_optis, c_suboptis)) =
      VarSet.union
        (vars_of_map fvs_w (d_eqn @ d_ineqn @ c_eqn @ c_ineqn))
        (vars_of_map fvs_2w (c_optis @ c_suboptis)) in
    let seen = ref VarSet.empty and shared = ref VarSet.empty in
    let add_vs vs =
      VarSet.iter (fun v ->
          if VarSet.mem v !seen then shared := VarSet.add v !shared
          else seen := VarSet.add v !seen) vs in
    List.iter (fun br -> add_vs (fvs_of_br br)) brs;
    !shared in
  let brs = List.map
      (fun (_, prem_suboptis, prem, concl) -> prem_suboptis, prem, concl)
      brs in
  let brs = List.stable_sort
      (fun (_, (pe1, pi1), _) (_, (pe2, pi2), _) ->
         (List.length pe1 + List.length pi1) -
           (List.length pe2 + List.length pi2))
      brs in
  let brs, unsplit_of_id =
    if not want_split then brs, Hashtbl.create 0 else
    let unsplit_tbl = Hashtbl.create (List.length brs) in
    let idx = ref 0 in
    let split_brs = concat_map (fun ((pairs, (prem_eqs, prem_ineqs),
                                      (eqs, ineqs, optis, suboptis)) as branch) ->
        if eqs = [] || (optis = [] && suboptis = []) then (
          incr idx;
          [branch])
        else (
          let eq_id = !idx in
          incr idx;
          let ext_id = !idx in
          incr idx;
          Hashtbl.replace unsplit_tbl eq_id branch;
          Hashtbl.replace unsplit_tbl ext_id branch;
          [pairs, (prem_eqs, prem_ineqs), (eqs, [], [], []);
           pairs, (eqs @ prem_eqs, prem_ineqs), ([], ineqs, optis, suboptis)]))
        brs in
    split := List.length split_brs > List.length brs;
    split_brs, unsplit_tbl in
  let discard = List.map (split_flatten ~cmp_v) discard in
  let brs = List.mapi (fun id br -> id, br) brs in
  let branch_source_extrema =
    map_some (fun (id, (_, (d_eqn, d_ineqn as prem), (c_eqn, _, c_optis, c_suboptis))) ->
        if c_optis = [] && c_suboptis = [] then None
        else
          let live_optis, live_suboptis =
            if d_eqn = [] && d_ineqn = [] then c_optis, c_suboptis
            else
              let solved =
                match if reuse_prem_state then List.assq_opt prem prem_solved_map else None with
                | Some (p_eqs, p_ineqs) -> `Solved (p_eqs, p_ineqs)
                | None ->
                  let run_solve () =
                    match if reuse_prem_state then Hashtbl.find_opt unsplit_of_id id else None with
                    | Some (_, orig_prem, (orig_c_eqn, _, _, _)) ->
                      (match List.assq_opt orig_prem prem_solved_map with
                       | Some (d_eqs, d_ineqs) ->
                         solve ~charge:(NumEnv.search_row_charge env "abd_branches.prepare")
                           ~eqs:d_eqs ~ineqs:d_ineqs ~eqn:orig_c_eqn
                           ~cmp_v ~cmp_w q.uni_v
                       | None ->
                         solve ~charge:(NumEnv.search_row_charge env "abd_branches.prepare")
                           ~eqn:d_eqn ~ineqn:d_ineqn ~cmp_v ~cmp_w q.uni_v)
                    | None ->
                      solve ~charge:(NumEnv.search_row_charge env "abd_branches.prepare")
                        ~eqn:d_eqn ~ineqn:d_ineqn ~cmp_v ~cmp_w q.uni_v in
                  match run_solve () with
                  | p_eqs, p_ineqs, _, _ -> `Solved (p_eqs, p_ineqs)
                  | exception Terms.Contradiction _ -> `Unsat
                  | exception Projection_limit _ -> `Limit in
              match solved with
              | `Limit -> c_optis, c_suboptis
              | `Unsat -> [], []
              | `Solved (p_eqs, p_ineqs) ->
                let undischarged is_opti pair =
                  try
                    not (implies_case ~round_int
                           ~charge:(NumEnv.search_row_charge env "abd_branches.prepare")
                           ~cmp_v ~cmp_w q.uni_v p_eqs p_ineqs [] []
                           (if is_opti then [pair] else [])
                           (if is_opti then [] else [pair]))
                  with Projection_limit _ -> true in
                List.filter (undischarged true) c_optis,
                List.filter (undischarged false) c_suboptis in
          let pairs = live_optis @ live_suboptis in
          if pairs = [] then None
          else
            let param_bvs = VarSet.union bvs rigid_params in
            let rev_sb =
              if d_eqn = [] then MonMap.empty
              else
                try revert_uni ~cmp_v ~cmp_w ~uni_v:q.uni_v ~bvs ~rigid_params
                      ~nonparam_vars d_eqn
                with Terms.Contradiction _ -> MonMap.empty in
            let pairs =
              if MonMap.is_empty rev_sb then pairs
              else List.map (subst_if_qv_2w ~uni_v:q.uni_v ~bvs:param_bvs ~cmp_v rev_sb) pairs in
            let eqns = c_eqn @ d_eqn in
            let eqns =
              if MonMap.is_empty rev_sb then eqns
              else List.filter (not % zero_p) (List.map (subst_w ~cmp_v rev_sb) eqns) in
            let sb0 =
              if eqns = [] then MonMap.empty
              else
                try
                  let sb, _, _, _ =
                    solve ~charge:(NumEnv.search_row_charge env "abd_branches.prepare")
                      ~eqn:eqns ~cmp_v ~cmp_w q.uni_v in
                  sb
                with Terms.Contradiction _ | Projection_limit _ -> MonMap.empty in
            Some (id, eqns, sb0, pairs))
      brs in
  let strict_deadcode_unsat ~(ctx : NumEnv.ctx)
      (_, (_, (d_eqn, d_ineqn), (c_eqn, c_ineqn, _, _))) =
    if List.exists w_has_nonlinear d_eqn || List.exists w_has_nonlinear d_ineqn
       || List.exists w_has_nonlinear c_eqn || List.exists w_has_nonlinear c_ineqn
    then false
    else
      let charge = NumEnv.search_row_charge ctx.env "abd_simple.deadcode_check" in
      let p_vs = vars_of_map fvs_w (d_eqn @ d_ineqn)
      and br_vs = vars_of_map fvs_w (d_eqn @ d_ineqn @ c_eqn @ c_ineqn) in
      let int_rhs (vs, c, _) =
        is_integer_num c &&
        List.for_all (fun (m, k) -> Coord.degree m <= 1 && is_integer_num k) vs in
      let check_branch (_, _, j_prem_vs, j_prem_nonlin, _, _, brs_n, _,
                        (_, _, (jd_eqn, jd_ineqn), _)) =
        if brs_n <> 1 || j_prem_nonlin then false
        else
          let keep_vs = VarSet.union (VarSet.union bvs rigid_params) j_prem_vs in
          let p_hidden = VarSet.diff p_vs keep_vs
          and hidden = VarSet.diff br_vs keep_vs in
          if not (VarSet.for_all q.uni_v p_hidden) then false
          else
            let elim_cmp_v x y =
              match VarSet.mem x hidden, VarSet.mem y hidden with
              | true, false -> -1 | false, true -> 1 | _ -> compare x y in
            let elim_cmp_w = order_rows elim_cmp_v in
            let resort cmp_v = List.map (norm_w ~cmp_v) in
            let visible m _ = not (mon_has_any hidden m) in
            let p_eqs, p_ineqs, _, _ =
              solve ~charge ~eqn:(resort elim_cmp_v d_eqn)
                ~ineqn:(resort elim_cmp_v d_ineqn)
                ~cmp_v:elim_cmp_v ~cmp_w:elim_cmp_w (fun _ -> false) in
            let exact_witness =
              VarSet.for_all (fun h ->
                  match MonMap.find_opt (Coord.of_var h) p_eqs with
                  | Some rhs -> int_rhs rhs
                  | None ->
                    match MonMap.find_opt (Coord.of_var h) p_ineqs with
                    | None -> true
                    | Some (wl, wr) -> CombMap.is_empty wl || CombMap.is_empty wr)
                p_hidden in
            if not exact_witness then false
            else
              let p_vis_eqn = resort cmp_v (unsubst (MonMap.filter visible p_eqs))
              and p_vis_ineqn = resort cmp_v (unsolve (MonMap.filter visible p_ineqs)) in
              let pc_vis_eqn, pc_vis_ineqn =
                try
                  let pc_eqs, pc_ineqs, _, _ =
                    solve ~charge ~eqn:(resort elim_cmp_v (d_eqn @ c_eqn))
                      ~ineqn:(resort elim_cmp_v (d_ineqn @ c_ineqn))
                      ~cmp_v:elim_cmp_v ~cmp_w:elim_cmp_w (fun _ -> false) in
                  resort cmp_v (unsubst (MonMap.filter visible pc_eqs)),
                  resort cmp_v (unsolve (MonMap.filter visible pc_ineqs))
                with Terms.Contradiction _ ->
                  [([], !/1, dummy_loc)], [] in
              let j_eqs, j_ineqs, _, _ =
                solve ~charge ~eqn:jd_eqn ~ineqn:jd_ineqn
                  ~cmp_v ~cmp_w q.uni_v in
              implies_case ~charge ~cmp_v ~cmp_w q.uni_v
                j_eqs j_ineqs p_vis_eqn p_vis_ineqn [] [] &&
              (try
                 ignore (solve ~charge ~eqs:j_eqs ~ineqs:j_ineqs
                           ~eqn:pc_vis_eqn ~ineqn:pc_vis_ineqn
                           ~cmp_v ~cmp_w q.uni_v);
                 false
               with Terms.Contradiction _ -> true) in
      try
        List.exists (fun vbr ->
            try check_branch vbr with Terms.Contradiction _ -> false)
          validate_brs
      with
      | Projection_limit _ | Guard_search_limit _ -> false
      | Coefficient_overflow _ -> false in
  let probe_br ((id, _) as br) =
    match Hashtbl.find_opt unsplit_of_id id with
    | Some orig -> id, orig
    | None -> br in
  let probe_acc =
    let raw =
      concat_map (fun (_, (_, (d_eqn, d_ineqn), (c_eqn, c_ineqn, c_optis, c_suboptis))) ->
          if d_eqn = [] && d_ineqn = [] && c_eqn <> []
             && c_ineqn = [] && c_optis = [] && c_suboptis = []
             && List.for_all (fun w ->
                    not (w_has_nonlinear w) &&
                    no_scope_viol ~cmp_v:q.cmp_v ~upward_of ~bvs w &&
                    not (crosses_xparams ~cmp_v:q.cmp_v ~bvs (VarSet.inter bvs (fvs_w w))))
                  c_eqn
          then c_eqn
          else [])
        brs in
    if raw = [] then None
    else
      try
        let (u_eqs, _, _, _), _, _, _, _ =
          solve_scoped ~use_quants:(Fail_viol bvs)
            ~charge:(NumEnv.search_row_charge env "abd_branches.prepare")
            ~eqs:MonMap.empty ~ineqs:MonMap.empty ~optis:[] ~suboptis:[]
            ~eqn:raw ~cmp_v ~cmp_w q.uni_v in
        if MonMap.is_empty u_eqs then None
        else
          let u_vs = vars_of_map fvs_w (unsubst u_eqs) in
          let seeded = ((u_eqs, MonMap.empty, [], []), [], [], Ints.empty) in
          Some (fun (_, (_, (d_eqn, d_ineqn), (c_eqn, c_ineqn, c_optis, c_suboptis))) ->
              let br_vs =
                VarSet.union
                  (vars_of_map fvs_w (d_eqn @ d_ineqn @ c_eqn @ c_ineqn))
                  (vars_of_map fvs_2w (c_optis @ c_suboptis)) in
              if VarSet.exists (fun v -> VarSet.mem v u_vs) br_vs
              then Some seeded else None)
      with Terms.Contradiction _ | Projection_limit _ -> None in
  let saved_deadcode = ctx.flags.deadcode in
  let init_acc = ((MonMap.empty, MonMap.empty, [], []), [], [], Ints.empty) in
  ctx.flags.num_fail <- false;
  let entry_timeout = ctx.flags.num_timeout
  and entry_candidates = ctx.flags.num_candidates in
  let unsolvable_from ~seeded_check acc b =
    let scratch_ctx =
      NumEnv.new_ctx ~under_contract:ctx.under_contract ~nodeadcode:ctx.nodeadcode { env with guard = None } in
    env.quietly.quietly (fun () ->
        let probe_validate =
          make_validate ~ctx:scratch_ctx ~check_alternatives:seeded_check in
        let probe_deadcode_unsat = strict_deadcode_unsat ~ctx:scratch_ctx in
        match
          NumAbdSimple.abd_simple scratch_ctx
            ~deadcode_unsat:probe_deadcode_unsat
            ~round_int ~samples ~shared_br_vars ~qcmp_v:q.cmp_v ~cmp_w
            ~orig_ren ~upward_of cmp_v q.uni_v ~bvs ~rigid_params ~rigid_implied ~xbvs ~nonparam_vars
            ~branch_source_extrema ~discard ~validation
            ~validate:probe_validate 0 acc b
        with
        | JointAbd.Unsolved
          when not scratch_ctx.flags.num_timeout &&
               not scratch_ctx.flags.num_candidates ->
          ctx.flags.deadcode <- ctx.flags.deadcode || scratch_ctx.flags.deadcode;
          true
        | JointAbd.Unsolved | JointAbd.Out_of_budget | JointAbd.Solved _ -> false
        | exception exn when not (JointAbd.must_escape exn) -> false) in
  let probe_unsolvable b =
    let b' = probe_br b in
    unsolvable_from ~seeded_check:false init_acc b ||
    (b' != b && unsolvable_from ~seeded_check:false init_acc b') ||
    (match probe_acc with
     | Some acc_for ->
       (match acc_for b' with
        | Some acc -> unsolvable_from ~seeded_check:true acc b'
        | None -> false)
     | None -> false) in
  let main_deadcode_unsat = strict_deadcode_unsat ~ctx in
  let ans, _, _, _ =
    JointAbd.run ~probe_unsolvable
      ~sort:Num_sort
      ~limit:knobs.abd_fail_timeout_count
      ~observe:on_joint_stop
      ~note:(function
          | JointAbd.Timeout -> ()
          | JointAbd.Timeout_cleared ->
            ctx.flags.num_timeout <- entry_timeout;
            ctx.flags.num_candidates <- entry_candidates
          | JointAbd.Failed ->
            ctx.flags.num_fail <- true)
      ~taut:(fun ((eqs, ineqs, optis, suboptis), _, _, _) ->
          MonMap.is_empty eqs && MonMap.is_empty ineqs && optis = [] && suboptis = [])
      ~cut:(fun ((eqs, ineqs, optis, suboptis), _, _, _) ->
          unsubst eqs, unsolve ineqs, optis, suboptis)
      ~attempt:(fun ~discard ~validation acc br ->
          NumAbdSimple.abd_simple ctx ~deadcode_unsat:main_deadcode_unsat
            ~round_int ~samples ~shared_br_vars ~qcmp_v:q.cmp_v ~cmp_w
            ~orig_ren ~upward_of cmp_v q.uni_v ~bvs ~rigid_params ~rigid_implied ~xbvs ~nonparam_vars
            ~branch_source_extrema ~discard ~validation ~validate 0 acc br)
      ~refuse:(fun culprit ->
          let concl = match culprit with
            | None -> []
            | Some (_, (_, _, concl)) ->
              num_to_formula (cnj_to_num_formula ~recover:(recover_with MonMap.empty) concl) in
          let lc = List.fold_left loc_union dummy_loc (List.map Terms.atom_loc concl) in
          Terms.Suspect (concl, lc))
      ~discard ~validation init_acc brs in
  ctx.flags.deadcode <- saved_deadcode;
  let ans = match caller_checks, ans with
    | Some checks, (_, _, _, _ :: _)
      when env.strategy_enabled Recover_caller ->
      (match
         NumEnv.with_guard_probe env Recover_caller (fun () ->
             try recover_caller_bound ctx q ~cmp_v ~cmp_w ~bvs ~upward_of ~validate ~calls checks ans
             with Projection_limit _ as exn ->
               NumEnv.strategy_mark env Recover_caller;
               raise exn)
       with
       | Some candidate ->
         NumEnv.strategy_mark env Recover_caller;
         candidate
       | None -> ans)
    | _ -> ans in
  match check_discarded ans with
  | () ->
    let ans_eqs, _, _, _ = ans in
    [], ans_to_num_formula ~recover:(recover_with ans_eqs) ans
  | exception (Terms.Contradiction _ as e)
    when discard_dead && NumEnv.strategy_on env Keep_discarded_retry ->
    let saved = NumEnv.save_flags ctx in
    let restore () = NumEnv.restore_abd_flags ctx saved in
    match
      NumEnv.with_retry_pool ctx ~kind:"keep-dead" ~limit:knobs.abd_timeout_count (fun () ->
          let inner_split = ref want_split in
          let ans = abd_branches ctx ~on_joint_stop ~discard_dead:false ~round_int
              ~kept_dead ~kept_dead_budget ~split:inner_split fixed_for
              q ~bvs ~rigid_params ~rigid_implied ~xbvs ~orig_ren ~upward_of ~nonparam_vars
              ~discard:discard0 ?caller_checks brs0 in
          split := !inner_split;
          kept_dead := true;
          kept_dead_budget := NumEnv.retry_pool_usage ctx;
          ans)
    with
    | Some ans -> ans
    | None -> restore (); raise e
    | exception NumEnv.Retry_exhausted -> restore (); raise NumEnv.Retry_exhausted
    | exception (Terms.Contradiction _ | Terms.Suspect _ | Terms.NoAnswer _
                 | Projection_limit _) ->
      restore (); raise e
