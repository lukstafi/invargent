(** Single-branch numeric abduction search and hidden-witness completion for
    the native numeric sort ({!NumSort}, #349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Aux
open Defs
open Num
open NumDefs
open NumLogic
open NumCands

type accu =
  state * optis * suboptis * Ints.t

type branch =
  int *
  (suboptis *
   (w list * w list) *
   (w list * w list * optis * suboptis))

let aggressive_discard = true
let verif_incremental = false
let no_pass_msg = "Could not solve numeric SCA (algorithm step 5b)"

(* The largest completion across the #247 fixtures used 440 rows. A full
   search projection here can spend over 8,000 on one FFT premise (#313). *)
let witness_max_rows = 1_024

(* The number of answers that may leave an integer a fraction before the first of
   them stands. A later pass can mend it, and other answers can be costly: one
   branch of binary_plus_harder has 497 in a row that leave a fraction (#1474). *)
let fractional_answers_max = 8

exception Timeout

(* A state gives some integer only fractional values (#1427). *)
exception No_integer

let abd_simple (ctx : NumEnv.ctx) ~deadcode_unsat ~round_int ~samples
    ~shared_br_vars ~qcmp_v ~cmp_w ~orig_ren ~upward_of cmp_v uni_v
    ~bvs ?(rigid_params = VarSet.empty) ?(rigid_implied = fun _ -> false)
    ~xbvs ~nonparam_vars ~branch_source_extrema
    ~discard ~validation ~validate skip
    ((eqs_i, ineqs_i, optis_i, suboptis_i), src_optis_i, src_suboptis_i, done_ids)
    ((br_id, (prem_suboptis, (d_eqn, d_ineqn), (c_eqn, c_ineqn, c_optis, c_suboptis))) as br_init)
  : (accu, t_validation) JointAbd.attempt =
  let param_bvs = VarSet.union bvs rigid_params in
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
  let env = ctx.env in
  let knobs = env.knobs in
  let saved_deadcode = ctx.flags.deadcode in
  ctx.flags.deadcode <- false;
  let limit = knobs.abd_candidates_count in
  let candidates = ref 0 in
  let spend_prep () =
    if !candidates >= limit then raise NumEnv.Candidates_exhausted;
    incr candidates in
  let spend_first, spend_candidate =
    match ctx.retry with
    | Some _ -> spend_prep, (fun () -> NumEnv.spend_retry_fuel ctx)
    | None -> spend_prep, spend_prep in
  let charge_guard kind spend = match env.guard with
    | None -> spend
    | Some budget ->
      let spend_work = budget.spend_work kind in
      fun () -> spend (); spend_work 1 in
  let spend_first = charge_guard Guard_candidate_prep spend_first
  and spend_candidate = charge_guard Guard_candidate spend_candidate in
  let exception Result of
      (w_subst * ineqs * optis * suboptis * optis * suboptis * t_validation) in
  let exception No_live_answer in
  let no_live_answer = lazy (ctx.nodeadcode && deadcode_unsat br_init) in
  let d_eqn' = List.map (subst_w ~cmp_v eqs_i) d_eqn
  and c_eqn' = List.map (subst_w ~cmp_v eqs_i) c_eqn in
  let d_ineqn' = List.map (subst_w ~cmp_v eqs_i) d_ineqn
  and c_ineqn' = List.map (subst_w ~cmp_v eqs_i) c_ineqn
  and c_optis' = List.map (subst_2w ~cmp_v eqs_i) c_optis
  and c_suboptis' = List.map (subst_2w ~cmp_v eqs_i) c_suboptis in
  try
    let { state = (d_eqs0, d_ineqs0, _, _); implicits = d_implicits; _ } =
      solve_get_eqn ~use_quants:Ignore_viol
        ~charge:(NumEnv.search_row_charge env "abd_simple.solve")
        ~eqs:eqs_i ~eqs':MonMap.empty
        ~ineqs:ineqs_i ~eqn:d_eqn' ~ineqn:d_ineqn'
        ~optis:[] ~suboptis:[] ~cnj:[] ~cmp_v ~cmp_w uni_v in
    let d_ineqs = complete_ineqs ~cmp_v d_ineqs0 in
    let base_premise =
      d_eqs0, d_ineqs0, d_ineqs, d_implicits, d_ineqn, d_ineqn' in
    let run_premise (d_eqs0, d_ineqs0, d_ineqs, d_implicits, d_ineqn, d_ineqn') =
      let skip = ref skip and counter = ref 0 in
      let d_ineqn' = List.filter (not % taut_w false) d_ineqn' in
      let d_eqn' = d_implicits @ d_eqn' in
      let zero = [], !/0, dummy_loc in
      let rev_sb = revert_uni ~cmp_v ~cmp_w ~uni_v ~bvs ~rigid_params ~nonparam_vars d_eqn' in
      let c_eqn0 = List.map (subst_if_qv ~uni_v ~bvs:param_bvs ~cmp_v rev_sb) c_eqn'
      and c_ineqn0 = List.map (subst_if_qv ~uni_v ~bvs:param_bvs ~cmp_v rev_sb) c_ineqn'
      and c_optis0 = List.map (subst_if_qv_2w ~uni_v ~bvs:param_bvs ~cmp_v rev_sb) c_optis'
      and c_suboptis0 = List.map (subst_if_qv_2w ~uni_v ~bvs:param_bvs ~cmp_v rev_sb) c_suboptis' in
      let b_eqs, b_ineqs, b_optis, b_suboptis =
        solve ~charge:(NumEnv.search_row_charge env "abd_simple.solve")
          ~eqs:eqs_i ~ineqs:ineqs_i
          ~eqn:(c_eqn0 @ d_eqn) ~ineqn:(c_ineqn0 @ d_ineqn)
          ~optis:(optis_i @ c_optis0)
          ~suboptis:(suboptis_i @ c_suboptis0)
          ~cmp_v ~cmp_w uni_v in
      if not
          (NumEnv.search_implies env ~round_int "abd_simple.initial_implies"
             ~cmp_v ~cmp_w uni_v
             b_eqs b_ineqs b_optis b_suboptis c_eqn c_ineqn c_optis c_suboptis)
      then
        raise (Terms.Contradiction
                 (Num_sort, "No fully maximal abduction answer", None, dummy_loc));
      (* A bound in the premise and one in the answer can leave an integer only
         fractional values together (#1474). The search then looks for another
         answer, and [fractional] keeps the first one with their number. Under a
         shared guard budget the first answer stands: the work of the test and of
         the other answers could exhaust the budget. The pool of a retry is shared
         by the branches too, so it gets back what the other answers cost. *)
      let fractional = ref None in
      (* Whether a bound was dropped because it gives an integer a fraction. *)
      let goals_first = ref false in
      let fractional_with_premise eqs ineqs optis suboptis =
        Option.is_none env.guard && (d_eqn <> [] || d_ineqn <> []) &&
        match solve ~charge:(NumEnv.search_row_charge env "abd_simple.solve")
                ~eqs ~ineqs ~eqn:d_eqn ~ineqn:d_ineqn ~optis ~suboptis
                ~cmp_v ~cmp_w uni_v with
        | state -> fractional_state state
        | exception (Terms.Contradiction _ | Projection_limit _) -> false in
      let set_aside answer =
        let fuel = Option.map (fun p -> p.NumEnv.remaining) ctx.retry in
        let first, count, fuel = Option.value !fractional ~default:(answer, 0, fuel) in
        fractional := Some (first, count + 1, fuel);
        raise (if count + 1 < fractional_answers_max then No_integer else Result first) in
      let prune (vars, _, _ as w) =
        if List.length vars < knobs.abd_prune_at then Some w else None in
      let add_tr ks_eq eq_trs (vars, _, _ as a) =
        if vars = [] then eq_trs
        else
          let kas = lazmap (fun k -> mult k a) ks_eq in
          let add_kas tr =
            lazmap_some (fun ka ->
                spend_first ();
                prune (sum_w ~cmp_v ka tr)) kas in
          lazconcat_map add_kas eq_trs in
      let c_eqn0 =
        if knobs.revert_csts then revert_cst ~cmp_v qcmp_v uni_v c_eqn0 else c_eqn0 in
      let same_pair (u1, v1) (u2, v2) =
        equal_2w ~cmp_v (u1, v1) (u2, v2) || equal_2w ~cmp_v (u1, v1) (v2, u2) in
      let keep_live_extrema eqs live src =
        if src = [] || live = [] then []
        else
          let src' = List.map (subst_2w ~cmp_v eqs) src in
          List.filter (fun p -> List.exists (same_pair p) src') live in
      (* [new_trs] restarts the rotations [eq_trs]. *)
      let rec loop validation ~new_trs eq_trs
          eqs_acc0 ineqs_acc0 optis_acc suboptis_acc
          src_optis0 src_suboptis0
          c0eqn c0ineqn c0optis c0suboptis =
        incr counter;
        if !counter > knobs.abd_timeout_count then raise Timeout;
        let a, c0eqn, c0ineqn, c0optis, c0suboptis =
          match c0eqn, c0ineqn, c0optis, c0suboptis with
          | a :: c0eqn, c0ineqn, c0optis, c0suboptis ->
            Eq_w a, c0eqn, c0ineqn, c0optis, c0suboptis
          | [], a :: c0ineqn, c0optis, c0suboptis ->
            Leq_w a, [], c0ineqn, c0optis, c0suboptis
          | [], [], a :: c0optis, c0suboptis ->
            Opti_w a, [], [], c0optis, c0suboptis
          | [], [], [], a :: c0suboptis ->
            Subopti_w a, [], [], [], c0suboptis
          | [], [], [], [] ->
            if (!skip > 0 && (decr skip; true))
            || List.exists
                 (implies_discard env ~cmp_v ~cmp_w uni_v ~bvs
                    (eqs_acc0, ineqs_acc0, optis_acc, suboptis_acc))
                 discard
            then
              raise (Terms.Contradiction
                       (Num_sort, "Numeric SCA: skipping", None, dummy_loc))
            else
              let answer = eqs_acc0, ineqs_acc0, optis_acc, suboptis_acc,
                           src_optis0, src_suboptis0, validation in
              if fractional_with_premise eqs_acc0 ineqs_acc0 optis_acc suboptis_acc
              then set_aside answer
              else raise (Result answer) in
        let b_eqs, b_ineqs, b_optis, b_suboptis =
          solve ~charge:(NumEnv.search_row_charge env "abd_simple.solve")
            ~eqs:eqs_acc0 ~ineqs:ineqs_acc0
            ~eqn:(c0eqn @ d_eqn) ~ineqn:(c0ineqn @ d_ineqn)
            ~optis:(optis_acc @ c0optis)
            ~suboptis:(suboptis_acc @ c0suboptis)
            ~cmp_v ~cmp_w uni_v in
        let discard_ineqs = wset_of_map
            (fun (_, ineqn, _, suboptis) ->
               wset_of_list
                 (List.map fst suboptis @ List.map snd suboptis @ ineqn))
            discard in
        let skip_atom () =
          loop validation ~new_trs eq_trs eqs_acc0
            ineqs_acc0 optis_acc suboptis_acc src_optis0 src_suboptis0 c0eqn c0ineqn
            c0optis c0suboptis in
        let redundant =
          taut a
          || NumEnv.search_implies env ~round_int "abd_simple.loop_implies"
               ~cmp_v ~cmp_w uni_v
               b_eqs b_ineqs b_optis b_suboptis c_eqn c_ineqn c_optis c_suboptis in
        let a0 = subst_w_atom ~cmp_v eqs_acc0 a in
        (* An equation redundant in this branch can still be the only choice of
           a witness that is safe outside it: the inequalities left without the
           equation can bound the contract's own variables, which
           [rigid_viol_ok] refuses. *)
        let try_redundant =
          redundant && not (VarSet.is_empty rigid_only) &&
          (match a0 with Eq_w _ -> not (taut a0) | _ -> false) in
        if redundant && not try_redundant then skip_atom ()
        else
          let passes = ref false in
          let bh_ineqs = complete_ineqs ~cmp_v b_ineqs in
          let eqs_acc0_components = lazy (eq_components eqs_acc0) in
          let try_trans ?(eq_trs = eq_trs) validation
              (((eqs_acc, ineqs_acc, optis_acc, suboptis_acc),
                new_eqn, new_ineqn, _, _), optin, suboptin, src_optis_in, src_suboptis_in) =
            if fractional_state (eqs_acc, ineqs_acc, optis_acc, suboptis_acc)
            then raise No_integer;
            if aggressive_discard &&
               List.exists
                 (fun (r_eqn, r_ineqn, r_optin, r_suboptin) ->
                    List.exists (fun eqn ->
                        let a'vs = fvs_w eqn in
                        VarSet.cardinal a'vs > 1 &&
                        VarSet.is_empty (VarSet.diff a'vs bvs) &&
                        List.exists (equal_w ~cmp_v eqn) r_eqn)
                      new_eqn ||
                    List.exists (fun ineqn ->
                        let a'vs = fvs_w ineqn in
                        VarSet.cardinal a'vs > 1 &&
                        VarSet.is_empty (VarSet.diff a'vs bvs) &&
                        List.exists (equal_w ~cmp_v ineqn) r_ineqn)
                      new_ineqn ||
                    List.exists (fun optin ->
                        let a'vs = fvs_2w optin in
                        VarSet.cardinal a'vs > 1 &&
                        VarSet.is_empty (VarSet.diff a'vs bvs) &&
                        List.exists (equal_2w ~cmp_v optin) r_optin)
                      optin ||
                    List.exists (fun suboptin ->
                        let a'vs = fvs_2w suboptin in
                        VarSet.cardinal a'vs > 1 &&
                        VarSet.is_empty (VarSet.diff a'vs bvs) &&
                        List.exists (equal_2w ~cmp_v suboptin) r_suboptin)
                      suboptin)
                 discard
            then raise Omit_trans;
            let all_new_vs =
              VarSet.union (vars_of_map fvs_w new_eqn)
                (vars_of_map fvs_w new_ineqn) in
            let new_vs = VarSet.inter bvs all_new_vs in
            if crosses_xparams ~cmp_v:qcmp_v ~bvs new_vs then raise Omit_trans;
            if not verif_incremental then (
              let validate_vs =
                let raw_vs =
                  if optin = [] && suboptin = [] then all_new_vs
                  else VarSet.union all_new_vs (vars_of_map fvs_2w (optin @ suboptin)) in
                (* Consequences solely over [rigid_only] are already checked
                   against the outer rigid precondition, so [rigid_only] cannot
                   introduce a new contradiction in a branch that shares no
                   other variable with the candidate. *)
                let raw_vs = VarSet.diff raw_vs rigid_only in
                if VarSet.is_empty raw_vs then raw_vs
                else VarSet.diff (close_vs_with_components (Lazy.force eqs_acc0_components) raw_vs) rigid_only in
              ignore (validate validate_vs
                        (eqs_acc, ineqs_acc, optis_acc, suboptis_acc)));
            passes := true;
            let src_optis = keep_live_extrema eqs_acc optis_acc src_optis_in
            and src_suboptis = keep_live_extrema eqs_acc suboptis_acc src_suboptis_in in
            loop validation ~new_trs eq_trs eqs_acc ineqs_acc optis_acc suboptis_acc
              src_optis src_suboptis c0eqn c0ineqn c0optis c0suboptis in
          let try_trans_a ?eq_trs ?(source_ext = false) a' =
            spend_candidate ();
            try
              if not (no_scope_viol_atom ~cmp_v:qcmp_v ~upward_of ~bvs a')
              then raise Omit_trans;
              let validation =
                if verif_incremental
                then validate_incr ctx ~cmp_v ~cmp_w uni_v ~bvs ~xbvs validation a'
                else validation in
              let eqn, ineqn, optin, suboptin = split_w_atom a' in
              let (_, _, _, _, new_viol as acc) =
                solve_scoped ~use_quants:(if VarSet.is_empty rigid_only then Fail_viol bvs else Store_viol param_bvs)
                  ~charge:(NumEnv.search_row_charge env "abd_simple.solve")
                  ~eqs:eqs_acc0 ~ineqs:ineqs_acc0
                  ~optis:(optin @ optis_acc) ~suboptis:(suboptin @ suboptis_acc)
                  ~eqn ~ineqn ~cmp_v ~cmp_w uni_v in
              if not (List.for_all rigid_viol_ok new_viol) then raise Omit_trans;
              let src_optis_in = if source_ext then optin @ src_optis0 else src_optis0
              and src_suboptis_in = if source_ext then suboptin @ src_suboptis0 else src_suboptis0 in
              try_trans ?eq_trs validation (acc, optin, suboptin, src_optis_in, src_suboptis_in)
            with
            | Terms.Contradiction _ | Omit_trans | No_integer -> () in
          (* Whether the candidate was dropped because it gives an integer a fraction. *)
          let try_trans_ineq (acc', w') =
            spend_candidate ();
            try
              if not (no_scope_viol ~cmp_v:qcmp_v ~upward_of ~bvs w')
              then raise Omit_trans;
              let validation =
                if verif_incremental
                then validate_incr ctx ~cmp_v ~cmp_w uni_v ~bvs ~xbvs validation (Leq_w w')
                else validation in
              try_trans validation (acc', [], [], src_optis0, src_suboptis0);
              false
            with
            | No_integer -> true
            | Terms.Contradiction _ | Omit_trans -> false in
          let try_dominance goal =
            let g1, g2 = subst_2w ~cmp_v d_eqs0 goal in
            let match_arms common other p q =
              if taut_w false (diff ~cmp_v common p) then
                let propose arm =
                  let bound = diff ~cmp_v arm q in
                  try_trans_a (Leq_w (subst_if_qv ~uni_v ~bvs:param_bvs ~cmp_v rev_sb bound)) in
                propose other;
                propose common in
            List.iter (fun source ->
              let p1, p2 = subst_2w ~cmp_v d_eqs0 source in
              match_arms g1 g2 p1 p2; match_arms g1 g2 p2 p1;
              match_arms g2 g1 p1 p2; match_arms g2 g1 p2 p1) prem_suboptis in
          let try_input_bound goal =
            let goal = subst_2w ~cmp_v b_eqs goal in
            match direct_opti goal with
            | None -> ()
            | Some (_, _, _, g1, g2) ->
              let goal_vars = fvs_2w goal in
              let premises = unsolve b_ineqs in
              let try_arm g other =
                let bounds = map_some (fun w ->
                  let bound = diff ~cmp_v g w in
                  let vs = fvs_w bound in
                  if not (VarSet.is_empty vs) &&
                     VarSet.is_empty (VarSet.inter vs goal_vars)
                  then Some bound else None) premises in
                if bounds <> [] &&
                   NumEnv.search_implies env "abd_simple.input_bound_implies"
                     ~cmp_v ~cmp_w uni_v b_eqs b_ineqs b_optis b_suboptis
                     [] [diff ~cmp_v g other] [] [] then
                  List.iter (fun bound ->
                    try_trans_a (Leq_w
                      (subst_if_qv ~uni_v ~bvs:param_bvs ~cmp_v rev_sb bound))) bounds in
              try_arm g1 g2; try_arm g2 g1 in
          (match a0 with
           | _ when try_redundant ->
             (* The branch does not need the equation, so a failed trial gives
                its fuel back to the search without it. A lazy rotation that
                ran out of fuel keeps raising, so the trial forces its own. *)
             let saved_candidates = !candidates
             and saved_retry_fuel =
               Option.map (fun p -> p.NumEnv.remaining) ctx.retry in
             (try try_trans_a ~eq_trs:(new_trs ()) a0
              with NumEnv.Candidates_exhausted | NumEnv.Retry_exhausted -> ());
             candidates := saved_candidates;
             (match ctx.retry, saved_retry_fuel with
              | Some p, Some v -> p.remaining <- v
              | _ -> ());
             skip_atom ()
           | Leq_w w ->
             let w = subst_if_qv ~uni_v ~bvs:param_bvs ~cmp_v rev_sb w in
             let cands =
               abd_cands env ~spend_first ~spend_candidate
                 ~cmp_v ~qcmp_v ~cmp_w ~uni_v ~orig_ren ~upward_of
                 ~bvs ~rigid_params ~rigid_implied ~nonparam_vars
                 ~discard_ineqs ~eqs_acc0 ~ineqs_acc0 ~optis_acc ~suboptis_acc
                 ~b_ineqs ~bh_ineqs ~d_ineqn:d_ineqn' ~d_ineqs w in
             let universal_nonparam v =
               uni_v v && not (VarSet.mem v bvs) && not (VarSet.mem v rigid_params) in
             let w_fvs = fvs_w w in
             (match cands with
              | [_, _, left; _, _, right] when VarSet.exists universal_nonparam w_fvs
                  && not (equal_w ~cmp_v left right) && NumEnv.use_guard_fit env ->
                let proves_goal arm =
                  try
                    let eqs, ineqs, optis, suboptis =
                      solve ~charge:(NumEnv.search_row_charge env "abd_simple.solve")
                        ~cmp_v ~cmp_w uni_v
                        ~eqs:d_eqs0 ~ineqs:d_ineqs0 ~ineqn:[arm] in
                    NumEnv.search_implies env "abd_simple.goal_implies" ~cmp_v ~cmp_w uni_v
                      eqs ineqs optis suboptis [] [w] [] []
                  with Terms.Contradiction _ -> true in
                if proves_goal left && proves_goal right then
                  try_trans_a (Subopti_w (left, right))
              | _ -> ());
             let key_v v = uni_v v || VarSet.mem v bvs in
             let shares_witness_under eqs target_vs pair =
               let vs = fvs_2w (subst_2w ~cmp_v eqs pair) in
               VarSet.exists (fun v -> not (key_v v) && VarSet.mem v vs) target_vs in
             let shares_witness = shares_witness_under eqs_acc0 w_fvs in
             let has_source_extremum () =
               List.exists shares_witness c0optis
               || List.exists shares_witness c0suboptis
               || List.exists shares_witness src_optis0
               || List.exists shares_witness src_suboptis0
               || List.exists (fun (id, eqns, sb0, pairs) ->
                    id <> br_id && not (Ints.mem id done_ids) &&
                    let combined_eqs =
                      if eqns = [] then eqs_acc0
                      else if MonMap.is_empty eqs_acc0 then sb0
                      else
                        try
                          let sb, _, _, _ =
                            solve ~charge:(NumEnv.search_row_charge env "abd_simple.pending_extrema")
                              ~eqs:eqs_acc0 ~eqn:eqns ~cmp_v ~cmp_w uni_v in
                          sb
                        with Terms.Contradiction _ | Projection_limit _ -> eqs_acc0 in
                    let target_vs =
                      if MonMap.is_empty combined_eqs then w_fvs
                      else fvs_w (subst_w ~cmp_v combined_eqs w) in
                    List.exists (shares_witness_under combined_eqs target_vs) pairs)
                  branch_source_extrema in
             let split_source = List.partition (fun (source, _, _) -> source) in
             let source_first cands =
               let source, derived = split_source cands in
               source @ derived in
             let ordered, cands =
               match cands with
               | _ :: _ :: _
                 when VarSet.exists key_v w_fvs &&
                      VarSet.exists (fun v -> not (key_v v)) w_fvs &&
                      has_source_extremum () ->
                 let source, derived = split_source cands in
                 if env.traced () then (
                   match cands, source with
                   | (false, _, displaced) :: _, [_, _, row] ->
                     let show row = Format.asprintf "%a" pr_ineq row in
                     env.on_event
                       (NumEnv.Witness_order
                          { source = show row; displaced = show displaced })
                   | _ -> ());
                 true, source @ derived
               | _ -> false, cands in
             (* A bound of the premise that gives an integer [x] a fraction is no value
                for [x]. The next bound can give [x] a value that shuts out some
                callers, so the goal comes before it: it leaves [x] open (#1474).
                A bound chosen for a later goal could close [x] again, so from then
                on each goal comes first. *)
             let rec try_cands ~ordered = function
               | [] -> ()
               | cands when !goals_first && not ordered ->
                 try_cands ~ordered:true (source_first cands)
               | (_, acc, row) :: cands ->
                 if try_trans_ineq (acc, row) then goals_first := true;
                 try_cands ~ordered cands in
             try_cands ~ordered cands;
             if VarSet.exists universal_nonparam w_fvs
                && NumEnv.use_joint_fit env then (
               let upper = projected_goal_bounds env ~cmp_v ~hidden:universal_nonparam
                   ~eqn:d_eqn' ~ineqn:d_ineqn' w in
               (match upper with
                | [left; right] -> try_trans_a (Subopti_w (left, right))
                | _ -> ());
               List.iter (fun bound -> try_trans_a (Leq_w bound)) upper)
           | _ ->
             (match a0 with
              | Subopti_w pair -> try_dominance pair; try_input_bound pair
              | _ -> ());
             try_trans_a ~source_ext:true a0;
             laziter
               (fun tr ->
                  if not (zero_p tr) then
                    try_trans_a ~source_ext:true (trans_w_atom ~cmp_v tr a0)) eq_trs;
             (match a0 with
              | Subopti_w pair ->
                if try_projected_subopti env ~spend_first ~cmp_v ~qcmp_v ~uni_v ~bvs
                     ~eqs_acc0 ~d_eqn' ~d_ineqn'
                     ~try_trans_a:(try_trans_a ~source_ext:true) pair then (
                  passes := true;
                  loop validation ~new_trs eq_trs eqs_acc0 ineqs_acc0 optis_acc suboptis_acc
                    src_optis0 src_suboptis0 c0eqn c0ineqn c0optis c0suboptis)
              | _ -> ()));
          if not !passes && not try_redundant then
            match a0 with
            (* Aliases can connect disjoint rows. Only a proof on the
               original branch rules out every rotation (#320). Under a
               shared guard budget an inconclusive proof could spend the
               work needed for the next rotation, so wait for timeout. *)
            | Leq_w _ when Option.is_none env.guard &&
                           c_eqn0 <> [] && d_eqn' <> [] &&
                           ctx.flags.deadcode && Lazy.force no_live_answer ->
              raise No_live_answer
            | _ ->
              raise (Terms.Contradiction
                       (Num_sort, no_pass_msg, None, dummy_loc)) in
      let solved (ans_eqs, ans_ineqs, ans_optis, ans_suboptis,
                  ans_src_optis, ans_src_suboptis, validation) =
        ctx.flags.deadcode <- saved_deadcode;
        (match ctx.retry, !fractional with
         | Some p, Some (_, _, Some fuel) -> p.remaining <- fuel
         | _ -> ());
        JointAbd.Solved
          (((ans_eqs, ans_ineqs, ans_optis, ans_suboptis),
            ans_src_optis, ans_src_suboptis, Ints.add br_id done_ids),
           validation) in
      try
        let goal_vs =
          fvs_sep_w_formula (c_eqn0, c_ineqn0, c_optis0, c_suboptis0) in
        let used_outside_eq =
          let acc_vs =
            fvs_sep_w_formula (unsubst eqs_i, unsolve ineqs_i, optis_i, suboptis_i) in
          VarSet.union shared_br_vars
            (VarSet.union bvs (VarSet.union acc_vs goal_vs)) in
        let discard_vs =
          List.fold_left (fun acc d -> VarSet.union acc (fvs_sep_w_formula d))
            VarSet.empty discard in
        let goal_ex_vs =
          VarSet.filter (fun v -> not (uni_v v) && not (VarSet.mem v bvs))
            goal_vs in
        let can_bind_for_discard u =
          VarSet.exists (fun x ->
              qcmp_v u x = Left_of &&
              (VarSet.mem x discard_vs || VarSet.mem x shared_br_vars))
            goal_ex_vs in
        let eq_tr_src =
          let rec prune eqns =
            let once = ref VarSet.empty and twice = ref VarSet.empty in
            List.iter (fun w ->
                VarSet.iter (fun v ->
                    if VarSet.mem v !once then twice := VarSet.add v !twice
                    else once := VarSet.add v !once) (fvs_w w)) eqns;
            let is_prunable w =
              let wvs = fvs_w w in
              VarSet.exists (fun u ->
                  uni_v u &&
                  not (VarSet.mem u used_outside_eq) &&
                  not (VarSet.mem u !twice) &&
                  not (VarSet.exists (fun v -> v <> u && qcmp_v u v = Left_of) wvs) &&
                  not (can_bind_for_discard u))
                wvs in
            let kept = List.filter (fun w -> not (is_prunable w)) eqns in
            if List.length kept = List.length eqns then eqns
            else prune kept in
          let eqns =
            if VarSet.is_empty rigid_only || MonMap.is_empty rev_sb then d_eqn'
            else
              (* Equations equating an outer [rigid_only] variable to [bvs]
                 were already applied to the goals via [rev_sb]; rotating goals
                 back by them only re-injects outer rigid variables in place of
                 the predicate's own [bvs] parameters. *)
              List.filter (fun w ->
                  VarSet.disjoint (fvs_w w) rigid_only
                  || not (zero_p (subst_w ~cmp_v rev_sb w)))
                d_eqn' in
          prune eqns in
        let has_eq_tr = List.exists (fun (vs, _, _) -> vs <> []) eq_tr_src in
        let max_rot = if has_eq_tr then knobs.abd_rotations else min 1 knobs.abd_rotations in
        for rot = 1 to max_rot do
          let big_k = Array.init (rot - 1) (fun k -> !/(k + 2)) in
          let big_k =
            Array.append big_k (Array.map (fun k -> !/1 // k) big_k) in
          let ks_eq =
            Array.to_list
              (Array.append [|!/1; !/(-1); !/0|]
                 (Array.append
                    big_k
                    (Array.map (fun k -> !/(-1) */ k) big_k))) in
          let ks_eq = laz_of_list ks_eq in
          let new_trs () = List.fold_left (add_tr ks_eq) (laz_single zero) eq_tr_src in
          try
            loop validation ~new_trs (new_trs ()) eqs_i ineqs_i optis_i suboptis_i
              src_optis_i src_suboptis_i c_eqn0 c_ineqn0 c_optis0 c_suboptis0
          with Terms.Contradiction _ | No_integer -> ()
        done;
        if knobs.abd_rotations > 0 && knobs.abd_prune_at > 1 && c_eqn0 <> [] &&
           not (MonMap.is_empty d_eqs0) && NumEnv.use_affine_fit env then (
          let try_fits fit =
            let fitted = fit ~spend_first ~cmp_v samples d_eqs0 c_eqn0 in
            if not (WSet.is_empty fitted) then
              let new_trs () = laz_of_list (WSet.elements fitted) in
              try loop validation ~new_trs (new_trs ()) eqs_i ineqs_i optis_i suboptis_i
                  src_optis_i src_suboptis_i c_eqn0 c_ineqn0 c_optis0 c_suboptis0
              with Terms.Contradiction _ | No_integer -> () in
          try_fits sample_rotations;
          if NumEnv.use_joint_fit env then try_fits (joint_sample_rotations env));
        Option.iter (fun (first, _, _) -> raise (Result first)) !fractional;
        ctx.flags.deadcode <- saved_deadcode || ctx.flags.deadcode;
        JointAbd.Unsolved
      with
      | Result answer -> solved answer
      | (Timeout | No_live_answer | Projection_limit _
        | NumEnv.Candidates_exhausted | NumEnv.Retry_exhausted) as stop ->
        (match !fractional with
         | Some (first, _, _) -> solved first
         | None -> raise stop) in
    if not (env.strategy_enabled Hidden_witness_bounds) then
      run_premise base_premise
    else
      let hidden_witness v =
        uni_v v && not (VarSet.mem v bvs) && not (VarSet.mem v rigid_params) in
      let saved_retry_fuel = Option.map (fun (p : NumEnv.retry_pool) -> p.remaining) ctx.retry in
      let complete () =
        match complete_hidden_witness_bounds ~spend_first ~cmp_v ~hidden_witness
                ~d_ineqs d_ineqs0 with
        | [] -> None
        | extra_d_ineqn ->
          let hwb_limit = min knobs.search_max_rows witness_max_rows in
          let hwb_charge =
            NumEnv.charge_guard_rows env
              (NumEnv.counted_row_charge env hwb_limit
                 ~on_limit:(fun used ->
                     env.on_event
                       (NumEnv.Limit { check = "abd_simple.solve"; used; limit = hwb_limit }))) in
          let { state = (d_eqs1, d_ineqs1, _, _); implicits = d_implicits1; _ } =
            solve_get_eqn ~use_quants:Ignore_viol
              ~charge:hwb_charge
              ~eqs:d_eqs0 ~eqs':MonMap.empty ~ineqs:d_ineqs0
              ~eqn:[] ~ineqn:extra_d_ineqn
              ~optis:[] ~suboptis:[] ~cnj:[] ~cmp_v ~cmp_w uni_v in
          Some (d_eqs1, d_ineqs1, complete_ineqs ~cmp_v d_ineqs1,
                d_implicits1 @ d_implicits,
                extra_d_ineqn @ d_ineqn, extra_d_ineqn @ d_ineqn') in
      let try_completed () =
        match NumEnv.with_guard_probe env Hidden_witness_bounds complete with
        | None -> JointAbd.Unsolved
        | Some completed ->
          NumEnv.strategy_mark env Hidden_witness_bounds;
          run_premise completed in
      match try_completed () with
      | (JointAbd.Solved _ | JointAbd.Out_of_budget) as answer -> answer
      | JointAbd.Unsolved
      | exception (Terms.Contradiction _ | Projection_limit _
                  | NumEnv.Candidates_exhausted | NumEnv.Retry_exhausted) ->
        (* A step timeout must reach the handler below. Otherwise a failed
           retry can turn it into a conclusive refusal. The shared guard
           budget counts failed probes too (#472). *)
        candidates := 0;
        ctx.flags.deadcode <- false;
        (match ctx.retry, saved_retry_fuel with
         | Some p, Some v -> p.remaining <- v
         | _ -> ());
        run_premise base_premise
  with
  | No_live_answer | Terms.Contradiction _ ->
    ctx.flags.deadcode <- saved_deadcode || ctx.flags.deadcode;
    JointAbd.Unsolved
  | NumEnv.Candidates_exhausted ->
    ctx.flags.deadcode <- saved_deadcode || ctx.flags.deadcode;
    ctx.flags.num_candidates <- true;
    env.on_event (NumEnv.Limit { check = "abd_simple.candidates"; used = !candidates; limit });
    JointAbd.Out_of_budget
  | Timeout ->
    let hit_deadcode = ctx.flags.deadcode in
    ctx.flags.deadcode <- saved_deadcode || hit_deadcode;
    if not (hit_deadcode && Lazy.force no_live_answer) then (
      ctx.flags.num_timeout <- true;
      JointAbd.Out_of_budget)
    else
      JointAbd.Unsolved
  | exn ->
    ctx.flags.deadcode <- saved_deadcode || ctx.flags.deadcode;
    raise exn
