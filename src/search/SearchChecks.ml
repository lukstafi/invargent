(** Native post-convergence and recursive-guard numeric checks (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Defs
open Terms
open Aux

let hidden_extremum_budget = 12
let default_hidden_extremum_rows = 20_000
let hidden_extremum_budget_msg =
  "Too many min/max requirements on hidden indices to verify"

(* Explicit iteration and numeric budget stops; term-abduction step timeouts
   are excluded because discarding the only valid type can spin term search. *)
let is_solver_limit (flags : Defs.solver_flags) = function
  | NoAnswer (Type_sort, "Answers do not converge", _, _) -> true
  | NoAnswer (Num_sort, msg, _, _) ->
    msg = NumLogic.abd_projection_limit_msg
    || msg = NumLogic.case_split_limit_msg
    || msg = NumDefs.guard_search_limit_msg
    || msg = NumDefs.guard_projection_limit_msg
    || (msg = "numerical abduction failed"
        && (flags.num_timeout || flags.num_candidates || flags.num_fail))
  | Contradiction (Num_sort, msg, _, _) -> msg = hidden_extremum_budget_msg
  | _ -> false

let allow_fractional (brs : Problem.raw_branch list) =
  let written_frac =
    Aux.concat_map (fun (br : Problem.raw_branch) ->
        Aux.map_some (function
            | A (Num_atom ((NumDefs.Eq _ | NumDefs.Leq _) as a))
              when not (NumDefs.is_integral_atom a) -> Some a
            | _ -> None)
          (br.prem @ br.concl))
      brs in
  if written_frac = [] then fun _ -> false
  else fun a -> List.exists (NumDefs.eq_atom a) written_frac

type export = {
  owner : var_name;
  guard : NumDefs.formula;
  instantiated : NumDefs.formula;
  refusal : exn;
}

type extremum_check =
  | Covered of NumDefs.formula option
  | Export of export

(* Reject a recursive predicate whose unconditionally reached self-calls leave
   the recession cone of its unconditional linear guards. Only equations forced
   by the original branches are used, never tentative aliases from [sol1]. *)
let check_recursive_guards (q : Quantifier.t) chi_rec
    (branches : Problem.raw_branch list) (preds : Problem.Pred.t list) =
  preserving_fresh_ids @@ fun () ->
  let max_rows = 4096 in
  let rec template_of_typ slots = function
    | TVar v when is_numeric_sort (var_sort v) ->
      let s = fresh_var (var_sort v) in
      slots := s :: !slots;
      TVar s
    | Alien (Num_term t) ->
      let s = fresh_var (NumDefs.term_sort t) in
      slots := s :: !slots;
      TVar s
    | TVar v when var_sort v = Order_sort ->
      TVar (fresh_var Order_sort)
    | Alien (Order_term _) ->
      TVar (fresh_var Order_sort)
    | TVar v when var_sort v = Lattice_sort ->
      TVar (fresh_var Lattice_sort)
    | Alien (Lattice_term _) ->
      TVar (fresh_var Lattice_sort)
    | TVar _ ->
      TVar (fresh_typ_var ())
    | TCons (c, args) ->
      TCons (c, List.map (template_of_typ slots) args)
    | Fun (t1, t2) ->
      Fun (template_of_typ slots t1, template_of_typ slots t2) in
  let instantiate_template ty =
    let slots = ref [] in
    let ty = template_of_typ slots ty in
    ty, List.rev !slots in
  let check_chi chi_id =
    if not (Hashtbl.mem chi_rec chi_id) then () else
    let b = match List.filter (not % q.positive_b) (q.find_b chi_id) with
      | [b] -> b
      | _ -> raise Exit in
    let b_root = VarSet.singleton b in
    let candidates = map_some (fun (br : Problem.raw_branch) ->
        let prem = br.prem and concl = br.concl in
        let has_self = List.exists (function
            | PredVarU (i, TVar v, _) -> i = chi_id && v = b
            | _ -> false) prem in
        let plain_prem = List.for_all (function
            | PredVarU (i, TVar v, _) -> i = chi_id && v = b
            | PredVarU _ | PredVarB _ | A (Order_atom _) | CFalse _ -> false
            | _ -> true) prem in
        if not (has_self && plain_prem) then None else
        let extra_prem = List.filter (function
            | PredVarU (i, TVar v, _) when i = chi_id && v = b -> false
            | NotEx _ -> false
            | _ -> true) prem in
        Some (extra_prem, concl)) branches in
    let q_protect protected =
      let cmp_v v1 v2 =
        let c1 = VarSet.mem v1 protected and c2 = VarSet.mem v2 protected in
        if c1 && c2 then Same_quant
        else if c1 then Left_of
        else if c2 then Right_of
        else q.op.Defs.cmp_v v1 v2 in
      { q.op with cmp_v } in
    let non_pred_atoms = List.filter (function
        | PredVarU _ | PredVarB _ | NotEx _ -> false
        | _ -> true) in
    let unify_state raw_atoms =
      let u =
        try unify ~use_quants:false (q_protect b_root) raw_atoms
        with Contradiction _ -> raise Exit in
      if u.cnj_ord <> [] || u.cnj_lat <> [] then raise Exit;
      match NumLogic.satisfiable ~max_rows u.cnj_num with
      | Left _ -> raise Exit
      | Right num_state ->
        let protected =
          VarMap.fold (fun v (t, _) acc ->
              VarSet.add v (VarSet.union (fvs_typ t) acc))
            u.cnj_typ (VarSet.union b_root (NumDefs.fvs_formula u.cnj_num)) in
        u.cnj_typ, u.cnj_num, num_state, protected in
    let rec fixpoint accepted pending raw_atoms ty_sb num_cn num_state protected =
      let newly_accepted, still_pending = List.partition (fun (extra_prem, _) ->
          try
            let u = unify ~use_quants:false (q_protect protected)
                (subst_formula ty_sb extra_prem) in
            if u.cnj_ord <> [] || u.cnj_lat <> [] then false
            else if VarMap.exists (fun v _ -> VarSet.mem v protected) u.cnj_typ then false
            else
              let residual = NumQuery.residual_premise_guards ~protected u.cnj_num in
              residual = [] || NumLogic.implies_cnj ~max_rows num_state residual
          with Contradiction _ | NumLogic.Projection_limit _ -> false) pending in
      if newly_accepted = [] then accepted, raw_atoms, ty_sb, num_cn else
      let more_atoms = concat_map (fun (extra_prem, concl) ->
          extra_prem @ non_pred_atoms concl) newly_accepted in
      let raw_atoms = more_atoms @ raw_atoms in
      let ty_sb, num_cn, num_state, protected = unify_state raw_atoms in
      fixpoint (newly_accepted @ accepted) still_pending raw_atoms ty_sb num_cn num_state protected in
    let uncond, guarded = List.partition (fun (extra_prem, _) -> extra_prem = []) candidates in
    if uncond = [] then () else
    let seed_atoms = concat_map (fun (_, concl) -> non_pred_atoms concl) uncond in
    let ty_sb0, num_cn0, num_state0, protected0 = unify_state seed_atoms in
    let accepted, raw_atoms, ty_sb, guard_num =
      fixpoint uncond guarded seed_atoms ty_sb0 num_cn0 num_state0 protected0 in
    let guard_linear = NumLogic.linear_atoms guard_num in
    if guard_linear = [] then () else
    let b_ty = subst_typ ty_sb (TVar b) in
    let from_ty, slots_from = instantiate_template b_ty in
    if slots_from = [] then () else
    let from_eq = Eqty (TVar b, from_ty, dummy_loc) in
    let guard_with_slots =
      match
        try Some (unify ~use_quants:false (q_protect b_root) (from_eq :: raw_atoms))
        with Contradiction _ -> None
      with
      | None -> raise Exit
      | Some u -> NumLogic.linear_atoms u.cnj_num in
    List.iter (fun (_, concl) ->
        List.iter (function
            | PredVarU (i, TVar b', pred_loc) when i = chi_id && b' <> b ->
              let to_ty, slots_to = instantiate_template b_ty in
              let params = List.combine slots_from slots_to in
              let to_eq = Eqty (TVar b', to_ty, dummy_loc) in
              (match
                 try Some (unify ~use_quants:false (q_protect b_root)
                             (to_eq :: from_eq :: raw_atoms))
                 with Contradiction _ -> None
               with
               | None -> ()
               | Some u ->
                 match NumQuery.refutes_recursive_step ~max_rows ~params
                         ~guard:guard_with_slots u.cnj_num with
                 | None -> ()
                 | Some conflict_loc ->
                   let eq_locs = map_some (function
                       | Eqty (TVar v, _, lc) when v = b' -> Some lc
                       | Eqty (_, TVar v, lc) when v = b' -> Some lc
                       | _ -> None) concl in
                   let call_loc =
                     match find_map (fun lc -> match lc.call_guards with
                         | ((beg_pos, end_pos), _) :: _ -> Some (make_loc beg_pos end_pos)
                         | [] -> None) eq_locs with
                     | Some lc -> lc
                     | None ->
                       match List.find_opt (fun lc -> lc <> dummy_loc) eq_locs with
                       | Some lc -> lc
                       | None -> pred_loc in
                   let origins =
                     let raw = match conflict_loc.call_guards with
                       | _ :: _ -> List.map snd conflict_loc.call_guards
                       | [] ->
                         if conflict_loc = dummy_loc then []
                         else [Some (conflict_loc.beg_pos, conflict_loc.end_pos)] in
                     match List.filter ((<>) None) raw with
                     | _ :: _ as known -> unique_sorted known
                     | [] -> [None] in
                   let loc =
                     if call_loc = dummy_loc then conflict_loc else
                     let use = call_loc.beg_pos, call_loc.end_pos in
                     { call_loc with
                       call_guards = List.map (fun origin -> use, origin) origins } in
                   raise (Contradiction (Num_sort,
                       "Recursive call leaves the guard domain", None, loc)))
            | _ -> ()) concl) accepted in
  List.iter (fun pred ->
      try check_chi (Problem.Pred.id pred)
      with Exit | NumLogic.Projection_limit _ -> ()) preds

let check_rigid_inhabited ~max_rows loc phi =
  (match List.find_opt (function CFalse _ -> true | _ -> false) phi with
   | Some (CFalse lc) ->
     raise (Contradiction (Type_sort, "The written precondition is false", None, lc))
   | _ -> ());
  let sep = Terms.unify ~use_quants:false empty_q phi in
  if sep.cnj_num <> [] then
    NumQuery.check_num_inhabited ~max_rows loc sep.cnj_num;
  if sep.cnj_ord <> [] then
    ignore (OrderLogic.satisfiable_exn (OrderDefs.current_order ()) sep.cnj_ord);
  if sep.cnj_lat <> [] then
    ignore (LatticeLogic.satisfiable_exn (LatticeDefs.current_lattice ()) sep.cnj_lat);
  sep

let check_rigid_branches (q : Quantifier.t) ~max_rows ~brs ~rol ~sol residual =
    let is_uni v = q.op.uni_v v in
    let ex_fvs_atom a = VarSet.filter (fun v -> not (is_uni v)) (fvs_atom a) in
    let usable_res =
      List.filter (function
          | PredVarU _ | PredVarB _ | NotEx _ | RetType _ | CFalse _ -> false
          | _ -> true)
        residual in
    let pull_ex_residual seed =
      let rec expand vs =
        let vs' =
          List.fold_left (fun acc a ->
              let a_ex = ex_fvs_atom a in
              if VarSet.is_empty (VarSet.inter acc a_ex) then acc
              else VarSet.union acc a_ex)
            vs usable_res in
        if VarSet.cardinal vs' = VarSet.cardinal vs then vs else expand vs' in
      let reach = expand seed in
      if VarSet.is_empty reach then []
      else
        List.filter (fun a -> not (VarSet.is_empty (VarSet.inter reach (ex_fvs_atom a))))
          usable_res in
    let is_linear_num = function
      | (NumDefs.Eq _ | NumDefs.Leq _) as a -> not (NumDefs.is_nonlinear_atom a)
      | NumDefs.Opti _ | NumDefs.Subopti _ -> false in
    (* Eliminate existential [Num_sort] variables before existential [Int_sort]
       variables, and both before universals, so constrained real existential
       witnesses project completely onto the remaining integer witnesses and
       universal parameters. *)
    let num_cmp_v v1 v2 =
      if v1 = v2 then 0
      else
        let u1 = is_uni v1 and u2 = is_uni v2 in
        if u1 <> u2 then (if u1 then 1 else -1)
        else if not u1 then
          let n1 = var_sort v1 = Num_sort and n2 = var_sort v2 = Num_sort in
          if n1 <> n2 then (if n1 then -1 else 1)
          else compare v1 v2
        else compare v1 v2 in
    let num_cmp_w = NumLogic.order_rows num_cmp_v in
    let charge = NumLogic.row_charge (Some max_rows) in
    let check_int_divisibility ~lin_prem ~lin_concl =
      if lin_concl = [] then ()
      else
        let eqs, ineqs, _, _ =
          try
            NumLogic.solve ~round_int:true ~charge ~cnj:(lin_prem @ lin_concl)
              ~cmp_v:num_cmp_v ~cmp_w:num_cmp_w (fun _ -> false)
          with NumDefs.Projection_limit _ ->
            raise (NoAnswer (Num_sort, "Residual numeric constraint exceeded projection limit",
                             None, Terms.formula_loc (NumLogic.formula_of_sort lin_concl))) in
        (* Eliminate [Num_sort] variables before [Int_sort] ones when solving
           [lin_prem] so real parameters pinned to integer expressions (such as
           [x = n] or [x <= n /\ n <= x]) simplify directly to integer forms. *)
        let prem_cmp_v v1 v2 =
          if v1 = v2 then 0
          else
            let n1 = var_sort v1 = Num_sort and n2 = var_sort v2 = Num_sort in
            if n1 <> n2 then (if n1 then -1 else 1)
            else
              let u1 = is_uni v1 and u2 = is_uni v2 in
              if u1 <> u2 then (if u1 then 1 else -1)
              else compare v1 v2 in
        let prem_cmp_w = NumLogic.order_rows prem_cmp_v in
        let prem_eqs, prem_ineqs, _, _ =
          try
            NumLogic.solve ~round_int:true ~charge ~cnj:lin_prem
              ~cmp_v:prem_cmp_v ~cmp_w:prem_cmp_w (fun _ -> false)
          with NumDefs.Projection_limit _ ->
            raise (NoAnswer (Num_sort, "Branch numeric premise exceeded projection limit",
                             None, Terms.formula_loc (NumLogic.formula_of_sort lin_prem))) in
        let simplify_w w =
          NumLogic.subst_w ~cmp_v:prem_cmp_v prem_eqs
            (NumLogic.norm_w ~cmp_v:prem_cmp_v w) in
        let all_int_w (mons, _, _) =
          List.for_all (function
              | ([v], _) -> var_sort v = Int_sort
              | _ -> false)
            mons in
        let lcm_big a b =
          if Big_int.eq_big_int a Big_int.zero_big_int then b
          else if Big_int.eq_big_int b Big_int.zero_big_int then a
          else
            Big_int.mult_big_int
              (Big_int.div_big_int a (Big_int.gcd_big_int a b)) b in
        (* An interval [[w_l, w_r]] admits no integer at a premise point iff
           some integer [q] satisfies [q < w_l /\ w_r < q + 1]. When both bounds
           simplify to pure [Int_sort] forms, clearing denominators by [d] gives
           the exact closed integer query [d*q + 1 <= d*w_l /\ d*w_r <= d*q + d - 1].
           When any [Num_sort] variable remains, eliminate all [Num_sort]
           variables by mixed strict/closed Fourier-Motzkin projection, tighten
           the resulting pure-integer rows with [round_integer_row], and test
           integer feasibility. *)
        let check_interval_gap ~w_l ~w_r lc =
          let w_l' = simplify_w w_l in
          let w_r' = simplify_w w_r in
          if all_int_w w_l' && all_int_w w_r' then (
            let d_l = Num.big_int_of_num (NumLogic.denom_w w_l') in
            let d_r = Num.big_int_of_num (NumLogic.denom_w w_r') in
            let d = Num.num_of_big_int (lcm_big d_l d_r) in
            if Num.gt_num d (Num.Int 1) then (
              let ce_exists =
                try
                  let d_l_t = NumLogic.expand_w (NumLogic.mult d w_l') in
                  let d_u_t = NumLogic.expand_w (NumLogic.mult d w_r') in
                  let q_v = fresh_var Int_sort in
                  let d_q = NumLogic.expand_mon_term d [q_v] in
                  let d_m1 = NumLogic.expand_w ([], Num.sub_num d (Num.Int 1), lc) in
                  let ce =
                    NumDefs.Leq (NumDefs.add d_q (NumDefs.Cst (1, 1)), d_l_t, lc)
                    :: NumDefs.Leq (d_u_t, NumDefs.add d_q d_m1, lc)
                    :: lin_prem in
                  NumLogic.satisfiable_sorted_charged ~charge ~on_limit:true ce
                with Failure _ | NumDefs.Projection_limit _ -> true in
              if ce_exists then
                raise (NoAnswer (Num_sort,
                                 "Residual integer divisibility constraint not implied by branch premise",
                                 None, lc))))
          else (
            let ce_exists =
              try
                let q_v = fresh_var Int_sort in
                let q_w = ([[q_v], Num.Int 1], Num.Int 0, lc) in
                let q_lt_l = NumLogic.diff ~cmp_v:prem_cmp_v q_w w_l' in
                let r_lt_qp1 =
                  NumLogic.diff ~cmp_v:prem_cmp_v w_r'
                    (NumLogic.sum_w ~cmp_v:prem_cmp_v q_w ([], Num.Int 1, lc)) in
                let init_rows =
                  (true, q_lt_l) :: (true, r_lt_qp1)
                  :: List.map (fun w -> (false, NumLogic.norm_w ~cmp_v:prem_cmp_v w))
                       (NumLogic.unsolve prem_ineqs) in
                let add_row acc (s, (mons, cst, wlc)) =
                  if mons = [] then (
                    if (s && Num.ge_num cst (Num.Int 0))
                       || (not s && Num.gt_num cst (Num.Int 0))
                    then raise (Contradiction (Num_sort, "No integer gap counterexample", None, wlc))
                    else acc)
                  else
                    NumLogic.CombMap.update mons (function
                        | None -> Some (s, cst, wlc)
                        | Some (s0, cst0, lc0) ->
                          let cmp = Num.compare_num cst cst0 in
                          if cmp > 0 || (cmp = 0 && s && not s0) then Some (s, cst, wlc)
                          else Some (s0, cst0, lc0))
                      acc in
                let rows_of_map m =
                  NumLogic.CombMap.fold (fun mons (s, cst, wlc) acc ->
                      (s, (mons, cst, wlc)) :: acc)
                    m [] in
                let normalize_rows rs =
                  rows_of_map (List.fold_left add_row NumLogic.CombMap.empty rs) in
                let elim_num_var rs x =
                  let pos, neg, zero =
                    List.fold_left (fun (p, n, z) (s, (mons, _, _ as w)) ->
                        match List.assoc_opt [x] mons with
                        | None -> (p, n, (s, w) :: z)
                        | Some c when Num.gt_num c (Num.Int 0) ->
                          let w' = NumLogic.mult (Num.div_num (Num.Int 1) c) w in
                          ((s, w') :: p, n, z)
                        | Some c ->
                          let w' = NumLogic.mult (Num.div_num (Num.Int (-1)) c) w in
                          (p, (s, w') :: n, z))
                      ([], [], []) rs in
                  charge (List.length pos * List.length neg);
                  let acc = List.fold_left add_row NumLogic.CombMap.empty zero in
                  let acc =
                    List.fold_left (fun acc (s_n, w_n) ->
                        List.fold_left (fun acc (s_p, w_p) ->
                            let w' = NumLogic.sum_w ~cmp_v:prem_cmp_v w_n w_p in
                            add_row acc (s_n || s_p, w'))
                          acc pos)
                      acc neg in
                  rows_of_map acc in
                let init_rows = normalize_rows init_rows in
                let num_vars =
                  List.fold_left (fun acc (_, w) ->
                      VarSet.union acc
                        (VarSet.filter (fun v -> var_sort v = Num_sort) (NumLogic.fvs_w w)))
                    VarSet.empty init_rows in
                let int_rows =
                  VarSet.fold (fun x rs -> elim_num_var rs x) num_vars init_rows in
                let int_ineqs =
                  List.map (fun (s, (_, _, wlc as w)) ->
                      let w_closed = NumLogic.round_integer_row ~strict:s w in
                      NumDefs.Leq (NumLogic.expand_w w_closed, NumDefs.Cst (0, 1), wlc))
                    int_rows in
                let prem_int_eqs =
                  NumDefs.MonMap.fold (fun m (_, _, elc as ew) acc ->
                      match NumDefs.Mon.as_var m with
                      | Some v when var_sort v = Int_sort ->
                        NumDefs.Eq (NumLogic.expand_mon_term (Num.Int 1) m,
                                    NumLogic.expand_w ew, elc) :: acc
                      | _ -> acc)
                    prem_eqs [] in
                NumLogic.satisfiable_sorted_charged ~charge ~on_limit:true
                  (prem_int_eqs @ int_ineqs)
              with
              | Contradiction _ -> false
              | Failure _ | NumDefs.Projection_limit _ -> true in
            if ce_exists then
              raise (NoAnswer (Num_sort,
                               "Residual integer divisibility constraint not implied by branch premise",
                               None, lc))) in
        (* Decouple all existential [Int_sort] equations [A * e = w(u)] by
           unimodular integer row/column elimination (Smith/block-diagonal
           normal form) so coupled congruences sharing an existential integer
           (such as [2*k - l = n /\ 2*j - l = n + 1]) reduce to independent
           divisibility obligations [s_i * e'_i = w'_i(u)]. *)
        let coupled_rows = ref [] in
        NumDefs.MonMap.iter (fun m (mons, cst, lc) ->
            match NumDefs.Mon.as_var m with
            | Some k when not (is_uni k) && var_sort k = Int_sort ->
              if List.for_all (function ([_], _) -> true | _ -> false) mons then (
                let uni_mons, ex_mons =
                  List.partition (function
                      | ([v], _) -> is_uni v
                      | _ -> false)
                    mons in
                if List.for_all (function
                    | ([v], _) -> var_sort v = Int_sort
                    | _ -> false) ex_mons
                then (
                  let w_uni = uni_mons, cst, lc in
                  if ex_mons = [] then
                    check_interval_gap ~w_l:w_uni ~w_r:w_uni lc
                  else (
                    let d_ex = NumLogic.denom_w (ex_mons, Num.Int 0, lc) in
                    let coeffs =
                      (k, Num.big_int_of_num d_ex)
                      :: List.map (function
                          | ([v], c) ->
                            v, Big_int.minus_big_int
                                 (Num.big_int_of_num (Num.mult_num d_ex c))
                          | _ -> assert false)
                        ex_mons in
                    let rhs_w = simplify_w (NumLogic.mult d_ex w_uni) in
                    coupled_rows := (coeffs, rhs_w, lc) :: !coupled_rows;
                    (* If [k = c * l + w_uni] links [k] to a single bounded
                       existential integer [l] with fractional [c], project
                       [l]'s universal bounds onto [k]. *)
                    (match ex_mons with
                     | [([l], c)] when not (Num.is_integer_num c) ->
                       (match NumDefs.MonMap.find_opt [l] ineqs with
                        | None -> ()
                        | Some (wl_l, wr_l) ->
                          let all_uni_lin ms =
                            List.for_all (function ([v], _) -> is_uni v | _ -> false) ms in
                          let w_uni_p = simplify_w w_uni in
                          let project_b (ms, c_b, lc_b) =
                            NumLogic.sum_w ~cmp_v:prem_cmp_v
                              (NumLogic.mult c (simplify_w (ms, c_b, lc_b))) w_uni_p in
                          NumLogic.CombMap.iter (fun ms_l (c_l, lc_l) ->
                              if all_uni_lin ms_l then
                                NumLogic.CombMap.iter (fun ms_r (c_r, _lc_r) ->
                                    if all_uni_lin ms_r then
                                      let b_l = project_b (ms_l, c_l, lc_l) in
                                      let b_r = project_b (ms_r, c_r, lc_l) in
                                      if Num.gt_num c (Num.Int 0) then
                                        check_interval_gap ~w_l:b_l ~w_r:b_r lc
                                      else
                                        check_interval_gap ~w_l:b_r ~w_r:b_l lc)
                                  wr_l)
                            wl_l)
                     | _ -> ()))))
            | _ -> ())
          eqs;
        (match List.rev !coupled_rows with
         | [] -> ()
         | rows ->
           let col_tbl = Hashtbl.create 16 in
           let col_idx v =
             match Hashtbl.find_opt col_tbl v with
             | Some i -> i
             | None ->
               let i = Hashtbl.length col_tbl in
               Hashtbl.add col_tbl v i; i in
           List.iter (fun (cs, _, _) ->
               List.iter (fun (v, _) -> ignore (col_idx v)) cs)
             rows;
           let r = List.length rows and m = Hashtbl.length col_tbl in
           let mat = Array.make_matrix r m Big_int.zero_big_int in
           let rhs = Array.make r ([], Num.Int 0, dummy_loc) in
           let locs = Array.make r dummy_loc in
           List.iteri (fun i (cs, w, lc) ->
               List.iter (fun (v, c) -> mat.(i).(col_idx v) <- c) cs;
               rhs.(i) <- w;
               locs.(i) <- lc)
             rows;
           let is_zero x = Big_int.eq_big_int x Big_int.zero_big_int in
           let swap_rows i j =
             if i <> j then (
               let t = mat.(i) in mat.(i) <- mat.(j); mat.(j) <- t;
               let tr = rhs.(i) in rhs.(i) <- rhs.(j); rhs.(j) <- tr;
               let tl = locs.(i) in locs.(i) <- locs.(j); locs.(j) <- tl) in
           let swap_cols c1 c2 =
             if c1 <> c2 then
               for i = 0 to r - 1 do
                 let t = mat.(i).(c1) in
                 mat.(i).(c1) <- mat.(i).(c2);
                 mat.(i).(c2) <- t
               done in
           let negate_row i =
             for j = 0 to m - 1 do
               mat.(i).(j) <- Big_int.minus_big_int mat.(i).(j)
             done;
             rhs.(i) <- NumLogic.mult (Num.Int (-1)) rhs.(i) in
           let add_row_mult i j q =
             if not (is_zero q) then (
               for c = 0 to m - 1 do
                 mat.(j).(c) <- Big_int.add_big_int mat.(j).(c)
                                  (Big_int.mult_big_int q mat.(i).(c))
               done;
               rhs.(j) <- NumLogic.sum_w ~cmp_v:prem_cmp_v rhs.(j)
                            (NumLogic.mult (Num.num_of_big_int q) rhs.(i))) in
           let add_col_mult c1 c2 q =
             if not (is_zero q) then
               for i = 0 to r - 1 do
                 mat.(i).(c2) <- Big_int.add_big_int mat.(i).(c2)
                                   (Big_int.mult_big_int q mat.(i).(c1))
               done in
           let lim = min r m in
           (try
              for piv = 0 to lim - 1 do
                let rec step () =
                  let best = ref None in
                  for i = piv to r - 1 do
                    for j = piv to m - 1 do
                      let v = mat.(i).(j) in
                      if not (is_zero v) then (
                        let av = Big_int.abs_big_int v in
                        match !best with
                        | Some (_, _, bv) when Big_int.ge_big_int av bv -> ()
                        | _ -> best := Some (i, j, av))
                    done
                  done;
                  match !best with
                  | None -> ()
                  | Some (bi, bj, _) ->
                    charge 1;
                    swap_rows piv bi;
                    swap_cols piv bj;
                    if Big_int.lt_big_int mat.(piv).(piv) Big_int.zero_big_int then
                      negate_row piv;
                    let p = mat.(piv).(piv) in
                    let cleared = ref true in
                    for i = piv + 1 to r - 1 do
                      if not (is_zero mat.(i).(piv)) then (
                        let q, rem = Big_int.quomod_big_int mat.(i).(piv) p in
                        add_row_mult piv i (Big_int.minus_big_int q);
                        if not (is_zero rem) then cleared := false)
                    done;
                    for j = piv + 1 to m - 1 do
                      if not (is_zero mat.(piv).(j)) then (
                        let q, rem = Big_int.quomod_big_int mat.(piv).(j) p in
                        add_col_mult piv j (Big_int.minus_big_int q);
                        if not (is_zero rem) then cleared := false)
                    done;
                    if not !cleared then step () in
                step ()
              done
            with NumDefs.Projection_limit _ ->
              raise (NoAnswer (Num_sort,
                               "Coupled integer divisibility check exceeded row budget",
                               None, locs.(0))));
           for piv = 0 to lim - 1 do
             let s = Big_int.abs_big_int mat.(piv).(piv) in
             if not (is_zero s) then (
               let w_div =
                 NumLogic.mult (Num.div_num (Num.Int 1) (Num.num_of_big_int s))
                   rhs.(piv) in
               check_interval_gap ~w_l:w_div ~w_r:w_div locs.(piv))
           done);
        let same_mons_list m1 m2 =
          List.length m1 = List.length m2
          && List.for_all2 (fun (a, ca) (b, cb) -> a = b && Num.eq_num ca cb) m1 m2 in
        NumDefs.MonMap.iter (fun m (wl, wr) ->
            match NumDefs.Mon.as_var m with
            | Some k when not (is_uni k) && var_sort k = Int_sort ->
              let all_linear mons =
                List.for_all (function ([_], _) -> true | _ -> false) mons in
              NumLogic.CombMap.iter (fun mons_l (cst_l, lc_l) ->
                  if all_linear mons_l then
                    let uni_l, ex_l =
                      List.partition (function ([v], _) -> is_uni v | _ -> false) mons_l in
                    if List.for_all (function ([v], _) -> var_sort v = Int_sort | _ -> false) ex_l then
                      NumLogic.CombMap.iter (fun mons_r (cst_r, _lc_r) ->
                          if all_linear mons_r then
                            let uni_r, ex_r =
                              List.partition (function ([v], _) -> is_uni v | _ -> false) mons_r in
                            if same_mons_list ex_l ex_r then (
                              let d_ex = NumLogic.denom_w (ex_l, Num.Int 0, lc_l) in
                              let w_l = NumLogic.mult d_ex (uni_l, cst_l, lc_l) in
                              let w_r = NumLogic.mult d_ex (uni_r, cst_r, lc_l) in
                              check_interval_gap ~w_l ~w_r lc_l))
                        wr)
                wl
            | _ -> ())
          ineqs in
    List.iter (fun (br : Problem.raw_branch) ->
        let prem0 = Quantifier.sb_formula_pred ~readonly:true q false rol sol br.prem in
        let concl0 = Quantifier.sb_formula_pred ~readonly:true q true rol sol br.concl in
        let prem_ex_seed =
          VarSet.filter (fun v -> not (is_uni v)) (fvs_formula prem0) in
        let pulled_prem = pull_ex_residual prem_ex_seed in
        let prem_full = prem0 @ pulled_prem in
        let concl_ex_seed =
          VarSet.filter (fun v -> not (is_uni v)) (fvs_formula concl0) in
        let pulled_concl = pull_ex_residual concl_ex_seed in
        let all_concl = concl0 @ pulled_concl in
        let sep_prem_opt =
          try Some (Terms.unify ~use_quants:false empty_q prem_full)
          with Contradiction _ -> None in
        match sep_prem_opt with
        | None -> ()
        | Some sep_prem0 ->
          let sep_concl0 =
            Terms.unify ~use_quants:false empty_q
              (subst_formula sep_prem0.cnj_typ all_concl) in
          let ex_ty_sb =
            VarMap.filter (fun v _ -> not (is_uni v)) sep_concl0.cnj_typ in
          let sep_prem, sep_concl =
            if VarMap.is_empty ex_ty_sb then sep_prem0, sep_concl0
            else
              match
                try Some (Terms.unify ~use_quants:false empty_q (subst_formula ex_ty_sb prem_full))
                with Contradiction _ -> None
              with
              | None -> sep_prem0, sep_concl0
              | Some sp ->
                sp, Terms.unify ~use_quants:false empty_q (subst_formula sp.cnj_typ all_concl) in
          let ord_poset = OrderDefs.current_order () in
          let lat_poset = LatticeDefs.current_lattice () in
          let live_prem =
            (sep_prem.cnj_num = []
             || (Aux.is_right (NumLogic.satisfiable ~max_rows sep_prem.cnj_num)
                 && NumLogic.satisfiable_sorted ~max_rows sep_prem.cnj_num))
            && (sep_prem.cnj_ord = []
                || Aux.is_right (OrderLogic.satisfiable ord_poset sep_prem.cnj_ord))
            && (sep_prem.cnj_lat = []
                || Aux.is_right (LatticeLogic.satisfiable lat_poset sep_prem.cnj_lat)) in
          if live_prem then (
            let keep_vars =
              VarSet.filter is_uni
                (VarSet.union
                   (VarSet.union (NumDefs.fvs_formula sep_prem.cnj_num)
                      (NumDefs.fvs_formula sep_concl.cnj_num))
                   (VarSet.union
                      (VarSet.union (OrderDefs.fvs_formula sep_prem.cnj_ord)
                         (OrderDefs.fvs_formula sep_concl.cnj_ord))
                      (VarSet.union (LatticeDefs.fvs_formula sep_prem.cnj_lat)
                         (LatticeDefs.fvs_formula sep_concl.cnj_lat)))) in
            if sep_concl.cnj_ord <> [] then (
              let st_prem = OrderLogic.satisfiable_exn ord_poset sep_prem.cnj_ord in
              let st_concl =
                OrderLogic.satisfiable_exn ord_poset (sep_prem.cnj_ord @ sep_concl.cnj_ord) in
              if not (OrderLogic.implies_projected ~poset:ord_poset ~keep_vars st_prem st_concl)
              then
                raise (NoAnswer (Order_sort,
                                 "Residual order obligation has no witness under branch premise",
                                 None, OrderLogic.formula_loc sep_concl.cnj_ord)));
            if sep_concl.cnj_lat <> [] then (
              let st_prem = LatticeLogic.satisfiable_exn lat_poset sep_prem.cnj_lat in
              let st_concl = LatticeLogic.satisfiable_exn lat_poset sep_concl.cnj_lat in
              if not (LatticeLogic.implies_projected lat_poset ~keep_vars st_prem st_concl)
              then
                raise (NoAnswer (Lattice_sort,
                                 "Residual lattice obligation has no witness under branch premise",
                                 None, LatticeLogic.formula_loc sep_concl.cnj_lat)));
            if sep_concl.cnj_num <> [] then (
              let lin_concl = List.filter is_linear_num sep_concl.cnj_num in
              if lin_concl <> [] then (
                let lin_prem = List.filter is_linear_num sep_prem.cnj_num in
                let prem_extrema =
                  List.filter (function
                      | (NumDefs.Opti _ | NumDefs.Subopti _) as a ->
                        not (NumDefs.is_nonlinear_atom a)
                      | _ -> false)
                    sep_prem.cnj_num in
                try
                  check_int_divisibility ~lin_prem ~lin_concl
                with NoAnswer _ as exn when prem_extrema <> [] ->
                  let arms =
                    try
                      let _, _, optis, suboptis =
                        NumLogic.split_flatten ~cmp_v:num_cmp_v prem_extrema in
                      let arms =
                        NumLogic.choices ~cost:NumLogic.choice_expansion_cost
                          ~charge ~cmp_v:num_cmp_v ~intro_cho_ineq:false
                          optis suboptis in
                      List.map (fun arm ->
                          let arm_atoms =
                            List.map (function
                                | NumLogic.Eq_w (_, _, wlc as w) ->
                                  NumDefs.Eq (NumLogic.expand_w w, NumDefs.Cst (0, 1), wlc)
                                | NumLogic.Leq_w (_, _, wlc as w) ->
                                  NumDefs.Leq (NumLogic.expand_w w, NumDefs.Cst (0, 1), wlc)
                                | NumLogic.Opti_w _ | NumLogic.Subopti_w _ -> assert false)
                              arm in
                          arm_atoms @ lin_prem)
                        arms
                    with Failure _ | NumDefs.Projection_limit _ -> raise exn in
                  List.iter (fun arm_prem ->
                      let arm_live =
                        try
                          Aux.is_right (NumLogic.satisfiable ~max_rows arm_prem)
                          && NumLogic.satisfiable_sorted_charged ~charge ~on_limit:true arm_prem
                        with NumDefs.Projection_limit _ -> true in
                      if arm_live then
                        check_int_divisibility ~lin_prem:arm_prem ~lin_concl)
                    arms))))
      brs

module Make (L : sig val sorts : Sort.packed list end) = struct
  module MS = Sorts.Make (L)

  let owner_predicate (q : Quantifier.t) b =
    PredVarU (q.find_chi b, TVar b, dummy_loc)

  let check_hidden_extrema_num (q : Quantifier.t) ~row_budget ~allow_export
      ~can_export ~rigid_params ~rigid_precond ~written ~(brs : Problem.raw_branch list) ~rol ~sol residual =
    let owners = List.filter (fun b -> not (q.is_chiK (q.find_chi b))) q.negbs in
    let owned b = Hashtbl.find q.b_vs b in
    let params = List.fold_left (fun vs b -> VarSet.union vs (owned b))
        VarSet.empty owners in
    let is_public v = VarSet.mem v params || q.uni_v v in
    let hidden a = VarSet.filter (fun v -> not (is_public v))
        (NumDefs.fvs_atom a) in
    let extremum = function
      | NumDefs.Opti _ | NumDefs.Subopti _ -> true | _ -> false in
    let rec group vs post rest =
      let joined, rest = List.partition
          (fun a -> not (VarSet.is_empty (VarSet.inter vs (hidden a)))) rest in
      if joined = [] then vs, post, rest
      else group (List.fold_left (fun vs a -> VarSet.union vs (hidden a)) vs joined)
          (joined @ post) rest in
    let instance b = Quantifier.sb_atom_pred q false rol sol (owner_predicate q b) in
    let invariant_of bs = (solve ~use_quants:false q.op (concat_map instance bs)).cnj_num in
    let solved_residual = solve ~use_quants:false q.op residual in
    let ty_res = to_formula solved_residual.cnj_typ in
    let residual = solved_residual.cnj_num in
    let align_written b =
      let solved = solve ~use_quants:false q.op (ty_res @ instance b) in
      let shape = subst_typ solved.cnj_typ (TVar b) in
      let interface = fvs_typ shape in
      let keep = VarSet.inter interface (owned b) in
      let pre = match written with
        | Some (id, ty, pre) when id = q.find_chi b ->
          let pre = (solve ~use_quants:false q.op
                       (Eqty (shape, ty, formula_loc pre) :: pre)).cnj_num in
          let _, _, pre = NumLogic.separate_subst q.op ~keep ~apply:true pre in
          pre
        | _ -> [] in
      keep, pre in
    let written_bounds_of =
      let table = Hashtbl.create 2 in
      fun b ->
        match Hashtbl.find_opt table b with
        | Some pre -> pre
        | None ->
          let pre =
            if written = None then []
            else
              try
                let keep, pre = align_written b in
                if pre = [] then []
                else
                  let extra_vs = VarSet.diff (NumDefs.fvs_formula pre) keep in
                  let pre =
                    if VarSet.is_empty extra_vs then pre
                    else
                      let sb = VarSet.fold (fun v m ->
                          VarMap.add v (freshen_var v) m) extra_vs VarMap.empty in
                      List.map (NumDefs.hvsubst_atom sb) pre in
                  (match NumLogic.satisfiable ~max_rows:row_budget
                           (invariant_of [b] @ pre) with
                   | Left _ -> []
                   | Right _ -> pre)
              with Contradiction _ | Not_found | NumLogic.Projection_limit _ -> []
                 | Failure msg when msg = "int_of_big_int" -> [] in
          Hashtbl.add table b pre;
          pre in
    let relevant_written seeds pre =
      let rec collect vs acc rest =
        let joined, rest = List.partition
            (fun a -> not (VarSet.is_empty (VarSet.inter vs (NumDefs.fvs_atom a)))) rest in
        if joined = [] then acc
        else
          let vs = List.fold_left (fun vs a ->
              VarSet.union vs (NumDefs.fvs_atom a)) vs joined in
          collect vs (joined @ acc) rest in
      let conn = collect seeds [] pre in
      if List.length (List.filter extremum conn) > hidden_extremum_budget then
        List.filter (fun a -> not (extremum a)) conn
      else conn in
    let rigid_bounds =
      if VarSet.is_empty rigid_params || rigid_precond = [] then []
      else
        try (solve ~use_quants:false q.op rigid_precond).cnj_num
        with Contradiction _ | NumLogic.Projection_limit _ -> [] in
    let owner_invariant keys =
      let matching = List.filter
          (fun b -> not (VarSet.is_empty (VarSet.inter keys (owned b)))) owners in
      let base = invariant_of matching in
      let seeds = VarSet.union keys (NumDefs.fvs_formula base) in
      let rigid_written =
        if rigid_bounds = [] || VarSet.is_empty (VarSet.inter seeds rigid_params) then []
        else relevant_written seeds rigid_bounds in
      base @ rigid_written @ concat_map (fun b -> relevant_written seeds (written_bounds_of b)) matching in
    let is_num_live prem_num =
      let adm = owner_invariant (NumDefs.fvs_formula prem_num) @ prem_num in
      Aux.is_right (NumLogic.satisfiable adm) in
    let num_eqs = List.filter (function NumDefs.Eq _ -> true | _ -> false) in
    let aliases = num_eqs residual in
    let numeric phi =
      try Some (solve ~use_quants:false q.op phi).cnj_num with Contradiction _ -> None in
    (* Shared lazy branch table preserving [Quantifier.sb_formula_pred] order,
       since [Quantifier.matchup_vars] mutates [q]. *)
    let clauses = lazy (
      let invariant =
        try Some (MS.satisfiable q MS.empty_state (concat_map instance owners))
        with Contradiction _ -> None in
      List.map (fun (br : Problem.raw_branch) ->
          let raw_prem = br.prem and concl = br.concl in
          let prem = Quantifier.sb_formula_pred q false rol sol raw_prem in
          let unconditional =
            match invariant with
            | None -> false
            | Some invariant ->
              try MS.implies q invariant prem
              with Contradiction _ -> false in
          raw_prem, prem, unconditional,
          Quantifier.sb_formula_pred q true rol sol concl) brs) in
    let ty_eqs = List.filter (function Eqty _ -> true | _ -> false) in
    let ty_vars_of a =
      VarSet.filter (fun v -> var_sort v = Type_sort) (fvs_atom a) in
    let outer_concls_of rows raw_prem =
      concat_map (fun (p, _, _, c) ->
          if subformula p raw_prem && not (subformula raw_prem p) then c else []) rows in
    let prem_solved_of rows raw_prem prem =
      try Some (solve ~use_quants:false q.op
                  (ty_res @ ty_eqs (outer_concls_of rows raw_prem) @ prem))
      with Contradiction _ -> None in
    let prem_num_of rows raw_prem prem =
      match prem_solved_of rows raw_prem prem with
      | None -> None
      | Some s -> Some s.cnj_num in
    let anchor_shared_ty ~public_vars new_ty_lists =
      let ty_counts = List.fold_left (fun acc new_ty ->
          let tvs = List.fold_left (fun s a ->
              VarSet.union s (ty_vars_of a)) VarSet.empty new_ty in
          VarSet.fold (fun v m ->
              let n = match VarMap.find_opt v m with Some n -> n | None -> 0 in
              VarMap.add v (n + 1) m) tvs acc)
        VarMap.empty new_ty_lists in
      let needs_anchor a =
        VarSet.exists (fun v ->
            (match VarMap.find_opt v ty_counts with Some n -> n >= 2 | None -> false) ||
            VarSet.exists (fun u -> q.cmp_v v u = Left_of) public_vars)
          (ty_vars_of a) in
      let kept_per_branch = List.map (List.filter needs_anchor) new_ty_lists in
      let kept_all = List.concat kept_per_branch in
      if kept_all = [] then
        Some (VarSet.empty, VarMap.empty, List.map (fun _ -> []) new_ty_lists)
      else
        try
          let base_ty = solved_residual.cnj_typ in
          let solved = solve ~use_quants:false q.op (ty_res @ kept_all) in
          let extra_req = ref VarSet.empty in
          let anchors = ref VarMap.empty in
          let anchored_eqs = VarMap.fold (fun a (t, loc) acc ->
              if VarMap.mem a base_ty then acc
              else
                let num_vs = VarSet.filter
                    (fun v -> is_numeric_sort (var_sort v)) (fvs_typ t) in
                let fresh_sb = VarSet.fold (fun v sb ->
                    let fv = freshen_var v in
                    extra_req := VarSet.add fv !extra_req;
                    anchors := VarMap.add fv a !anchors;
                    VarMap.add v (TVar fv, loc) sb) num_vs VarMap.empty in
                let t = if VarMap.is_empty fresh_sb then t
                  else subst_typ fresh_sb t in
                Eqty (TVar a, t, loc) :: acc) solved.cnj_typ [] in
          let anchored_sb =
            (solve ~use_quants:false q.op (ty_res @ anchored_eqs)).cnj_typ in
          let link_nums = List.map (fun kept ->
              if kept = [] then []
              else (solve ~use_quants:false ~sb:anchored_sb q.op kept).cnj_num)
            kept_per_branch in
          Some (!extra_req, !anchors, link_nums)
        with Contradiction _ -> None in
    let public_vars_of nums_of rows_used =
      let add_pub acc f =
        VarSet.union acc (VarSet.filter is_public (NumDefs.fvs_formula f)) in
      List.fold_left (fun acc ((_, _, prem_num, _, _) as row) ->
          add_pub (add_pub acc prem_num) (nums_of row))
        (add_pub VarSet.empty aliases) rows_used in
    let obligations = lazy (
      let rows = Lazy.force clauses in
      match numeric (concat_map (fun (_, _, u, c) -> if u then c else []) rows) with
      | None -> None
      | Some facts ->
        let live_rows = map_some (fun (raw_prem, prem, _, concl) ->
            match prem_solved_of rows raw_prem prem with
            | None -> None
            | Some solved_prem ->
              let prem_typ = solved_prem.cnj_typ in
              let concl_solved =
                if concl = [] then Some ([], [], [])
                else
                  let prem_only = match numeric (ty_res @ ty_eqs prem) with
                    | None -> [] | Some c -> c in
                  match solve ~use_quants:false ~sb:prem_typ q.op concl with
                  | exception Contradiction _ -> None
                  | full ->
                    let concl_num = List.filter (fun a ->
                        not (List.exists (NumDefs.eq_atom a) prem_only))
                      full.cnj_num in
                    let new_ty = VarMap.fold (fun a (t, loc) acc ->
                        if VarMap.mem a prem_typ then acc
                        else Eqty (TVar a, t, loc) :: acc) full.cnj_typ [] in
                    Some (full.cnj_num, concl_num, new_ty) in
              Some (raw_prem, prem, solved_prem.cnj_num, concl, concl_solved))
          rows in
        let build_with rows_used =
          let public_vars = public_vars_of (fun (_, _, _, _, cs) ->
              match cs with None -> [] | Some (full_num, _, _) -> full_num) rows_used in
          let new_ty_lists = List.map (fun (_, _, _, _, cs) ->
              match cs with None -> [] | Some (_, _, new_ty) -> new_ty) rows_used in
          match anchor_shared_ty ~public_vars new_ty_lists with
          | None -> None
          | Some (_, oblig_anchors, link_nums) ->
            let has_concl_contra = ref false in
            let all_l2_parts = ref [] in
            let branch_obligs =
              List.map2 (fun (raw_prem, prem, prem_num, concl, cs) link_num ->
                  let oblig_opt = match cs with
                    | None -> has_concl_contra := true; None
                    | Some (full_num, concl_num, new_ty) ->
                      all_l2_parts := (full_num @ link_num) :: !all_l2_parts;
                      Some (concl_num @ link_num, new_ty) in
                  raw_prem, prem, prem_num, concl, oblig_opt)
                rows_used link_nums in
            let all_l2 = List.concat (List.rev !all_l2_parts) in
            let all_rel = concat_map (fun (_, _, _, _, ob) ->
                match ob with None -> [] | Some (nums, _) -> nums) branch_obligs in
            Some (all_l2 @ aliases, all_rel @ aliases, oblig_anchors,
                  !has_concl_contra, branch_obligs, facts @ aliases) in
        match build_with live_rows with
        | Some _ as res -> res
        | None ->
          build_with (List.filter (fun (_, _, prem_num, _, _) -> is_num_live prem_num) live_rows)) in
    let scope_var anchors v =
      match VarMap.find_opt v anchors with Some a -> a | None -> v in
    let build_quant_prefix ~anchors ~all_keys ~all_witnesses =
      let univ_keys = VarSet.filter is_public all_keys in
      let non_pub_keys = VarSet.diff all_keys univ_keys in
      let inner, outer = VarSet.partition
          (fun w -> not (VarSet.exists (fun u -> q.cmp_v (scope_var anchors w) u = Left_of) univ_keys))
          all_witnesses in
      let promoted =
        (if VarSet.is_empty outer then [] else [NumQuery.Exists outer]) @
        (if VarSet.is_empty all_keys then [] else [NumQuery.Forall all_keys]) @
        (if VarSet.is_empty inner then [] else [NumQuery.Exists inner]) in
      if VarSet.is_empty all_witnesses || VarSet.is_empty univ_keys then
        promoted, promoted, inner
      else
        let by_after =
          VarSet.fold (fun w acc ->
              let sw = scope_var anchors w in
              let after = VarSet.filter (fun u -> q.cmp_v sw u = Left_of) univ_keys in
              let rec insert = function
                | [] -> [after, VarSet.singleton w]
                | (s, ws) :: rest when VarSet.equal s after -> (s, VarSet.add w ws) :: rest
                | item :: rest -> item :: insert rest in
              insert acc)
            all_witnesses [] in
        let groups = List.sort (fun (s1, _) (s2, _) ->
            compare (VarSet.cardinal s2) (VarSet.cardinal s1)) by_after in
        let rec is_nested = function
          | [] | [_] -> true
          | (s1, _) :: ((s2, _) :: _ as rest) ->
            VarSet.subset s2 s1 && is_nested rest in
        if not (is_nested groups) then promoted, promoted, inner
        else
          let push_forall vs acc =
            if VarSet.is_empty vs then acc else NumQuery.Forall vs :: acc in
          let push_exists vs acc =
            if VarSet.is_empty vs then acc else NumQuery.Exists vs :: acc in
          let rec build prev_keys acc = function
            | [] -> List.rev (push_forall (VarSet.union prev_keys non_pub_keys) acc)
            | [(s, ws)] when VarSet.is_empty s ->
              let acc = push_forall (VarSet.union prev_keys non_pub_keys) acc in
              List.rev (push_exists ws acc)
            | (s, ws) :: rest ->
              let slice = VarSet.diff prev_keys s in
              let acc = push_forall slice acc in
              let acc = push_exists ws acc in
              build s acc rest in
          build univ_keys [] groups, promoted, inner in
    let has_alternation prefix =
      let foralls = List.fold_left (fun n -> function
          | NumQuery.Forall _ -> n + 1 | NumQuery.Exists _ -> n) 0 prefix in
      foralls >= 2 in
    let with_owner_admission ?(dedup_extra = false) (witnesses_i, extra_admission, post_i) =
      let keys_i = VarSet.diff (NumDefs.fvs_formula post_i) witnesses_i in
      let base_keys_i = VarSet.union keys_i (NumDefs.fvs_formula extra_admission) in
      let owner_admission = owner_invariant base_keys_i in
      let extra_admission =
        if dedup_extra then
          List.filter (fun a -> not (List.exists (NumDefs.eq_atom a) owner_admission))
            extra_admission
        else extra_admission in
      witnesses_i, owner_admission @ extra_admission, post_i in
    let witness_vars clauses =
      List.fold_left (fun acc (ws, _, _) -> VarSet.union acc ws) VarSet.empty clauses in
    let admission_mentions_witness witnesses clauses =
      List.exists (fun (_, adm, _) ->
          not (VarSet.disjoint witnesses (NumDefs.fvs_formula adm))) clauses in
    let check_quantified_clauses ?(anchors = VarMap.empty) clauses_list =
      let all_witnesses = witness_vars clauses_list in
      if admission_mentions_witness all_witnesses clauses_list then Some false
      else if List.exists (fun (_, _, post_i) ->
          List.length (List.filter extremum post_i) > hidden_extremum_budget) clauses_list
      then None
      else
        let active = List.filter (fun (_, _, post_i) -> post_i <> []) clauses_list in
        if active = [] then Some true
        else
          let post_vars = List.fold_left (fun acc (_, _, p) ->
              VarSet.union acc (NumDefs.fvs_formula p)) VarSet.empty active in
          let active_witnesses = VarSet.inter all_witnesses post_vars in
          let all_keys = VarSet.diff
              (List.fold_left (fun acc (_, adm, p) ->
                   VarSet.union acc (VarSet.union (NumDefs.fvs_formula adm)
                                       (NumDefs.fvs_formula p)))
                 VarSet.empty active)
              active_witnesses in
          let exact, promoted, inner =
            build_quant_prefix ~anchors ~all_keys ~all_witnesses:active_witnesses in
          let run_qe prefix pairs =
            try Some (NumQuery.quantified_clauses_valid
                        ~max_rows:row_budget ~prefix pairs)
            with NumLogic.Projection_limit _ | NumLogic.Nonlinear_elimination -> None
               | Failure msg when msg = "int_of_big_int" -> None
               | Not_found -> Some false in
          match active with
          | [_, admission, post] ->
            let fast =
              try Some (NumQuery.common_result_possible ~keys:all_keys
                          ~witnesses:inner ~admissions:[admission] ~post [])
              with NumLogic.Nonlinear_elimination -> None
                 | Not_found -> Some false in
            if fast = Some true || not (has_alternation exact) then fast
            else run_qe exact [admission, post]
          | _ ->
            let pairs = List.map (fun (_, adm, post) -> adm, post) active in
            if has_alternation exact then
              match run_qe promoted pairs with
              | Some true -> Some true
              | Some false -> run_qe exact pairs
              | None -> None
            else run_qe exact pairs in
    let witnessed ?(anchors = VarMap.empty) ?(extra_admission = []) witnesses post =
      check_quantified_clauses ~anchors
        [with_owner_admission ~dedup_extra:true (witnesses, extra_admission, post)] in
    let outer_eq_subst rows raw_prem prem =
      let outer_concls = outer_concls_of rows raw_prem in
      match numeric (ty_res @ ty_eqs prem @ outer_concls) with
      | None -> VarMap.empty
      | Some outer_num ->
        let eqs = num_eqs outer_num in
        if eqs = [] then VarMap.empty
        else
          let keep = VarSet.filter is_public (NumDefs.fvs_formula eqs) in
          try
            let _, nsb, _ = NumLogic.separate_subst q.op ~keep ~apply:false eqs in
            nsb
          with Contradiction _ -> VarMap.empty in
    let check_branch_obligations oblig_anchors required branch_obligs =
      let rows = Lazy.force clauses in
      let relevant = List.filter (fun (_, _, _, concl, oblig_opt) ->
          if concl = [] then false else
          match oblig_opt with
          | None -> true
          | Some (nums, _) ->
            List.exists (fun a ->
                not (VarSet.is_empty (VarSet.inter required (hidden a)))) nums)
        branch_obligs in
      let relevant_live = List.filter
          (fun (_, _, prem_num, _, _) -> is_num_live prem_num) relevant in
      if relevant_live = [] then Some true
      else
        let required =
          VarSet.filter (fun v -> not (VarMap.mem v oblig_anchors)) required in
        let public_vars = public_vars_of (fun (_, _, _, _, oblig_opt) ->
            match oblig_opt with None -> [] | Some (nums, _) -> nums) relevant_live in
        let joint_ty_opt =
          let new_ty_lists = List.map (fun (_, _, _, _, oblig_opt) ->
              match oblig_opt with None -> [] | Some (_, new_ty) -> new_ty)
            relevant_live in
          anchor_shared_ty ~public_vars new_ty_lists in
        match joint_ty_opt with
        | None -> Some false
        | Some (extra_required, anchors, link_nums) ->
          let required = VarSet.union required extra_required in
          let relevant_with_links = List.combine relevant_live link_nums in
          let raw_clauses = List.map (fun ((raw_prem, prem, prem_num, _, _), _) ->
              let active_concl = concat_map (fun (p, _, _, c) ->
                  if subformula p raw_prem then c else []) rows in
              let active_links = concat_map (fun ((p, _, _, _, _), ln) ->
                  if subformula p raw_prem then ln else []) relevant_with_links in
              match numeric (ty_res @ ty_eqs prem @ active_concl) with
              | None ->
                let contra = [NumDefs.Leq (Cst (1, 1), Cst (0, 1), dummy_loc)] in
                raw_prem, prem_num, VarSet.empty, contra, VarMap.empty
              | Some concl_num ->
                let required_b, post_b, _ =
                  group required [] (concl_num @ active_links @ aliases) in
                let nsb =
                  VarMap.filter (fun v t ->
                      not (VarSet.exists (fun u -> q.cmp_v (scope_var anchors v) u = Left_of)
                             (NumDefs.fvs_term t)))
                    (outer_eq_subst rows raw_prem prem) in
                raw_prem, prem_num, required_b, post_b, nsb)
            relevant_with_links in
          let witness_counts = List.fold_left (fun acc (_, _, req_b, _, _) ->
              VarSet.fold (fun v m ->
                  let n = match VarMap.find_opt v m with Some n -> n | None -> 0 in
                  VarMap.add v (n + 1) m) req_b acc)
            VarMap.empty raw_clauses in
          let shared_witness v =
            match VarMap.find_opt v witness_counts with Some n -> n >= 2 | None -> false in
          let prepared = List.map (fun (raw_prem, prem_num, required_b, post_b, nsb) ->
              let subst = if VarMap.is_empty nsb then fun f -> f
                else List.map (NumDefs.nsubst_atom nsb) in
              let prem_num = subst prem_num in
              let kept_eqs = VarMap.fold (fun v t acc ->
                  if VarSet.mem v required_b && shared_witness v then
                    NumDefs.Eq (Lin (1, 1, v), t, dummy_loc) :: acc
                  else acc) nsb [] in
              let post_b = kept_eqs @ subst post_b in
              let required_b = VarSet.inter required_b (NumDefs.fvs_formula post_b) in
              raw_prem, with_owner_admission (required_b, prem_num, post_b))
            raw_clauses in
          let clauses_prepared = List.map snd prepared in
          let all_witnesses = witness_vars clauses_prepared in
          if admission_mentions_witness all_witnesses clauses_prepared then Some false
          else
            let is_chain = List.for_all (fun (p1, _) ->
                List.for_all (fun (p2, _) -> subformula p1 p2 || subformula p2 p1)
                  prepared) prepared in
            let has_outer_witness =
              match clauses_prepared with
              | [] | [_] -> false
              | _ ->
                let all_public = VarSet.filter is_public
                    (List.fold_left (fun acc (_, adm, post) ->
                         VarSet.union acc (VarSet.union (NumDefs.fvs_formula adm)
                                             (NumDefs.fvs_formula post)))
                       VarSet.empty clauses_prepared) in
                VarSet.exists (fun w ->
                    VarSet.exists (fun u -> q.cmp_v (scope_var anchors w) u = Left_of) all_public)
                  all_witnesses in
            if is_chain && not has_outer_witness then
              let combine acc verdict = match acc, verdict with
                | Some false, _ | _, Some false -> Some false
                | None, _ | _, None -> None
                | Some true, Some true -> Some true in
              List.fold_left (fun acc clause ->
                  if acc = Some false then acc
                  else combine acc (check_quantified_clauses ~anchors [clause]))
                (Some true) clauses_prepared
            else
              check_quantified_clauses ~anchors clauses_prepared in
    let keeps_live_branches cell =
      let rows = Lazy.force clauses in
      List.for_all (fun (raw_prem, prem, _, _) ->
          match prem_num_of rows raw_prem prem with
          | None -> true
          | Some prem_num ->
            let sb = outer_eq_subst rows raw_prem prem in
            let subst = List.map (NumDefs.nsubst_atom sb) in
            let prem_sub = subst prem_num in
            let cell_sub = subst cell in
            let seeds = VarSet.union (NumDefs.fvs_formula prem_sub)
                (NumDefs.fvs_formula cell_sub) in
            let owner_written = concat_map (fun b ->
                if List.exists (function PredVarU (_, TVar b', _) -> b' = b | _ -> false) raw_prem
                then relevant_written seeds (written_bounds_of b) else []) owners in
            match NumLogic.satisfiable (owner_written @ prem_sub) with
            | Left _ -> true
            | Right state ->
              match NumLogic.satisfiable ~state cell_sub with
              | Left _ -> false | Right _ -> true) rows in
    let proposal witnesses post keys refusal =
      match List.filter (fun b -> VarSet.subset keys (owned b)) owners with
      | [b] when allow_export () ->
        (try
           let keep, written = align_written b in
           let base = invariant_of [b] in
           let admission = base @ written in
           let admitted_keys = VarSet.union keys (NumDefs.fvs_formula admission) in
           if not (VarSet.subset admitted_keys keep) ||
              not (VarSet.is_empty (VarSet.inter admitted_keys witnesses)) ||
              VarSet.exists (fun w ->
                  VarSet.exists (fun u -> q.cmp_v w u = Left_of) admitted_keys) witnesses
           then raise Not_found;
           match NumQuery.project_single_cell ~max_rows:10000 ~vars:witnesses ~admission post with
           | Some cell ->
             let state = NumLogic.satisfiable_exn (base @ cell) in
             let cell = cell @ List.filter (fun a -> not (NumLogic.implies_cnj state [a])) written in
             if witnessed ~extra_admission:cell witnesses post <> Some true ||
                not (keeps_live_branches cell)
             then raise Not_found;
             let renaming = Hashtbl.find q.b_renaming b in
             let inverse = VarSet.fold (fun v inverse ->
                 let formals = VarMap.filter (fun _ w -> v = w) renaming in
                 match VarSet.elements (varmap_domain formals) with
                 | [formal] -> VarMap.add v formal inverse
                 | [] when not (VarMap.mem v renaming) -> inverse
                 | _ -> raise Not_found) (NumDefs.fvs_formula cell) VarMap.empty in
             let guard = List.map (NumDefs.hvsubst_atom inverse) cell in
             Some (Export { owner = b; guard; instantiated = cell; refusal })
           | _ -> None
         with Not_found | NumLogic.Projection_limit _ | NumLogic.Nonlinear_elimination | Contradiction _ -> None
            | Failure msg when msg = "int_of_big_int" -> None)
      | _ -> None in
    let exception Proposed of extremum_check in
    let rec check ~fallback replaced kept atoms =
      match List.find_opt
              (fun a -> (extremum a || not fallback) && not (VarSet.is_empty (hidden a)))
              atoms with
      | None -> replaced, kept @ atoms
      | Some seed ->
        let witnesses, post, rest = group (hidden seed) [] atoms in
        let keys = VarSet.diff (NumDefs.fvs_formula post) witnesses in
        let loc = match List.filter (fun l -> l <> dummy_loc)
                          (List.map NumDefs.atom_loc (seed :: post)) with
          | l :: _ -> l | [] -> dummy_loc in
        let fail msg = raise (Contradiction (Num_sort, msg, None, loc)) in
        let verdict = if VarSet.is_empty keys then Some true else witnessed witnesses post in
        let refuse () =
          let refusal = Contradiction (Num_sort, NumDefs.hidden_extremum_msg, None, loc) in
          match if fallback && can_export && verdict = Some false
                then proposal witnesses post keys refusal else None with
          | Some export -> raise (Proposed export)
          | None -> raise refusal in
        match verdict with
        | Some true -> check ~fallback replaced (post @ kept) rest
        | first ->
        match if fallback then Lazy.force obligations else None with
        | None ->
          if first = None then fail hidden_extremum_budget_msg else refuse ()
        | Some (all_l2, all_rel, oblig_anchors, has_concl_contra, branch_obligs, facts) ->
          let fallback_verdict =
            match if has_concl_contra then Some false
                  else
                    let req_l2, post_all, _ = group witnesses [] all_l2 in
                    witnessed ~anchors:oblig_anchors req_l2 post_all with
            | Some true -> Some true
            | Some false | None ->
              let required, _, _ = group witnesses [] all_rel in
              check_branch_obligations oblig_anchors required branch_obligs in
          match fallback_verdict with
          | Some true ->
            let _, facts, _ = group witnesses [] facts in
            check ~fallback true (facts @ kept) rest
          | None -> fail hidden_extremum_budget_msg
          | Some false -> refuse () in
    match check ~fallback:true false [] residual with
    | false, _ -> Covered None
    | true, replaced ->
      (* A replacement can join hidden-index groups that passed separately, so
         recheck the combined residual unconditionally before it reaches the
         negative branches. *)
      ignore (check ~fallback:false false [] replaced);
      Covered (Some replaced)
    | exception Proposed export -> export

  let check_hidden_extrema q ?(row_budget = default_hidden_extremum_rows)
      ?(allow_export = fun () -> true) ~can_export
      ?(rigid_params = VarSet.empty) ?(rigid_precond = [])
      ~written ~brs ~rol ~sol residual =
    match
      check_hidden_extrema_num q ~row_budget ~allow_export ~can_export
        ~rigid_params ~rigid_precond ~written ~brs ~rol ~sol residual
    with
    | Covered None -> Ok None
    | Covered (Some num_formula) -> Ok (Some (NumLogic.formula_of_sort num_formula))
    | Export proposal -> Error proposal

  let check_hidden_extrema_clauses ?(row_budget = default_hidden_extremum_rows)
      q_ops ~owners ~brs sol residual =
    let has_pred phi = List.exists (function
        | PredVarU _ | PredVarB _ -> true | _ -> false) phi in
    if List.exists (fun (prem, concl) -> has_pred prem || has_pred concl) brs then
      invalid_arg "SearchChecks.check_hidden_extrema_clauses: uninstantiated predicate variable";
    let q, _ = Quantifier.create q_ops in
    List.iter (fun (chi, b, params) ->
        q.add_bchi b chi ~posi:false ~chiK:false;
        let rvs = List.fold_left (fun acc v -> VarMap.add v v acc)
            VarMap.empty params in
        q.add_b_vs_of b rvs) owners;
    let brs = List.map (fun (prem, concl) ->
        { Problem.is_nonrec = true; prem; concl }) brs in
    match
      check_hidden_extrema_num q ~row_budget ~allow_export:(fun () -> false)
        ~can_export:false ~rigid_params:VarSet.empty ~rigid_precond:[]
        ~written:None ~brs ~rol:Problem.Pred.Map.empty ~sol residual
    with
    | Covered replaced -> replaced
    | Export _ -> assert false
end
