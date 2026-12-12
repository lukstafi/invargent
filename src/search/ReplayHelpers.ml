(** Pure replay analysis helpers for [call_inputs] and [guardless_callers] (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Defs
open Terms
open Aux

let opens_result_at_caller ~is_rec_exchi prem =
  not (List.exists (function PredVarU _ -> true | _ -> false) prem) &&
  List.exists (function PredVarB (i, _, _, _) -> is_rec_exchi i | _ -> false) prem

(* A call can exclude an input pattern if every legal assignment strategy
   has a play reaching the call. Separate samples can use different plays. *)
let forced_call_guard (q : quant_ops) branches =
  let first_order = function Eqty _ | A (Num_atom _) -> true | _ -> false in
  let facts = map_some (fun (prem, concl) ->
      let concl = List.filter first_order concl in
      if concl = [] then None else Some (prem, concl)) branches in
  let known checked = concat_map (fun (prem, concl) ->
      if subformula prem checked then concl else []) facts in
  let unconditional = known [] in
  let normalize context =
    let solved = unify ~use_quants:false q context in
    let keep = VarSet.filter q.uni_v (NumDefs.fvs_formula solved.cnj_num) in
    let numeric, _, _ = NumLogic.separate_subst q ~keep ~apply:false solved.cnj_num in
    fun tests -> subst_formula numeric (subst_formula solved.cnj_typ tests) in
  let initial = lazy (normalize unconditional) in
  let numeric a = atom_sort a = Num_sort in
  let state = lazy (
    NumLogic.satisfiable (NumLogic.sort_formula (List.filter numeric unconditional))) in
  let entailed guard = List.for_all numeric guard &&
    match Lazy.force state with
    | Left _ -> false
    | Right st -> NumLogic.implies_cnj st (NumLogic.sort_formula guard) in
  let dual = { q with uni_v = (fun v -> not (q.uni_v v)) } in
  let dual_holds cnj =
    let cmp_v = NumLogic.make_cmp dual in
    let cmp_w = NumLogic.order_rows cmp_v in
    let eqs, ineqs, optis, suboptis = NumLogic.empty_state in
    ignore (NumLogic.solve_scoped ~use_quants:(NumLogic.Fail_viol VarSet.empty)
              ~eqs ~ineqs ~optis ~suboptis ~cnj ~cmp_v ~cmp_w dual.uni_v) in
  fun guard -> guard = [] || entailed guard || List.for_all first_order guard &&
    try
      let parents = map_some (fun (prem, _) ->
          if prem <> [] && subformula prem guard && not (subformula guard prem)
          then Some prem else None) facts in
      let parents = List.stable_sort (fun a b -> compare (List.length a) (List.length b)) parents in
      let checked, tests, rewrite = List.fold_left (fun (checked, tests, rewrite) prem ->
          let more = formula_diff prem checked in
          if more = [] then checked, tests, rewrite else
          let checked = more @ checked in
          checked, rewrite more @ tests, normalize (checked @ known checked))
          ([], [], Lazy.force initial) parents in
      let tests = rewrite (formula_diff guard checked) @ tests in
      let solved = unify ~use_quants:false q tests in
      let indices = NumDefs.fvs_formula solved.cnj_num in
      let fixed_indices = VarSet.for_all q.uni_v indices in
      let visible v w = q.cmp_v v w <> Left_of in
      let term_witness v (t, _) = q.uni_v v && VarSet.for_all (fun w ->
          visible v w || q.uni_v w && (fixed_indices || not (VarSet.mem w indices)))
          (fvs_typ t) in
      solved.cnj_ord = [] && solved.cnj_lat = [] && solved.cnj_so = [] &&
      VarMap.for_all term_witness solved.cnj_typ &&
      (if fixed_indices then is_right (NumLogic.satisfiable solved.cnj_num)
       else List.for_all (function NumDefs.Eq _ | NumDefs.Leq _ -> true | _ -> false)
           solved.cnj_num &&
         (dual_holds solved.cnj_num; true))
    with Contradiction _ -> false

let call_input_samples (q : Quantifier.t)
    (branches : Problem.raw_branch list) (sites : Problem.raw_branch list) =
  let domains anchor = map_some (function
      | Eqty (TVar v, (Fun _ as arrow), _)
      | Eqty ((Fun _ as arrow), TVar v, _) when v = anchor ->
        Some (arg_types arrow)
      | _ -> None) in
  let calls = concat_map (fun (br : Problem.raw_branch) ->
      let guard = br.prem and conclusion = br.concl in
      let local = lazy (
        let facts = concat_map (fun (b : Problem.raw_branch) ->
            if subformula b.prem guard then b.concl else []) branches in
        let eqs = List.filter (function Eqty _ -> true | _ -> false) (guard @ facts) in
        (unify ~use_quants:false q.op eqs).cnj_typ) in
      concat_map (function
          | PredVarU (i, TVar v, _) when not (q.is_chiK i) ->
            (try match subst_typ (Lazy.force local) (TVar v) with
               | Fun _ as arrow -> [i, arg_types arrow]
               | _ -> []
             with Contradiction _ -> [])
          | _ -> []) conclusion) sites in
  let instance formals actuals =
    let ren = VarSet.fold (fun v sb -> VarMap.add v (freshen_var v) sb)
        (fvs_typs actuals) VarMap.empty in
    let rec equations fs xs = match fs, xs with
      | f :: fs, x :: xs -> Eqty (f, hvsubst_typ ren x, dummy_loc) :: equations fs xs
      | _ -> [] in
    try
      let sample = unify ~use_quants:false q.op (equations formals actuals) in
      if VarMap.is_empty sample.cnj_typ && sample.cnj_num = []
         && sample.cnj_ord = [] && sample.cnj_lat = []
      then None else Some sample
    with Contradiction _ -> None in
  concat_map (fun (br : Problem.raw_branch) ->
      match br.prem with
      | [PredVarU (i, TVar v, _)] ->
        concat_map (fun formals -> map_some (fun (j, actuals) ->
            if i = j then instance formals actuals else None) calls)
          (domains v br.concl)
      | _ -> []) branches

let strengthen_guarded_callers ~is_chiK (brs : Problem.raw_branch list) =
  let external_premise p =
    not (List.exists (function PredVarU _ -> true | _ -> false) p) in
  let numeric = function Terms.A (Num_atom _) -> true | _ -> false in
  let guarded_calls = map_some (fun (br : Problem.raw_branch) ->
      let p = br.prem and c = br.concl in
      let recursive_call = function
        | PredVarU (i, _, _) -> not (is_chiK i)
        | _ -> false in
      if external_premise p && List.exists numeric p && List.exists recursive_call c
      then Some (p, List.filter numeric p) else None) brs in
  if guarded_calls = [] then None
  else
    let strengthen (br : Problem.raw_branch) =
      if external_premise br.prem then
        let removed = concat_map (fun (guard, tests) ->
            if subformula guard br.prem then tests else []) guarded_calls in
        { br with prem = formula_diff br.prem removed }
      else br in
    Some (List.map strengthen brs)
