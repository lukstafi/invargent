(** Main fixpoint search loop over {!Sort.S} and {!Sort.HOST} (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Defs
open Terms
open Aux
open Problem

let drop_crossparam_at_strengthening = true
let use_solution_in_postcond = false

(* Reuse witness binders when a backtracking retry reproduces an exact variant
   of the prior proposal. *)
let retry_witness_names ~occupied ~fresh ~parameters (old_vs, old_phi) (vs, phi) =
  if List.length old_vs <> List.length vs then VarMap.empty
  else
    try
      let names = List.fold_left2 (fun names v old ->
          if v = old then names
          else if var_sort v = var_sort old && VarSet.mem v fresh &&
                  not (VarSet.mem v parameters || VarSet.mem old occupied)
          then VarMap.add v old names
          else raise Not_found) VarMap.empty vs old_vs in
      if VarMap.is_empty names then names
      else
        let renamed = hvsubst_formula names phi in
        if subformula renamed old_phi && subformula old_phi renamed then names
        else VarMap.empty
    with Not_found -> VarMap.empty

let clear_num_budget_flags (f : solver_flags) : solver_flags =
  { f with num_timeout = false; num_candidates = false; num_fail = false }

let map_eqty_types f = List.map (function
    | Eqty (t1, t2, lc) -> Eqty (f t1, f t2, lc)
    | a -> a)

(* Each [Abduction.abd] attempt resets its own abduction flags; preserve
   loop-level flags ([deadcode], [iter_timeout] and the postcondition ones) while
   replacing the seven per-attempt abduction flags with the latest attempt's. *)
let replace_abd_flags ~(base : solver_flags) ~(call : solver_flags) : solver_flags = {
  call with
  deadcode = base.deadcode || call.deadcode;
  iter_timeout = base.iter_timeout || call.iter_timeout;
  unfinished_postcond = base.unfinished_postcond || call.unfinished_postcond;
  unmet_postcond = unique_sorted (base.unmet_postcond @ call.unmet_postcond);
}

(* What callers require of a postcondition, and the result type that it is on,
   in the names that an interface would give them. A name from outside the
   postcondition comes with an inferred type of [sol] that has it. A package
   shows without its content, which [sigma] lacks until the search succeeds. *)
let unmet_requirement sol (required, (vs, given)) =
  let close = typ_map {
      typ_id_map with map_exty = fun _ _ -> TCons (CNam "∃…", []) } in
  let is_result = function
    | Eqty (t1, t2, _) -> t1 = tdelta || t2 = tdelta
    | _ -> false in
  let type_of cnj = match List.find_opt is_result cnj with
    | Some (Eqty (t1, t2, _)) -> close (if t1 = tdelta then t2 else t1)
    | _ -> tdelta in
  let result = type_of given in
  let required = map_eqty_types close required in
  let given = map_eqty_types close (List.filter (function
      | Eqty (t1, t2, _) as a -> not (is_result a) && t1 <> tdelta' && t2 <> tdelta'
      | _ -> true) given) in
  let own = Eqty (tdelta, result, dummy_loc) :: required @ given in
  let outside = VarSet.diff (fvs_formula own)
      (add_vars vs (vars_of_list [delta; delta'])) in
  let _, scopes = List.fold_left (fun (missing, scopes) (_, (_, ans)) ->
      let ty = type_of ans in
      let vs = fvs_typ ty in
      if VarSet.disjoint missing vs then missing, scopes
      else VarSet.diff missing vs, ty :: scopes)
      (outside, []) (Pred.Map.bindings sol) in
  let scopes = List.rev scopes in
  let named = VarSet.elements (VarSet.diff (fvs_typs scopes) (vars_of_list vs)) in
  let sb, _ = nice_ans
      (vs @ named, own @ List.map (fun ty -> Eqty (ty, ty, dummy_loc)) scopes) in
  let show pr x = one_line (pr_to_str pr x) in
  let show_type ty = show pr_ty (hvsubst_typ sb ty) in
  let bound = List.filter (fun v ->
      VarSet.mem v (fvs_typ result) || VarSet.mem v (fvs_formula given)) vs in
  let names = List.map (fun v ->
      var_str (try VarMap.find v sb with Not_found -> v)) bound in
  let result =
    if names = [] && given = [] then show_type result
    else
      "∃" ^ String.concat "," names
      ^ (if given = [] then "" else "[" ^ show pr_formula (hvsubst_formula sb given) ^ "]")
      ^ "." ^ (match result with
          | Fun _ -> "(" ^ show_type result ^ ")"
          | _ -> show_type result) in
  show pr_formula (hvsubst_formula sb required) ^ ", required of its result " ^ result
  ^ (if scopes = [] then ""
     else ", inside the inferred type " ^ String.concat " and " (List.map show_type scopes))

let same_solution (before : solution) (after : solution) =
  (* A pass can make the witnesses of a postcondition afresh. Its parameters,
     like the variables of an invariant, stand for one variable each. *)
  let same ~witness (vs1, phi1) (vs2, phi2) =
    let split (vs, phi) =
      let named, shared = List.partition (witness phi) vs in
      let _, (named, phi) = nice_ans (named, phi) in
      vars_of_list shared, named, phi in
    let shared1, named1, phi1 = split (vs1, phi1)
    and shared2, named2, phi2 = split (vs2, phi2) in
    VarSet.equal shared1 shared2 && named1 = named2
    && subformula phi1 phi2 && subformula phi2 phi1 in
  let not_parameter phi =
    let parameters = fvs_formula (List.filter (function
        | Eqty (t1, t2, _) -> t1 = tdelta' || t2 = tdelta'
        | _ -> false) phi) in
    fun v -> not (VarSet.mem v parameters) in
  Pred.Map.equal (same ~witness:(fun _ _ -> false)) before.sol after.sol
  && Pred.Map.equal (same ~witness:not_parameter) before.rol after.rol

(* The parameters of a solved package, and the equations that define some of
   them. The search makes a parameter of every outer variable of a
   postcondition, although one can fix another, as in [(n, t)] with
   [t = Integer n]. The result has an entry for each solved argument: [None]
   when the arguments that are variables determine it, and its parameter
   otherwise. An argument with any other variable gets a parameter of its own,
   which an equation defines. It gives none of its variables to the rest, since
   [Integer (n + m)] does not fix [n]. The uses drop the arguments at the same
   positions, so they agree with the declaration in number and sort (#1354). *)
let package_parameters args =
  let given, own = List.fold_left_map (fun given -> function
      | TVar v when not (VarSet.mem v given) -> VarSet.add v given, Some v
      | _ -> given, None) VarSet.empty args in
  let params = List.map2 (fun arg own ->
      if own <> None || VarSet.subset (fvs_typ arg) given then own, []
      else
        let v = fresh_var (typ_sort arg) in
        Some v, [Eqty (TVar v, arg, dummy_loc)]) args own in
  List.map fst params, concat_map snd params

(* The combinations are exponentially many in the indices, so each is built
   only when the search asks for it. *)
let parameter_types ~params arm_types =
  let bounds = concat_map (function
      | A (Num_atom (NumDefs.Leq (Lin (1, 1, v), Lin (1, 1, w), _))) ->
        List.filter (fun (v, p) ->
            VarSet.mem p params && not (VarSet.mem v params)
            && (var_sort v = var_sort p || var_sort v = Num_sort))
          [v, w; w, v]
      | _ -> []) arm_types in
  let bounds = collect (unique_sorted bounds) in
  let bounded = vars_of_list (List.map fst bounds) in
  if bounds = [] then Seq.empty else
  List.fold_left (fun choices (v, ps) ->
      Seq.concat_map (fun p -> Seq.map (VarMap.add v p) choices)
        (List.to_seq ps))
    (Seq.return VarMap.empty) bounds
  |> Seq.map (fun sb ->
      List.filter_map (function
          | Eqty (v, t, lc) when not (VarSet.disjoint (fvs_typ t) bounded) ->
            Some (Eqty (v, hvsubst_typ sb t, lc))
          | _ -> None) arm_types)

module Make
    (L : sig val sorts : Sort.packed list end)
    (Host : Sort.HOST) = struct
  module MS = Sorts.Make (L)
  module Checks = SearchChecks.Make (L)

  let host_failure (exn, flags) =
    let sort = match exn with
      | NoAnswer (s, _, _, _) | Contradiction (s, _, _, _) -> s
      | _ -> Type_sort in
    { sort; flags; exn; limit = SearchChecks.is_solver_limit flags exn }

  (* Whether every index in the type equations of [abd] stays in those of the
     answer [ans] and in no atom of its own sort. An index that the answer
     replaced is constrained. *)
  let unconstrained_indices abd ans =
    let of_types cnj = List.partition (fun a -> atom_sort a = Type_sort) cnj in
    let indices = VarSet.filter (fun v -> var_sort v <> Type_sort)
        (fvs_formula (fst (of_types abd))) in
    let types, atoms = of_types ans in
    VarSet.subset indices (fvs_formula types)
    && VarSet.disjoint indices (fvs_formula atoms)

  let typed_vars cnj = vars_of_list (List.filter_map (function
      | Eqty (TVar v, _, _) -> Some v
      | _ -> None) cnj)

  (* What the answer [ans] says of the types of [vs] and of their indices. *)
  let known_types vs ans =
    if VarSet.is_empty vs then []
    else
      let types = List.filter (function
          | Eqty (TVar v, _, _) -> VarSet.mem v vs
          | _ -> false) ans in
      let indices = VarSet.filter (fun v -> var_sort v <> Type_sort)
          (fvs_formula types) in
      types @ List.filter (fun a ->
          atom_sort a <> Type_sort
          && not (VarSet.disjoint indices (fvs_atom a))) ans

  (* Whether the invariants ask no more of a caller than [before] did. *)
  let asks_no_more ~(before : solution) (after : solution) =
    Pred.Map.for_all (fun p (_, phi) ->
        subformula phi (snd (Pred.Map.find p before.sol))) after.sol

  type borrow = Untried | Borrowing of formula | Gave_up

  type state = {
    phase : Phase.t;
    discard : Host.discard;
    solution : solution;
    residual : formula;
    retry_proposal : answer Pred.Map.t option;
    flags : solver_flags;
    seen_finite_states : Sorts.finite_history;
    call_inputs : Terms.sep_formula list;
    keep_indices : bool;
    borrow : borrow;
    arm_types : formula;
    join_recursive : bool;
    places : Quantifier.places;
  }

  type session = {
    settings : Settings.t;
    check_only : Defs.loc list;
    arms : arm_premise list;
    on_unreachable_arm : (Defs.sort -> Defs.loc -> unit) option;
    written : written_contract option;
    has_rigid : bool;
    rigid_params : Defs.VarSet.t;
    rigid_inhabs : (Terms.formula * Terms.formula * Terms.formula * Defs.loc) list;
    new_ex_types : (int * Defs.loc) list;
    q : Quantifier.t;
    orig_ren : (Defs.var_name, Defs.var_name) Hashtbl.t;
    upward_of : Defs.var_name -> Defs.var_name -> bool;
    tpar_vs : (Defs.var_name, unit) Hashtbl.t;
    neg_cns : (Terms.formula * Defs.loc) list;
    search_negatives : (Terms.formula * Terms.formula * Defs.loc) list;
    chi_rec : (int, unit) Hashtbl.t;
    exty_of_chi : (int, int) Hashtbl.t;
    is_rec_exchi : int -> bool;
    result_of : int -> int list;
    branches : raw_branch list;
    allow_fractional : NumDefs.atom -> bool;
    init_solution : solution;
    mutable last_round : int;
    mutable misses_parameters : bool;
    mutable tried_parameters : bool;
    restart : unit -> unit;
  }

  let session_loc s fallback =
    if fallback <> dummy_loc then fallback
    else
      match List.find_opt (fun lc -> lc <> dummy_loc) s.check_only with
      | Some lc -> lc
      | None ->
        let branch_loc (b : raw_branch) =
          let lc = formula_loc b.concl in
          if lc <> dummy_loc then lc else formula_loc b.prem in
        match List.find_map (fun b ->
            let lc = branch_loc b in
            if lc <> dummy_loc then Some lc else None) s.branches with
        | Some lc -> lc
        | None ->
          match List.find_opt (fun (_, lc) -> lc <> dummy_loc) s.neg_cns with
          | Some (_, lc) -> lc
          | None -> dummy_loc

  let range_error s source fallback =
    NoAnswer (Num_sort, NumDefs.located_range_error_msg source, None,
              session_loc s fallback)

  type converged = {
    session : session;
    phase : Phase.t;
    final_round : int;
    residual : formula;
    solution : solution;
    flags : solver_flags;
    borrow : borrow;
    arm_types : formula;
    join_recursive : bool;
    places : Quantifier.places;
    restore_tables : unit -> unit;
  }

  let converged_solution (c : converged) = c.solution
  let converged_phase (c : converged) = c.phase
  let converged_flags (c : converged) = c.flags
  let converged_round (c : converged) = c.final_round
  let merge_num_abd_flags saved (c : converged) =
    { c with flags = Problem.merge_num_abd_flags saved c.flags }

  let add_owner_guard ~owner ~guard (c : converged) =
    let id = c.session.q.find_chi owner in
    let pred = Pred.make ~kind:Pred.Invariant id in
    let guard_vs = fvs_formula guard in
    let sol' = Pred.Map.update pred (Option.map (fun (vs, phi) ->
        let extra =
          VarSet.elements (VarSet.diff guard_vs (vars_of_list vs)) in
        vs @ extra, guard @ phi)) c.solution.sol in
    { c with solution = { c.solution with sol = sol' } }

  let restore_tables (c : converged) =
    c.restore_tables ();
    c.session.q.places := c.places

  let integer_indices (c : converged) =
    let s = c.session in
    restore_tables c;
    try SearchChecks.integer_indices s.q
          ~max_rows:s.settings.hidden_extremum_rows ~brs:s.branches
          ~rol:c.solution.rol ~sol:c.solution.sol c.residual
    with NoAnswer _ | Contradiction _ | NumDefs.Projection_limit _
       | NumDefs.Coefficient_overflow _ -> VarSet.empty

  let with_integers integers (c : converged) =
    let rn = VarSet.fold (fun v -> VarMap.add v (fresh_var Int_sort)) integers VarMap.empty in
    let rename v = try VarMap.find v rn with Not_found -> v in
    let retype = Pred.Map.map (fun (vs, phi) ->
        List.map rename vs, hvsubst_formula rn phi) in
    { c with
      solution = { sol = retype c.solution.sol; rol = retype c.solution.rol };
      borrow = (match c.borrow with
          | Borrowing types -> Borrowing (hvsubst_formula rn types)
          | Untried | Gave_up -> c.borrow);
      arm_types = hvsubst_formula rn c.arm_types;
      places = VarMap.fold (fun v w places ->
          match VarMap.find_opt v places with
          | Some place -> VarMap.add w place places
          | None -> places) rn c.places }

  type descent = {
    d_phase : Phase.t;
    d_seen_finite_states : Sorts.finite_history;
  }

  type run_outcome =
    | Run_ok of converged
    | Backtrack of failure * descent
    | Abort of failure * descent

  type seed = {
    session : session;
    solution : solution;
    phase : Phase.t;
    flags : solver_flags;
    borrow : borrow;
    arm_types : formula;
    join_recursive : bool;
    places : Quantifier.places;
    restore_tables : unit -> unit;
  }

  let resume_seed ?flags (conv : converged) =
    let s = conv.session in
    Option.map (fun phase -> {
          session = s;
          solution = conv.solution;
          phase;
          flags = Option.value ~default:conv.flags flags;
          borrow = (match conv.borrow with
              | Borrowing (_ :: _) as borrow -> borrow
              | Untried | Borrowing [] | Gave_up -> Untried);
          arm_types = conv.arm_types;
          join_recursive = conv.join_recursive;
          places = conv.places;
          restore_tables = conv.restore_tables;
        }) (Phase.resume s.settings conv.phase)

  let seed_phase (seed : seed) = seed.phase

  type checked = {
    converged : converged;
    residual_state : Sort.solver_state;
    restore_checked : unit -> unit;
  }

  type refusal =
    | Refused of failure
    | Proposed of SearchChecks.export * converged

  type step_outcome =
    | Step_converged of converged
    | Step_advance_no_cut of state
    | Step_continue of {
        next : state;
        at_parameter : formula Seq.t;
        retry_phase : Phase.t;
        cuts : formula;
        retry_proposal : answer Pred.Map.t;
        residual_for_retry : formula;
        pure_finite_only : bool;
      }
    | Step_backtrack of failure
    | Step_abort of failure

  let prepare ~(settings : Settings.t) ~check_only ~arms ?on_unreachable_arm
      ?written ?rigid_params ?(rigid_inhabs = [])
      q_ops new_ex_types exty_res_chi brs =
    let has_rigid = Option.is_some rigid_params in
    let rigid_params = Option.value rigid_params ~default:VarSet.empty in
    let q, orig_ren = Quantifier.create q_ops in
    let upward_of = Quantifier.upward_of q in
    let tpar_vs = Hashtbl.create 16 in
    List.iter (fun (prem, concl) ->
        let record = function
          | PredVarB (_, _, TVar a, _) -> Hashtbl.replace tpar_vs a ()
          | PredVarB _ -> assert false
          | Eqty (TCons (Extype _, [TVar a]), _, _)
          | Eqty (_, TCons (Extype _, [TVar a]), _) ->
            Hashtbl.replace tpar_vs a ()
          | _ -> () in
        List.iter record prem;
        List.iter record concl) brs;
    let raw_neg_brs, brs = List.partition
        (fun (_, concl) ->
           List.exists (function CFalse _ -> true | _ -> false) concl)
        brs in
    let negatives = List.map (fun (prem, concl) ->
        let more = concat_map snd
            (List.filter (fun (prem2, _) -> list_diff prem2 prem = []) brs) in
        let loc =
          match List.find (function CFalse _ -> true | _ -> false) concl with
          | CFalse loc -> loc
          | _ -> assert false in
        more, prem, loc) raw_neg_brs in
    let neg_cns = List.map (fun (more, prem, loc) -> more @ prem, loc) negatives in
    let search_negatives =
      List.filter (fun (_, _, loc) -> not (List.mem loc check_only)) negatives in
    let chi_rec = Hashtbl.create 2 in
    List.iter (fun (prem, concl) ->
        List.iter (function
            | PredVarU (i, TVar b, _) ->
              Hashtbl.replace chi_rec i ();
              q.add_bchi b i ~posi:false ~chiK:false
            | PredVarB (i, TVar b, TVar _, _) ->
              q.add_bchi b i ~posi:false ~chiK:true
            | PredVarU _ | PredVarB _ -> assert false
            | _ -> ()) prem;
        List.iter (function
            | PredVarB (i, TVar b, TVar _, _) ->
              q.add_bchi b i ~posi:true ~chiK:true
            | PredVarB _ -> assert false
            | _ -> ()) concl) brs;
    List.iter (fun (prem, _) ->
        List.iter (function
            | PredVarU (i, TVar b, _) when not (Hashtbl.mem q.b_renaming b) ->
              Hashtbl.replace chi_rec i ();
              q.add_bchi b i ~posi:false ~chiK:false
            | PredVarB (i, TVar b, TVar _, _)
              when q.is_chiK i && not (Hashtbl.mem q.b_renaming b) ->
              q.add_bchi b i ~posi:false ~chiK:true
            | _ -> ()) prem) raw_neg_brs;
    List.iter (fun (_, concl) ->
        List.iter (function
            | PredVarU (i, TVar a, _) when q.is_chiK i ->
              Hashtbl.add q.chiK_anchor i a
            | PredVarU (i, TVar b, _) when not (q.is_chiK i) ->
              q.add_bchi b i ~posi:true ~chiK:false
            | PredVarU _ -> assert false
            | _ -> ()) concl) brs;
    List.iter (fun (_, concl) ->
        List.iter (function
            | PredVarU (i, TVar a, _)
              when q.is_chiK i && not (Hashtbl.mem q.chiK_anchor i) ->
              Hashtbl.add q.chiK_anchor i a
            | _ -> ()) concl) raw_neg_brs;
    let exty_of_chi = Hashtbl.create 4 in
    List.iter (fun (ety, _) ->
        match Hashtbl.find sigma (Extype ety) with
        | _, (PredVarB (chi, _, _, _)) :: _, _, _, _ ->
          Hashtbl.add exty_of_chi chi ety
        | _ -> assert false) new_ex_types;
    let result_of exchi =
      Hashtbl.find_all exty_res_chi (Hashtbl.find exty_of_chi exchi) in
    let is_rec_exchi exchi = result_of exchi <> [] in
    let branches : raw_branch list = List.map (fun (prem, concl) ->
        let is_nonrec =
          not (List.exists (function
              | PredVarU (i, _, _) -> Hashtbl.mem chi_rec i
              | _ -> false) concl) &&
          not (List.exists (function
              | PredVarB (i, _, _, _) -> is_rec_exchi i
              | _ -> false) prem) in
        { is_nonrec; prem; concl }) brs in
    let allow_fractional = SearchChecks.allow_fractional branches in
    let init_solution =
      List.fold_left (fun acc i ->
          let p = Quantifier.pred_of_id q i in
          if Pred.is_postcond p then
            { acc with rol = Pred.Map.add p ([], []) acc.rol }
          else
            { acc with sol = Pred.Map.add p ([], []) acc.sol })
        { sol = Pred.Map.empty; rol = Pred.Map.empty }
        (Ints.elements q.allchi) in
    {
      settings;
      check_only;
      arms;
      on_unreachable_arm;
      written;
      has_rigid;
      rigid_params;
      rigid_inhabs;
      new_ex_types;
      q;
      orig_ren;
      upward_of;
      tpar_vs;
      neg_cns;
      search_negatives;
      chi_rec;
      exty_of_chi;
      is_rec_exchi;
      result_of;
      branches;
      allow_fractional;
      init_solution;
      last_round = -1;
      misses_parameters = false;
      tried_parameters = false;
      restart = q.checkpoint ();
    }

  let quantifier s = s.q
  let branches s = s.branches
  let has_search_negatives s = s.search_negatives <> []
  let is_rec_exchi s = s.is_rec_exchi
  let last_round s = s.last_round
  let set_last_round s r = s.last_round <- r
  let misses_parameters s = s.misses_parameters
  let tried_parameters s = s.tried_parameters

  (* Whether an arm that returns into the packages [own] opens another one. *)
  let opens_other own (u : chiK_use) =
    own <> [] && not (List.exists (fun (v : chiK_use) -> Pred.equal v.pred u.pred) own)

  (* The parameters [tpar] of the package that an arm opens by [u]. The arm
     shares them, except for those that a recursive definition binds when it
     returns the package. They differ between the uses of the definition, also
     between its recursive calls, so the arm has the copies that the premise
     has for this use. *)
  let parameters_at (s : session) (u : chiK_use) vs tpar =
    let q = s.q in
    let definitions = List.filter (not % q.positive_b)
        (concat_map q.find_b (s.result_of (Pred.id u.pred))) in
    let bound_there v =
      let owner = try q.find_b_of_v v with Not_found -> v in
      List.exists (fun b -> b = owner || s.upward_of b v) definitions in
    match u.arg with
    | TVar b ->
      let copies = Quantifier.matchup_vars ~self_owned:false q b vs in
      hvsubst_typ (VarMap.filter (fun v _ -> bound_there v) copies) tpar
    | _ -> tpar

  (* Whether the answer [general] allows every caller that the answer [than]
     allows, and promises it as much of the result. The types have to agree up
     to their variables and indices. The arguments of a package that this search
     solves are its parameters, and its postcondition is compared instead. *)
  let as_general (s : session) ~(than : solution) (general : solution) =
    let value d (_, phi) = find_map (function
        | Eqty (v, t, _) when v = d -> Some t
        | _ -> None) phi in
    let parts (vs, phi as answer) =
      let params = Option.fold ~none:VarSet.empty ~some:fvs_typ (value tdelta' answer) in
      VarSet.diff (vars_of_list vs) params, value tdelta answer,
      List.filter (function
          | Eqty (v, _, _) -> v <> tdelta && v <> tdelta'
          | _ -> true) phi in
    let package p = Hashtbl.find_opt s.exty_of_chi (Pred.id p) in
    let answer_for (answer : solution) i =
      Pred.Map.fold (fun p own found ->
          if package p = Some i then Some own else found) answer.rol None in
    let exception Differ in
    (* Matches [t1] with [t2] by values for [vs]. It collects the pairs of
       indices that the values have to make equal. *)
    let rec matching vs (values, pairs as acc) t1 t2 = match t1, t2 with
      | TCons (Extype i, _), TCons (Extype j, _)
        when i = j && answer_for than i <> None -> acc
      | TCons (c, ts), TCons (d, us) when c = d && List.compare_lengths ts us = 0 ->
        List.fold_left2 (matching vs) acc ts us
      | Fun (t1, t2), Fun (u1, u2) -> matching vs (matching vs acc t1 u1) t2 u2
      | TVar v, _ when VarSet.mem v vs && not (VarMap.mem v values)
                       && (var_sort v = typ_sort t2 || var_sort v = Num_sort) ->
        VarMap.add v (t2, dummy_loc) values, pairs
      | _ when not (typ_is_type t1) -> values, (t1, t2) :: pairs
      | _ when subst_typ values t1 = t2 -> acc
      | _ -> raise Differ in
    let matching_all vs acc t1 t2 = match t1, t2 with
      | Some t1, Some t2 -> matching vs acc t1 t2
      | None, _ -> acc
      | Some _, None -> raise Differ in
    let follows facts (values, pairs) atoms =
      MS.implies s.q (MS.satisfiable s.q MS.empty_state facts)
        (List.map (fun (t1, t2) -> Eqty (subst_typ values t1, t2, dummy_loc)) pairs
         @ subst_formula values atoms) in
    (* The packages of this search that a caller can get. An argument that is
       no parameter of the package would need the postcondition for it. *)
    let rec reached answer acc = function
      | TCons (Extype i, args) ->
        (match answer_for answer i with
         | None -> List.fold_left (reached answer) acc args
         | Some own ->
           if args <> Option.to_list (value tdelta' own) then raise Differ
           else if Ints.mem i acc then acc
           else Option.fold ~none:(Ints.add i acc)
               ~some:(reached answer (Ints.add i acc)) (value tdelta own))
      | TCons (_, ts) -> List.fold_left (reached answer) acc ts
      | Fun (t1, t2) -> reached answer (reached answer acc t1) t2
      | TVar _ | Alien _ -> acc in
    let visible (answer : solution) =
      Pred.Map.fold (fun _ own acc ->
          Option.fold ~none:acc ~some:(reached answer acc) (value tdelta own))
        answer.sol Ints.empty in
    try
      let invariants = List.map (fun (p, answer) ->
          parts answer, parts (Pred.Map.find p than.sol))
          (Pred.Map.bindings general.sol) in
      let facts = concat_map (fun (_, (_, _, atoms)) -> atoms) invariants in
      let values, _ as matched = List.fold_left
          (fun acc ((vs, t1, _), (_, t2, _)) -> matching_all vs acc t1 t2)
          (VarMap.empty, []) invariants in
      let packages = Ints.union (visible than) (visible general) in
      follows facts matched (concat_map (fun ((_, _, atoms), _) -> atoms) invariants)
      && Pred.Map.for_all (fun p answer ->
          not (Option.fold ~none:false ~some:(fun i -> Ints.mem i packages) (package p))
          ||
          let vs, t1, atoms = parts answer
          and _, t2, given = parts (Pred.Map.find p general.rol) in
          let matched = matching_all vs (VarMap.empty, []) t1
              (Option.map (subst_typ values) t2) in
          follows (facts @ subst_formula values given) matched atoms) than.rol
    with Differ | Contradiction _ | NoAnswer _ | NumDefs.Projection_limit _
       | NumDefs.Coefficient_overflow _ -> false

  let run_with (s : session) ~branches (initial_state : state) =
    let settings = s.settings in
    let q = s.q in
    let q_ops = q.op in
    let orig_ren = s.orig_ren in
    let upward_of = s.upward_of in
    let tpar_vs = s.tpar_vs in
    let search_negatives = s.search_negatives in
    let chi_rec = s.chi_rec in
    let exty_of_chi = s.exty_of_chi in
    let allow_fractional = s.allow_fractional in

    let get_g_par brs0 rol =
      Pred.Map.mapi (fun pred _ ->
          try
            let pv =
              find_some (fun (br : u_subst_branch) ->
                  try
                    Some (find_some (fun (u : chiK_use) ->
                        if Pred.equal u.pred pred then Some u.param else None)
                        br.chiK_pos)
                  with Not_found -> None) brs0 in
            let pms =
              find_some (function
                  | Eqty (v, tpar, lc) when v = tdelta' ->
                    Some (Eqty (pv, tpar, lc))
                  | _ -> None)
                (snd (Pred.Map.find pred rol)) in
            [], [pms]
          with Not_found -> [], []) rol in

    let post_atoms rol =
      Pred.Map.fold (fun _ (_, phi) n -> n + List.length phi) rol 0 in

    let phase_on_exit (st : state) =
      Phase.observe_input st.phase (post_atoms st.solution.rol) in

    let step (st : state) : step_outcome =
      let round = st.phase.elapsed in
      s.last_round <- round;
      q.places := st.places;
      let facts = Phase.facts st.phase in
      settings.on_pass ~pass_count:st.phase.entries ~restart:facts.is_restart
        ~retry:(st.retry_proposal <> None) ~supplier:facts.recover_caps round;
      let flags = st.flags in
      let { sol = sol1; rol = rol1 } = st.solution in
      Quantifier.forget_places q [sol1; rol1];
      try
        let dropped_from_sol = ref false in
        let sol1 =
          if drop_crossparam_at_strengthening && facts.drop_crossparams then
            Pred.Map.map (fun (vs, cnj) ->
                vs,
                List.filter (fun c ->
                    let cvs = fvs_atom c in
                    let res =
                      atom_sort c <> Type_sort &&
                      VarSet.exists (fun v1 ->
                          VarSet.exists (fun v2 -> upward_of v1 v2) cvs) cvs in
                    if res then dropped_from_sol := true;
                    not res) cnj) sol1
          else sol1 in
        let dropped = !dropped_from_sol in
        let brs0 = Quantifier.sb_brs_PredU q sol1 branches in
        let g_par = get_g_par brs0 rol1 in
        let brs1 = Quantifier.sb_brs_PredB q rol1 g_par brs0 in
        let concls_under = subformulas_among ~on_visit:settings.on_premise_visit
            (List.map (fun (br : subst_branch) -> br.prem, br.concl) brs1) in
        (* The arms that are not dead, with the types that their facts give. *)
        let verif_arms = map_some (fun (br : subst_branch) ->
            let allconcl = List.concat (concls_under br.prem) in
            match MS.satisfiable q MS.empty_state (br.prem @ allconcl) with
            | state -> Some ({ br with concl = allconcl }, state.typ)
            | exception Contradiction _ -> None) brs1 in
        let verif_brs = List.map fst verif_arms in
        let guard =
          Pred.Map.fold (fun _ (_, cnj) acc -> acc @ cnj) sol1 [] in
        (* What an arm opens is a package of the enclosing definition, and all
           uses of the package have the parameters of its postcondition, apart
           from those that a recursive definition binds (#1397). The
           constraints say so only through the type of the [efunction], in
           branches that the arm does not reach (#1355). *)
        let opened (br : subst_branch) =
          if not settings.link_packages then []
          else List.filter_map (fun (u : chiK_use) ->
              if opens_other br.chiK_pos u then
                Option.map (fun post -> u, post) (Pred.Map.find_opt u.pred rol1)
              else None) br.chiK_neg in
        let own_params br = concat_map (fun ((u : chiK_use), (vs, post)) ->
            List.filter_map (function
                | Eqty (v, tpar, _) when v = tdelta' ->
                  Some (Eqty (u.param, parameters_at s u vs tpar, u.loc))
                | _ -> None) post) (opened br) in
        let bvs = Quantifier.bparams q in
        (* An arm can return a variable of the function around the package, such
           as the parameter [y] of [fun y -> efunction True -> (y, 4) | ...],
           whose type only a use of the function tells. When the use is in a
           recursive function, it stands under a premise that the arm lacks. The
           package would then hide the type, and two uses of the package would
           disagree (#1424). So the arm takes the type that the first pass finds,
           unless the premises tell it, which that pass does not have. *)
        let outer_variables () =
          List.fold_left (fun vs ((br : subst_branch), typ) ->
              List.fold_left (fun vs (u : chiK_use) ->
                  let anchor = Hashtbl.find q.chiK_anchor (Pred.id u.pred) in
                  VarSet.union vs (VarSet.filter (fun v ->
                      var_sort v = Type_sort && not (q.uni_v v)
                      && not (VarSet.mem v bvs) && not (upward_of v anchor))
                      (fvs_typ (subst_typ typ u.arg)))) vs br.chiK_pos)
            VarSet.empty verif_arms in
        let st =
          if not facts.is_prologue_keep_sol || st.arm_types = [] then st
          else { st with arm_types = known_types (outer_variables ()) st.arm_types } in
        (* The answer for a package joins the arms whose type is known. An arm
           that opens a package without an answer waits for it. In a chain of
           packages that takes a pass for each of them. *)
        let unknown (_, post) = not (VarSet.mem delta (fvs_formula post)) in
        let opens_unknown br =
          List.exists (fun (_, answer) -> unknown answer) (opened br) in
        (* An arm can return the result of a recursive call. While the answer
           for the package says nothing of its type, neither does the arm. Its
           join would give the package an index that no atom bounds, and that
           answer would justify the arm in every later pass (#1424). *)
        let says_nothing (_, post) =
          let value d = find_map (function
              | Eqty (v, t, _) when v = d -> Some t
              | _ -> None) post in
          match value tdelta, value tdelta' with
          | None, _ -> true
          | Some (TVar v), Some tpar -> not (VarSet.mem v (fvs_typ tpar))
          | Some _, _ -> false in
        let forwarded = lazy (concat_map (fun ((br : subst_branch), typ) ->
            List.filter (fun (u : chiK_use) ->
                List.exists (fun (call : chiK_use) ->
                    Pred.equal call.pred u.pred
                    && Option.fold ~none:false ~some:says_nothing
                      (Pred.Map.find_opt call.pred rol1)
                    && match subst_typ typ u.arg with
                    | TVar _ as t -> t = subst_typ typ call.arg
                    | _ -> false) br.chiK_neg) br.chiK_pos) verif_arms) in
        let awaits_itself u = List.memq u (Lazy.force forwarded) in
        (* An arm of a function can open the package of the function around it,
           which can in turn have an arm that opens the package of the first.
           When every arm of the packages without an answer waits, no pass would
           give them one, so the arms join as they are. *)
        let all_wait = lazy (not (List.exists (fun (br : subst_branch) ->
            List.exists (fun (u : chiK_use) ->
                match Pred.Map.find_opt u.pred rol1 with
                | Some answer -> unknown answer
                | None -> false) (List.filter (not % awaits_itself) br.chiK_pos)
            && not (opens_unknown br)) verif_brs)) in
        (* When a package has no other arm, its recursive arms join as they are. *)
        let has_other_arm = lazy (List.fold_left (fun preds (br : subst_branch) ->
            List.fold_left (fun preds (u : chiK_use) ->
                if awaits_itself u then preds else Pred.Map.add u.pred () preds)
              preds br.chiK_pos) Pred.Map.empty verif_brs) in
        let awaits_other_arm (u : chiK_use) =
          not st.join_recursive && awaits_itself u
          && Pred.Map.mem u.pred (Lazy.force has_other_arm) in
        let waits br u =
          awaits_other_arm u
          || opens_unknown br && not (Lazy.force all_wait) in
        let pc_step_res : (postcond_step, failure) result =
          if not facts.postconditions then
            Ok {
              sol = sol1;
              branches = brs1;
              abdsjelim = [];
              dissoc_abdsj = false;
              g_rol = rol1;
              g_rol_brs =
                List.map (fun (p, ans) -> p, ans, []) (Pred.Map.bindings rol1);
            }
          else
            let () =
              if not settings.link_packages
              && List.exists (fun (br : subst_branch) ->
                  List.exists (opens_other br.chiK_pos) br.chiK_neg) verif_brs
              then s.misses_parameters <- true in
            let g_collect broad =
              collect (concat_map (fun (br : subst_branch) ->
                  if br.is_nonrec || broad then
                    List.filter_map (fun (u : chiK_use) ->
                        if waits br u then None
                        else
                          let phi = Eqty (tdelta, u.arg, u.loc)
                                    :: own_params br @ br.prem @ br.concl in
                          Some (Pred.id u.pred, (br.prem, phi))) br.chiK_pos
                  else []) verif_brs) in
            let g_rol_map = g_collect (not facts.initial) in
            let g_rol_all =
              if facts.initial then lazy (g_collect true) else lazy [] in
            let abdsjelim_acc = ref [] in
            let dissoc_acc = ref false in
            let disjelim_err = ref None in
            let g_rol_brs = List.map (fun (pred, (_, old_ans)) ->
                let i = Pred.id pred in
                let anchor =
                  try Hashtbl.find q.chiK_anchor i
                  with Not_found -> assert false in
                match !disjelim_err with
                | Some _ -> pred, ([], []), []
                | None ->
                  try
                    let previous_type = find_map (function
                        | Eqty (TVar v, t, _) when v = delta -> Some t
                        | Eqty (t, TVar v, _) when v = delta -> Some t
                        | _ -> None) old_ans in
                    let cnjs =
                      try List.assoc i g_rol_map
                      with Not_found -> List.assoc i (Lazy.force g_rol_all) in
                    let cnjs = List.map (fun (prem, phi) ->
                        prem, st.arm_types @ phi) cnjs in
                    let param_bvs =
                      VarSet.filter (fun v ->
                          let b1 =
                            try q.find_b_of_v v with Not_found -> v in
                          upward_of b1 anchor && not (q.param_renaming v))
                        (VarSet.union bvs s.rigid_params) in
                    let up_of_anchor v = upward_of v anchor in
                    let residuum =
                      if use_solution_in_postcond then st.residual else [] in
                    match
                      Host.disjelim ~settings q_ops ?previous_type ~previous:old_ans
                        ~bvs ~param_bvs ~up_of_anchor
                        ~do_num:facts.num_postconditions
                        ~guess:facts.guess
                        ~initstep:facts.initial
                        ~keep_indices:st.keep_indices
                        ~residuum cnjs
                    with
                    | Error f ->
                      disjelim_err := Some (host_failure f);
                      pred, ([], []), []
                    | Ok (dissoc, g_abd, (g_vs, g_ans), g_brs) ->
                      dissoc_acc := !dissoc_acc || dissoc;
                      abdsjelim_acc := g_abd @ !abdsjelim_acc;
                      let ans = g_vs, g_ans in
                      pred,
                      (if facts.initial then connected [delta] ans else ans),
                      g_brs
                  with Not_found -> pred, ([], []), [])
                (Pred.Map.bindings rol1) in
            match !disjelim_err with
            | Some f -> Error f
            | None ->
              let abdsjelim = List.filter (function
                  | Eqty (TVar v, TCons (cn, _), _) when cn = tuple ->
                    not (Hashtbl.mem tpar_vs v)
                  | _ -> true) !abdsjelim_acc in
              (* The answer has to give an arm the type with the parameter. *)
              let abdsjelim = match st.borrow with
                | Borrowing types -> types @ abdsjelim
                | Untried | Gave_up -> abdsjelim in
              let lift_ex_types pred (g_vs, g_ans) =
                let fvs = VarSet.diff (fvs_formula g_ans)
                    (vars_of_list [delta; delta']) in
                let localvs = VarSet.inter (vars_of_list g_vs) fvs in
                let anchor =
                  try Hashtbl.find q.chiK_anchor (Pred.id pred)
                  with Not_found -> assert false in
                let pvs, e_vs = VarSet.partition
                    (fun v -> upward_of v anchor) fvs in
                let e_vs = VarSet.elements e_vs in
                let pvs = VarSet.elements (VarSet.diff pvs localvs) in
                let pvs, _uvs = List.partition
                    (fun v -> not (q.uni_v v) || VarSet.mem v bvs
                              || VarSet.mem v s.rigid_params) pvs in
                let targs = List.map (fun v -> TVar v) pvs in
                let tpar = TCons (tuple, targs) in
                e_vs, Eqty (tdelta', tpar, dummy_loc) :: g_ans in
              let context =
                VarSet.union (fvs_formula guard) (fvs_formula abdsjelim) in
              let occupied, fixed = List.fold_left
                  (fun (seen, shared) (_, (_, ans), brs_i) ->
                     let names = VarSet.union (fvs_formula ans)
                         (vars_of_map fvs_formula brs_i) in
                     VarSet.union seen names,
                     VarSet.union shared (VarSet.inter seen names))
                  (context, context) g_rol_brs in
              let rol1_list = Pred.Map.bindings rol1 in
              let _, g_rol_pairs = rev_fold_map2
                  (fun used (p1, old) (p2, (fresh, _ as incoming), brs_i) ->
                     assert (Pred.equal p1 p2);
                     let lifted = lift_ex_types p1 incoming in
                     let fresh = VarSet.diff (vars_of_list fresh) fixed in
                     let names, tpar, (vs, phi as result) =
                       MS.converge q.op ~occupied:used ~fresh
                         ~guard ~branches:brs_i ~initstep:facts.initial
                         ~recover_caps:facts.recover_caps
                         ~check_only:(not facts.widen)
                         old lifted in
                     let names, (vs, _ as result) =
                       match st.retry_proposal with
                       | None -> names, result
                       | Some previous ->
                         let occupied = add_vars (varmap_codom names)
                             (VarSet.union used (fvs_formula phi)) in
                         let extra =
                           retry_witness_names ~occupied ~fresh
                             ~parameters:(fvs_typ tpar)
                             (Pred.Map.find p1 previous) result in
                         let rename v =
                           try VarMap.find v extra with Not_found -> v in
                         varmap_merge (VarMap.map rename names) extra,
                         (List.map rename vs, hvsubst_formula extra phi) in
                     let anchor = Hashtbl.find q.chiK_anchor (Pred.id p1) in
                     if vs <> [] then
                       q.add_b_vs_of anchor
                         (varmap_of_assoc (List.map (fun v -> v, v) vs));
                     let brs_i = List.map (hvsubst_formula names) brs_i in
                     let used =
                       VarMap.fold (fun _ v acc -> VarSet.add v acc) names used in
                     used, ((p1, tpar), (p1, result, brs_i)))
                  occupied (List.rev rol1_list) (List.rev g_rol_brs) in
              let tpars, g_rol_brs = List.split g_rol_pairs in
              let g_rol = List.fold_left (fun m (p, ans2, _) ->
                  Pred.Map.add p ans2 m) Pred.Map.empty g_rol_brs in
              let g_par = get_g_par brs0 g_rol in
              (* Keep instantiated existential parameters when [tpar] has not
                 changed: overwriting them with [tpar] re-injects inner variables
                 that [recover_escaping] renames, breaking convergence and
                 weakening caller checks (#652). *)
              let old_tpar_of p =
                match Pred.Map.find_opt p rol1 with
                | None -> None
                | Some (_, old_phi) ->
                  List.find_map (function
                      | Eqty (v, t, _) when v = tdelta' -> Some t
                      | Eqty (t, v, _) when v = tdelta' -> Some t
                      | _ -> None) old_phi in
              let esb = List.map (fun (p, tpar) ->
                  let ex_i = Hashtbl.find exty_of_chi (Pred.id p) in
                  let same_tpar = old_tpar_of p = Some tpar in
                  let tpar_arity = match tpar with
                    | TCons (t, args) when t = tuple -> Some (List.length args)
                    | _ -> None in
                  ex_i, (same_tpar, tpar_arity, tpar)) tpars in
              let esb_typ = typ_map {
                  typ_id_map with
                  map_exty = fun ex_i args ->
                    match List.assoc_opt ex_i esb with
                    | None -> TCons (Extype ex_i, args)
                    | Some (same_tpar, tpar_arity, tpar) ->
                      match args with
                      | [TCons (t, targs)]
                        when same_tpar && t = tuple &&
                             tpar_arity = Some (List.length targs) ->
                        TCons (Extype ex_i, args)
                      | _ -> TCons (Extype ex_i, [tpar]);
                } in
              let esb_formula = map_eqty_types esb_typ in
              (* The parameters that [esb] writes into an answer belong to the
                 definition whose body makes the package. The answer for [b] can
                 name them only inside that definition. The order of the blocks
                 does not tell: nothing need separate a definition from one
                 inside or after it, and prenexing then puts both in one block
                 (#1360). An existential variable is no such parameter. It has one
                 value, so the answer can name it unless its block is later. *)
              let out_of_scope b v = match q.cmp_v b v with
                | Left_of -> true
                | Same_params -> false
                | Same_quant | Right_of -> q.uni_v v && not (upward_of v b) in
              let sol1 = Pred.Map.mapi (fun pred (vs, old_phi) ->
                  let i = Pred.id pred in
                  let recover_escaping =
                    try Hashtbl.find q.recover_escaping i
                    with Not_found -> VarMap.empty in
                  let phi =
                    subst_formula recover_escaping (esb_formula old_phi) in
                  match List.find_opt (not % q.positive_b) (q.find_b i) with
                  | None -> vs, phi
                  | Some b ->
                    let fvs = VarSet.elements
                        (VarSet.diff (fvs_formula phi)
                           (vars_of_list (delta :: delta' :: vs))) in
                    let ibvs = Hashtbl.find q.b_vs b in
                    let rvs = List.filter (fun v ->
                        VarSet.mem v ibvs && not (List.mem v vs)) fvs in
                    let nvs = List.filter (out_of_scope b) fvs in
                    let nvs =
                      varmap_of_assoc (List.map (fun v -> v, freshen_var v) nvs) in
                    let escaping_sb = Quantifier.renaming_sb nvs in
                    Hashtbl.replace q.recover_escaping i
                      (varmap_merge escaping_sb recover_escaping);
                    let phi = subst_formula escaping_sb phi in
                    if not (VarMap.is_empty nvs) then q.add_b_vs_of b nvs;
                    varmap_codom nvs @ rvs @ vs, phi) sol1 in
              let brs0 = Quantifier.sb_brs_PredU q sol1 branches in
              let brs1 = Quantifier.sb_brs_PredB q g_rol g_par brs0 in
              Ok {
                sol = sol1;
                branches = brs1;
                abdsjelim;
                dissoc_abdsj = !dissoc_acc;
                g_rol;
                g_rol_brs;
              } in
        match pc_step_res with
        | Error f ->
          (* A postcondition step failure bypasses the enclosing
             retries in [run_loop]. *)
          Step_abort { f with flags = merge_flags flags f.flags }
        | Ok pc ->
          let sol1 = pc.sol in
          let subst = Quantifier.sb_formula_pred q false pc.g_rol sol1 in
          let neg_cns1 = List.map (fun (more, prem, loc) ->
              let more = subst more in
              let premise = subst prem in
              Sort.{cell = more @ premise; premise; loc}) search_negatives in
          let bvs = Quantifier.bparams q in
          let recbvs = q.get_recbvs () in
          let nonparam_vars =
            List.fold_left (fun acc b ->
                try
                  let chi = q.find_chi b in
                  if q.is_chiK chi then VarSet.union acc (Hashtbl.find q.b_vs b)
                  else acc
                with Not_found -> acc)
              VarSet.empty q.negbs in
          let abd_brs : abd_branch list = List.map (fun (br : subst_branch) ->
              let chi_pos = List.map (fun (u : chi_use) ->
                  match u.arg with
                  | TVar b ->
                    (match Pred.Map.find_opt u.pred sol1 with
                     | Some (vs, _) ->
                       u.pred, Quantifier.matchup_vars ~self_owned:true q b vs
                     | None -> u.pred, VarMap.empty)
                  | _ -> assert false) br.chi_pos in
              { is_nonrec = br.is_nonrec; chi_pos; prem = br.prem; concl = br.concl })
              pc.branches in
          let abd_brs =
            if pc.abdsjelim = [] then abd_brs
            else { is_nonrec = true; chi_pos = []; prem = []; concl = pc.abdsjelim }
                 :: abd_brs in
          let xbvs = Hashtbl.fold (fun x xvs acc ->
              try
                if q.positive_b x then acc
                else (Quantifier.pred_of_id q (q.find_chi x), xvs) :: acc
              with Not_found -> acc) q.b_vs [] in
          let recover_caller =
            not (Pred.Map.is_empty rol1) &&
            st.retry_proposal = None &&
            facts.widen in
          let abd_res =
            Host.abd ~settings ~sort_negatives:facts.sort_negatives
              ~call_inputs:st.call_inputs q.op
              { bvs; rigid_params = s.rigid_params; under_contract = s.has_rigid; xbvs; orig_ren; b_of_v = q.find_b_of_v; upward_of; nonparam_vars;
                allow_fractional; round; trace_site = "main"; recover_caller;
                dissociate = facts.dissociate; neg_before_abd = settings.neg_before_abd; settle_types = q.settle_types ~bvs; any_negatives = neg_cns1 <> [] }
              ~discard:st.discard abd_brs neg_cns1 in
          match abd_res with
          | Error err ->
            let f = host_failure err in
            Step_backtrack { f with flags = replace_abd_flags ~base:flags ~call:f.flags }
          | Ok ((_cand_bvs, alien_eqs, (vs, ans)), abd_flags) ->
            let flags = replace_abd_flags ~base:flags ~call:abd_flags in
            let split_res =
              try
                if settings.check_negatives && facts.check_negatives then
                  List.iter (fun Sort.{cell; loc; _} ->
                      MS.check_neg_clause q ans (cell, loc)) neg_cns1;
                let ans_res, more_discard, ans_sol =
                  MS.split ~rigid_params:s.rigid_params true ~avs:vs ans ~bvs q in
                Ok (ans_res, more_discard, ans_sol)
              with
              | (NoAnswer (sort, _, _, _) | Contradiction (sort, _, _, _)) as exn ->
                Error { sort; exn; flags; limit = SearchChecks.is_solver_limit flags exn } in
            match split_res with
            | Error f -> Step_backtrack f
            | Ok (ans_res, more_discard, ans_sol) ->
              let more_discard =
                if VarMap.is_empty alien_eqs then more_discard
                else subst_formula alien_eqs more_discard in
              let ans_sb, _ =
                let cmp_v v1 v2 =
                  let c1 = VarSet.mem v1 bvs and c2 = VarSet.mem v2 bvs in
                  if c1 && c2 then Same_quant
                  else if c1 then Left_of
                  else if c2 then Right_of
                  else q.op.Defs.cmp_v v1 v2 in
                let q_op = { q.op with cmp_v } in
                MS.separate_subst ~avoid:bvs ~bvs ~apply:false q_op ans_res in
              let flags = { flags with unfinished_postcond = false } in
              let unfinished_postcond = ref [] in
              let postcond_forcing = ref [] in
              let postcond_restarted = ref false in
              let postcond_flags = ref flags in
              let rol2 =
                if not facts.postconditions then rol1
                else
                  List.fold_left (fun acc (pred, (gvs, g_ans), g_brs) ->
                      let i = Pred.id pred in
                      let tpar, g_ans = List.partition (function
                          | Eqty (tv, _, _) when tv = tdelta' -> true
                          | _ -> false) g_ans in
                      let tpar =
                        match tpar with
                        | [Eqty (_, tpar, _)] -> tpar
                        | _ -> assert false in
                      let source =
                        try
                          Some (List.find (function
                              | Eqty (tv, _, _) when tv = tdelta -> true
                              | Eqty (_, tv, _) when tv = tdelta -> true
                              | _ -> false) g_ans)
                        with Not_found -> None in
                      let source, source_vs =
                        match source with
                        | Some (Eqty (tv, src, lc)) when tv = tdelta ->
                          Some (lc, src), fvs_typ src
                        | Some (Eqty (src, tv, lc)) when tv = tdelta ->
                          Some (lc, src), fvs_typ src
                        | _ -> None, VarSet.empty in
                      let bs = List.filter (not % q.positive_b) (q.find_b i) in
                      let ds = List.map (fun b -> b, List.assoc b ans_sol) bs in
                      let dvs, dans = fold_map (fun dvs0 (b, (dvs, dans)) ->
                          let target, dans = List.partition (function
                              | Eqty (tv, _, _) when tv = TVar b -> true
                              | Eqty (_, tv, _) when tv = TVar b -> true
                              | _ -> false) dans in
                          let target =
                            match target with
                            | [Eqty (tv, tgt, lc)] when tv = TVar b -> Some (tgt, lc)
                            | [Eqty (tgt, tv, lc)] when tv = TVar b -> Some (tgt, lc)
                            | [] -> None
                            | _ :: _ -> assert false in
                          let sb =
                            List.map (fun (v, w) -> w, v)
                              (varmap_to_assoc (Hashtbl.find q.b_renaming b)) in
                          let sb = List.filter (fun (v, w) -> v <> w) sb in
                          let sb = Quantifier.renaming_assoc ((b, delta) :: sb) in
                          let sb, dans =
                            match source, target with
                            | None, _ | _, None -> sb, dans
                            | Some (_, src), Some (tgt, lc) ->
                              let target_cnj =
                                unify ~use_quants:false ~sb q.op
                                  [Eqty (tgt, src, lc)] in
                              let sb, more_dans =
                                MS.separate_sep_subst ~keep_uni:true ~apply:true
                                  q.op target_cnj in
                              let more_cnj =
                                assoc_to_formula
                                  (List.filter (fun (v, _) -> VarSet.mem v source_vs)
                                     (varmap_to_assoc sb)) in
                              sb, more_cnj @ more_dans @ dans in
                          let dvs = List.filter (fun v -> not (VarMap.mem v sb)) dvs in
                          dvs @ dvs0, subst_formula sb dans) [] ds in
                      let dvs = gvs @ dvs in
                      let dans = List.concat dans in
                      if dans <> [] then (
                        postcond_flags := { !postcond_flags with unfinished_postcond = true };
                        unfinished_postcond := (dans, (dvs, g_ans)) :: !unfinished_postcond;
                        let dvs_set = vars_of_list dvs in
                        let uvs = VarSet.diff dvs_set recbvs in
                        let q' = Quantifier.modify_uni ~uni_vars:uvs q in
                        (* An arm has to meet a demand on a parameter of an
                           invariant also when it does not mention the parameter.
                           The arm [7] meets [u ≤ δ] only for [u ≤ 7] (#1425). *)
                        let pbrs : abd_branch list = List.map (fun br ->
                            let known = VarSet.union recbvs (fvs_formula br) in
                            let b_ans = List.filter (fun c ->
                                var_subset (fvs_atom c) known) dans in
                            { is_nonrec = false; chi_pos = []; prem = br; concl = b_ans })
                            g_brs in
                        let places = !(q.places) in
                        if facts.forcing then
                          match
                            Host.abd ~settings ~sort_negatives:facts.sort_negatives
                              ~call_inputs:[] q'.op
                              { bvs = recbvs; rigid_params = s.rigid_params; under_contract = s.has_rigid; xbvs; orig_ren; b_of_v = q.find_b_of_v; upward_of;
                                nonparam_vars; allow_fractional; round; trace_site = "postcond";
                                recover_caller = false; dissociate = facts.dissociate;
                                neg_before_abd = settings.neg_before_abd; settle_types = q.settle_types ~bvs; any_negatives = false } ~discard:st.discard pbrs []
                          with
                          | Ok ((_, p_alien_eqs, (p_vs, dans_ans)), p_flags) ->
                            assert (VarMap.is_empty p_alien_eqs);
                            assert (p_vs = []);
                            postcond_flags :=
                              replace_abd_flags ~base:!postcond_flags ~call:p_flags;
                            postcond_forcing := dans_ans @ !postcond_forcing
                          | Error _ ->
                            (* A restart discards the failed attempt's flags. *)
                            q.places := places;
                            postcond_restarted := true);
                      let pvs = fvs_typ tpar in
                      let localvs = VarSet.diff (vars_of_list dvs) pvs in
                      let vs = VarSet.elements localvs @ VarSet.elements pvs in
                      let targs = List.map (fun v -> TVar v) (VarSet.elements pvs) in
                      let tpar' = TCons (tuple, targs) in
                      Pred.Map.add pred
                        (vs, Eqty (tdelta', tpar', dummy_loc) :: dans @ g_ans) acc)
                    Pred.Map.empty pc.g_rol_brs in
              let flags = !postcond_flags in
              let residual, _, ans_sol' =
                MS.split ~rigid_params:s.rigid_params false ~avs:[] !postcond_forcing ~bvs:recbvs q in
              let res_state = lazy (MS.satisfiable q MS.empty_state ans_res) in
              let unproved = List.filter (fun a ->
                  not (List.exists (eq_atom a) ans_res) &&
                  match a with
                  | A _ -> not (MS.implies q (Lazy.force res_state) [a])
                  | _ -> true) residual in
              match unproved with
              | a :: _ ->
                let sort = atom_sort a in
                let exn = NoAnswer (sort, "unproved postcondition residual",
                                    None, formula_loc unproved) in
                Step_backtrack
                  { sort; exn; flags; limit = SearchChecks.is_solver_limit flags exn }
              | [] ->
                let new_sbs, sol2_list =
                  List.split (List.map (fun (pred, (vs, ans)) ->
                      let i = Pred.id pred in
                      let ans = subst_formula ans_sb ans in
                      let bs = List.filter (not % q.positive_b) (q.find_b i) in
                      match bs with
                      | [] -> VarMap.empty, (pred, (vs, ans))
                      | [b] ->
                        let dvs, dans = List.assoc b ans_sol in
                        let _, g_ans = List.assoc b ans_sol' in
                        let dans =
                          subst_formula (VarMap.singleton b (tdelta, dummy_loc)) dans in
                        let cnj = g_ans @ dans @ ans in
                        (* [split] lists only the parameters it adds, but its
                           equations can mention one of [b] that an earlier
                           pass dropped from [vs]. *)
                        let owned = VarSet.diff
                            (VarSet.inter (Hashtbl.find q.b_vs b) (fvs_formula cnj))
                            (vars_of_list (dvs @ vs)) in
                        let vs' = dvs @ VarSet.elements owned @ vs in
                        let sb, (_, ans') = MS.simplify q.op ~bvs (vs', cnj) in
                        sb, (pred, (vs', ans'))
                      | _ -> assert false) (Pred.Map.bindings sol1)) in
                let new_sb = varmap_concat new_sbs in
                let sol2 = List.fold_left (fun acc (pred, (vs, ans)) ->
                    let ans = subst_formula new_sb ans in
                    let ans_vs = fvs_formula ans in
                    let vs = List.filter (fun v -> VarSet.mem v ans_vs) vs in
                    Pred.Map.add pred (vs, ans) acc) Pred.Map.empty sol2_list in
                if settings.answers_traced () then (
                  Pred.Map.iter (fun p ans ->
                      settings.on_answer ~round ~kind:Settings.Pre
                        (Pred.id p) (pr_to_str pr_ans ans)) sol2;
                  Pred.Map.iter (fun p ans ->
                      settings.on_answer ~round ~kind:Settings.Post
                        (Pred.id p) (pr_to_str pr_ans ans)) rol2);
                let map_subformula m2 m1 =
                  List.for_all2 (fun (p2, (_, a2)) (p1, (_, a1)) ->
                      assert (Pred.equal p2 p1);
                      subformula a2 a1)
                    (Pred.Map.bindings m2) (Pred.Map.bindings m1) in
                let finished1 = facts.postconditions && map_subformula sol2 sol1 in
                let finished2 = map_subformula rol2 rol1 in
                let finished3 = map_subformula rol1 rol2 in
                let repeated = not dropped && finished1 && finished2 && finished3 in
                (* The arms took their types from an earlier answer, so the
                   present one has to imply them. It can say more: the fields
                   of a type can alternate between a variable and its value. *)
                let arm_types_hold =
                  st.arm_types = [] ||
                  try MS.implies q (Lazy.force res_state) st.arm_types
                  with Contradiction _ -> false in
                (* Likewise for the parameters that the arms relied on. An arm
                   that still waits has not joined the answer. *)
                let own_params_hold () = List.for_all (fun br ->
                    match own_params br with
                    | [] when not (opens_unknown br) -> true
                    | params ->
                      (* An arm that no value reaches relies on nothing. *)
                      match MS.satisfiable q (Lazy.force res_state) br.prem with
                      | exception Contradiction _ -> true
                      | state ->
                        try not (opens_unknown br) && MS.implies q state params
                        with Contradiction _ -> false) brs1 in
                (* The other arms can leave the type open for good, as the
                   arms [True] and [1] do. The answers then repeat while a
                   recursive arm still waits. From the next pass on it joins
                   as it is, and has to reproduce the answer. *)
                let recursive_arms_joined =
                  not repeated ||
                  List.for_all (fun (br : subst_branch) ->
                      not (List.exists awaits_other_arm br.chiK_pos)) verif_brs in
                let join_recursive =
                  st.join_recursive
                  || not facts.initial && not recursive_arms_joined in
                let reproduced =
                  repeated && not pc.dissoc_abdsj && arm_types_hold
                  && own_params_hold () && recursive_arms_joined in
                (* An arm that returns an outer variable looks open when the
                   uses that type the variable stand under a further premise,
                   such as an unpacked result. Its index is then fresh in
                   each pass, and the answer constrains it each time. The
                   next pass gives the arm the type that the answer found,
                   and the postcondition covers it like any other arm. This
                   does not wait until the arms meet the callers' demands: with
                   a fresh index the open arm cannot meet one (#1472). *)
                let stalled_arms =
                  if not (repeated && pc.dissoc_abdsj) then VarSet.empty
                  else typed_vars (List.filter (fun a ->
                      not (unconstrained_indices [a] ans_res)) pc.abdsjelim) in
                (* The first pass has no answers for packages, so a type that
                   it finds comes from a use, and not from the package. *)
                let used_types =
                  if facts.postconditions || not settings.link_packages
                  then VarSet.empty else outer_variables () in
                let arm_types = known_types
                    (VarSet.union used_types
                       (VarSet.union (typed_vars st.arm_types) stalled_arms)) ans_res in
                (* When only dissociated indices keep this pass from converging,
                   the next one would repeat it. The answer states an index
                   for an open branch, which the branch can take when no atom
                   constrains its own, for as long as the answer stands. A
                   caller's demand on the result can be unmet only because the
                   open branch had an index of its own. The pass that takes the
                   index then meets the demand, and its answer can differ from
                   the last one. *)
                let keep_indices =
                  not !postcond_restarted
                  && (finished2 && finished3
                      && (st.keep_indices
                          || not facts.initial && repeated && pc.dissoc_abdsj
                             && unconstrained_indices pc.abdsjelim ans_res)
                      || st.keep_indices && finished1
                         && not flags.unfinished_postcond) in
                let finished = reproduced && not flags.unfinished_postcond in
                if not facts.initial && finished then
                  Step_converged {
                    session = s;
                    phase = phase_on_exit st;
                    final_round = round;
                    residual = ans_res;
                    solution = { sol = sol2; rol = rol2 };
                    flags;
                    borrow = st.borrow;
                    arm_types;
                    join_recursive;
                    places = !(q.places);
                    restore_tables = q.checkpoint ();
                  }
                else
                  let input_atoms = post_atoms rol1 and output_atoms = post_atoms rol2 in
                  let prologue_advance =
                    if facts.is_prologue_keep_sol && finished then
                      Phase.next settings st.phase {
                        input_atoms; output_atoms;
                        postcond_restarted = !postcond_restarted;
                        ready_to_widen = false;
                        request_supplier = false;
                        pure_finite_progress = false;
                        prologue_finished = true;
                      }
                    else None in
                  match prologue_advance with
                  | Some { next_phase; _ } ->
                    let next_discard =
                      if settings.use_prior_discards then st.discard
                      else Host.no_discard in
                    Step_advance_no_cut {
                      phase = next_phase;
                      discard = next_discard;
                      solution = { sol = sol1; rol = rol2 };
                      residual = ans_res;
                      retry_proposal = None;
                      flags;
                      seen_finite_states = st.seen_finite_states;
                      call_inputs = [];
                      keep_indices;
                      borrow = st.borrow;
                      arm_types;
                      join_recursive;
                      places = !(q.places);
                    }
                  | None ->
                    if facts.check_recursive_guards && not finished1 &&
                       st.retry_proposal = None && Host.is_empty_discard st.discard then
                      SearchChecks.check_recursive_guards q chi_rec branches
                        (List.map fst (Pred.Map.bindings sol1));
                    let pure_progress, next_history =
                      if st.phase.measure.rounds_left > 0 then false, st.seen_finite_states
                      else
                        MS.pure_finite_progress
                          ~enabled:settings.pure_lattice_bypass
                          ~history:st.seen_finite_states
                          ~dissoc_abdsj:pc.dissoc_abdsj
                          ~dropped_from_sol:dropped
                          ~rol1 ~rol2 ~sol1 ~sol2
                          ~sort_discards:(fun s -> Host.sort_discards s st.discard) in
                    let stalled = reproduced && flags.unfinished_postcond in
                    let request_supplier =
                      facts.can_try_supplier && stalled && settings.supplier_pass () in
                    (* A moving bound may still settle. Require the same
                       answers in both directions, with no one-pass inputs. *)
                    let ready_to_widen =
                      settings.widen_on_event && stalled && not facts.widen &&
                      st.retry_proposal = None && st.call_inputs = [] &&
                      map_subformula sol1 sol2 in
                    let events : Phase.events = {
                      ready_to_widen;
                      input_atoms; output_atoms;
                      postcond_restarted = !postcond_restarted;
                      request_supplier;
                      pure_finite_progress = pure_progress;
                      prologue_finished = false;
                    } in
                    match Phase.next settings st.phase events with
                    | None ->
                      let map_diff m2 m1 =
                        concat_map2 (fun (_, (_, a2)) (_, (_, a1)) ->
                            formula_diff a2 a1)
                          (Pred.Map.bindings m2) (Pred.Map.bindings m1) in
                      let unfinished1 = map_diff sol2 sol1 in
                      let unfinished2 = map_diff rol2 rol1 in
                      let unfinished3 = map_diff rol1 rol2 in
                      let loc = formula_loc
                          (concat_map fst !unfinished_postcond
                           @ unfinished1 @ unfinished2 @ unfinished3) in
                      let loc = if loc = dummy_loc then formula_loc ans_res else loc in
                      (* The next pass would get what this one got, and do the
                         same work with it. *)
                      let repeats =
                        Phase.settled st.phase events
                        && not dropped && not pc.dissoc_abdsj
                        && st.retry_proposal = None && st.call_inputs = []
                        && keep_indices = st.keep_indices
                        && join_recursive = st.join_recursive
                        && subformula arm_types st.arm_types
                        && subformula st.arm_types arm_types
                        && VarMap.equal (=) !(q.places) st.places
                        && same_solution st.solution { sol = sol2; rol = rol2 } in
                      let unmet =
                        if repeats then
                          unique_sorted
                            (List.map (unmet_requirement sol2) !unfinished_postcond)
                        else [] in
                      Step_abort (Problem.not_converging ~unmet ~flags loc)
                    | Some { next_phase; retry_phase; refilled } ->
                      (* An arm typed by an answer has an index of its own, and
                         nothing makes it meet a caller's demand: [x] with
                         [u ≤ x] does not meet [δ ≤ 3]. When the next pass would
                         repeat this one, the arm is open again and takes the
                         index of another arm, which meets the demand (#1472).
                         A type without an index borrows nothing and stays. *)
                      let index_free = List.filter (function
                          | Eqty (_, t, _) ->
                            VarSet.for_all (fun v -> var_sort v = Type_sort) (fvs_typ t)
                          | _ -> false) arm_types in
                      let borrow = match st.borrow with
                        | Untried when repeated && arm_types_hold && !postcond_restarted
                                       && List.compare_lengths index_free arm_types < 0
                                       && Phase.settled st.phase events -> Borrowing []
                        | Borrowing _ when !postcond_restarted -> Gave_up
                        | borrow -> borrow in
                      (* When that fails as well, or narrows the answer, the arm
                         takes the index of a parameter that bounds its own
                         (#1520). *)
                      let choices =
                        if settings.arm_parameters && st.borrow = Untried && borrow <> Untried
                        then parameter_types ~params:bvs arm_types else Seq.empty in
                      let keep_indices, arm_types = match borrow with
                        | Borrowing types -> true, index_free @ types
                        | Untried | Gave_up -> keep_indices, arm_types in
                      (* Snapshots compare finite projections only. A numeric
                         drop can make an old projection worth visiting again. *)
                      let next_history =
                        if refilled then Sorts.empty_finite_history else next_history in
                      let pure_finite_only =
                        MS.is_pure_finite_step
                          ~enabled:settings.pure_lattice_bypass
                          ~dissoc_abdsj:pc.dissoc_abdsj
                          ~dropped_from_sol:dropped
                          ~rol1 ~rol2 ~sol1 ~sol2 in
                      let next_discard =
                        if settings.use_prior_discards then st.discard
                        else Host.no_discard in
                      let next = {
                        phase = next_phase;
                        discard = next_discard;
                        solution = { sol = sol2; rol = rol2 };
                        residual = ans_res;
                        retry_proposal = None;
                        flags;
                        seen_finite_states = next_history;
                        call_inputs = [];
                        keep_indices;
                        borrow;
                        arm_types;
                        join_recursive;
                        places = !(q.places);
                      } in
                      Step_continue {
                        next;
                        at_parameter = choices;
                        retry_phase;
                        cuts = more_discard;
                        retry_proposal = pc.g_rol;
                        residual_for_retry = ans_res;
                        pure_finite_only;
                      }
      with
      | Sorts.Inconsistent_proposal (sort, exn) ->
        Step_backtrack { sort; exn; flags; limit = SearchChecks.is_solver_limit flags exn }
      | (NoAnswer (sort, _, _, _) | Contradiction (sort, _, _, _)) as exn ->
        (* Exceptions from [SearchChecks.check_recursive_guards] or other unguarded
           steps bypass the enclosing retries in [run_loop]. *)
        Step_abort { sort; exn; flags; limit = SearchChecks.is_solver_limit flags exn }
      | NumDefs.Coefficient_overflow source ->
        let exn = range_error s source (formula_loc st.residual) in
        Step_abort { sort = Num_sort; exn; flags; limit = false } in

    (* The state whose arms have just taken the index of another arm, with its
       tables and the types that give them the index of a parameter. *)
    let untried_parameters = ref None in
    let entered = ref initial_state.phase in
    (* Each ordinary advance, retry or resume decreases the pair
       (least postcondition atom count observed in widening, rounds left).
       The first widening input sets the baseline. Only a new low in the
       output restores the widening allowance, before charging the advance.
       A restart keeps the minimum. A retry takes both components from the
       failing descent, even when it returns to an earlier phase.

       An early jump charges even the strengthening rounds it skips.
       For initial budget B, first input n and allowance A, this gives at
       most B + 1 + n * A entries, plus the unretried prologue exemption
       and finite-domain steps. At zero credit the latter require a fresh
       semantic snapshot on advance or a fresh finite discard on retry.
       Both range over finite quotients between refills.

       [with_parameters] charges each of its attempts as a retry, so the
       same bound covers them. *)
    let rec run_loop (st : state) : run_outcome =
      let descent_of (st : state) =
        { d_phase = phase_on_exit st; d_seen_finite_states = st.seen_finite_states } in
      entered := st.phase;
      match step st with
      | Step_converged c -> Run_ok c
      | Step_backtrack f -> Backtrack (f, descent_of st)
      | Step_abort f -> Abort (f, descent_of st)
      | Step_advance_no_cut next_st -> run_loop next_st
      | Step_continue { next; at_parameter; retry_phase; cuts; retry_proposal; residual_for_retry;
                        pure_finite_only } ->
        (* The cut, the residual and the proposal name the copies that this pass
           made, so a retry keeps the pass's own changes to the tables and
           drops those of the later passes (#1471). *)
        let undo = q.checkpoint () in
        if not (Seq.is_empty at_parameter) then
          untried_parameters := Some (undo, next, at_parameter);
        match with_parameters (run_loop next) with
        | Run_ok _ as res -> res
        | Abort _ as abort -> abort
        | Backtrack (orig_f, d) ->
          match Host.cut orig_f.sort cuts st.discard with
          | None -> Abort (orig_f, d)
          | Some (cut_sort, next_discard) ->
            let allow_finite_retry =
              d.d_phase.measure.rounds_left <= 0 &&
              pure_finite_only &&
              MS.has_new_finite_discard ~sort:cut_sort
                ~prev:(Host.sort_discards cut_sort st.discard)
                ~next:(Host.sort_discards cut_sort next_discard) in
            match Phase.retry ~allow_finite_retry retry_phase ~after_failure:d.d_phase with
            | None ->
              let loc = match orig_f.exn with
                | NoAnswer (_, _, _, lc) | Contradiction (_, _, _, lc)
                  when not (same_loc lc dummy_loc) -> lc
                | _ -> formula_loc cuts in
              Abort (Problem.not_converging ~flags:orig_f.flags loc, d)
            | Some retry_phase ->
              undo ();
              let retry_st = {
                st with
                phase = retry_phase;
                discard = next_discard;
                residual = residual_for_retry;
                retry_proposal = Some retry_proposal;
                seen_finite_states = d.d_seen_finite_states;
              } in
              if is_reachable_assert orig_f.exn then
                let saved_round = s.last_round in
                let keep_original after_d =
                  s.last_round <- saved_round;
                  Backtrack (orig_f, after_d) in
                let retry_st = {
                  retry_st with
                  flags = clear_num_budget_flags retry_st.flags;
                } in
                match run_loop retry_st with
                | Run_ok conv ->
                  Run_ok {
                    conv with
                    flags = Problem.merge_num_abd_flags orig_f.flags conv.flags;
                  }
                | Backtrack (retry_f, rd) when retry_f.limit ->
                  Backtrack (retry_f, rd)
                | Abort (retry_f, rd) when retry_f.limit ->
                  Abort (retry_f, rd)
                | Backtrack (_, rd) | Abort (_, rd) -> keep_original rd
              else if cut_sort = Type_sort then
                let saved_round = s.last_round in
                let keep_original after_d =
                  s.last_round <- saved_round;
                  Backtrack (orig_f, after_d) in
                match run_loop retry_st with
                | Backtrack ({ sort = Type_sort;
                               exn = NoAnswer (Type_sort, "term abduction failed", _, _); _ },
                             rd)
                | Abort ({ sort = Type_sort;
                           exn = NoAnswer (Type_sort, "term abduction failed", _, _); _ },
                         rd) ->
                  keep_original rd
                | other -> other
              else
                run_loop retry_st
    (* An arm takes the index of a parameter when that of another arm fails, or
       makes the answer ask more of the callers than it did before. In the
       second case the answer with the parameter has to be the more general one
       (#1520). The attempts come before the cuts, which can spend all the
       rounds. They can leave too few for the cuts or for a resumed search, so
       the driver repeats such a search without them. *)
    and with_parameters res =
      let narrows (st : state) (c : converged) =
        not (asks_no_more ~before:st.solution c.solution) in
      match !untried_parameters, res with
      | Some (undo, st, choices),
        ((Backtrack _ | Abort _) | Run_ok { borrow = Borrowing []; _ })
        when (match res with
            | Run_ok c -> narrows st c
            | Backtrack _ | Abort _ -> true) ->
        untried_parameters := None;
        let restore = q.checkpoint () in
        let rec attempt best round (after : Phase.t) seen choices =
          (* A wrong choice can use up its rounds, so a choice gets an equal
             share with those after it, of two rounds at least. The share
             counts eight choices at most, which keeps the count cheap. The
             rounds alone limit how many choices are tried. *)
          let left = after.measure.rounds_left in
          let covered = Seq.length (Seq.take (min 8 (left / 2)) choices) in
          let kept = left - left / max 1 covered in
          match Phase.retry ~allow_finite_retry:false st.phase
                  ~after_failure:(Phase.set_aside kept after) with
          | None -> best, round, after, seen
          | Some phase ->
            match choices () with
            | Seq.Nil -> best, round, after, seen
            | Seq.Cons (types, choices) ->
              let back = Phase.give_back kept in
              s.tried_parameters <- true;
              undo ();
              let found =
                try Some (run_loop {
                    st with
                    phase; seen_finite_states = seen;
                    borrow = Borrowing types;
                    arm_types = st.arm_types @ types })
                with NoAnswer _ | Contradiction _ | NumDefs.Projection_limit _
                   | NumDefs.Guard_search_limit _
                   | NumDefs.Coefficient_overflow _ -> None in
              match found with
              | None -> attempt best round (back !entered) seen choices
              | Some (Backtrack (_, d) | Abort (_, d)) ->
                attempt best round (back d.d_phase) d.d_seen_finite_states choices
              | Some (Run_ok c as found) ->
                let better = match best with
                  | Backtrack _ | Abort _ -> true
                  | Run_ok b ->
                    as_general s ~than:b.solution c.solution
                    && not (as_general s ~than:c.solution b.solution) in
                let best, round =
                  if better then found, s.last_round else best, round in
                if better && not (narrows st c) then best, round, back c.phase, seen
                else attempt best round (back c.phase) seen choices in
        let after, seen = match res with
          | Run_ok c -> c.phase, st.seen_finite_states
          | Backtrack (_, d) | Abort (_, d) -> d.d_phase, d.d_seen_finite_states in
        let best, round, after, seen = attempt res s.last_round after seen choices in
        s.last_round <- round;
        let charge = Phase.charge ~after in
        let failed (d : descent) =
          restore ();
          { d_phase = charge d.d_phase; d_seen_finite_states = seen } in
        (match best with
         | Run_ok c -> restore_tables c; Run_ok { c with phase = charge c.phase }
         | Backtrack (f, d) -> Backtrack (f, failed d)
         | Abort (f, d) -> Abort (f, failed d))
      | _ -> res in
    q.places := initial_state.places;
    let undo = q.checkpoint () in
    match run_loop initial_state with
    | Run_ok _ as res -> res
    | (Backtrack _ | Abort _) as res -> undo (); res
    | exception exn ->
      let bt = Printexc.get_raw_backtrace () in
      undo ();
      Printexc.raise_with_backtrace exn bt

  let select_branches (s : session) = function
    | None -> s.branches
    | Some branches ->
      if List.exists (fun (br : raw_branch) ->
          List.exists (function CFalse _ -> true | _ -> false) br.concl)
          branches
      then
        invalid_arg
          "Search.Make: negative (CFalse) checks belong to prepare, not ~branches";
      branches

  let run (s : session) ?branches ?(call_inputs = []) () =
    let branches = select_branches s branches in
    s.restart ();
    let initial_state = {
      phase = Phase.initial s.settings;
      discard = Host.no_discard;
      solution = s.init_solution;
      residual = [];
      retry_proposal = None;
      flags = Defs.empty_solver_flags;
      seen_finite_states = Sorts.empty_finite_history;
      call_inputs;
      keep_indices = false;
      borrow = Untried;
      arm_types = [];
      join_recursive = false;
      places = VarMap.empty;
    } in
    run_with s ~branches initial_state

  let resume (seed : seed) ?branches ?(call_inputs = []) () =
    let s = seed.session in
    let branches = select_branches s branches in
    (* A refill can follow finite progress at zero. History is local to
       this run, whose branches may differ from the previous run's.
       Each resume spends a round and preserves the minimum. *)
    seed.restore_tables ();
    let initial_state = {
      phase = seed.phase;
      discard = Host.no_discard;
      solution = seed.solution;
      residual = [];
      retry_proposal = None;
      flags = seed.flags;
      seen_finite_states = Sorts.empty_finite_history;
      call_inputs;
      keep_indices = false;
      borrow = seed.borrow;
      arm_types = seed.arm_types;
      join_recursive = seed.join_recursive;
      places = seed.places;
    } in
    run_with s ~branches initial_state

  let check_arm (s : session) residual_state rol sol (arm_prem, arm_guard, arm_loc) =
    let cnj =
      Quantifier.sb_formula_pred ~readonly:true s.q false rol sol arm_prem @
      Quantifier.sb_formula_pred ~readonly:true s.q true rol sol arm_guard in
    try
      ignore (MS.satisfiable ~charge_label:"check_arm.satisfiable"
                s.q residual_state cnj);
      None
    with
    | Contradiction (sort, _, _, _) -> Some (sort, arm_loc)
    | Sort.Charge_limit -> None

  let check ?allow_export ~can_export (conv : converged) : (checked, refusal) result =
    let s = conv.session in
    restore_tables conv;
    let { residual = ans_res; solution = { sol; rol }; _ } = conv in
    (* Refusals after convergence must not inherit budget or dead-code
       flags left behind by earlier passes (#363). *)
    let settle_flags = ref Defs.empty_solver_flags in
    try
      let residual = MS.solve_premise s.q MS.empty_state ans_res in
      let residual_state = MS.extend MS.empty_state residual in
      let can_export =
        can_export && s.check_only = [] && conv.phase.measure.rounds_left > 0 in
      let rigid_precond =
        if VarSet.is_empty s.rigid_params then []
        else
          let rigid_num_atoms phi =
            List.filter (function
                | A (Num_atom a) -> VarSet.subset (NumDefs.fvs_atom a) s.rigid_params
                | _ -> false) phi in
          let prems =
            List.filter_map (fun (br : Problem.raw_branch) ->
                if VarSet.disjoint s.rigid_params
                     (VarSet.union (fvs_formula br.prem) (fvs_formula br.concl))
                then None
                else Some (rigid_num_atoms br.prem))
              s.branches
            @ List.filter_map (fun (cnj, _) ->
                if VarSet.disjoint s.rigid_params (fvs_formula cnj) then None
                else Some (rigid_num_atoms cnj))
              s.neg_cns in
          match prems with
          | [] -> []
          | first :: rest ->
            List.filter (function
                | A (Num_atom a) ->
                  List.for_all (fun p ->
                      List.exists (function
                          | A (Num_atom b) -> NumDefs.eq_atom a b
                          | _ -> false) p)
                    rest
                | _ -> false)
              first in
      match
        Checks.check_hidden_extrema s.q
          ~row_budget:s.settings.hidden_extremum_rows ?allow_export
          ~can_export ~rigid_params:s.rigid_params ~rigid_precond
          ~written:s.written
          ~brs:s.branches ~rol ~sol ans_res
      with
      | Error proposal ->
        (* The guard can mention copies of variables that the check made. *)
        Error (Proposed (proposal, { conv with restore_tables = s.q.checkpoint () }))
      | Ok replacement ->
        let residual_state, residual = match replacement with
          | None -> residual_state, residual
          | Some num_formula ->
            MS.replace_sort ~sort:Num_sort residual_state num_formula,
            { residual with cnj_num = NumLogic.sort_formula num_formula } in
        List.iter (fun (cnj, loc) ->
            let reachable =
              try
                let guard = Quantifier.sb_formula_pred s.q false rol sol cnj in
                (* The guard and the residual may each admit integers while
                   their conjunction admits only fractional solutions. *)
                let more = MS.solve_premise s.q residual_state guard in
                MS.satisfiable_sorted (update_sep ~typ_updated:true ~more residual)
              with Contradiction _ -> false in
            if reachable then
              raise (Contradiction (Type_sort, reachable_assert_msg, None, loc)))
          s.neg_cns;
        (match s.on_unreachable_arm with
         | None when s.settings.nodeadcode ->
           List.iter (fun arm ->
               match check_arm s residual_state rol sol arm with
               | None -> ()
               | Some (sort, arm_loc) ->
                 settle_flags := { !settle_flags with deadcode = true };
                 raise (Contradiction (sort, unreachable_arm_msg, None, arm_loc)))
             s.arms
         | _ -> ());
        List.iter (fun (arm_prem, arm_guard, sig_cn, lc) ->
            let reachable =
              match check_arm s residual_state rol sol (arm_prem, arm_guard, lc) with
              | Some _ -> false
              | None ->
                let cnj =
                  Quantifier.sb_formula_pred ~readonly:true s.q false rol sol
                    (arm_guard @ arm_prem) in
                let num_cn =
                  map_some (function A (Num_atom a) -> Some a | _ -> None) cnj in
                num_cn = []
                || NumLogic.satisfiable_sorted ~max_rows:s.settings.hidden_extremum_rows num_cn in
            if reachable then
              ignore
                (SearchChecks.check_rigid_inhabited
                   ~max_rows:s.settings.hidden_extremum_rows lc sig_cn))
          s.rigid_inhabs;
        if s.has_rigid then
          SearchChecks.check_rigid_branches s.q
            ~max_rows:s.settings.hidden_extremum_rows
            ~integer_witnesses:s.settings.integer_witnesses
            ~brs:s.branches ~rol ~sol ans_res;
        Ok { converged = conv; residual_state; restore_checked = s.q.checkpoint () }
    with
    | (NoAnswer (sort, _, _, _) | Contradiction (sort, _, _, _)) as exn ->
      let flags = !settle_flags in
      Error (Refused { sort; exn; flags; limit = SearchChecks.is_solver_limit flags exn })
    | NumDefs.Coefficient_overflow source ->
      let flags = !settle_flags in
      let exn = range_error s source (formula_loc conv.residual) in
      Error (Refused { sort = Num_sort; exn; flags; limit = false })

  let solution (c : checked) = c.converged.solution

  let owner_implies (s : session) ~owner ~(solution : solution) formula =
    let pred = PredVarU (s.q.find_chi owner, TVar owner, dummy_loc) in
    let phi = Quantifier.sb_atom_pred s.q false solution.rol solution.sol pred in
    let st = MS.satisfiable s.q MS.empty_state phi in
    MS.implies s.q st formula

  (* A package has an entry in [new_ex_types] for each copy of its [efunction]:
     see [Terms.comparison_arms]. The search gives the parameters of the package
     to the result of one copy. Equations for the others would say nothing new
     there, but can lead it to a stronger guard, so they come after the answer. *)
  let parameters_of_copies s ans_sb =
    let packages = List.map fst s.new_ex_types in
    let copied = List.filter (fun ety ->
        List.compare_length_with (List.filter (( = ) ety) packages) 1 > 0)
        (List.sort_uniq compare packages) in
    List.concat_map (fun ety ->
        let uses = List.concat_map (fun (br : Problem.raw_branch) ->
            List.filter_map (function
                | PredVarB (chi, _, param, loc)
                  when Hashtbl.find_opt s.exty_of_chi chi = Some ety ->
                  Some (subst_typ ans_sb param, loc)
                | _ -> None) br.concl) s.branches in
        match List.find_map (function
            | TCons _ as params, _ -> Some params
            | _ -> None) uses with
        | None -> []
        | Some params ->
          List.filter_map (function
              | TVar v, loc when not (VarSet.mem v (fvs_typ params)) -> Some (v, (params, loc))
              | _ -> None) uses) copied

  let finish ({ converged; residual_state; restore_checked } : checked) :
      (solve_result, failure) result =
    let s = converged.session in
    restore_checked ();
    let { final_round; residual = ans_res; solution = { sol; rol }; _ } = converged in
    try
      (match s.on_unreachable_arm with
       | Some report ->
         List.iter (fun arm ->
             match check_arm s residual_state rol sol arm with
             | None -> ()
             | Some (sort, arm_loc) -> report sort arm_loc)
           s.arms
       | None -> ());
      let bvs = Quantifier.bparams s.q in
      let q_op =
        let cmp_v v1 v2 =
          let c1 = VarSet.mem v1 bvs and c2 = VarSet.mem v2 bvs in
          if c1 && c2 then Same_quant
          else if c1 then Left_of
          else if c2 then Right_of
          else s.q.op.Defs.cmp_v v1 v2 in
        { s.q.op with cmp_v } in
      let ans_sb, _ = MS.separate_subst ~bvs ~apply:false q_op ans_res in
      let solved_packages = List.map (fun (ex_i, _) ->
          let _, exphi, ty, _, pvs = Hashtbl.find sigma (Extype ex_i) in
          let ty = match ty with [ty] -> ty | _ -> assert false in
          let chi_i, t1, t2 =
            match exphi with
            | PredVarB (chi_i, t1, t2, _) :: _ -> chi_i, t1, t2
            | _ -> assert false in
          assert (ty = t1 && t1 = tdelta);
          assert (t2 = tdelta' && pvs = [delta']);
          let chi_vs, phi =
            match Pred.Map.find_opt (Pred.make ~kind:Postcondition chi_i) rol with
            | Some ans -> ans
            | None -> [], [] in
          let sb, rphi =
            MS.separate_subst ~bvs:(vars_of_list (chi_vs @ pvs))
              ~keep_on_overflow:true ~apply:true q_op phi in
          let sb = update_sb ~more_sb:ans_sb sb in
          let sb = List.map (function
              | v, (TVar v2, lc) when v2 = delta || v2 = delta' ->
                v2, (TVar v, lc)
              | sv -> sv) (varmap_to_assoc sb) in
          let sb = varmap_of_assoc sb in
          let params =
            match VarMap.find_opt delta' sb with
            | Some (TCons (t, args), _) when t = tuple ->
              Some (package_parameters args)
            | _ -> None in
          ex_i, (ty, sb, rphi, params))
          s.new_ex_types in
      let copied = parameters_of_copies s ans_sb in
      let ans_res = subst_formula (varmap_of_assoc copied) ans_res
        @ List.map (fun (v, (params, loc)) -> Eqty (TVar v, params, loc)) copied in
      let unwrap_exty = typ_map {
          typ_id_map with
          map_exty = fun ex_i args ->
            match args, List.assoc_opt ex_i solved_packages with
            | [TCons (t, targs)], Some (_, _, _, params) when t = tuple ->
              TCons (Extype ex_i, match params with
                | Some (own, _) when List.compare_lengths own targs = 0 ->
                  map_some2 (fun param targ ->
                      Option.map (fun _ -> targ) param) own targs
                | _ -> targs)
            | _ -> TCons (Extype ex_i, args);
        } in
      let esb_formula = map_eqty_types unwrap_exty in
      let ans_res = esb_formula ans_res in
      let sol_out =
        List.map (fun (p, (vs, ans)) -> Pred.id p, (vs, esb_formula ans))
          (Pred.Map.bindings sol) in
      let packages = List.map (fun (ex_i, (ty, sb, rphi, params)) ->
          let pvs, equations =
            match params with
            | Some (own, equations) -> List.filter_map Fun.id own, equations
            | None ->
              (try VarSet.elements (fvs_typ (fst (VarMap.find delta' sb)))
               with Not_found -> [delta']), [] in
          let rty = unwrap_exty (subst_typ sb ty)
          and rphi = esb_formula (equations @ subst_formula sb rphi) in
          let allvs =
            add_vars pvs (VarSet.union (fvs_formula rphi) (fvs_typ rty)) in
          let ety_n = Extype ex_i in
          ety_n, (VarSet.elements allvs, rphi, [rty], ety_n, pvs))
          solved_packages in
      let final_q_ops = {
        s.q.op with
        b_renaming = (fun b ->
            try Hashtbl.find s.q.b_renaming b with Not_found -> VarMap.empty);
      } in
      Ok {
        q_ops = final_q_ops;
        residual = ans_res;
        sol = sol_out;
        packages;
        flags = Defs.empty_solver_flags;
        last_round = final_round;
      }
    with
    | (NoAnswer (sort, _, _, _) | Contradiction (sort, _, _, _)) as exn ->
      let flags = Defs.empty_solver_flags in
      Error { sort; exn; flags; limit = SearchChecks.is_solver_limit flags exn }
    | NumDefs.Coefficient_overflow source ->
      let flags = Defs.empty_solver_flags in
      let exn = range_error s source (formula_loc ans_res) in
      Error { sort = Num_sort; exn; flags; limit = false }

  let default_check conv =
    match check ~can_export:false conv with
    | Ok checked -> Ok checked
    | Error (Refused f) -> Error f
    | Error (Proposed _) -> assert false

  let finalize ?(check = default_check)
      ?(before_end = fun _ _ -> ())
      (conv : converged) :
      (solve_result, failure * int) result =
    let s = conv.session in
    match
      match check conv with
      | Error f -> Error f
      | Ok checked ->
        if checked.converged.session != s then
          invalid_arg "Search.Make.finalize: checked result belongs to a different session";
        finish checked
    with
    | Ok result ->
      before_end (Some result.flags) result.last_round;
      s.settings.on_solve_end "converged" result.last_round;
      Ok result
    | Error f ->
      before_end (Some f.flags) s.last_round;
      s.settings.on_solve_end "failed-after-convergence" s.last_round;
      Error (f, s.last_round)
    | exception exn ->
      let bt = Printexc.get_raw_backtrace () in
      before_end None s.last_round;
      s.settings.on_solve_end "failed-after-convergence" s.last_round;
      Printexc.raise_with_backtrace exn bt

  let solve (s : session) ?seed ?branches ?(call_inputs = []) () =
    (match seed with
     | Some seed when seed.session != s ->
       invalid_arg "Search.Make.solve: seed belongs to a different session"
     | _ -> ());
    let branches = select_branches s branches in
    s.settings.on_solve_begin ();
    let outcome =
      try
        match seed with
        | Some seed -> resume seed ~branches ~call_inputs ()
        | None -> run s ~branches ~call_inputs ()
      with exn ->
        let bt = Printexc.get_raw_backtrace () in
        let status = match exn with
          | NoAnswer (_, "Answers do not converge", _, _) -> "timeout"
          | _ -> "failed" in
        s.settings.on_solve_end status s.last_round;
        Printexc.raise_with_backtrace exn bt in
    match outcome with
    | Backtrack (f, _) | Abort (f, _) ->
      s.settings.on_solve_end
        (if f.flags.iter_timeout then "timeout" else "failed")
        s.last_round;
      Error (f, s.last_round)
    | Run_ok conv ->
      finalize conv

  let solve_clauses ~(settings : Settings.t) ?call_inputs
      ~check_only ~arms ?on_unreachable_arm ?written ?rigid_params ?rigid_inhabs
      q_ops new_ex_types exty_res_chi brs =
    let s =
      prepare ~settings ~check_only ~arms ?on_unreachable_arm ?written ?rigid_params
        ?rigid_inhabs q_ops new_ex_types exty_res_chi brs in
    solve s ?call_inputs ()
end
