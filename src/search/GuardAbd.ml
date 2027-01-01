(** Pure, explicitly budgeted guard-hole abduction and scoped branch
    verification for [if ?], [eif ?], and [when ?] (#432).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Aux
open Defs
open Terms

type feasibility =
  | Feas_sat
  | Feas_unsat
  | Feas_unknown of string

(* Whether one of several premises is feasible. *)
let any_feasible feas =
  let unknown = function Feas_unknown _ -> true | _ -> false in
  if List.mem Feas_sat feas then Feas_sat
  else Option.value (List.find_opt unknown feas) ~default:Feas_unsat

type check_verdict =
  | Checks
  | Fails of string option
  | Undecided of string
  | No_shared_index

let no_shared_index = "no single index was found for all inner branches"

let undecided_reason = function
  | Undecided r -> Some r
  | No_shared_index -> Some no_shared_index
  | Checks | Fails _ -> None

type abduce_result =
  | Abduced of NumDefs.atom list
  | No_guard_needed
  | Failed of string
  | Undecided_abd of string

(** Step IDs identify enclosing scopes. The formulas are in premise order,
    which can differ from nesting order for deferred let openings. *)
type guard_premise = (int * Terms.formula) list

type scoped_problem = {
  q : Defs.quant_ops;
  prefix : NumQuery.quant_block list;
  branches : (guard_premise * Terms.formula) list;
  arms : (guard_premise * Terms.formula * Defs.loc) list list;
  nodeadcode : bool;
  has_unresolved_local_pred : bool;
  notex_violation : string option;
}

type atom_verdict =
  | Atom_entailed
  | Atom_counterexample
  | Atom_unknown of string

let has_int_var atoms =
  VarSet.exists (fun v -> var_sort v = Int_sort) (NumDefs.fvs_formula atoms)

let has_non_lin_or_ext atoms =
  List.exists (fun a ->
      NumDefs.is_nonlinear_atom a
      || match a with NumDefs.Opti _ | NumDefs.Subopti _ -> true | _ -> false)
    atoms

let has_extremum atoms =
  List.exists (function NumDefs.Opti _ | NumDefs.Subopti _ -> true | _ -> false) atoms

let is_linear_int_atom a =
  NumLogic.is_linear_atom a
  && VarSet.for_all (fun v -> var_sort v = Int_sort) (NumDefs.fvs_atom a)

(* Certify sorted feasibility via an explicit witness, never accepting a
   budget-exhausted [true] from [satisfiable_sorted_charged]. *)
let check_feasible ~max_rows atoms =
  if atoms = [] then Feas_sat
  else if List.exists NumDefs.is_nonlinear_atom atoms then
    Feas_unknown "nonlinear numeric constraint"
  else
    let charge = NumLogic.row_charge (Some max_rows) in
    try
      match NumLogic.satisfiable_charged ~charge atoms with
      | Left _ -> Feas_unsat
      | Right _ ->
        let hit_limit = ref false in
        let checked_charge n =
          try charge n
          with NumLogic.Projection_limit _ as exn ->
            hit_limit := true;
            raise exn in
        let sat =
          NumLogic.satisfiable_sorted_charged ~charge:checked_charge
            ~on_limit:false atoms in
        if !hit_limit then Feas_unknown "numeric projection limit"
        else if not sat then Feas_unsat
        else
          match NumQuery.constant_witness ~max_rows ~integer:false
                  (NumDefs.Cst (0, 1)) atoms dummy_loc with
          | Some _ -> Feas_sat
          | None -> Feas_unknown "numeric witness search limit"
    with
    | NumLogic.Projection_limit _ -> Feas_unknown "numeric projection limit"
    | NumLogic.Nonlinear_elimination -> Feas_unknown "nonlinear elimination limit"
    | NumDefs.Coefficient_overflow _ ->
      Feas_unknown "numeric coefficient overflow"

let has_counterexample ~max_rows prem_num a =
  if List.exists NumDefs.is_nonlinear_atom (a :: prem_num) then
    Atom_unknown "nonlinear numeric entailment"
  else if not (has_int_var (a :: prem_num)) && not (has_non_lin_or_ext (a :: prem_num)) then
    (* Pure linear rational arithmetic: check entailment directly before
       concluding a counterexample exists. *)
    let charge = NumLogic.row_charge (Some max_rows) in
    (try
       match NumLogic.satisfiable_charged ~charge prem_num with
       | Left _ -> Atom_entailed
       | Right st ->
         if NumLogic.implies_cnj_charged ~charge st [a] then Atom_entailed
         else Atom_counterexample
     with
     | NumLogic.Projection_limit _ -> Atom_unknown "numeric projection limit"
     | NumLogic.Nonlinear_elimination -> Atom_unknown "nonlinear elimination limit"
     | NumDefs.Coefficient_overflow _ ->
       Atom_unknown "numeric coefficient overflow")
  else
    let check_branch pairs =
      let is_int (hi, lo, _) =
        subsort (NumDefs.term_sort (NumDefs.diff hi lo)) Int_sort in
      if List.for_all is_int pairs then
        let neg = List.map (fun (hi, lo, lc) ->
            NumDefs.Leq (NumDefs.Add [lo; NumDefs.Cst (1, 1)], hi, lc)) pairs in
        match check_feasible ~max_rows (neg @ prem_num) with
        | Feas_sat -> Atom_counterexample
        | Feas_unsat -> Atom_entailed
        | Feas_unknown r -> Atom_unknown r
      else
        let rec try_shifts = function
          | [] -> Atom_unknown "strict numeric counterexample not found"
          | k :: rest ->
            let neg = List.map (fun ((hi, lo, lc) as p) ->
                let eps = if is_int p then NumDefs.Cst (1, 1) else NumDefs.Cst (1, k) in
                NumDefs.Leq (NumDefs.Add [lo; eps], hi, lc)) pairs in
            match check_feasible ~max_rows (neg @ prem_num) with
            | Feas_sat -> Atom_counterexample
            | Feas_unsat -> try_shifts rest
            | Feas_unknown _ when rest <> [] -> try_shifts rest
            | Feas_unknown r -> Atom_unknown r in
        try_shifts [1; 1024; 1_000_000] in
    let rec check_any unknown = function
      | [] ->
        (match unknown with
         | None -> Atom_entailed
         | Some r -> Atom_unknown r)
      | branch :: rest ->
        match check_branch branch with
        | Atom_counterexample -> Atom_counterexample
        | Atom_entailed -> check_any unknown rest
        | Atom_unknown r ->
          let unknown = match unknown with Some _ -> unknown | None -> Some r in
          check_any unknown rest in
    let branches = NumLogic.atom_violations (fun lc hi lo -> hi, lo, lc) a in
    check_any None branches

(* Normalize a linear integer row [w <= 0] into [Leq (lhs, rhs, lc)] with
   positive integer coefficients and nonnegative constants. *)
let normalize_int_leq_w w =
  if NumLogic.w_has_nonlinear w then None
  else
    let vs = NumLogic.fvs_w w in
    if not (VarSet.for_all (fun v -> var_sort v = Int_sort) vs) then None
    else
      try
        let w = NumLogic.norm_by_gcd (NumLogic.norm_by_lcd w) in
        let w = NumLogic.round_integer_row ~strict:false w in
        let w = NumLogic.norm_by_gcd (NumLogic.norm_by_lcd w) in
        if NumLogic.taut_w false w then Some []
        else if NumLogic.contr_w false w then None
        else if not (NumLogic.row_fits_int w) then None
        else
          let (_, _, lc) = w in
          let t = NumLogic.expand_w w in
          let lhs, rhs = NumDefs.leq_zero_sides t in
          Some [NumDefs.Leq (lhs, rhs, lc)]
      with NumDefs.Coefficient_overflow _ -> None

(* Convert a single numeric atom over [guard_vars] into linear integer [Leq]
   comparisons. Returns [None] if the atom cannot be expressed as a linear
   integer guard over [guard_vars]. *)
let normalize_guard_atom ~guard_vars atom =
  let vs = NumDefs.fvs_atom atom in
  if not (VarSet.subset vs guard_vars) then None
  else if not (VarSet.for_all (fun v -> var_sort v = Int_sort) vs) then None
  else
    let cmp_v = compare in
    match atom with
    | NumDefs.Leq (t1, t2, lc) ->
      if not (NumLogic.is_linear_atom atom) then None
      else
        (match NumLogic.flatten ~cmp_v (NumDefs.Leq (t1, t2, lc)) with
         | NumLogic.Leq_w w -> normalize_int_leq_w w
         | _ -> None)
    | NumDefs.Eq (t1, t2, lc) ->
      if not (NumLogic.is_linear_atom atom) then None
      else
        (match NumLogic.flatten ~cmp_v (NumDefs.Eq (t1, t2, lc)) with
         | NumLogic.Eq_w w ->
           (match normalize_int_leq_w w, normalize_int_leq_w (NumLogic.mult (Num.num_of_int (-1)) w) with
            | Some l1, Some l2 -> Some (l1 @ l2)
            | _ -> None)
         | _ -> None)
    | NumDefs.Opti (t1, t2, lc) ->
      (match NumDefs.opti_leq_sides t1 t2 with
       | Some (lhs, rhs) ->
         if not (NumLogic.is_linear_atom (NumDefs.Leq (lhs, rhs, lc))) then None
         else
           (match NumLogic.flatten ~cmp_v (NumDefs.Leq (lhs, rhs, lc)) with
            | NumLogic.Leq_w w -> normalize_int_leq_w w
            | _ -> None)
       | None -> None)
    | NumDefs.Subopti _ -> None

let normalize_guard_atoms ~guard_vars atoms =
  let rec go acc = function
    | [] -> Some (List.rev acc)
    | a :: rest ->
      match normalize_guard_atom ~guard_vars a with
      | None -> None
      | Some leqs ->
        let acc = List.fold_left (fun acc l ->
            if List.exists (fun b -> NumDefs.eq_atom l b) acc then acc else l :: acc)
            acc leqs in
        go acc rest in
  go [] atoms

let filter_prefix used prefix =
  let rec go = function
    | [] -> []
    | NumQuery.Forall vs :: rest ->
      let vs' = VarSet.inter vs used in
      if VarSet.is_empty vs' then go rest
      else NumQuery.Forall vs' :: go rest
    | NumQuery.Exists vs :: rest ->
      let vs' = VarSet.inter vs used in
      if VarSet.is_empty vs' then go rest
      else NumQuery.Exists vs' :: go rest in
  (* Merge adjacent blocks of the same polarity after dropping empty ones. *)
  let rec merge = function
    | NumQuery.Forall v1 :: NumQuery.Forall v2 :: rest ->
      merge (NumQuery.Forall (VarSet.union v1 v2) :: rest)
    | NumQuery.Exists v1 :: NumQuery.Exists v2 :: rest ->
      merge (NumQuery.Exists (VarSet.union v1 v2) :: rest)
    | b :: rest -> b :: merge rest
    | [] -> [] in
  merge (go prefix)

let prefix_vars prefix =
  List.fold_left (fun acc -> function
      | NumQuery.Forall vs | NumQuery.Exists vs -> VarSet.union acc vs)
    VarSet.empty prefix

let prefix_forall_vars prefix =
  List.fold_left (fun acc -> function
      | NumQuery.Forall vs -> VarSet.union acc vs
      | NumQuery.Exists _ -> acc)
    VarSet.empty prefix

let prefix_exists_vars prefix =
  List.fold_left (fun acc -> function
      | NumQuery.Exists vs -> VarSet.union acc vs
      | NumQuery.Forall _ -> acc)
    VarSet.empty prefix

module Make (L : sig val sorts : Sort.packed list end) = struct
  let check_feasible = check_feasible

  let non_num_sorts =
    List.filter (fun (Sort.Sort (module S)) -> not (S.handles_sort Num_sort)) L.sorts

  (* Check satisfiability of non-numeric sorts in [sep]. Returns [false] when
     contradictory. *)
  let non_num_sat sep =
    let rec go acc = function
      | [] -> Some (List.rev acc)
      | Sort.Sort (module S) :: rest ->
        let part = S.part sep in
        match S.satisfiable part with
        | Left _ -> None
        | Right st -> go (Sort.State ((module S), st) :: acc) rest in
    go [] non_num_sorts

  (* Check that all non-numeric obligations in [concl_sep] are entailed by
     [prem_states]. *)
  let non_num_holds q prem_states concl_sep =
    try
      List.iter (fun (Sort.State ((module S), s_st)) ->
          let part = S.part concl_sep in
          if part <> [] then ignore (S.holds q VarSet.empty s_st part))
        prem_states;
      Ok ()
    with
    | Contradiction (_, msg, _, _) -> Error msg
    | NoAnswer (_, msg, _, _) -> Error msg

  let unpack steps =
    ints_of_list (List.map fst steps), List.concat_map snd steps

  let encloses ?(strict=false) outer inner =
    Ints.subset outer inner && (not strict || not (Ints.equal outer inner))

  type prepared_clause = {
    scope : Ints.t;
    prem_num : NumDefs.formula;
    concl_num : NumDefs.formula;
    prem_feas : feasibility;
    prem_sep : sep_formula;
    (* The variables of the premise outside [prem_num], without the types
       already fixed for the witnesses, which [prem_sep] repeats. *)
    prem_other_vs : VarSet.t;
    concl_sep : sep_formula;
  }

  (* [prob] is the prepared problem with the parameters of its shared type
     witnesses added to [q] and [prefix]. *)
  type prepared_problem = {
    prob : scoped_problem;
    live_clauses : prepared_clause list;
    negatives : (NumDefs.formula * loc * feasibility) list;
    arm_feas : feasibility list;
    non_num_error : string option;
    unknown_dead_reason : string option;
  }

  let prepare_problem ~max_rows ~extra_guard prob =
    let extra_terms = List.map (fun a -> Terms.A (Num_atom a)) extra_guard in
    (* Maps each witness parameter to the existential whose quantifier block
       it joins. *)
    let params = ref VarMap.empty in
    let host v = Option.value (VarMap.find_opt v !params) ~default:v in
    let prob =
      let q = prob.q in
      let cmp_v v1 v2 =
        if v1 <> v2 && host v1 = host v2 then Same_quant
        else q.cmp_v (host v1) (host v2) in
      { prob with q = { q with cmp_v; uni_v = (fun v -> q.uni_v (host v)) } } in
    let branches = List.map (fun (steps, concl) ->
        let scope, prem = unpack steps in
        scope, prem, concl) prob.branches in
    let is_negative = List.exists (function CFalse _ -> true | _ -> false) in
    let pos_brs = List.filter (fun (_, _, concl) -> not (is_negative concl)) branches in
    let inherited ~strict scope =
      List.concat_map (fun (other, _, concl) ->
          if encloses ~strict other scope then concl else []) pos_brs in
    let is_defining_atom = function
      | Eqty _ | A _ | RetType _ | PredVarU _ | PredVarB _ -> true
      | CFalse _ | NotEx _ -> false in
    let connected_ex_vars ~dom ~prem =
      let is_ex v = not (prob.q.uni_v v) in
      let init = VarSet.filter is_ex (fvs_formula (extra_terms @ prem)) in
      if VarSet.is_empty init then VarSet.empty
      else
        let rec close vs =
          let vs' = List.fold_left (fun acc a ->
              let afvs = fvs_atom a in
              if VarSet.is_empty (VarSet.inter acc afvs) then acc
              else VarSet.union acc (VarSet.filter is_ex afvs)) vs dom in
          if VarSet.cardinal vs' = VarSet.cardinal vs then vs else close vs' in
        close init in
    let has_unrepresented_def ~strict ~dom ~scope ex_vars =
      not (VarSet.is_empty ex_vars)
      && List.exists (fun (other, _, concl2) ->
          (* A body cannot restrict entry into its own scope. Negatives
             already inherit positive conclusions at that scope. *)
          not (encloses ~strict:(not strict) scope other)
          && List.exists (fun a ->
              is_defining_atom a
              && not (List.mem a dom)
              && not (VarSet.is_empty (VarSet.inter ex_vars (fvs_atom a))))
            concl2)
        pos_brs in
    (* Establish reachability of a branch premise using both its own guards and
       dominating positive clause conclusions. The reduced premise can prove
       unreachability ([Feas_unsat]), while certifying [Feas_sat] requires that
       every defining obligation for existentials connected to the reachability
       premise is already represented in [dom]; otherwise return [Feas_unknown]
       so a contradiction cannot report a definite failure without a certified
       witness. *)
    let check_reach ~strict ?(extra_dom = []) ~sb scope prem =
      let dom =
        List.filter (function
            | Eqty _ | A _ | RetType _ -> true
            | CFalse _ | NotEx _ | PredVarU _ | PredVarB _ -> false)
          (extra_dom @ inherited ~strict scope) in
      let reach_all = extra_terms @ dom @ prem in
      if List.exists (function CFalse _ -> true | _ -> false) reach_all then
        Feas_unsat
      else
        match Terms.solve ~use_quants:false ~sb prob.q reach_all with
        | exception Contradiction _ -> Feas_unsat
        | reach_sep ->
          if List.exists (function CFalse _ -> true | _ -> false) reach_sep.cnj_so
             || Option.is_none (non_num_sat reach_sep) then
            Feas_unsat
          else
            match check_feasible ~max_rows reach_sep.cnj_num with
            | Feas_unsat -> Feas_unsat
            | Feas_unknown _ as u -> u
            | Feas_sat ->
              let ex_vars = connected_ex_vars ~dom ~prem in
              if has_unrepresented_def ~strict ~dom ~scope ex_vars then
                Feas_unknown
                  "branch reachability depends on incomplete operand constraints"
              else Feas_sat in
    let branch_mentions v (_, prem, concl) =
      VarSet.mem v (fvs_formula prem) || VarSet.mem v (fvs_formula concl) in
    let sort_compatible v t =
      match var_sort v with
      | Int_sort ->
        (match t with
         | TVar u -> var_sort u = Int_sort
         | Alien (Num_term nt) -> subsort (NumDefs.term_sort nt) Int_sort
         | _ -> false)
      | s -> subsort (typ_sort t) s in
    (* A type that clause-local equations give the existential [v] can mention
       variables bound to the right of [v], which no other clause sees.
       Replace such an index by a definition from [concl_num] over variables
       in scope at [v]. Put a fresh parameter for any other such subterm, so
       that every clause constrains the same witness. The first clause to
       define an index fixes it, as for a type already in scope, so clauses
       that agree only under their own premises are refused. *)
    let scoped_witness ~concl_num v t =
      let inner u = prob.q.cmp_v u v = Right_of in
      if not (VarSet.exists inner (fvs_typ t)) then t
      else
        let defs =
          match NumSubst.separate_subst prob.q ~keep_uni:false ~apply:false concl_num with
          | exception Contradiction _ -> VarMap.empty
          | sb, _, _ ->
            VarMap.filter (fun u (def, _) ->
                inner u && not (VarSet.exists inner (fvs_typ def))) sb in
        let share t =
          if not (VarSet.exists inner (fvs_typ t)) then t
          else
            let c = fresh_var (typ_sort t) in
            params := VarMap.add c (host v) !params;
            TVar c in
        typ_map {typ_id_map with
                 map_tvar = (fun u -> share (TVar u));
                 map_alien = (fun a -> share (Alien a))}
          (subst_typ defs t) in
    let collect_ex_sb () =
      let rec fixpoint sb =
        let changed = ref false in
        let sb' = List.fold_left (fun sb (scope, prem, concl) ->
            (* A possibly dead arm cannot choose a type for a live sibling. *)
            if check_reach ~strict:true ~sb scope prem <> Feas_sat then sb
            else
              match Terms.solve ~use_quants:false ~sb prob.q (extra_terms @ prem) with
              | exception Contradiction _ -> sb
              | prem_sep ->
                if List.exists (function CFalse _ -> true | _ -> false) prem_sep.cnj_so
                   || Option.is_none (non_num_sat prem_sep)
                   || check_feasible ~max_rows prem_sep.cnj_num = Feas_unsat then
                  sb
                else
                match Terms.solve ~use_quants:true ~sb:prem_sep.cnj_typ prob.q concl with
                | exception Contradiction _ -> sb
                | concl_sep ->
                  VarMap.fold (fun v (t, lc) acc ->
                      let t' = subst_typ acc t in
                      (* A type fixed by the premise is assumed, not chosen.
                         Lifting it would refute the premises of siblings
                         that assume another type. *)
                      if prob.q.uni_v v || VarMap.mem v acc
                         || VarMap.mem v prem_sep.cnj_typ
                         || VarSet.mem v (fvs_typ t') then acc
                      else
                      let t' =
                        if var_sort v <> Type_sort then t'
                        else scoped_witness ~concl_num:concl_sep.cnj_num v t' in
                      if sort_compatible v t'
                         && VarSet.for_all (fun u ->
                             u = v || prob.q.cmp_v u v <> Right_of) (fvs_typ t')
                         && (var_sort v = Type_sort
                             || List.for_all (fun ((other, _, _) as b2) ->
                                 not (branch_mentions v b2) || encloses scope other)
                               branches) then (
                        changed := true;
                        (* Unification substitutes once. An entry left
                           mentioning [v] would let a later clause bind [v]
                           again and lose this witness. *)
                        update_one_sb v (t', lc) acc)
                      else acc) concl_sep.cnj_typ sb)
            sb pos_brs in
        if !changed then fixpoint sb' else sb' in
      fixpoint VarMap.empty in
    let global_ex_sb = collect_ex_sb () in
    (* Evaluate reachability of each real-code arm under [extra_guard] using
       the same reachability completeness check as typing clauses. *)
    let arm_feas =
      if not prob.nodeadcode || prob.arms = [] then []
      else
        List.map (fun copies ->
            any_feasible (List.map (fun (steps, arm_guard, _) ->
                let scope, prem = unpack steps in
                check_reach ~strict:true ~extra_dom:arm_guard ~sb:global_ex_sb scope prem)
                copies))
          prob.arms in
    (* With dead code allowed, inference still types an arm that the indices
       make unreachable. Its index obligations hold there vacuously, so only
       the structure of its types is compared, with a fresh variable for
       every index. *)
    let dead_arm_error scope prem concl =
      let unresolved = List.exists (function
          | PredVarU _ | PredVarB _ -> true | _ -> false) in
      if prob.nodeadcode || is_negative concl || unresolved (prem @ concl) then None else
      let erase = typ_map {typ_id_map with
          map_tvar = (fun v ->
              TVar (if var_sort v = Type_sort then v else fresh_var (var_sort v)));
          map_alien = (fun a -> TVar (fresh_var (typ_sort (Alien a))))} in
      let types = List.filter_map (function
          | Eqty (a, b, lc) when typ_is_type a && typ_is_type b ->
            Some (Eqty (erase a, erase b, lc))
          | _ -> None) in
      let sb = VarMap.map (fun (t, lc) -> erase t, lc)
          (VarMap.filter (fun v _ -> var_sort v = Type_sort) global_ex_sb) in
      match Terms.solve ~use_quants:false ~sb prob.q
              (types (inherited ~strict:true scope @ prem)) with
      | exception Contradiction _ -> None
      | sep ->
        match Terms.solve ~use_quants:true ~sb:sep.cnj_typ prob.q (types concl) with
        | exception Contradiction (Type_sort, msg, _, _) ->
          Some ("an arm that cannot run does not type: " ^ msg)
        | exception Contradiction _ -> None
        | _ -> None in
    let rec go clauses negs non_num_err unk_dead = function
      | [] ->
        let prefix = List.map (function
            | NumQuery.Exists vs ->
              NumQuery.Exists (VarSet.union vs
                  (varmap_domain (VarMap.filter (fun _ v -> VarSet.mem v vs) !params)))
            | NumQuery.Forall _ as block -> block) prob.prefix in
        { prob = { prob with prefix };
          live_clauses = List.rev clauses;
          negatives = List.rev negs;
          arm_feas;
          non_num_error = non_num_err;
          unknown_dead_reason = unk_dead }
      | (scope, prem, concl) :: rest ->
        let negative = is_negative concl in
        let reach_feas =
          check_reach ~strict:(not negative) ~sb:global_ex_sb scope prem in
        if reach_feas = Feas_unsat then
          let non_num_err = match non_num_err with
            | Some _ -> non_num_err
            | None -> dead_arm_error scope prem concl in
          go clauses negs non_num_err unk_dead rest
        else
        let prem = if negative then inherited ~strict:false scope @ prem else prem in
        let prem_all = extra_terms @ prem in
        if List.exists (function CFalse _ -> true | _ -> false) prem_all then
          go clauses negs non_num_err unk_dead rest
        else
          match Terms.solve ~use_quants:false ~sb:global_ex_sb prob.q prem_all with
          | exception Contradiction _ -> go clauses negs non_num_err unk_dead rest
          | prem_sep ->
            if List.exists (function CFalse _ -> true | _ -> false) prem_sep.cnj_so then
              go clauses negs non_num_err unk_dead rest
            else
              match non_num_sat prem_sep with
              | None -> go clauses negs non_num_err unk_dead rest
              | Some prem_states ->
                let own_feas = check_feasible ~max_rows prem_sep.cnj_num in
                let prem_feas = match reach_feas, own_feas with
                  | Feas_unsat, _ | _, Feas_unsat -> Feas_unsat
                  | Feas_unknown r, _ | _, Feas_unknown r -> Feas_unknown r
                  | Feas_sat, Feas_sat -> Feas_sat in
                match prem_feas with
                | Feas_unsat -> go clauses negs non_num_err unk_dead rest
                | Feas_sat | Feas_unknown _ ->
                  let cfalse_loc = List.find_map (function
                      | CFalse lc -> Some lc | _ -> None) concl in
                  match cfalse_loc with
                  | Some lc ->
                    go clauses ((prem_sep.cnj_num, lc, prem_feas) :: negs)
                      non_num_err unk_dead rest
                  | None ->
                    let has_raw_pred = List.exists (function
                        | PredVarU _ | PredVarB _ -> true | _ -> false)
                        (prem_sep.cnj_so @ concl) in
                    if has_raw_pred then
                      let unk_dead = match unk_dead with
                        | Some _ -> unk_dead
                        | None -> Some "branch contains an unresolved local recursive definition" in
                      go clauses negs non_num_err unk_dead rest
                    else
                    match Terms.solve ~use_quants:true ~sb:prem_sep.cnj_typ prob.q concl with
                    | exception Contradiction (_, msg, _, _) ->
                      let non_num_err, unk_dead = match prem_feas with
                        | Feas_sat ->
                          (match non_num_err with Some _ -> non_num_err | None -> Some msg), unk_dead
                        | Feas_unknown r ->
                          non_num_err, (match unk_dead with Some _ -> unk_dead | None -> Some r)
                        | Feas_unsat -> non_num_err, unk_dead in
                      go clauses negs non_num_err unk_dead rest
                    | concl_sep ->
                      (* An unverified arm may still need a type witness.
                         Solving two such arms locally could assign incompatible
                         types to the same variable. *)
                      let unk_dead = match unk_dead, prem_feas with
                        | None, Feas_unknown r when
                            VarMap.exists (fun v _ ->
                                var_sort v = Type_sort && not (VarMap.mem v prem_sep.cnj_typ))
                              concl_sep.cnj_typ -> Some r
                        | _ -> unk_dead in
                      let has_notex_viol = List.exists (function
                          | NotEx (t, _) ->
                            (match subst_typ concl_sep.cnj_typ t with
                             | TCons (Extype _, _) -> true
                             | _ -> false)
                          | _ -> false) concl_sep.cnj_so in
                      let has_pred = List.exists (function
                          | PredVarU _ | PredVarB _ -> true | _ -> false)
                          (prem_sep.cnj_so @ concl_sep.cnj_so) in
                      if has_notex_viol then
                        let non_num_err, unk_dead = match prem_feas with
                          | Feas_sat ->
                            (match non_num_err with
                             | Some _ -> non_num_err
                             | None -> Some "existential package must be opened with let first"),
                            unk_dead
                          | Feas_unknown r ->
                            non_num_err, (match unk_dead with Some _ -> unk_dead | None -> Some r)
                          | Feas_unsat -> non_num_err, unk_dead in
                        go clauses negs non_num_err unk_dead rest
                      else if has_pred then
                        let unk_dead = match unk_dead with
                          | Some _ -> unk_dead
                          | None -> Some "branch contains an unresolved local recursive definition" in
                        go clauses negs non_num_err unk_dead rest
                      else
                        match non_num_holds prob.q prem_states concl_sep with
                        | Error msg ->
                          let non_num_err, unk_dead = match prem_feas with
                            | Feas_sat ->
                              (match non_num_err with
                               | Some _ -> non_num_err
                               | None -> Some ("requires a non-numeric constraint (" ^ msg ^ ")")),
                              unk_dead
                            | Feas_unknown r ->
                              non_num_err, (match unk_dead with Some _ -> unk_dead | None -> Some r)
                            | Feas_unsat -> non_num_err, unk_dead in
                          go clauses negs non_num_err unk_dead rest
                        | Ok () ->
                          let cl = {
                            scope;
                            prem_num = prem_sep.cnj_num;
                            concl_num = concl_sep.cnj_num;
                            prem_feas;
                            prem_sep;
                            prem_other_vs = fvs_formula (unsep_formulas
                                { prem_sep with cnj_num = [];
                                  cnj_typ = VarMap.filter (fun v _ ->
                                      not (VarMap.mem v global_ex_sb)) prem_sep.cnj_typ });
                            concl_sep;
                          } in
                          go (cl :: clauses) negs non_num_err unk_dead rest in
    go [] [] None None branches

  (* Only drop linear equalities/inequalities proved tautological; never drop
     extrema such as [0 = max (m, 0)] which still constrain [m <= 0]. *)
  let is_taut_num_atom = function
    | NumDefs.Eq (t1, t2, lc) ->
      if NumDefs.is_nonlinear_diff t1 t2 then false
      else
        (match NumLogic.flatten ~cmp_v:compare (NumDefs.Eq (t1, t2, lc)) with
         | NumLogic.Eq_w w -> NumLogic.taut_w true w
         | _ -> false)
    | NumDefs.Leq (t1, t2, lc) ->
      if NumDefs.is_nonlinear_diff t1 t2 then false
      else
        (match NumLogic.flatten ~cmp_v:compare (NumDefs.Leq (t1, t2, lc)) with
         | NumLogic.Leq_w w -> NumLogic.taut_w false w
         | _ -> false)
    | NumDefs.Opti _ | NumDefs.Subopti _ -> false

  (* Safely extract defining numeric substitutions from [concl], turning an
     inconsistent conclusion into [Error msg] instead of raising
     [Contradiction]. *)
  let safe_separate_subst q ?(keep = VarSet.empty) concl =
    try
      let _, nsb, rem =
        NumSubst.separate_subst q ~keep ~keep_uni:false ~apply:false concl in
      Ok (nsb, rem)
    with Contradiction (_, msg, _, _) -> Error msg

  (* Propagate defining sort-correct equalities for existential numeric
     variables across all clauses one substitution at a time so chained
     equalities cannot drop a link. Clauses whose own conclusion is
     contradictory are skipped while lifting definitions from dominating
     clauses, and premise feasibility is recomputed for every updated clause so
     clauses rendered unreachable by operand definitions are dropped before
     checking contradictions or shared non-numeric witnesses. *)
  let elim_global_defining_existentials ~max_rows q clauses =
    let find_one clauses =
      let defs = List.map (fun cl ->
          let nsb = match safe_separate_subst q cl.concl_num with
            | Ok (nsb, _) -> nsb
            | Error _ -> VarMap.empty in
          cl, nsb) clauses in
      let candidates = List.concat_map (fun (cl, nsb) ->
          let prem_vs = NumDefs.fvs_formula cl.prem_num in
          VarMap.fold (fun v t acc ->
              if q.uni_v v then acc
              else
                let rhs_vs = NumDefs.fvs_term t in
                (* Lift [v := t] globally when every variable in [t] and every
                   universal in [cl.prem_num] sits left of [v], and either
                   [cl.scope] encloses every clause mentioning [v] or every
                   clause mentioning [v] independently defines [v = t]. *)
                let rhs_in_scope =
                  not (VarSet.mem v rhs_vs)
                  && VarSet.for_all (fun u ->
                      q.cmp_v u v = Left_of || q.cmp_v u v = Same_quant)
                    rhs_vs in
                let prem_before_v =
                  VarSet.for_all (fun u ->
                      not (q.uni_v u) || q.cmp_v u v = Left_of) prem_vs in
                let eq_term t1 t2 =
                  NumDefs.eq_atom
                    (NumDefs.Eq (t1, t2, dummy_loc))
                    (NumDefs.Eq (t1, t1, dummy_loc)) in
                let same_def_scopes = List.filter_map (fun (cl1, nsb1) ->
                    match VarMap.find_opt v nsb1 with
                    | Some t1 when eq_term t t1
                        && VarSet.for_all (fun u ->
                            not (q.uni_v u) || q.cmp_v u v = Left_of)
                          (NumDefs.fvs_formula cl1.prem_num) ->
                      Some cl1.scope
                    | _ -> None) defs in
                let dominates_or_agrees =
                  List.for_all (fun (cl2, nsb2) ->
                      let u2 = VarSet.union (NumDefs.fvs_formula cl2.prem_num)
                          (NumDefs.fvs_formula cl2.concl_num) in
                      not (VarSet.mem v u2)
                      || List.exists (fun s -> encloses s cl2.scope) same_def_scopes
                      || (match VarMap.find_opt v nsb2 with
                          | Some t2 -> eq_term t t2
                          | None -> false))
                    defs in
                if rhs_in_scope && prem_before_v && dominates_or_agrees then
                  let all_uni = VarSet.for_all q.uni_v rhs_vs in
                  (all_uni, v, t) :: acc
                else acc)
            nsb [])
          defs in
      match List.find_opt (fun (all_uni, _, _) -> all_uni) candidates with
      | Some (_, v, t) -> Some (v, t)
      | None ->
        match candidates with
        | (_, v, t) :: _ -> Some (v, t)
        | [] -> None in
    let rec fixpoint touched clauses =
      match find_one clauses with
      | None -> touched, clauses
      | Some (v, t) ->
        let nsb = VarMap.singleton v t in
        let apply_f = List.map (NumDefs.nsubst_atom nsb) in
        let touched', clauses' = List.fold_right (fun cl (t_acc, cs) ->
            let prem_hit = VarSet.mem v (NumDefs.fvs_formula cl.prem_num) in
            let cl' = {
              cl with
              prem_num = if prem_hit then apply_f cl.prem_num else cl.prem_num;
              concl_num = List.filter (fun a -> not (is_taut_num_atom a))
                  (apply_f cl.concl_num);
            } in
            (prem_hit || t_acc), cl' :: cs)
            clauses (touched, []) in
        fixpoint touched' clauses' in
    let touched, clauses = fixpoint false clauses in
    if not touched then clauses
    else
      List.filter_map (fun cl ->
          let own_feas = check_feasible ~max_rows cl.prem_num in
          match own_feas with
          | Feas_unsat -> None
          | Feas_sat -> Some cl
          | Feas_unknown _ ->
            let prem_feas = match cl.prem_feas with
              | Feas_unknown _ -> cl.prem_feas
              | Feas_sat | Feas_unsat -> own_feas in
            Some { cl with prem_feas })
        clauses

  (* Substitute defining sort-correct equalities for clause-private existential
     variables only when every variable in the defining term sits at or left of
     the eliminated witness in the quantifier prefix. Equations with
     out-of-scope dependencies (e.g. [∃k ∀n. k = n]) are retained for the
     quantified check instead of dropped. *)
  let elim_clause_private_existentials q shared_ex cl =
    let keep = VarSet.union shared_ex (NumDefs.fvs_formula cl.prem_num) in
    let rec fixpoint concl =
      match safe_separate_subst q ~keep concl with
      | Error msg -> Error msg
      | Ok (nsb, _) ->
        let chosen =
          VarMap.fold (fun v t acc ->
              match acc with
              | Some _ -> acc
              | None ->
                if q.uni_v v || VarSet.mem v keep then None
                else
                  let rhs_vs = NumDefs.fvs_term t in
                  let in_scope =
                    not (VarSet.mem v rhs_vs)
                    && VarSet.for_all (fun u ->
                        q.cmp_v u v = Left_of || q.cmp_v u v = Same_quant)
                      rhs_vs in
                  if in_scope && subsort (NumDefs.term_sort t) (var_sort v) then
                    Some (v, t)
                  else None)
            nsb None in
        match chosen with
        | None -> Ok { cl with concl_num = concl }
        | Some (v, t) ->
          let sb = VarMap.singleton v t in
          let concl' = List.filter (fun a -> not (is_taut_num_atom a))
              (List.map (NumDefs.nsubst_atom sb) concl) in
          fixpoint concl' in
    fixpoint cl.concl_num

  let combine_verdicts v1 v2 = match v1, v2 with
    | Fails _ as f, _ | _, (Fails _ as f) -> f
    | No_shared_index, _ | _, No_shared_index -> No_shared_index
    | Undecided _ as u, _ | _, (Undecided _ as u) -> u
    | Checks, Checks -> Checks

  (* Verify that non-numeric (order/lattice) existential witnesses are not
     inconsistently constrained across clauses or against inner universals.
     The definitions that the clauses give are the only witnesses tried. *)
  let check_non_num_existentials q live_clauses =
    List.fold_left (fun acc (Sort.Sort (module S)) ->
        match acc with
        | Fails _ -> acc
        | _ ->
          let ex_part part = VarSet.filter (fun v -> not (q.uni_v v))
              (fvs_formula (S.formula_of_sort part)) in
          let count_ex parts =
            let counts = Hashtbl.create 8 in
            List.iter (VarSet.iter (fun v ->
                let c = Option.value (Hashtbl.find_opt counts v) ~default:0 in
                Hashtbl.replace counts v (c + 1))) parts;
            counts in
          let parts = List.filter_map (fun cl ->
              match S.part cl.concl_sep with
              | [] -> None | part -> Some (cl, part)) live_clauses in
          let assumed = List.fold_left (fun vs (cl, _) ->
              VarSet.union vs (ex_part (S.part cl.prem_sep))) VarSet.empty parts in
          (* Eliminate the witnesses that one clause alone defines. Such a
             witness can hide that two clauses fix a shared one. *)
          let with_parts =
            let counts = count_ex (List.map (fun (_, part) -> ex_part part) parts) in
            List.map (fun (cl, part) ->
                let shared = VarSet.filter (fun v ->
                    Hashtbl.find counts v > 1) (ex_part part) in
                let _, part = S.separate_subst q
                    ~keep:(VarSet.union assumed shared) ~apply:true part in
                cl, part, ex_part part) parts in
          let ex_counts = count_ex (List.map (fun (_, _, ex_vs) -> ex_vs) with_parts) in
          let needs_joint (cl, part, ex_vs) =
            let cl_sort_unis = VarSet.filter q.uni_v
                (fvs_formula (S.formula_of_sort (S.part cl.prem_sep @ part))) in
            VarSet.exists (fun v ->
                Option.value (Hashtbl.find_opt ex_counts v) ~default:0 > 1
                || VarSet.exists (fun u -> q.cmp_v v u = Left_of) cl_sort_unis)
              ex_vs in
          let affected = List.filter needs_joint with_parts in
          if affected = [] then acc
          else
            let combined = List.concat_map (fun (_, part, _) -> part) affected in
            let entailed_under sb = List.for_all (fun (cl, part, _) ->
                match S.satisfiable (S.part cl.prem_sep) with
                | Left _ -> true
                | Right st ->
                  S.implies_cnj st
                    (S.project (subst_formula sb (S.formula_of_sort part)))) affected in
            (* Either the premises entail the conclusions without choosing a
               witness, or they do once each witness takes its definition,
               which mentions only variables in scope at the witness. *)
            if entailed_under VarMap.empty
            || entailed_under
                (fst (S.separate_subst q ~keep:assumed ~apply:true combined)) then acc
            else
              let affected_ex = List.fold_left (fun s (_, _, ev) ->
                  VarSet.union s ev) VarSet.empty affected in
              let all_prem_sat = List.for_all (fun (cl, _, _) ->
                  cl.prem_feas = Feas_sat) affected in
              (* One choice of the witnesses must meet every conclusion if
                 the premises can hold whatever the witnesses are. They may
                 hold at different values, so no conclusion may mention a
                 variable of a premise. *)
              let prem_vs = List.fold_left (fun vs (cl, _, _) ->
                  VarSet.union vs (VarSet.union (NumDefs.fvs_formula cl.prem_num)
                    cl.prem_other_vs)) VarSet.empty affected in
              let conclusions_hold_jointly =
                VarSet.disjoint prem_vs (fvs_formula (S.formula_of_sort combined))
                && VarSet.for_all (fun u ->
                    q.uni_v u
                    && VarSet.for_all (fun e -> q.cmp_v e u = Left_of) affected_ex)
                  prem_vs in
              if all_prem_sat && conclusions_hold_jointly then
                match S.satisfiable combined with
                | Left _ ->
                  Fails (Some "no non-numeric witness satisfies the branch constraints")
                | Right _ ->
                  combine_verdicts acc
                    (Undecided "shared non-numeric existential witness could not be certified")
              else
                combine_verdicts acc
                  (Undecided "shared non-numeric existential witness could not be certified"))
      Checks non_num_sorts

  (* Check a single universal-only clause (no existential variables remain in
     [concl_num]). *)
  let check_unentailed_atoms ~max_rows cl prem_st =
    let charge = NumLogic.row_charge (Some max_rows) in
    let unentailed = List.filter (fun a ->
        not (NumLogic.implies_cnj_charged ~charge prem_st [a])) cl.concl_num in
    let rec go unk = function
      | [] ->
        (match unk with
         | None -> Checks
         | Some r -> Undecided r)
      | a :: rest ->
        match has_counterexample ~max_rows cl.prem_num a with
        | Atom_entailed -> go unk rest
        | Atom_counterexample ->
          (match cl.prem_feas with
           | Feas_sat -> Fails None
           | Feas_unknown r ->
             go (match unk with Some _ -> unk | None -> Some r) rest
           | Feas_unsat -> Checks)
        | Atom_unknown r ->
          go (match unk with Some _ -> unk | None -> Some r) rest in
    go None unentailed

  let check_universal_clause ~max_rows cl =
    if cl.concl_num = [] then Checks
    else
      let charge = NumLogic.row_charge (Some max_rows) in
      try
        match NumLogic.satisfiable_charged ~charge cl.prem_num with
        | Left _ -> Checks
        | Right prem_st ->
          if NumLogic.implies_cnj_charged ~charge prem_st cl.concl_num then Checks
          else if not (has_extremum cl.prem_num)
                  && List.for_all is_linear_int_atom cl.concl_num then
            let int_prem = List.filter NumDefs.is_integral_atom cl.prem_num in
            let rounded_ok =
              int_prem <> [] &&
              match NumLogic.satisfiable_charged ~charge ~round_int:true int_prem with
              | Left _ -> false
              | Right int_st ->
                NumLogic.implies_cnj_charged ~charge ~round_int:true int_st cl.concl_num in
            if rounded_ok then Checks
            else
              check_unentailed_atoms ~max_rows cl prem_st
          else
            check_unentailed_atoms ~max_rows cl prem_st
      with
      | NumLogic.Projection_limit _ -> Undecided "numeric projection limit"
      | NumLogic.Nonlinear_elimination -> Undecided "nonlinear elimination limit"
      | NumDefs.Coefficient_overflow _ ->
        Undecided "numeric coefficient overflow"

  (* The integer variables [witnesses] solve the clauses over the rationals.
     Rounding each witness down turns the left side of [Σ cᵢ·xᵢ ≤ b] into an
     integer, and raises it by less than the sum of [|cᵢ|] over the negative
     [cᵢ]. When that sum is at most 1 and [b] is an integer, the row still
     holds. No premise mentions a witness, and a witness rounded down depends
     on the same universals, so rows that all pass this test certify integer
     witnesses. An equation is two rows. *)
  let survives_rounding witnesses clauses =
    let row (ms, cst, _) =
      let raised = List.fold_left (fun sum -> function
          | NumLogic.V [v], c when VarSet.mem v witnesses && Num.sign_num c < 0 ->
            Num.sub_num sum c
          | _ -> sum) (Num.num_of_int 0) ms in
      Num.is_integer_num cst
      && List.for_all (function
          | NumLogic.V [v], c -> var_sort v = Int_sort && Num.is_integer_num c
          | _ -> false) ms
      && Num.le_num raised (Num.num_of_int 1) in
    let normal w = NumLogic.norm_by_gcd (NumLogic.norm_by_lcd w) in
    List.for_all (fun cl ->
        List.for_all (fun a ->
            VarSet.disjoint witnesses (NumDefs.fvs_atom a)
            || (not (NumDefs.is_nonlinear_atom a)
                && match NumLogic.flatten ~cmp_v:compare a with
                | NumLogic.Leq_w w -> row (normal w)
                | NumLogic.Eq_w w ->
                  row (normal w) && row (NumLogic.mult (Num.num_of_int (-1)) (normal w))
                | _ -> false)) cl.concl_num) clauses

  (* The most quantified checks that one search for common witnesses makes. *)
  let max_witness_checks = 64

  (* Whether one choice of each existential serves all the clauses that
     constrain it. In a valid problem a witness can still depend on which
     premise holds, as the index of an inner [if] does when its branches give
     different ones. Inference states one conjunction for all the clauses
     (#1154). For the witnesses that link clauses with different premises,
     such an answer is found where
     - their conclusions hold together under what the premises have in common;
     - each is the same constant in every clause; or
     - a term that an equation or a bound of some clause gives to one of them
       serves every clause, and the rest have an answer in turn.
     Other answers are missed, so [false] proves nothing. *)
  let have_common_witnesses ~max_rows q prefix clauses =
    let checks_left = ref max_witness_checks in
    let holds prefix clauses =
      !checks_left > 0 && (
        decr checks_left;
        try
          NumQuery.quantified_clauses_valid ~caller:"GuardAbd.have_common_witnesses"
            ~max_rows ~prefix clauses
        with NumLogic.Projection_limit _ | NumLogic.Nonlinear_elimination
           | NumDefs.Coefficient_overflow _ -> false) in
    let same_atoms f g = NumDefs.subformula f g && NumDefs.subformula g f in
    let witnesses f = VarSet.filter (fun v -> not (q.uni_v v)) (NumDefs.fvs_formula f) in
    let rec shared = function
      | [] -> VarSet.empty
      | (prem, concl) :: rest ->
        let vs = witnesses concl in
        List.fold_left (fun acc (prem', concl') ->
            if same_atoms prem prem' then acc
            else VarSet.union acc (VarSet.inter vs (witnesses concl'))) (shared rest) rest in
    (* The conclusions connected to [vs] through existentials, and the rest. *)
    let rec component vs clauses =
      let linked a = not (VarSet.disjoint vs (NumDefs.fvs_atom a)) in
      let mine, others = List.split (List.map (fun (prem, concl) ->
          let mine, others = List.partition linked concl in
          (prem, mine), (prem, others)) clauses) in
      let vs' = List.fold_left (fun vs (_, concl) ->
          VarSet.union vs (witnesses concl)) vs mine in
      if VarSet.equal vs vs' then
        let constrained = List.filter (fun (_, concl) -> concl <> []) in
        constrained mine, constrained others
      else component vs' clauses in
    let in_scope_at v u = match q.cmp_v u v with
      | Left_of -> true
      | Same_quant -> not (q.uni_v u)
      | Right_of | Same_params -> false in
    (* The term that the row [w], read as an equation, gives to [v], unless
       its coefficients are out of range. *)
    let solve_for v (ms, _, _ as w) =
      let pivot = NumLogic.Coord.of_var v in
      if NumLogic.w_has_nonlinear w || not (List.mem_assoc pivot ms) then None else
        let _, t = NumLogic.extract_v_subst pivot w in
        if NumLogic.subsort_w v t && VarSet.for_all (in_scope_at v) (NumLogic.fvs_w t) then
          try Some (NumLogic.expand_w t) with NumDefs.Coefficient_overflow _ -> None
        else None in
    (* Pairs of a witness and a term for it, those from equations first. *)
    let given_terms vs clauses =
      let atoms = List.concat_map snd clauses in
      let equations, bounds = List.partition_map Fun.id (List.concat_map (fun v ->
          List.concat_map (fun a ->
              let give side w =
                List.map (fun t -> side (v, t)) (Option.to_list (solve_for v w)) in
              match NumLogic.flatten ~cmp_v:compare a with
              | NumLogic.Eq_w w -> give Either.left w
              | NumLogic.Leq_w w -> give Either.right w
              | NumLogic.Opti_w _ | NumLogic.Subopti_w _ -> []) atoms) (VarSet.elements vs)) in
      List.sort_uniq compare equations @ List.sort_uniq compare bounds in
    let rec search clauses =
      match VarSet.min_elt_opt (shared clauses) with
      | None -> true
      | Some v ->
        let mine, others = component (VarSet.singleton v) clauses in
        settle mine && search others
    and settle clauses =
      let vs = shared clauses in
      let assumed, alike = match clauses with
        | [] -> [], true
        | (prem, concl) :: rest ->
          List.fold_left (fun acc (p, _) -> NumDefs.formula_inter acc p) prem rest,
          List.for_all (fun (_, c) -> same_atoms c concl) rest
          && VarSet.for_all (fun u ->
              not (q.uni_v u) || VarSet.for_all (fun v -> in_scope_at v u) (witnesses concl))
            (NumDefs.fvs_formula concl) in
      (* Copies of one clause, as the negation of a conjunction makes, state
         one relation. It is an answer unless it mentions a variable that the
         witnesses cannot depend on, whose value the premises can fix. *)
      alike
      || holds prefix [assumed, List.concat_map snd clauses]
      || holds (NumQuery.Exists vs :: filter_prefix
                  (VarSet.diff (prefix_vars prefix) vs) prefix) clauses
      || !checks_left > 0 && List.exists (fun (v, t) ->
          !checks_left > 0 &&
          let sb = VarMap.singleton v t in
          try
            let clauses = List.map (fun (prem, concl) ->
                prem, List.map (NumDefs.nsubst_atom sb) concl) clauses in
            holds prefix clauses && search clauses
          with NumDefs.Coefficient_overflow _ -> false) (given_terms vs clauses) in
    search clauses

  (* Check clauses with remaining existential witnesses jointly under
     [prob.prefix], requiring sort-correct integer witnesses before returning
     [Checks]. *)
  let check_quantified_group ~max_rows prob clauses =
    if clauses = [] then Checks
    else
      let pairs = List.map (fun cl -> cl.prem_num, cl.concl_num) clauses in
      let used_vs = List.fold_left (fun acc (p, c) ->
          VarSet.union acc (VarSet.union (NumDefs.fvs_formula p) (NumDefs.fvs_formula c)))
          VarSet.empty pairs in
      let used_prefix = filter_prefix used_vs prob.prefix in
      let bound_vs = prefix_vars used_prefix in
      let forall_vs = prefix_forall_vars used_prefix in
      let exists_vs = prefix_exists_vars used_prefix in
      let prem_vs = List.fold_left (fun acc (p, _) ->
          VarSet.union acc (NumDefs.fvs_formula p)) VarSet.empty pairs in
      if not (VarSet.subset used_vs bound_vs)
         || not (VarSet.subset prem_vs forall_vs) then
        Undecided "existential variable occurs outside quantified clause scope"
      else if List.exists (fun (p, c) ->
          List.exists NumDefs.is_nonlinear_atom (p @ c)) pairs then
        Undecided "nonlinear quantified numeric obligation"
      else
        try
          let valid =
            NumQuery.quantified_clauses_valid ~caller:"GuardAbd.check_branches"
              ~max_rows ~prefix:used_prefix pairs in
          if not valid then
            let any_int_forall =
              VarSet.exists (fun v -> var_sort v = Int_sort) forall_vs in
            let all_prem_sat =
              List.for_all (fun cl -> cl.prem_feas = Feas_sat) clauses in
            let any_clause_unsat =
              List.exists (fun cl ->
                  cl.prem_feas = Feas_sat
                  && check_feasible ~max_rows (cl.prem_num @ cl.concl_num) = Feas_unsat)
                clauses in
            if any_clause_unsat || (not any_int_forall && all_prem_sat) then
              Fails (Some "no witness satisfies the branch constraints")
            else if all_prem_sat then
              (* Check whether sampling concrete sorted values for every Forall
                 block in a single-witness-group refutation confirms an integer
                 counterexample. If [forall_vs] has integer bounds that are
                 unsat together even on integer endpoints, certify failure;
                 otherwise report [Fails] when all outer universals sit inside
                 unit-step integer intervals, else [Undecided]. *)
              let single_clause_fails =
                match clauses with
                | [cl] ->
                  let unentailed = List.filter (fun a ->
                      VarSet.subset (NumDefs.fvs_atom a) forall_vs) cl.concl_num in
                  List.exists (fun a ->
                      has_counterexample ~max_rows cl.prem_num a = Atom_counterexample)
                    unentailed
                | _ -> false in
              if single_clause_fails then Fails None
              else
                (* For joint multi-clause witness incompatibility (e.g. k >= 1
                   and k <= 0), only conjoin distinct sampled points for
                   universals that sit strictly right of every existential in
                   [exists_vs]; universals left of an existential may have
                   point-dependent witnesses and must not be conflated. *)
                let inner_forall =
                  VarSet.filter (fun v ->
                      VarSet.for_all (fun e -> prob.q.cmp_v e v = Left_of) exists_vs)
                    forall_vs in
                if not (VarSet.equal inner_forall forall_vs) then
                  Undecided "quantified integer obligation could not be certified"
                else
                  let instantiate_clause cl =
                    let uvs = VarSet.elements (VarSet.inter inner_forall
                        (VarSet.union (NumDefs.fvs_formula cl.prem_num)
                           (NumDefs.fvs_formula cl.concl_num))) in
                    let subst_point eqs =
                      let sb = List.fold_left (fun acc (v, cst) ->
                          VarMap.add v cst acc) VarMap.empty eqs in
                      List.map (NumDefs.nsubst_atom sb) cl.concl_num in
                    let pick_with extra =
                      let rec pick eqs = function
                        | [] -> Some (subst_point eqs)
                        | v :: rest ->
                          let eq_atoms = List.map (fun (u, c) ->
                              NumDefs.Eq (NumDefs.Lin (1, 1, u), c, dummy_loc)) eqs in
                          match NumQuery.constant_witness ~max_rows
                                  ~integer:(var_sort v = Int_sort)
                                  (NumDefs.Lin (1, 1, v))
                                  (extra @ eq_atoms @ cl.prem_num) dummy_loc with
                          | Some cst -> pick ((v, cst) :: eqs) rest
                          | None -> None in
                      pick [] uvs in
                    let base = pick_with [] in
                    let extra_pts = List.concat_map (fun v ->
                        match NumQuery.constant_witness ~max_rows
                                ~integer:(var_sort v = Int_sort)
                                (NumDefs.Lin (1, 1, v)) cl.prem_num dummy_loc with
                        | None -> []
                        | Some c0 ->
                          let hi = NumDefs.Leq (NumDefs.Add [c0; NumDefs.Cst (1, 1)],
                                                NumDefs.Lin (1, 1, v), dummy_loc) in
                          let lo = NumDefs.Leq (NumDefs.Lin (1, 1, v),
                                                NumDefs.Add [c0; NumDefs.Cst (-1, 1)], dummy_loc) in
                          List.filter_map Fun.id [pick_with [hi]; pick_with [lo]])
                        uvs in
                    match base with
                    | None -> []
                    | Some b -> b :: extra_pts in
                  let joint = List.concat (List.concat_map instantiate_clause clauses) in
                  if joint <> [] then
                    match check_feasible ~max_rows joint with
                    | Feas_unsat -> Fails (Some "no witness satisfies the branch constraints")
                    | Feas_sat | Feas_unknown _ ->
                      Undecided "quantified integer obligation could not be certified"
                  else
                    Undecided "quantified integer obligation could not be certified"
            else
              Undecided "clause premise feasibility could not be certified"
          else
            (* Rational validity holds. Certify any remaining [Int_sort]
               existential whose value is uniquely pinned by an integral
               unit-coefficient equality or extremum ([k = max (t1, t2)] /
               [min]) over already-certified integer variables in scope; for
               any remaining uncertified integer existential, check single-
               clause refutation over the integers and otherwise refuse to
               certify [Checks] on a rational relaxation alone. *)
            let int_exists =
              VarSet.filter (fun v -> var_sort v = Int_sort) exists_vs in
            let uncertified_int_exists =
              if VarSet.is_empty int_exists then VarSet.empty
              else
                let unit_int_row certified k w =
                  if NumLogic.w_has_nonlinear w then false
                  else
                    let (ms, cst, _) =
                      NumLogic.norm_by_gcd (NumLogic.norm_by_lcd w) in
                    let k_unit = ref false in
                    Num.is_integer_num cst
                    && List.for_all (function
                        | NumLogic.V [v], c when v = k ->
                          if Num.eq_num (Num.abs_num c) (Num.num_of_int 1) then (
                            k_unit := true;
                            true)
                          else false
                        | NumLogic.V [v], c ->
                          Num.is_integer_num c
                          && var_sort v = Int_sort
                          && VarSet.mem v certified
                          && (prob.q.cmp_v v k = Left_of
                              || prob.q.cmp_v v k = Same_quant)
                        | _ -> false) ms
                    && !k_unit in
                let atom_pins certified k = function
                  | NumDefs.Opti (d1, d2, lc) ->
                    let w1 = NumLogic.flatten_term ~cmp_v:compare lc d1 in
                    let w2 = NumLogic.flatten_term ~cmp_v:compare lc d2 in
                    unit_int_row certified k w1 && unit_int_row certified k w2
                  | NumDefs.Eq (t1, t2, lc) ->
                    let w = NumLogic.flatten_term ~cmp_v:compare lc (NumDefs.diff t1 t2) in
                    unit_int_row certified k w
                  | NumDefs.Leq _ | NumDefs.Subopti _ -> false in
                let clause_pins certified k cl =
                  List.exists (atom_pins certified k) cl.concl_num in
                let clause_mentions k cl =
                  VarSet.mem k (NumDefs.fvs_formula cl.prem_num)
                  || VarSet.mem k (NumDefs.fvs_formula cl.concl_num) in
                let rec close certified remaining =
                  let newly = VarSet.filter (fun k ->
                      let pinning_scopes = List.filter_map (fun cl ->
                          if clause_pins certified k cl then Some cl.scope
                          else None) clauses in
                      pinning_scopes <> []
                      && List.for_all (fun cl ->
                          not (clause_mentions k cl)
                          || List.exists (fun s -> encloses s cl.scope) pinning_scopes) clauses)
                    remaining in
                  if VarSet.is_empty newly then remaining
                  else close (VarSet.union certified newly) (VarSet.diff remaining newly) in
                let init_int =
                  VarSet.filter (fun v -> var_sort v = Int_sort) forall_vs in
                close init_int int_exists in
            if survives_rounding uncertified_int_exists clauses then
              if have_common_witnesses ~max_rows prob.q used_prefix pairs then Checks
              else No_shared_index
            else
              let refuted = List.exists (fun cl ->
                  cl.prem_feas = Feas_sat
                  && check_feasible ~max_rows (cl.prem_num @ cl.concl_num) = Feas_unsat)
                  clauses in
              if refuted then
                Fails (Some "no integer witness satisfies the branch constraints")
              else
                Undecided "existential integer witness could not be discharged"
        with
        | NumLogic.Projection_limit _ -> Undecided "numeric projection limit"
        | NumLogic.Nonlinear_elimination -> Undecided "nonlinear elimination limit"
        | NumDefs.Coefficient_overflow _ ->
          Undecided "numeric coefficient overflow"
        | Invalid_argument _ ->
          Undecided "quantified numeric obligation outside supported prefix shape"

  (* Combine per-arm reachability verdicts across a disjunction of guards:
     each source arm is reachable if at least one disjunct admits it, and
     unreachable only when every disjunct refutes it. *)
  let combine_arm_feas_disjunction arm_feas_lists =
    match arm_feas_lists with
    | [] -> Checks
    | first :: rest ->
      let rec check_idx acc i = function
        | [] -> acc
        | f0 :: more0 ->
          match acc with
          | Fails _ -> acc
          | _ ->
            let verdicts = f0 :: List.map (fun l -> List.nth l i) rest in
            let v = match any_feasible verdicts with
              | Feas_sat -> Checks
              | Feas_unknown r -> Undecided r
              | Feas_unsat -> Fails (Some "unreachable match arm") in
            check_idx (combine_verdicts acc v) (i + 1) more0 in
      check_idx Checks 0 first

  let check_branches_aux ~(env : NumEnv.t) ~extra_guard prob =
    let max_rows = env.knobs.search_max_rows in
    match prob.notex_violation with
    | Some msg -> Fails (Some msg), []
    | None ->
      if prob.has_unresolved_local_pred then
        Undecided "branch contains an unresolved local recursive definition", []
      else
        let prep = prepare_problem ~max_rows ~extra_guard prob in
        let prob = prep.prob in
        match prep.non_num_error with
        | Some msg -> Fails (Some msg), prep.arm_feas
        | None ->
          let neg_verdict =
            List.fold_left (fun acc (_, _, feas) ->
                let v = match feas with
                  | Feas_sat -> Fails (Some "reachable assert false")
                  | Feas_unknown r -> Undecided r
                  | Feas_unsat -> Checks in
                combine_verdicts acc v)
              Checks prep.negatives in
          let base_verdict = match prep.unknown_dead_reason with
            | Some r -> combine_verdicts neg_verdict (Undecided r)
            | None -> neg_verdict in
          match base_verdict with
          | Fails _ as f -> f, prep.arm_feas
          | _ ->
            (* Propagate dominating defining equalities and recompute clause
               premise feasibility BEFORE checking shared non-numeric witnesses
               or clause-local contradictions, so clauses rendered unreachable
               by guard operand definitions are dropped first. *)
            let live_clauses =
              elim_global_defining_existentials ~max_rows prob.q prep.live_clauses in
            let base_verdict =
              combine_verdicts base_verdict
                (check_non_num_existentials prob.q live_clauses) in
            match base_verdict with
            | Fails _ as f -> f, prep.arm_feas
            | _ ->
              (* Find existential variables occurring in more than one clause. *)
              let ex_counts = Hashtbl.create 16 in
              List.iter (fun cl ->
                  let vs = VarSet.filter (fun v -> not (prob.q.uni_v v))
                      (VarSet.union (NumDefs.fvs_formula cl.prem_num)
                         (NumDefs.fvs_formula cl.concl_num)) in
                  VarSet.iter (fun v ->
                      let c = Option.value (Hashtbl.find_opt ex_counts v) ~default:0 in
                      Hashtbl.replace ex_counts v (c + 1)) vs)
                live_clauses;
              let shared_ex = Hashtbl.fold (fun v c acc ->
                  if c > 1 then VarSet.add v acc else acc) ex_counts VarSet.empty in
              let rec elim_all acc = function
                | [] -> Ok (List.rev acc)
                | cl :: rest ->
                  match elim_clause_private_existentials prob.q shared_ex cl with
                  | Error msg -> Error (msg, cl)
                  | Ok cl' ->
                    let acc = if cl'.concl_num = [] then acc else cl' :: acc in
                    elim_all acc rest in
              match elim_all [] live_clauses with
              | Error (msg, cl) ->
                let v = match cl.prem_feas with
                  | Feas_sat -> Fails (Some msg)
                  | Feas_unknown r -> Undecided r
                  | Feas_unsat -> base_verdict in
                v, prep.arm_feas
              | Ok clauses ->
                let has_ex cl =
                  VarSet.exists (fun v -> not (prob.q.uni_v v))
                    (VarSet.union (NumDefs.fvs_formula cl.prem_num)
                       (NumDefs.fvs_formula cl.concl_num)) in
                let ex_clauses, uni_clauses = List.partition has_ex clauses in
                let uni_verdict =
                  List.fold_left (fun acc cl ->
                      match acc with
                      | Fails _ -> acc
                      | _ -> combine_verdicts acc (check_universal_clause ~max_rows cl))
                    base_verdict uni_clauses in
                match uni_verdict with
                | Fails _ as f -> f, prep.arm_feas
                | _ ->
                  let ex_verdict = check_quantified_group ~max_rows prob ex_clauses in
                  combine_verdicts uni_verdict ex_verdict, prep.arm_feas

  (* Lifting a witness and propagating a definition both scale coefficients
     outside the checks that catch overflow themselves. Solving equations can
     also reach one that no source coefficients state. A candidate guard can
     cause that by keeping its variables. *)
  let or_on_overflow undecided f =
    let stop () = undecided "numeric coefficient overflow" in
    try f () with
    | NumDefs.Coefficient_overflow _ -> stop ()

  let check_branches_aux ~env ~extra_guard prob =
    or_on_overflow (fun r -> Undecided r, []) (fun () ->
        check_branches_aux ~env ~extra_guard prob)

  let check_branches ~(env : NumEnv.t) ~extra_guard prob =
    let v, arm_feas = check_branches_aux ~env ~extra_guard prob in
    if arm_feas = [] then v
    else combine_verdicts v (combine_arm_feas_disjunction [arm_feas])

  let check_else_negation ~(env : NumEnv.t) ~comparisons else_prob =
    match comparisons with
    | [] -> Checks
    | [c] ->
      (match NumDefs.int_complement c with
       | None -> Undecided "comparison has no integer complement"
       | Some neg_c -> check_branches ~env ~extra_guard:[neg_c] else_prob)
    | _ ->
      let neg_cs, has_missing =
        List.fold_left (fun (ns, missing) c ->
            match NumDefs.int_complement c with
            | Some neg_c -> (neg_c :: ns), missing
            | None -> ns, true)
          ([], false) comparisons in
      let neg_cs = List.rev neg_cs in
      if neg_cs = [] then
        Undecided "comparison has no integer complement"
      else
        (* Combine all negated conjuncts into one scoped problem under
           [else_prob.prefix] so existential witnesses shared across
           disjuncts are checked jointly rather than chosen independently
           per disjunct. *)
        let last_id = List.fold_left (fun acc (steps, _) ->
            List.fold_left (fun acc (id, _) -> max acc id) acc steps)
            0 else_prob.branches in
        let combined_branches =
          List.concat (List.mapi (fun i neg_c ->
              let step = last_id + i + 1, [A (Num_atom neg_c)] in
              List.map (fun (steps, concl) -> step :: steps, concl)
                else_prob.branches)
            neg_cs) in
        let combined_prob =
          { else_prob with branches = combined_branches; arms = [] } in
        let typing_verdict, _ =
          check_branches_aux ~env ~extra_guard:[] combined_prob in
        let verdict =
          if has_missing then
            combine_verdicts typing_verdict
              (Undecided "comparison has no integer complement")
          else typing_verdict in
        match verdict with
        | Fails _ as f -> f
        | _ when not else_prob.nodeadcode || else_prob.arms = [] -> verdict
        | _ ->
          let max_rows = env.knobs.search_max_rows in
          let arm_lists =
            List.map (fun neg_c ->
                (prepare_problem ~max_rows ~extra_guard:[neg_c] else_prob).arm_feas)
              neg_cs in
          let arm_lists =
            if has_missing then
              let unk = List.map (fun _ ->
                  Feas_unknown "comparison has no integer complement")
                  else_prob.arms in
              arm_lists @ [unk]
            else arm_lists in
          combine_verdicts verdict (combine_arm_feas_disjunction arm_lists)

  let check_else_negation ~env ~comparisons else_prob =
    or_on_overflow (fun r -> Undecided r) (fun () ->
        check_else_negation ~env ~comparisons else_prob)

  (* Integer complements of one forbidden cell's linear atoms over [guard_vars]. *)
  let cell_complements ~guard_vars cell =
    let cmp_v = compare in
    let neg_w w =
      (* Forbidden atom [w <= 0] has integer complement [-w + 1 <= 0]. *)
      let w' = NumLogic.norm_by_gcd (NumLogic.norm_by_lcd w) in
      let (vs, cst, lc) = NumLogic.mult (Num.num_of_int (-1)) w' in
      normalize_int_leq_w (vs, Num.add_num cst (Num.num_of_int 1), lc) in
    let raw = List.concat_map (fun a ->
        if not (NumLogic.is_linear_atom a) then []
        else if not (VarSet.subset (NumDefs.fvs_atom a) guard_vars) then []
        else match NumLogic.flatten ~cmp_v a with
          | NumLogic.Leq_w w ->
            (match neg_w w with Some ls -> ls | None -> [])
          | NumLogic.Eq_w w ->
            let l1 = match neg_w w with Some ls -> ls | None -> [] in
            let l2 = match neg_w (NumLogic.mult (Num.num_of_int (-1)) w) with
              | Some ls -> ls | None -> [] in
            l1 @ l2
          | _ -> []) cell in
    List.fold_left (fun acc a ->
        if List.exists (fun b -> NumDefs.eq_atom a b) acc then acc else a :: acc)
      [] raw
    |> List.rev

  let abduce ~(env : NumEnv.t) ~guard_vars ~entry_prem ?else_prob then_prob =
    let max_rows = env.knobs.search_max_rows in
    match then_prob.notex_violation with
    | Some msg -> Failed msg
    | None ->
      if then_prob.has_unresolved_local_pred then
        Undecided_abd "then branch contains an unresolved local recursive definition"
      else if List.exists (function CFalse _ -> true | _ -> false) entry_prem then
        Failed "premises in scope are contradictory"
      else
        match Terms.solve ~use_quants:false then_prob.q entry_prem with
        | exception Contradiction _ -> Failed "premises in scope are contradictory"
        | entry_sep ->
          if List.exists (function CFalse _ -> true | _ -> false) entry_sep.cnj_so
             || Option.is_none (non_num_sat entry_sep) then
            Failed "premises in scope are contradictory"
          else
            let entry_num = entry_sep.cnj_num in
            match check_feasible ~max_rows entry_num with
            | Feas_unsat -> Failed "premises in scope are contradictory"
            | Feas_unknown r -> Undecided_abd r
            | Feas_sat ->
              let prep = prepare_problem ~max_rows ~extra_guard:[] then_prob in
              let q = prep.prob.q in
              match prep.non_num_error with
              | Some msg -> Failed msg
              | None ->
                match check_branches ~env ~extra_guard:[] then_prob with
                | Checks -> No_guard_needed
                | Undecided r when prep.negatives = [] && prep.live_clauses = [] ->
                  Undecided_abd r
                | (Fails _ | Undecided _ | No_shared_index) as init_verdict ->
                  let int_guard_vars =
                    VarSet.filter (fun v -> var_sort v = Int_sort) guard_vars in
                  if VarSet.is_empty int_guard_vars then
                    (match undecided_reason init_verdict with
                     | Some r -> Undecided_abd r
                     | None ->
                       Failed "no integer index variables are carried by local bindings in scope")
                  else
                    let hit_limit = ref None in
                    let note_limit msg =
                      if !hit_limit = None then hit_limit := Some msg in
                    Option.iter note_limit (undecided_reason init_verdict);
                    let charge = NumLogic.row_charge (Some max_rows) in
                    let prune cand =
                      let rec loop kept = function
                        | [] -> List.rev kept
                        | a :: rest ->
                          let others = List.rev_append kept rest in
                          let implied =
                            try
                              match NumLogic.satisfiable_charged ~charge (entry_num @ others) with
                              | Left _ -> false
                              | Right st ->
                                NumLogic.implies_cnj_charged ~charge st [a]
                            with
                            | NumLogic.Projection_limit _ | NumLogic.Nonlinear_elimination -> false
                            | NumDefs.Coefficient_overflow _ -> false in
                          if implied
                             && check_branches ~env ~extra_guard:others then_prob = Checks
                          then loop kept rest
                          else loop (a :: kept) rest in
                      loop [] cand in
                    let validate_candidate raw_atoms =
                      match normalize_guard_atoms ~guard_vars:int_guard_vars raw_atoms with
                      | None -> None
                      | Some [] -> None
                      | Some cand ->
                        match check_feasible ~max_rows (entry_num @ cand) with
                        | Feas_sat ->
                          (match check_branches ~env ~extra_guard:cand then_prob with
                           | Checks ->
                             let cand = prune cand in
                             if cand = [] then None else Some cand
                           | verdict -> Option.iter note_limit (undecided_reason verdict); None)
                        | Feas_unsat -> None
                        | Feas_unknown r -> note_limit r; None in
                    let prefer_better best cand =
                      match best with
                      | None -> Some cand
                      | Some cur ->
                        let l_new = List.length cand and l_cur = List.length cur in
                        if l_new < l_cur then Some cand
                        else if l_new > l_cur then best
                        else
                          match else_prob with
                          | None -> best
                          | Some ep ->
                            let rank = function
                              | Checks -> 2
                              | Undecided _ | No_shared_index -> 1
                              | Fails _ -> 0 in
                            let r_new = rank (check_else_negation ~env ~comparisons:cand ep) in
                            let r_cur = rank (check_else_negation ~env ~comparisons:cur ep) in
                            if r_new > r_cur then Some cand else best in
                    (* Path 1: Fast projection via [NumQuery.project_single_cell]
                       when there are no [CFalse] negatives, no contradictory
                       clause conclusions, and few extrema. *)
                    let live_clauses =
                      elim_global_defining_existentials ~max_rows q prep.live_clauses in
                    let has_contra_clause = List.exists (fun cl ->
                        Result.is_error (safe_separate_subst q cl.concl_num))
                        live_clauses in
                    let fast_candidate =
                      if has_contra_clause || prep.negatives <> [] || live_clauses = [] then None
                      else
                        let all_atoms =
                          entry_num
                          @ List.concat_map (fun cl -> cl.prem_num @ cl.concl_num)
                              live_clauses in
                        let ext_count = List.length (List.filter (function
                            | NumDefs.Opti _ | NumDefs.Subopti _ -> true | _ -> false)
                            all_atoms) in
                        if ext_count > 3 || List.exists NumDefs.is_nonlinear_atom all_atoms then None
                        else
                          let hidden =
                            VarSet.diff (NumDefs.fvs_formula all_atoms) int_guard_vars in
                          let public_entry =
                            List.filter (fun a ->
                                VarSet.subset (NumDefs.fvs_atom a) int_guard_vars)
                              entry_num in
                          try
                            match NumQuery.project_single_cell ~max_rows ~vars:hidden
                                    ~admission:public_entry all_atoms with
                            | None -> None
                            | Some cell -> validate_candidate cell
                          with
                          | NumLogic.Projection_limit _ -> None
                          | NumLogic.Nonlinear_elimination -> None
                          | NumDefs.Coefficient_overflow _ -> None in
                    let fast_else_ok = match fast_candidate, else_prob with
                      | Some [single], None -> Some single
                      | Some [single], Some ep ->
                        if check_else_negation ~env ~comparisons:[single] ep = Checks then
                          Some single
                        else None
                      | _ -> None in
                    match fast_else_ok with
                    | Some single -> Abduced [single]
                    | None ->
                      (* Path 2: Connected hidden-component violation projection
                         onto [int_guard_vars] + complement backtracking /
                         [NumNeg.sparse_separating_guard]. *)
                      let relevant_premise seeds prem_atoms =
                        let hidden_of f =
                          VarSet.diff (NumDefs.fvs_formula f) int_guard_vars in
                        let init_hidden = hidden_of seeds in
                        if VarSet.is_empty init_hidden then []
                        else
                          let rec expand hvars picked rest =
                            let touched, untouched = List.partition (fun a ->
                                not (VarSet.is_empty
                                       (VarSet.inter hvars (NumDefs.fvs_atom a)))) rest in
                            if touched = [] then picked
                            else
                              let hvars' =
                                VarSet.union hvars (hidden_of touched) in
                              expand hvars' (touched @ picked) untouched in
                          expand init_hidden [] prem_atoms in
                      let project_forbidden ~seeds ~prem_atoms loc =
                        let public_prem = List.filter (fun a ->
                            VarSet.subset (NumDefs.fvs_atom a) int_guard_vars)
                            prem_atoms in
                        let rel = relevant_premise seeds prem_atoms in
                        let atoms = seeds @ public_prem @ rel in
                        if List.exists NumDefs.is_nonlinear_atom atoms then (
                          note_limit "nonlinear numeric constraint";
                          [])
                        else
                          let hidden =
                            VarSet.diff (NumDefs.fvs_formula atoms) int_guard_vars in
                          if VarSet.is_empty hidden then
                            let cell = seeds @ public_prem in
                            match check_feasible ~max_rows (entry_num @ cell) with
                            | Feas_sat -> [cell, loc]
                            | Feas_unsat -> []
                            | Feas_unknown r -> note_limit r; [cell, loc]
                          else
                            try
                              let cells =
                                NumLogic.project_exists_charged ~charge ~round_int:true
                                  ~vars:hidden atoms in
                              List.filter_map (fun cell ->
                                  match check_feasible ~max_rows (entry_num @ cell) with
                                  | Feas_sat -> Some (cell, loc)
                                  | Feas_unsat -> None
                                  | Feas_unknown r -> note_limit r; Some (cell, loc))
                                cells
                            with
                            | NumLogic.Projection_limit _ ->
                              note_limit "numeric projection limit"; []
                            | NumLogic.Nonlinear_elimination ->
                              note_limit "nonlinear elimination limit"; []
                            | NumDefs.Coefficient_overflow _ ->
                              note_limit "numeric coefficient overflow"; [] in
                      let neg_forbidden =
                        List.concat_map (fun (prem_num, loc, _) ->
                            let public, hidden_atoms = List.partition (fun a ->
                                VarSet.subset (NumDefs.fvs_atom a) int_guard_vars) prem_num in
                            project_forbidden ~seeds:(if hidden_atoms = [] then public else hidden_atoms)
                              ~prem_atoms:prem_num loc) prep.negatives in
                      let pos_forbidden =
                        List.concat_map (fun cl ->
                            match elim_clause_private_existentials q VarSet.empty cl with
                            | Error _ ->
                              let public, hidden_atoms = List.partition (fun a ->
                                  VarSet.subset (NumDefs.fvs_atom a) int_guard_vars) cl.prem_num in
                              project_forbidden
                                ~seeds:(if hidden_atoms = [] then public else hidden_atoms)
                                ~prem_atoms:cl.prem_num dummy_loc
                            | Ok cl ->
                            let ex_in_concl =
                              VarSet.exists (fun v -> not (q.uni_v v))
                                (NumDefs.fvs_formula cl.concl_num) in
                            if ex_in_concl then (
                              note_limit "branch has existential numeric constraints outside guard proposal";
                              [])
                            else
                              let prem_st =
                                try
                                  match NumLogic.satisfiable_charged ~charge cl.prem_num with
                                  | Right st -> Some st
                                  | Left _ -> None
                                with NumLogic.Projection_limit _ -> None in
                              List.concat_map (fun a ->
                                  let entailed = match prem_st with
                                    | Some st ->
                                      (try NumLogic.implies_cnj_charged ~charge st [a]
                                       with NumLogic.Projection_limit _ -> false)
                                    | None -> false in
                                  if entailed then []
                                  else
                                    let viols = NumLogic.atom_violations (fun lc hi lo -> hi, lo, lc) a in
                                    List.concat_map (fun pairs ->
                                        let is_int (hi, lo, _) =
                                          subsort (NumDefs.term_sort (NumDefs.diff hi lo)) Int_sort in
                                        if List.for_all is_int pairs then
                                          let neg = List.map (fun (hi, lo, lc) ->
                                              NumDefs.Leq (NumDefs.Add [lo; NumDefs.Cst (1, 1)], hi, lc))
                                              pairs in
                                          project_forbidden ~seeds:neg ~prem_atoms:cl.prem_num
                                            (NumDefs.atom_loc a)
                                        else []) viols)
                                cl.concl_num)
                          live_clauses in
                      let forbidden = neg_forbidden @ pos_forbidden in
                      let fuel = ref (max 1 env.knobs.abd_timeout_count) in
                      let best = ref fast_candidate in
                      (* Step 2a: Direct integer complement backtracking over forbidden cells. *)
                      let rec choose chosen = function
                        | [] ->
                          (match validate_candidate chosen with
                           | Some cand -> best := prefer_better !best cand
                           | None -> ())
                        | (cell, _) :: rest ->
                          if !fuel <= 0 then
                            note_limit "guard search fuel exhausted"
                          else
                            (* Skip cell if already excluded by [entry_num @ chosen]. *)
                            let excluded =
                              chosen <> [] &&
                              match check_feasible ~max_rows (entry_num @ chosen @ cell) with
                              | Feas_unsat -> true
                              | Feas_sat | Feas_unknown _ -> false in
                            if excluded then choose chosen rest
                            else
                              let alts = cell_complements ~guard_vars:int_guard_vars cell in
                              List.iter (fun alt ->
                                  if !fuel > 0 then (
                                    decr fuel;
                                    match check_feasible ~max_rows (entry_num @ alt :: chosen) with
                                    | Feas_sat -> choose (alt :: chosen) rest
                                    | Feas_unsat -> ()
                                    | Feas_unknown r -> note_limit r))
                                alts in
                      if forbidden <> [] then choose [] forbidden;
                      (* Step 2b: Fallback to [NumNeg.sparse_separating_guard] when
                         direct complements did not find a valid guard. *)
                      let sep_candidate =
                        match !best with
                        | Some _ -> !best
                        | None when forbidden <> [] && !fuel > 0 ->
                          let entry_st_opt =
                            try
                              match NumLogic.satisfiable_charged ~charge entry_num with
                              | Right st -> Some st
                              | Left _ -> None
                            with NumLogic.Projection_limit _ -> None in
                          let forbidden_states =
                            List.filter_map (fun (cell, _) ->
                                try
                                  match NumLogic.satisfiable_charged ~charge cell with
                                  | Right st -> Some st
                                  | Left _ -> None
                                with NumLogic.Projection_limit _ -> None)
                              forbidden in
                          (match entry_st_opt, forbidden_states with
                           | Some entry_st, _ :: _ ->
                             let loc = match forbidden with
                               | (_, lc) :: _ -> lc | [] -> dummy_loc in
                             let accept forms =
                               let to_strict_int w =
                                 (* [w > 0] over integers is [1 <= w]. *)
                                 NumDefs.Leq (NumDefs.Cst (1, 1), w, loc) in
                               validate_candidate (List.map to_strict_int forms) in
                             (try
                                NumNeg.sparse_separating_guard env
                                  ~variables:int_guard_vars ~live:[entry_st]
                                  ~forbidden_states ~fuel ~accept loc
                              with NumNeg.Out_of_fuel ->
                                note_limit "guard search fuel exhausted"; None)
                           | _ -> None)
                        | None -> None in
                      match sep_candidate with
                      | Some cand -> Abduced cand
                      | None ->
                        match !hit_limit with
                        | Some r -> Undecided_abd r
                        | None -> Failed "no satisfiable comparison guard suffices"

  let abduce ~env ~guard_vars ~entry_prem ?else_prob then_prob =
    or_on_overflow (fun r -> Undecided_abd r) (fun () ->
        abduce ~env ~guard_vars ~entry_prem ?else_prob then_prob)
end
