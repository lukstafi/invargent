(** Open-world distributive lattice sort operations for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

open Defs
open LatticeDefs
open Aux

(* Required by [Joint.AbductionParams]; [LatticeAbdParams.abd_fail_timeout]
   is [max_int], so the flag can fire only in principle. *)
let abd_fail_flag = ref false
let last_abd_semantic_states = ref 0

let lattice_of = LatticeLogic.lattice_of
let typ_of_lattice = LatticeLogic.typ_of_lattice
let sort_formula = LatticeLogic.sort_formula
let formula_of_sort = LatticeLogic.formula_of_sort
let sort_of_assoc = LatticeLogic.sort_of_assoc
let sort_of_subst = LatticeLogic.sort_of_subst

type state = LatticeLogic.state

let empty_state = LatticeLogic.empty_state

let resolve_poset ?poset state =
  match poset with
  | Some p -> p
  | None -> Option.value (LatticeLogic.state_poset state) ~default:(current_lattice ())

let formula_loc_lat = LatticeLogic.formula_loc
let dedup_formula = LatticeLogic.dedup_formula
let decompose_leq = LatticeLogic.decompose_leq
let decompose_formula = LatticeLogic.decompose_formula
let state_formula = LatticeLogic.state_formula
let collapse_atoms = LatticeLogic.collapse_atoms
let split_edges_on_var = LatticeLogic.split_edges_on_var
let implies_leq_state = LatticeLogic.implies_leq

let satisfiable ?poset ?(state = empty_state) cnj =
  LatticeLogic.satisfiable (resolve_poset ?poset state) ~state cnj

let satisfiable_exn ?poset ?(state = empty_state) cnj =
  LatticeLogic.satisfiable_exn (resolve_poset ?poset state) ~state cnj

let implies_atom ?poset st a =
  LatticeLogic.implies_atom (resolve_poset ?poset st) st a

let implies_cnj ?poset st cnj =
  LatticeLogic.implies_cnj (resolve_poset ?poset st) st cnj

let equiv_formula ?(poset = current_lattice ()) ?guard f1 f2 =
  LatticeLogic.equiv_formula poset ?guard f1 f2

let project_exists ?(poset = current_lattice ()) ~vars cnj =
  LatticeLogic.project_exists poset ~vars cnj

let project_consequences ?(poset = current_lattice ()) ~vars cnj =
  LatticeLogic.project_consequences poset ~vars cnj

let state_vars st = fvs_formula (state_formula st)

(* {2 Quantifier-scoped checks for [Invariants.split]} *)

(* Predicate ownership can split a prenex block. Any lattice variable in
   Split's [avs] is fresh, so [holds] rejects either tied universal when a
   mixed consequence returns to the residual. The #349 ports in
   [Invargent_search.LatticeSort] and [Invargent_search.OrderSort] check
   every tied rightmost universal via [QuantScope.ownership]. *)
let rightmost_var q vs =
  let elems = VarSet.elements vs in
  maximum ~leq:(fun v1 v2 -> q.cmp_v v1 v2 <> Right_of) elems

let quantifier_consequences q poset state next_atoms =
  let all_vars = fvs_formula next_atoms in
  let uni_vars = VarSet.filter q.uni_v all_vars in
  if VarSet.is_empty uni_vars then [] else
  let out = ref [] in
  VarSet.iter (fun u ->
      let to_elim = VarSet.filter (fun w -> q.cmp_v w u = Right_of) all_vars in
      let proj = project_consequences ~poset ~vars:to_elim next_atoms in
      List.iter (fun a ->
          if not (implies_atom ~poset state a) then
            let vs = fvs_atom a in
            if not (VarSet.is_empty vs) then
              let v = rightmost_var q vs in
              if q.uni_v v then out := (v, a) :: !out) proj)
    uni_vars;
  List.rev !out

let holds q avs state cnj =
  if cnj = [] then state else
  let poset = current_lattice () in
  let next = satisfiable_exn ~poset ~state cnj in
  let next_atoms = state_formula next in
  List.iter (fun (v, a) ->
      if not (VarSet.mem v avs) then
        raise (Terms.Contradiction
                 (Lattice_sort, "Lattice quantifier violation", None, atom_loc a)))
    (quantifier_consequences q poset state next_atoms);
  next

let abductive_holds q ~bvs state cnj =
  if cnj = [] then state, [] else
  let poset = current_lattice () in
  let next = satisfiable_exn ~poset ~state cnj in
  let next_atoms = state_formula next in
  let storeable = ref [] in
  List.iter (fun (v, a) ->
      if VarSet.mem v bvs then storeable := a :: !storeable
      else
        raise (Terms.Contradiction
                 (Lattice_sort, "Lattice quantifier violation", None, atom_loc a)))
    (quantifier_consequences q poset state next_atoms);
  let more = collapse_atoms ~bvs ~q poset ~guard:(state_formula state) (List.rev !storeable) in
  (* Keep exact input orientation when an input atom is itself storeable,
     so [Invariants.abductive_holds] recognizes it in [old_lat]. *)
  let more = List.map (fun a ->
      match List.find_opt (eq_atom a) cnj with
      | Some orig -> orig
      | None -> a) more in
  let input_moved = List.exists (fun c -> List.exists (eq_atom c) more) cnj in
  (if input_moved then state else next), more

(* {2 Substitution separation, simplification, and pruning} *)

let separate_subst q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply cnj =
  LatticeLogic.separate_subst (current_lattice ()) q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply cnj

let prune_redundant _q ?localvs ?guard ~initstep:_ cnj =
  if cnj = [] then [] else
  let poset = current_lattice () in
  let guard_st = match guard with
    | None | Some [] -> empty_state
    | Some g ->
      match satisfiable ~poset g with
      | Right st -> st
      | Left _ -> empty_state in
  let cnj = List.filter (fun a -> not (taut_atom ~poset a)) (dedup_formula cnj) in
  let cnj = match localvs with
    | None -> cnj
    | Some lvs ->
      List.filter (fun a ->
          let avs = fvs_atom a in
          VarSet.is_empty avs || not (VarSet.is_empty (VarSet.inter lvs avs))) cnj in
  let rec loop kept = function
    | [] -> List.rev kept
    | a :: rest ->
      let others = List.rev_append kept rest in
      let implied = match satisfiable ~poset ~state:guard_st others with
        | Right st -> implies_atom ~poset st a
        | Left _ -> false in
      if implied then loop kept rest
      else loop (a :: kept) rest in
  loop [] cnj

let simplify q ?keepvs ?localvs ?guard elimvs cnj =
  if cnj = [] then [], [] else
  let poset = current_lattice () in
  let to_elim = match keepvs with
    | None -> elimvs
    | Some ks -> VarSet.diff elimvs ks in
  let surviving, projected = project_exists ~poset ~vars:to_elim cnj in
  let collapsed = collapse_atoms ~q poset ?guard projected in
  let atoms = match localvs with
    | None -> collapsed
    | Some lvs ->
      let keep_set = VarSet.union lvs (vars_of_list surviving) in
      List.filter (fun a ->
          let avs = fvs_atom a in
          VarSet.is_empty avs || not (VarSet.is_empty (VarSet.inter keep_set avs))) collapsed in
  let atoms = prune_redundant q ?guard ~initstep:false atoms in
  let fvs = fvs_formula atoms in
  let surviving = List.filter (fun v -> VarSet.mem v fvs) surviving in
  surviving, atoms

(* {2 Abduction and negative-clause elimination} *)

let scope_ok_vars q ~bvs ~upward_of vs =
  let elems = VarSet.elements vs in
  if elems = [] then true
  else
    let check_var w = VarSet.mem w bvs || not (q.uni_v w) in
    let rec check_pairs = function
      | [] -> true
      | v1 :: rest ->
        let ok_rest = List.for_all (fun v2 ->
            let b1 = VarSet.mem v1 bvs and b2 = VarSet.mem v2 bvs in
            if b1 && b2 then
              let right, left =
                if q.cmp_v v1 v2 = Right_of then v1, v2 else v2, v1 in
              upward_of left right
              || q.cmp_v right left = Same_params
              || q.cmp_v right left = Same_quant
            else
              let ok1 = check_var v1 and ok2 = check_var v2 in
              if ok1 && ok2 then true
              else if ok1 && q.uni_v v2 then
                q.cmp_v v2 v1 = Left_of && upward_of v2 v1
              else if ok2 && q.uni_v v1 then
                q.cmp_v v1 v2 = Left_of && upward_of v1 v2
              else false) rest in
        ok_rest && check_pairs rest in
    (match elems with
     | [v] -> check_var v
     | _ -> check_pairs elems)

let scope_ok_atom q ~bvs ~upward_of u v =
  let vs = VarSet.union (fvs_term u) (fvs_term v) in
  scope_ok_vars q ~bvs ~upward_of vs

(* Maximal exclusion upper bound for declared constant [c]:
   [M(c) = ⊔ {d ∈ C | c ≰_P d}]. By negative fact 2, [c ≰ M(c)] while every
   constant not above [c] lies below [M(c)]. *)
let max_exclusion_bound poset cid =
  let k = poset_const_count poset in
  let terms = ref [] in
  for d = 1 to k do
    if not (poset_leq_id poset cid d) then
      terms := Const (poset_name_of_id poset d) :: !terms
  done;
  join_terms ~poset (List.rev !terms)

let consts_below_term poset t =
  let k = poset_const_count poset in
  let cnt = ref 0 in
  for i = 1 to k do
    if implies_leq_state poset empty_state (Const (poset_name_of_id poset i)) t then incr cnt
  done;
  !cnt

let consts_above_term poset t =
  let k = poset_const_count poset in
  let cnt = ref 0 in
  for i = 1 to k do
    if implies_leq_state poset empty_state t (Const (poset_name_of_id poset i)) then incr cnt
  done;
  !cnt

let negation_elim q ~bvs ~upward_of ~verif_cns ?(base_ans = []) neg_guards =
  let poset = current_lattice () in
  let live_guards = List.filter (fun (g, _) ->
      g <> [] && is_right (satisfiable ~poset (base_ans @ g))) neg_guards in
  if live_guards = [] then [] else
  let bvs_lat = VarSet.filter (fun v -> var_sort v = Lattice_sort) bvs in
  let relevant_vars = List.fold_left (fun acc (g, _) ->
      VarSet.union acc (VarSet.inter bvs_lat (fvs_formula g)))
      VarSet.empty live_guards in
  let var_terms = List.map (fun v -> LVar v) (VarSet.elements relevant_vars) in
  let k = poset_const_count poset in
  let decl_consts = List.init k (fun i -> Const (poset_name_of_id poset (i + 1))) in
  let excl_bounds = List.init k (fun i -> max_exclusion_bound poset (i + 1)) in
  let all_rhs_consts =
    List.sort_uniq Stdlib.compare (Bot :: Top :: decl_consts @ excl_bounds) in
  let all_lhs_consts =
    List.sort_uniq Stdlib.compare (Bot :: Top :: decl_consts) in
  let loc = List.fold_left (fun acc (_, lc) -> loc_union acc lc) dummy_loc live_guards in
  let valid_cand a =
    is_right (satisfiable ~poset (a :: base_ans)) &&
    List.for_all (fun st -> is_right (satisfiable ~poset ~state:st [a])) verif_cns in
  let candidates = ref [] in
  let add_cand u v =
    if u <> v && scope_ok_atom q ~bvs ~upward_of u v then
      let vs = VarSet.union (fvs_term u) (fvs_term v) in
      if not (VarSet.is_empty relevant_vars) && VarSet.is_empty vs then ()
      else
        let a = Leq (u, v, loc) in
        if not (taut_atom ~poset a) && valid_cand a then
          candidates := a :: !candidates in
  List.iter (fun u ->
      List.iter (fun v -> add_cand u v) (var_terms @ all_rhs_consts)) var_terms;
  List.iter (fun c ->
      List.iter (fun v -> add_cand c v) var_terms) all_lhs_consts;
  (* Deduplicate semantically equivalent candidates. *)
  let candidates =
    let rec dedup acc = function
      | [] -> List.rev acc
      | c :: rest ->
        if List.exists (fun a -> equiv_formula ~poset [a] [c]) acc then dedup acc rest
        else dedup (c :: acc) rest in
    dedup [] (List.rev !candidates) in
  (* Lower rank = weaker / more general. *)
  let cand_rank = function
    | Leq (LVar _, LVar _, _) -> 0, 0
    | Leq (LVar _, t, _) when VarSet.is_empty (fvs_term t) ->
      (* More declared constants below upper bound [t] means weaker bound. *)
      let below = consts_below_term poset t in
      (if t = Bot then 2 else 1), -below
    | Leq (t, LVar _, _) when VarSet.is_empty (fvs_term t) ->
      let above = consts_above_term poset t in
      (if t = Top then 2 else 1), -above
    | _ -> 3, 0 in
  let rec greedy acc remaining =
    if remaining = [] then List.rev acc else
    let still_valid c =
      is_right (satisfiable ~poset (c :: acc @ base_ans)) &&
      List.for_all (fun st ->
          is_right (satisfiable ~poset ~state:st (c :: acc))) verif_cns in
    let scored = List.filter_map (fun c ->
        if not (still_valid c) then None else
        let excluded, left = List.partition (fun (g, _) ->
            not (is_right (satisfiable ~poset (c :: acc @ base_ans @ g)))) remaining in
        let n_ex = List.length excluded in
        if n_ex = 0 then None else Some (n_ex, cand_rank c, c, left)) candidates in
    match scored with
    | _ :: _ ->
      let best = List.fold_left (fun ((n1, r1, _, _) as b1) ((n2, r2, _, _) as b2) ->
          if n2 > n1 || (n2 = n1 && compare r2 r1 < 0) then b2 else b1)
          (List.hd scored) (List.tl scored) in
      let _, _, c, left = best in
      greedy (c :: acc) left
    | [] ->
      (* No single candidate excludes any remaining guard. Search for a
         minimal valid conjunction of candidates that jointly contradicts
         a remaining guard (e.g. [A ≤ e ∧ A ≤ f] excluding [e ⊓ f = ⊥]). *)
      let cur_base = acc @ base_ans in
      let cur_base_st = match satisfiable ~poset cur_base with
        | Right st -> st | Left _ -> empty_state in
      let cur_verif = List.filter_map (fun st ->
          match satisfiable ~poset ~state:st acc with
          | Right st' -> Some st'
          | Left _ -> None) verif_cns in
      let joint_rank c =
        let cross = match c with
          | Leq (LVar _, LVar _, _) -> 1
          | _ -> 0 in
        cross, cand_rank c in
      let find_joint_for g =
        let g_vars = fvs_formula g in
        let rel_cands =
          let valid = List.filter (fun c ->
              still_valid c && not (implies_atom ~poset cur_base_st c)) candidates in
          let scoped =
            if VarSet.is_empty g_vars then valid
            else List.filter (fun c ->
                let cvs = fvs_atom c in
                VarSet.is_empty cvs || not (VarSet.is_empty (VarSet.inter cvs g_vars))) valid in
          let pool = if scoped <> [] then scoped else valid in
          Array.of_list (List.sort (fun c1 c2 ->
              compare (joint_rank c1) (joint_rank c2)) pool) in
        let n = Array.length rel_cands in
        if n < 2 then None else
        let max_depth = min n (max 2 (VarSet.cardinal g_vars + 1)) in
        let rec try_depth depth =
          if depth > max_depth then None else
          let visited = ref [] in
          let rec dfs chosen cur_st cur_v rem_d idx =
            if rem_d = 0 then
              if not (is_right (satisfiable ~poset (chosen @ cur_base @ g))) then
                Some (List.rev chosen)
              else None
            else if idx >= n || n - idx < rem_d then None
            else
              let rec loop j =
                if j > n - rem_d then None
                else
                  let c = rel_cands.(j) in
                  if implies_atom ~poset cur_st c then loop (j + 1)
                  else
                    match satisfiable ~poset ~state:cur_st [c] with
                    | Left _ -> loop (j + 1)
                    | Right next_st ->
                      let next_chosen = c :: chosen in
                      if List.exists (equiv_formula ~poset next_chosen) !visited then
                        loop (j + 1)
                      else
                        let rec check_v acc_v = function
                          | [] -> Some (List.rev acc_v)
                          | vst :: rest ->
                            match satisfiable ~poset ~state:vst [c] with
                            | Right vst' -> check_v (vst' :: acc_v) rest
                            | Left _ -> None in
                        match check_v [] cur_v with
                        | None -> loop (j + 1)
                        | Some next_v ->
                          visited := next_chosen :: !visited;
                          match dfs next_chosen next_st next_v (rem_d - 1) (j + 1) with
                          | Some _ as ok -> ok
                          | None -> loop (j + 1) in
              loop idx in
          match dfs [] cur_base_st cur_verif depth 0 with
          | Some _ as ok -> ok
          | None -> try_depth (depth + 1) in
        try_depth 2 in
      let rec try_guards = function
        | [] -> List.rev acc
        | (g, _) :: rest ->
          match find_joint_for g with
          | None -> try_guards rest
          | Some chosen ->
            let acc' = List.rev_append chosen acc in
            let left = List.filter (fun (g', _) ->
                is_right (satisfiable ~poset (acc' @ base_ans @ g'))) remaining in
            greedy acc' left in
      try_guards remaining in
  let raw = greedy [] live_guards in
  let excluded_guards = List.filter (fun (g, _) ->
      not (is_right (satisfiable ~poset (raw @ base_ans @ g)))) live_guards in
  let rec trim kept = function
    | [] -> List.rev kept
    | a :: rest ->
      let others = List.rev_append kept rest in
      if List.for_all (fun (g, _) ->
          not (is_right (satisfiable ~poset (others @ base_ans @ g)))) excluded_guards
      then trim kept rest
      else trim (a :: kept) rest in
  collapse_atoms ~bvs ~q poset (trim [] raw)

let subterms_of_formula = LatticeLogic.subterms_of_formula

module LatticeAbdParams = struct
  type accu = LatticeDefs.formula
  type args = {
    poset : poset;
    q : quant_ops;
    bvs : VarSet.t;
    upward_of : var_name -> var_name -> bool;
    nonparam_vars : VarSet.t;
    verif_cns : state list;
    visited_states : LatticeDefs.formula list ref;
  }
  type answer = LatticeDefs.formula
  type discarded = LatticeDefs.formula
  type branch = LatticeDefs.formula * LatticeDefs.formula
  type br_state = state
  type validation = (VarSet.t * br_state) list

  (* Finite answer space + semantic discard exclusion terminate without a
     pass or fail budget. *)
  let abd_fail_timeout = ref max_int
  let abd_fail_flag = abd_fail_flag

  let extract_ans acc = acc
  let discard_ans acc = acc
  let concl_of_br (_, concl) = formula_of_sort concl
  let is_taut ans = ans = []
  let pr_branch ppf (prem, concl) =
    Format.fprintf ppf "@[<2>%a@ ⟹@ %a@]" pr_formula prem pr_formula concl
  let pr_ans = pr_formula

  let implies_discard poset ans discard =
    if discard = [] then false else
    match satisfiable ~poset ans with
    | Left _ -> true
    | Right st ->
      List.exists (fun d -> d <> [] && implies_cnj ~poset st d) discard

  let validate_cand args ~discard ~validation ans =
    if implies_discard args.poset ans discard then None else
    match satisfiable ~poset:args.poset ans with
    | Left _ -> None
    | Right st_ans ->
      let has_foreign_uni =
        VarSet.exists (fun v -> args.q.uni_v v && not (VarSet.mem v args.bvs))
          (fvs_formula ans) in
      let qviol =
        has_foreign_uni &&
        List.exists (fun (v, _) -> not (VarSet.mem v args.bvs))
          (quantifier_consequences args.q args.poset empty_state (state_formula st_ans)) in
      if qviol then None else
      let ok_verif = List.for_all (fun st ->
          is_right (satisfiable ~poset:args.poset ~state:st ans)) args.verif_cns in
      if not ok_verif then None else
      let rec check_val acc = function
        | [] -> Some (List.rev acc)
        | (vs, st) :: rest ->
          match satisfiable ~poset:args.poset ~state:st ans with
          | Left _ -> None
          | Right st' -> check_val ((vs, st') :: acc) rest in
      check_val [] validation

  let candidates_for_goal args prem_st prem concl (a, b, lc) =
    let poset = args.poset in
    let k = poset_const_count poset in
    let const_terms =
      Bot :: Top :: List.init k (fun i -> Const (poset_name_of_id poset (i + 1))) in
    let bvs_terms = List.map (fun v -> LVar v)
        (VarSet.elements (VarSet.filter (fun v -> var_sort v = Lattice_sort) args.bvs)) in
    let branch_terms = subterms_of_formula (prem @ concl) in
    let pairs =
      OrderClosure.rank_goal_candidates
        ~normalize:(normalize_term ~poset)
        ~term_size
        ~bvs:args.bvs
        ~nonparam_vars:args.nonparam_vars
        ~fvs:fvs_term
        ~is_ext:(function Bot | Top -> true | _ -> false)
        ~consts_above:(consts_above_term poset)
        ~consts_below:(consts_below_term poset)
        ~exact_weak_bonus:(k + 2)
        ~implies_leq:(implies_leq_state poset prem_st)
        ~scope_ok:(scope_ok_atom args.q ~bvs:args.bvs ~upward_of:args.upward_of)
        ~is_taut:(fun u v -> taut_atom ~poset (Leq (u, v, lc)))
        ~pool:(branch_terms @ bvs_terms @ const_terms)
        (a, b) in
    List.map (fun (u, v) -> Leq (u, v, lc)) pairs

  let abd_simple args ~discard ~validation ~validate:_ ~neg_validate:_ acc (prem, concl) =
    let eq_concl, leq_concl = List.partition (function Eq _ -> true | Leq _ -> false) concl in
    let goals = decompose_formula args.poset (eq_concl @ leq_concl) in
    let local_visited = ref [] in
    let record_state ans =
      if not (List.exists (equiv_formula ~poset:args.poset ans) !(args.visited_states)) then
        args.visited_states := ans :: !(args.visited_states) in
    let rec solve ans val_st =
      if List.exists (equiv_formula ~poset:args.poset ans) !local_visited then None
      else (
        local_visited := ans :: !local_visited;
        record_state ans;
        match satisfiable ~poset:args.poset (ans @ prem) with
        | Left _ -> None
        | Right prem_st ->
          match List.find_opt (fun (a, b, _) ->
              not (implies_leq_state args.poset prem_st a b)) goals with
          | None -> Some (ans, val_st)
          | Some goal ->
            let cands = candidates_for_goal args prem_st prem concl goal in
            let rec try_cands = function
              | [] -> None
              | c :: rest ->
                let ans' = c :: ans in
                match validate_cand args ~discard ~validation:val_st ans' with
                | None -> try_cands rest
                | Some val_st' ->
                  match solve ans' val_st' with
                  | Some _ as ok -> ok
                  | None -> try_cands rest in
            try_cands cands) in
    solve acc validation
end

module LatticeAbd = Joint.JointAbduction (LatticeAbdParams)

let abd q ~bvs ~xbvs:_ ~upward_of ~nonparam_vars ~discard ?(verif_cns = []) brs =
  abd_fail_flag := false;
  let poset = current_lattice () in
  let branches = List.map (fun (_, _, prem, concl) -> prem, concl) brs in
  let live_branches = List.filter (fun (_, concl) -> concl <> []) branches in
  last_abd_semantic_states := 0;
  if live_branches = [] then [], [] else
  let init_validation = List.filter_map (fun (prem, concl) ->
      match satisfiable ~poset (prem @ concl) with
      | Right st ->
        Some (VarSet.union (fvs_formula prem) (fvs_formula concl), st)
      | Left _ -> None) branches in
  let visited_states = ref [] in
  let args = LatticeAbdParams.{
      poset; q; bvs; upward_of; nonparam_vars; verif_cns; visited_states;
    } in
  let ans = LatticeAbd.abd args ~discard init_validation
      ~validate:(fun _ _ -> ()) ~neg_validate:(fun _ -> 0) [] live_branches in
  last_abd_semantic_states := List.length !visited_states;
  let collapsed = collapse_atoms ~bvs ~q poset ans in
  let preserves atoms =
    (not (LatticeAbdParams.implies_discard poset atoms discard)) &&
    is_right (satisfiable ~poset atoms) &&
    List.for_all (fun st -> is_right (satisfiable ~poset ~state:st atoms)) verif_cns &&
    List.for_all (fun (prem, concl) ->
        match satisfiable ~poset (atoms @ prem) with
        | Left _ -> false
        | Right st -> implies_cnj ~poset st concl) live_branches in
  let rec trim kept = function
    | [] -> List.rev kept
    | a :: rest ->
      let others = List.rev_append kept rest in
      if preserves others then trim kept rest
      else trim (a :: kept) rest in
  [], trim [] collapsed

(* {2 Generalization and convergence} *)

(* Compute tightest upper and lower bounds of [r] in a branch state [st]
   (with projected formula [proj]) over terms built from [other_terms] and
   compound bounds already present in [proj]. *)
let branch_bounds poset st proj other_terms r =
  let tr = LVar r in
  let upper_set = ref [] in
  let lower_set = ref [] in
  List.iter (fun t ->
      if t <> Top && not (has_var_term r t) && implies_leq_state poset st tr t then
        upper_set := t :: !upper_set;
      if t <> Bot && not (has_var_term r t) && implies_leq_state poset st t tr then
        lower_set := t :: !lower_set) other_terms;
  List.iter (function
      | Leq (s, t, _) ->
        if s = tr && not (has_var_term r t) && t <> Top then
          upper_set := t :: !upper_set;
        if t = tr && not (has_var_term r s) && s <> Bot then
          lower_set := s :: !lower_set
      | Eq (s, t, _) ->
        if s = tr && not (has_var_term r t) then (
          if t <> Top then upper_set := t :: !upper_set;
          if t <> Bot then lower_set := t :: !lower_set);
        if t = tr && not (has_var_term r s) then (
          if s <> Top then upper_set := s :: !upper_set;
          if s <> Bot then lower_set := s :: !lower_set)) proj;
  let ub = meet_terms ~poset !upper_set in
  let lb = join_terms ~poset !lower_set in
  lb, ub

let disjelim q ~target_vs ~preserve ~initstep:_ brs =
  let poset = current_lattice () in
  let live_branches = ref [] in
  let per_branch = List.map (fun (prem, br) ->
      let combined = prem @ br in
      match satisfiable ~poset combined with
      | Left _ -> None
      | Right st ->
        let all_vs = fvs_formula combined in
        let to_elim = VarSet.diff all_vs preserve in
        let proj = project_consequences ~poset ~vars:to_elim combined in
        let lc = formula_loc_lat combined in
        live_branches := (st, proj, lc) :: !live_branches;
        Some proj) brs in
  let live_branches = List.rev !live_branches in
  if live_branches = [] then [], [], [], per_branch else
  let keep_lat = VarSet.filter (fun v -> var_sort v = Lattice_sort) preserve in
  let target_lat = VarSet.filter (fun v -> var_sort v = Lattice_sort) target_vs in
  if VarSet.is_empty keep_lat then [], [], [], per_branch else
  let k = poset_const_count poset in
  let const_terms =
    Bot :: Top :: List.init k (fun i -> Const (poset_name_of_id poset (i + 1))) in
  let var_terms = List.map (fun v -> LVar v) (VarSet.elements keep_lat) in
  let all_terms = var_terms @ const_terms in
  let common_loc = List.fold_left (fun acc (_, _, lc) -> loc_union acc lc) dummy_loc live_branches in
  let summary = ref [] in
  (* Join branch upper bounds and meet branch lower bounds for each target variable. *)
  VarSet.iter (fun r ->
      if VarSet.mem r keep_lat then
        let other_terms = List.filter (fun t -> t <> LVar r) all_terms in
        let lbs, ubs = List.split (List.map (fun (st, proj, _) ->
            branch_bounds poset st proj other_terms r) live_branches) in
        let ub = join_terms ~poset ubs in
        let lb = meet_terms ~poset lbs in
        if ub <> Top then
          summary := Leq (LVar r, ub, common_loc) :: !summary;
        if lb <> Bot then
          summary := Leq (lb, LVar r, common_loc) :: !summary)
    target_lat;
  (* Also retain common pairwise atomic inequalities mentioning a target variable. *)
  let mentions_target u v =
    let is_t = function LVar x -> VarSet.mem x target_lat | _ -> false in
    is_t u || is_t v in
  List.iter (fun u ->
      List.iter (fun v ->
          if u <> v && mentions_target u v && not (taut_atom ~poset (Leq (u, v, dummy_loc))) then
            if List.for_all (fun (st, _, _) -> implies_leq_state poset st u v) live_branches then
              summary := Leq (u, v, common_loc) :: !summary) all_terms) all_terms;
  (* Validate every summary atom against every live branch. *)
  let validated = List.filter (fun a ->
      List.for_all (fun (st, _, _) -> implies_atom ~poset st a) live_branches)
      (List.rev !summary) in
  let common_ans = collapse_atoms ~q poset validated in
  [], [], common_ans, per_branch

let converge q ?localvs ?guard ~initstep old_cnj new_cnj =
  if old_cnj = [] then [] else
  let poset = current_lattice () in
  let guard_atoms = match guard with None -> [] | Some g -> g in
  match satisfiable ~poset (guard_atoms @ old_cnj),
        satisfiable ~poset (guard_atoms @ new_cnj) with
  | Left _, _ | _, Left _ ->
    prune_redundant q ?localvs ?guard ~initstep new_cnj
  | Right old_st, Right new_st ->
    if implies_cnj ~poset new_st old_cnj then old_cnj else
    let common_loc = loc_union (formula_loc_lat old_cnj) (formula_loc_lat new_cnj) in
    let retained_old = List.filter (implies_atom ~poset new_st) old_cnj in
    let retained_new = List.filter (implies_atom ~poset old_st) new_cnj in
    let shared_vs =
      let fvs = VarSet.inter (fvs_formula old_cnj) (fvs_formula new_cnj) in
      match localvs with
      | None -> fvs
      | Some lvs -> VarSet.inter fvs lvs in
    let k = poset_const_count poset in
    let const_terms =
      Bot :: Top :: List.init k (fun i -> Const (poset_name_of_id poset (i + 1))) in
    let all_vs = VarSet.union (fvs_formula old_cnj) (fvs_formula new_cnj) in
    let all_terms =
      List.map (fun v -> LVar v) (VarSet.elements all_vs) @ const_terms in
    let joined = ref (retained_old @ retained_new) in
    VarSet.iter (fun r ->
        let other_terms = List.filter (fun t -> t <> LVar r) all_terms in
        let lb1, ub1 = branch_bounds poset old_st old_cnj other_terms r in
        let lb2, ub2 = branch_bounds poset new_st new_cnj other_terms r in
        let ub = join_terms ~poset [ub1; ub2] in
        let lb = meet_terms ~poset [lb1; lb2] in
        if ub <> Top then joined := Leq (LVar r, ub, common_loc) :: !joined;
        if lb <> Bot then joined := Leq (lb, LVar r, common_loc) :: !joined)
      shared_vs;
    let valid = List.filter (fun a ->
        implies_atom ~poset old_st a && implies_atom ~poset new_st a) !joined in
    let res =
      prune_redundant q ?localvs ?guard ~initstep (collapse_atoms ~q poset ?guard valid) in
    if equiv_formula ~poset ~guard:guard_atoms old_cnj res then old_cnj
    else res

(* {2 Lattice-term witness search} *)

let witness_pool_limit = SearchConfig.witness_pool_limit
let witness_search_steps = SearchConfig.witness_search_steps
let last_witness_pool_size = SearchConfig.last_witness_pool_size

let find_witness = SearchConfig.find_lattice_witness

let implies_projected ?poset ~keep_vars st1 st2 =
  let poset = resolve_poset ?poset st2 in
  let f2 = state_formula st2 in
  if f2 = [] then true
  else
    let vars2 = fvs_formula f2 in
    let elim = VarSet.diff vars2 keep_vars in
    if VarSet.is_empty elim then implies_cnj ~poset st1 f2
    else
      let surviving, projected = project_exists ~poset ~vars:elim f2 in
      if surviving = [] then implies_cnj ~poset st1 projected
      else
        let scope =
          VarSet.diff (VarSet.union keep_vars (state_vars st1))
            (VarSet.of_list surviving) in
        Option.is_some
          (find_witness ~poset ~premise:(state_formula st1) ~scope
             ~hidden:surviving projected)

let specializes_rigid ?poset ~is_rigid ~can_elim st1 cnj st2 =
  let poset = resolve_poset ?poset st2 in
  let cnj = List.filter (fun a -> not (implies_atom ~poset st1 a)) cnj in
  if cnj = [] then false
  else
  let f2 = state_formula st2 in
  if f2 = [] then false
  else
    let all_vars = fvs_formula f2 in
    let rigid_vars = VarSet.filter is_rigid all_vars in
    if VarSet.is_empty rigid_vars then false
    else
      let st1_atoms = state_formula st1 in
      let st1_vars = fvs_formula st1_atoms in
      let consts =
        Bot :: Top :: List.map (fun s -> Const s) (poset_elements poset) in
      let rigid_in_st1 =
        List.map (fun v -> LVar v)
          (VarSet.elements (VarSet.filter is_rigid st1_vars)) in
      (* Prior [st1] local variables only need rigid protection when they lie
         in the connected component of a rigid witness in [st1]. *)
      let rigid_linked_st1 =
        let rec expand seen =
          let next =
            List.fold_left (fun acc a ->
                let avs = fvs_atom a in
                if not (VarSet.is_empty (VarSet.inter acc avs)) then
                  VarSet.union acc avs
                else acc)
              seen st1_atoms in
          if VarSet.cardinal next = VarSet.cardinal seen then seen
          else expand next in
        expand (VarSet.filter is_rigid st1_vars) in
      let st1_subterms = subterms_of_formula st1_atoms in
      let witnessed st ~hidden req =
        if req = [] then true
        else if hidden = [] then implies_cnj ~poset st req
        else
          let hidden_set = VarSet.of_list hidden in
          let scope =
            VarSet.diff (VarSet.union (state_vars st) (fvs_formula req))
              hidden_set in
          Option.is_some
            (find_witness ~poset ~premise:(state_formula st) ~scope ~hidden req) in
      (* Resolve prior [st1] local variables equated to a rigid or visible kept
         term (preferring rigid so an alias shared with a rigid witness never
         masquerades as visible). *)
      let subst_st1_aliases ~is_local_ex atoms =
        let st1_locals =
          VarSet.filter is_local_ex
            (VarSet.inter st1_vars (fvs_formula atoms)) in
        if VarSet.is_empty st1_locals then atoms
        else
          let is_vis_kept v = not (is_rigid v) && not (is_local_ex v) in
          let vis_terms =
            List.map (fun v -> LVar v)
              (VarSet.elements (VarSet.filter is_vis_kept st1_vars))
            @ consts
            @ List.filter (fun t ->
                match t with
                | Join _ | Meet _ -> VarSet.for_all is_vis_kept (fvs_term t)
                | _ -> false)
                st1_subterms in
          let lsb =
            VarSet.fold (fun a acc ->
                let find_eq pool =
                  List.find_opt
                    (fun t -> implies_atom ~poset st1 (Eq (LVar a, t, dummy_loc)))
                    pool in
                match find_eq rigid_in_st1 with
                | Some rep -> VarMap.add a (rep, dummy_loc) acc
                | None ->
                  match find_eq vis_terms with
                  | Some rep -> VarMap.add a (rep, dummy_loc) acc
                  | None -> acc)
              st1_locals VarMap.empty in
          if VarMap.is_empty lsb then atoms
          else
            List.filter (fun a -> not (implies_atom ~poset st1 a))
              (List.map (lsubst_atom lsb) atoms) in
      (* Substitute fresh variables equated in [atoms] to a restricted variable
         before projection, so obligations on a rigid witness cannot be
         re-derived as visible-only consequences. *)
      let subst_fresh_rigid ~is_fresh_ex ~is_restricted atoms =
        let avs = fvs_formula atoms in
        let fresh_in_atoms = VarSet.filter is_fresh_ex avs in
        let rest_in_atoms =
          List.map (fun v -> LVar v)
            (VarSet.elements (VarSet.filter is_restricted avs)) in
        if VarSet.is_empty fresh_in_atoms || rest_in_atoms = [] then atoms
        else
          match satisfiable ~poset atoms with
          | Left _ -> atoms
          | Right st_cnj ->
            let lsb =
              VarSet.fold (fun a acc ->
                  match List.find_opt (fun t ->
                      implies_atom ~poset st_cnj (Eq (LVar a, t, dummy_loc)))
                      rest_in_atoms with
                  | Some rep -> VarMap.add a (rep, dummy_loc) acc
                  | None -> acc)
                fresh_in_atoms VarMap.empty in
            if VarMap.is_empty lsb then atoms
            else
              List.filter (fun a -> not (implies_atom ~poset st1 a))
                (List.map (lsubst_atom lsb) atoms) in
      VarSet.exists (fun r ->
          let is_local_ex = can_elim r in
          let is_fresh_ex v = is_local_ex v && not (VarSet.mem v st1_vars) in
          let is_restricted v =
            is_rigid v || (is_local_ex v && VarSet.mem v rigid_linked_st1) in
          let cnj_norm = subst_st1_aliases ~is_local_ex cnj in
          let cnj_rig = subst_fresh_rigid ~is_fresh_ex ~is_restricted cnj_norm in
          let cnj_elim = VarSet.filter is_fresh_ex (fvs_formula cnj_rig) in
          let cnj_surv, cnj_proj =
            if VarSet.is_empty cnj_elim then [], cnj_rig
            else project_exists ~poset ~vars:cnj_elim cnj_rig in
          (* Tier 1: [st1] alone already witnesses [cnj_proj]. *)
          if witnessed st1 ~hidden:cnj_surv cnj_proj then false
          else
            (* Tier 2: split [cnj_proj] into atoms free of restricted variables
               ([vis_atoms]) and remaining atoms ([rem_atoms]). Fresh variables
               bound in [vis_atoms] depend only on visible kept variables and
               constants, so [rem_atoms] adds no constraint on rigid witnesses
               when [st1 ∧ vis_atoms] witnesses it over the remaining fresh
               variables. *)
            let vis_atoms, rem_atoms =
              List.partition (fun a ->
                  not (VarSet.exists is_restricted (fvs_atom a)))
                cnj_proj in
            if vis_atoms = [] then true
            else
              let base_vis = satisfiable_exn ~poset ~state:st1 vis_atoms in
              let vis_vars = fvs_formula vis_atoms in
              let fresh_rem =
                List.filter (fun v ->
                    VarSet.mem v (fvs_formula rem_atoms)
                    && not (VarSet.mem v vis_vars))
                  cnj_surv in
              not (witnessed base_vis ~hidden:fresh_rem rem_atoms))
        rigid_vars
