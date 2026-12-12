(** The open-world distributive lattice sort over {!Sort.S} (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Defs
open LatticeDefs
open Aux

let lattice_of = function
  | Terms.Alien (Terms.Lattice_term t) -> t
  | Terms.TVar v when var_sort v = Lattice_sort -> LVar v
  | _ -> assert false

let typ_of_lattice = function
  | LVar v -> Terms.TVar v
  | (Bot | Top | Const _ | Join _ | Meet _) as t ->
    Terms.Alien (Terms.Lattice_term t)

let rec subterms_of_term acc = function
  | (Bot | Top | Const _ | LVar _) as t -> t :: acc
  | (Join (a, b) | Meet (a, b)) as t ->
    subterms_of_term (subterms_of_term (t :: acc) a) b

let subterms_of_formula phi =
  let acc = ref [] in
  List.iter (fun a -> iter_terms (fun t -> acc := subterms_of_term !acc t) a) phi;
  List.sort_uniq Stdlib.compare !acc

(* Maximal exclusion upper bound for declared constant [cid]:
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
    if LatticeLogic.implies_leq poset LatticeLogic.empty_state
         (Const (poset_name_of_id poset i)) t
    then incr cnt
  done;
  !cnt

let consts_above_term poset t =
  let k = poset_const_count poset in
  let cnt = ref 0 in
  for i = 1 to k do
    if LatticeLogic.implies_leq poset LatticeLogic.empty_state
         t (Const (poset_name_of_id poset i))
    then incr cnt
  done;
  !cnt

(* Tightest upper and lower bounds of [r] in a branch state [st] (with
   projected formula [proj]) over [other_terms] and compound bounds already
   present in [proj]. *)
let branch_bounds poset st proj other_terms r =
  let tr = LVar r in
  let upper_set = ref [] in
  let lower_set = ref [] in
  List.iter (fun t ->
      if t <> Top && not (has_var_term r t)
         && LatticeLogic.implies_leq poset st tr t
      then upper_set := t :: !upper_set;
      if t <> Bot && not (has_var_term r t)
         && LatticeLogic.implies_leq poset st t tr
      then lower_set := t :: !lower_set) other_terms;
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

module Make (P : sig val poset : unit -> LatticeDefs.poset end) = struct
  let sort = Lattice_sort
  let check_premise = true
  let handles_sort s = s = Lattice_sort

  type atom = LatticeDefs.atom
  type formula = atom list
  type state = LatticeLogic.state

  let empty_state = LatticeLogic.empty_state
  let part sep = sep.Terms.cnj_lat

  let sort_formula =
    map_some (function Terms.A (Terms.Lattice_atom a) -> Some a | _ -> None)

  let of_homogeneous = List.map (function
      | Terms.Eqty (t1, t2, loc) -> Eq (lattice_of t1, lattice_of t2, loc)
      | Terms.A (Terms.Lattice_atom a) -> a
      | _ -> assert false)

  let project f =
    of_homogeneous (List.filter (fun a -> handles_sort (Terms.atom_sort a)) f)

  let formula_of_sort = List.map (fun a -> Terms.A (Terms.Lattice_atom a))
  let hvsubst_formula sb = List.map (hvsubst_atom sb)

  let poset_of st =
    Option.value (LatticeLogic.state_poset st) ~default:(P.poset ())

  let satisfiable ?charge_label:_ ?(state = empty_state) cnj =
    LatticeLogic.satisfiable (poset_of state) ~state cnj

  let satisfiable_sorted f = is_right (satisfiable f)

  let finite_equiv = Some (fun f1 f2 -> LatticeLogic.equiv_formula (P.poset ()) f1 f2)
  let make_cmp _ = None

  let implies_cnj st cnj =
    LatticeLogic.implies_cnj (poset_of st) st cnj

  (* {2 Quantifier-scoped checks (#385)} *)

  let consequences q ~permitted poset state next_atoms =
    let all_vars = fvs_formula next_atoms in
    let uni_vars = VarSet.filter q.uni_v all_vars in
    if VarSet.is_empty uni_vars then [] else
    let out = ref [] in
    VarSet.iter (fun u ->
        let to_elim = VarSet.filter (fun w -> q.cmp_v w u = Right_of) all_vars in
        let proj = LatticeLogic.project_consequences poset ~vars:to_elim next_atoms in
        List.iter (fun a ->
            if not (LatticeLogic.implies_atom poset state a) then
              let vs = fvs_atom a in
              if not (VarSet.is_empty vs) then
                out := (QuantScope.ownership q ~permitted vs, a) :: !out) proj)
      uni_vars;
    List.rev !out

  let violation a =
    Terms.Contradiction (Lattice_sort, "Lattice quantifier violation", None, atom_loc a)

  let holds ?cmp_v:_ q avs state cnj =
    if cnj = [] then state else
    let poset = P.poset () in
    let next = LatticeLogic.satisfiable_exn poset ~state cnj in
    let next_atoms = LatticeLogic.state_formula next in
    List.iter (function
        | QuantScope.Refused, a -> raise (violation a)
        | (Unchecked | Permitted), _ -> ())
      (consequences q ~permitted:avs poset state next_atoms);
    next

  let abductive_holds ?cmp_v:_ q ~bvs state cnj =
    if cnj = [] then state, [] else
    let poset = P.poset () in
    let next = LatticeLogic.satisfiable_exn poset ~state cnj in
    let next_atoms = LatticeLogic.state_formula next in
    let storeable = List.filter_map (function
        | QuantScope.Refused, a -> raise (violation a)
        | Permitted, a -> Some a
        | Unchecked, _ -> None)
        (consequences q ~permitted:bvs poset state next_atoms) in
    let more = LatticeLogic.collapse_atoms ~bvs ~q poset
        ~guard:(LatticeLogic.state_formula state) storeable in
    (* Restore an input atom's original orientation so Split distinguishes
       moved input atoms from newly derived consequences and keeps the right
       state handoff. *)
    let more = List.map (fun a ->
        Option.value ~default:a (List.find_opt (eq_atom a) cnj)) more in
    let input_moved = List.exists (fun c -> List.exists (eq_atom c) more) cnj in
    (if input_moved then state else next), more

  (* {2 Substitution separation, simplification, and pruning} *)

  let separate_subst_full q ?(avoid = VarSet.empty) ?(keep_uni = false)
      ?(no_csts = false) ?(keep = VarSet.empty) ?(bvs = VarSet.empty) ~apply cnj =
    if cnj = [] then VarMap.empty, VarMap.empty, [] else
    let poset = P.poset () in
    match LatticeLogic.satisfiable poset cnj with
    | Left _ ->
      (* Preserve inconsistent constraints for the caller's satisfiability check. *)
      VarMap.empty, VarMap.empty, cnj
    | Right st ->
      let can_elim_var v =
        not (VarSet.mem v avoid) &&
        not (VarSet.mem v keep) &&
        (keep_uni || not (q.uni_v v)) in
      let can_orient_term v rep =
        can_elim_var v &&
        not (has_var_term v rep) &&
        let rvs = fvs_term rep in
        (if VarSet.is_empty rvs then not no_csts else true) &&
        VarSet.for_all (fun w ->
            v <> w &&
            q.cmp_v v w <> Left_of &&
            (not (q.uni_v v) || q.uni_v w)) rvs in
      let rep_rank v =
        (if can_elim_var v then 1 else 0),
        (if q.uni_v v then 0 else 1),
        (if VarSet.mem v bvs then 0 else 1) in
      let better_var v1 v2 =
        let c = compare (rep_rank v1) (rep_rank v2) in
        if c <> 0 then c < 0
        else match q.cmp_v v1 v2 with
          | Left_of -> true
          | Right_of -> false
          | Same_params | Same_quant -> compare v1 v2 < 0 in
      let all_vars = VarSet.elements (fvs_formula cnj) in
      let const_terms =
        Bot :: Top :: List.map (fun s -> Const s) (poset_elements poset) in
      let find_eq_const v =
        List.find_opt (fun c ->
            LatticeLogic.implies_atom poset st (Eq (LVar v, c, dummy_loc)))
          const_terms in
      let sb = ref VarMap.empty in
      let lsb = ref VarMap.empty in
      let kept_eqs = ref [] in
      let add_binding v rep lc =
        let lsb_loc = VarMap.map (fun t -> t, dummy_loc) !lsb in
        let rep = normalize_term ~poset (lsubst_term lsb_loc rep) in
        if can_orient_term v rep then (
          let one = VarMap.singleton v (rep, lc) in
          lsb := VarMap.map (fun t -> normalize_term ~poset (lsubst_term one t)) !lsb;
          sb := VarMap.map (fun (ty, l) ->
              typ_of_lattice (normalize_term ~poset (lsubst_term one (lattice_of ty))), l) !sb;
          lsb := VarMap.add v rep !lsb;
          sb := VarMap.add v (typ_of_lattice rep, lc) !sb;
          true)
        else false in
      (* Step 1: equivalence classes of variables and atomic constants. *)
      let rec partition visited acc = function
        | [] -> List.rev acc
        | v :: rest ->
          if VarSet.mem v visited then partition visited acc rest
          else
            let peers = v :: List.filter (fun w ->
                not (VarSet.mem w visited) && v <> w &&
                LatticeLogic.implies_atom poset st (Eq (LVar v, LVar w, dummy_loc))) rest in
            let visited = List.fold_left (fun s x -> VarSet.add x s) visited peers in
            partition visited (peers :: acc) rest in
      let classes = partition VarSet.empty [] all_vars in
      let loc_of_eq t1 t2 =
        match List.find_opt (function
            | Eq (a, b, _) | Leq (a, b, _) ->
              (a = t1 && b = t2) || (a = t2 && b = t1)) cnj with
        | Some a -> atom_loc a
        | None -> LatticeLogic.formula_loc cnj in
      List.iter (fun vars ->
          let eq_const = find_eq_const (List.hd vars) in
          let best_var =
            List.fold_left (fun acc v -> if better_var v acc then v else acc)
              (List.hd vars) (List.tl vars) in
          let rep = match eq_const with
            | Some c when not no_csts -> c
            | _ -> LVar best_var in
          List.iter (fun v ->
              let tv = LVar v in
              if tv <> rep then
                let lc = loc_of_eq tv rep in
                if not (add_binding v rep lc) then
                  kept_eqs := Eq (tv, rep, lc) :: !kept_eqs) vars;
          (match eq_const with
           | Some c when no_csts ->
             let lc = loc_of_eq (LVar best_var) c in
             kept_eqs := Eq (LVar best_var, c, lc) :: !kept_eqs
           | _ -> ())) classes;
      (* Step 2: compound equalities [v = t] where [t] is a join/meet term. *)
      let compound_defs = List.filter_map (function
          | Eq (LVar v, ((Join _ | Meet _) as t), lc)
          | Eq (((Join _ | Meet _) as t), LVar v, lc) -> Some (v, t, lc)
          | Leq (LVar v, ((Join _ | Meet _) as t), lc)
            when LatticeLogic.implies_atom poset st (Leq (t, LVar v, lc)) -> Some (v, t, lc)
          | Leq (((Join _ | Meet _) as t), LVar v, lc)
            when LatticeLogic.implies_atom poset st (Leq (LVar v, t, lc)) -> Some (v, t, lc)
          | _ -> None) cnj in
      List.iter (fun (v, t, lc) ->
          if not (VarMap.mem v !lsb) then
            ignore (add_binding v t lc)) compound_defs;
      let lsb_loc = VarMap.map (fun t -> t, dummy_loc) !lsb in
      let subst_norm a =
        match lsubst_atom lsb_loc a with
        | Eq (s, t, lc) -> Eq (normalize_term ~poset s, normalize_term ~poset t, lc)
        | Leq (s, t, lc) -> Leq (normalize_term ~poset s, normalize_term ~poset t, lc) in
      let residual =
        if apply then
          let applied = List.map subst_norm cnj in
          let non_taut = List.filter (fun a -> not (taut_atom ~poset a)) applied in
          LatticeLogic.dedup_formula (non_taut @ List.rev !kept_eqs)
        else
          (* Only drop an equality when the extracted substitution itself makes
             it tautological; testing against [st] would circularly drop
             unencoded compound equalities such as [f = g ⊔ h] when [f := e]. *)
          let is_eliminated_eq = function
            | Eq _ as a -> taut_atom ~poset (subst_norm a)
            | Leq _ -> false in
          let kept = List.filter (fun a ->
              not (taut_atom ~poset a) && not (is_eliminated_eq a)) cnj in
          let sb_eqs = VarMap.fold (fun v rep acc ->
              Eq (LVar v, rep, dummy_loc) :: acc) !lsb [] in
          let kept_st = match LatticeLogic.satisfiable poset (sb_eqs @ kept) with
            | Right s -> Some s | Left _ -> None in
          let extra = List.filter (fun eq ->
              match kept_st with
              | Some s -> not (LatticeLogic.implies_atom poset s eq)
              | None -> true) (List.rev !kept_eqs) in
          LatticeLogic.dedup_formula (kept @ extra) in
      !sb, !lsb, residual

  let separate_subst q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply f =
    let sb, _, rem = separate_subst_full q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply f in
    sb, rem

  let solved_form q ~keep ~bvs f =
    let poset = P.poset () in
    let sb, lsb, rem = separate_subst_full q ~no_csts:true ~keep ~bvs ~apply:false f in
    let lsb = VarMap.map (fun t -> t, dummy_loc) lsb in
    let rem = List.map (lsubst_atom lsb) rem in
    sb, List.filter (fun a -> not (taut_atom ~poset a)) rem

  let prune_redundant _q ?localvs ?guard ~initstep:_ cnj =
    if cnj = [] then [] else
    let poset = P.poset () in
    let guard_st = match guard with
      | None | Some [] -> empty_state
      | Some g ->
        match LatticeLogic.satisfiable poset g with
        | Right st -> st
        | Left _ -> empty_state in
    let cnj = List.filter (fun a -> not (taut_atom ~poset a))
        (LatticeLogic.dedup_formula cnj) in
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
        let implied = match LatticeLogic.satisfiable poset ~state:guard_st others with
          | Right st -> LatticeLogic.implies_atom poset st a
          | Left _ -> false in
        if implied then loop kept rest
        else loop (a :: kept) rest in
    loop [] cnj

  let simplify q ?keepvs ?localvs ?guard elimvs cnj =
    if cnj = [] then [], [] else
    let poset = P.poset () in
    let to_elim = match keepvs with
      | None -> elimvs
      | Some ks -> VarSet.diff elimvs ks in
    let surviving, projected = LatticeLogic.project_exists poset ~vars:to_elim cnj in
    let collapsed = LatticeLogic.collapse_atoms ~q poset ?guard projected in
    let atoms = match localvs with
      | None -> collapsed
      | Some lvs ->
        let keep_set = VarSet.union lvs (vars_of_list surviving) in
        List.filter (fun a ->
            let avs = fvs_atom a in
            VarSet.is_empty avs || not (VarSet.is_empty (VarSet.inter keep_set avs)))
          collapsed in
    let atoms = prune_redundant q ?guard ~initstep:false atoms in
    let fvs = fvs_formula atoms in
    let surviving = List.filter (fun v -> VarSet.mem v fvs) surviving in
    surviving, atoms

  (* {2 Abduction and negation elimination} *)

  let scope_ok_atom q ~bvs ~upward_of u v =
    QuantScope.vars_ok q ~bvs ~upward_of (VarSet.union (fvs_term u) (fvs_term v))

  let negation_elim q ~bvs ~upward_of ~verif_cns neg_guards =
    let poset = P.poset () in
    let sat ?state f = is_right (LatticeLogic.satisfiable poset ?state f) in
    let live_guards = List.filter (fun (g, _) -> g <> [] && sat g) neg_guards in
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
      sat [a] && List.for_all (fun st -> sat ~state:st [a]) verif_cns in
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
          if List.exists (fun a -> LatticeLogic.equiv_formula poset [a] [c]) acc
          then dedup acc rest
          else dedup (c :: acc) rest in
      dedup [] (List.rev !candidates) in
    (* Lower rank = weaker / more general. *)
    let cand_rank = function
      | Leq (LVar _, LVar _, _) -> 0, 0
      | Leq (LVar _, t, _) when VarSet.is_empty (fvs_term t) ->
        let below = consts_below_term poset t in
        (if t = Bot then 2 else 1), -below
      | Leq (t, LVar _, _) when VarSet.is_empty (fvs_term t) ->
        let above = consts_above_term poset t in
        (if t = Top then 2 else 1), -above
      | _ -> 3, 0 in
    let rec greedy acc remaining =
      if remaining = [] then List.rev acc else
      let still_valid c =
        sat (c :: acc) &&
        List.for_all (fun st -> sat ~state:st (c :: acc)) verif_cns in
      let scored = List.filter_map (fun c ->
          if not (still_valid c) then None else
          let excluded, left = List.partition (fun (g, _) ->
              not (sat (c :: acc @ g))) remaining in
          let n_ex = List.length excluded in
          if n_ex = 0 then None else Some (n_ex, cand_rank c, c, left)) candidates in
      match scored with
      | first :: rest ->
        let _, _, c, left = List.fold_left
            (fun ((n1, r1, _, _) as b1) ((n2, r2, _, _) as b2) ->
               if n2 > n1 || (n2 = n1 && compare r2 r1 < 0) then b2 else b1)
            first rest in
        greedy (c :: acc) left
      | [] ->
        (* No single candidate excludes any remaining guard. Search for a
           minimal valid conjunction of candidates that jointly contradicts
           a remaining guard (e.g. [A ≤ e ∧ A ≤ f] excluding [e ⊓ f = ⊥]). *)
        let cur_base_st = match LatticeLogic.satisfiable poset acc with
          | Right st -> st | Left _ -> empty_state in
        let cur_verif = List.filter_map (fun st ->
            match LatticeLogic.satisfiable poset ~state:st acc with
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
                still_valid c && not (LatticeLogic.implies_atom poset cur_base_st c))
                candidates in
            let scoped =
              if VarSet.is_empty g_vars then valid
              else List.filter (fun c ->
                  let cvs = fvs_atom c in
                  VarSet.is_empty cvs || not (VarSet.is_empty (VarSet.inter cvs g_vars)))
                  valid in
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
                if not (sat (chosen @ acc @ g)) then Some (List.rev chosen)
                else None
              else if idx >= n || n - idx < rem_d then None
              else
                let rec loop j =
                  if j > n - rem_d then None
                  else
                    let c = rel_cands.(j) in
                    if LatticeLogic.implies_atom poset cur_st c then loop (j + 1)
                    else
                      match LatticeLogic.satisfiable poset ~state:cur_st [c] with
                      | Left _ -> loop (j + 1)
                      | Right next_st ->
                        let next_chosen = c :: chosen in
                        if List.exists (LatticeLogic.equiv_formula poset next_chosen) !visited
                        then loop (j + 1)
                        else
                          let rec check_v acc_v = function
                            | [] -> Some (List.rev acc_v)
                            | vst :: rest ->
                              match LatticeLogic.satisfiable poset ~state:vst [c] with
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
              let left = List.filter (fun (g', _) -> sat (acc' @ g')) remaining in
              greedy acc' left in
        try_guards remaining in
    let raw = greedy [] live_guards in
    let excluded_guards = List.filter (fun (g, _) -> not (sat (raw @ g))) live_guards in
    let rec trim kept = function
      | [] -> List.rev kept
      | a :: rest ->
        let others = List.rev_append kept rest in
        if List.for_all (fun (g, _) -> not (sat (others @ g))) excluded_guards
        then trim kept rest
        else trim (a :: kept) rest in
    LatticeLogic.collapse_atoms ~bvs ~q poset (trim [] raw)

  let implies_discard poset ans discard =
    discard <> [] &&
    match LatticeLogic.satisfiable poset ans with
    | Left _ -> true
    | Right st ->
      List.exists (fun d -> d <> [] && LatticeLogic.implies_cnj poset st d) discard

  let validate_candidate q ~bvs ?discard ?verif_cns ?validation ans =
    let poset = P.poset () in
    FiniteAbd.validate
      ~implies_discard:(implies_discard poset)
      ~satisfiable:(fun ?state f -> LatticeLogic.satisfiable poset ?state f)
      ~fvs:fvs_formula
      ~refuses_foreign:(fun st_ans ->
          List.exists (fun (own, _) -> own = QuantScope.Refused)
            (consequences q ~permitted:bvs poset empty_state
               (LatticeLogic.state_formula st_ans)))
      q ~bvs ?discard ?verif_cns ?validation ans

  (* Whether [(a, b)] is a pure lower or upper bound on a local existential [f]
     whose pure join or meet witness stays in scope of every variable it
     depends on (#541). *)
  let witnessable_local_existential q ~bvs ~upward_of poset prem_st concl a b =
    let is_local_ex f = not (q.uni_v f) && not (VarSet.mem f bvs) in
    let dep_in_scope f w =
      if q.uni_v w then q.cmp_v w f = Left_of && upward_of w f
      else if VarSet.mem w bvs then q.cmp_v w f = Left_of
      else q.cmp_v w f <> Right_of in
    let term_in_scope f t = VarSet.for_all (dep_in_scope f) (fvs_term t) in
    let all_edges = lazy (
      LatticeLogic.decompose_formula poset
        (LatticeLogic.state_formula prem_st @ concl)) in
    let check_lower f =
      is_local_ex f && not (has_var_term f a) && term_in_scope f a &&
      let _, lowers, _ =
        LatticeLogic.split_edges_on_var poset f (Lazy.force all_edges) in
      List.for_all (fun (lhs, rhs, _) -> rhs = Bot && term_in_scope f lhs) lowers in
    let check_upper f =
      is_local_ex f && not (has_var_term f b) && term_in_scope f b &&
      let _, _, uppers =
        LatticeLogic.split_edges_on_var poset f (Lazy.force all_edges) in
      List.for_all (fun (lhs, rhs, _) -> lhs = Top && term_in_scope f rhs) uppers in
    (match b with LVar f -> check_lower f | _ -> false)
    || (match a with LVar f -> check_upper f | _ -> false)

  let candidates_for_goal q ~bvs ~upward_of ~nonparam_vars poset prem_st prem concl (a, b, lc) =
    let a = normalize_term ~poset a and b = normalize_term ~poset b in
    let is_ext = function Bot | Top -> true | _ -> false in
    (* Cache [implies_leq] across candidate generation and promotion so
       reverse-entailment checks are not solved twice on compound premises. *)
    let implies_cache = Hashtbl.create 32 in
    let implies_leq x y =
      match Hashtbl.find_opt implies_cache (x, y) with
      | Some res -> res
      | None ->
        let res = LatticeLogic.implies_leq poset prem_st x y in
        Hashtbl.add implies_cache (x, y) res;
        res in
    let k = poset_const_count poset in
    let const_terms =
      Bot :: Top :: List.init k (fun i -> Const (poset_name_of_id poset (i + 1))) in
    let bvs_terms = List.map (fun v -> LVar v)
        (VarSet.elements (VarSet.filter (fun v -> var_sort v = Lattice_sort) bvs)) in
    let branch_terms = subterms_of_formula (prem @ concl) in
    let pairs =
      OrderClosure.rank_goal_candidates
        ~normalize:(normalize_term ~poset)
        ~term_size ~bvs ~nonparam_vars ~fvs:fvs_term
        ~is_ext
        ~consts_above:(consts_above_term poset)
        ~consts_below:(consts_below_term poset)
        ~exact_weak_bonus:(k + 2)
        ~implies_leq
        ~scope_ok:(scope_ok_atom q ~bvs ~upward_of)
        ~is_taut:(fun u v -> taut_atom ~poset (Leq (u, v, lc)))
        ~pool:(branch_terms @ bvs_terms @ const_terms)
        (a, b) in
    let pairs =
      if witnessable_local_existential q ~bvs ~upward_of poset prem_st concl a b then
        let is_exact_no_ext (u, v) =
          (not (is_ext u) || u = a) &&
          (not (is_ext v) || v = b) &&
          implies_leq u a && implies_leq b v in
        let exact_pairs, fallback_pairs = List.partition is_exact_no_ext pairs in
        exact_pairs @ fallback_pairs
      else pairs in
    List.map (fun (u, v) -> Leq (u, v, lc)) pairs

  let abd_simple q ~bvs ~upward_of ~nonparam_vars ~verif_cns ~discard
      ~validation acc (prem, concl) =
    let poset = P.poset () in
    let eq_concl, leq_concl = List.partition (function Eq _ -> true | Leq _ -> false) concl in
    let goals = LatticeLogic.decompose_formula poset (eq_concl @ leq_concl) in
    let local_visited = ref [] in
    let rec solve ans val_st =
      if List.exists (LatticeLogic.equiv_formula poset ans) !local_visited then None
      else (
        local_visited := ans :: !local_visited;
        match LatticeLogic.satisfiable poset (ans @ prem) with
        | Left _ -> None
        | Right prem_st ->
          match List.find_opt (fun (a, b, _) ->
              not (LatticeLogic.implies_leq poset prem_st a b)) goals with
          | None -> Some (ans, val_st)
          | Some goal ->
            let cands =
              candidates_for_goal q ~bvs ~upward_of ~nonparam_vars
                poset prem_st prem concl goal in
            let rec try_cands = function
              | [] -> None
              | c :: rest ->
                let ans' = c :: ans in
                match validate_candidate q ~bvs ~discard ~verif_cns ~validation:val_st ans' with
                | None -> try_cands rest
                | Some val_st' ->
                  match solve ans' val_st' with
                  | Some _ as ok -> ok
                  | None -> try_cands rest in
            try_cands cands) in
    match solve acc validation with
    | Some (ans, states) -> JointAbd.Solved (ans, states)
    | None -> JointAbd.Unsolved

  let abduct ~(settings : Settings.t) q ~bvs ~upward_of ~nonparam_vars
      ~discard ~verif_cns brs =
    let poset = P.poset () in
    (* Finite answer space + semantic discard exclusion terminate without a
       fail cap, and [abd_simple] never returns [Out_of_budget], so [note]
       has no timeout or fail flag to record. *)
    FiniteAbd.joint ~sort:Lattice_sort ~name:"lattice"
      ~limit:max_int ~observe:settings.on_joint_stop ~note:ignore
      ~satisfiable:(fun ?state f -> LatticeLogic.satisfiable poset ?state f)
      ~fvs:fvs_formula ~formula_of_sort
      ~implies_discard:(implies_discard poset)
      ~branch_implies:(fun atoms prem concl ->
          match LatticeLogic.satisfiable poset (atoms @ prem) with
          | Left _ -> false
          | Right st -> LatticeLogic.implies_cnj poset st concl)
      ~collapse:(LatticeLogic.collapse_atoms ~bvs ~q poset)
      ~attempt:(fun ~discard ~validation acc br ->
          abd_simple q ~bvs ~upward_of ~nonparam_vars
            ~verif_cns ~discard ~validation acc br)
      ~discard ~verif_cns brs

  let abd ~settings q (call : Sort.abd_call) ~discard ~negatives brs =
    match
      FiniteAbd.abd ~satisfiable:(fun f -> satisfiable f) ~subformula
        ~negation_elim:(fun ~verif_cns negs ->
            negation_elim q ~bvs:call.bvs ~upward_of:call.upward_of ~verif_cns negs)
        ~abduct:(abduct ~settings q ~bvs:call.bvs ~upward_of:call.upward_of
                   ~nonparam_vars:call.nonparam_vars ~discard)
        ~dissociate:call.dissociate ~negatives brs
    with
    | ans -> Ok (ans, empty_solver_flags)
    | exception ((Terms.NoAnswer _ | Terms.Contradiction _ | Terms.Suspect _) as exn) ->
      Error (exn, empty_solver_flags)

  (* {2 Generalization and widening} *)

  let disjelim q ?previous:_ ~target_vs ~preserve ~bvs:_ ~param_bvs:_ ~guess:_
      ~initstep:_ brs =
    let poset = P.poset () in
    let per_branch = List.mapi (fun idx (prem, br) ->
        let combined = prem @ br in
        match LatticeLogic.satisfiable poset combined with
        | Left _ -> idx, None
        | Right st ->
          let all_vs = fvs_formula combined in
          let to_elim = VarSet.diff all_vs preserve in
          let proj = LatticeLogic.project_consequences poset ~vars:to_elim combined in
          let lc = LatticeLogic.formula_loc combined in
          idx, Some (st, proj, lc)) brs in
    let regions = List.filter_map (fun (idx, r) ->
        Option.map (fun (_, proj, _) -> idx, proj) r) per_branch in
    let live_branches = List.filter_map snd per_branch in
    let keep_lat = VarSet.filter (fun v -> var_sort v = Lattice_sort) preserve in
    if live_branches = [] || VarSet.is_empty keep_lat then Ok ([], [], [], regions) else
    let target_lat = VarSet.filter (fun v -> var_sort v = Lattice_sort) target_vs in
    let k = poset_const_count poset in
    let const_terms =
      Bot :: Top :: List.init k (fun i -> Const (poset_name_of_id poset (i + 1))) in
    let var_terms = List.map (fun v -> LVar v) (VarSet.elements keep_lat) in
    let all_terms = var_terms @ const_terms in
    let common_loc =
      List.fold_left (fun acc (_, _, lc) -> loc_union acc lc) dummy_loc live_branches in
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
            if u <> v && mentions_target u v
               && not (taut_atom ~poset (Leq (u, v, dummy_loc)))
               && List.for_all (fun (st, _, _) ->
                   LatticeLogic.implies_leq poset st u v) live_branches
            then
              summary := Leq (u, v, common_loc) :: !summary) all_terms) all_terms;
    (* Validate every summary atom against every live branch. *)
    let validated = List.filter (fun a ->
        List.for_all (fun (st, _, _) -> LatticeLogic.implies_atom poset st a) live_branches)
        (List.rev !summary) in
    let common_ans = LatticeLogic.collapse_atoms ~q poset validated in
    Ok ([], [], common_ans, regions)

  let converge q ?recover_caps:_ ?localvs ?guard ?suppliers:_ ~initstep old_cnj new_cnj =
    if old_cnj = [] then [] else
    let poset = P.poset () in
    let guard_atoms = Option.value ~default:[] guard in
    match LatticeLogic.satisfiable poset (guard_atoms @ old_cnj),
          LatticeLogic.satisfiable poset (guard_atoms @ new_cnj) with
    | Left _, _ | _, Left _ ->
      prune_redundant q ?localvs ?guard ~initstep new_cnj
    | Right old_st, Right new_st ->
      if LatticeLogic.implies_cnj poset new_st old_cnj then old_cnj else
      let common_loc =
        loc_union (LatticeLogic.formula_loc old_cnj) (LatticeLogic.formula_loc new_cnj) in
      let retained_old = List.filter (LatticeLogic.implies_atom poset new_st) old_cnj in
      let retained_new = List.filter (LatticeLogic.implies_atom poset old_st) new_cnj in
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
          LatticeLogic.implies_atom poset old_st a
          && LatticeLogic.implies_atom poset new_st a) !joined in
      let res =
        prune_redundant q ?localvs ?guard ~initstep
          (LatticeLogic.collapse_atoms ~q poset ?guard valid) in
      if LatticeLogic.equiv_formula poset ~guard:guard_atoms old_cnj res then old_cnj
      else res
end
