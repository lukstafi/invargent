(** Closed-world order sort operations for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

open Defs
open OrderDefs
open Aux

let abd_timeout_count = ref 1000
let abd_fail_timeout_count = ref 10
let abd_fail_flag = Defs.order_abd_fail_flag
let abd_timeout_flag = Defs.order_abd_timeout_flag

let order_of = function
  | Terms.Alien (Terms.Order_term t) -> t
  | Terms.TVar v when var_sort v = Order_sort -> OVar v
  | _ -> assert false

let typ_of_order = function
  | OVar v -> Terms.TVar v
  | (Bot | Top | Const _) as c -> Terms.Alien (Terms.Order_term c)

let sort_formula = List.map
    Terms.(function
        | Eqty (t1, t2, loc) ->
          Eq (order_of t1, order_of t2, loc)
        | A (Order_atom a) -> a
        | _ -> assert false)

let formula_of_sort = List.map Terms.(fun a -> A (Order_atom a))

let sort_of_assoc = List.map
    (fun (v, (t, lc)) -> Eq (OVar v, order_of t, lc))

let sort_of_subst sb = sort_of_assoc (varmap_to_assoc sb)

module Cl = OrderClosure.Make (struct
    type t = OrderDefs.term
    type poset = OrderDefs.poset

    let compare = Stdlib.compare
    let bot = Bot
    let top = Top
    let is_const = poset_term_const_id
    let const_leq = poset_leq_id
    let const_of_id = poset_term_of_id
    let const_count = poset_size
    let describe t = Format.asprintf "%a" pr_term t
  end)

type state =
  | Empty
  | Closed of Cl.state

let empty_state = Empty

let edges_of_formula cnj =
  List.concat_map (function
      | Leq (t1, t2, lc) -> [(t1, t2, lc)]
      | Eq (t1, t2, lc) -> [(t1, t2, lc); (t2, t1, lc)]) cnj

let atoms_of_eqs_leqs eqs leqs =
  List.map (fun (u, v, lc) -> Eq (u, v, lc)) eqs
  @ List.map (fun (u, v, lc) -> Leq (u, v, lc)) leqs

let formula_loc_ord cnj =
  List.fold_left loc_union dummy_loc (List.map atom_loc cnj)

let dedup_formula atoms =
  let rec go acc = function
    | [] -> List.rev acc
    | a :: rest ->
      if List.exists (eq_atom a) acc then go acc rest
      else go (a :: acc) rest in
  go [] atoms

(* {2 Exact finite-domain satisfiability search} *)

(* Count true entries in a domain bitvector. *)
let dom_count d =
  let c = ref 0 in
  for i = 0 to Array.length d - 1 do
    if d.(i) then incr c
  done;
  !c

(* Total finite-domain search over 0 .. n-1 (0 = Bot, n-1 = Top) using
   equivalence-class quotienting, AC-3 propagation, and MRV branching. *)
let search_finite_model poset cl =
  let classes = Cl.equiv_classes cl in
  let var_classes = List.filter (List.exists (function OVar _ -> true | _ -> false)) classes in
  let m = List.length var_classes in
  if m = 0 then true else
  let n = poset_size poset in
  let reps = Array.of_list (List.map List.hd var_classes) in
  let doms = Array.init m (fun i ->
      let rep = reps.(i) in
      Array.init n (fun e ->
          let ok = ref true in
          for c = 0 to n - 1 do
            if !ok then (
              let tc = poset_term_of_id poset c in
              if Cl.implies_leq cl tc rep && not (poset_leq_id poset c e) then ok := false;
              if !ok && Cl.implies_leq cl rep tc && not (poset_leq_id poset e c) then ok := false)
          done;
          !ok)) in
  let empty_init = ref false in
  for i = 0 to m - 1 do
    if dom_count doms.(i) = 0 then empty_init := true
  done;
  if !empty_init then false else
  let out = Array.make m [] in
  let inn = Array.make m [] in
  let all_edges = ref [] in
  for i = 0 to m - 1 do
    for j = 0 to m - 1 do
      if i <> j && Cl.implies_leq cl reps.(i) reps.(j) then (
        out.(i) <- j :: out.(i);
        inn.(j) <- i :: inn.(j);
        all_edges := (i, j) :: !all_edges)
    done
  done;
  let propagate doms =
    let q = Queue.create () in
    List.iter (fun e -> Queue.push e q) !all_edges;
    let ok = ref true in
    while !ok && not (Queue.is_empty q) do
      let i, j = Queue.pop q in
      let di = doms.(i) and dj = doms.(j) in
      let shrunk_i = ref false in
      let count_i = ref 0 in
      for a = 0 to n - 1 do
        if di.(a) then (
          let sup = ref false in
          for b = 0 to n - 1 do
            if not !sup && dj.(b) && poset_leq_id poset a b then sup := true
          done;
          if not !sup then (di.(a) <- false; shrunk_i := true)
          else incr count_i)
      done;
      if !count_i = 0 then ok := false
      else (
        if !shrunk_i then (
          List.iter (fun k -> Queue.push (k, i) q) inn.(i);
          List.iter (fun k -> Queue.push (i, k) q) out.(i));
        let shrunk_j = ref false in
        let count_j = ref 0 in
        for b = 0 to n - 1 do
          if dj.(b) then (
            let sup = ref false in
            for a = 0 to n - 1 do
              if not !sup && di.(a) && poset_leq_id poset a b then sup := true
            done;
            if not !sup then (dj.(b) <- false; shrunk_j := true)
            else incr count_j)
        done;
        if !count_j = 0 then ok := false
        else if !shrunk_j then (
          List.iter (fun k -> Queue.push (k, j) q) inn.(j);
          List.iter (fun k -> Queue.push (j, k) q) out.(j)))
    done;
    !ok in
  let rec solve doms =
    if not (propagate doms) then false else
    let best = ref (-1) and best_sz = ref (n + 1) in
    for i = 0 to m - 1 do
      let sz = dom_count doms.(i) in
      if sz > 1 && sz < !best_sz then (best := i; best_sz := sz)
    done;
    if !best = -1 then true else
    let idx = !best in
    let found = ref false in
    for e = 0 to n - 1 do
      if not !found && doms.(idx).(e) then (
        let doms' = Array.map Array.copy doms in
        let single = Array.make n false in
        single.(e) <- true;
        doms'.(idx) <- single;
        if solve doms' then found := true)
    done;
    !found in
  solve doms

let model_exists ?(force_search = false) poset cl =
  if not force_search && poset_is_lattice poset then true
  else search_finite_model poset cl

let has_finite_model ?(force_search = false) poset cnj =
  match Cl.close poset (edges_of_formula cnj) with
  | Error _ -> false
  | Ok cl -> model_exists ~force_search poset cl

(* {2 Satisfiability and implication} *)

let satisfiable ?poset ?(search = true) ?(state = Empty) cnj =
  let poset = match poset, state with
    | Some p, _ -> p
    | None, Closed cl -> Cl.poset cl
    | None, Empty -> current_order () in
  if state = Empty && cnj = [] then Right Empty else
  let base = match state with Empty -> None | Closed cl -> Some cl in
  match Cl.close ?state:base poset (edges_of_formula cnj) with
  | Error (msg, loc) ->
    Left (Terms.Contradiction (Order_sort, msg, None, loc))
  | Ok cl ->
    if search && not (model_exists poset cl) then
      Left (Terms.Contradiction
              (Order_sort, "No declared order element satisfies constraints",
               None, formula_loc_ord cnj))
    else Right (Closed cl)

let satisfiable_exn ?poset ?search ?state cnj =
  match satisfiable ?poset ?search ?state cnj with
  | Right st -> st
  | Left e -> raise e

let implies_atom ?poset st a =
  let poset = match poset, st with
    | Some p, _ -> p
    | None, Closed cl -> Cl.poset cl
    | None, Empty -> current_order () in
  match st with
  | Empty -> taut_atom ~poset a
  | Closed cl ->
    match a with
    | Leq (t1, t2, _) -> Cl.implies_leq cl t1 t2
    | Eq (t1, t2, _) -> Cl.implies_eq cl t1 t2

let implies_cnj ?poset st cnj =
  List.for_all (implies_atom ?poset st) cnj

let state_formula = function
  | Empty -> []
  | Closed cl ->
    List.map (fun (u, v, lc) -> Leq (u, v, lc)) (Cl.edges cl)

let state_vars = function
  | Empty -> VarSet.empty
  | Closed cl ->
    List.fold_left (fun acc -> function
        | OVar v -> VarSet.add v acc
        | Bot | Top | Const _ -> acc)
      VarSet.empty (Cl.nodes cl)

(* {2 Quantifier-scoped checks for [Invariants.split]} *)

(* Predicate ownership can split a prenex block. Any order variable in
   Split's [avs] is fresh, so [holds] rejects either tied universal when a
   mixed consequence returns to the residual. The #349 ports in
   [Invargent_search.OrderSort] and [Invargent_search.LatticeSort] check
   every tied rightmost universal via [QuantScope.ownership]. *)
let rightmost_var q vs =
  let elems = VarSet.elements vs in
  maximum ~leq:(fun v1 v2 -> q.cmp_v v1 v2 <> Right_of) elems

let all_implied_leqs cl =
  let poset = Cl.poset cl in
  let nodes = Cl.nodes cl in
  let out = ref [] in
  List.iter (fun u ->
      List.iter (fun v ->
          if u <> v && Cl.implies_leq cl u v then
            let a = Leq (u, v, Cl.edge_loc cl u v) in
            if not (taut_atom ~poset a) then out := a :: !out)
        nodes) nodes;
  List.rev !out

let collapse_storeable poset state atoms =
  if atoms = [] then [] else
  let eq_table = Hashtbl.create 16 in
  List.iter (function
      | Leq (u, v, lc) -> Hashtbl.replace eq_table (u, v) lc
      | _ -> ()) atoms;
  let seen_eq = Hashtbl.create 16 in
  let combined = List.filter_map (function
      | Leq (u, v, lc) as a ->
        if Hashtbl.mem eq_table (v, u) then
          let key = if Stdlib.compare u v <= 0 then (u, v) else (v, u) in
          if Hashtbl.mem seen_eq key then None
          else (
            Hashtbl.replace seen_eq key ();
            let lc' = loc_union lc (Hashtbl.find eq_table (v, u)) in
            Some (Eq (fst key, snd key, lc')))
        else Some a
      | a -> Some a) atoms in
  let base_cl = match state with Empty -> Cl.empty poset | Closed cl -> cl in
  let rec prune kept = function
    | [] -> List.rev kept
    | a :: rest ->
      let others = List.rev_append kept rest in
      let implied = match Cl.close ~state:base_cl poset (edges_of_formula others) with
        | Ok st -> implies_atom ~poset (Closed st) a
        | Error _ -> false in
      if implied then prune kept rest
      else prune (a :: kept) rest in
  prune [] (dedup_formula combined)

let quantifier_consequences q state cl =
  let poset = Cl.poset cl in
  List.filter_map (fun a ->
      if implies_atom ~poset state a then None
      else
        let vs = fvs_atom a in
        if VarSet.is_empty vs then None
        else
          let v = rightmost_var q vs in
          if q.uni_v v then Some (v, a) else None)
    (all_implied_leqs cl)

let holds q avs state cnj =
  if cnj = [] then state else
  let next = satisfiable_exn ~state cnj in
  match next with
  | Empty -> Empty
  | Closed cl ->
    List.iter (fun (v, a) ->
        if not (VarSet.mem v avs) then
          raise (Terms.Contradiction
                   (Order_sort, "Order quantifier violation", None, atom_loc a)))
      (quantifier_consequences q state cl);
    next

let abductive_holds q ~bvs state cnj =
  if cnj = [] then state, [] else
  let poset = current_order () in
  let next = satisfiable_exn ~state cnj in
  match next with
  | Empty -> Empty, []
  | Closed cl ->
    let storeable = ref [] in
    List.iter (fun (v, a) ->
        if VarSet.mem v bvs then storeable := a :: !storeable
        else
          raise (Terms.Contradiction
                   (Order_sort, "Order quantifier violation", None, atom_loc a)))
      (quantifier_consequences q state cl);
    let more = collapse_storeable poset state (List.rev !storeable) in
    (* Keep exact input orientation when an input atom is itself storeable,
       so [Invariants.abductive_holds] recognizes it in [old_ord]. *)
    let more = List.map (fun a ->
        match List.find_opt (eq_atom a) cnj with
        | Some orig -> orig
        | None -> a) more in
    let input_moved = List.exists (fun c -> List.exists (eq_atom c) more) cnj in
    (if input_moved then state else next), more

(* {2 Projection, simplification, and substitution separation} *)

let separate_subst q ?(avoid = VarSet.empty) ?(keep_uni = false)
    ?(no_csts = false) ?(keep = VarSet.empty) ?(bvs = VarSet.empty) ~apply cnj =
  if cnj = [] then VarMap.empty, VarMap.empty, [] else
  let poset = current_order () in
  match Cl.close poset (edges_of_formula cnj) with
  | Error _ ->
    (* Preserve inconsistent constraints for the caller's satisfiability check. *)
    VarMap.empty, VarMap.empty, cnj
  | Ok cl ->
    let can_elim_var v =
      not (VarSet.mem v avoid) &&
      not (VarSet.mem v keep) &&
      (keep_uni || not (q.uni_v v)) in
    let can_orient v rep =
      can_elim_var v &&
      match rep with
      | Bot | Top | Const _ -> not no_csts
      | OVar w ->
        v <> w &&
        q.cmp_v v w <> Left_of &&
        (not (q.uni_v v) || q.uni_v w) in
    (* Prefer non-eliminable vars, then universals, then [bvs], then leftmost. *)
    let rep_rank v =
      let r0 = if can_elim_var v then 1 else 0 in
      let r1 = if q.uni_v v then 0 else 1 in
      let r2 = if VarSet.mem v bvs then 0 else 1 in
      r0, r1, r2 in
    let better_var v1 v2 =
      let c = compare (rep_rank v1) (rep_rank v2) in
      if c <> 0 then c < 0
      else match q.cmp_v v1 v2 with
        | Left_of -> true
        | Right_of -> false
        | Same_params | Same_quant -> compare v1 v2 < 0 in
    let n_consts = poset_size poset in
    let find_eq_const t =
      let rec go id =
        if id >= n_consts then None
        else
          let c = poset_term_of_id poset id in
          if Cl.implies_eq cl t c then Some c else go (id + 1) in
      go 0 in
    let sb = ref VarMap.empty in
    let osb = ref VarMap.empty in
    let kept_eqs = ref [] in
    List.iter (fun cls ->
        let vars = List.filter_map (function OVar v -> Some v | _ -> None) cls in
        if vars <> [] then
          let eq_const = find_eq_const (OVar (List.hd vars)) in
          let best_var =
            List.fold_left (fun acc v -> if better_var v acc then v else acc)
              (List.hd vars) (List.tl vars) in
          let rep = match eq_const with
            | Some c when not no_csts -> c
            | _ -> OVar best_var in
          List.iter (fun v ->
              let tv = OVar v in
              if tv <> rep then
                let lc = loc_union (Cl.edge_loc cl tv rep) (Cl.edge_loc cl rep tv) in
                if can_orient v rep then (
                  sb := VarMap.add v (typ_of_order rep, lc) !sb;
                  osb := VarMap.add v rep !osb)
                else
                  kept_eqs := Eq (tv, rep, lc) :: !kept_eqs) vars;
          (* If [no_csts] prevented substituting the constant, keep its equality
             on the representative if not already implied by remaining atoms. *)
          (match eq_const with
           | Some c when no_csts ->
             let lc = loc_union (Cl.edge_loc cl (OVar best_var) c)
                 (Cl.edge_loc cl c (OVar best_var)) in
             kept_eqs := Eq (OVar best_var, c, lc) :: !kept_eqs
           | _ -> ()))
      (Cl.equiv_classes cl);
    let osb_loc = VarMap.map (fun t -> t, dummy_loc) !osb in
    let residual =
      if apply then
        let applied = List.map (osubst_atom osb_loc) cnj in
        let non_taut = List.filter (fun a -> not (taut_atom ~poset a)) applied in
        dedup_formula (non_taut @ List.rev !kept_eqs)
      else
        let is_eliminated_eq = function
          | Eq (OVar v, t, _) | Eq (t, OVar v, _) ->
            (match VarMap.find_opt v !osb with
             | Some rep -> Cl.implies_eq cl rep t
             | None -> false)
          | _ -> false in
        let kept = List.filter (fun a ->
            not (taut_atom ~poset a) && not (is_eliminated_eq a)) cnj in
        (* Only append [kept_eqs] not already entailed by [kept] (e.g. a
           forbidden equality that came from mutual [≤] or transitivity). *)
        let kept_cl = match Cl.close poset (edges_of_formula kept) with
          | Ok st -> Some st | Error _ -> None in
        let extra = List.filter (fun eq ->
            match kept_cl with
            | Some st -> not (implies_atom ~poset (Closed st) eq)
            | None -> true) (List.rev !kept_eqs) in
        dedup_formula (kept @ extra) in
    !sb, !osb, residual

let project_exists ?poset ~vars cnj =
  if cnj = [] then [] else
  let poset = match poset with Some p -> p | None -> current_order () in
  let cl = match Cl.close poset (edges_of_formula cnj) with
    | Ok cl -> cl
    | Error (msg, lc) -> raise (Terms.Contradiction (Order_sort, msg, None, lc)) in
  let keep = function
    | OVar v -> not (VarSet.mem v vars)
    | Bot | Top | Const _ -> true in
  let eqs, leqs = Cl.project ~keep cl in
  atoms_of_eqs_leqs eqs leqs

let simplify q ?keepvs ?localvs ?guard elimvs cnj =
  if cnj = [] then [], [] else
  let poset = current_order () in
  let guard_cl = match guard with
    | None | Some [] -> None
    | Some g ->
      match Cl.close poset (edges_of_formula g) with
      | Ok st -> Some st
      | Error _ -> None in
  let cl = match Cl.close poset (edges_of_formula cnj) with
    | Ok cl -> cl
    | Error (msg, lc) -> raise (Terms.Contradiction (Order_sort, msg, None, lc)) in
  let keep = function
    | OVar v ->
      not (VarSet.mem v elimvs) &&
      (match keepvs with None -> true | Some ks -> VarSet.mem v ks || not (VarSet.mem v elimvs))
    | Bot | Top | Const _ -> true in
  let choose_rep cls =
    match List.find_opt (function Bot | Top | Const _ -> true | OVar _ -> false) cls with
    | Some c -> c
    | None ->
      List.fold_left (fun acc t ->
          match acc, t with
          | OVar v1, OVar v2 ->
            (match q.cmp_v v1 v2 with
             | Right_of -> t
             | Left_of -> acc
             | Same_params | Same_quant -> if compare v2 v1 < 0 then t else acc)
          | _ -> acc) (List.hd cls) (List.tl cls) in
  let eqs, leqs = Cl.project ~keep ?guard:guard_cl ~choose_rep cl in
  let atoms = atoms_of_eqs_leqs eqs leqs in
  let atoms = match localvs with
    | None -> atoms
    | Some lvs ->
      List.filter (fun a ->
          not (VarSet.is_empty (VarSet.inter lvs (fvs_atom a)))) atoms in
  [], atoms

let prune_redundant _q ?localvs ?guard ~initstep:_ cnj =
  if cnj = [] then [] else
  let poset = current_order () in
  let guard_cl = match guard with
    | None | Some [] -> Cl.empty poset
    | Some g ->
      match Cl.close poset (edges_of_formula g) with
      | Ok st -> st
      | Error _ -> Cl.empty poset in
  let cnj = List.filter (fun a -> not (taut_atom ~poset a)) (dedup_formula cnj) in
  let cnj = match localvs with
    | None -> cnj
    | Some lvs ->
      List.filter (fun a ->
          not (VarSet.is_empty (VarSet.inter lvs (fvs_atom a)))) cnj in
  let rec loop kept = function
    | [] -> List.rev kept
    | a :: rest ->
      let others = List.rev_append kept rest in
      let implied = match Cl.close ~state:guard_cl poset (edges_of_formula others) with
        | Ok st -> implies_atom ~poset (Closed st) a
        | Error _ -> false in
      if implied then loop kept rest
      else loop (a :: kept) rest in
  loop [] cnj

(* {2 Abduction and negative-clause elimination} *)

let scope_ok q ~bvs ~upward_of u v =
  let check_var w = VarSet.mem w bvs || not (q.uni_v w) in
  match u, v with
  | OVar v1, OVar v2 ->
    if v1 = v2 then false
    else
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
        else false
  | OVar v1, (Bot | Top | Const _)
  | (Bot | Top | Const _), OVar v1 -> check_var v1
  | (Bot | Top | Const _), (Bot | Top | Const _) -> false

let collapse_eqs ?(bvs = VarSet.empty) ?q poset atoms =
  match Cl.close poset (edges_of_formula atoms) with
  | Error _ -> atoms
  | Ok cl ->
    let choose_rep cls =
      match List.find_opt (function Bot | Top | Const _ -> true | OVar _ -> false) cls with
      | Some c -> c
      | None ->
        let rank = function
          | Bot | Top | Const _ -> 0
          | OVar v ->
            if VarSet.mem v bvs then 1
            else match q with Some q when q.uni_v v -> 2 | _ -> 3 in
        List.fold_left (fun acc t ->
            let r_acc = rank acc and r_t = rank t in
            if r_t < r_acc then t
            else if r_t > r_acc then acc
            else match acc, t, q with
              | OVar v1, OVar v2, Some q ->
                (match q.cmp_v v1 v2 with
                 | Right_of -> t
                 | Left_of -> acc
                 | Same_params | Same_quant -> if compare v2 v1 < 0 then t else acc)
              | _ -> if Stdlib.compare t acc < 0 then t else acc)
          (List.hd cls) (List.tl cls) in
    let eqs, leqs = Cl.project ~keep:(fun _ -> true) ~choose_rep cl in
    atoms_of_eqs_leqs eqs leqs

let negation_elim q ~bvs ~upward_of ~verif_cns ?(base_ans = []) neg_guards =
  let poset = current_order () in
  let live_guards = List.filter (fun (g, _) ->
      g <> [] && is_right (satisfiable ~poset (base_ans @ g))) neg_guards in
  if live_guards = [] then [] else
  let bvs_ord = VarSet.filter (fun v -> var_sort v = Order_sort) bvs in
  let relevant_vars = List.fold_left (fun acc (g, _) ->
      VarSet.union acc (VarSet.inter bvs_ord (fvs_formula g)))
      VarSet.empty live_guards in
  let var_terms = List.map (fun v -> OVar v) (VarSet.elements relevant_vars) in
  let const_terms = List.init (poset_size poset) (poset_term_of_id poset) in
  let all_terms = var_terms @ const_terms in
  let loc = List.fold_left (fun acc (_, lc) -> loc_union acc lc) dummy_loc live_guards in
  (* Enumerate all scope-valid non-tautological candidate inequalities consistent
     with [base_ans] and every live verification state. *)
  let valid_cand a =
    is_right (satisfiable ~poset (a :: base_ans)) &&
    List.for_all (fun st -> is_right (satisfiable ~poset ~state:st [a])) verif_cns in
  let candidates = ref [] in
  List.iter (fun u ->
      List.iter (fun v ->
          if scope_ok q ~bvs ~upward_of u v then
            let a = Leq (u, v, loc) in
            if not (taut_atom ~poset a) && valid_cand a then
              candidates := a :: !candidates) all_terms) all_terms;
  let candidates = List.rev !candidates in
  (* Preference score: lower is weaker / more general. *)
  let cand_rank = function
    | Leq (OVar _, OVar _, _) -> 0, 0
    | Leq (OVar _, Const c, _) ->
      (* Larger upper bound constant is weaker. *)
      let id = Option.value ~default:0 (poset_const_id poset c) in
      let below = ref 0 in
      for i = 0 to poset_size poset - 1 do
        if poset_leq_id poset i id then incr below
      done;
      1, - !below
    | Leq (Const c, OVar _, _) ->
      (* Smaller lower bound constant is weaker. *)
      let id = Option.value ~default:0 (poset_const_id poset c) in
      let above = ref 0 in
      for i = 0 to poset_size poset - 1 do
        if poset_leq_id poset id i then incr above
      done;
      1, - !above
    | Leq (OVar _, Bot, _) | Leq (Top, OVar _, _) -> 2, 0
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
    | [] -> List.rev acc
    | _ ->
      let best = List.fold_left (fun ((n1, r1, _, _) as b1) ((n2, r2, _, _) as b2) ->
          if n2 > n1 || (n2 = n1 && compare r2 r1 < 0) then b2 else b1)
          (List.hd scored) (List.tl scored) in
      let _, _, c, left = best in
      greedy (c :: acc) left in
  let raw = greedy [] live_guards in
  (* Trim any atom whose deletion preserves exclusion of all excluded guards. *)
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
  collapse_eqs ~bvs ~q poset (trim [] raw)

module OrderAbdParams = struct
  type accu = OrderDefs.formula
  type args = {
    poset : poset;
    q : quant_ops;
    bvs : VarSet.t;
    upward_of : var_name -> var_name -> bool;
    nonparam_vars : VarSet.t;
    verif_cns : state list;
  }
  type answer = OrderDefs.formula
  type discarded = OrderDefs.formula
  type branch = OrderDefs.formula * OrderDefs.formula
  type br_state = state
  type validation = (VarSet.t * br_state) list

  let abd_fail_timeout = abd_fail_timeout_count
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
    match Cl.close poset (edges_of_formula ans) with
    | Error _ -> true
    | Ok cl ->
      List.exists (fun d ->
          d <> [] && implies_cnj ~poset (Closed cl) d) discard

  let validate_cand args ~discard ~validation ans =
    if implies_discard args.poset ans discard then None else
    match satisfiable ~poset:args.poset ans with
    | Left _ -> None
    | Right st_ans ->
      (* Reject candidates whose closure constrains a universal variable
         outside [args.bvs] (e.g., an opened existential package variable),
         so search backtracks before [Invariants.split] hits [OrderS.holds]. *)
      let has_foreign_uni =
        VarSet.exists (fun v -> args.q.uni_v v && not (VarSet.mem v args.bvs))
          (fvs_formula ans) in
      let qviol =
        has_foreign_uni &&
        (match st_ans with
         | Empty -> false
         | Closed cl ->
           List.exists (fun (v, _) -> not (VarSet.mem v args.bvs))
             (quantifier_consequences args.q Empty cl)) in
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

  (* Under closure P = closure(ans @ prem), adding one inequality u <= v
     derives a <= b iff a <=_P u and v <=_P b. *)
  let candidates_for_goal args prem_cl (a, b, lc) =
    let poset = args.poset in
    let n_consts = poset_size poset in
    let const_terms = List.init n_consts (poset_term_of_id poset) in
    let node_terms = Cl.nodes prem_cl in
    let bvs_terms = List.map (fun v -> OVar v)
        (VarSet.elements (VarSet.filter (fun v -> var_sort v = Order_sort) args.bvs)) in
    let consts_above u =
      match poset_term_const_id poset u with
      | Some id ->
        let above = ref 0 in
        for i = 0 to n_consts - 1 do
          if poset_leq_id poset id i then incr above
        done;
        !above
      | None -> 0 in
    let consts_below v =
      match poset_term_const_id poset v with
      | Some id ->
        let below = ref 0 in
        for i = 0 to n_consts - 1 do
          if poset_leq_id poset i id then incr below
        done;
        !below
      | None -> 0 in
    let pairs =
      OrderClosure.rank_goal_candidates
        ~bvs:args.bvs
        ~nonparam_vars:args.nonparam_vars
        ~fvs:fvs_term
        ~is_ext:(function Bot | Top -> true | _ -> false)
        ~term_size
        ~consts_above
        ~consts_below
        ~exact_weak_bonus:(n_consts + 1)
        ~implies_leq:(Cl.implies_leq prem_cl)
        ~scope_ok:(scope_ok args.q ~bvs:args.bvs ~upward_of:args.upward_of)
        ~is_taut:(fun u v -> taut_atom ~poset (Leq (u, v, lc)))
        ~pool:(node_terms @ bvs_terms @ const_terms)
        (a, b) in
    List.map (fun (u, v) -> Leq (u, v, lc)) pairs

  let abd_simple args ~discard ~validation ~validate:_ ~neg_validate:_ acc (prem, concl) =
    let steps = ref 0 in
    let eq_concl, leq_concl = List.partition (function Eq _ -> true | Leq _ -> false) concl in
    let goals = edges_of_formula eq_concl @ edges_of_formula leq_concl in
    let rec solve ans val_st =
      match Cl.close args.poset (edges_of_formula (ans @ prem)) with
      | Error _ -> None
      | Ok prem_cl ->
        match List.find_opt (fun (a, b, _) -> not (Cl.implies_leq prem_cl a b)) goals with
        | None -> Some (ans, val_st)
        | Some goal ->
          let cands = candidates_for_goal args prem_cl goal in
          let rec try_cands = function
            | [] -> None
            | c :: rest ->
              incr steps;
              if !steps > !abd_timeout_count then (abd_timeout_flag := true; None)
              else
                let ans' = c :: ans in
                match validate_cand args ~discard ~validation:val_st ans' with
                | None -> try_cands rest
                | Some val_st' ->
                  match solve ans' val_st' with
                  | Some _ as ok -> ok
                  | None -> try_cands rest in
          try_cands cands in
    solve acc validation
end

module OrderAbd = Joint.JointAbduction (OrderAbdParams)

let abd q ~bvs ~xbvs:_ ~upward_of ~nonparam_vars ~discard ?(verif_cns = []) brs =
  abd_timeout_flag := false;
  abd_fail_flag := false;
  let poset = current_order () in
  let branches = List.map (fun (_, _, prem, concl) -> prem, concl) brs in
  let live_branches = List.filter (fun (_, concl) -> concl <> []) branches in
  if live_branches = [] then [], [] else
  let init_validation = List.filter_map (fun (prem, concl) ->
      match satisfiable ~poset (prem @ concl) with
      | Right st ->
        Some (VarSet.union (fvs_formula prem) (fvs_formula concl), st)
      | Left _ -> None) branches in
  let args = OrderAbdParams.{
      poset; q; bvs; upward_of; nonparam_vars; verif_cns;
    } in
  let ans = OrderAbd.abd args ~discard init_validation
      ~validate:(fun _ _ -> ()) ~neg_validate:(fun _ -> 0) [] live_branches in
  (* Post-abduction trimming: collapse mutual [≤] to [=] and remove any atom
     whose deletion preserves all branch implications, satisfiability,
     validation, and discard avoidance. *)
  let collapsed = collapse_eqs ~bvs ~q poset ans in
  let preserves atoms =
    (not (OrderAbdParams.implies_discard poset atoms discard)) &&
    is_right (satisfiable ~poset atoms) &&
    List.for_all (fun st -> is_right (satisfiable ~poset ~state:st atoms)) verif_cns &&
    List.for_all (fun (prem, concl) ->
        match Cl.close poset (edges_of_formula (atoms @ prem)) with
        | Error _ -> false
        | Ok cl -> implies_cnj ~poset (Closed cl) concl) live_branches in
  let rec trim kept = function
    | [] -> List.rev kept
    | a :: rest ->
      let others = List.rev_append kept rest in
      if preserves others then trim kept rest
      else trim (a :: kept) rest in
  [], trim [] collapsed

(* {2 Generalization and convergence} *)

let disjelim q ~target_vs ~preserve ~initstep:_ brs =
  let poset = current_order () in
  let keep_fn = function
    | OVar v -> VarSet.mem v preserve
    | Bot | Top | Const _ -> true in
  let live_cls = ref [] in
  let per_branch = List.map (fun (prem, br) ->
      let combined = prem @ br in
      match satisfiable ~poset combined with
      | Left _ -> None
      | Right Empty ->
        live_cls := Cl.empty poset :: !live_cls;
        Some []
      | Right (Closed cl) ->
        live_cls := cl :: !live_cls;
        let eqs, leqs = Cl.project ~keep:keep_fn cl in
        Some (atoms_of_eqs_leqs eqs leqs)) brs in
  let live_cls = List.rev !live_cls in
  if live_cls = [] then [], [], [], per_branch else
  let keep_ord = VarSet.filter (fun v -> var_sort v = Order_sort) preserve in
  let target_ord = VarSet.filter (fun v -> var_sort v = Order_sort) target_vs in
  if VarSet.is_empty keep_ord then [], [], [], per_branch else
  let var_terms = List.map (fun v -> OVar v) (VarSet.elements keep_ord) in
  let const_terms = List.init (poset_size poset) (poset_term_of_id poset) in
  let all_terms = var_terms @ const_terms in
  let mentions_target u v =
    let is_t = function OVar x -> VarSet.mem x target_ord | _ -> false in
    is_t u || is_t v in
  let common_edges = ref [] in
  List.iter (fun u ->
      List.iter (fun v ->
          if u <> v && mentions_target u v && not (taut_atom ~poset (Leq (u, v, dummy_loc))) then
            if List.for_all (fun cl -> Cl.implies_leq cl u v) live_cls then
              let lc = List.fold_left (fun acc cl -> loc_union acc (Cl.edge_loc cl u v))
                  dummy_loc live_cls in
              common_edges := (u, v, lc) :: !common_edges) all_terms) all_terms;
  let common_ans =
    match Cl.close poset (List.rev !common_edges) with
    | Error _ -> []
    | Ok cl ->
      let choose_rep cls =
        match List.find_opt (function Bot | Top | Const _ -> true | OVar _ -> false) cls with
        | Some c -> c
        | None ->
          List.fold_left (fun acc t ->
              match acc, t with
              | OVar v1, OVar v2 ->
                let t1 = VarSet.mem v1 target_ord and t2 = VarSet.mem v2 target_ord in
                if t1 <> t2 then (if t2 then acc else t)
                else (match q.cmp_v v1 v2 with
                    | Right_of -> t
                    | Left_of -> acc
                    | Same_params | Same_quant -> if compare v2 v1 < 0 then t else acc)
              | _ -> acc) (List.hd cls) (List.tl cls) in
      let eqs, leqs = Cl.project ~keep:keep_fn ~choose_rep cl in
      atoms_of_eqs_leqs eqs leqs in
  [], [], common_ans, per_branch

let converge q ?localvs ?guard ~initstep old_cnj new_cnj =
  if old_cnj = [] then [] else
  let poset = current_order () in
  let guard_atoms = match guard with None -> [] | Some g -> g in
  match Cl.close poset (edges_of_formula (guard_atoms @ new_cnj)) with
  | Error _ -> prune_redundant q ?localvs ?guard ~initstep new_cnj
  | Ok new_cl ->
    let retained = List.filter (implies_atom ~poset (Closed new_cl)) old_cnj in
    prune_redundant q ?localvs ?guard ~initstep retained

(* {2 Single-term witness search} *)

let find_witness ?poset ~premise ~scope ~hidden req =
  if hidden = [] then Some [] else
  let poset = match poset with Some p -> p | None -> current_order () in
  match Cl.close poset (edges_of_formula premise) with
  | Error _ ->
    (* Under an inconsistent premise any constant witness is vacuously valid. *)
    Some (List.map (fun h -> h, Bot) hidden)
  | Ok prem_cl ->
    let prem_state = Closed prem_cl in
    let hidden_set = VarSet.of_list hidden in
    let atom_hidden a = VarSet.inter (fvs_atom a) hidden_set in
    (* Check requirements mentioning no hidden variable up front. *)
    let const_reqs, var_reqs =
      List.partition (fun a -> VarSet.is_empty (atom_hidden a)) req in
    if not (implies_cnj ~poset prem_state const_reqs) then None else
    let scope_terms = List.map (fun v -> OVar v)
        (VarSet.elements (VarSet.filter (fun v -> var_sort v = Order_sort) scope)) in
    let declared_terms = List.map (fun s -> Const s) (poset_elements poset) in
    let pool = scope_terms @ declared_terms @ [Bot; Top] in
    (* Unary pre-filtering shrinks each hidden variable's domain before search. *)
    let unary_for h =
      List.filter (fun a ->
          let hs = atom_hidden a in
          VarSet.cardinal hs = 1 && VarSet.mem h hs) var_reqs in
    let domains = List.map (fun h ->
        let ureqs = unary_for h in
        let dom =
          if ureqs = [] then pool
          else List.filter (fun t ->
              let osb = VarMap.singleton h (t, dummy_loc) in
              implies_cnj ~poset prem_state (List.map (osubst_atom osb) ureqs)) pool in
        h, dom) hidden in
    if List.exists (fun (_, dom) -> dom = []) domains then None else
    (* MRV ordering: assign smallest filtered domains first. *)
    let ordered =
      List.sort (fun (_, d1) (_, d2) -> compare (List.length d1) (List.length d2)) domains in
    let n = List.length ordered in
    let vars = Array.of_list (List.map fst ordered) in
    let doms = Array.of_list (List.map snd ordered) in
    let idx_of = Hashtbl.create n in
    Array.iteri (fun i h -> Hashtbl.replace idx_of h i) vars;
    (* Bucket multi-variable requirements at the last hidden variable they mention
       so invalid partial assignments prune immediately. *)
    let checks_at = Array.make n [] in
    List.iter (fun a ->
        let hs = atom_hidden a in
        if VarSet.cardinal hs >= 2 then (
          let max_i = VarSet.fold (fun h acc -> max acc (Hashtbl.find idx_of h)) hs 0 in
          checks_at.(max_i) <- a :: checks_at.(max_i))) var_reqs;
    let steps = ref 0 in
    let max_steps = 10_000 in
    let rec search i osb =
      if i = n then Some osb
      else if !steps >= max_steps then None
      else
        let h = vars.(i) in
        let checks = checks_at.(i) in
        let rec try_dom = function
          | [] -> None
          | t :: more ->
            incr steps;
            if !steps > max_steps then None else
            let osb' = VarMap.add h (t, dummy_loc) osb in
            let ok =
              checks = [] ||
              implies_cnj ~poset prem_state (List.map (osubst_atom osb') checks) in
            if not ok then try_dom more
            else match search (i + 1) osb' with
              | Some _ as ans -> ans
              | None -> try_dom more in
        try_dom doms.(i) in
    match search 0 VarMap.empty with
    | None -> None
    | Some osb ->
      Some (List.map (fun h -> h, fst (VarMap.find h osb)) hidden)

let implies_projected ?poset ~keep_vars st1 st2 =
  match st2 with
  | Empty -> true
  | Closed cl2 ->
    let poset = match poset with Some p -> p | None -> Cl.poset cl2 in
    let is_kept = function
      | OVar v -> VarSet.mem v keep_vars
      | Bot | Top | Const _ -> true in
    let cl1 = match st1 with
      | Empty -> Cl.empty poset
      | Closed cl -> cl in
    let edges2 = Cl.edges cl2 in
    let kept_ok =
      List.for_all (fun (u, v, _) ->
          not (is_kept u && is_kept v) || Cl.implies_leq cl1 u v)
        edges2 in
    if not kept_ok then false
    else if poset_is_lattice poset then true
    else
      let hidden =
        List.filter_map (function
            | OVar v when not (VarSet.mem v keep_vars) -> Some v
            | _ -> None)
          (Cl.nodes cl2) in
      if hidden = [] then true
      else
        let scope =
          VarSet.diff (VarSet.union keep_vars (state_vars st1))
            (VarSet.of_list hidden) in
        let req =
          List.filter_map (fun (u, v, lc) ->
              if is_kept u && is_kept v then None
              else Some (Leq (u, v, lc)))
            edges2 in
        Option.is_some
          (find_witness ~poset ~premise:(state_formula st1) ~scope ~hidden req)

let specializes_rigid ?poset ~is_rigid ~can_elim st1 cnj st2 =
  match st2 with
  | Empty -> false
  | Closed cl2 ->
    let poset = match poset with Some p -> p | None -> Cl.poset cl2 in
    let cnj = List.filter (fun a -> not (implies_atom ~poset st1 a)) cnj in
    if cnj = [] then false
    else
    let all_vars = state_vars st2 in
    let rigid_vars = VarSet.filter is_rigid all_vars in
    if VarSet.is_empty rigid_vars then false
    else
      let st1_atoms = state_formula st1 in
      let st1_vars = fvs_formula st1_atoms in
      let consts = List.init (poset_size poset) (poset_term_of_id poset) in
      let rigid_in_st1 =
        List.map (fun v -> OVar v)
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
          let vis_terms =
            List.map (fun v -> OVar v)
              (VarSet.elements
                 (VarSet.filter
                    (fun v -> not (is_rigid v) && not (is_local_ex v))
                    st1_vars))
            @ consts in
          let osb =
            VarSet.fold (fun a acc ->
                let find_eq pool =
                  List.find_opt
                    (fun t -> implies_atom ~poset st1 (Eq (OVar a, t, dummy_loc)))
                    pool in
                match find_eq rigid_in_st1 with
                | Some rep -> VarMap.add a (rep, dummy_loc) acc
                | None ->
                  match find_eq vis_terms with
                  | Some rep -> VarMap.add a (rep, dummy_loc) acc
                  | None -> acc)
              st1_locals VarMap.empty in
          if VarMap.is_empty osb then atoms
          else
            List.filter (fun a -> not (implies_atom ~poset st1 a))
              (List.map (osubst_atom osb) atoms) in
      (* Substitute fresh variables equated in [atoms] to a restricted variable
         before projection, so obligations on a rigid witness cannot be
         re-derived as visible-only consequences. *)
      let subst_fresh_rigid ~is_fresh_ex ~is_restricted atoms =
        let rest_in_atoms =
          List.map (fun v -> OVar v)
            (VarSet.elements
               (VarSet.filter is_restricted (fvs_formula atoms))) in
        if rest_in_atoms = [] then atoms
        else
          match Cl.close poset (edges_of_formula atoms) with
          | Error _ -> atoms
          | Ok cl ->
            let osb =
              List.fold_left (fun acc -> function
                  | OVar v when is_fresh_ex v ->
                    (match List.find_opt (fun t -> Cl.implies_eq cl (OVar v) t)
                             rest_in_atoms with
                     | Some rep -> VarMap.add v (rep, dummy_loc) acc
                     | None -> acc)
                  | _ -> acc)
                VarMap.empty (Cl.nodes cl) in
            if VarMap.is_empty osb then atoms
            else
              List.filter (fun a -> not (taut_atom ~poset a))
                (List.map (osubst_atom osb) atoms) in
      let project_fresh ~is_fresh_ex atoms =
        match Cl.close poset (edges_of_formula atoms) with
        | Error _ -> atoms
        | Ok cl ->
          if poset_is_lattice poset then
            let is_kept_term = function
              | OVar v -> not (is_fresh_ex v)
              | Bot | Top | Const _ -> true in
            List.filter_map (fun (u, v, lc) ->
                if is_kept_term u && is_kept_term v then
                  let a = Leq (u, v, lc) in
                  if taut_atom ~poset a then None else Some a
                else None)
              (Cl.edges cl)
          else
            let cl_nodes = Cl.nodes cl in
            let non_fresh_terms =
              List.filter (function OVar v -> not (is_fresh_ex v) | _ -> true)
                cl_nodes
              @ consts in
            let osb =
              List.fold_left (fun acc -> function
                  | OVar v when is_fresh_ex v ->
                    (match List.find_opt (fun t -> Cl.implies_eq cl (OVar v) t)
                             non_fresh_terms with
                     | Some rep -> VarMap.add v (rep, dummy_loc) acc
                     | None -> acc)
                  | _ -> acc)
                VarMap.empty cl_nodes in
            if VarMap.is_empty osb then atoms
            else
              List.filter (fun a -> not (taut_atom ~poset a))
                (List.map (osubst_atom osb) atoms) in
      VarSet.exists (fun r ->
          let is_local_ex = can_elim r in
          let is_fresh_ex v = is_local_ex v && not (VarSet.mem v st1_vars) in
          let is_restricted v =
            is_rigid v || (is_local_ex v && VarSet.mem v rigid_linked_st1) in
          let cnj_norm = subst_st1_aliases ~is_local_ex cnj in
          let cnj_rig = subst_fresh_rigid ~is_fresh_ex ~is_restricted cnj_norm in
          let cnj_sub = project_fresh ~is_fresh_ex cnj_rig in
          let fresh_in_sub =
            VarSet.elements (VarSet.filter is_fresh_ex (fvs_formula cnj_sub)) in
          (* Tier 1: [st1] alone already witnesses [cnj_sub]. *)
          if witnessed st1 ~hidden:fresh_in_sub cnj_sub then false
          else if poset_is_lattice poset then
            (* Tier 2 (lattice poset): project only the non-rigid atoms of
               [cnj_rig] so transitive consequences routed through restricted
               variables never justify their own specialization. *)
            let non_rig =
              List.filter (fun a ->
                  not (VarSet.exists is_restricted (fvs_atom a)))
                cnj_rig in
            let vis_atoms = project_fresh ~is_fresh_ex non_rig in
            if vis_atoms = [] then true
            else
              let base_vis = satisfiable_exn ~poset ~state:st1 vis_atoms in
              not (implies_cnj ~poset base_vis cnj_sub)
          else
            (* Tier 2 (non-lattice poset): split [cnj_sub] into atoms free of
               restricted variables ([vis_atoms]) and remaining atoms
               ([rem_atoms]). Fresh variables bound in [vis_atoms] depend only
               on visible kept variables and constants, so [rem_atoms] adds no
               constraint on rigid witnesses when [st1 ∧ vis_atoms] witnesses
               it over the remaining fresh variables. *)
            let vis_atoms, rem_atoms =
              List.partition (fun a ->
                  not (VarSet.exists is_restricted (fvs_atom a)))
                cnj_sub in
            if vis_atoms = [] then true
            else
              let base_vis = satisfiable_exn ~poset ~state:st1 vis_atoms in
              let vis_vars = fvs_formula vis_atoms in
              let fresh_rem =
                List.filter (fun v ->
                    is_fresh_ex v && not (VarSet.mem v vis_vars))
                  (VarSet.elements (fvs_formula rem_atoms)) in
              not (witnessed base_vis ~hidden:fresh_rem rem_atoms))
        rigid_vars
