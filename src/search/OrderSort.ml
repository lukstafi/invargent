(** The closed-world order sort over {!Sort.S} (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Defs
open OrderDefs
open Aux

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

let order_of = function
  | Terms.Alien (Terms.Order_term t) -> t
  | Terms.TVar v when var_sort v = Order_sort -> OVar v
  | _ -> assert false

let typ_of_order = function
  | OVar v -> Terms.TVar v
  | (Bot | Top | Const _) as c -> Terms.Alien (Terms.Order_term c)

let edges_of_formula cnj =
  List.concat_map (function
      | Leq (t1, t2, lc) -> [(t1, t2, lc)]
      | Eq (t1, t2, lc) -> [(t1, t2, lc); (t2, t1, lc)]) cnj

let atoms_of_eqs_leqs eqs leqs =
  List.map (fun (u, v, lc) -> Eq (u, v, lc)) eqs
  @ List.map (fun (u, v, lc) -> Leq (u, v, lc)) leqs

let formula_loc cnj =
  List.fold_left loc_union dummy_loc (List.map atom_loc cnj)

let dedup_formula atoms =
  let rec go acc = function
    | [] -> List.rev acc
    | a :: rest ->
      if List.exists (eq_atom a) acc then go acc rest
      else go (a :: acc) rest in
  go [] atoms

let count_true d =
  Array.fold_left (fun c b -> if b then c + 1 else c) 0 d

(* Total finite-domain search over the poset's elements (0 is the bottom, the
   last is the top), with one variable per equivalence class, arc-consistency
   propagation along implied edges, and smallest-domain-first branching. *)
let search_finite_model poset cl =
  let classes = Cl.equiv_classes cl in
  let var_classes =
    List.filter (List.exists (function OVar _ -> true | _ -> false)) classes in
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
  if Array.exists (fun d -> count_true d = 0) doms then false else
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
  (* Remove the values of [doms.(x)] with no partner in [doms.(y)]; [above]
     says whether the partner must lie above. Returns the remaining count and
     whether anything was removed. *)
  let revise doms x y ~above =
    let dx = doms.(x) and dy = doms.(y) in
    let shrunk = ref false and count = ref 0 in
    for a = 0 to n - 1 do
      if dx.(a) then (
        let sup = ref false in
        for b = 0 to n - 1 do
          if not !sup && dy.(b)
             && (if above then poset_leq_id poset a b else poset_leq_id poset b a)
          then sup := true
        done;
        if not !sup then (dx.(a) <- false; shrunk := true)
        else incr count)
    done;
    !count, !shrunk in
  let propagate doms =
    let q = Queue.create () in
    List.iter (fun e -> Queue.push e q) !all_edges;
    let requeue k =
      List.iter (fun l -> Queue.push (l, k) q) inn.(k);
      List.iter (fun l -> Queue.push (k, l) q) out.(k) in
    let ok = ref true in
    while !ok && not (Queue.is_empty q) do
      let i, j = Queue.pop q in
      let count_i, shrunk_i = revise doms i j ~above:true in
      if count_i = 0 then ok := false
      else (
        if shrunk_i then requeue i;
        let count_j, shrunk_j = revise doms j i ~above:false in
        if count_j = 0 then ok := false
        else if shrunk_j then requeue j)
    done;
    !ok in
  let rec solve doms =
    if not (propagate doms) then false else
    let best = ref (-1) and best_sz = ref (n + 1) in
    for i = 0 to m - 1 do
      let sz = count_true doms.(i) in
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
  (not force_search && poset_is_lattice poset) || search_finite_model poset cl

let has_finite_model ?(force_search = false) poset cnj =
  match Cl.close poset (edges_of_formula cnj) with
  | Error _ -> false
  | Ok cl -> model_exists ~force_search poset cl

(* The three outcomes of the quantifier check for one derived edge. *)
type ownership =
  | Unchecked  (** No maximal variable is universal. *)
  | Permitted
  | Refused

(* A variable of the edge is maximal when no other variable of the edge lies
   to its right. Maximality is decided over all variables before the
   universals are selected, so a later existential shields an earlier
   universal. Every maximal universal must be permitted: a tie under
   [Same_quant] or [Same_params] gets the same decision in either name order
   (#385). *)
let ownership q ~permitted vs =
  let elems = VarSet.elements vs in
  let maximal = List.filter (fun v ->
      not (List.exists (fun w -> q.cmp_v w v = Right_of) elems)) elems in
  match List.filter q.uni_v maximal with
  | [] -> Unchecked
  | unis -> if List.for_all (fun v -> VarSet.mem v permitted) unis then Permitted
    else Refused

module Make (P : sig val poset : unit -> OrderDefs.poset end) = struct
  let sort = Order_sort
  let check_premise = true
  let handles_sort s = s = Order_sort

  type atom = OrderDefs.atom
  type formula = atom list

  (* [Empty] holds for any poset; a closure carries the poset it was built
     over. *)
  type state =
    | Empty
    | Closed of Cl.state

  let empty_state = Empty
  let part sep = sep.Terms.cnj_ord

  let sort_formula =
    map_some (function Terms.A (Terms.Order_atom a) -> Some a | _ -> None)

  let of_homogeneous = List.map (function
      | Terms.Eqty (t1, t2, loc) -> Eq (order_of t1, order_of t2, loc)
      | Terms.A (Terms.Order_atom a) -> a
      | _ -> assert false)

  let project f =
    of_homogeneous (List.filter (fun a -> handles_sort (Terms.atom_sort a)) f)

  let formula_of_sort = List.map (fun a -> Terms.A (Terms.Order_atom a))
  let hvsubst_formula sb = List.map (hvsubst_atom sb)

  let has_finite_model = has_finite_model
  let finite_equiv = None
  let make_cmp _ = None

  let poset_of = function
    | Closed cl -> Cl.poset cl
    | Empty -> P.poset ()

  let satisfiable ?charge_label:_ ?(state = Empty) cnj =
    let poset = poset_of state in
    if state = Empty && cnj = [] then Right Empty else
    let base = match state with Empty -> None | Closed cl -> Some cl in
    match Cl.close ?state:base poset (edges_of_formula cnj) with
    | Error (msg, loc) ->
      Left (Terms.Contradiction (Order_sort, msg, None, loc))
    | Ok cl ->
      if not (model_exists poset cl) then
        Left (Terms.Contradiction
                (Order_sort, "No declared order element satisfies constraints",
                 None, formula_loc cnj))
      else Right (Closed cl)

  let satisfiable_exn ?state cnj =
    match satisfiable ?state cnj with
    | Right st -> st
    | Left e -> raise e

  let satisfiable_sorted f = is_right (satisfiable f)

  let implies_atom st a =
    match st with
    | Empty -> taut_atom ~poset:(P.poset ()) a
    | Closed cl ->
      match a with
      | Leq (t1, t2, _) -> Cl.implies_leq cl t1 t2
      | Eq (t1, t2, _) -> Cl.implies_eq cl t1 t2

  let implies_cnj st cnj = List.for_all (implies_atom st) cnj

  (* {2 Quantifier-scoped checks} *)

  let all_implied_leqs cl =
    let poset = Cl.poset cl in
    let nodes = Cl.nodes cl in
    List.concat_map (fun u ->
        List.filter_map (fun v ->
            if u <> v && Cl.implies_leq cl u v then
              let a = Leq (u, v, Cl.edge_loc cl u v) in
              if taut_atom ~poset a then None else Some a
            else None)
          nodes) nodes

  (* The derived edges of [cl] not implied by [state] that mention a variable,
     each with its ownership against [permitted]. *)
  let consequences q ~permitted state cl =
    List.filter_map (fun a ->
        if implies_atom state a then None
        else
          let vs = fvs_atom a in
          if VarSet.is_empty vs then None
          else Some (ownership q ~permitted vs, a))
      (all_implied_leqs cl)

  let violation a =
    Terms.Contradiction (Order_sort, "Order quantifier violation", None, atom_loc a)

  let holds ?cmp_v:_ q avs state cnj =
    if cnj = [] then state else
    match satisfiable_exn ~state cnj with
    | Empty -> Empty
    | Closed cl as next ->
      List.iter (function
          | Refused, a -> raise (violation a)
          | (Unchecked | Permitted), _ -> ())
        (consequences q ~permitted:avs state cl);
      next

  (* Merge mutual [≤] into [=] and drop atoms implied by the others over
     [state]. *)
  let collapse_storeable poset state atoms =
    if atoms = [] then [] else
    let leqs = List.filter_map (function
        | Leq (u, v, lc) -> Some ((u, v), lc)
        | Eq _ -> None) atoms in
    let merged = List.fold_left (fun (seen, acc) a ->
        match a with
        | Leq (u, v, lc) when List.mem_assoc (v, u) leqs ->
          let key = if Stdlib.compare u v <= 0 then (u, v) else (v, u) in
          if List.mem key seen then seen, acc
          else
            let lc' = loc_union lc (List.assoc (v, u) leqs) in
            key :: seen, Eq (fst key, snd key, lc') :: acc
        | a -> seen, a :: acc) ([], []) atoms in
    let combined = List.rev (snd merged) in
    let base_cl = match state with Empty -> Cl.empty poset | Closed cl -> cl in
    let rec prune kept = function
      | [] -> List.rev kept
      | a :: rest ->
        let others = List.rev_append kept rest in
        let implied = match Cl.close ~state:base_cl poset (edges_of_formula others) with
          | Ok st -> implies_atom (Closed st) a
          | Error _ -> false in
        if implied then prune kept rest
        else prune (a :: kept) rest in
    prune [] (dedup_formula combined)

  let abductive_holds ?cmp_v:_ q ~bvs state cnj =
    if cnj = [] then state, [] else
    match satisfiable_exn ~state cnj with
    | Empty -> Empty, []
    | Closed cl as next ->
      let storeable = List.filter_map (function
          | Refused, a -> raise (violation a)
          | Permitted, a -> Some a
          | Unchecked, _ -> None)
          (consequences q ~permitted:bvs state cl) in
      let more = collapse_storeable (P.poset ()) state storeable in
      (* Keep an input atom's own orientation when it is itself storeable, so
         the caller recognizes it among the atoms it passed in. *)
      let more = List.map (fun a ->
          Option.value ~default:a (List.find_opt (eq_atom a) cnj)) more in
      let input_moved = List.exists (fun c -> List.exists (eq_atom c) more) cnj in
      (if input_moved then state else next), more

  (* {2 Projection, simplification and substitution separation} *)

  let separate_subst_full q ?(avoid = VarSet.empty) ?(keep_uni = false)
      ?(no_csts = false) ?(keep = VarSet.empty) ?(bvs = VarSet.empty) ~apply cnj =
    if cnj = [] then VarMap.empty, VarMap.empty, [] else
    let poset = P.poset () in
    match Cl.close poset (edges_of_formula cnj) with
    | Error _ ->
      (* Keep inconsistent constraints for the caller's satisfiability check. *)
      VarMap.empty, VarMap.empty, cnj
    | Ok cl ->
      let can_elim_var v =
        not (VarSet.mem v avoid) && not (VarSet.mem v keep) &&
        (keep_uni || not (q.uni_v v)) in
      let can_orient v rep =
        can_elim_var v &&
        match rep with
        | Bot | Top | Const _ -> not no_csts
        | OVar w ->
          v <> w && q.cmp_v v w <> Left_of && (not (q.uni_v v) || q.uni_v w) in
      (* Prefer variables that cannot be eliminated, then universals, then
         [bvs], then the leftmost. *)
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
      let n_consts = poset_size poset in
      let find_eq_const t =
        let rec go id =
          if id >= n_consts then None
          else
            let c = poset_term_of_id poset id in
            if Cl.implies_eq cl t c then Some c else go (id + 1) in
        go 0 in
      let sb, osb, kept_eqs = List.fold_left (fun (sb, osb, kept_eqs) cls ->
          let vars = List.filter_map (function OVar v -> Some v | _ -> None) cls in
          if vars = [] then sb, osb, kept_eqs else
          let eq_const = find_eq_const (OVar (List.hd vars)) in
          let best_var =
            List.fold_left (fun acc v -> if better_var v acc then v else acc)
              (List.hd vars) (List.tl vars) in
          let rep = match eq_const with
            | Some c when not no_csts -> c
            | _ -> OVar best_var in
          let sb, osb, kept_eqs = List.fold_left (fun (sb, osb, kept_eqs) v ->
              let tv = OVar v in
              if tv = rep then sb, osb, kept_eqs else
              let lc = loc_union (Cl.edge_loc cl tv rep) (Cl.edge_loc cl rep tv) in
              if can_orient v rep then
                VarMap.add v (typ_of_order rep, lc) sb, VarMap.add v rep osb, kept_eqs
              else sb, osb, Eq (tv, rep, lc) :: kept_eqs)
              (sb, osb, kept_eqs) vars in
          (* When [no_csts] kept the constant out of the substitution, keep its
             equality on the representative. *)
          match eq_const with
          | Some c when no_csts ->
            let lc = loc_union (Cl.edge_loc cl (OVar best_var) c)
                (Cl.edge_loc cl c (OVar best_var)) in
            sb, osb, Eq (OVar best_var, c, lc) :: kept_eqs
          | _ -> sb, osb, kept_eqs)
          (VarMap.empty, VarMap.empty, []) (Cl.equiv_classes cl) in
      let residual =
        if apply then
          let osb_loc = VarMap.map (fun t -> t, dummy_loc) osb in
          let applied = List.map (osubst_atom osb_loc) cnj in
          let non_taut = List.filter (fun a -> not (taut_atom ~poset a)) applied in
          dedup_formula (non_taut @ List.rev kept_eqs)
        else
          let is_eliminated_eq = function
            | Eq (OVar v, t, _) | Eq (t, OVar v, _) ->
              (match VarMap.find_opt v osb with
               | Some rep -> Cl.implies_eq cl rep t
               | None -> false)
            | _ -> false in
          let kept = List.filter (fun a ->
              not (taut_atom ~poset a) && not (is_eliminated_eq a)) cnj in
          (* Append only the kept equalities the remaining atoms do not
             already imply, such as a forbidden equality from mutual [≤]. *)
          let kept_cl = match Cl.close poset (edges_of_formula kept) with
            | Ok st -> Some st | Error _ -> None in
          let extra = List.filter (fun eq ->
              match kept_cl with
              | Some st -> not (implies_atom (Closed st) eq)
              | None -> true) (List.rev kept_eqs) in
          dedup_formula (kept @ extra) in
      sb, osb, residual

  let separate_subst q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply f =
    let sb, _, rem = separate_subst_full q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply f in
    sb, rem

  let solved_form q ~keep ~bvs f =
    let sb, osb, rem = separate_subst_full q ~no_csts:true ~keep ~bvs ~apply:false f in
    let osb = VarMap.map (fun t -> t, dummy_loc) osb in
    let rem = List.map (osubst_atom osb) rem in
    sb, List.filter (fun a -> not (taut_atom ~poset:(P.poset ()) a)) rem

  (* Pick the class representative: a constant if there is one, else by
     [pick] among the variables. *)
  let rep_with pick cls =
    match List.find_opt (function Bot | Top | Const _ -> true | OVar _ -> false) cls with
    | Some c -> c
    | None -> List.fold_left pick (List.hd cls) (List.tl cls)

  (* Prefer the rightmost variable, ties broken by name. *)
  let rightmost_pick q acc t =
    match acc, t with
    | OVar v1, OVar v2 ->
      (match q.cmp_v v1 v2 with
       | Right_of -> t
       | Left_of -> acc
       | Same_params | Same_quant -> if compare v2 v1 < 0 then t else acc)
    | _ -> acc

  let simplify q ?keepvs ?localvs ?guard elimvs cnj =
    if cnj = [] then [], [] else
    let poset = P.poset () in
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
        (match keepvs with
         | None -> true
         | Some ks -> VarSet.mem v ks || not (VarSet.mem v elimvs))
      | Bot | Top | Const _ -> true in
    let eqs, leqs = Cl.project ~keep ?guard:guard_cl ~choose_rep:(rep_with (rightmost_pick q)) cl in
    let atoms = atoms_of_eqs_leqs eqs leqs in
    let atoms = match localvs with
      | None -> atoms
      | Some lvs ->
        List.filter (fun a -> not (VarSet.disjoint lvs (fvs_atom a))) atoms in
    [], atoms

  let prune_redundant _q ?localvs ?guard ~initstep:_ cnj =
    if cnj = [] then [] else
    let poset = P.poset () in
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
        List.filter (fun a -> not (VarSet.disjoint lvs (fvs_atom a))) cnj in
    let rec loop kept = function
      | [] -> List.rev kept
      | a :: rest ->
        let others = List.rev_append kept rest in
        let implied = match Cl.close ~state:guard_cl poset (edges_of_formula others) with
          | Ok st -> implies_atom (Closed st) a
          | Error _ -> false in
        if implied then loop kept rest
        else loop (a :: kept) rest in
    loop [] cnj

  (* {2 Abduction and negation elimination} *)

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

  (* Collapse mutual [≤] into [=], choosing constants first, then [bvs], then
     universals, then the rightmost variable. *)
  let collapse_eqs q ~bvs poset atoms =
    match Cl.close poset (edges_of_formula atoms) with
    | Error _ -> atoms
    | Ok cl ->
      let rank = function
        | Bot | Top | Const _ -> 0
        | OVar v -> if VarSet.mem v bvs then 1 else if q.uni_v v then 2 else 3 in
      let pick acc t =
        let r_acc = rank acc and r_t = rank t in
        if r_t < r_acc then t
        else if r_t > r_acc then acc
        else match acc, t with
          | OVar _, OVar _ -> rightmost_pick q acc t
          | _ -> if Stdlib.compare t acc < 0 then t else acc in
      let eqs, leqs = Cl.project ~keep:(fun _ -> true) ~choose_rep:(rep_with pick) cl in
      atoms_of_eqs_leqs eqs leqs

  (* Constants of the poset at or below ([~below:true]) or at or above
     [id]. *)
  let count_related poset ~below id =
    let n = ref 0 in
    for i = 0 to poset_size poset - 1 do
      if (if below then poset_leq_id poset i id else poset_leq_id poset id i)
      then incr n
    done;
    !n

  let negation_elim q ~bvs ~upward_of ~verif_cns neg_guards =
    let poset = P.poset () in
    let sat ?state f = is_right (satisfiable ?state f) in
    let live_guards = List.filter (fun (g, _) -> g <> [] && sat g) neg_guards in
    if live_guards = [] then [] else
    let bvs_ord = VarSet.filter (fun v -> var_sort v = Order_sort) bvs in
    let relevant_vars = List.fold_left (fun acc (g, _) ->
        VarSet.union acc (VarSet.inter bvs_ord (fvs_formula g)))
        VarSet.empty live_guards in
    let var_terms = List.map (fun v -> OVar v) (VarSet.elements relevant_vars) in
    let const_terms = List.init (poset_size poset) (poset_term_of_id poset) in
    let all_terms = var_terms @ const_terms in
    let loc = List.fold_left (fun acc (_, lc) -> loc_union acc lc) dummy_loc live_guards in
    (* Every scope-valid non-tautological inequality consistent with every
       live verification state. *)
    let valid_cand a =
      sat [a] && List.for_all (fun st -> sat ~state:st [a]) verif_cns in
    let candidates = List.concat_map (fun u ->
        List.filter_map (fun v ->
            if not (scope_ok q ~bvs ~upward_of u v) then None else
            let a = Leq (u, v, loc) in
            if not (taut_atom ~poset a) && valid_cand a then Some a else None)
          all_terms) all_terms in
    (* Lower is weaker, so preferred. *)
    let cand_rank = function
      | Leq (OVar _, OVar _, _) -> 0, 0
      | Leq (OVar _, Const c, _) ->
        1, - count_related poset ~below:true
          (Option.value ~default:0 (poset_const_id poset c))
      | Leq (Const c, OVar _, _) ->
        1, - count_related poset ~below:false
          (Option.value ~default:0 (poset_const_id poset c))
      | Leq (OVar _, Bot, _) | Leq (Top, OVar _, _) -> 2, 0
      | _ -> 3, 0 in
    let rec greedy acc remaining =
      if remaining = [] then List.rev acc else
      let still_valid c =
        sat (c :: acc) && List.for_all (fun st -> sat ~state:st (c :: acc)) verif_cns in
      let scored = List.filter_map (fun c ->
          if not (still_valid c) then None else
          let excluded, left = List.partition (fun (g, _) ->
              not (sat (c :: acc @ g))) remaining in
          let n_ex = List.length excluded in
          if n_ex = 0 then None else Some (n_ex, cand_rank c, c, left)) candidates in
      match scored with
      | [] -> List.rev acc
      | first :: rest ->
        let _, _, c, left = List.fold_left
            (fun ((n1, r1, _, _) as b1) ((n2, r2, _, _) as b2) ->
               if n2 > n1 || (n2 = n1 && compare r2 r1 < 0) then b2 else b1)
            first rest in
        greedy (c :: acc) left in
    let raw = greedy [] live_guards in
    (* Drop any atom whose removal still excludes every excluded guard. *)
    let excluded_guards = List.filter (fun (g, _) -> not (sat (raw @ g))) live_guards in
    let rec trim kept = function
      | [] -> List.rev kept
      | a :: rest ->
        let others = List.rev_append kept rest in
        if List.for_all (fun (g, _) -> not (sat (others @ g))) excluded_guards
        then trim kept rest
        else trim (a :: kept) rest in
    collapse_eqs q ~bvs poset (trim [] raw)

  let implies_discard poset ans discard =
    discard <> [] &&
    match Cl.close poset (edges_of_formula ans) with
    | Error _ -> true
    | Ok cl -> List.exists (fun d -> d <> [] && implies_cnj (Closed cl) d) discard

  let validate_candidate q ~bvs ?(discard = []) ?(verif_cns = []) ?(validation = []) ans =
    let poset = P.poset () in
    if implies_discard poset ans discard then None else
    match satisfiable ans with
    | Left _ -> None
    | Right st_ans ->
      (* Reject a candidate whose closure gives a universal outside [bvs] the
         last word, such as an opened package's variable, so the search
         backtracks here instead of failing later in the split. *)
      let has_foreign_uni =
        VarSet.exists (fun v -> q.uni_v v && not (VarSet.mem v bvs)) (fvs_formula ans) in
      let refused =
        has_foreign_uni &&
        (match st_ans with
         | Empty -> false
         | Closed cl ->
           List.exists (fun (own, _) -> own = Refused)
             (consequences q ~permitted:bvs Empty cl)) in
      if refused then None else
      if not (List.for_all (fun st -> is_right (satisfiable ~state:st ans)) verif_cns)
      then None else
      let rec check_val acc = function
        | [] -> Some (List.rev acc)
        | (vs, st) :: rest ->
          match satisfiable ~state:st ans with
          | Left _ -> None
          | Right st' -> check_val ((vs, st') :: acc) rest in
      check_val [] validation

  (* Under the closure of [ans @ prem], adding [u ≤ v] derives [a ≤ b] iff
     [a ≤ u] and [v ≤ b] already hold. *)
  let candidates_for_goal q ~bvs ~upward_of ~nonparam_vars poset prem_cl (a, b, lc) =
    let n_consts = poset_size poset in
    let const_terms = List.init n_consts (poset_term_of_id poset) in
    let bvs_terms = List.map (fun v -> OVar v)
        (VarSet.elements (VarSet.filter (fun v -> var_sort v = Order_sort) bvs)) in
    let related ~below t = match poset_term_const_id poset t with
      | Some id -> count_related poset ~below id
      | None -> 0 in
    let pairs =
      OrderClosure.rank_goal_candidates
        ~bvs ~nonparam_vars
        ~fvs:fvs_term
        ~is_ext:(function Bot | Top -> true | _ -> false)
        ~term_size
        ~consts_above:(related ~below:false)
        ~consts_below:(related ~below:true)
        ~exact_weak_bonus:(n_consts + 1)
        ~implies_leq:(Cl.implies_leq prem_cl)
        ~scope_ok:(scope_ok q ~bvs ~upward_of)
        ~is_taut:(fun u v -> taut_atom ~poset (Leq (u, v, lc)))
        ~pool:(Cl.nodes prem_cl @ bvs_terms @ const_terms)
        (a, b) in
    List.map (fun (u, v) -> Leq (u, v, lc)) pairs

  (* Solve one branch on top of [acc], one unmet goal at a time, within
     [steps] candidate trials. *)
  let abd_simple ~steps q ~bvs ~upward_of ~nonparam_vars ~verif_cns ~discard
      ~validation acc (prem, concl) =
    let poset = P.poset () in
    let count = ref 0 in
    let exception Budget in
    let eq_concl, leq_concl = List.partition (function Eq _ -> true | Leq _ -> false) concl in
    let goals = edges_of_formula eq_concl @ edges_of_formula leq_concl in
    let rec solve ans val_st =
      match Cl.close poset (edges_of_formula (ans @ prem)) with
      | Error _ -> None
      | Ok prem_cl ->
        match List.find_opt (fun (a, b, _) -> not (Cl.implies_leq prem_cl a b)) goals with
        | None -> Some (ans, val_st)
        | Some goal ->
          let rec try_cands = function
            | [] -> None
            | c :: rest ->
              incr count;
              if !count > steps then raise Budget;
              let ans' = c :: ans in
              match validate_candidate q ~bvs ~discard ~verif_cns ~validation:val_st ans' with
              | None -> try_cands rest
              | Some val_st' ->
                match solve ans' val_st' with
                | Some _ as ok -> ok
                | None -> try_cands rest in
          try_cands (candidates_for_goal q ~bvs ~upward_of ~nonparam_vars poset prem_cl goal) in
    match solve acc validation with
    | Some (ans, states) -> JointAbd.Solved (ans, states)
    | None -> JointAbd.Unsolved
    | exception Budget -> JointAbd.Out_of_budget

  let abduct ~(settings : Settings.t) ~note q ~bvs ~upward_of ~nonparam_vars
      ~discard ~verif_cns brs =
    let poset = P.poset () in
    let branches = List.map (fun (_, _, prem, concl) -> prem, concl) brs in
    let live = List.filter (fun (_, concl) -> concl <> []) branches in
    if live = [] then [], [] else
    let validation = List.filter_map (fun (prem, concl) ->
        match satisfiable (prem @ concl) with
        | Right st -> Some (VarSet.union (fvs_formula prem) (fvs_formula concl), st)
        | Left _ -> None) branches in
    let refuse culprit =
      let concl = match culprit with
        | Some (_, concl) -> formula_of_sort concl
        | None -> [] in
      let lc = List.fold_left loc_union dummy_loc (List.map Terms.atom_loc concl) in
      Terms.NoAnswer (Order_sort, "order abduction failed", None, lc) in
    let ans =
      JointAbd.run ~sort:Order_sort ~limit:settings.order_abd_fails
        ~observe:settings.on_joint_stop ~note
        ~taut:(fun ans -> ans = []) ~cut:Fun.id
        ~attempt:(fun ~discard ~validation acc br ->
            abd_simple ~steps:settings.order_abd_steps q ~bvs ~upward_of ~nonparam_vars
              ~verif_cns ~discard ~validation acc br)
        ~refuse ~discard ~validation [] live in
    (* Collapse mutual [≤] into [=], then drop each atom whose removal keeps
       every branch's conclusion implied, satisfiability, the verification
       states and discard avoidance. *)
    let preserves atoms =
      not (implies_discard poset atoms discard) &&
      is_right (satisfiable atoms) &&
      List.for_all (fun st -> is_right (satisfiable ~state:st atoms)) verif_cns &&
      List.for_all (fun (prem, concl) ->
          match Cl.close poset (edges_of_formula (atoms @ prem)) with
          | Error _ -> false
          | Ok cl -> implies_cnj (Closed cl) concl) live in
    let rec trim kept = function
      | [] -> List.rev kept
      | a :: rest ->
        let others = List.rev_append kept rest in
        if preserves others then trim kept rest
        else trim (a :: kept) rest in
    [], trim [] (collapse_eqs q ~bvs poset ans)

  let abd ~settings q (call : Sort.abd_call) ~discard ~negatives brs =
    let flags = ref empty_solver_flags in
    let note = function
      | JointAbd.Timeout -> flags := { !flags with order_timeout = true }
      | JointAbd.Timeout_cleared -> flags := { !flags with order_timeout = false }
      | JointAbd.Failed -> flags := { !flags with order_fail = true } in
    match
      FiniteAbd.abd ~satisfiable:(fun f -> satisfiable f) ~subformula
        ~negation_elim:(fun ~verif_cns negs ->
            negation_elim q ~bvs:call.bvs ~upward_of:call.upward_of ~verif_cns negs)
        ~abduct:(abduct ~settings ~note q ~bvs:call.bvs ~upward_of:call.upward_of
                   ~nonparam_vars:call.nonparam_vars ~discard)
        ~dissociate:call.dissociate ~negatives brs
    with
    | ans -> Ok (ans, !flags)
    | exception ((Terms.NoAnswer _ | Terms.Contradiction _ | Terms.Suspect _) as exn) ->
      Error (exn, !flags)

  (* {2 Generalization and widening} *)

  let disjelim q ?previous:_ ~target_vs ~preserve ~bvs:_ ~param_bvs:_ ~guess:_
      ~initstep:_ brs =
    let poset = P.poset () in
    let keep_fn = function
      | OVar v -> VarSet.mem v preserve
      | Bot | Top | Const _ -> true in
    let per_branch = List.mapi (fun idx (prem, br) ->
        match satisfiable (prem @ br) with
        | Left _ -> idx, None
        | Right Empty -> idx, Some (Cl.empty poset, [])
        | Right (Closed cl) ->
          let eqs, leqs = Cl.project ~keep:keep_fn cl in
          idx, Some (cl, atoms_of_eqs_leqs eqs leqs)) brs in
    let regions = List.filter_map (fun (idx, r) -> Option.map (fun (_, f) -> idx, f) r)
        per_branch in
    let live_cls = List.filter_map (fun (_, r) -> Option.map fst r) per_branch in
    let keep_ord = VarSet.filter (fun v -> var_sort v = Order_sort) preserve in
    if live_cls = [] || VarSet.is_empty keep_ord then Ok ([], [], [], regions) else
    let target_ord = VarSet.filter (fun v -> var_sort v = Order_sort) target_vs in
    let all_terms =
      List.map (fun v -> OVar v) (VarSet.elements keep_ord)
      @ List.init (poset_size poset) (poset_term_of_id poset) in
    let mentions_target u v =
      let is_t = function OVar x -> VarSet.mem x target_ord | _ -> false in
      is_t u || is_t v in
    let common_edges = List.concat_map (fun u ->
        List.filter_map (fun v ->
            if u <> v && mentions_target u v
               && not (taut_atom ~poset (Leq (u, v, dummy_loc)))
               && List.for_all (fun cl -> Cl.implies_leq cl u v) live_cls
            then
              Some (u, v, List.fold_left (fun acc cl -> loc_union acc (Cl.edge_loc cl u v))
                      dummy_loc live_cls)
            else None) all_terms) all_terms in
    (* Among variables, prefer a non-target representative, then the
       rightmost. *)
    let pick acc t =
      match acc, t with
      | OVar v1, OVar v2 ->
        let t1 = VarSet.mem v1 target_ord and t2 = VarSet.mem v2 target_ord in
        if t1 <> t2 then (if t2 then acc else t) else rightmost_pick q acc t
      | _ -> acc in
    let common =
      match Cl.close poset common_edges with
      | Error _ -> []
      | Ok cl ->
        let eqs, leqs = Cl.project ~keep:keep_fn ~choose_rep:(rep_with pick) cl in
        atoms_of_eqs_leqs eqs leqs in
    Ok ([], [], common, regions)

  let converge q ?recover_caps:_ ?localvs ?guard ?suppliers:_ ~initstep old_cnj new_cnj =
    if old_cnj = [] then [] else
    let poset = P.poset () in
    let guard_atoms = Option.value ~default:[] guard in
    match Cl.close poset (edges_of_formula (guard_atoms @ new_cnj)) with
    | Error _ -> prune_redundant q ?localvs ?guard ~initstep new_cnj
    | Ok new_cl ->
      let retained = List.filter (implies_atom (Closed new_cl)) old_cnj in
      prune_redundant q ?localvs ?guard ~initstep retained
end
