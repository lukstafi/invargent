(** Stateless closed-world finite partial-order decision kernel (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

open Defs
open OrderDefs
open Aux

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

let formula_loc cnj =
  List.fold_left loc_union dummy_loc (List.map atom_loc cnj)

let dedup_formula atoms =
  let rec go acc = function
    | [] -> List.rev acc
    | a :: rest ->
      if List.exists (eq_atom a) acc then go acc rest
      else go (a :: acc) rest in
  go [] atoms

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

let satisfiable poset ?(search = true) ?(state = Empty) cnj =
  if state = Empty && cnj = [] then Right Empty else
  let base = match state with Empty -> None | Closed cl -> Some cl in
  match Cl.close ?state:base poset (edges_of_formula cnj) with
  | Error (msg, loc) ->
    Left (Terms.Contradiction (Order_sort, msg, None, loc))
  | Ok cl ->
    if search && not (model_exists poset cl) then
      Left (Terms.Contradiction
              (Order_sort, "No declared order element satisfies constraints",
               None, formula_loc cnj))
    else Right (Closed cl)

let satisfiable_exn poset ?search ?state cnj =
  match satisfiable poset ?search ?state cnj with
  | Right st -> st
  | Left e -> raise e

let implies_atom poset st a =
  match st with
  | Empty -> taut_atom ~poset a
  | Closed cl ->
    match a with
    | Leq (t1, t2, _) -> Cl.implies_leq cl t1 t2
    | Eq (t1, t2, _) -> Cl.implies_eq cl t1 t2

let implies_cnj poset st cnj =
  List.for_all (implies_atom poset st) cnj

let separate_subst poset q ?(avoid = VarSet.empty) ?(keep_uni = false)
    ?(no_csts = false) ?(keep = VarSet.empty) ?(bvs = VarSet.empty) ~apply cnj =
  if cnj = [] then VarMap.empty, VarMap.empty, [] else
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
            | Some st -> not (implies_atom poset (Closed st) eq)
            | None -> true) (List.rev !kept_eqs) in
        dedup_formula (kept @ extra) in
    !sb, !osb, residual

let project_exists poset ~vars cnj =
  if cnj = [] then [] else
  let cl = match Cl.close poset (edges_of_formula cnj) with
    | Ok cl -> cl
    | Error (msg, lc) -> raise (Terms.Contradiction (Order_sort, msg, None, lc)) in
  let keep = function
    | OVar v -> not (VarSet.mem v vars)
    | Bot | Top | Const _ -> true in
  let eqs, leqs = Cl.project ~keep cl in
  atoms_of_eqs_leqs eqs leqs

let find_witness poset ~premise ~scope ~hidden req =
  if hidden = [] then Some [] else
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
    if not (implies_cnj poset prem_state const_reqs) then None else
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
              implies_cnj poset prem_state (List.map (osubst_atom osb) ureqs)) pool in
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
              implies_cnj poset prem_state (List.map (osubst_atom osb') checks) in
            if not ok then try_dom more
            else match search (i + 1) osb' with
              | Some _ as ans -> ans
              | None -> try_dom more in
        try_dom doms.(i) in
    match search 0 VarMap.empty with
    | None -> None
    | Some osb ->
      Some (List.map (fun h -> h, fst (VarMap.find h osb)) hidden)
