(** Stateless decision kernel and equality-orientation helper for the
    open-world distributive lattice sort (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

open Defs
open LatticeDefs
open Aux

(* {2 Reusable closure adapter}

   Keep [Top] out of [is_const] so [OrderClosure.close] never rejects
   [⊤ ≤ A] as a closed-order contradiction: under a single generator [A],
   the powerset lattice [P({A})] satisfies [A = ⊤] and both negative facts. *)
module Cl = OrderClosure.Make (struct
    type t = LatticeDefs.term
    type poset = LatticeDefs.poset

    let compare = Stdlib.compare
    let bot = Bot
    let top = Top
    let is_const poset = function
      | Bot -> Some poset_bot_id
      | Const s -> poset_const_id poset s
      | Top | LVar _ | Join _ | Meet _ -> None
    let const_leq = poset_leq_id
    let const_of_id = poset_term_of_id
    let const_count poset = poset_const_count poset + 1
    let describe t = Format.asprintf "%a" pr_term t
  end)

type state =
  | Empty
  | Closed of {
      poset : LatticeDefs.poset;
      cl : Cl.state;
      edges : (term * term * loc) list;
      pure_atomic : bool;
    }

let empty_state = Empty

let state_poset = function
  | Empty -> None
  | Closed s -> Some s.poset

let reword_closure_error msg =
  let prefix = "Order contradiction:" in
  if String.starts_with ~prefix msg then
    "Lattice contradiction:"
    ^ String.sub msg (String.length prefix) (String.length msg - String.length prefix)
  else msg

let formula_loc cnj =
  List.fold_left loc_union dummy_loc (List.map atom_loc cnj)

let dedup_formula atoms =
  let rec go acc = function
    | [] -> List.rev acc
    | a :: rest ->
      if List.exists (eq_atom a) acc then go acc rest
      else go (a :: acc) rest in
  go [] atoms

(* Structurally decompose [s1 ⊔ s2 ≤ t] and [s ≤ t1 ⊓ t2] (and [=] into
   mutual [≤]), normalizing subterms and dropping syntactic tautologies. *)
let decompose_leq poset lc s t =
  let rec split acc s t =
    let s = normalize_term ~poset s and t = normalize_term ~poset t in
    if synt_leq poset s t then acc
    else
      match s, t with
      | Join (a, b), _ -> split (split acc a t) b t
      | _, Meet (a, b) -> split (split acc s a) s b
      | _ -> (s, t, lc) :: acc in
  List.rev (split [] s t)

let decompose_formula poset cnj =
  List.concat_map (function
      | Leq (s, t, lc) -> decompose_leq poset lc s t
      | Eq (s, t, lc) -> decompose_leq poset lc s t @ decompose_leq poset lc t s)
    cnj

let is_pure_atomic_edge (s, t, _) =
  match s, t with
  | (Const _ | LVar _), (Bot | Const _ | LVar _) -> true
  | _ -> false

let rec collect_consts_term poset acc = function
  | Bot | Top | LVar _ -> acc
  | Const s ->
    (match poset_const_id poset s with
     | Some id -> if List.mem id acc then acc else id :: acc
     | None -> acc)
  | Join (a, b) | Meet (a, b) ->
    collect_consts_term poset (collect_consts_term poset acc a) b

(* {2 Linear-size Tseitin CNF + DPLL propositional solver} *)

type prop_lit =
  | PTrue
  | PFalse
  | PLit of int  (* > 0 positive, < 0 negative *)

type cnf_builder = {
  mutable next_id : int;
  var_ids : (var_name, int) Hashtbl.t;
  const_ids : (string, int) Hashtbl.t;
  term_ids : (term, int) Hashtbl.t;
  mutable clauses : int list list;
  mutable unsat : bool;
}

let new_cnf () = {
  next_id = 1;
  var_ids = Hashtbl.create 16;
  const_ids = Hashtbl.create 16;
  term_ids = Hashtbl.create 16;
  clauses = [];
  unsat = false;
}

let fresh_id b =
  let id = b.next_id in
  b.next_id <- id + 1;
  id

let add_clause b cl =
  if b.unsat then ()
  else if cl = [] then b.unsat <- true
  else b.clauses <- cl :: b.clauses

let const_var_id b s =
  match Hashtbl.find_opt b.const_ids s with
  | Some id -> id
  | None ->
    let id = fresh_id b in
    Hashtbl.add b.const_ids s id;
    id

let lvar_id b v =
  match Hashtbl.find_opt b.var_ids v with
  | Some id -> id
  | None ->
    let id = fresh_id b in
    Hashtbl.add b.var_ids v id;
    id

let rec encode_term b ?const_val = function
  | Bot -> PFalse
  | Top -> PTrue
  | Const s ->
    (match const_val with
     | Some f -> if f s then PTrue else PFalse
     | None -> PLit (const_var_id b s))
  | LVar v -> PLit (lvar_id b v)
  | Join (x, y) as t ->
    (match encode_term b ?const_val x, encode_term b ?const_val y with
     | PTrue, _ | _, PTrue -> PTrue
     | PFalse, r | r, PFalse -> r
     | PLit lx, PLit ly ->
       if lx = ly then PLit lx
       else
         match Hashtbl.find_opt b.term_ids t with
         | Some id -> PLit id
         | None ->
           let id = fresh_id b in
           Hashtbl.add b.term_ids t id;
           add_clause b [-id; lx; ly];
           add_clause b [-lx; id];
           add_clause b [-ly; id];
           PLit id)
  | Meet (x, y) as t ->
    (match encode_term b ?const_val x, encode_term b ?const_val y with
     | PFalse, _ | _, PFalse -> PFalse
     | PTrue, r | r, PTrue -> r
     | PLit lx, PLit ly ->
       if lx = ly then PLit lx
       else
         match Hashtbl.find_opt b.term_ids t with
         | Some id -> PLit id
         | None ->
           let id = fresh_id b in
           Hashtbl.add b.term_ids t id;
           add_clause b [-id; lx];
           add_clause b [-id; ly];
           add_clause b [-lx; -ly; id];
           PLit id)

let assert_leq b ?const_val s t =
  match encode_term b ?const_val s, encode_term b ?const_val t with
  | PFalse, _ | _, PTrue -> ()
  | PTrue, PFalse -> b.unsat <- true
  | PTrue, PLit lt -> add_clause b [lt]
  | PLit ls, PFalse -> add_clause b [-ls]
  | PLit ls, PLit lt ->
    if ls <> lt then add_clause b [-ls; lt]

(* DPLL with unit propagation over small propositional CNFs. *)
let dpll_sat nvars clauses =
  (* assign.(v): 0 = unassigned, 1 = true, -1 = false *)
  let assign = Array.make (nvars + 1) 0 in
  let lit_val l =
    let v = assign.(abs l) in
    if v = 0 then 0 else if (l > 0) = (v > 0) then 1 else -1 in
  let rec solve trail =
    (* Unit propagation loop. *)
    let rec propagate trail =
      let unit = ref 0 and conflict = ref false in
      let all_sat = ref true in
      let rec scan = function
        | [] -> ()
        | cl :: rest ->
          let sat = ref false and u_lit = ref 0 and u_cnt = ref 0 in
          List.iter (fun l ->
              if not !sat then
                match lit_val l with
                | 1 -> sat := true
                | 0 -> incr u_cnt; u_lit := l
                | _ -> ()) cl;
          if not !sat then (
            all_sat := false;
            if !u_cnt = 0 then conflict := true
            else if !u_cnt = 1 && !unit = 0 then unit := !u_lit);
          if not !conflict then scan rest in
      scan clauses;
      if !conflict then `Conflict trail
      else if !all_sat then `Sat trail
      else if !unit <> 0 then (
        let l = !unit in
        let v = abs l in
        assign.(v) <- if l > 0 then 1 else -1;
        propagate (v :: trail))
      else `Branch trail in
    match propagate trail with
    | `Sat _ -> true
    | `Conflict trail' ->
      List.iter (fun v -> assign.(v) <- 0) trail';
      false
    | `Branch trail' ->
      (* Pick first unassigned variable appearing in an unsatisfied clause. *)
      let pick = ref 0 in
      let rec find_var = function
        | [] -> ()
        | cl :: rest ->
          if not (List.exists (fun l -> lit_val l = 1) cl) then (
            match List.find_opt (fun l -> lit_val l = 0) cl with
            | Some l -> pick := abs l
            | None -> find_var rest)
          else find_var rest in
      find_var clauses;
      if !pick = 0 then true
      else
        let v = !pick in
        assign.(v) <- 1;
        if solve [v] then true
        else (
          assign.(v) <- -1;
          if solve [v] then true
          else (
            assign.(v) <- 0;
            List.iter (fun u -> assign.(u) <- 0) trail';
            false)) in
  solve []

let check_builder_sat b =
  if b.unsat then false
  else dpll_sat (b.next_id - 1) b.clauses

(* Exact D + N satisfiability check across all worlds w:
   - When C != ∅: every declared constant a ∈ C with v_{↑a}(c) = (a ≤_P c).
   - When C = ∅: single non-trivial world v_∅ (⊥ = 0, ⊤ = 1). *)
let check_worlds poset edges =
  let edges_loc () =
    List.fold_left (fun acc (_, _, lc) -> loc_union acc lc) dummy_loc edges in
  let k = poset_const_count poset in
  if k = 0 then
    let b = new_cnf () in
    let const_val _ = false in
    List.iter (fun (s, t, _) -> assert_leq b ~const_val s t) edges;
    if check_builder_sat b then Ok ()
    else Error ("Lattice contradiction: ⊤ ≤ ⊥", edges_loc ())
  else
    let rec check_const a =
      if a > k then Ok ()
      else
        let b = new_cnf () in
        let const_val s =
          match poset_const_id poset s with
          | Some cid -> poset_leq_id poset a cid
          | None -> false in
        List.iter (fun (s, t, _) -> assert_leq b ~const_val s t) edges;
        if check_builder_sat b then check_const (a + 1)
        else
          let cname = poset_name_of_id poset a in
          let lc =
            match List.find_opt (fun (s, t, _) ->
                let b1 = new_cnf () in
                assert_leq b1 ~const_val s t;
                not (check_builder_sat b1)) edges with
            | Some (_, _, lc) -> lc
            | None -> edges_loc () in
          Error (Printf.sprintf "Lattice contradiction at constant %s" cname, lc) in
    check_const 1

(* Exact propositional entailment: D(P_used) ∧ edges ⊨_prop (u ≤ v). *)
let prop_implies_leq poset edges u v =
  let u = normalize_term ~poset u and v = normalize_term ~poset v in
  if synt_leq poset u v then true else
  let b = new_cnf () in
  let used_consts = ref (collect_consts_term poset (collect_consts_term poset [] u) v) in
  List.iter (fun (s, t, _) ->
      used_consts := collect_consts_term poset (collect_consts_term poset !used_consts s) t;
      assert_leq b s t) edges;
  (* Assert transitive generator order among all mentioned constants. *)
  let cids = !used_consts in
  List.iter (fun c1 ->
      let n1 = poset_name_of_id poset c1 in
      let id1 = const_var_id b n1 in
      List.iter (fun c2 ->
          if c1 <> c2 && poset_leq_id poset c1 c2 then
            let id2 = const_var_id b (poset_name_of_id poset c2) in
            add_clause b [-id1; id2]) cids) cids;
  (* Negate (u ⇒ v): assert u = true and v = false. *)
  (match encode_term b u with
   | PFalse -> b.unsat <- true
   | PTrue -> ()
   | PLit lu -> add_clause b [lu]);
  (match encode_term b v with
   | PTrue -> b.unsat <- true
   | PFalse -> ()
   | PLit lv -> add_clause b [-lv]);
  not (check_builder_sat b)

(* {2 Satisfiability, implication, and semantic equivalence} *)

let satisfiable poset ?(state = Empty) cnj =
  if state = Empty && cnj = [] then Right Empty else
  let new_edges = decompose_formula poset cnj in
  (* Fast direct check for [⊤ ≤ ⊥]. *)
  match List.find_opt (fun (s, t, _) -> s = Top && t = Bot) new_edges with
  | Some (_, _, lc) ->
    Left (Terms.Contradiction (Lattice_sort, "Lattice contradiction: ⊤ ≤ ⊥", None, lc))
  | None ->
    let base_cl, prev_edges, prev_pure, edges_to_close = match state with
      | Empty -> None, [], true, new_edges
      | Closed s when poset_equal s.poset poset ->
        Some s.cl, s.edges, s.pure_atomic, new_edges
      | Closed s ->
        let re_prev = decompose_formula poset (List.map (fun (u, v, lc) -> Leq (u, v, lc)) s.edges) in
        None, re_prev, List.for_all is_pure_atomic_edge re_prev, re_prev @ new_edges in
    let all_edges = prev_edges @ new_edges in
    let pure_atomic = prev_pure && List.for_all is_pure_atomic_edge new_edges in
    match Cl.close ?state:base_cl poset edges_to_close with
    | Error (msg, loc) ->
      Left (Terms.Contradiction (Lattice_sort, reword_closure_error msg, None, loc))
    | Ok cl ->
      if pure_atomic then
        Right (Closed { poset; cl; edges = all_edges; pure_atomic })
      else
        match check_worlds poset all_edges with
        | Ok () -> Right (Closed { poset; cl; edges = all_edges; pure_atomic })
        | Error (msg, loc) ->
          Left (Terms.Contradiction (Lattice_sort, msg, None, loc))

let satisfiable_exn poset ?state cnj =
  match satisfiable poset ?state cnj with
  | Right st -> st
  | Left e -> raise e

let implies_leq poset st u v =
  let u = normalize_term ~poset u and v = normalize_term ~poset v in
  if synt_leq poset u v then true
  else
    match st with
    | Empty -> prop_implies_leq poset [] u v
    | Closed s ->
      if poset_equal s.poset poset then (
        if Cl.implies_leq s.cl u v then true
        else if s.pure_atomic &&
                (match u, v with
                 | (Bot | Const _ | LVar _), (Top | Const _ | LVar _) -> true
                 | _ -> false)
        then false
        else prop_implies_leq poset s.edges u v)
      else prop_implies_leq poset s.edges u v

let implies_atom poset st a =
  match a with
  | Leq (u, v, _) -> implies_leq poset st u v
  | Eq (u, v, _) ->
    implies_leq poset st u v && implies_leq poset st v u

let implies_cnj poset st cnj =
  List.for_all (implies_atom poset st) cnj

let equiv_formula poset ?(guard = []) f1 f2 =
  match satisfiable poset (guard @ f1), satisfiable poset (guard @ f2) with
  | Left _, Left _ -> true
  | Right s1, Right s2 ->
    implies_cnj poset s1 f2 && implies_cnj poset s2 f1
  | _ -> false

(* {2 Formula helpers} *)

let atoms_of_edges edges =
  List.map (fun (u, v, lc) -> Leq (u, v, lc)) edges

let state_formula = function
  | Empty -> []
  | Closed s -> atoms_of_edges s.edges

let collapse_atoms ?(bvs = VarSet.empty) ?q ?(canonical_eqs = false) poset ?guard atoms =
  if atoms = [] then [] else
  let guard_atoms = match guard with None -> [] | Some g -> g in
  let base_st = match satisfiable poset guard_atoms with
    | Right st -> st | Left _ -> Empty in
  let edges = decompose_formula poset atoms in
  let eq_table = Hashtbl.create 16 in
  List.iter (fun (u, v, lc) ->
      if not (Hashtbl.mem eq_table (u, v)) then Hashtbl.add eq_table (u, v) lc)
    edges;
  let rank = function
    | Bot | Top | Const _ -> 0
    | LVar v ->
      if VarSet.mem v bvs then 1
      else (match q with Some q when q.uni_v v -> 2 | _ -> 3)
    | Join _ | Meet _ ->
      (* Defensive: decompose_leq splits Join on the left and Meet on the right,
         so no bidirectional edge in eq_table can hold a Join or Meet. *)
      4 in
  let prefer_left u v =
    let ru = rank u and rv = rank v in
    if ru <> rv then ru < rv
    else match u, v, q with
      | LVar v1, LVar v2, Some q ->
        (match q.cmp_v v1 v2 with
         | Left_of -> true
         | Right_of -> false
         | Same_params | Same_quant -> compare v1 v2 <= 0)
      | _ -> Stdlib.compare u v <= 0 in
  let seen_eq = Hashtbl.create 16 in
  let combined = List.filter_map (fun (u, v, lc) ->
      if Hashtbl.mem eq_table (v, u) then
        let u', v' = if prefer_left u v then (u, v) else (v, u) in
        if Hashtbl.mem seen_eq (u', v') then None
        else (
          Hashtbl.replace seen_eq (u', v') ();
          let lc' = loc_union lc (Hashtbl.find eq_table (v, u)) in
          Some (Eq (u', v', lc')))
      else Some (Leq (u, v, lc))) edges in
  (* Greedy pruning can leave a different tree each time simplification
     reverses the atoms. In a whole precondition we can link every member
     to the same representative. Scope checks need the original links. *)
  let canonicalize atoms =
    (* Closure also finds longer cycles and supplies the tautological
       reverse edges omitted by [decompose_leq] at the extrema. *)
    let atomic = function Bot | Top | Const _ | LVar _ -> true | Join _ | Meet _ -> false in
    let atomic_edges = List.filter (fun (u, v, _) -> atomic u && atomic v) edges in
    match Cl.close poset atomic_edges with
    | Error _ -> atoms
    | Ok cl ->
      let bounds = List.filter (function
          | Eq (u, v, _) | Leq (u, v, _) ->
            not (atomic u && atomic v && Cl.implies_eq cl u v)) atoms in
      let equations = function
        | [] | [_] -> []
        | t :: ts as members ->
          let rep = List.fold_left (fun u v -> if prefer_left u v then u else v) t ts in
          List.filter_map (fun v ->
              if v = rep then None else
              match rep with
              | Bot -> Some (Leq (v, Bot, Cl.edge_loc cl v Bot))
              | Top -> Some (Leq (Top, v, Cl.edge_loc cl Top v))
              | _ ->
                let lc = loc_union (Cl.edge_loc cl rep v) (Cl.edge_loc cl v rep) in
                Some (Eq (rep, v, lc))) members in
      bounds @ List.concat_map equations (Cl.equiv_classes cl) in
  let deduped = dedup_formula combined in
  let rec prune kept = function
    | [] -> List.rev kept
    | a :: rest ->
      let others = List.rev_append kept rest in
      let implied =
        match satisfiable poset ~state:base_st others with
        | Right st -> implies_atom poset st a
        | Left _ -> false in
      if implied then prune kept rest
      else prune (a :: kept) rest in
  prune [] (if canonical_eqs then canonicalize deduped else deduped)

(* {2 Exact projection vs. quantifier-free consequence extraction} *)

let subst_single_var poset z repl t =
  normalize_term ~poset (lsubst_term (VarMap.singleton z (repl, dummy_loc)) t)

(* Split [edges] around variable [z] using the distributive-lattice identity:
   [s(z) ≤ t(z) ⇔ s(⊥) ≤ t(⊤) ∧ s(⊥) ≤ t(⊥) ⊔ z ∧ s(⊤) ⊓ z ≤ t(⊤)]. *)
let split_edges_on_var poset z edges =
  let z_free = ref [] in
  let lowers = ref [] in (* (a, b, lc) representing a ≤ b ⊔ z *)
  let uppers = ref [] in (* (c, d, lc) representing c ⊓ z ≤ d *)
  List.iter (fun (s, t, lc) ->
      if not (has_var_term z s) && not (has_var_term z t) then
        z_free := (s, t, lc) :: !z_free
      else (
        let s0 = subst_single_var poset z Bot s
        and s1 = subst_single_var poset z Top s
        and t0 = subst_single_var poset z Bot t
        and t1 = subst_single_var poset z Top t in
        if not (synt_leq poset s0 t1) then
          z_free := decompose_leq poset lc s0 t1 @ !z_free;
        if not (synt_leq poset s0 t0) then
          lowers := (s0, t0, lc) :: !lowers;
        if not (synt_leq poset s1 t1) then
          uppers := (s1, t1, lc) :: !uppers)) edges;
  List.rev !z_free, List.rev !lowers, List.rev !uppers

(* Check if [edges] directly equate [z = r] with [z ∉ fvs(r)]. *)
let find_explicit_def poset z edges =
  let st = match satisfiable poset (atoms_of_edges edges) with
    | Right st -> Some st | Left _ -> None in
  match st with
  | None -> None
  | Some st ->
    let candidates = List.filter_map (fun (s, t, _) ->
        if s = LVar z && not (has_var_term z t) then Some t
        else if t = LVar z && not (has_var_term z s) then Some s
        else None) edges in
    List.find_opt (fun r ->
        implies_atom poset st (Eq (LVar z, r, dummy_loc))) candidates

let resolve_var_edges poset z_free lowers uppers =
  (* Paths through a diamond can yield the same bound. Carry its sources
     forward together so the next elimination pairs the bound only once. *)
  let locations = Hashtbl.create 16 in
  let pairs = ref [] in
  let add (s, t, lc) =
    let pair = s, t in
    match Hashtbl.find_opt locations pair with
    | None ->
      pairs := pair :: !pairs;
      Hashtbl.add locations pair lc
    | Some prev -> Hashtbl.replace locations pair (loc_union prev lc) in
  (* Greedy pruning depends on edge order. Visit the last bound pair
     first, keeping each decomposition in order ahead of [z_free]. *)
  let uppers = List.rev uppers in
  List.iter (fun (a, b, lc1) ->
      List.iter (fun (c, d, lc2) ->
          let lhs = meet_terms ~poset [a; c]
          and rhs = join_terms ~poset [b; d] in
          let lc = loc_union lc1 lc2 in
          List.iter add (decompose_leq poset lc lhs rhs))
        uppers) (List.rev lowers);
  List.iter add z_free;
  List.rev_map (fun ((s, t) as pair) -> s, t, Hashtbl.find locations pair) !pairs

let project_internal ~exact poset ~vars cnj =
  if cnj = [] then [], [] else (
  (* Check satisfiability first so contradictory formulas raise consistently. *)
  ignore (satisfiable_exn poset cnj);
  let elim_list = VarSet.elements (VarSet.inter vars (fvs_formula cnj)) in
  if elim_list = [] then [], collapse_atoms poset cnj else
  let edges = ref (decompose_formula poset cnj) in
  let remaining = ref elim_list in
  let changed = ref true in
  while !changed do
    changed := false;
    let next_rem = ref [] in
    List.iter (fun z ->
        if not (List.exists (fun (s, t, _) ->
            has_var_term z s || has_var_term z t) !edges)
        then ()
        else
          match find_explicit_def poset z !edges with
          | Some def ->
            let sb = VarMap.singleton z (def, dummy_loc) in
            edges := List.concat_map (fun (s, t, lc) ->
                decompose_leq poset lc (lsubst_term sb s) (lsubst_term sb t))
                !edges;
            changed := true
          | None ->
            let z_free, lowers, uppers = split_edges_on_var poset z !edges in
            let all_lower_pure = List.for_all (fun (_, b, _) -> b = Bot) lowers in
            let all_upper_pure = List.for_all (fun (c, _, _) -> c = Top) uppers in
            if (not exact) || all_lower_pure || all_upper_pure then (
              edges := resolve_var_edges poset z_free lowers uppers;
              changed := true)
            else
              next_rem := z :: !next_rem) !remaining;
    remaining := List.rev !next_rem
  done;
  let atoms = collapse_atoms poset (atoms_of_edges !edges) in
  let fvs = fvs_formula atoms in
  let surviving = List.filter (fun z -> VarSet.mem z fvs) !remaining in
  surviving, atoms)

let project_exists poset ~vars cnj =
  project_internal ~exact:true poset ~vars cnj

let project_consequences poset ~vars cnj =
  snd (project_internal ~exact:false poset ~vars cnj)

let lattice_of = function
  | Terms.Alien (Terms.Lattice_term t) -> t
  | Terms.TVar v when var_sort v = Lattice_sort -> LVar v
  | _ -> assert false

let typ_of_lattice = function
  | LVar v -> Terms.TVar v
  | (Bot | Top | Const _ | Join _ | Meet _) as t ->
    Terms.Alien (Terms.Lattice_term t)

let sort_formula = List.map
    Terms.(function
        | Eqty (t1, t2, loc) ->
          Eq (lattice_of t1, lattice_of t2, loc)
        | A (Lattice_atom a) -> a
        | _ -> assert false)

let formula_of_sort = List.map Terms.(fun a -> A (Lattice_atom a))

let sort_of_assoc = List.map
    (fun (v, (t, lc)) -> Eq (LVar v, lattice_of t, lc))

let sort_of_subst sb = sort_of_assoc (varmap_to_assoc sb)

let separate_subst poset q ?(avoid = VarSet.empty) ?(keep_uni = false)
    ?(no_csts = false) ?(keep = VarSet.empty) ?(bvs = VarSet.empty) ~apply cnj =
  if cnj = [] then VarMap.empty, VarMap.empty, [] else
  match satisfiable poset cnj with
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
    let all_vars = VarSet.elements (fvs_formula cnj) in
    let const_terms =
      Bot :: Top :: List.map (fun s -> Const s) (poset_elements poset) in
    let find_eq_const v =
      List.find_opt (fun c -> implies_atom poset st (Eq (LVar v, c, dummy_loc))) const_terms in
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
              implies_atom poset st (Eq (LVar v, LVar w, dummy_loc))) rest in
          let visited = List.fold_left (fun s x -> VarSet.add x s) visited peers in
          partition visited (peers :: acc) rest in
    let classes = partition VarSet.empty [] all_vars in
    let loc_of_eq t1 t2 =
      match List.find_opt (function
          | Eq (a, b, _) | Leq (a, b, _) ->
            (a = t1 && b = t2) || (a = t2 && b = t1)) cnj with
      | Some a -> atom_loc a
      | None -> formula_loc cnj in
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
          when implies_atom poset st (Leq (t, LVar v, lc)) -> Some (v, t, lc)
        | Leq (((Join _ | Meet _) as t), LVar v, lc)
          when implies_atom poset st (Leq (LVar v, t, lc)) -> Some (v, t, lc)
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
        dedup_formula (non_taut @ List.rev !kept_eqs)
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
        let kept_st = match satisfiable poset (sb_eqs @ kept) with
          | Right s -> Some s | Left _ -> None in
        let extra = List.filter (fun eq ->
            match kept_st with
            | Some s -> not (implies_atom poset s eq)
            | None -> true) (List.rev !kept_eqs) in
        dedup_formula (kept @ extra) in
    !sb, !lsb, residual

let rec subterms_of_term acc = function
  | (Bot | Top | Const _ | LVar _) as t -> t :: acc
  | (Join (a, b) | Meet (a, b)) as t ->
    subterms_of_term (subterms_of_term (t :: acc) a) b

let subterms_of_formula phi =
  let acc =
    List.fold_left (fun acc -> function
        | Eq (a, b, _) | Leq (a, b, _) -> subterms_of_term (subterms_of_term acc a) b)
      [] phi in
  List.sort_uniq Stdlib.compare acc

let default_witness_pool_limit = 256
let default_witness_search_steps = 4096

let find_witness
    ?(pool_limit = default_witness_pool_limit)
    ?(search_steps = default_witness_search_steps)
    ?(on_pool_size = ignore)
    poset ~premise ~scope ~hidden req =
  on_pool_size 0;
  if hidden = [] then Some [] else
  match satisfiable poset premise with
  | Left _ ->
    (* Under an inconsistent premise any constant witness is vacuously valid. *)
    Some (List.map (fun h -> h, Bot) hidden)
  | Right prem_st ->
    let hidden_set = VarSet.of_list hidden in
    let atom_hidden a = VarSet.inter (fvs_atom a) hidden_set in
    let const_reqs, var_reqs =
      List.partition (fun a -> VarSet.is_empty (atom_hidden a)) req in
    if not (implies_cnj poset prem_st const_reqs) then None else
    (* Early exit: if [premise ∧ req] is unsatisfiable with [hidden] free,
       no lattice term witness can exist. *)
    if not (is_right (satisfiable poset ~state:prem_st var_reqs)) then None else
    let scope_lat = VarSet.filter (fun v -> var_sort v = Lattice_sort) scope in
    let req_edges = decompose_formula poset var_reqs in
    (* Step 1: exact pure-bound join-of-lowers / meet-of-uppers fast path. *)
    let try_direct_witness () =
      let rec assign assigned remaining =
        match remaining with
        | [] -> Some assigned
        | _ ->
          let avail = VarSet.union scope_lat (varmap_domain assigned) in
          let lsb = VarMap.map (fun t -> t, dummy_loc) assigned in
          let cur_edges = List.concat_map (fun (s, t, lc) ->
              decompose_leq poset lc (lsubst_term lsb s) (lsubst_term lsb t)) req_edges in
          let try_h h =
            let _, lowers, uppers = split_edges_on_var poset h cur_edges in
            let avail_low = List.filter (fun (a, _, _) ->
                VarSet.subset (fvs_term a) avail) lowers in
            let avail_up = List.filter (fun (_, d, _) ->
                VarSet.subset (fvs_term d) avail) uppers in
            let pure_low = List.for_all (fun (a, b, _) ->
                b = Bot && VarSet.subset (fvs_term a) avail) lowers in
            let pure_up = List.for_all (fun (c, d, _) ->
                c = Top && VarSet.subset (fvs_term d) avail) uppers in
            let raw_cands =
              (if pure_low && lowers <> [] then
                 [join_terms ~poset (List.map (fun (a, _, _) -> a) lowers)]
               else []) @
              (if pure_up && uppers <> [] then
                 [meet_terms ~poset (List.map (fun (_, d, _) -> d) uppers)]
               else []) @
              (if not pure_low && avail_low <> [] then
                 [join_terms ~poset (List.map (fun (a, _, _) -> a) avail_low)]
               else []) @
              (if not pure_up && avail_up <> [] then
                 [meet_terms ~poset (List.map (fun (_, d, _) -> d) avail_up)]
               else []) @
              (if lowers = [] && uppers = [] then [Bot] else []) in
            let h_reqs = List.filter (fun a ->
                let hs = atom_hidden a in
                VarSet.cardinal hs = 1 && VarSet.mem h hs) var_reqs in
            List.find_map (fun t ->
                let t = normalize_term ~poset (lsubst_term lsb t) in
                if not (VarSet.subset (fvs_term t) scope_lat) then None
                else if h_reqs = [] then Some t
                else
                  let lsb' = VarMap.add h (t, dummy_loc) lsb in
                  if implies_cnj poset prem_st (List.map (lsubst_atom lsb') h_reqs)
                  then Some t
                  else None) raw_cands in
          match List.find_map (fun h -> Option.map (fun t -> h, t) (try_h h)) remaining with
          | None -> None
          | Some (h, t) ->
            let assigned' = VarMap.add h t assigned in
            let remaining' = List.filter ((<>) h) remaining in
            assign assigned' remaining' in
      match assign VarMap.empty hidden with
      | None -> None
      | Some assigned ->
        let lsb = VarMap.map (fun t -> t, dummy_loc) assigned in
        let inst = List.map (lsubst_atom lsb) var_reqs in
        if implies_cnj poset prem_st inst then
          Some (List.map (fun h -> h, VarMap.find h assigned) hidden)
        else None in
    match try_direct_witness () with
    | Some _ as ok -> ok
    | None ->
      (* Step 2: expand the semantically deduplicated witness pool to closure
         layer by layer over the finite distributive lattice, running the
         constraint search after each layer so small witnesses return
         immediately while multi-generator combinations are never missed. *)
      let scope_terms = List.map (fun v -> LVar v) (VarSet.elements scope_lat) in
      let k = poset_const_count poset in
      let decl_terms = List.init k (fun i -> Const (poset_name_of_id poset (i + 1))) in
      let visible_terms =
        List.filter (fun t -> VarSet.subset (fvs_term t) scope_lat)
          (subterms_of_formula (premise @ req)) in
      let direct_bounds = List.concat_map (fun h ->
          let _, lowers, uppers = split_edges_on_var poset h req_edges in
          let lo = List.filter_map (fun (a, _, _) ->
              if VarSet.subset (fvs_term a) scope_lat then Some a else None) lowers in
          let hi = List.filter_map (fun (_, d, _) ->
              if VarSet.subset (fvs_term d) scope_lat then Some d else None) uppers in
          (if lo <> [] then [join_terms ~poset lo] else []) @
          (if hi <> [] then [meet_terms ~poset hi] else [])) hidden in
      let rel_vars = VarSet.inter scope_lat (fvs_formula (premise @ req)) in
      let rel_consts =
        let tbl = Hashtbl.create 16 in
        let rec scan = function
          | Const s -> Hashtbl.replace tbl s ()
          | Join (a, b) | Meet (a, b) -> scan a; scan b
          | Bot | Top | LVar _ -> () in
        List.iter (function
            | Eq (a, b, _) | Leq (a, b, _) -> scan a; scan b) (premise @ req);
        Hashtbl.fold (fun s () acc -> Const s :: acc) tbl [] in
      let rel_basis = List.sort_uniq Stdlib.compare
          (List.map (fun v -> LVar v) (VarSet.elements rel_vars)
           @ rel_consts @ [Bot; Top] @ visible_terms @ direct_bounds) in
      let full_basis = List.sort_uniq Stdlib.compare
          (scope_terms @ decl_terms @ [Bot; Top] @ visible_terms @ direct_bounds) in
      let unary_for h =
        List.filter (fun a ->
            let hs = atom_hidden a in
            VarSet.cardinal hs = 1 && VarSet.mem h hs) var_reqs in
      let search_pool pool =
        let domains = List.map (fun h ->
            let ureqs = unary_for h in
            let dom =
              if ureqs = [] then pool
              else List.filter (fun t ->
                  let lsb = VarMap.singleton h (t, dummy_loc) in
                  implies_cnj poset prem_st (List.map (lsubst_atom lsb) ureqs)) pool in
            h, dom) hidden in
        if List.exists (fun (_, dom) -> dom = []) domains then None else
        let ordered =
          List.sort (fun (_, d1) (_, d2) -> compare (List.length d1) (List.length d2)) domains in
        let n = List.length ordered in
        let vars = Array.of_list (List.map fst ordered) in
        let doms = Array.of_list (List.map snd ordered) in
        let idx_of = Hashtbl.create n in
        Array.iteri (fun i h -> Hashtbl.replace idx_of h i) vars;
        let checks_at = Array.make n [] in
        List.iter (fun a ->
            let hs = atom_hidden a in
            if VarSet.cardinal hs >= 2 then (
              let max_i = VarSet.fold (fun h acc -> max acc (Hashtbl.find idx_of h)) hs 0 in
              checks_at.(max_i) <- a :: checks_at.(max_i))) var_reqs;
        let steps = ref 0 in
        let rec search i lsb =
          if i = n then Some lsb
          else if !steps >= search_steps then None
          else
            let h = vars.(i) in
            let checks = checks_at.(i) in
            let rec try_dom = function
              | [] -> None
              | _ when !steps >= search_steps -> None
              | t :: more ->
                incr steps;
                let lsb' = VarMap.add h (t, dummy_loc) lsb in
                let ok =
                  checks = [] ||
                  implies_cnj poset prem_st (List.map (lsubst_atom lsb') checks) in
                if not ok then try_dom more
                else match search (i + 1) lsb' with
                  | Some _ as ans -> ans
                  | None -> try_dom more in
            try_dom doms.(i) in
        match search 0 VarMap.empty with
        | None -> None
        | Some lsb ->
          Some (List.map (fun h -> h, fst (VarMap.find h lsb)) hidden) in
      (* Evaluate terms across up to 60 satisfying valuations of [D(poset) ∧ prem_st]
         as a sound necessary-condition hash key for O(1) semantic bucket lookup. *)
      let build_val_hash basis =
        let prem_atoms = state_formula prem_st in
        let all_vars =
          List.fold_left (fun acc t -> VarSet.union acc (fvs_term t))
            (fvs_formula prem_atoms) basis in
        let var_arr = Array.of_list (VarSet.elements all_vars) in
        let nv = Array.length var_arr in
        let nc = poset_const_count poset in
        let const_arr = Array.init nc (fun i -> i + 1) in
        let rec eval_val vmap cmap = function
          | Bot -> false
          | Top -> true
          | Const s ->
            (match poset_const_id poset s with
             | Some id -> cmap id
             | None -> false)
          | LVar v -> vmap v
          | Join (a, b) -> eval_val vmap cmap a || eval_val vmap cmap b
          | Meet (a, b) -> eval_val vmap cmap a && eval_val vmap cmap b in
        let holds_prem vmap cmap =
          List.for_all (function
              | Leq (a, b, _) -> (not (eval_val vmap cmap a)) || eval_val vmap cmap b
              | Eq (a, b, _) -> eval_val vmap cmap a = eval_val vmap cmap b) prem_atoms in
        let valid_consts cmap =
          let ok = ref true in
          for i = 0 to nc - 1 do
            let ci = const_arr.(i) in
            if cmap ci then
              for j = 0 to nc - 1 do
                let cj = const_arr.(j) in
                if poset_leq_id poset ci cj && not (cmap cj) then ok := false
              done
          done;
          !ok in
        let vals = ref [] in
        let add_val vmap cmap =
          if List.length !vals < 60 && valid_consts cmap && holds_prem vmap cmap then
            vals := (vmap, cmap) :: !vals in
        if nv + nc <= 6 then (
          let total = 1 lsl (nv + nc) in
          for mask = 0 to total - 1 do
            let vtbl = Hashtbl.create (nv + 1) in
            for i = 0 to nv - 1 do
              Hashtbl.replace vtbl var_arr.(i) ((mask lsr i) land 1 = 1)
            done;
            let ctbl = Hashtbl.create (nc + 1) in
            for j = 0 to nc - 1 do
              Hashtbl.replace ctbl const_arr.(j) ((mask lsr (nv + j)) land 1 = 1)
            done;
            let vmap v = Option.value (Hashtbl.find_opt vtbl v) ~default:false in
            let cmap id = Option.value (Hashtbl.find_opt ctbl id) ~default:false in
            add_val vmap cmap
          done)
        else (
          let try_c cmap =
            add_val (fun _ -> false) cmap;
            add_val (fun _ -> true) cmap;
            for i = 0 to nv - 1 do
              let vi = var_arr.(i) in
              add_val (fun v -> v = vi) cmap
            done in
          try_c (fun _ -> false);
          try_c (fun _ -> true);
          for j = 0 to nc - 1 do
            let cj = const_arr.(j) in
            try_c (fun id -> poset_leq_id poset cj id)
          done);
        let val_arr = Array.of_list (List.rev !vals) in
        let m = Array.length val_arr in
        let all_ones = if m = 0 then 0 else (1 lsl m) - 1 in
        let atom_mask f =
          let acc = ref 0 in
          for i = 0 to m - 1 do
            if f val_arr.(i) then acc := !acc lor (1 lsl i)
          done;
          !acc in
        let vmasks = Hashtbl.create (nv + 1) in
        Array.iter (fun v ->
            Hashtbl.replace vmasks v (atom_mask (fun (vmap, _) -> vmap v))) var_arr;
        let cmasks = Hashtbl.create (nc + 1) in
        Array.iter (fun id ->
            Hashtbl.replace cmasks id (atom_mask (fun (_, cmap) -> cmap id))) const_arr;
        let rec sig_of = function
          | Bot -> 0
          | Top -> all_ones
          | LVar v -> Option.value (Hashtbl.find_opt vmasks v) ~default:0
          | Const s ->
            (match poset_const_id poset s with
             | Some id -> Option.value (Hashtbl.find_opt cmasks id) ~default:0
             | None -> 0)
          | Join (a, b) -> sig_of a lor sig_of b
          | Meet (a, b) -> sig_of a land sig_of b in
        sig_of in
      let total_pool = ref 0 in
      let search_to_closure basis =
        let cap = pool_limit in
        if !total_pool >= cap then None else
        let sig_of = build_val_hash basis in
        let seen_norm = Hashtbl.create 64 in
        let buckets : (int, term list) Hashtbl.t = Hashtbl.create 64 in
        let add_unique pool_ref frontier_ref t =
          if !total_pool < cap then (
            let t = normalize_term ~poset t in
            if not (Hashtbl.mem seen_norm t) then (
              Hashtbl.add seen_norm t ();
              let s = sig_of t in
              let bucket = Option.value (Hashtbl.find_opt buckets s) ~default:[] in
              if not (List.exists (fun u ->
                  implies_atom poset prem_st (Eq (t, u, dummy_loc))) bucket) then (
                incr total_pool;
                on_pool_size !total_pool;
                Hashtbl.replace buckets s (t :: bucket);
                pool_ref := t :: !pool_ref;
                frontier_ref := t :: !frontier_ref))) in
        let pool_ref = ref [] in
        let frontier_ref = ref [] in
        List.iter (add_unique pool_ref frontier_ref) basis;
        let gens = List.rev !pool_ref in
        let rec close_with mk op_elems =
          let cur_pool = List.rev !pool_ref in
          match search_pool cur_pool with
          | Some _ as ok -> ok
          | None ->
            if !total_pool >= cap then None else
            let frontier = List.rev !frontier_ref in
            if frontier = [] then None
            else (
              frontier_ref := [];
              List.iter (fun t1 ->
                  if !total_pool < cap then
                    List.iter (fun t2 ->
                        if !total_pool < cap && t1 <> t2 then
                          add_unique pool_ref frontier_ref (mk t1 t2))
                      op_elems) frontier;
              if !frontier_ref = [] then None else close_with mk op_elems) in
        (* Phase A: meet-closure over generators. *)
        match close_with (fun a b -> Meet (a, b)) gens with
        | Some _ as ok -> ok
        | None ->
          if !total_pool >= cap then None else (
            (* Phase B: join-closure over the meet-semilattice. *)
            let meets = List.rev !pool_ref in
            frontier_ref := !pool_ref;
            close_with (fun a b -> Join (a, b)) meets) in
      match search_to_closure rel_basis with
      | Some _ as ok -> ok
      | None ->
        if !total_pool >= pool_limit
           || List.length full_basis = List.length rel_basis
        then None
        else search_to_closure full_basis

let state_vars st = fvs_formula (state_formula st)

let implies_projected ?(find_witness = fun poset ~premise ~scope ~hidden req ->
    find_witness poset ~premise ~scope ~hidden req) poset ~keep_vars st1 st2 =
  let f2 = state_formula st2 in
  if f2 = [] then true
  else
    let vars2 = fvs_formula f2 in
    let elim = VarSet.diff vars2 keep_vars in
    if VarSet.is_empty elim then implies_cnj poset st1 f2
    else
      let surviving, projected = project_exists poset ~vars:elim f2 in
      if surviving = [] then implies_cnj poset st1 projected
      else
        let scope =
          VarSet.diff (VarSet.union keep_vars (state_vars st1))
            (VarSet.of_list surviving) in
        Option.is_some
          (find_witness poset ~premise:(state_formula st1) ~scope
             ~hidden:surviving projected)

let specializes_rigid ?(find_witness = fun poset ~premise ~scope ~hidden req ->
    find_witness poset ~premise ~scope ~hidden req) poset ~is_rigid ~can_elim st1 cnj st2 =
  let cnj = List.filter (fun a -> not (implies_atom poset st1 a)) cnj in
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
      (* A visible alias f of rigid e must carry the dependency to g
         in e = f, f ≤ g. A direct obligation on f itself stays visible. *)
      let rigid_sources = lazy (
        VarSet.filter (fun v ->
            is_rigid v || List.exists (fun r ->
                implies_atom poset st1 (Eq (LVar v, r, dummy_loc)))
              rigid_in_st1)
          st1_vars) in
      let st1_subterms = subterms_of_formula st1_atoms in
      let witnessed st ~hidden req =
        if req = [] then true
        else if hidden = [] then implies_cnj poset st req
        else
          let hidden_set = VarSet.of_list hidden in
          let scope =
            VarSet.diff (VarSet.union (state_vars st) (fvs_formula req))
              hidden_set in
          Option.is_some
            (find_witness poset ~premise:(state_formula st) ~scope ~hidden req) in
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
                    (fun t -> implies_atom poset st1 (Eq (LVar a, t, dummy_loc)))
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
            List.filter (fun a -> not (implies_atom poset st1 a))
              (List.map (lsubst_atom lsb) atoms) in
      (* Projecting a fresh alias must leave its obligations on the
         restricted variable that the body equates it to. *)
      let subst_fresh_rigid ~is_fresh_ex ~is_restricted atoms =
        let avs = fvs_formula atoms in
        let fresh_in_atoms = VarSet.filter is_fresh_ex avs in
        let rest_in_atoms =
          List.map (fun v -> LVar v)
            (VarSet.elements (VarSet.filter is_restricted avs)) in
        if VarSet.is_empty fresh_in_atoms || rest_in_atoms = [] then atoms
        else
          match satisfiable poset atoms with
          | Left _ -> atoms
          | Right st_cnj ->
            let lsb =
              VarSet.fold (fun a acc ->
                  match List.find_opt (fun t ->
                      implies_atom poset st_cnj (Eq (LVar a, t, dummy_loc)))
                      rest_in_atoms with
                  | Some rep -> VarMap.add a (rep, dummy_loc) acc
                  | None -> acc)
                fresh_in_atoms VarMap.empty in
            if VarMap.is_empty lsb then atoms
            else
              List.filter (fun a -> not (implies_atom poset st1 a))
                (List.map (lsubst_atom lsb) atoms) in
      VarSet.exists (fun r ->
          let is_local_ex = can_elim r in
          let is_fresh_ex v = is_local_ex v && not (VarSet.mem v st1_vars) in
          let cnj_norm = subst_st1_aliases ~is_local_ex cnj in
          let restricted =
            if not (VarSet.exists (fun v -> is_local_ex v && VarSet.mem v st1_vars)
                      (fvs_formula cnj_norm)) then VarSet.empty
            else
              (* Walk the decomposed input edges from rigid sources so
                 transitive consequences through kept terms add no links. *)
              OrderClosure.restricted_vars ~rigid:(Lazy.force rigid_sources)
                ~is_local:is_local_ex ~fvs:fvs_atom st1_atoms in
          let is_restricted v =
            is_rigid v || (is_local_ex v && VarSet.mem v restricted) in
          let cnj_rig = subst_fresh_rigid ~is_fresh_ex ~is_restricted cnj_norm in
          let cnj_elim = VarSet.filter is_fresh_ex (fvs_formula cnj_rig) in
          let cnj_surv, cnj_proj =
            if VarSet.is_empty cnj_elim then [], cnj_rig
            else project_exists poset ~vars:cnj_elim cnj_rig in
          (* First ask whether the incoming state already supports the step.
             The second check can assume the visible obligations. A local that
             occurs in those obligations stays fixed for the second check. *)
          if witnessed st1 ~hidden:cnj_surv cnj_proj then false
          else
            let vis_atoms, rem_atoms =
              List.partition (fun a ->
                  not (VarSet.exists is_restricted (fvs_atom a)))
                cnj_proj in
            if vis_atoms = [] then true
            else
              let base_vis = satisfiable_exn poset ~state:st1 vis_atoms in
              let vis_vars = fvs_formula vis_atoms in
              let fresh_rem =
                List.filter (fun v ->
                    VarSet.mem v (fvs_formula rem_atoms)
                    && not (VarSet.mem v vis_vars))
                  cnj_surv in
              not (witnessed base_vis ~hidden:fresh_rem rem_atoms))
        rigid_vars
