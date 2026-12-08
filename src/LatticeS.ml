(** Open-world distributive lattice sort operations for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

open Defs
open LatticeDefs
open Aux

let abd_fail_flag = ref false
let last_abd_semantic_states = ref 0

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

let reword_closure_error msg =
  let prefix = "Order contradiction:" in
  if String.starts_with ~prefix msg then
    "Lattice contradiction:"
    ^ String.sub msg (String.length prefix) (String.length msg - String.length prefix)
  else msg

let formula_loc_lat cnj =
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

let satisfiable ?poset ?(state = Empty) cnj =
  let poset = match poset, state with
    | Some p, _ -> p
    | None, Closed s -> s.poset
    | None, Empty -> current_lattice () in
  if state = Empty && cnj = [] then Right Empty else
  let new_edges = decompose_formula poset cnj in
  (* Fast direct check for [⊤ ≤ ⊥]. *)
  match List.find_opt (fun (s, t, _) -> s = Top && t = Bot) new_edges with
  | Some (_, _, lc) ->
    Left (Terms.Contradiction (Lattice_sort, "Lattice contradiction: ⊤ ≤ ⊥", None, lc))
  | None ->
    let base_cl, prev_edges, prev_pure = match state with
      | Empty -> None, [], true
      | Closed s -> Some s.cl, s.edges, s.pure_atomic in
    let all_edges = prev_edges @ new_edges in
    let pure_atomic = prev_pure && List.for_all is_pure_atomic_edge new_edges in
    match Cl.close ?state:base_cl poset new_edges with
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

let satisfiable_exn ?poset ?state cnj =
  match satisfiable ?poset ?state cnj with
  | Right st -> st
  | Left e -> raise e

let implies_leq_state poset st u v =
  let u = normalize_term ~poset u and v = normalize_term ~poset v in
  if synt_leq poset u v then true
  else
    match st with
    | Empty -> prop_implies_leq poset [] u v
    | Closed s ->
      if Cl.implies_leq s.cl u v then true
      else if s.pure_atomic &&
              (match u, v with
               | (Bot | Const _ | LVar _), (Top | Const _ | LVar _) -> true
               | _ -> false)
      then false
      else prop_implies_leq poset s.edges u v

let implies_atom ?poset st a =
  let poset = match poset, st with
    | Some p, _ -> p
    | None, Closed s -> s.poset
    | None, Empty -> current_lattice () in
  match a with
  | Leq (u, v, _) -> implies_leq_state poset st u v
  | Eq (u, v, _) ->
    implies_leq_state poset st u v && implies_leq_state poset st v u

let implies_cnj ?poset st cnj =
  List.for_all (implies_atom ?poset st) cnj

let equiv_formula ?(poset = current_lattice ()) ?(guard = []) f1 f2 =
  match satisfiable ~poset (guard @ f1), satisfiable ~poset (guard @ f2) with
  | Left _, Left _ -> true
  | Right s1, Right s2 ->
    implies_cnj ~poset s1 f2 && implies_cnj ~poset s2 f1
  | _ -> false

(* {2 Formula helpers} *)

let atoms_of_edges edges =
  List.map (fun (u, v, lc) -> Leq (u, v, lc)) edges

let state_formula = function
  | Empty -> []
  | Closed s -> atoms_of_edges s.edges

let collapse_atoms ?(bvs = VarSet.empty) ?q poset ?guard atoms =
  if atoms = [] then [] else
  let guard_atoms = match guard with None -> [] | Some g -> g in
  let base_st = match satisfiable ~poset guard_atoms with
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
    | Join _ | Meet _ -> 4 in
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
  let deduped = dedup_formula combined in
  let rec prune kept = function
    | [] -> List.rev kept
    | a :: rest ->
      let others = List.rev_append kept rest in
      let implied =
        match satisfiable ~poset ~state:base_st others with
        | Right st -> implies_atom ~poset st a
        | Left _ -> false in
      if implied then prune kept rest
      else prune (a :: kept) rest in
  prune [] deduped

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
  let st = match satisfiable ~poset (atoms_of_edges edges) with
    | Right st -> Some st | Left _ -> None in
  match st with
  | None -> None
  | Some st ->
    let candidates = List.filter_map (fun (s, t, _) ->
        if s = LVar z && not (has_var_term z t) then Some t
        else if t = LVar z && not (has_var_term z s) then Some s
        else None) edges in
    List.find_opt (fun r ->
        implies_atom ~poset st (Eq (LVar z, r, dummy_loc))) candidates

let resolve_var_edges poset z_free lowers uppers =
  let resolved = ref z_free in
  List.iter (fun (a, b, lc1) ->
      List.iter (fun (c, d, lc2) ->
          let lhs = meet_terms ~poset [a; c]
          and rhs = join_terms ~poset [b; d] in
          let lc = loc_union lc1 lc2 in
          resolved := decompose_leq poset lc lhs rhs @ !resolved)
        uppers) lowers;
  !resolved

let project_internal ~exact poset ~vars cnj =
  if cnj = [] then [], [] else (
  (* Check satisfiability first so contradictory formulas raise consistently. *)
  ignore (satisfiable_exn ~poset cnj);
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

let project_exists ?(poset = current_lattice ()) ~vars cnj =
  project_internal ~exact:true poset ~vars cnj

let project_consequences ?(poset = current_lattice ()) ~vars cnj =
  snd (project_internal ~exact:false poset ~vars cnj)

(* {2 Quantifier-scoped checks for [Invariants.split]} *)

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

let separate_subst q ?(avoid = VarSet.empty) ?(keep_uni = false)
    ?(no_csts = false) ?(keep = VarSet.empty) ?(bvs = VarSet.empty) ~apply cnj =
  if cnj = [] then VarMap.empty, VarMap.empty, [] else
  let poset = current_lattice () in
  match satisfiable ~poset cnj with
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
      List.find_opt (fun c -> implies_atom ~poset st (Eq (LVar v, c, dummy_loc))) const_terms in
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
              implies_atom ~poset st (Eq (LVar v, LVar w, dummy_loc))) rest in
          let visited = List.fold_left (fun s x -> VarSet.add x s) visited peers in
          partition visited (peers :: acc) rest in
    let classes = partition VarSet.empty [] all_vars in
    let loc_of_eq t1 t2 =
      match List.find_opt (function
          | Eq (a, b, _) | Leq (a, b, _) ->
            (a = t1 && b = t2) || (a = t2 && b = t1)) cnj with
      | Some a -> atom_loc a
      | None -> formula_loc_lat cnj in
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
          when implies_atom ~poset st (Leq (t, LVar v, lc)) -> Some (v, t, lc)
        | Leq (((Join _ | Meet _) as t), LVar v, lc)
          when implies_atom ~poset st (Leq (LVar v, t, lc)) -> Some (v, t, lc)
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
        let kept_st = match satisfiable ~poset (sb_eqs @ kept) with
          | Right s -> Some s | Left _ -> None in
        let extra = List.filter (fun eq ->
            match kept_st with
            | Some s -> not (implies_atom ~poset s eq)
            | None -> true) (List.rev !kept_eqs) in
        dedup_formula (kept @ extra) in
    !sb, !lsb, residual

let prune_redundant _q ?localvs ?guard ~initstep:_ cnj =
  if cnj = [] then [] else
  let poset = current_lattice () in
  let guard_st = match guard with
    | None | Some [] -> Empty
    | Some g ->
      match satisfiable ~poset g with
      | Right st -> st
      | Left _ -> Empty in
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
    if prop_implies_leq poset [] (Const (poset_name_of_id poset i)) t then incr cnt
  done;
  !cnt

let consts_above_term poset t =
  let k = poset_const_count poset in
  let cnt = ref 0 in
  for i = 1 to k do
    if prop_implies_leq poset [] t (Const (poset_name_of_id poset i)) then incr cnt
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

let rec subterms_of_term acc = function
  | (Bot | Top | Const _ | LVar _) as t -> t :: acc
  | (Join (a, b) | Meet (a, b)) as t ->
    subterms_of_term (subterms_of_term (t :: acc) a) b

let subterms_of_formula phi =
  let acc = ref [] in
  List.iter (fun a -> iter_terms (fun t -> acc := subterms_of_term !acc t) a) phi;
  List.sort_uniq Stdlib.compare !acc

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
          (quantifier_consequences args.q args.poset Empty (state_formula st_ans)) in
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
    let pool = List.sort_uniq Stdlib.compare
        (a :: b :: branch_terms @ bvs_terms @ const_terms) in
    let uppers_of_a = List.filter (fun u -> implies_leq_state poset prem_st a u) pool in
    let lowers_of_b = List.filter (fun v -> implies_leq_state poset prem_st v b) pool in
    let is_const t = VarSet.is_empty (fvs_term t) in
    let is_ext = function Bot | Top -> true | _ -> false in
    let non_bvs_count t =
      VarSet.fold (fun x acc ->
          if VarSet.mem x args.bvs then acc else acc + 1) (fvs_term t) 0 in
    let nonparam_count t =
      VarSet.fold (fun x acc ->
          if VarSet.mem x args.nonparam_vars then acc else acc) (fvs_term t) 0 in
    let score u v =
      let new_ext =
        (if is_ext u && u <> a then 1 else 0)
        + (if is_ext v && v <> b then 1 else 0) in
      let nb = non_bvs_count u + non_bvs_count v in
      let np = nonparam_count u + nonparam_count v in
      (* Prefer equality-preserving rewrites of the goal ([u = a] and [v = b]
         under [prem_st]) over strict inequality jumps ([a < u] or [v < b]),
         so recursive branches do not over-strengthen [A ≤ e2] into [e1 ≤ e2]. *)
      let strict_jumps =
        (if implies_leq_state poset prem_st u a then 0 else 1)
        + (if implies_leq_state poset prem_st b v then 0 else 1) in
      let exact = if u = a && v = b then 0 else 1 in
      let ext = (if is_ext u then 1 else 0) + (if is_ext v then 1 else 0) in
      let kind = match is_const u, is_const v with
        | false, false -> 0
        | true, false | false, true -> 1
        | true, true -> 2 in
      let u_weak =
        if is_const u then - (consts_above_term poset u)
        else if u = a then -(k + 2) else 0 in
      let v_weak =
        if is_const v then - (consts_below_term poset v)
        else if v = b then -(k + 2) else 0 in
      let has_nb = if nb > 0 then 1 else 0 in
      (new_ext, has_nb, np, strict_jumps, exact, nb, ext, kind, u_weak + v_weak,
       term_size u + term_size v, Stdlib.compare u v) in
    let cands = ref [] in
    let seen_pairs = Hashtbl.create 32 in
    List.iter (fun u ->
        let nu = normalize_term ~poset u in
        List.iter (fun v ->
            let nv = normalize_term ~poset v in
            if not (Hashtbl.mem seen_pairs (nu, nv))
               && scope_ok_atom args.q ~bvs:args.bvs ~upward_of:args.upward_of nu nv then (
              Hashtbl.add seen_pairs (nu, nv) ();
              let atom = Leq (nu, nv, lc) in
              if not (taut_atom ~poset atom) then
                cands := (score nu nv, atom) :: !cands)) lowers_of_b) uppers_of_a;
    let sorted = List.sort (fun (s1, _) (s2, _) -> compare s1 s2) !cands in
    List.map snd sorted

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

let witness_pool_limit = ref 256
let witness_search_steps = ref 4096
let last_witness_pool_size = ref 0

let find_witness ?(poset = current_lattice ()) ~premise ~scope ~hidden req =
  last_witness_pool_size := 0;
  if hidden = [] then Some [] else
  match satisfiable ~poset premise with
  | Left _ ->
    (* Under an inconsistent premise any constant witness is vacuously valid. *)
    Some (List.map (fun h -> h, Bot) hidden)
  | Right prem_st ->
    let hidden_set = VarSet.of_list hidden in
    let atom_hidden a = VarSet.inter (fvs_atom a) hidden_set in
    let const_reqs, var_reqs =
      List.partition (fun a -> VarSet.is_empty (atom_hidden a)) req in
    if not (implies_cnj ~poset prem_st const_reqs) then None else
    (* Early exit: if [premise ∧ req] is unsatisfiable with [hidden] free,
       no lattice term witness can exist. *)
    if not (is_right (satisfiable ~poset ~state:prem_st var_reqs)) then None else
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
                  if implies_cnj ~poset prem_st (List.map (lsubst_atom lsb') h_reqs)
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
        if implies_cnj ~poset prem_st inst then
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
                  implies_cnj ~poset prem_st (List.map (lsubst_atom lsb) ureqs)) pool in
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
          else if !steps >= !witness_search_steps then None
          else
            let h = vars.(i) in
            let checks = checks_at.(i) in
            let rec try_dom = function
              | [] -> None
              | _ when !steps >= !witness_search_steps -> None
              | t :: more ->
                incr steps;
                let lsb' = VarMap.add h (t, dummy_loc) lsb in
                let ok =
                  checks = [] ||
                  implies_cnj ~poset prem_st (List.map (lsubst_atom lsb') checks) in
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
      (* Close [basis] in two distributive-normal-form phases (meet-closure
         over generators, then join-closure over the meet-semilattice), running
         [search_pool] after each layer and stopping cleanly once the shared
         pool budget [!witness_pool_limit] is reached. *)
      let total_pool = ref 0 in
      let search_to_closure basis =
        let cap = !witness_pool_limit in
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
                  implies_atom ~poset prem_st (Eq (t, u, dummy_loc))) bucket) then (
                incr total_pool;
                last_witness_pool_size := !total_pool;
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
        if !total_pool >= !witness_pool_limit
           || List.length full_basis = List.length rel_basis
        then None
        else search_to_closure full_basis
