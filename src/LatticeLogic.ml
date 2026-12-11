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

let collapse_atoms ?(bvs = VarSet.empty) ?q poset ?guard atoms =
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
        match satisfiable poset ~state:base_st others with
        | Right st -> implies_atom poset st a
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
