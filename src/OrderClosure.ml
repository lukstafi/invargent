(** Located transitive-closure kernel and reusable [≤]/[=] closure engine.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)
open Defs

let transitive_cl edge_l =
  let edges = Hashtbl.create 8 in
  let nodes = Hashtbl.create 8 in
  List.iter
    (fun (t1, t2, loc) ->
       Hashtbl.replace nodes t1 (); Hashtbl.replace nodes t2 ();
       if not (Hashtbl.mem edges (t1, t2)) then
         Hashtbl.add edges (t1, t2) loc)
    edge_l;
  let add i j k =
    if not (Hashtbl.mem edges (i, j)) then
      let lc1 = Hashtbl.find edges (i, k)
      and lc2 = Hashtbl.find edges (k, j) in
      let lc = loc_union lc1 lc2 in
      Hashtbl.add edges (i, j) lc in
  Hashtbl.iter
    (fun k _ ->
       Hashtbl.iter
         (fun i _ ->
            Hashtbl.iter
              (fun j _ -> try add i j k with Not_found -> ())
              nodes) nodes) nodes;
  edges

module StrMap = Map.Make (String)

type poset_core = {
  elements : string array;
  index : int StrMap.t;
  leq : bool array array;
  chains : string list list;
}

let build_poset_core ?prev ~kind chains =
  let elems_rev = ref (match prev with
      | None -> []
      | Some p -> List.rev (Array.to_list p.elements)) in
  let index = ref (match prev with
      | None -> StrMap.empty
      | Some p -> p.index) in
  let intern name =
    match StrMap.find_opt name !index with
    | Some id -> id
    | None ->
      let id = 1 + List.length !elems_rev in
      elems_rev := name :: !elems_rev;
      index := StrMap.add name id !index;
      id in
  let chain_ids = List.map (List.map intern) chains in
  let elements = Array.of_list (List.rev !elems_rev) in
  let size = Array.length elements + 2 in
  let top = size - 1 in
  let leq = Array.make_matrix size size false in
  for i = 0 to size - 1 do
    leq.(i).(i) <- true;
    leq.(0).(i) <- true;
    leq.(i).(top) <- true
  done;
  (match prev with
   | None -> ()
   | Some p ->
     let k_old = Array.length p.elements in
     for i = 1 to k_old do
       for j = 1 to k_old do
         if p.leq.(i).(j) then leq.(i).(j) <- true
       done
     done);
  List.iter (fun ids ->
      let rec add = function
        | a :: (b :: _ as rest) ->
          leq.(a).(b) <- true;
          add rest
        | _ -> () in
      add ids) chain_ids;
  for k = 0 to size - 1 do
    for i = 0 to size - 1 do
      if leq.(i).(k) then
        for j = 0 to size - 1 do
          if leq.(k).(j) then leq.(i).(j) <- true
        done
    done
  done;
  let cycle = ref None in
  for i = 1 to top - 1 do
    for j = i + 1 to top - 1 do
      if !cycle = None && leq.(i).(j) && leq.(j).(i) then
        cycle := Some (elements.(i - 1), elements.(j - 1))
    done
  done;
  match !cycle with
  | Some (a, b) ->
    Error (Printf.sprintf "Cycle in %s declaration: %s and %s are mutually ≤" kind a b)
  | None ->
    let all_chains = match prev with
      | None -> chains
      | Some p -> p.chains @ chains in
    Ok { elements; index = !index; leq; chains = all_chains }

module type TERM = sig
  type t
  type poset

  val compare : t -> t -> int
  val bot : t
  val top : t
  val is_const : poset -> t -> int option
  val const_leq : poset -> int -> int -> bool
  val const_of_id : poset -> int -> t
  val const_count : poset -> int
  val describe : t -> string
end

module Make (T : TERM) = struct
  module TSet = Set.Make (struct
      type t = T.t
      let compare = T.compare
    end)

  type state = {
    poset : T.poset;
    nodes : T.t list;
    const_ids : int list;
    edges : (T.t * T.t, loc) Hashtbl.t;
  }

  let empty poset = {
    poset;
    nodes = [];
    const_ids = [];
    edges = Hashtbl.create 1;
  }

  let poset st = st.poset
  let nodes st = st.nodes
  let edges st =
    Hashtbl.fold (fun (u, v) lc acc -> (u, v, lc) :: acc) st.edges []

  let edge_loc st u v =
    match Hashtbl.find_opt st.edges (u, v) with
    | Some lc -> lc
    | None -> dummy_loc

  let close ?state poset new_edges =
    let base_edges = match state with
      | None -> []
      | Some st ->
        Hashtbl.fold (fun (u, v) lc acc -> (u, v, lc) :: acc) st.edges [] in
    let raw_edges = List.rev_append base_edges new_edges in
    (* Fast contradiction check on direct ground pairs before graph build. *)
    let rec check_direct acc node_set = function
      | [] -> Ok (acc, node_set)
      | (u, v, lc) :: rest ->
        let node_set = TSet.add u (TSet.add v node_set) in
        if T.compare u v = 0 || T.compare u T.bot = 0 || T.compare v T.top = 0 then
          check_direct acc node_set rest
        else
          match T.is_const poset u, T.is_const poset v with
          | Some c1, Some c2 ->
            if T.const_leq poset c1 c2 then check_direct acc node_set rest
            else
              Error (Printf.sprintf "Order contradiction: %s ≤ %s"
                       (T.describe u) (T.describe v), lc)
          | _ ->
            check_direct ((u, v, lc) :: acc) node_set rest in
    let base_nodes = match state with
      | None -> TSet.empty
      | Some st -> List.fold_left (fun s t -> TSet.add t s) TSet.empty st.nodes in
    match check_direct [] base_nodes raw_edges with
    | Error _ as err -> err
    | Ok ([], node_set) ->
      let nodes = TSet.elements node_set in
      let const_ids = List.filter_map (T.is_const poset) nodes in
      Ok { poset; nodes; const_ids; edges = Hashtbl.create 1 }
    | Ok (kept, node_set) ->
      let nodes = TSet.elements node_set in
      let const_terms = List.filter_map (fun t ->
          Option.map (fun id -> id, t) (T.is_const poset t)) nodes in
      (* Add declared constant-order edges among mentioned constants so
         chains like x ≤ A, B ≤ y with A ≤_P B derive x ≤ y. *)
      let const_edges = List.fold_left (fun acc (c1, t1) ->
          List.fold_left (fun acc (c2, t2) ->
              if c1 <> c2 && T.const_leq poset c1 c2 then
                (t1, t2, dummy_loc) :: acc
              else acc) acc const_terms) [] const_terms in
      let edges = transitive_cl (const_edges @ kept) in
      let contradiction = ref None in
      Hashtbl.iter (fun (u, v) lc ->
          if !contradiction = None then
            match T.is_const poset u, T.is_const poset v with
            | Some c1, Some c2 when not (T.const_leq poset c1 c2) ->
              contradiction := Some (Printf.sprintf "Order contradiction: %s ≤ %s"
                                       (T.describe u) (T.describe v), lc)
            | _ -> ()) edges;
      match !contradiction with
      | Some err -> Error err
      | None ->
        let const_ids = List.map fst const_terms in
        Ok { poset; nodes; const_ids; edges }

  let implies_leq st u v =
    if T.compare u v = 0 || T.compare u T.bot = 0 || T.compare v T.top = 0 then true
    else if Hashtbl.mem st.edges (u, v) then true
    else if Hashtbl.mem st.edges (u, T.bot) || Hashtbl.mem st.edges (T.top, v) then true
    else
      match T.is_const st.poset u, T.is_const st.poset v with
      | Some c1, Some c2 -> T.const_leq st.poset c1 c2
      | None, Some c2 ->
        List.exists (fun c1 ->
            T.const_leq st.poset c1 c2 &&
            let tc1 = T.const_of_id st.poset c1 in
            T.compare u tc1 = 0 || Hashtbl.mem st.edges (u, tc1))
          st.const_ids
      | Some c1, None ->
        List.exists (fun c2 ->
            T.const_leq st.poset c1 c2 &&
            let tc2 = T.const_of_id st.poset c2 in
            T.compare tc2 v = 0 || Hashtbl.mem st.edges (tc2, v))
          st.const_ids
      | None, None -> false

  let implies_eq st u v =
    implies_leq st u v && implies_leq st v u

  let equiv_classes st =
    let rec partition visited acc = function
      | [] -> List.rev acc
      | t :: rest ->
        if TSet.mem t visited then partition visited acc rest
        else
          let cls = t :: List.filter (fun u ->
              not (TSet.mem u visited) && T.compare t u <> 0 && implies_eq st t u)
              rest in
          let cls = List.sort T.compare cls in
          let visited = List.fold_left (fun s x -> TSet.add x s) visited cls in
          partition visited (cls :: acc) rest in
    partition TSet.empty [] st.nodes

  let prune_edges ?guard poset edges =
    let base = match guard with Some g -> g | None -> empty poset in
    let rec loop kept = function
      | [] -> List.rev kept
      | ((u, v, _) as e) :: rest ->
        if T.compare u v = 0 || T.compare u T.bot = 0 || T.compare v T.top = 0 then
          loop kept rest
        else
          let others = List.rev_append kept rest in
          let implied =
            match close ~state:base poset others with
            | Ok st -> implies_leq st u v
            | Error _ -> false in
          if implied then loop kept rest
          else loop (e :: kept) rest in
    loop [] edges

  let default_rep cls =
    match List.find_opt (fun t -> T.compare t T.bot = 0 || T.compare t T.top = 0) cls with
    | Some c -> c
    | None -> List.hd cls

  let project ~keep ?guard ?(choose_rep = default_rep) st =
    let poset = st.poset in
    let kept_vars = List.filter (fun t -> keep t && T.is_const poset t = None) st.nodes in
    let n_consts = T.const_count poset in
    (* Group kept variables into equivalence classes; attach any equivalent constant. *)
    let classes =
      let rec go visited acc = function
        | [] -> List.rev acc
        | v :: rest ->
          if TSet.mem v visited then go visited acc rest
          else
            let peers = v :: List.filter (fun w ->
                not (TSet.mem w visited) && T.compare v w <> 0 && implies_eq st v w)
                rest in
            let visited = List.fold_left (fun s x -> TSet.add x s) visited peers in
            let eq_const =
              let rec find_c id =
                if id >= n_consts then None
                else
                  let c = T.const_of_id poset id in
                  if implies_eq st v c then Some c else find_c (id + 1) in
              find_c 0 in
            let members = match eq_const with
              | Some c -> c :: peers
              | None -> peers in
            go visited (List.sort T.compare members :: acc) rest in
      go TSet.empty [] kept_vars in
    let reps_and_eqs = List.map (fun cls ->
        let rep = choose_rep cls in
        let eqs = List.filter_map (fun t ->
            if T.compare t rep = 0 then None
            else
              let lc = loc_union (edge_loc st t rep) (edge_loc st rep t) in
              Some (t, rep, lc)) cls in
        rep, eqs) classes in
    let reps = List.map fst reps_and_eqs in
    let eqs = List.concat_map snd reps_and_eqs in
    (* Non-constant representatives that still need inequality projection. *)
    let var_reps = List.filter (fun t -> T.is_const poset t = None) reps in
    (* Collect variable-variable and variable-constant inequalities from closure. *)
    let all_consts = List.init n_consts (T.const_of_id poset) in
    let cand_edges = ref [] in
    List.iter (fun u ->
        List.iter (fun v ->
            if T.compare u v <> 0 && implies_leq st u v then
              cand_edges := (u, v, edge_loc st u v) :: !cand_edges) var_reps;
        List.iter (fun c ->
            if T.compare c T.bot <> 0 && T.compare c T.top <> 0 then (
              if implies_leq st c u then
                cand_edges := (c, u, edge_loc st c u) :: !cand_edges;
              if implies_leq st u c then
                cand_edges := (u, c, edge_loc st u c) :: !cand_edges)) all_consts)
      var_reps;
    let eq_edges = List.concat_map (fun (u, v, lc) -> [(u, v, lc); (v, u, lc)]) eqs in
    let guard_with_eqs =
      let base = match guard with Some g -> g | None -> empty poset in
      match close ~state:base poset eq_edges with
      | Ok g -> g
      | Error _ -> base in
    let leqs = prune_edges ~guard:guard_with_eqs poset (List.rev !cand_edges) in
    let eqs = match guard with
      | None -> eqs
      | Some g -> List.filter (fun (u, v, _) -> not (implies_eq g u v)) eqs in
    eqs, leqs
end

let restricted_vars ~rigid ~is_local ~fvs atoms =
  let links =
    List.map (fun atom ->
        VarSet.filter (fun v -> VarSet.mem v rigid || is_local v) (fvs atom))
      atoms in
  let rec expand seen =
    let next =
      List.fold_left (fun acc link ->
          if VarSet.disjoint acc link then acc else VarSet.union acc link)
        seen links in
    if VarSet.cardinal next = VarSet.cardinal seen then seen
    else expand next in
  expand rigid

let rank_goal_candidates
    ?(normalize = fun t -> t)
    ~uni_v ~bvs ~nonparam_vars ~fvs ~is_ext ~term_size
    ~consts_above ~consts_below ~exact_weak_bonus
    ~implies_leq ~scope_ok ~is_taut ~pool (a, b) =
  let a = normalize a and b = normalize b in
  let pool = List.sort_uniq Stdlib.compare (a :: b :: pool) in
  let uppers_of_a = List.filter (fun u -> implies_leq a u) pool in
  let lowers_of_b = List.filter (fun v -> implies_leq v b) pool in
  let is_const t = VarSet.is_empty (fvs t) in
  let non_bvs_count ~uni t =
    VarSet.fold (fun x acc ->
        if VarSet.mem x bvs || uni_v x <> uni then acc else acc + 1) (fvs t) 0 in
  let nonparam_count t =
    VarSet.fold (fun x acc ->
        if VarSet.mem x nonparam_vars then acc + 1 else acc) (fvs t) 0 in
  let memoize_jump strict =
    let scores = Hashtbl.create 32 in
    fun t ->
      match Hashtbl.find_opt scores t with
      | Some score -> score
      | None ->
        let score = if strict t then 1 else 0 in
        Hashtbl.add scores t score;
        score in
  let upper_jump = memoize_jump (fun u -> not (implies_leq u a)) in
  let lower_jump = memoize_jump (fun v -> not (implies_leq b v)) in
  let score u v =
    let new_ext =
      (if is_ext u && u <> a then 1 else 0)
      + (if is_ext v && v <> b then 1 else 0) in
    let nb = non_bvs_count ~uni:false u + non_bvs_count ~uni:false v in
    (* An invariant can name an outside universal that [scope_ok] admits, as
       the index of a package opened around a local function. So it only breaks
       ties, and does not outrank a strict jump to a parameter. *)
    let outside = non_bvs_count ~uni:true u + non_bvs_count ~uni:true v in
    let np = nonparam_count u + nonparam_count v in
    (* Prefer equality-preserving rewrites of the goal ([u = a] and [v = b]
       under [implies_leq]) over strict inequality jumps ([a < u] or [v < b]),
       so recursive rotations do not over-strengthen [A ≤ v] into [u ≤ v]. *)
    let strict_jumps = upper_jump u + lower_jump v in
    let exact = if u = a && v = b then 0 else 1 in
    let ext = (if is_ext u then 1 else 0) + (if is_ext v then 1 else 0) in
    let kind = match is_const u, is_const v with
      | false, false -> 0
      | true, false | false, true -> 1
      | true, true -> 2 in
    (* Prefer smaller u (closer to a) and larger v (closer to b): weaker atom. *)
    let u_weak =
      if is_const u then -(consts_above u)
      else if u = a then -exact_weak_bonus else 0 in
    let v_weak =
      if is_const v then -(consts_below v)
      else if v = b then -exact_weak_bonus else 0 in
    (new_ext, nb, np, strict_jumps, outside, exact, ext, kind, u_weak + v_weak,
     term_size u + term_size v, Stdlib.compare u v) in
  let cands = ref [] in
  let seen_pairs = Hashtbl.create 32 in
  List.iter (fun u ->
      let nu = normalize u in
      List.iter (fun v ->
          let nv = normalize v in
          if not (Hashtbl.mem seen_pairs (nu, nv)) && scope_ok nu nv then (
            Hashtbl.add seen_pairs (nu, nv) ();
            if not (is_taut nu nv) then
              cands := (score nu nv, (nu, nv)) :: !cands))
        lowers_of_b) uppers_of_a;
  let sorted = List.sort (fun (s1, _) (s2, _) -> Stdlib.compare s1 s2) !cands in
  List.map snd sorted
