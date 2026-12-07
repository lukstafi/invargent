(** Definitions for the closed-world order sort in InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)
open Aux
open Defs

let sort = Order_sort

type term =
  | Bot
  | Top
  | Const of string
  | OVar of var_name

type atom =
  | Eq of term * term * Defs.loc
  | Leq of term * term * Defs.loc

type formula = atom list

module StrMap = Map.Make (String)

type poset = {
  elements : string array;
  index : int StrMap.t;
  leq : bool array array;
  is_lattice : bool;
  chains : string list list;
}

let poset_bot_id = 0
let poset_size p = Array.length p.leq
let poset_top_id p = Array.length p.leq - 1
let poset_is_lattice p = p.is_lattice
let poset_elements p = Array.to_list p.elements
let poset_chains p = p.chains
let poset_mem p name = StrMap.mem name p.index

let poset_const_id p name = StrMap.find_opt name p.index

let poset_term_const_id p = function
  | Bot -> Some poset_bot_id
  | Top -> Some (poset_top_id p)
  | Const s -> poset_const_id p s
  | OVar _ -> None

let poset_term_of_id p id =
  if id = poset_bot_id then Bot
  else if id = poset_top_id p then Top
  else Const p.elements.(id - 1)

let poset_name_of_id p id =
  if id = poset_bot_id then "⊥"
  else if id = poset_top_id p then "⊤"
  else p.elements.(id - 1)

let poset_leq_id p i j = p.leq.(i).(j)

let poset_leq_term p t1 t2 =
  match poset_term_const_id p t1, poset_term_const_id p t2 with
  | Some i, Some j -> p.leq.(i).(j)
  | _ -> t1 = t2

let poset_equal p1 p2 =
  p1.elements = p2.elements && p1.leq = p2.leq

let check_is_lattice leq size =
  let has_lub i j =
    let uppers = ref [] in
    for u = 0 to size - 1 do
      if leq.(i).(u) && leq.(j).(u) then uppers := u :: !uppers
    done;
    List.exists (fun m -> List.for_all (fun u -> leq.(m).(u)) !uppers) !uppers in
  let has_glb i j =
    let lowers = ref [] in
    for l = 0 to size - 1 do
      if leq.(l).(i) && leq.(l).(j) then lowers := l :: !lowers
    done;
    List.exists (fun m -> List.for_all (fun l -> leq.(l).(m)) !lowers) !lowers in
  let ok = ref true in
  for i = 0 to size - 1 do
    for j = i + 1 to size - 1 do
      if !ok && not (has_lub i j && has_glb i j) then ok := false
    done
  done;
  !ok

let build_poset chains =
  let elems_rev = ref [] in
  let index = ref StrMap.empty in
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
    leq.(poset_bot_id).(i) <- true;
    leq.(i).(top) <- true
  done;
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
    Error (Printf.sprintf "Cycle in order declaration: %s and %s are mutually ≤" a b)
  | None ->
    let is_lattice = check_is_lattice leq size in
    Ok { elements; index = !index; leq; is_lattice; chains }

let empty_poset =
  match build_poset [] with
  | Ok p -> p
  | Error _ -> assert false

let active_order = ref empty_poset
let current_order () = !active_order
let set_order p = active_order := p
let reset_order () = active_order := empty_poset

let with_order p k =
  let saved = !active_order in
  active_order := p;
  Fun.protect ~finally:(fun () -> active_order := saved) k

let fvs_term = function
  | Bot | Top | Const _ -> VarSet.empty
  | OVar v -> VarSet.singleton v

let has_var_term v = function
  | Bot | Top | Const _ -> false
  | OVar v2 -> v = v2

let fvs_atom = function
  | Eq (t1, t2, _) | Leq (t1, t2, _) ->
    VarSet.union (fvs_term t1) (fvs_term t2)

let prim_constr_var _ = None

let fvs_formula phi =
  List.fold_left VarSet.union VarSet.empty (List.map fvs_atom phi)

let atom_loc = function
  | Eq (_, _, lc) | Leq (_, _, lc) -> lc

let replace_loc_atom loc = function
  | Eq (t1, t2, _) -> Eq (t1, t2, loc)
  | Leq (t1, t2, _) -> Leq (t1, t2, loc)

let replace_loc loc = List.map (replace_loc_atom loc)

let eq_atom a1 a2 =
  match a1, a2 with
  | Leq (t1, t2, _), Leq (t3, t4, _) -> t1 = t3 && t2 = t4
  | Eq (t1, t2, _), Eq (t3, t4, _) ->
    (t1 = t3 && t2 = t4) || (t1 = t4 && t2 = t3)
  | _ -> false

let formula_inter cnj1 cnj2 =
  List.filter (fun a -> List.exists (eq_atom a) cnj2) cnj1

let subformula phi1 phi2 =
  List.for_all (fun a1 -> List.exists (eq_atom a1) phi2) phi1

let iter_term_vars f = function
  | Bot | Top | Const _ -> ()
  | OVar v -> f v

let iter_terms f = function
  | Eq (t1, t2, _) | Leq (t1, t2, _) -> f t1; f t2

let subst_term unbox sb = function
  | (Bot | Top | Const _) as c -> c
  | OVar v as t ->
    (try
       let t, lc = VarMap.find v sb in
       unbox v lc t
     with Not_found -> t)

let osubst_term sb = function
  | (Bot | Top | Const _) as c -> c
  | OVar v as t ->
    (try fst (VarMap.find v sb)
     with Not_found -> t)

let hvsubst_term sb = function
  | (Bot | Top | Const _) as c -> c
  | OVar v as t ->
    (try OVar (VarMap.find v sb)
     with Not_found -> t)

let term_size _ = 1

let subst_atom unbox sb = function
  | Eq (t1, t2, loc) ->
    Eq (subst_term unbox sb t1, subst_term unbox sb t2, loc)
  | Leq (t1, t2, loc) ->
    Leq (subst_term unbox sb t1, subst_term unbox sb t2, loc)

let osubst_atom sb = function
  | Eq (t1, t2, loc) ->
    Eq (osubst_term sb t1, osubst_term sb t2, loc)
  | Leq (t1, t2, loc) ->
    Leq (osubst_term sb t1, osubst_term sb t2, loc)

let hvsubst_atom sb = function
  | Eq (t1, t2, loc) ->
    Eq (hvsubst_term sb t1, hvsubst_term sb t2, loc)
  | Leq (t1, t2, loc) ->
    Leq (hvsubst_term sb t1, hvsubst_term sb t2, loc)

let atom_size = function
  | Eq (t1, t2, _) | Leq (t1, t2, _) -> term_size t1 + term_size t2 + 1

let formula_size = List.fold_left (fun s a -> s + atom_size a) 0

let term_no_parens _ = true

let taut_atom ?(poset = !active_order) = function
  | Eq (t1, t2, _) -> t1 = t2
  | Leq (Bot, _, _) | Leq (_, Top, _) -> true
  | Leq (t1, t2, _) ->
    t1 = t2 || poset_leq_term poset t1 t2

open Format

let pr_term ppf = function
  | Bot -> fprintf ppf "⊥"
  | Top -> fprintf ppf "⊤"
  | Const s -> pp_print_string ppf s
  | OVar v -> pp_print_string ppf (var_str v)

let pr_atom ppf = function
  | Eq (t1, t2, _) ->
    fprintf ppf "@[<2>%a@ =@ %a@]" pr_term t1 pr_term t2
  | Leq (t1, t2, _) ->
    fprintf ppf "@[<2>%a@ ≤@ %a@]" pr_term t1 pr_term t2

let pr_formula ppf atoms =
  pr_sep_list " ∧" pr_atom ppf atoms

let pr_chains ppf chains =
  let pr_chain ppf elems =
    pr_sep_list " ≤" pp_print_string ppf elems in
  pr_sep_list "," pr_chain ppf chains

let pr_osubst ppf sb =
  pr_sep_list ";" (fun ppf (v, (t, _)) ->
      fprintf ppf "%s:=%a" (var_str v) pr_term t) ppf sb
