(** Definitions for the open-world distributive lattice sort in InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)
open Aux
open Defs

let sort = Lattice_sort

type term =
  | Bot
  | Top
  | Const of string
  | LVar of var_name
  | Join of term * term
  | Meet of term * term

type atom =
  | Eq of term * term * Defs.loc
  | Leq of term * term * Defs.loc

type formula = atom list

module StrMap = OrderClosure.StrMap

type poset = OrderClosure.poset_core

let poset_bot_id = 0
let poset_size (p : poset) = Array.length p.leq
let poset_const_count (p : poset) = Array.length p.elements
let poset_top_id (p : poset) = Array.length p.leq - 1
let poset_elements (p : poset) = Array.to_list p.elements
let poset_chains (p : poset) = p.chains
let poset_mem (p : poset) name = StrMap.mem name p.index

let poset_const_id (p : poset) name = StrMap.find_opt name p.index

let poset_term_const_id (p : poset) = function
  | Bot -> Some poset_bot_id
  | Top -> Some (poset_top_id p)
  | Const s -> poset_const_id p s
  | LVar _ | Join _ | Meet _ -> None

let poset_term_of_id (p : poset) id =
  if id = poset_bot_id then Bot
  else if id = poset_top_id p then Top
  else Const p.elements.(id - 1)

let poset_name_of_id (p : poset) id =
  if id = poset_bot_id then "⊥"
  else if id = poset_top_id p then "⊤"
  else p.elements.(id - 1)

let poset_leq_id (p : poset) i j = p.leq.(i).(j)

let poset_leq_term (p : poset) t1 t2 =
  match poset_term_const_id p t1, poset_term_const_id p t2 with
  | Some i, Some j -> p.leq.(i).(j)
  | _ -> t1 = t2

let poset_equal (p1 : poset) (p2 : poset) =
  p1.elements = p2.elements && p1.leq = p2.leq

let build_poset chains =
  OrderClosure.build_poset_core ~kind:"lattice" chains

let extend_poset (prev : poset) chains =
  match OrderClosure.build_poset_core ~prev ~kind:"lattice" chains with
  | Error _ as err -> err
  | Ok next ->
    let k_old = Array.length prev.elements in
    let violation = ref None in
    for i = 1 to k_old do
      for j = 1 to k_old do
        if !violation = None && i <> j && next.leq.(i).(j) && not prev.leq.(i).(j) then
          violation := Some (next.elements.(i - 1), next.elements.(j - 1))
      done
    done;
    match !violation with
    | Some (a, b) ->
      Error (Printf.sprintf
               "Lattice declaration relates earlier constants %s and %s" a b)
    | None -> Ok next

let empty_poset =
  match build_poset [] with
  | Ok p -> p
  | Error _ -> assert false

let active_lattice = ref empty_poset
let current_lattice () = !active_lattice
let set_lattice p = active_lattice := p
let reset_lattice () = active_lattice := empty_poset

let with_lattice p k =
  let saved = !active_lattice in
  active_lattice := p;
  Fun.protect ~finally:(fun () -> active_lattice := saved) k

let rec synt_leq poset t1 t2 =
  if t1 = t2 || t1 = Bot || t2 = Top then true
  else
    match t1, t2 with
    | Const a, Const b ->
      (match poset_const_id poset a, poset_const_id poset b with
       | Some i, Some j -> poset_leq_id poset i j
       | _ -> a = b)
    | Join (a, b), t -> synt_leq poset a t && synt_leq poset b t
    | t, Meet (a, b) -> synt_leq poset t a && synt_leq poset t b
    | Meet (a, b), t -> synt_leq poset a t || synt_leq poset b t
    | t, Join (a, b) -> synt_leq poset t a || synt_leq poset t b
    | _ -> false

let rec flatten_join acc = function
  | Join (a, b) -> flatten_join (flatten_join acc a) b
  | t -> t :: acc

let rec flatten_meet acc = function
  | Meet (a, b) -> flatten_meet (flatten_meet acc a) b
  | t -> t :: acc

let rec term_size = function
  | Bot | Top | Const _ | LVar _ -> 1
  | Join (a, b) | Meet (a, b) -> 1 + term_size a + term_size b

(* Keep a deterministic representative from [parts] under [absorbed_by].
   Sorting smaller terms first and folding incrementally avoids dropping every
   member when two structurally distinct operands absorb each other. *)
let filter_absorbed ~absorbed_by parts =
  let ordered = List.sort (fun a b ->
      let c = compare (term_size a) (term_size b) in
      if c <> 0 then c else Stdlib.compare a b) parts in
  let rec go kept = function
    | [] -> List.sort Stdlib.compare kept
    | x :: rest ->
      if List.exists (fun y -> absorbed_by x y) kept then go kept rest
      else
        let kept = List.filter (fun y -> not (absorbed_by y x)) kept in
        go (x :: kept) rest in
  go [] ordered

let rec normalize_term ?(poset = !active_lattice) = function
  | (Bot | Top | Const _ | LVar _) as t -> t
  | Join (a, b) ->
    let parts = List.concat_map (fun t -> flatten_join [] (normalize_term ~poset t)) [a; b] in
    if List.mem Top parts then Top
    else
      let parts = List.filter (fun t -> t <> Bot) parts in
      let parts = List.sort_uniq Stdlib.compare parts in
      (* Drop any term [x] absorbed by a kept term [y] with [x ≤ y]. *)
      let kept = filter_absorbed ~absorbed_by:(fun x y -> synt_leq poset x y) parts in
      (match kept with
       | [] -> Bot
       | [x] -> x
       | x :: xs -> List.fold_left (fun acc y -> Join (acc, y)) x xs)
  | Meet (a, b) ->
    let parts = List.concat_map (fun t -> flatten_meet [] (normalize_term ~poset t)) [a; b] in
    if List.mem Bot parts then Bot
    else
      let parts = List.filter (fun t -> t <> Top) parts in
      let parts = List.sort_uniq Stdlib.compare parts in
      (* Drop any term [x] absorbed by a kept term [y] with [y ≤ x]. *)
      let kept = filter_absorbed ~absorbed_by:(fun x y -> synt_leq poset y x) parts in
      (match kept with
       | [] -> Top
       | [x] -> x
       | x :: xs -> List.fold_left (fun acc y -> Meet (acc, y)) x xs)

let join_terms ?poset = function
  | [] -> Bot
  | t :: ts ->
    normalize_term ?poset (List.fold_left (fun acc x -> Join (acc, x)) t ts)

let meet_terms ?poset = function
  | [] -> Top
  | t :: ts ->
    normalize_term ?poset (List.fold_left (fun acc x -> Meet (acc, x)) t ts)

let rec fvs_term = function
  | Bot | Top | Const _ -> VarSet.empty
  | LVar v -> VarSet.singleton v
  | Join (a, b) | Meet (a, b) -> VarSet.union (fvs_term a) (fvs_term b)

let rec has_var_term v = function
  | Bot | Top | Const _ -> false
  | LVar v2 -> v = v2
  | Join (a, b) | Meet (a, b) -> has_var_term v a || has_var_term v b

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

let rec iter_term_vars f = function
  | Bot | Top | Const _ -> ()
  | LVar v -> f v
  | Join (a, b) | Meet (a, b) -> iter_term_vars f a; iter_term_vars f b

let iter_terms f = function
  | Eq (t1, t2, _) | Leq (t1, t2, _) -> f t1; f t2

let rec subst_term unbox sb = function
  | (Bot | Top | Const _) as c -> c
  | LVar v as t ->
    (try
       let t, lc = VarMap.find v sb in
       unbox v lc t
     with Not_found -> t)
  | Join (a, b) -> Join (subst_term unbox sb a, subst_term unbox sb b)
  | Meet (a, b) -> Meet (subst_term unbox sb a, subst_term unbox sb b)

let rec lsubst_term sb = function
  | (Bot | Top | Const _) as c -> c
  | LVar v as t ->
    (try fst (VarMap.find v sb)
     with Not_found -> t)
  | Join (a, b) -> Join (lsubst_term sb a, lsubst_term sb b)
  | Meet (a, b) -> Meet (lsubst_term sb a, lsubst_term sb b)

let rec hvsubst_term sb = function
  | (Bot | Top | Const _) as c -> c
  | LVar v as t ->
    (try LVar (VarMap.find v sb)
     with Not_found -> t)
  | Join (a, b) -> Join (hvsubst_term sb a, hvsubst_term sb b)
  | Meet (a, b) -> Meet (hvsubst_term sb a, hvsubst_term sb b)

let rec term_size = function
  | Bot | Top | Const _ | LVar _ -> 1
  | Join (a, b) | Meet (a, b) -> 1 + term_size a + term_size b

let subst_atom unbox sb = function
  | Eq (t1, t2, loc) ->
    Eq (subst_term unbox sb t1, subst_term unbox sb t2, loc)
  | Leq (t1, t2, loc) ->
    Leq (subst_term unbox sb t1, subst_term unbox sb t2, loc)

let lsubst_atom sb = function
  | Eq (t1, t2, loc) ->
    Eq (lsubst_term sb t1, lsubst_term sb t2, loc)
  | Leq (t1, t2, loc) ->
    Leq (lsubst_term sb t1, lsubst_term sb t2, loc)

let hvsubst_atom sb = function
  | Eq (t1, t2, loc) ->
    Eq (hvsubst_term sb t1, hvsubst_term sb t2, loc)
  | Leq (t1, t2, loc) ->
    Leq (hvsubst_term sb t1, hvsubst_term sb t2, loc)

let atom_size = function
  | Eq (t1, t2, _) | Leq (t1, t2, _) -> term_size t1 + term_size t2 + 1

let formula_size = List.fold_left (fun s a -> s + atom_size a) 0

let term_no_parens = function
  | Bot | Top | Const _ | LVar _ -> true
  | Join _ | Meet _ -> false

let taut_atom ?(poset = !active_lattice) = function
  | Eq (t1, t2, _) ->
    normalize_term ~poset t1 = normalize_term ~poset t2
  | Leq (t1, t2, _) ->
    synt_leq poset (normalize_term ~poset t1) (normalize_term ~poset t2)

open Format

(* Precedence: atom = 2, Meet = 1, Join = 0. *)
let rec pr_term_prec prec ppf = function
  | Bot -> fprintf ppf "⊥"
  | Top -> fprintf ppf "⊤"
  | Const s -> pp_print_string ppf s
  | LVar v -> pp_print_string ppf (var_str v)
  | Join (a, b) ->
    if prec > 0 then fprintf ppf "@[<2>(%a@ ⊔@ %a)@]" (pr_term_prec 0) a (pr_term_prec 0) b
    else fprintf ppf "@[<2>%a@ ⊔@ %a@]" (pr_term_prec 0) a (pr_term_prec 0) b
  | Meet (a, b) ->
    if prec > 1 then fprintf ppf "@[<2>(%a@ ⊓@ %a)@]" (pr_term_prec 1) a (pr_term_prec 1) b
    else fprintf ppf "@[<2>%a@ ⊓@ %a@]" (pr_term_prec 1) a (pr_term_prec 1) b

let pr_term ppf t = pr_term_prec 0 ppf t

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

let pr_lsubst ppf sb =
  pr_sep_list ";" (fun ppf (v, (t, _)) ->
      fprintf ppf "%s:=%a" (var_str v) pr_term t) ppf sb
