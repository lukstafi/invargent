(** Stateless row algebra and Fourier-Motzkin elimination kernel for
    [Invargent_search] (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013 *)

open Defs
open NumDefs
open Num
open Aux

let is_linear_atom = function
  | Eq _ | Leq _ -> true
  | Opti _ | Subopti _ -> false

let linear_atoms = List.filter is_linear_atom

let num_of = function
  | Terms.Alien (Terms.Num_term t) -> t
  | Terms.TVar v when is_numeric_sort (var_sort v) -> Lin (1, 1, v)
  | _ -> assert false

let sort_formula = List.map
    Terms.(function
        | Eqty (t1, t2, loc) ->
          Eq (num_of t1, num_of t2, loc)
        | A (Num_atom a) -> a
        | _ -> assert false)

let formula_of_sort = List.map Terms.(fun a -> A (Num_atom a))

let sort_of_assoc sb =
  List.map
    (fun (v, (t, lc)) -> Eq (Lin (1,1,v), num_of t, lc))
    sb
let sort_of_subst sb = sort_of_assoc (varmap_to_assoc sb)

(* FIXME: or *)
    (*Terms.(function
        | Eq (t1, t2, loc) ->
          Eqty (Alien (Num_term t1), Alien (Num_term t2), loc)
        | a -> A (Num_atom a))*)

(* Which limit a check reached. *)
type size_limit = NumDefs.size_limit =
  | Expansion
  | Rows
  | Enumeration
  | Unbounded

(* Raised by a check given [max_rows] once its derived rows, polynomial
   expansions, or extremum branch visits exceed their budget. It is not a
   verdict: the formula may be satisfiable or not. *)
exception Projection_limit = NumDefs.Projection_limit
exception Nonlinear_elimination

let solver_size_limit_msg = NumDefs.solver_size_limit_msg

let (!/) i = num_of_int i
type factor = (Mon.t * int) list * int
type mon = V of Mon.t | P of Mon.t * factor list

let variable v = Lin (1, 1, v)

let factor_term (terms, c) =
  let term = function
    | [v], k -> Lin (k, 1, v)
    | m, k ->
      let vars = List.map variable m in
      Mul (if k = 1 then vars else Cst (k, 1) :: vars) in
  let ts = List.map term terms in
  Add (if c = 0 then ts else Cst (c, 1) :: ts)

let product_terms m fs = List.map variable m @ List.map factor_term fs

module Coord = struct
  type t = mon
  let of_var v = V [v]
  let of_vars = function
    | [] -> invalid_arg "Coord.of_vars"
    | vs -> V (List.sort compare vs)
  let as_var = function V m -> Mon.as_var m | P _ -> None
  let var_list = function
    | V m -> m
    | P (m, fs) -> m @ List.concat_map (fun (ts, _) -> List.concat_map fst ts) fs
  let vars m = vars_of_list (var_list m)
  let has_var v m = List.mem v (var_list m)
  let degree = function
    | V m -> Mon.degree m
    | P (m, fs) ->
      List.fold_left (fun d (ts, _) ->
          d + List.fold_left (fun n (u, _) -> max n (Mon.degree u)) 0 ts)
        (Mon.degree m) fs
  let is_nonlin = function V m -> Mon.is_nonlin m | P _ -> true
  let is_int m = Mon.is_int (var_list m)
  let compare a b = match a, b with
    | V m, V n -> Mon.compare m n
    | _ -> Stdlib.compare a b
  let pr ppf = function
    | V m -> Mon.pr ppf m
    | P (m, fs) -> pr_term ppf (Mul (product_terms m fs))
  let eval values =
    let mon = List.fold_left (fun p v -> p */ VarMap.find v values) !/1 in
    function
    | V m -> mon m
    | P (m, fs) ->
      List.fold_left (fun p (ts, c) ->
          p */ List.fold_left (fun a (u, k) -> a +/ !/k */ mon u) !/c ts)
        (mon m) fs
end

module MonMap = Map.Make (Coord)
type w = (mon * num) list * num * loc
type w_subst = w MonMap.t

let mon_min_var cmp_v m = List.hd (List.sort cmp_v (Coord.var_list m))

let cmp_mon cmp_v m1 m2 =
  match m1, m2 with
  | V [v1], V [v2] -> cmp_v v1 v2
  | _ ->
    let s1 = List.sort cmp_v (Coord.var_list m1)
    and s2 = List.sort cmp_v (Coord.var_list m2) in
    let c = cmp_v (List.hd s1) (List.hd s2) in
    if c <> 0 then c
    else
      let d = Stdlib.compare (Coord.degree m2) (Coord.degree m1) in
      if d <> 0 then d
      else
        let rec lex = function
          | [], [] -> Coord.compare m1 m2
          | [], _ -> -1
          | _, [] -> 1
          | v1 :: t1, v2 :: t2 ->
            let c = cmp_v v1 v2 in
            if c <> 0 then c else lex (t1, t2) in
        lex (s1, s2)

let monmap_to_assoc m = MonMap.bindings m
let monmap_of_assoc l =
  List.fold_left (fun acc (k, v) -> MonMap.add k v acc) MonMap.empty l
let monmap_merge sb1 sb2 = MonMap.union (fun _ v1 _ -> Some v1) sb1 sb2
(* Match [Defs.concat_varmap]: reversing each block preserves the order
   of bounds in the golden signatures. *)
let concat_monmap f m =
  MonMap.fold (fun k v acc -> List.rev_append (f k v) acc) m []

let mon_has_any vars m = List.exists (fun v -> VarSet.mem v vars) (Coord.var_list m)
let mon_all_in vars m = List.for_all (fun v -> VarSet.mem v vars) (Coord.var_list m)
let w_has_nonlinear (mons, _, _) =
  List.exists (fun (m, _) -> Coord.is_nonlin m) mons

let w_size (vars, cst, _) =
  (if cst =/ !/0 then 0 else 1) +
    List.fold_left
      (fun acc (_, coef) -> if coef =/ !/0 then acc else acc + 1) 0 vars


let compare_comb vars1 vars2 =
  let rec loop = function
    | [], [] -> 0
    | [], _ -> -1
    | _, [] -> 1
    | (m1, k1)::vars1, (m2, k2)::vars2 ->
      let c = Coord.compare m1 m2 in
      if c <> 0 then c
      else
        let c = compare_num k1 k2 in
        if c <> 0 then c
        else loop (vars1, vars2) in
  loop (vars1, vars2)

(* Assumes [vars1] and [vars2] are in the same order. *)
let compare_w (vars1, cst1, _) (vars2, cst2, _) =
  let c = compare_num cst1 cst2 in
  if c <> 0 then c
  else compare_comb vars1 vars2

module WSet = Set.Make (struct type t = w let compare = compare_w end)
module WPairMap = Map.Make (struct
    type t = w * w
    let compare (a1, b1) (a2, b2) =
      let c = compare_w a1 a2 in
      if c <> 0 then c else compare_w b1 b2
  end)

(* Order only the keys. The first pair supplies the arm order and source
   spans, while duplicate pairs can contribute more calls to a diagnostic. *)
let dedup_extrema = function
  | [] | [_] as pairs -> pairs
  | pairs ->
    let merge_guards ((mons, cst, loc) as arm) (_, _, other_loc) =
      if other_loc.call_guards = [] then arm
      else
        let call_guards = (loc_union loc other_loc).call_guards in
        if call_guards = loc.call_guards then arm
        else mons, cst, { loc with call_guards } in
    let rec keep seen acc = function
      | [] -> List.rev_map (!) acc
      | ((a, b) as pair) :: rest ->
        let key = if compare_w a b <= 0 then pair else b, a in
        match WPairMap.find_opt key seen with
        | None ->
          let retained = ref pair in
          keep (WPairMap.add key retained seen) (retained :: acc) rest
        | Some retained ->
          let first, second = !retained in
          let a, b = if compare_w first a = 0 then a, b else b, a in
          let first' = merge_guards first a and second' = merge_guards second b in
          if first' != first || second' != second then retained := first', second';
          keep seen acc rest in
    keep WPairMap.empty [] pairs

let add_to_wset l ws = List.fold_right WSet.add l ws
let wset_of_list l = List.fold_right WSet.add l WSet.empty
let wset_of_map f l =
  List.fold_left (fun acc x -> WSet.union acc (f x)) WSet.empty l  
let wset_map f ws =
  WSet.fold (fun w ws -> WSet.add (f w) ws) ws WSet.empty
let wset_map_to_list f ws =
  WSet.fold (fun w ws -> f w :: ws) ws []
let wset_partition_map f ws =
  WSet.fold (fun w (wl, wr) ->
      match f w with
      | Left l -> l::wl, wr
      | Right r -> wl, r::wr)
    ws ([], [])

module CombMap = Map.Make (struct type t = (mon * num) list
                           let compare = compare_comb end)
module CombPairMap = Map.Make (struct
    type t = (mon * num) list * (mon * num) list
    let compare (a1, b1) (a2, b2) =
      let c = compare_comb a1 a2 in
      if c <> 0 then c else compare_comb b1 b2
  end)
type affine = (num * loc) CombMap.t
let affine_to_ineqn af =
  CombMap.fold (fun vars (cst, lc) acc -> (vars, cst, lc)::acc)
    af []
let affine_add ~is_lhs (vars, cst, lc) af =
  try
    let cst', _ = CombMap.find vars af in
    let cmp = if is_lhs then (</) else (>/) in
    if cmp cst' cst then CombMap.add vars (cst, lc) af else af
  with Not_found -> CombMap.add vars (cst, lc) af
let affine_mem ~is_lhs (vars, cst, _) af =
  try
    let cst', _ = CombMap.find vars af in
    if is_lhs then cst' >=/ cst else cst' <=/ cst
  with Not_found -> false
let affine_empty = CombMap.empty
let affine_partition_map f af =
  CombMap.fold (fun vars (cst, lc) (wl, wr) ->
      match f (vars, cst, lc) with
      | Left l -> l::wl, wr
      | Right r -> wl, r::wr)
    af ([], [])
let affine_union ~is_lhs af1 af2 =
  let cmp = if is_lhs then (</) else (>/) in
  CombMap.merge
    (fun vars b1 b2 ->
       match b1, b2 with
       | None, None -> None
       | Some _, None -> b1
       | None, Some _ -> b2
       | Some (cst1, _), Some (cst2, _) ->
         if cmp cst1 cst2 then b2 else b1)
    af1 af2
let affine_of_list ~is_lhs ineqn =
  List.fold_left (fun acc w -> affine_add ~is_lhs w acc) affine_empty ineqn
let affine_map ~is_lhs f af =
  let ineqn = affine_to_ineqn af in
  affine_of_list ~is_lhs (List.map f ineqn)
let affine_map_to_list f af =
  CombMap.fold (fun vars (cst, lc) ws -> f (vars, cst, lc) :: ws) af []
let add_to_affine ~is_lhs l af =
  List.fold_right (affine_add ~is_lhs) l af
let affine_exists f af =
  CombMap.exists (fun vars (cst, lc) -> f (vars, cst, lc)) af

type ineqs = (affine * affine) MonMap.t
type optis = (w * w) list
type suboptis = (w * w) list

let pr_vnum ppf (m, n) =
  Format.fprintf ppf "%s*%a" (string_of_num n) Coord.pr m

let pr_w ppf (vs, cst, _ : w) =
  if vs = [] then Format.fprintf ppf "%s" (string_of_num cst)
  else Format.fprintf ppf "@[<2>%a@ +@ %s@]"
    (pr_sep_list "+" pr_vnum) vs (string_of_num cst)

let pr_sw ppf (m, w) =
  Format.fprintf ppf "@[<2>%a@ =@ %a@]" Coord.pr m pr_w w

let pr_w_subst ppf sb =
  Format.fprintf ppf "@[<2>%a@]" (pr_sep_list "," pr_sw)
    (monmap_to_assoc sb)

let pr_ineq ppf (m, (wl, wr)) =
  let wl = affine_to_ineqn wl
  and wr = affine_to_ineqn wr in
  Format.fprintf ppf "@[<2>[%a]@ ≤@ %a@ ≤@ [%a]@]"
    (pr_sep_list ";" pr_w) wl Coord.pr m
    (pr_sep_list ";" pr_w) wr

let pr_ineqs ppf (ineqs : ineqs) =
  pr_sep_list "," pr_ineq ppf (monmap_to_assoc ineqs)

let pr_hineqs ppf ineqs =
  pr_sep_list "," pr_ineq ppf (hashtbl_to_assoc ineqs)

let pr_opti ppf (w1, w2) =
  Format.fprintf ppf "@[<2>opti(%a,@ %a)@]" pr_w w1 pr_w w2

let pr_optis ppf (optis : optis) =
  pr_sep_list "," pr_opti ppf optis

let pr_subopti ppf (w1, w2) =
  Format.fprintf ppf "@[<2>subopti(%a,@ %a)@]" pr_w w1 pr_w w2

let pr_suboptis ppf (suboptis : suboptis) =
  pr_sep_list "," pr_subopti ppf suboptis

let pr_ans ppf (eqs, ineqs) =
  Format.fprintf ppf "%a@ ∧@ %a" pr_w_subst eqs pr_ineqs ineqs

let pr_state ppf (eqs, ineqs, optis, suboptis) =
  Format.fprintf ppf "%a@ ∧@ %a@ ∧@ %a@ ∧@ %a" pr_w_subst eqs
    pr_ineqs ineqs pr_optis optis pr_suboptis suboptis

let pr_eq ppf w = Format.fprintf ppf "%a@ = 0" pr_w w
let pr_ineq ppf w = Format.fprintf ppf "%a@ ≤ 0" pr_w w
let pr_eqn ppf eqn =
  pr_sep_list "," pr_eq ppf eqn
let pr_ineqn ppf ineqn =
  pr_sep_list "," pr_ineq ppf ineqn
let pr_eqnineqn ppf (eqn, ineqn) =
  Format.fprintf ppf "%a@ ∧@ %a" pr_eqn eqn pr_ineqn ineqn
let pr_sep_br ppf (_, (d_eqn, d_ineqn), (c_eqn, c_ineqn, c_optis, c_suboptis)) =
    Format.fprintf ppf "@[<2>%a,@ %a@ ⟹@ %a,@ %a,@ %a,@ %a@]"
    pr_eqn d_eqn pr_ineqn d_ineqn
    pr_eqn c_eqn pr_ineqn c_ineqn
    pr_optis c_optis pr_suboptis c_suboptis

let pr_br2 ppf (prem, concl) =
    Format.fprintf ppf "@[<2>%a@ ⟹@ %a@]"
    pr_formula prem pr_formula concl
let pr_br4 ppf (_, _, prem, concl) =
    Format.fprintf ppf "@[<2>%a@ ⟹@ %a@]"
    pr_formula prem pr_formula concl

type w_atom =
    Eq_w of w | Leq_w of w | Opti_w of (w * w) | Subopti_w of (w * w)  

let pr_w_atom ppf = function
  | Eq_w w -> Format.fprintf ppf "%a=0" pr_w w
  | Leq_w w -> Format.fprintf ppf "%a≤0" pr_w w
  | Opti_w (w1, w2) -> Format.fprintf ppf "opti(%a,%a)" pr_w w1 pr_w w2
  | Subopti_w (w1, w2) -> Format.fprintf ppf "subopti(%a,%a)" pr_w w1 pr_w w2

let pr_w_formula ppf atoms =
  pr_sep_list " ∧" pr_w_atom ppf atoms


(* A substituted row often has a zero constant or unit coefficients.
   Sending these products through [Num] normalizes a ratio at each use. *)
let scale_coeff c k =
  match c, k with
  | Int 0, _ | _, Int 0 -> Int 0
  | Int 1, _ -> k
  | _, Int 1 -> c
  | Int (-1), _ -> minus_num k
  | _, Int (-1) -> minus_num c
  | _ -> c */ k

let add_const a b =
  match a, b with
  | Int 0, _ -> b
  | _, Int 0 -> a
  | _ -> a +/ b

let mult c (vars, cst, loc as w) =
  match c with
  | Int 1 -> w
  | _ -> List.map (fun (v, k) -> v, scale_coeff c k) vars, scale_coeff c cst, loc

exception Unsorted_row of string

let rec sorted_mons cmp_m = function
  | [] | [_] -> true
  | (m1, _) :: ((m2, _) :: _ as rest) -> cmp_m m1 m2 < 0 && sorted_mons cmp_m rest

(* Each caller guards this with [BuildProfile.check_rows], a constant that
   lets a release build drop the whole check. *)
let require_sorted ~cmp_m user mons rows =
  if not (sorted_mons cmp_m mons) then
    raise (Unsorted_row (Format.asprintf
        "%s: a row is not sorted by the given variable order:@ %a" user
        (pr_sep_list ";" pr_w) rows))

(* Both rows must be sorted by [cmp_v], as [norm_w] leaves them. A row sorted
   by another order would leave terms uncancelled. *)
let sum_w ~cmp_v (vars1, cst1, loc1 as w1) (vars2, cst2, loc2 as w2) =
  let loc = loc_union loc1 loc2 in
  let cmp_m = cmp_mon cmp_v in
  let cmp (x,_) (y,_) = cmp_m x y in
  let vars = union_merge cmp
      (fun (v1,k1) (v2,k2) ->
         if v1<>v2 then Format.printf
             "sum_w: order mism:@ w1=%a@ w2=%a@\n%!" pr_w w1 pr_w w2;
         assert (v1=v2); v1, k1+/k2)
      vars1 vars2 in
  (* The merge keeps the order of each row, so its result is sorted only if
     both rows are. *)
  if BuildProfile.check_rows then require_sorted ~cmp_m "sum_w" vars [w1; w2];
  let vars =
    List.filter (fun (_,k) -> k <>/ !/0) vars in
  vars, add_const cst1 cst2, loc

let norm_w ~cmp_v (vars, cst, loc) =
  let cmp_m = cmp_mon cmp_v in
  let vars = map_reduce ~cmp_k:cmp_m (+/) (!/0) vars in
  let vars =
    List.filter (fun (_,k) -> k <>/ !/0) vars in
  vars, cst, loc

let factor_size (ts, c) = List.length ts + if c = 0 then 0 else 1

let product_size m fs =
  List.fold_left (fun n f ->
      let size = factor_size f in
      if size > max_poly_monomials - n then raise (Projection_limit Expansion);
      n + size) (if m = [] then 0 else 1) fs

let multiply_keys a b = match a, b with
  | V m, V n -> V (Mon.mul m n)
  | V m, P (n, fs) | P (n, fs), V m ->
    let u = Mon.mul m n in
    ignore (product_size u fs);
    P (u, fs)
  | P _, P _ -> raise (Projection_limit Expansion)

let distribute ~charge ~cmp_v (mons1, cst1, loc1) (mons2, cst2, loc2) =
  let n1 = List.length mons1 + (if cst1 =/ !/0 then 0 else 1) in
  let n2 = List.length mons2 + (if cst2 =/ !/0 then 0 else 1) in
  if n1 > 0 && n2 > 0 && n1 > NumDefs.max_poly_monomials / n2 then
    raise (Projection_limit Expansion);
  if n1 > 1 && n2 > 1 then charge (n1 * n2);
  let loc = loc_union loc1 loc2 in
  let terms =
    (if cst2 =/ !/0 then [] else List.map (fun (m, k) -> m, k */ cst2) mons1)
    @ (if cst1 =/ !/0 then [] else List.map (fun (m, k) -> m, cst1 */ k) mons2)
    @ concat_map (fun (m1, k1) ->
        List.map (fun (m2, k2) -> multiply_keys m1 m2, k1 */ k2) mons2) mons1 in
  let res_mons, _, _ as res = norm_w ~cmp_v (terms, cst1 */ cst2, loc) in
  if List.length res_mons > NumDefs.max_poly_monomials then
    raise (Projection_limit Expansion);
  res

let factor_row ~cmp_v loc (ts, c) =
  norm_w ~cmp_v (List.map (fun (m, k) -> V m, !/k) ts, !/c, loc)

let poly_of_row (ms, c, _) =
  List.fold_left (fun acc -> function
      | V m, k -> NumDefs.MonMap.add m k acc
      | P _, _ -> raise (Projection_limit Expansion)) NumDefs.MonMap.empty ms, c

(* A fixed sign and unit content make structural equality independent of
   rational rescaling, quantifier order and the shape of the polynomial map. *)
let primitive_factor row =
  let poly, c = poly_of_row row in
  (* After distributing [(x+y)*u], the two terms still share [u].
     Pull out their multiset intersection before choosing the leading sign.
     A term equal to the common monomial becomes a constant. *)
  let common =
    if c <>/ !/0 then [] else
    NumDefs.MonMap.fold (fun m _ g -> inter_merge compare (fun v _ -> v) g m)
      poly (fst (NumDefs.MonMap.min_binding poly)) in
  let poly, c =
    if common = [] then poly, c else
    NumDefs.MonMap.fold (fun m k (acc, c) ->
        match sorted_diff m common with
        | [] -> acc, k
        | rest -> NumDefs.MonMap.add rest k acc, c)
      poly (NumDefs.MonMap.empty, c) in
  let content = poly_content (poly, c) in
  let scale = if snd (NumDefs.MonMap.min_binding poly) </ !/0
    then minus_num content else content in
  let integer k =
    match source_fraction_opt (k // scale) with
    | Some (i, 1) -> i
    | _ -> raise (Projection_limit Expansion) in
  common, scale,
  (List.map (fun (m, k) -> m, integer k) (NumDefs.MonMap.bindings poly), integer c)

let disjoint_factors rows =
  let rec loop seen = function
    | [] -> true
    | (ms, _, _) :: rest ->
      let vs = vars_of_map (fun (m, _) -> Coord.vars m) ms in
      VarSet.disjoint seen vs && loop (VarSet.union seen vs) rest in
  loop VarSet.empty rows

let product_w ?(charge=ignore) ~cmp_v loc rows =
  let loc = List.fold_left (fun lc (_, _, l) -> loc_union lc l) loc rows in
  let unit = [], !/1, loc in
  let expand = List.fold_left (distribute ~charge ~cmp_v) unit in
  let rec fits n = function
    | [] -> true
    | w :: rest ->
      let k = w_size w in
      k <= max_poly_monomials / n && fits (n * k) rest in
  let plain (ms, _, _) = List.for_all (function V _, _ -> true | _ -> false) ms in
  let zero w = w_size w = 0 in
  if List.exists zero rows then [], !/0, loc
  else if fits 1 rows && List.for_all plain rows then expand rows
  else
    (* A single product coordinate is already a list of factors. A sum
       containing one can only be scaled or multiplied by a monomial. *)
    let unpack = function
      | [P (m, fs), k], c, _ when c =/ !/0 ->
        (if m = [] then [], k, loc else [V m, k], !/0, loc)
        :: List.map (factor_row ~cmp_v loc) fs
      | w -> [w] in
    let rows = List.concat_map unpack rows in
    let mono, sums = List.partition (fun w -> w_size w = 1) rows in
    if List.exists (fun w -> not (plain w)) sums then
      match sums with
      | [_] -> expand rows
      | _ -> raise (Projection_limit Expansion)
    else
      let overlap = match sums with
        | _ :: _ :: _ :: _ -> not (disjoint_factors sums)
        | _ -> false in
      let attempt rows =
        try Some (expand rows) with Projection_limit Expansion -> None in
      (* Overlapping factors can cancel early enough that the original
         left fold succeeds even though the raw Cartesian bound is large. *)
      match if overlap then attempt rows else None with
      | Some w -> w
      | None ->
        let m, scale = List.fold_left (fun (m, k) -> function
            | [], c, _ -> m, k */ c
            | [V n, a], _, _ -> Mon.mul m n, k */ a
            | _ -> assert false) ([], !/1) mono in
        let m, scale, fs = List.fold_left (fun (m, k, fs) w ->
            let g, a, f = primitive_factor w in
            Mon.mul m g, k */ a, f :: fs) (m, scale, []) sums in
        let size = product_size m fs in
        let compare_factor x y =
          let c = Int.compare (factor_size x) (factor_size y) in
          if c = 0 then Stdlib.compare x y else c in
        let fs = List.sort compare_factor fs in
        (* Printing uses this order. If it expands, keep that expansion
           now so a round trip cannot change the key. *)
        let ordered () =
          let prefix = if m = [] then [] else [[V m, !/1], !/0, loc] in
          prefix @ List.map (factor_row ~cmp_v loc) fs in
        match if overlap then attempt (ordered ()) else None with
        | Some w -> mult scale w
        | None ->
          charge size;
          [P (m, fs), scale], !/0, loc

let mul_w ?charge ~cmp_v ((_, _, loc) as a) b =
  product_w ?charge ~cmp_v loc [a; b]

let diff ~cmp_v w1 w2 = sum_w ~cmp_v w1 (mult !/(-1) w2)

let norm_by_gcd (vars, _, _ as w) =
  match vars with
  | [] -> w
  | (_, k)::_ when k =/ !/1 || k =/ !/(-1) -> w
  | (_, k)::vars1 ->
    let denom k =
      Big_int.abs_big_int (Ratio.denominator_ratio (ratio_of_num k)) in
    let norm_d = List.fold_left
        (fun acc (_, k) -> Big_int.gcd_big_int acc (denom k))
        (denom k) vars1 in
    let nom k =
      Big_int.abs_big_int (Ratio.numerator_ratio (ratio_of_num k)) in
    let norm_n = List.fold_left
        (fun acc (_, k) -> Big_int.gcd_big_int acc (nom k))
        (nom k) vars1 in
    mult (num_of_big_int norm_d // num_of_big_int norm_n) w

let norm_by_lcd (vars, cst, _ as w) =
  let denom k =
    Big_int.abs_big_int (Ratio.denominator_ratio (ratio_of_num k)) in
  let norm = List.fold_left
      (fun acc (_, k) ->
         let d = denom k in
         Big_int.(div_big_int (mult_big_int acc d)
                    (gcd_big_int acc d)))
      (denom cst) vars in
  mult (num_of_big_int norm) w

let integer_row (vars, _, _) =
  vars <> [] && List.for_all (fun (m, _) -> Coord.is_int m) vars

let round_integer_row ~strict w =
  let vars, cst, loc = norm_by_gcd (norm_by_lcd w) in
  vars, (if strict then floor_num cst +/ !/1 else ceiling_num cst), loc

let round_closed_row ((vars, cst, _) as row) =
  if integer_row row &&
     not (is_integer_num cst &&
          List.for_all (fun (_, k) -> is_integer_num k) vars &&
          List.exists (fun (_, k) -> k =/ !/1 || k =/ !/(-1)) vars)
  then round_integer_row ~strict:false row
  else row

(* An affine bound omits the pivot, which also has to be integral. *)
let round_bound ~is_lhs m (vars, cst, loc) =
  if not (Coord.is_int m) ||
     not (List.for_all (fun (m', _) -> Coord.is_int m') vars) ||
     (is_integer_num cst && List.for_all (fun (_, k) -> is_integer_num k) vars)
  then vars, cst, loc
  else
    let sign = if is_lhs then !/1 else !/(-1) in
    let vars, cst, loc =
      mult sign ((m, !/(-1)) :: vars, cst, loc) in
    match round_closed_row (vars, cst, loc) with
    | (_, k) :: vars, cst, loc -> mult (!/(-1) // k) (vars, cst, loc)
    | _ -> assert false

let zero_p (vars, cst, _) = vars = [] && cst =/ !/0
let taut_w iseq (vars, cst, _) =
  vars = [] && ((iseq && cst =/ !/0) || (not iseq && cst <=/ !/0))
let contr_w iseq (vars, cst, _) =
  vars = [] && ((iseq && cst <>/ !/0) || (not iseq && cst >/ !/0))

(* TODO: a bit wasteful, simply compare. *)
let equal_w ~cmp_v w1 w2 = zero_p (diff ~cmp_v w1 w2)
let equal_2w ~cmp_v (w1, w2) (w3, w4) =
  equal_w ~cmp_v w1 w3 && equal_w ~cmp_v w2 w4

let compare_w ~cmp_v w1 w2 =
  match diff ~cmp_v w1 w2 with
  | [], cst, _ -> Num.compare_num cst !/0
  | (_, k)::_, _, _ -> Num.compare_num k !/0

(* Comparison disregarding the order of variables in the quantifier. *)
let nonq_cmp_w (vars1,cst1,_) (vars2,cst2,_) =
  let rec aux = function
    | [], [] -> Num.compare_num cst1 cst2
    | _, [] -> -1
    | [], _ -> 1
    | (v1,k1)::vs1, (v2,k2)::vs2 ->
      let c = Stdlib.compare v1 v2 in
      if c <> 0 then c
      else let c = Num.compare_num k1 k2 in
        if c <> 0 then c
        else aux (vs1, vs2) in
  aux (vars1, vars2)

let equation_of_binding m (vars, cst, loc) = (m, !/(-1))::vars, cst, loc

let unsubst sb =
  MonMap.fold (fun m rhs acc -> equation_of_binding m rhs :: acc) sb []

(* FIXME: no need to sort the variables? *)
let unsolve_key m (left, right) =
  let left = affine_to_ineqn left
  and right = affine_to_ineqn right in
  List.map (fun (vars, cst, loc) -> (m, !/(-1))::vars, cst, loc) left @
  List.map (fun rhs ->
      let vars, cst, loc = mult !/(-1) rhs in
      (m, !/1)::vars, cst, loc) right

let unsolve (ineqs : ineqs) : w list = concat_monmap unsolve_key ineqs

let w_atom_loc = function
  | Eq_w (_, _, loc)
  | Leq_w (_, _, loc) -> loc
  | Opti_w ((_, _, lc1), (_, _, lc2))
  | Subopti_w ((_, _, lc1), (_, _, lc2)) -> loc_union lc1 lc2

let add_term resize acc (m, k) =
  MonMap.update m (function
      | None -> resize 1; Some k
      | Some prev ->
        let k = prev +/ k in
        if k =/ !/0 then (resize (-1); None) else Some k) acc

let row_of_sum ~cmp_v loc mons cst =
  List.sort (fun (m, _) (n, _) -> cmp_mon cmp_v m n) (MonMap.bindings mons),
  cst, loc

let rec flatten_term ?(charge=ignore) ~cmp_v loc = function
  | Cst (j, k) -> [], !/j // !/k, loc
  | Lin (0, _, _) -> [], !/0, loc
  | Lin (j, k, v) -> [V [v], !/j // !/k], !/0, loc
  | Add sum ->
    (* Cancel terms as they arrive, then sort the survivors once in
       solver order. Product construction shares the caller's row budget. *)
    let rec collect (mons, cst as acc) = function
      | Add ts -> List.fold_left collect acc ts
      | t ->
        let ms, c, _ = flatten_term ~charge ~cmp_v loc t in
        List.fold_left (add_term ignore) mons ms, cst +/ c in
    let mons, cst = List.fold_left collect (MonMap.empty, !/0) sum in
    row_of_sum ~cmp_v loc mons cst
  | Mul _ as product ->
    match fold_product (fun acc t ->
        match flatten_term ~charge ~cmp_v loc t with
        | [], c, _ when c =/ !/0 -> None
        | w -> Some (w :: acc)) [] product with
    | None -> [], !/0, loc
    | Some rows -> product_w ~charge ~cmp_v loc (List.rev rows)

let flatten ?(charge=ignore) ~cmp_v a : w_atom =
  let collect t1 t2 loc =
    diff ~cmp_v (flatten_term ~charge ~cmp_v loc t1) (flatten_term ~charge ~cmp_v loc t2) in
  match a with
  | Eq (t1, t2, loc) ->
    Eq_w (collect t1 t2 loc)
  | Leq (t1, t2, loc) ->
    Leq_w (collect t1 t2 loc)
  | Opti (t1, t2, loc) ->
    Opti_w (flatten_term ~charge ~cmp_v loc t1, flatten_term ~charge ~cmp_v loc t2)
  | Subopti (t1, t2, loc) ->
    Subopti_w (flatten_term ~charge ~cmp_v loc t1, flatten_term ~charge ~cmp_v loc t2)

let flatten_formula ?(charge=ignore) ~cmp_v cnj = List.map (flatten ~charge ~cmp_v) cnj

let subst_mon_by_vars ?(charge=ignore) ~cmp_v loc eqs key =
  let variable v =
    match MonMap.find_opt (V [v]) eqs with
    | Some w -> w
    | None -> [V [v], !/1], !/0, loc in
  let mon m = List.map variable m in
  let factor (ts, c) =
    (* Bound the live support while accumulating. A single substituted
       term can already contain a full budget of monomials. *)
    let size = ref 0 in
    let resize delta =
      size := !size + delta;
      if !size > max_poly_monomials then raise (Projection_limit Expansion) in
    let ms, d = List.fold_left (fun (acc, d) (m, k) ->
        let terms, b, _ = mult !/k (product_w ~charge ~cmp_v loc (mon m)) in
        List.fold_left (add_term resize) acc terms, d +/ b) (MonMap.empty, !/c) ts in
    row_of_sum ~cmp_v loc ms d in
  let rows = match key with
    | V m -> mon m
    | P (m, fs) ->
      let rec factors n = function
        | [] -> []
        | f :: rest ->
          let w = factor f in
          let size = w_size w in
          if size = 0 then [w]
          else if size = 1 then w :: factors n rest
          else if size > max_poly_monomials - n then raise (Projection_limit Expansion)
          else w :: factors (n + size) rest in
      mon m @ factors 0 fs in
  product_w ~charge ~cmp_v loc rows

(* Renaming can merge terms, change the sign of the leading coefficient,
   or even zero a factor. Apply it simultaneously, once per variable. *)
let rename_w ~cmp_v sb (ms, c, loc) =
  let renamed = lazy (VarMap.fold (fun v u acc ->
      MonMap.add (V [v]) ([V [u], !/1], !/0, loc) acc) sb MonMap.empty) in
  let ms, c = List.fold_left (fun (acc, c) -> function
      | V m, k -> (V (Mon.hvsubst sb m), k) :: acc, c
      | (P _ as key), k ->
        let terms, d, _ = mult k (subst_mon_by_vars ~cmp_v loc (Lazy.force renamed) key) in
        List.rev_append terms acc, c +/ d) ([], c) ms in
  norm_w ~cmp_v (ms, c, loc)

(* Solving [a = X] first distributes [a*b*b] into terms [x_i*b*b].
   Group by the complete substituted monomial, including multiplicities.
   An exact composite binding still takes precedence. *)
let shared_factors eqs vars =
  let collect groups (key, k) =
    match key with
    | P _ -> groups
    | V _ when Coord.is_nonlin key && MonMap.mem key eqs -> groups
    | V vs ->
      match List.partition (fun v -> MonMap.mem (V [v]) eqs) vs with
      | [], _ -> groups
      | matched, rest ->
        NumDefs.MonMap.update matched (function
            | None -> Some [key, rest, k]
            | Some entries -> Some ((key, rest, k) :: entries)) groups in
  (* A compact product occupies one coordinate but distributing it would
     separate the cofactor's terms permanently. For ordinary rows compare
     the Cartesian size to the remaining budget without multiplying it out. *)
  let rec regroup budget = function
    | [] -> false
    | ([P _, _], c, _) :: _ when c =/ !/0 -> true
    | w :: rest ->
      let n = w_size w in
      if n = 1 then regroup budget rest
      else n > 0 && (n > budget || regroup (budget / n) rest) in
  if not (List.exists (function V (_ :: _ :: _), _ -> true | _ -> false) vars)
  then [], vars
  else
    let groups = List.fold_left collect NumDefs.MonMap.empty vars in
    let products, removed = NumDefs.MonMap.fold (fun matched entries (ps, removed as acc) ->
        let n = List.length entries in
        if n < 2 then acc else
        let factors = List.map (fun v -> MonMap.find (V [v]) eqs) matched in
        if not (regroup (max_poly_monomials / n) factors) then acc else
        let ms, c, removed =
          List.fold_left (fun (ms, c, removed) (key, rest, k) ->
              let removed = MonMap.add key () removed in
              if rest = [] then ms, k, removed else (V rest, k) :: ms, c, removed)
            ([], !/0, removed) entries in
        (factors, ms, c) :: ps, removed)
        groups ([], MonMap.empty) in
    if products = [] then [], vars else
      products, List.filter (fun (key, _) -> not (MonMap.mem key removed)) vars

(* Substitution returning [None] when [eqs] touches no monomial
   in [vars]. Because [cmp_v] is a strict total order, untouched terms stay
   in their normalized [cmp_mon cmp_v] order and merge once with the
   substituted terms instead of folding [sum_w] over every entry. *)
let subst_general ?charge ~cmp_v eqs (vars, cst, loc) =
  let apply_exact (m, k) =
    match MonMap.find_opt m eqs with
    | Some w_m -> mult k w_m
    | None -> [m, k], !/0, loc in
  let reduce (prod_mons, prod_cst, _ as w) =
    if not (List.exists (fun (u, _) -> MonMap.mem u eqs) prod_mons)
    then w
    else List.fold_left (fun acc pmk -> sum_w ~cmp_v acc (apply_exact pmk))
        ([], prod_cst, loc) prod_mons in
  let expand_entry (m, k) =
    match MonMap.find_opt m eqs with
    | Some w_m -> Some (mult k w_m)
    | None ->
      if Coord.is_nonlin m && List.exists (fun v -> MonMap.mem (V [v]) eqs) (Coord.var_list m)
      then Some (mult k (reduce (subst_mon_by_vars ?charge ~cmp_v loc eqs m)))
      else None in
  (* The result keeps the original location. Two constants need
     neither a monomial merge nor a new span. *)
  let combine acc term =
    match acc, term with
    | ([], c, _), ([], d, _) -> [], add_const c d, loc
    | _ -> sum_w ~cmp_v acc term in
  let rec loop untouched_rev touched_acc changed = function
    | [] ->
      if not changed then None
      else if untouched_rev = [] then
        let res_vars, res_cst, _ = touched_acc in
        Some (res_vars, add_const res_cst cst, loc)
      else
        let touched_vars, touched_cst, _ = touched_acc in
        if touched_vars = [] then
          Some (List.rev untouched_rev, add_const touched_cst cst, loc)
        else
          let res_vars, res_cst, _ =
            sum_w ~cmp_v (List.rev untouched_rev, cst, loc) touched_acc in
          Some (res_vars, res_cst, loc)
    | mk :: rest ->
      (match expand_entry mk with
       | Some term ->
         let touched_acc =
           if changed then combine touched_acc term else term in
         loop untouched_rev touched_acc true rest
       | None ->
         loop (mk :: untouched_rev) touched_acc changed rest) in
  let products, vars = shared_factors eqs vars in
  let initial = List.fold_left (fun acc (factors, ms, c) ->
      let cofactor = norm_w ~cmp_v (ms, c, loc) in
      combine acc (reduce (product_w ?charge ~cmp_v loc (cofactor :: factors))))
      ([], !/0, loc) products in
  loop [] initial (products <> []) vars

let subst_w_opt ?charge ~cmp_v (eqs : w_subst) ((vars, cst, loc) as row : w) : w option =
  if MonMap.is_empty eqs || vars = [] then None else
  match vars with
  | [(V [_] as m), k] ->
    (match MonMap.find_opt m eqs with
     | None -> None
     | Some w ->
       let vs, c, _ = mult k w in
       Some (vs, add_const c cst, loc))
  | _ -> subst_general ?charge ~cmp_v eqs row

let subst_w ?charge ~cmp_v (eqs : w_subst) (w : w) : w =
  match subst_w_opt ?charge ~cmp_v eqs w with
  | None -> w
  | Some w' -> w'

let subst_2w ?charge ~cmp_v (eqs : w_subst) (w1, w2) =
  subst_w ?charge ~cmp_v eqs w1, subst_w ?charge ~cmp_v eqs w2

let subst_if_qv ~uni_v ~bvs ~cmp_v (eqs : w_subst) (vars, _, _ as w) =
  if vars=[] then w
  else
    let all_vs = concat_map (fun (m, _) -> Coord.var_list m) vars in
    let v = maximum
        (* Order is increasing from right to left, we want the rightmost. *)
        ~leq:(fun v1 v2 -> cmp_v v1 v2 >= 0) all_vs in
    (* FIXME: [uni_v v] implies [mem v bvs], right? *)
    if uni_v v || VarSet.mem v bvs
    then subst_w ~cmp_v eqs w
    else w

let subst_if_qv_2w ~uni_v ~bvs ~cmp_v (eqs : w_subst) (w1, w2) =
  subst_if_qv ~uni_v ~bvs ~cmp_v eqs w1,
  subst_if_qv ~uni_v ~bvs ~cmp_v eqs w2

let subst_ineqs ~cmp_v eqs ineqs = List.map
  (fun (m, (left, right)) ->
    m, (wset_map (subst_w ~cmp_v eqs) left,
        wset_map (subst_w ~cmp_v eqs) right))
  ineqs

let sb_touches_mon sb m =
  MonMap.mem m sb || (Coord.is_nonlin m && List.exists (fun v -> MonMap.mem (V [v]) sb) (Coord.var_list m))

(* A row solved for [m] stays solved while [m] strictly precedes its sorted
   RHS monomials and no RHS monomial is touched by the active equations. Under
   a total [cmp_m], checking the head monomial suffices for the order half. *)
let displaced ~cmp_m ~check_keys ~is_key m (mons, _, _) =
  (match mons with
   | (m0, _) :: _ -> cmp_m m0 m <= 0
   | [] -> false) ||
  (check_keys && List.exists (fun (m', _) -> is_key m') mons)

(* Reconstruct and pop an equation in [eqs] whenever [sb] touches its key [m]
   or displaces its pivot / introduces an active key of [eqs]. Because [cmp_v]
   is transitive, re-pivoting cannot cycle. *)
let apply_sb_to_eqs ?charge ~cmp_v ~sb eqs =
  if MonMap.is_empty sb || MonMap.is_empty eqs then eqs, [] else
  let cmp_m = cmp_mon cmp_v in
  (* [solve_aux] and [solve_get_eqn] maintain reduced linear equations:
     no right-hand side in [eqs] mentions a key of [eqs]. Substitution can
     therefore introduce a key only through a right-hand side of [sb]. *)
  let sb_rhs_hits_eqs = lazy (
    MonMap.exists (fun _ (mons, _, _) ->
        List.exists (fun (m', _) -> sb_touches_mon eqs m') mons) sb) in
  (* The dirty-variable mask skips substitution work on unaffected rows while
     keeping ordered map traversal. Collisions conservatively admit extra
     exact lookups. A product can match as a whole or through a single factor. *)
  let bit = function
    | VId (_, i) -> 1 lsl ((i land max_int) mod Sys.int_size)
    | VNam (_, s) -> 1 lsl (Hashtbl.hash s mod Sys.int_size) in
  let dirty = MonMap.fold (fun m _ mask ->
      List.fold_left (fun mask v -> mask lor bit v) mask (Coord.var_list m)) sb 0 in
  let hit v = bit v land dirty <> 0 in
  let may_touch = function V [v] -> hit v | m -> List.exists hit (Coord.var_list m) in
  let popped = ref [] and changed = ref false in
  let kept =
    MonMap.filter_map (fun m (mons, _, rhs_loc as rhs) ->
        if may_touch m && sb_touches_mon sb m then (
          changed := true;
          let full = sum_w ~cmp_v ([m, !/(-1)], !/0, rhs_loc) rhs in
          let sub = subst_w ?charge ~cmp_v sb full in
          if not (zero_p sub) then popped := sub :: !popped;
          None)
        else if not (List.exists (fun (m', _) -> may_touch m') mons) then Some rhs
        else
          match subst_w_opt ?charge ~cmp_v sb rhs with
          | None -> Some rhs
          | Some rhs' ->
            changed := true;
            if displaced ~cmp_m ~check_keys:(Lazy.force sb_rhs_hits_eqs || w_has_nonlinear rhs)
                ~is_key:(sb_touches_mon eqs) m rhs' then (
              let sub = sum_w ~cmp_v ([m, !/(-1)], !/0, rhs_loc) rhs' in
              if not (zero_p sub) then popped := sub :: !popped;
              None)
            else Some rhs')
      eqs in
  (if !changed then kept else eqs), !popped

let subst_one ?charge ~cmp_v (m, w) arg =
  let sb = MonMap.singleton m w in
  match subst_w_opt ?charge ~cmp_v sb arg with
  | None -> arg
  | Some w' -> w'

let apply_one_sb ?charge ~cmp_v (m_sb, w_sb) acc =
  let cmp_m = cmp_mon cmp_v in
  let sb = MonMap.singleton m_sb w_sb in
  let acc_touches m' =
    List.mem_assoc m' acc ||
    (Coord.is_nonlin m' && List.exists (fun v -> List.mem_assoc (V [v]) acc) (Coord.var_list m')) in
  let kept, popped =
    List.fold_left (fun (kept, popped) (m, (_, _, rhs_loc as rhs)) ->
        if sb_touches_mon sb m then
          let full = sum_w ~cmp_v ([m, !/(-1)], !/0, rhs_loc) rhs in
          let sub = subst_w ?charge ~cmp_v sb full in
          if zero_p sub then kept, popped
          else kept, sub :: popped
        else
          match subst_w_opt ?charge ~cmp_v sb rhs with
          | None -> (m, rhs) :: kept, popped
          | Some rhs' ->
            if displaced ~cmp_m ~check_keys:true ~is_key:acc_touches m rhs' then
              let sub = sum_w ~cmp_v ([m, !/(-1)], !/0, rhs_loc) rhs' in
              if zero_p sub then kept, popped
              else kept, sub :: popped
            else
              (m, rhs') :: kept, popped)
      ([], []) acc in
  List.rev kept, popped

(* Whether a solved state gives some integer only values that are not integers.
   The value can come from an equation such as [2 x = 3], or lie between constant
   bounds such as [1/3 <= x <= 1/2]. The bounds can also be those of the one
   variable that [x] is expressed by, as in [x = 1/2 y] with [2/3 <= y <= 1].
   Here [y] counts as a rational, so [x = 2/3 y] with [1 <= y <= 2] is missed.
   Bounds and equations over more variables are not combined either. The checker
   refuses what this test misses. *)
let fractional_state (eqs, ineqs, _, _) =
  let gap m scale shift =
    match MonMap.find_opt m ineqs with
    | None -> false
    | Some (lhs, rhs) ->
      match CombMap.find_opt [] lhs, CombMap.find_opt [] rhs with
      | Some (low, _), Some (high, _) ->
        let a = scale */ low +/ shift and b = scale */ high +/ shift in
        ceiling_num (min_num a b) >/ floor_num (max_num a b)
      | _ -> false in
  let indivisible row =
    integer_row row &&
    let _, cst, _ = norm_by_gcd (norm_by_lcd row) in
    not (is_integer_num cst) in
  MonMap.exists (fun m (vars, cst, _ as rhs) ->
      Coord.is_int m &&
      (indivisible (equation_of_binding m rhs) ||
       match vars with [m', k] -> gap m' k cst | _ -> false)) eqs ||
  MonMap.exists (fun m _ -> Coord.is_int m && gap m !/1 !/0) ineqs

let subst_w_atom ~cmp_v eqs =
  function
  | Eq_w w -> Eq_w (subst_w ~cmp_v eqs w)
  | Leq_w w -> Leq_w (subst_w ~cmp_v eqs w)
  | Opti_w w12 -> Opti_w (subst_2w ~cmp_v eqs w12)
  | Subopti_w w12 -> Subopti_w (subst_2w ~cmp_v eqs w12)

let subst_w_formula ~cmp_v eqs = List.map (subst_w_atom ~cmp_v eqs)

let frac_of_num = source_fraction

let num_fits_int k = source_fraction_opt k <> None

let num_fits_atom k = num_fits_int k || num_fits_int (minus_num k)

let row_fits_int (vars, cst, _) =
  num_fits_int cst && List.for_all (fun (_, c) -> num_fits_int c) vars

let row_fits_atom (vars, cst, _) =
  num_fits_atom cst && List.for_all (fun (_, c) -> num_fits_atom c) vars

let row_vars_fit_sides (vars, _, _) =
  List.for_all (fun (_, c) -> num_fits_int (abs_num c)) vars

let row_fits_sides (vars, cst, _ as row) =
  num_fits_int (abs_num cst) && row_vars_fit_sides row

let row_fits_split_eq (vars, cst, _) =
  let limit = minus_num (!/min_int +/ !/min_int) in
  let fits c =
    let m = abs_num c in
    num_fits_int m || (is_integer_num m && m <=/ limit) in
  fits cst && List.for_all (fun (_, c) -> fits c) vars

let can_expand_term w = row_fits_int (norm_by_gcd w)

let row_fits_rhs (vars, cst, loc) =
  row_fits_int (vars, minus_num cst, loc)

let norm_by_all_gcd (vars, cst, _ as w) =
  let num k =
    Big_int.abs_big_int (Ratio.numerator_ratio (ratio_of_num k)) in
  let g = List.fold_left
      (fun acc (_, k) -> Big_int.gcd_big_int acc (num k))
      (num cst) vars in
  if Big_int.le_big_int g Big_int.unit_big_int then w
  else mult (!/1 // num_of_big_int g) w

(* Pivoting on a variable with coefficient -min_int turns an inequality such as
   [i <= min_int * j] into [j + (1 / 2^62) * i <= 0], whose denominator exceeds
   [max_int]. Clear denominators only when the gcd-normalized row fails to fit
   so existing fractional spellings stay unchanged. *)
let atom_norm_row w =
  let row = norm_by_gcd w in
  if row_fits_atom row then row
  else
    let cleared = norm_by_lcd row in
    let reduced = norm_by_gcd cleared in
    if row_fits_atom reduced then reduced
    else norm_by_all_gcd cleared

let can_expand_w w = row_fits_atom (atom_norm_row w)

let orient_expandable_eq w =
  let row = atom_norm_row w in
  if row_fits_int row then Some w
  else
    let neg = mult !/(-1) w in
    let neg_row = atom_norm_row neg in
    (* Prefer the established orientation of residual equalities. *)
    if row_fits_int neg_row then Some neg
    else if row_fits_rhs row then Some w
    else if row_fits_rhs neg_row then Some neg
    else if row_fits_atom row then Some w else None

let expandable_row ~equ w =
  if equ then orient_expandable_eq w
  else if can_expand_w w then Some w else None

(* An extremum arm must fit in a single term. *)
let can_expand_pair (w1, w2) = can_expand_term w1 && can_expand_term w2

let denom_of_num k =
  let k = ratio_of_num k in
  Ratio.denominator_ratio k

let denom_w (vars,cst,_) =
  let k = List.fold_left
      (fun acc (_,k) ->
         lcm_big_int acc (denom_of_num k))
      (denom_of_num cst) vars in
  num_of_big_int k

let expand_plain c m =
  let j, k = frac_of_num c in
  match m with
  | [v] -> Lin (j, k, v)
  | v :: vs ->
    if j = 1 && k = 1 then Mul (List.map (fun u -> Lin (1, 1, u)) m)
    else if j = -1 && k = 1 then Mul (Lin (-1, 1, v) :: List.map (fun u -> Lin (1, 1, u)) vs)
    else Mul (Cst (j, k) :: List.map (fun u -> Lin (1, 1, u)) m)
  | [] -> Cst (j, k)

let expand_mon_term c = function
  | V m -> expand_plain c m
  | P (m, fs) ->
    let ts = product_terms m fs in
    Mul (if c =/ !/1 then ts else expand_plain c [] :: ts)

let expand_w (vars, cst, loc) =
  let vars = List.map (fun (m, c) -> expand_mon_term c m) vars in
  let cst =
    let j, k = frac_of_num cst in
    if j=0 then [] else [Cst (j, k)] in
  sum_terms (List.rev (cst @ vars))

let split_signed_vars vars = partition_map (fun (m, c) ->
    let term = expand_mon_term (abs_num c) m in
    if c >/ !/0 then Left term else Right term) vars

let expand_sides_cst (vars, cst, loc) =
  let left_vars, right_vars = split_signed_vars vars in
  let pack vars = sum_terms (List.rev vars) in
  pack left_vars, pack right_vars, cst, loc

let unexpand_sides_cst ~cmp_v ((lhs, rhs), cst, lc) =
  let lhs_w = flatten_term ~cmp_v lc lhs in
  let rhs_w = flatten_term ~cmp_v lc rhs in
  let lhs_mons, lhs_cst, _ = lhs_w in
  diff ~cmp_v (lhs_mons, cst +/ lhs_cst, lc) rhs_w

let canon_comb vars =
  List.filter (fun (_, c) -> c <>/ !/0)
    (map_reduce ~cmp_k:Coord.compare (+/) (!/0) vars)

let split_sides_w (vars, cst, loc) =
  let left, right = partition_map (fun (m, c) ->
      if c >/ !/0 then Left (m, c) else Right (m, minus_num c))
      (List.filter (fun (_, c) -> c <>/ !/0) vars) in
  canon_comb left, canon_comb right, cst, loc

let unsplit_sides_w ~cmp_v ((lhs, rhs), cst, lc) =
  let combined = lhs @ List.map (fun (m, c) -> m, minus_num c) rhs in
  norm_w ~cmp_v (combined, cst, lc)

let expand_cst cst =
  let j, k = frac_of_num cst in Cst (j, k)

(* Two summands cover any pair of source integers while keeping a finite
   range stop for growing rows. The largest magnitudes need [min_int] on
   the opposite side, since its positive counterpart exceeds [max_int]. *)
let expand_signed_sides ~split (vars, cst, _) =
  let insert make c (left, right) =
    let magnitude = abs_num c in
    let place same other =
      if not split || num_fits_int magnitude then make magnitude :: same, other
      else if not (is_integer_num magnitude) then raise (Coefficient_overflow dummy_loc)
      else if magnitude <=/ !/max_int +/ !/max_int then
        make !/max_int :: make (magnitude -/ !/max_int) :: same, other
      else
        same, make !/min_int :: make (minus_num magnitude -/ !/min_int) :: other in
    if c >/ !/0 then place left right
    else let right, left = place right left in left, right in
  let initial = if cst =/ !/0 then [], [] else insert expand_cst cst ([], []) in
  let left, right = List.fold_left (fun sides (m, c) ->
      insert (fun k -> expand_mon_term k m) c sides) initial vars in
  sum_terms left, sum_terms right

let expand_sides row = expand_signed_sides ~split:false row

let unexpand_sides ~cmp_v ((lhs, rhs), lc) =
  diff ~cmp_v (flatten_term ~cmp_v lc lhs) (flatten_term ~cmp_v lc rhs)

let expand_atom_sides (vars, cst, loc) =
  (* A coefficient of magnitude -min_int fits only with a negative sign:
     keep coefficients that fit on the left and move the rest to the right. *)
  let left_vars, right_vars = partition_map (fun (m, c) ->
      if num_fits_int c then Left (m, c)
      else Right (m, minus_num c)) vars in
  let left_cst, right_cst =
    if num_fits_int cst then cst, !/0 else !/0, minus_num cst in
  expand_w (left_vars, left_cst, loc), expand_w (right_vars, right_cst, loc)

let expand_atom_row equ (_, _, loc as row) =
  let left, right =
    if row_fits_sides row then expand_sides row
    else if equ && not (row_fits_atom row || w_has_nonlinear row) then
      expand_signed_sides ~split:true row
    else expand_atom_sides row in
  if equ then Eq (left, right, loc) else Leq (left, right, loc)

type source_scale_result =
  | Scale_recovered of w
  | Scale_miss
  | Scale_blocked of Defs.loc

let source_scale_opt recover ~equ w =
  match recover ~equ w with
  | Scale_recovered row -> Some row
  | Scale_miss | Scale_blocked _ -> None

let source_scale_strict recover ~equ w =
  match recover ~equ w with
  | Scale_blocked source -> raise (Coefficient_overflow source)
  | Scale_recovered _ | Scale_miss as result -> result

let source_scale_first recovers ~equ w =
  List.fold_left (fun found recover ->
      match found with
      | Scale_recovered _ -> found
      | Scale_miss -> recover ~equ w
      | Scale_blocked _ ->
        match recover ~equ w with
        | Scale_recovered _ as result -> result
        | Scale_miss | Scale_blocked _ -> found) Scale_miss recovers

(* Keep the checked spelling through expansion. Reapplying [atom_norm_row]
   to a recovered comparison would discard the source scale again. *)
let export_row recover ~equ w =
  if equ then
    match orient_expandable_eq w with
    | Some row -> Some (atom_norm_row row)
    | None -> source_scale_opt recover ~equ w
  else
    let row = atom_norm_row w in
    if row_fits_atom row then Some row else source_scale_opt recover ~equ w

let expand_atom ?recover equ w =
  let row = atom_norm_row w in
  match recover with
  | Some recover when not (row_fits_atom row) ->
    (match recover ~equ w with
     | Scale_recovered row -> expand_atom_row equ row
     | Scale_miss -> expand_atom_row equ row
     | Scale_blocked source ->
       try expand_atom_row equ row
       with Coefficient_overflow _ -> raise (Coefficient_overflow source))
  | _ -> expand_atom_row equ row

let expand_atom_opt equ w =
  map_opt (expandable_row ~equ w) (expand_atom equ)

(* Internal elimination uses unbounded rationals. A row is already known to
   be contradictory here; attaching printable source terms is optional. *)
let fail_row message (_,_,loc as row) =
  let details = try
      let lhs,rhs = expand_sides (norm_by_gcd row) in
      Some (Terms.num lhs,Terms.num rhs)
    with Coefficient_overflow _ -> None in
  raise (Terms.Contradiction (Num_sort,message,details,loc))

let expand_opti ((_,_,lc1) as w1, (_,_,lc2 as w2)) =
  Opti (expand_w (norm_by_gcd w1), expand_w (norm_by_gcd w2),
        loc_union lc1 lc2)
let expand_subopti ((_,_,lc1) as w1, (_,_,lc2 as w2)) =
  Subopti (expand_w (norm_by_gcd w1), expand_w (norm_by_gcd w2),
           loc_union lc1 lc2)

let extract_v_subst m (vars, cst, loc) =
  let j, vars = pop_assoc m vars in
  m, mult (!/(-1) // j) (vars, cst, loc)

let integer_w (vars, cst, _) =
  Num.is_integer_num cst &&
  List.for_all (fun (m, c) -> Coord.is_int m && Num.is_integer_num c) vars

let subsort_w v w =
  var_sort v <> Int_sort || integer_w w

(* Prefer a single variable on a positive side, e.g. [height = child+1].
   A change of pivot is a row operation on the whole solved system.
   Only degree-1 variable pivots enter the substitution. *)
let repivot_subst ?charge ~cmp_v ~can_subst ~keep ~bvs eqs =
  let change_pivot pivot (vars, cst, loc) current =
    (* Equal names already have the representative selected by the solver.
       Flipping an alias can rename a repeated result index on every pass. *)
    let alias = match vars with
      | [V [_], coef] -> coef =/ !/1 && cst =/ !/0
      | _ -> false in
    if alias || not (VarSet.mem pivot bvs) then current else
    let equation = (V [pivot], !/(-1)) :: vars, cst, loc in
    let free v =
      can_subst v &&
      not (VarMap.mem v current || VarSet.mem v keep) &&
      not (List.exists (fun (m, _) -> m <> V [v] && Coord.has_var v m) vars) in
    let repivot v =
      let terms, constant, loc = VarMap.find pivot current in
      if not (List.mem_assoc (V [v]) terms) then current else
      let row = (V [pivot], !/(-1)) :: terms, constant, loc in
      let _, rhs = extract_v_subst (V [v]) row in
      let rhs = norm_w ~cmp_v rhs in
      (* Never repivot an integer variable onto a rational or fractional term:
         substituting that binding would corrupt every other integer row. *)
      if not (subsort_w v rhs) then current else
      let others = VarMap.map (subst_one ?charge ~cmp_v (V [v], rhs))
          (VarMap.remove pivot current) in
      VarMap.add v rhs others in
    let vars, cst, _ = norm_by_lcd equation in
    let left, right = List.partition (fun (_, c) -> c >/ !/0) vars in
    (* Look for a bare variable while the other side still has exact coefficients. *)
    match left, right with
    | [V [v], c], _ when c =/ !/1 && cst <=/ !/0 && free v -> repivot v
    | _, [V [v], c] when c =/ !/(-1) && cst >=/ !/0 && free v -> repivot v
    | _ -> current in
  VarMap.fold change_pivot eqs eqs

let expand_formula = List.map
    (function
      | Eq_w w -> expand_atom true w
      | Leq_w w -> expand_atom false w
      | Opti_w w12 -> expand_opti w12
      | Subopti_w w12 -> expand_subopti w12)

let cnj_to_num_formula ?recover (eqn, ineqn, optis, suboptis) =
  List.map (expand_atom ?recover true) eqn
  @ List.map (expand_atom ?recover false) ineqn
  @ List.map expand_opti optis
  @ List.map expand_subopti suboptis

let ans_to_num_formula ?recover (eqs, ineqs, optis, suboptis) =
  cnj_to_num_formula ?recover (unsubst eqs, unsolve ineqs, optis, suboptis)

let cnj_to_w_formula (eqn, ineqn, optis, suboptis) =
  List.map (fun w -> Eq_w w) eqn
  @ List.map (fun w -> Leq_w w) ineqn
  @ List.map (fun (w1,w2) -> Opti_w (w1, w2)) optis
  @ List.map (fun (w1,w2) -> Subopti_w (w1, w2)) suboptis

let num_to_formula phi = List.map (fun a -> Terms.A (Terms.Num_atom a)) phi

let eqn_of_eqs eqs =
  MonMap.fold
    (fun m (vars,cst,loc) acc -> ((m,!/(-1))::vars,cst,loc)::acc) eqs []

let eqineq_loc_union (eqn, ineqn) =
  List.fold_left loc_union dummy_loc
    (List.map (fun (_,_,lc) -> lc) (eqn @ ineqn))

let un_ans (eqs, ineqs) = unsubst eqs, unsolve ineqs

(* TODO: make wider use of [clean] pruning. *)
let clean_ws preserve iseq eqs = List.filter
    (fun (vars,_,_ as w) ->
       let res =
         List.for_all (fun (m,_) -> mon_all_in preserve m) vars &&
         not (taut_w iseq w) in
       (*[* if not (taut_w iseq w) && not res then
         Format.printf "clean_ws: dropping w=%a@\n%!"
           pr_w w; *]*)
       res)
    eqs
let clean_ws' iseq eqs = List.filter
    (fun (vars,_,_ as w) -> not (taut_w iseq w))
    eqs

let taut_ineq (vars, cst, _) = vars = [] && cst <=/ !/0
let taut_strict_ineq (vars, cst, _) = vars = [] && cst </ !/0

(* Record an edge unless a known one between the same nodes is as tight. *)
let add_tighter edges key (cst, _ as entry) =
  match Hashtbl.find_opt edges key with
  | Some (old_cst, _) when old_cst >=/ cst -> ()
  | _ -> Hashtbl.replace edges key entry

(* Transitive closure modulo constants, keeping the largest (tightest)
   constant offset for every pair of nodes. *)
let ineq_transitive_cl ~cmp_v edge_l =
  let edges = Hashtbl.create 8 in
  let nodes = Hashtbl.create 8 in
  let add_node t loc =
    if loc <> dummy_loc || not (Hashtbl.mem nodes t) then
      Hashtbl.replace nodes t loc in
  List.iter
    (fun (t1, t2, cst, loc) ->
       add_node t1 loc;
       add_node t2 dummy_loc;
       add_tighter edges (t1, t2) (cst, loc))
    edge_l;
  (* More edges by affine displacement. *)
  Hashtbl.iter
    (fun i lc1 ->
       Hashtbl.iter
         (fun j lc2 ->
            let vars, diff_cst, _ =
              unexpand_sides ~cmp_v ((i, j), dummy_loc) in
            if vars = [] then
              add_tighter edges (i, j) (minus_num diff_cst, loc_union lc1 lc2))
         nodes) nodes;
  (* Floyd-Warshall algo *)
  Hashtbl.iter
    (fun k _ ->
       Hashtbl.iter
         (fun i _ ->
            match Hashtbl.find_opt edges (i, k) with
            | None -> ()
            | Some (c1, lc1) ->
              Hashtbl.iter
                (fun j _ ->
                   match Hashtbl.find_opt edges (k, j) with
                   | None -> ()
                   | Some (c2, lc2) ->
                     add_tighter edges (i, j) (c1 +/ c2, loc_union lc1 lc2))
                nodes)
         nodes)
    nodes;
  edges

(* Largest rational p/q <= [cst] fitting in [min_int, max_int] / [1, max_int].
   Precondition: [min_int < cst < max_int] and [not (num_fits_int cst)].
   Accelerated Stern-Brocot walk maintains [p_l/q_l < cst < p_u/q_u] with
   [p_u*q_l - p_l*q_u = 1] and same-sign [p_l, p_u], stopping once no
   mediant in [(p_l/q_l, cst]] fits in OCaml [int]. *)
let best_lower_fraction cst =
  let open Big_int in
  let min_b = big_int_of_int min_int and max_b = big_int_of_int max_int in
  let fits p q =
    le_big_int q max_b && le_big_int min_b p && le_big_int p max_b in
  let r = Num.ratio_of_num cst in
  let num_n = Ratio.numerator_ratio r and den_d = Ratio.denominator_ratio r in
  let f = Num.big_int_of_num (floor_num cst) in
  let p_l = f and q_l = unit_big_int in
  let p_u = succ_big_int f and q_u = unit_big_int in
  let u = sub_big_int (mult_big_int num_n q_l) (mult_big_int den_d p_l) in
  let v = sub_big_int (mult_big_int den_d p_u) (mult_big_int num_n q_u) in
  let rec loop p_l q_l p_u q_u u v =
    if ge_big_int u v then begin
      let k_ord, _ = quomod_big_int u v in
      let k_q = div_big_int (sub_big_int max_b q_l) q_u in
      let k_fit =
        match sign_big_int p_u with
        | s when s > 0 ->
          min_big_int k_q (div_big_int (sub_big_int max_b p_l) p_u)
        | s when s < 0 ->
          min_big_int k_q
            (div_big_int (sub_big_int p_l min_b) (minus_big_int p_u))
        | _ -> k_q in
      let k = min_big_int k_ord k_fit in
      if sign_big_int k <= 0 then p_l, q_l
      else
        let p_l' = add_big_int p_l (mult_big_int k p_u) in
        let q_l' = add_big_int q_l (mult_big_int k q_u) in
        let u' = sub_big_int u (mult_big_int k v) in
        if sign_big_int u' = 0 || lt_big_int k k_ord then p_l', q_l'
        else loop p_l' q_l' p_u q_u u' v
    end else begin
      let k = div_big_int (pred_big_int v) u in
      let p_u' = add_big_int p_u (mult_big_int k p_l) in
      let q_u' = add_big_int q_u (mult_big_int k q_l) in
      if not (fits p_u' q_u') then p_l, q_l
      else
        let v' = sub_big_int v (mult_big_int k u) in
        loop p_l q_l p_u' q_u' u v'
    end in
  let p, q = loop p_l q_l p_u q_u u v in
  Num.div_num (Num.num_of_big_int p) (Num.num_of_big_int q)

(* Tightest representable constant offset <= [cst], when one exists.
   An inequality [lhs + cst <= rhs] implies [lhs + r <= rhs] for any
   [r <= cst]; when [cst < min_int], no representable offset is implied. *)
let representable_lower_bound cst =
  if num_fits_int cst then Some cst
  else if cst >/ !/max_int then Some !/max_int
  else if cst </ !/min_int then None
  else Some (best_lower_fraction cst)

(* {!add_tighter} for exact keys. *)
let add_tighter_w key (cst, _ as entry) edges =
  match CombPairMap.find_opt key edges with
  | Some (old_cst, _) when old_cst >=/ cst -> edges
  | _ -> CombPairMap.add key entry edges

(* Transitive closure modulo constants in exact rationals. *)
let w_transitive_cl edge_l =
  let nodes, edges =
    List.fold_left (fun (nodes, edges) (t1, t2, cst, loc) ->
        let nodes = CombMap.add t2 dummy_loc (CombMap.add t1 loc nodes) in
        let edges = add_tighter_w (t1, t2) (cst, loc) edges in
        nodes, edges)
      (CombMap.empty, CombPairMap.empty) edge_l in
  let edges =
    CombMap.fold (fun i lc edges ->
        add_tighter_w (i, i) (!/0, lc) edges)
      nodes edges in
  let node_keys = List.map fst (CombMap.bindings nodes) in
  List.fold_left (fun edges k ->
      List.fold_left (fun edges i ->
          match CombPairMap.find_opt (i, k) edges with
          | None -> edges
          | Some (c1, lc1) ->
            List.fold_left (fun edges j ->
                match CombPairMap.find_opt (k, j) edges with
                | None -> edges
                | Some (c2, lc2) ->
                  add_tighter_w (i, j) (c1 +/ c2, loc_union lc1 lc2) edges)
              edges node_keys)
        edges node_keys)
    edges node_keys

(* Transitive-closure table for [disjelim_aux]. Keeps the legacy [Hashtbl]
   key order when every variable coefficient fits in [int], and switches to
   exact [Num] keys when any coefficient exceeds [max_int] or equals [min_int].
   [find_opt] returns the exact closure offset. [fold] offers candidate
   extremum arms. If neither the offset itself nor the normalized row fits,
   [fold] uses the tightest representable weaker offset when one exists. *)
module type SideTable = sig
  type key
  type t
  val build : cmp_v:(var_name -> var_name -> int) -> w list -> t
  val of_closed : cmp_v:(var_name -> var_name -> int) -> w list -> t
  val find_opt : t -> key -> (num * loc) option
  val fold : (key -> num * loc -> 'a -> 'a) -> t -> 'a -> 'a
  val unsplit : cmp_v:(var_name -> var_name -> int) -> key * num * loc -> w
end

let pr_transitive_cl (type k t)
    (module S : SideTable with type key = k and type t = t) ~cmp_v ppf edges =
  let ineqn = S.fold
    (fun key (cst, lc) ineqn ->
      S.unsplit ~cmp_v (key, cst, lc)::ineqn)
    edges [] in
  pr_ineqn ppf ineqn

let fold_side_bound unsplit ~cmp_v f k (cst, lc as entry) acc =
  let entry =
    if num_fits_int cst || can_expand_term (unsplit ~cmp_v (k, cst, lc)) then
      entry
    else
      match representable_lower_bound cst with
      | Some rcst -> rcst, lc
      | None -> entry in
  f k entry acc

module TermSideTable : SideTable = struct
  type key = term * term
  type t = (var_name -> var_name -> int) * (key, num * loc) Hashtbl.t
  let build ~cmp_v ws =
    cmp_v, ineq_transitive_cl ~cmp_v (List.map expand_sides_cst ws)
  let of_closed ~cmp_v ws =
    let edges = Hashtbl.create 8 in
    List.iter (fun w ->
        let t1, t2, cst, loc = expand_sides_cst w in
        add_tighter edges (t1, t2) (cst, loc)) ws;
    cmp_v, edges
  let find_opt (_, edges) k = Hashtbl.find_opt edges k
  let unsplit = unexpand_sides_cst
  let fold f (cmp_v, edges) acc =
    Hashtbl.fold (fold_side_bound unsplit ~cmp_v f) edges acc
end

module ExactSideTable : SideTable = struct
  type key = (mon * num) list * (mon * num) list
  type t = (var_name -> var_name -> int) * (num * loc) CombPairMap.t
  let build ~cmp_v ws =
    cmp_v, w_transitive_cl (List.map split_sides_w ws)
  let of_closed ~cmp_v ws =
    cmp_v, List.fold_left (fun edges w ->
        let left, right, cst, loc = split_sides_w w in
        add_tighter_w (left, right) (cst, loc) edges)
      CombPairMap.empty ws
  let find_opt (_, edges) k = CombPairMap.find_opt k edges
  let unsplit = unsplit_sides_w
  let fold f (cmp_v, edges) acc =
    CombPairMap.fold (fold_side_bound unsplit ~cmp_v f) edges acc
end

let choose_side_table all_fit =
  if all_fit then (module TermSideTable : SideTable)
  else (module ExactSideTable : SideTable)

(* [b ≤ 0] implies [a ≤ 0] by itself exactly when [a - b] is a
   nonpositive constant: the rows share their linear part and [a] has the
   smaller constant. So the rows a set implies are found by looking up the
   linear part in an index that keeps the largest constant of each, with
   zero coefficients dropped from the key. *)
let redund_key vars = List.filter (fun (_, k) -> k <>/ !/0) vars
let redund_add (vars, cst, lc) index =
  affine_add ~is_lhs:true (redund_key vars, cst, lc) index
let redund_index ineqn = List.fold_right redund_add ineqn affine_empty

let check_one_redund index (vars, cst, lc as a) =
  (* A result [0=0] may represent a violation of strict inequality. *)
  taut_strict_ineq a ||
  affine_mem ~is_lhs:true (redund_key vars, cst, lc) index

(* Checks redundancy only with respect to a single other atom. A later
   row is dropped when an earlier kept row, or a row of [index], implies
   it. *)
let keep_one_nonredund ~index l =
  let rec loop index acc = function
    | [] -> List.rev acc
    | a::l ->
      if check_one_redund index a then loop index acc l
      else loop (redund_add a index) (a::acc) l in
  loop index [] l

(* Merges the sorted new rows [l1] into the sorted worklist [l2]. A row of
   either list implied by one row of the other is dropped, and so is a new
   row implied by an earlier new row. The surviving worklist rows cannot
   imply a surviving new row, so the merge consults only the new rows it
   has already placed. *)
let merge_one_nonredund ~cmp_w l1 l2 =
  match l1 with
  | [] -> List.filter (fun e -> not (taut_strict_ineq e)) l2
  | _ ->
  (* The worklist can hold thousands of rows. Only those that share their
     linear part with a new row can imply one or be implied by one. *)
  let index1 = redund_index l1 and index2 = ref affine_empty in
  let l2 = List.filter (fun (vars, _, _ as e) ->
      if not (CombMap.mem (redund_key vars) index1) then not (taut_strict_ineq e)
      else not (check_one_redund index1 e) &&
           (index2 := redund_add e !index2; true)) l2 in
  let l1 = List.filter (fun e -> not (check_one_redund !index2 e)) l1 in
  let rec aux index acc = function
    | [], l -> List.rev_append acc l
    | l, [] -> List.rev_append acc (keep_one_nonredund ~index l)
    | e1::tl1, (e2::_ as l2) when cmp_w e1 e2 <= 0 ->
      if check_one_redund index e1
      then aux index acc (tl1, l2)
      else aux (redund_add e1 index) (e1::acc) (tl1, l2)
    | l1, e2::tl2 ->
      aux index (e2::acc) (l1, tl2) in
  aux affine_empty [] (l1, l2)

(* FIXME: should we assume order? *)
let no_scope_viol ~cmp_v ~upward_of ~bvs (vars, _, _) =
  let all_vs = concat_map (fun (m, _) -> Coord.var_list m) vars in
  let vs = List.filter (fun v -> VarSet.mem v bvs) all_vs in
  let leq v1 v2 = cmp_v v1 v2 <> Right_of in
  if vs = [] then true
  else
    let v = maximum ~leq vs in
    List.for_all
      (fun u ->
         (* Case of a parameter candidate. *)
         not (VarSet.mem u bvs) && cmp_v v u = Left_of ||
         u = v || upward_of u v || cmp_v v u = Same_params)
      all_vs

let no_scope_viol_atom ~cmp_v ~upward_of ~bvs = function
  | Leq_w w -> no_scope_viol ~cmp_v ~upward_of ~bvs w
  | Eq_w w -> no_scope_viol ~cmp_v ~upward_of ~bvs w
  | Opti_w ((vars1, cst1, lc1), (vars2, _, _)) ->
    no_scope_viol ~cmp_v ~upward_of ~bvs (vars1 @ vars2, cst1, lc1)
  | Subopti_w ((vars1, cst1, lc1), (vars2, _, _)) ->
    no_scope_viol ~cmp_v ~upward_of ~bvs (vars1 @ vars2, cst1, lc1)

(* Assumption: [m0] is downstream of all [vars] *)
let quant_viol uni_v cmp_v ~storeable bvs m0 vars =
  let leq v1 v2 = cmp_v v1 v2 >= 0 in
  let all_vs = Coord.var_list m0 @ concat_map (fun (m, _) -> Coord.var_list m) vars in
  let v = maximum ~leq all_vs in
  let res = uni_v v &&
            if storeable then VarSet.mem v bvs
            else not (VarSet.mem v bvs) in
  res

let split_formula cnj =
  List.fold_left (fun (eqn, ineqn, optis, suboptis) ->
      function
      | Eq_w w -> w::eqn, ineqn, optis, suboptis
      | Leq_w w -> eqn, w::ineqn, optis, suboptis
      | Opti_w w12 -> eqn, ineqn, w12::optis, suboptis
      | Subopti_w w12 -> eqn, ineqn, optis, w12::suboptis)
    ([],[],[],[]) cnj

let split_flatten ?(charge=ignore) ~cmp_v cnj =
  split_formula (flatten_formula ~charge ~cmp_v cnj)

(* Note: w1 and w2 are just passed without change, unlike what
   [NumDefs.direct_opti] does. Only degree-1 variables that do not also
   occur inside higher-degree monomials of [w1] or [w2] are candidates. *)
let direct_opti ((vars1,cst1,lc1 as w1), (vars2,cst2,lc2 as w2)) =
  let lin_vars vars =
    List.fold_left (fun acc (m, _) ->
        match Coord.as_var m with Some v -> VarSet.add v acc | None -> acc)
      VarSet.empty vars in
  let nonlin_vars vars =
    List.fold_left (fun acc (m, _) ->
        if Coord.degree m >= 2 then VarSet.union (Coord.vars m) acc else acc)
      VarSet.empty vars in
  let cand = VarSet.diff (VarSet.inter (lin_vars vars1) (lin_vars vars2))
      (VarSet.union (nonlin_vars vars1) (nonlin_vars vars2)) in
  let cand = VarSet.filter
      (fun v -> Num.sign_num (List.assoc (V [v]) vars1) =
                Num.sign_num (List.assoc (V [v]) vars2)) cand in
  try
    let v = VarSet.choose cand in
    let s = Num.sign_num (List.assoc (V [v]) vars1) in
    Some (v, cand, s>0, w1, w2)
  with Not_found -> None

(* Transitive closure of one sides of inequalities. If [is_left=true],
   then find all smaller expressions, otherwise find all larger
   expressions. *)
let trans_wset ~cmp_v ineqs is_left wn =
  let rec proj acc wn =
    match wn with
    | [] -> acc
    | ([], _, _ as w)::wn -> proj (WSet.add w acc) wn
    | ((v,k)::vars, cst, loc as w)::wn ->
      let left, right =
        try List.assoc v ineqs
        with Not_found -> WSet.empty, WSet.empty in
      let is_left = if k </ !/0 then not is_left else is_left in
      let more = if is_left then left else right in
      let w1 = vars, cst, loc in
      let more =
        List.map (fun w2 -> sum_w ~cmp_v (mult k w2) w1)
          (WSet.elements more) in
      proj (WSet.add w acc) (more @ wn) in
  proj WSet.empty wn


(* One count of created rows, shared by every solve it is passed to.
   Negative [n] signals an overflowed charge and trips the limit immediately. *)
let row_charge ?(on_limit=ignore) = function
  | None -> ignore
  | Some limit ->
    let rows = ref 0 in
    fun n ->
      if n < 0 || n > limit - !rows then (on_limit !rows; raise (Projection_limit Rows));
      rows := !rows + n


let trans_affine ?(charge=ignore) ~cmp_v (ineqs : ineqs) ~is_lhs wn =
  let rec proj acc wn =
    match wn with
    | [] -> acc
    | ([], _, _ as w)::wn -> proj (affine_add ~is_lhs w acc) wn
    | ((m,k)::vars, cst, loc as w)::wn ->
      let left, right =
        try MonMap.find m ineqs
        with Not_found -> affine_empty, affine_empty in
      let is_left = if k </ !/0 then not is_lhs else is_lhs in
      let more = if is_left then left else right in
      let w1 = vars, cst, loc in
      let more = affine_to_ineqn more in
      charge (List.length more);
      let more = List.map (fun w2 -> sum_w ~cmp_v (mult k w2) w1) more in
      proj (affine_add ~is_lhs w acc) (more @ wn) in
  proj affine_empty wn

type quant_viol_response =
    Store_viol of VarSet.t | Fail_viol of VarSet.t | Ignore_viol

type proj_reducer =
  cmp_m:(mon -> mon -> int) ->
  ineqs ->
  w list ->
  w list ->
  w list * w list

let solve_aux ~use_quants ?(round_int=false) ?(strict=false) ?(charge=ignore)
    ?reduce_pending
    ~eqs ~ineqs ~eqs' ~optis ~suboptis ~eqn ~ineqn ~cnj ~cnj'
    ~cmp_v ~cmp_w uni_v =
  let round_int = round_int && not strict in
  let storeable, use_quants, bvs = match use_quants with
    | Ignore_viol -> false, false, VarSet.empty
    | Store_viol bvs -> true, true, bvs
    | Fail_viol bvs -> false, true, bvs in
  let eqs, eqs'_popped =
    if MonMap.is_empty eqs' then eqs, []
    else
      let kept, popped = apply_sb_to_eqs ~charge ~cmp_v ~sb:eqs' eqs in
      monmap_merge kept eqs', popped in
  (* A substitution can round both sides of an old pivot inward. Pair
     the updated sides, including bounds from a rational premise state. *)
  let ineqs, ineqn =
    if round_int then MonMap.empty, unsolve ineqs @ ineqn
    else ineqs, ineqn in
  let eqs_implicits = ref [] in
  let round_rows rows =
    if round_int then List.map round_closed_row rows else rows in
  let apply_sb_to_ineqs ~eqs sb ineqs =
    if MonMap.is_empty sb || MonMap.is_empty ineqs then ineqs, [] else
    let cmp_m = cmp_mon cmp_v in
    let sb_rhs_hits_eqs =
      MonMap.exists (fun _ (mons, _, _) ->
          List.exists (fun (m', _) -> sb_touches_mon eqs m') mons) sb in
    let popped = ref [] in
    let kept =
      MonMap.filter_map (fun m (wl, wr) ->
          if sb_touches_mon sb m then (
            let m_w =
              match MonMap.find_opt m sb with
              | Some w_m -> w_m
              | None -> subst_w ~charge ~cmp_v sb ([m, !/1], !/0, dummy_loc) in
            let from_l = affine_map_to_list (fun lhs ->
                diff ~cmp_v (subst_w ~charge ~cmp_v sb lhs) m_w) wl in
            let from_r = affine_map_to_list (fun rhs ->
                diff ~cmp_v m_w (subst_w ~charge ~cmp_v sb rhs)) wr in
            popped := from_l @ from_r @ !popped;
            None)
          else
            let needs_pop w w' =
              displaced ~cmp_m ~check_keys:(sb_rhs_hits_eqs || w_has_nonlinear w)
                ~is_key:(sb_touches_mon eqs) m w' in
            let sub_side ~is_lhs ohs af popped =
              CombMap.fold (fun mons (cst, lc) (acc_af, acc_pop) ->
                  let w = mons, cst, lc in
                  match subst_w_opt ~charge ~cmp_v sb w with
                  | None -> affine_add ~is_lhs w acc_af, acc_pop
                  | Some w' ->
                    if not (needs_pop w w') then (
                      if affine_mem ~is_lhs:(not is_lhs) w' ohs then (
                        let mons', cst', lc' = w' in
                        eqs_implicits := ((m, !/(-1)) :: mons', cst', lc') :: !eqs_implicits);
                      affine_add ~is_lhs w' acc_af, acc_pop)
                    else
                      let row =
                        if is_lhs then sum_w ~cmp_v ([m, !/(-1)], !/0, lc) w'
                        else diff ~cmp_v ([m, !/1], !/0, lc) w' in
                      acc_af, row :: acc_pop)
                af (affine_empty, popped) in
            let wl', p = sub_side ~is_lhs:true wr wl !popped in
            let wr', p = sub_side ~is_lhs:false wl' wr p in
            popped := p;
            if CombMap.is_empty wl' && CombMap.is_empty wr' then None
            else Some (wl', wr'))
        ineqs in
    kept, !popped in
  let ineqs, ineqs'_popped = apply_sb_to_ineqs ~eqs eqs' ineqs in
  let more_eqn, more_ineqn, more_optis, more_suboptis =
    split_flatten ~charge ~cmp_v cnj in
  let more_eqn', more_ineqn', more_optis', more_suboptis' =
    split_formula cnj' in
  let more_eqn = eqs'_popped @ more_eqn' @ more_eqn
  and more_ineqn = more_ineqn' @ more_ineqn
  and more_optis = more_optis' @ more_optis
  and more_suboptis = more_suboptis' @ more_suboptis in
  let eqn = eqn @ more_eqn in
  let optis = optis @ more_optis in
  let suboptis = suboptis @ more_suboptis in
  (* [cmp_w] ties rows with the same first term, so the order given decides
     which is projected first. Bounds that [eqs'] displaces go before the new
     rows, like those that [eqn] displaces below. *)
  let ineqn0 = ineqs'_popped @ if more_ineqn = [] then ineqn else ineqn @ more_ineqn in
  assert (not strict || eqn = []);
  let eqn =
    if MonMap.is_empty eqs then eqn
    else List.map (subst_w ~charge ~cmp_v eqs) eqn in
  let ineqn0 =
    if MonMap.is_empty eqs then ineqn0
    else List.map (subst_w ~charge ~cmp_v eqs) ineqn0 in
  let optis1 = List.map (subst_w ~charge ~cmp_v eqs) (flat2 optis) in
  let ineqn = ineqn0 @ optis1 in
  let eqn = List.map
    (fun (vars, cst, loc) ->
      List.filter (fun (_,k)->k <>/ !/0) vars, cst, loc) eqn in
  let eqn = List.sort cmp_w eqn in
  let quant_viol_cnj = ref [] in
  let reduce_popped acc popped =
    if popped = [] || acc = [] then popped else
    let acc_sb = monmap_of_assoc acc in
    List.map (subst_w ~charge ~cmp_v acc_sb) popped in
  let rec elim acc = function
    | [] -> List.rev acc
    | ((m, k)::vars, cst, loc as w)::eqn
        when storeable && quant_viol uni_v cmp_v ~storeable bvs m vars ->
      quant_viol_cnj := Eq_w w :: !quant_viol_cnj;
      let w_sb = m, mult (!/(-1) // k) (vars, cst, loc) in
      let acc, popped = apply_one_sb ~charge ~cmp_v w_sb acc in
      let popped = reduce_popped acc popped in
      let eqn = List.map (subst_one ~charge ~cmp_v w_sb) eqn in
      let eqn = if popped = [] && Coord.degree m > 1 then eqn else List.sort cmp_w (popped @ eqn) in
      elim (w_sb::acc) eqn
    | ((m, k)::vars, cst, loc)::eqn
        when use_quants &&
             quant_viol uni_v cmp_v ~storeable:false bvs m vars ->
      fail_row "Quantifier violation (numeric equation)" ((m,k)::vars,cst,loc)
    | ((m, k)::vars, cst, loc)::eqn ->
      let w_sb = m, mult (!/(-1) // k) (vars, cst, loc) in
      let acc, popped = apply_one_sb ~charge ~cmp_v w_sb acc in
      let popped = reduce_popped acc popped in
      let eqn = List.map (subst_one ~charge ~cmp_v w_sb) eqn in
      let eqn = if popped = [] && Coord.degree m > 1 then eqn else List.sort cmp_w (popped @ eqn) in
      elim (w_sb::acc) eqn
    | ([], cst, loc)::eqn when cst =/ !/0 -> elim acc eqn
    | ([], cst, loc)::eqn ->
      let msg =
        "Failed numeric equation ("^Num.string_of_num cst^"=0)" in
      raise (Terms.Contradiction (Num_sort, msg, None, loc)) in
  (* [eqn0] and [ineqn0] store the unprocessed but substituted new
     equations and inequalities. *)
  let eqn0 = eqn in
  let eqn = monmap_of_assoc (elim [] eqn) in
  let ineqn = if MonMap.is_empty eqn then ineqn
    else List.map (subst_w ~charge ~cmp_v eqn) ineqn in
  let eqs, eqs_popped =
    if MonMap.is_empty eqn then eqs, []
    else apply_sb_to_eqs ~charge ~cmp_v ~sb:eqn eqs in
  eqs_implicits := eqs_popped @ !eqs_implicits;
  (* inequalities [left <= m] and [m <= right] *)
  let ineqs, more_ineqn = apply_sb_to_ineqs ~eqs eqn ineqs in
  let ineqn = List.sort cmp_w (more_ineqn @ ineqn) in
  let project m (vars, cst, loc as lhs) rhs =
    if equal_w ~cmp_v lhs rhs
    then
      let w = (m, !/(-1))::vars, cst, loc in
      if strict then
        fail_row "Failed numeric strict inequality" w
      else Right (norm_w ~cmp_v w)
    else Left (diff ~cmp_v lhs rhs) in
  let rec proj (ineqs : ineqs) implicits ineqn0 =
    let handle_proj m k vars cst loc ineqn =
      let trans_affine = trans_affine ~charge ~cmp_v ineqs in
      let left, right =
        try MonMap.find m ineqs
        with Not_found -> affine_empty, affine_empty in
      let ineq_l, ineq_r, (more_ineqn, more_implicits) =
        (* Change sides wrt. to monomial [m]. *)
        let ohs = mult (!/(-1) // k) (vars, cst, loc) in
        if k >/ !/0
        then
          (if not strict && affine_mem ~is_lhs:false ohs right
           then [], [], ([], [])
           else (charge (CombMap.cardinal left);
                 [], [ohs],
                 affine_partition_map (fun lhs -> project m lhs ohs) left))
        else
          (if not strict && affine_mem ~is_lhs:true ohs left
           then [], [], ([], [])
           else (charge (CombMap.cardinal right);
                 [ohs], [],
                 affine_partition_map (fun rhs -> project m ohs rhs) right)) in
      let more_ineqn = List.filter
        (function
        | [], cst, _
          when (strict && cst </ !/0) || (not strict && cst <=/ !/0) ->
          false
        | [], cst, loc ->
          fail_row "Failed numeric inequality" ([m,!/(-1)],cst,loc)
        | _ -> true)
        (round_rows more_ineqn) in
      let more_ineqn = List.sort cmp_w more_ineqn in
      let more_ineqn, ineqn =
        match reduce_pending with
        | Some reduce
          when more_ineqn <> [] && not strict && not round_int &&
               not use_quants ->
          reduce ~cmp_m:(cmp_mon cmp_v) ineqs more_ineqn ineqn
        | _ -> more_ineqn, ineqn in
      let ineqn =
        merge_one_nonredund ~cmp_w more_ineqn ineqn in
      let trans_affine ~is_lhs rows =
        let bounds = trans_affine ~is_lhs rows in
        if round_int then
          affine_map ~is_lhs (round_bound ~is_lhs m) bounds
        else bounds in
      let more_ineqs =
        affine_union ~is_lhs:true
          (trans_affine ~is_lhs:true ineq_l) left,
        affine_union ~is_lhs:false
          (trans_affine ~is_lhs:false ineq_r) right in
      let ineqs = MonMap.add m more_ineqs ineqs in
      proj ineqs (more_implicits @ implicits) ineqn in
    match ineqn0 with
    | [] -> ineqs, implicits
    | ([], cst, _)::ineqn
        when (strict && cst </ !/0) || (not strict && cst <=/ !/0) ->
      proj ineqs implicits ineqn
    | ([], cst, loc)::_ ->
      raise (Terms.Contradiction
               (Num_sort,
                "Failed numeric inequality (cst="^
                  Num.string_of_num cst^")",
                None, loc))
    | ((m, k)::vars, cst, loc as w)::ineqn
        when storeable && quant_viol uni_v cmp_v ~storeable bvs m vars ->
      let old_ineq =
        try
          let lhs, rhs = MonMap.find m ineqs in
          let ohs = mult (!/(-1) // k) (vars, cst, loc) in
          if k >/ !/0 then affine_mem ~is_lhs:false ohs rhs
          else affine_mem ~is_lhs:true ohs lhs
        with Not_found -> false in
      if not old_ineq then
        quant_viol_cnj := Leq_w w :: !quant_viol_cnj;
      handle_proj m k vars cst loc ineqn
    | ((m, k)::vars, cst, loc)::ineqn
        when use_quants &&
             quant_viol uni_v cmp_v ~storeable:false bvs m vars ->
      fail_row "Quantifier violation (numeric inequality)" ((m,k)::vars,cst,loc)
    | ((m,k)::vars, cst, loc)::ineqn ->
      handle_proj m k vars cst loc ineqn in
  let solved_eqs = monmap_merge eqn eqs in
  let propagate holds prefer_first (m, n) =
    let m_vars, m_cst, _ as m = subst_w ~charge ~cmp_v solved_eqs m
    and n_vars, n_cst, _ as n = subst_w ~charge ~cmp_v solved_eqs n in
    if m_vars = [] && holds m_cst || n_vars = [] && holds n_cst then None
    else if m_vars = [] then Some (Right n)
    else if n_vars = [] then Some (Right m)
    else match diff ~cmp_v m n with
      | [], d, _ -> Some (Right (if prefer_first d then m else n))
      | _ -> Some (Left (m, n)) in
  (* Opti supplies both weak inequalities above and requires a zero arm.
     Subopti requires either arm to be nonpositive. *)
  let optis, more_implicits =
    partition_choice (map_some (propagate (fun c -> c =/ !/0) (fun d -> d >=/ !/0)) optis) in
  let suboptis, more_ineqn =
    partition_choice (map_some (propagate (fun c -> c <=/ !/0) (fun d -> d <=/ !/0)) suboptis) in
  (* After substitution an extremum can become unconditional. If a positive
     combination is a nonpositive constant, both arms cannot be positive. *)
  let suboptis = List.filter (function
      | (((x,a)::_,_,_ as left),((y,b)::_,_,_ as right)) when x=y && a */ b </ !/0 ->
        not (taut_w false (sum_w ~cmp_v (mult (minus_num b // a) left) right))
      | _ -> true) suboptis in
  let ineqs, implicits = proj ineqs (more_implicits @ !eqs_implicits)
      (keep_one_nonredund ~index:affine_empty (round_rows (more_ineqn @ ineqn))) in
  (* Substitution can make previously distinct extrema coincide. *)
  let optis = dedup_extrema optis and suboptis = dedup_extrema suboptis in
  
  (solved_eqs, ineqs, optis, suboptis), eqn0, ineqn0, WSet.elements (wset_of_list implicits),
  !quant_viol_cnj, (optis1, more_ineqn)

let state_ordered ~cmp_v (eqs, ineqs, optis, suboptis) =
  let cmp_m = cmp_mon cmp_v in
  let sorted_w (mons, _, _) = sorted_mons cmp_m mons in
  let pivoted m mons =
    (match mons with [] -> true | (m0, _) :: _ -> cmp_m m m0 < 0) &&
    sorted_mons cmp_m mons in
  MonMap.for_all (fun m (mons, _, _) -> pivoted m mons) eqs &&
  MonMap.for_all (fun m (wl, wr) ->
      CombMap.for_all (fun mons _ -> pivoted m mons) wl &&
      CombMap.for_all (fun mons _ -> pivoted m mons) wr)
    ineqs &&
  List.for_all (fun (w1, w2) -> sorted_w w1 && sorted_w w2) optis &&
  List.for_all (fun (w1, w2) -> sorted_w w1 && sorted_w w2) suboptis

(* The first term of a row becomes its pivot, and solved rows are reused under
   the pivots they have. Rows sorted by another order would be solved for the
   wrong variables. *)
let require_ordered ~cmp_v user state rows =
  let cmp_m = cmp_mon cmp_v in
  List.iter (fun (mons, _, _ as w) -> require_sorted ~cmp_m user mons [w]) rows;
  if not (state_ordered ~cmp_v state) then
    raise (Unsorted_row (Format.asprintf
        "%s: a state is not solved in the given variable order:@ %a" user
        pr_state state))

type num_solution = w_subst * ineqs * optis * suboptis

type solve_eqn_result = {
  state : num_solution;
  eqn : w list;
  ineqn : w list;
  implicits : w list;
  quant_viol : w_atom list;
  extremum_bounds : w list;
}

let solve_get_eqn ~use_quants ?(round_int=false) ?strict ?(charge=ignore)
    ?reduce_pending
    ?(eqs=MonMap.empty) ?(ineqs=MonMap.empty) ?(eqs'=MonMap.empty)
    ?(optis=[]) ?(suboptis=[]) ?(eqn=[]) ?(ineqn=[]) ?(cnj=[]) ?(cnj'=[])
    ~cmp_v ~cmp_w uni_v =
  if BuildProfile.check_rows then begin
    let rows = List.concat_map (function
        | Eq_w w | Leq_w w -> [w]
        | Opti_w (w1, w2) | Subopti_w (w1, w2) -> [w1; w2]) cnj' in
    require_ordered ~cmp_v "solve" (eqs, ineqs, optis, suboptis) (eqn @ ineqn @ rows);
    require_ordered ~cmp_v "solve" (eqs', MonMap.empty, [], []) []
  end;
  let all_implicit = ref [] in
  let all_eqn = ref [] in
  let all_ineqn = ref [] in
  let all_quant_viol_cnj = ref [] in
  let rec loop bounds ((eqs, ineqs, optis, suboptis as state),
                       eqn0, ineqn0, implicits, quant_viol_cnj,
                       (opti_bounds, subopti_bounds)) =
    (* An Opti supplies both bounds on entry. A Subopti supplies one
       only on the pass that resolves it, possibly the last pass. *)
    let bounds = match bounds with
      | None -> opti_bounds @ subopti_bounds
      | Some prev -> subopti_bounds @ prev in
    all_eqn := eqn0 @ !all_eqn;
    all_ineqn := ineqn0 @ !all_ineqn;
    all_quant_viol_cnj := quant_viol_cnj @ !all_quant_viol_cnj;
    if implicits = [] then state, bounds
    else (
      all_implicit := implicits @ !all_implicit;
      loop (Some bounds)
        (solve_aux ~use_quants ~round_int ?strict ~charge ?reduce_pending
           ~eqs ~ineqs ~optis ~suboptis
           ~eqn:implicits
           ~eqs':MonMap.empty
           ~ineqn:[] ~cnj:[] ~cnj':[] ~cmp_v ~cmp_w uni_v)) in
  if eqn=[] && (MonMap.is_empty eqs' || (MonMap.is_empty eqs && MonMap.is_empty ineqs)) &&
     ineqn=[] && optis=[] &&
     suboptis=[] && cnj=[] && cnj'=[]
  then {
    state = (monmap_merge eqs eqs', ineqs, [], []);
    eqn = [];
    ineqn = [];
    implicits = [];
    quant_viol = [];
    extremum_bounds = [];
  }
  else
    let state, extremum_bounds =
      loop None
        (solve_aux ~use_quants ~round_int ?strict ~charge ?reduce_pending
           ~eqs ~ineqs ~eqs' ~optis ~suboptis
           ~eqn ~ineqn ~cnj ~cnj' ~cmp_v ~cmp_w uni_v) in
    {
      state;
      eqn = !all_eqn;
      ineqn = !all_ineqn;
      implicits = !all_implicit;
      quant_viol = !all_quant_viol_cnj;
      extremum_bounds;
    }

let solve ?round_int ?strict ?charge ?reduce_pending
    ?eqs ?ineqs ?eqs' ?optis ?suboptis ?eqn ?ineqn ?cnj ?cnj'
    ~cmp_v ~cmp_w uni_v =
  let { state; _ } =
    solve_get_eqn ~use_quants:Ignore_viol ?round_int ?strict ?charge
      ?reduce_pending
      ?eqs ?ineqs ?eqs' ?optis ?suboptis ?eqn ?ineqn ?cnj ?cnj'
      ~cmp_v ~cmp_w uni_v in
  state

(* Reduced equations do not depend on the order they are added in. The
   inequalities start from the same solved [ineqs] as in [solve], and in the
   same order, so [charge] sees the same rows. Substitution charges rows too
   when it expands a product, and those can differ. *)
let solve_joined ?charge ~solved ~eqs ~ineqs ~optis ~suboptis ~ineqn
    ~cmp_v ~cmp_w uni_v =
  let joined, _, _, _ =
    solve ?charge ~eqs:solved ~eqn:(unsubst eqs) ~cmp_v ~cmp_w uni_v in
  solve ?charge ~eqs':joined ~ineqs ~optis ~suboptis ~ineqn ~cmp_v ~cmp_w uni_v

let fvs_w (vars, _, _) =
  List.fold_left (fun acc (m, _) -> VarSet.union (Coord.vars m) acc) VarSet.empty vars
let fvs_2w (w1, w2) = VarSet.union (fvs_w w1) (fvs_w w2)
let fvs_w_atom = function
  | Eq_w w
  | Leq_w w -> fvs_w w
  | Opti_w (w1, w2)
  | Subopti_w (w1, w2) -> VarSet.union (fvs_w w1) (fvs_w w2)
let fvs_w_formula = List.fold_left
    (fun acc a -> VarSet.union (fvs_w_atom a) acc) VarSet.empty

let varset_intersects s1 s2 =
  VarSet.exists (fun v -> VarSet.mem v s2) s1

type eq_component = {
  representative : var_name;
  mutable parent : eq_component option;
  mutable members : var_name list;
  mutable size : int;
}

let rec eq_component_root c =
  match c.parent with
  | None -> c
  | Some p ->
    let root = eq_component_root p in
    if root != p then c.parent <- p.parent;
    root

(* Every equation connects all its variables. Joining each variable to one
   anchor gives that connectivity without building a set for each equation.
   Constant bindings need no entries. *)
let eq_components eqs =
  if MonMap.is_empty eqs then None
  else
    let index = lazy (Hashtbl.create 8) in
    let root index v =
      match Hashtbl.find_opt index v with
      | Some c -> eq_component_root c
      | None ->
        let c = {representative = v; parent = None; members = [v]; size = 1} in
        Hashtbl.add index v c;
        c in
    let join small large =
      small.parent <- Some large;
      large.members <- List.rev_append small.members large.members;
      large.size <- large.size + small.size;
      small.members <- [] in
    let rec link anchor = function
      | [] -> ()
      | v :: vs ->
        if anchor <> v then (
          let index = Lazy.force index in
          let a = root index anchor and b = root index v in
          if a != b then
            if a.size < b.size then join a b else join b a);
        link anchor vs in
    let rec add_equation lhs terms =
      match lhs, terms with
      | [], [] -> ()
      | [], (m, _) :: rest -> add_equation (Coord.var_list m) rest
      | anchor :: vs, _ ->
        link anchor vs;
        List.iter (fun (m, _) -> link anchor (Coord.var_list m)) terms in
    let add m (terms, _, _) = add_equation (Coord.var_list m) terms in
    MonMap.iter add eqs;
    if Lazy.is_val index then Some (Lazy.force index) else None

let close_vs_with_components components vs =
  match components with
  | None -> vs
  | Some index ->
    let closed = ref vs and seen = ref VarSet.empty in
    VarSet.iter (fun v ->
        match Hashtbl.find_opt index v with
        | None -> ()
        | Some c ->
          let c = eq_component_root c in
          if not (VarSet.mem c.representative !seen) then (
            seen := VarSet.add c.representative !seen;
            closed := List.fold_left (fun s u -> VarSet.add u s)
                !closed c.members)) vs;
    !closed

(* Each component is a node in the union graph. A shared variable links a
   premise component to a candidate component.
   The one caller, [validate] in [abd_branches], passes [seeds] already
   closed through the candidate equations and already tested for direct
   overlap with [targets]. A seed's own candidate component therefore adds
   nothing, and the walk starts from the premise components of [seeds]. *)
let joint_components_touch premise candidate seeds targets =
  let seen_premise = ref VarSet.empty and seen_candidate = ref VarSet.empty in
  let enqueue index seen v work =
    match Hashtbl.find_opt index v with
    | None -> work
    | Some c ->
      let c = eq_component_root c in
      if VarSet.mem c.representative !seen then work
      else (
        seen := VarSet.add c.representative !seen;
        c.members :: work) in
  let rec visit = function
    | [] -> false
    | [] :: work -> visit work
    | (v :: vs) :: work ->
      VarSet.mem v targets ||
      visit (enqueue candidate seen_candidate v
               (enqueue premise seen_premise v (vs :: work))) in
  let work = VarSet.fold (fun v work -> enqueue premise seen_premise v work)
      seeds [] in
  visit work


let implies_case ?(round_int=false) ?charge ~cmp_v ~cmp_w uni_v eqs ineqs c_eqn c_ineqn
    c_optis c_suboptis =
  (*[* Format.printf "implies_case: prem=@ %a@\nconcl=@ %a@\n%!"
    pr_ans (eqs, ineqs) pr_eqnineqn (c_eqn, c_ineqn); *]*)
  let impossible_strict ws =
    try
      (* Keep the integer unit margin before a pivot divides the row. *)
      let closed, strict = if round_int then List.partition integer_row ws
        else [], ws in
      let eqs, ineqs =
        if closed = [] then eqs, ineqs else
          let ineqn = List.map (round_integer_row ~strict:true) closed in
          let eqs, ineqs, _, _ =
            solve ~round_int ?charge ~eqs ~ineqs ~ineqn ~cmp_v ~cmp_w uni_v in
          eqs, ineqs in
      if strict <> [] then
        ignore (solve ~strict:true ?charge ~eqs ~ineqs ~ineqn:strict ~cmp_v ~cmp_w uni_v);
      false
    with Terms.Contradiction _ -> true in
  let opposite = mult !/(-1) in
  let nonpositive w = impossible_strict [opposite w] in
  (* Each bound refers only to later variables in the elimination order.
     Once their forced equalities are known, matching bounds pin this
     variable to an affine form. Compute them only for unsolved equations. *)
  let implicit_eqs = lazy (
    let cmp_m = cmp_mon cmp_v in
    let bounds = List.sort (fun (m1, _) (m2, _) -> cmp_m m2 m1) (monmap_to_assoc ineqs) in
    List.fold_left (fun sb (m, (lower, upper)) ->
      if CombMap.is_empty lower || CombMap.is_empty upper then sb
      else
        let forms bounds = List.map (subst_w ?charge ~cmp_v sb) (affine_to_ineqn bounds) in
        let lows = wset_of_list (forms lower) in
        try MonMap.add m (List.find (fun w -> WSet.mem w lows) (forms upper)) sb
        with Not_found -> sb) MonMap.empty bounds) in
  let zero w =
    match subst_w ?charge ~cmp_v eqs w with
    | [], cst, _ -> cst =/ !/0
    | w ->
      let w = subst_w ?charge ~cmp_v (Lazy.force implicit_eqs) w in
      zero_p w || (round_int && integer_row w &&
                   nonpositive w && nonpositive (opposite w)) in
  List.for_all zero c_eqn
  && List.for_all nonpositive c_ineqn
  && List.for_all
    (fun (w1, w2) ->
       (* max(w1,w2) = 0: both are nonpositive and cannot both be negative. *)
       nonpositive w1 && nonpositive w2 && impossible_strict [w1; w2])
    c_optis
  && List.for_all
    (fun (w1, w2) -> impossible_strict [opposite w1; opposite w2])
    c_suboptis

(* A remaining disjunction can constrain a rigid index even when its
   individual affine forms have not become equations or bounds. First
   discharge consequences of the checked linear constraints. Otherwise
   keep the whole disjunction as an obligation at its predicate scope. *)
let solve_scoped ~use_quants ?charge ~eqs ~ineqs ~optis ~suboptis ?eqn ?ineqn ?cnj
    ~cmp_v ~cmp_w uni_v =
  let { state = (eqs, ineqs, optis, suboptis as state);
        eqn; ineqn; implicits = implicit; quant_viol = viol; _ } =
    solve_get_eqn ~use_quants ?charge ~eqs ~ineqs ~optis ~suboptis ?eqn ?ineqn ?cnj
      ~cmp_v ~cmp_w uni_v in
  let check is_eq (((vars, _, _), (vars', _, _)) as pair) =
    match vars @ vars' with
    | [] -> None
    | (v, _) :: rest ->
        let violates = quant_viol uni_v cmp_v in
        let collect, reject = match use_quants with
          | Store_viol bvs ->
              violates ~storeable:true bvs v rest,
              violates ~storeable:false bvs v rest
          | Fail_viol bvs -> false, violates ~storeable:false bvs v rest
          | Ignore_viol -> false, false in
        if not (collect || reject) then None else
        let opt, sub, atom = if is_eq then [pair], [], Opti_w pair
          else [], [pair], Subopti_w pair in
        if implies_case ?charge ~cmp_v ~cmp_w uni_v eqs ineqs [] [] opt sub then None
        else if collect then Some atom
        else raise (Terms.Contradiction
                      (Num_sort, "Quantifier violation (numeric extremum)",
                       None, w_atom_loc atom)) in
  let opt_viol = map_some (check true) optis in
  let sub_viol = map_some (check false) suboptis in
  state, eqn, ineqn, implicit, viol @ opt_viol @ sub_viol

(* Simultaneous case split on several opti and subopti
   disjunctions. Also include inequalities implied by opti atoms, in
   each choice. *)
let extremum_arms ~cmp_v ~intro_cho_ineq ~exact (u,v) =
  let choose a b =
    let rows = if exact then [Eq_w a; Leq_w b] else [Leq_w a] in
    if not intro_cho_ineq then rows else
      rows @ [Leq_w (if exact then diff ~cmp_v b a else diff ~cmp_v a b)] in
  [choose u v; choose v u]

let choice_arms ~cmp_v ~intro_cho_ineq optis suboptis =
  let arms = extremum_arms ~cmp_v ~intro_cho_ineq in
  List.map (arms ~exact:true) optis @ List.map (arms ~exact:false) suboptis

let case_split_limit_msg =
  "numeric extremum case split exhausted its projection row limit"

(* Total extremum arm choices held in [product arms] ([k * 2^k] for [k] binary
   extrema), or [None] on [int] overflow. At [abd_branches] this limits
   each branch to 512 cases under the default 8,192 limit. Nine extrema
   as in [opposite_result_bands] cost 4,608 picks. *)
let choice_arm_picks_cost arms =
  let rec go k prod = function
    | [] ->
      if k = 0 then Some 0
      else if prod > max_int / k then None
      else Some (k * prod)
    | alts :: rest ->
      let n = List.length alts in
      if n = 0 then Some 0
      else if prod > max_int / n then None
      else go (k + 1) (prod * n) rest in
  go 0 1 arms

(* Cumulative arm-product tuples expanded by [Aux.product arms], matching the
   branch-visit count of [exists_linear_case] and [project_exists_charged]
   ([2^(k+1) - 2] for [k] binary extrema), or [None] on [int] overflow. Used
   at pruning and disjunction-elimination sites so multi-extremum fixtures
   such as [crossing_caps] and [circular_result_keys] keep headroom. *)
let choice_expansion_cost arms =
  let rec go prod total = function
    | [] -> Some total
    | alts :: rest ->
      let n = List.length alts in
      if n = 0 then Some total
      else if prod > max_int / n then None
      else
        let next = prod * n in
        if next > max_int - total then None
        else go next (total + next) rest in
  go 1 0 arms

let charge_choice_arms ~cost ~charge arms =
  match cost arms with
  | Some 0 -> ()
  | Some amount -> charge amount
  | None -> charge (-1)

let choices ~cost ~charge ~cmp_v ~intro_cho_ineq optis suboptis =
  let arms = choice_arms ~cmp_v ~intro_cho_ineq optis suboptis in
  charge_choice_arms ~cost ~charge arms;
  List.map List.concat (product arms)


(* The remaining extremum atoms are disjunctions. Keep all of them in the
   state returned to callers, but visit only as many linear cases as needed. *)
let rec exists_linear_case ?round_int ?(charge=ignore) ~cmp_v ~cmp_w uni_v accepts eqs ineqs = function
  | [] -> accepts eqs ineqs
  | arms :: rest ->
    List.exists (fun arm ->
        charge 1;
        let eqn, ineqn, _, _ = split_formula arm in
        try
          let eqs, ineqs, _, _ =
            solve ?round_int ~charge ~eqs ~ineqs ~eqn ~ineqn ~cmp_v ~cmp_w uni_v in
          exists_linear_case ?round_int ~charge ~cmp_v ~cmp_w uni_v accepts eqs ineqs rest
        with Terms.Contradiction _ -> false) arms

let implies ?round_int ?charge ~cmp_v ~cmp_w uni_v eqs ineqs optis suboptis c_eqn c_ineqn
    c_optis c_suboptis =
  let proves eqs ineqs =
    implies_case ?round_int ?charge ~cmp_v ~cmp_w uni_v eqs ineqs c_eqn c_ineqn c_optis c_suboptis in
  proves eqs ineqs ||
  ((optis <> [] || suboptis <> []) &&
   not (exists_linear_case ?round_int ?charge ~cmp_v ~cmp_w uni_v (fun e i -> not (proves e i))
          eqs ineqs (choice_arms ~cmp_v ~intro_cho_ineq:true optis suboptis)))


(* A streamlined portion of the [solve] algorithm dealing with
   inequalities. *)
let implies_ineq ~charge ~cmp_v ~cmp_w ineqs ineq =
  if BuildProfile.check_rows then
    require_ordered ~cmp_v "implies_ineq" (MonMap.empty, ineqs, [], []) [ineq];
  let project v (vars, cst, loc as lhs) rhs =
    if equal_w ~cmp_v lhs rhs
    then
      (*[* let w = (v, !/(-1))::vars, cst, loc in
        Format.printf "NumS.implies_ineq: fail-- strict ineq=@ %a@\n%!"
        pr_w w; *]*)
      raise (Terms.Contradiction
               (Num_sort, "Failed numeric strict inequality",
                None, loc))
    else diff ~cmp_v lhs rhs in
  let rec proj (ineqs : ineqs) ineqn0 =
    let handle_proj m k vars cst loc ineqn =
      let trans_affine = trans_affine ~charge ~cmp_v ineqs in
      let left, right =
        try MonMap.find m ineqs
        with Not_found -> affine_empty, affine_empty in
      let ineq_l, ineq_r, more_ineqn =
        (* Change sides wrt. to monomial [m]. *)
        let ohs = mult (!/(-1) // k) (vars, cst, loc) in
        if k >/ !/0
        then (
          charge (CombMap.cardinal left);
          [], [ohs], affine_map ~is_lhs:true
            (fun lhs -> project m lhs ohs) left)
        else (
          charge (CombMap.cardinal right);
          [ohs], [], affine_map ~is_lhs:false
            (fun rhs -> project m ohs rhs) right) in
      let more_ineqn = affine_to_ineqn more_ineqn in
      let more_ineqn = List.filter
          (function
            | [], cst, _ when cst </ !/0 ->
              false
            | [], cst, loc ->
              raise (Terms.Contradiction
                       (Num_sort, "Failed numeric inequality",
                        None, loc))
            | _ -> true)
          more_ineqn in
      let ineqn =
        merge_one_nonredund ~cmp_w (List.sort cmp_w more_ineqn) ineqn in
      let more_ineqs =
        affine_union ~is_lhs:true
          (trans_affine ~is_lhs:true ineq_l) left,
        affine_union ~is_lhs:false
          (trans_affine ~is_lhs:false ineq_r) right in
      let ineqs = MonMap.add m more_ineqs ineqs in
      proj ineqs ineqn in
    match ineqn0 with
    | [] -> ()
    | ([], cst, _)::ineqn when cst </ !/0 ->
      proj ineqs ineqn
    | ([], cst, loc)::_ ->
      (*[* Format.printf "NumS.implies_ineq: fail-- ineq=@ %a@\n%!"
        pr_w ([], cst, loc); *]*)
      raise (Terms.Contradiction
               (Num_sort,
                "Failed numeric inequality (cst="^
                  Num.string_of_num cst^")",
                None, loc))
    | ((v,k)::vars, cst, loc)::ineqn ->
      handle_proj v k vars cst loc ineqn in
  try proj ineqs [mult !/(-1) ineq];
    (*[* Format.printf "NumS.implies_ineq: false@ ineq=%a@\n%!"
      pr_w ineq; *]*)
    false
  with Terms.Contradiction _ ->
    (*[* Format.printf "NumS.implies_ineq: true@ ineq=%a@\n%!"
      pr_w ineq; *]*)
    true


let order_rows order (vars1,_,_) (vars2,_,_) =
    match vars1, vars2 with
    | [], [] -> 0
    | _, [] -> -1
    | [], _ -> 1
    | (m1,_)::_, (m2,_)::_ -> cmp_mon order m1 m2


let make_cmp_with_clone ?(within = fun v1 v2 -> compare v2 v1) q =
  (* Order: variables more to the right in the quantifier should be more
     to the left in the sum. Keep a per-closure chain of ranked variables so
     the returned comparator is a strict total order for every [q]. *)
  if q.cmp_v == Defs.empty_q.cmp_v then
    let cmp v1 v2 = if v1 == v2 then 0 else within v1 v2 in
    cmp, (fun () -> cmp)
  else
  let rec make_from ranks init_ordered init_count =
    let ordered = ref init_ordered in
    let count = ref init_count in
    let place v =
      let n = !count in
      let arr = !ordered in
      let lo = ref 0 and hi = ref n in
      for i = 0 to n - 1 do
        match q.cmp_v v arr.(i) with
        | Left_of -> lo := i + 1
        | Right_of -> if i < !hi then hi := i
        | Same_params | Same_quant -> ()
      done;
      let start, stop =
        if !lo <= !hi then !lo, !hi
        else
          let hi' = ref n in
          for i = !lo to n - 1 do
            if q.cmp_v v arr.(i) = Right_of && i < !hi' then hi' := i
          done;
          !lo, !hi' in
      let rec find i =
        if i >= stop then stop
        else if within v arr.(i) < 0 then i
        else find (i + 1) in
      let idx = find start in
      let arr =
        if n < Array.length arr then arr
        else
          let cap = if n = 0 then 16 else n * 2 in
          let a = Array.make cap v in
          Array.blit arr 0 a 0 n;
          ordered := a;
          a in
      if idx < n then Array.blit arr idx arr (idx + 1) (n - idx);
      arr.(idx) <- v;
      for i = idx to n do
        Hashtbl.replace ranks arr.(i) i
      done;
      count := n + 1 in
    let ensure v =
      if not (Hashtbl.mem ranks v) then place v in
    let cmp v1 v2 =
      if v1 == v2 then 0
      else
        try Int.compare (Hashtbl.find ranks v1) (Hashtbl.find ranks v2)
        with Not_found ->
          if v1 = v2 then 0
          else (
            ensure v1;
            ensure v2;
            Int.compare (Hashtbl.find ranks v1) (Hashtbl.find ranks v2)) in
    let clone () =
      fst (make_from (Hashtbl.copy ranks) (Array.copy !ordered) !count) in
    cmp, clone in
  make_from (Hashtbl.create 16) [||] 0

let make_cmp ?within q = fst (make_cmp_with_clone ?within q)

let expand_eqineqs eqs ineqs =
  let ans = List.map (expand_atom true) (unsubst eqs) in
  ans @ List.map (expand_atom false) (unsolve ineqs)


type state = w_subst * ineqs * optis * suboptis
let empty_state = MonMap.empty, MonMap.empty, [], []

let state_has_nonlinear (eqs, ineqs, optis, suboptis) =
  MonMap.exists (fun m w -> Coord.degree m >= 2 || w_has_nonlinear w) eqs ||
  MonMap.exists (fun m (wl, wr) ->
      Coord.degree m >= 2 || affine_exists w_has_nonlinear wl ||
      affine_exists w_has_nonlinear wr) ineqs ||
  List.exists (fun (w1, w2) -> w_has_nonlinear w1 || w_has_nonlinear w2) optis ||
  List.exists (fun (w1, w2) -> w_has_nonlinear w1 || w_has_nonlinear w2) suboptis

let formula_of_state (eqs, ineqs, optis, suboptis) =
  let cnj = expand_eqineqs eqs ineqs in
  map_append (fun ((_,_,lc as w1), w2) ->
      let t1 = expand_w w1 and t2 = expand_w w2 in
      Opti (t1, t2, lc)) optis
    (map_append (fun ((_,_,lc as w1), w2) ->
      let t1 = expand_w w1 and t2 = expand_w w2 in
      Subopti (t1, t2, lc))
    suboptis cnj)

(* Solved numeric states use the unrestricted variable order of make_cmp. *)
let state_cmp_v v1 v2 = compare v2 v1
let state_cmp_w = order_rows state_cmp_v

(* Normalize and re-solve an imported state only when its stored pivots or
   monomial lists do not already follow [cmp_v] (for example, a [holds] state
   passed to [satisfiable], or a partial-order [holds] state extended under a
   fresh [make_cmp] closure). *)
let rekey_state ?charge ~cmp_v ~cmp_w ((eqs, ineqs, optis, suboptis) as state) =
  if state_ordered ~cmp_v state then state
  else
    let eqn = List.map (norm_w ~cmp_v) (unsubst eqs)
    and ineqn = List.map (norm_w ~cmp_v) (unsolve ineqs)
    and norm2 (w1, w2) = norm_w ~cmp_v w1, norm_w ~cmp_v w2 in
    let optis = List.map norm2 optis
    and suboptis = List.map norm2 suboptis in
    solve ?charge ~eqn ~ineqn ~optis ~suboptis ~cmp_v ~cmp_w (fun _ -> false)

let state_has_case ?round_int ?charge accepts (eqs, bounds, optis, suboptis) =
  exists_linear_case ?round_int ?charge ~cmp_v:state_cmp_v ~cmp_w:state_cmp_w (fun _ -> false) accepts eqs bounds
    (choice_arms ~cmp_v:state_cmp_v ~intro_cho_ineq:false optis suboptis)

let satisfiable_case_charged ~charge ?round_int ?state accepts cnj =
  let uni_v _ = false in
  let cmp_v = state_cmp_v and cmp_w = state_cmp_w in
  let eqs, ineqs, optis, suboptis = match state with
    | None -> None, None, None, None
    | Some st ->
      let eqs, ineqs, optis, suboptis = rekey_state ~charge ~cmp_v ~cmp_w st in
      Some eqs, Some ineqs, Some optis, Some suboptis in
  let eqs, ineqs, optis, suboptis =
    solve ~charge ?round_int ?eqs ?ineqs ?optis ?suboptis ~cnj ~cmp_v ~cmp_w uni_v in
  if not (state_has_case ~charge ?round_int accepts (eqs,ineqs,optis,suboptis)) then (
    let loc = List.fold_left (fun lc ((_, _, a), (_, _, b)) ->
        loc_union lc (loc_union a b)) dummy_loc (optis @ suboptis) in
    raise (Terms.Contradiction (Num_sort, "Incompatible numeric alternatives", None, loc)));
  eqs, ineqs, optis, suboptis

let satisfiable_case_exn ?max_rows ?round_int ?state accepts cnj =
  satisfiable_case_charged ~charge:(row_charge max_rows) ?round_int ?state accepts cnj

let satisfiable_exn ?max_rows ?round_int ?state cnj =
  satisfiable_case_exn ?max_rows ?round_int ?state (fun _ _ -> true) cnj

(* [Projection_limit] passes through: running out of rows is not a
   contradiction. *)
let satisfiable_charged ~charge ?round_int ?state cnj =
  try Right (satisfiable_case_charged ~charge ?round_int ?state (fun _ _ -> true) cnj)
  with Terms.Contradiction _ as e -> Left e

let satisfiable ?max_rows ?round_int ?state cnj =
  satisfiable_charged ~charge:(row_charge max_rows) ?round_int ?state cnj

let abd_projection_limit_msg = "numerical abduction exhausted its projection row limit"

let abduction_failed_msg = "numerical abduction failed"

let contradictory_arm_msg =
  "The numeric constraints that hold in an arm contradict each other"

let discarded_arm_msg =
  "A branch discarded as dead code is live and fails its requirement"

let clash_msg = "The numeric requirements contradict each other"

let intersect_integer_bound (lo, hi) (b, d) =
  let tighten op x = function None -> Some x | Some y -> Some (op x y) in
  if b </ !/0 then tighten max_num (ceiling_num (d // b)) lo, hi
  else if b >/ !/0 then lo, tighten min_num (floor_num (d // b)) hi
  else if d </ !/0 then raise Not_found else lo, hi

let implies_cnj_charged ~charge ?round_int state cnj =
  let uni_v _ = false in
  let cmp_v = state_cmp_v and cmp_w = state_cmp_w in
  match rekey_state ~charge ~cmp_v ~cmp_w state with
  | exception Terms.Contradiction _ -> true
  | eqs, ineqs, optis, suboptis ->
    let c_eqn, c_ineqn, c_optis, c_suboptis = split_flatten ~charge ~cmp_v cnj in
    implies ~charge ?round_int ~cmp_v ~cmp_w uni_v eqs ineqs optis suboptis
      c_eqn c_ineqn c_optis c_suboptis

let implies_cnj ?max_rows ?round_int state cnj =
  implies_cnj_charged ~charge:(row_charge max_rows) ?round_int state cnj

(* Solve each hidden-dependent linear case with private variables first.
   The solver has paired every lower bound with every upper bound. Its
   remaining bounds for a pivot mention only later variables, so a valuation
   of the retained rows extends in reverse pivot order over the rationals.
   With rounding, the rows still contain the integer projection. *)
let project_exists_charged ~charge ?round_int ?(exact=true) ~vars phi =
  let shared,dependent = List.partition (fun atom ->
      VarSet.is_empty (VarSet.inter vars (fvs_atom atom))) phi in
  if dependent=[] then [shared] else
  let cmp_v x y = match VarSet.mem x vars, VarSet.mem y vars with
    | true,false -> -1 | false,true -> 1 | _ -> compare x y in
  let cmp_w = order_rows cmp_v in
  let visible m _ = not (mon_has_any vars m) in
  let hidden_nonlinear_w (mons, _, _) =
    List.exists (fun (m, _) -> Coord.degree m >= 2 && mon_has_any vars m) mons in
  let check_exact eqs bounds =
    if exact &&
       (MonMap.exists (fun m w ->
            (Coord.degree m >= 2 && mon_has_any vars m) || hidden_nonlinear_w w) eqs ||
        MonMap.exists (fun m (wl, wr) ->
            (Coord.degree m >= 2 && mon_has_any vars m) ||
            affine_exists hidden_nonlinear_w wl ||
            affine_exists hidden_nonlinear_w wr) bounds)
    then raise Nonlinear_elimination in
  let independent pair = VarSet.is_empty (VarSet.inter vars (fvs_2w pair)) in
  let unrestricted _ = false in
  try
    let eqs,bounds,optis,suboptis =
      solve ~charge ?round_int ~cnj:dependent ~cmp_v ~cmp_w unrestricted in
    (* An equation can move a whole extremum onto public coordinates. Keep
       that atom intact so the projected domain still fits a single scheme. *)
    let common_o,branch_o = List.partition independent optis
    and common_s,branch_s = List.partition independent suboptis in
    let shared = shared @ formula_of_state (MonMap.empty,MonMap.empty,common_o,common_s) in
    let rec visit eqs bounds public cells = function
      | [] ->
        check_exact eqs bounds;
        let linear = expand_eqineqs (MonMap.filter visible eqs) (MonMap.filter visible bounds) in
        List.rev_append public linear :: cells
      | (exact_ext,pair)::rest ->
        (* An earlier arm may have determined the last private coordinate.
           The residual extremum can then travel intact with this cell. *)
        let pair = subst_2w ~charge ~cmp_v eqs pair in
        if independent pair then
          let atom = if exact_ext then expand_opti pair else expand_subopti pair in
          visit eqs bounds (atom::public) cells rest
        else
          List.fold_left (fun cells arm -> match cells with
              | []::_ -> cells
              | _ ->
                charge 1;
                try
                  let eqs,bounds,_,_ =
                    solve ~charge ?round_int ~eqs ~ineqs:bounds ~cnj':arm ~cmp_v ~cmp_w unrestricted in
                  visit eqs bounds public cells rest
                with Terms.Contradiction _ -> cells) cells
            (extremum_arms ~cmp_v ~intro_cho_ineq:false ~exact:exact_ext pair) in
    let pending = List.map (fun pair -> true,pair) branch_o @
                  List.map (fun pair -> false,pair) branch_s in
    let cells = visit eqs bounds [] [] pending in
    match cells with
    | []::_ -> [shared]
    | _ -> List.map (fun cell -> shared @ cell) (unique_sorted cells)
  with Terms.Contradiction _ -> []

let project_exists ?max_rows ?round_int ?exact ~vars phi =
  project_exists_charged ~charge:(row_charge max_rows) ?round_int ?exact ~vars phi


let atom_violations positive =
  let zero = Cst (0,1) in function
  | Eq (a,b,lc) -> [[positive lc a b]; [positive lc b a]]
  | Leq (a,b,lc) -> [[positive lc a b]]
  | Subopti (a,b,lc) -> [[positive lc a zero; positive lc b zero]]
  | Opti (a,b,lc) -> [[positive lc a zero]; [positive lc b zero];
                       [positive lc zero a; positive lc zero b]]


(* Whether [target] is an integer combination of [columns] plus a rational
   combination of [modulo]. Euclidean column operations preserve the integer
   span. At each row one pivot remains and its coefficient is forced. *)
let in_integer_span ?(modulo=[]) columns target =
  let zero = !/0 in
  let subtract column q pivot =
    Array.mapi (fun i a -> a -/ q */ pivot.(i)) column in
  let rec spans row columns target =
    if row = Array.length target then true else
    let zeros,nonzeros = List.partition (fun col -> col.(row) =/ zero) columns in
    match nonzeros with
    | [] -> target.(row) =/ zero && spans (row+1) zeros target
    | first :: rest ->
      let rec reduce a b =
        if b.(row) =/ zero then a,b else
        let q = quo_num a.(row) b.(row) in
        reduce b (subtract a q b) in
      let pivot,free = List.fold_left (fun (pivot,free) col ->
          let pivot,col = reduce pivot col in pivot,col::free) (first,zeros) rest in
      let q = target.(row) // pivot.(row) in
      is_integer_num q && spans (row+1) free (subtract target q pivot) in
  (* Each row of [modulo] clears its pivot from the rest. *)
  let rec clear columns target = function
    | [] -> spans 0 columns target
    | row :: rows ->
      match List.find_opt (fun i -> row.(i) <>/ zero)
              (List.init (Array.length row) Fun.id) with
      | None -> clear columns target rows
      | Some i ->
        let reduce col = subtract col (col.(i) // row.(i)) row in
        clear (List.map reduce columns) (reduce target) (List.map reduce rows) in
  clear columns target modulo

(* After projecting to integer coordinates, an integer solution of the
   solved equalities exists iff the target lies in the integer span of
   their coefficient columns. *)
let integer_equalities_possible eqs =
  let equations = unsubst eqs and zero = !/0 in
  if List.exists w_has_nonlinear equations then raise Nonlinear_elimination;
  List.for_all (fun (_,c,_) -> c =/ zero) equations ||
  let rows = Array.of_list (List.map norm_by_lcd equations) in
  let target = Array.map (fun (_,c,_) -> minus_num c) rows in
  let vars = Array.fold_left (fun vars row -> VarSet.union vars (fvs_w row)) VarSet.empty rows in
  let column v = Array.map (fun (terms,_,_) ->
      try List.assoc (V [v]) terms with Not_found -> zero) rows in
  in_integer_span (List.map column (VarSet.elements vars)) target

(* Each product is an unknown of its own, so the span test is linear. It works
   on expanded polynomials, not on the form in which the solver leaves the
   products, which depends on its order of variables. The solver sees only the
   facts without products, so their bounds do not meet the other equations. *)
let integer_term_modulo facts t =
  let linear, products = List.partition (not % NumDefs.is_nonlinear_atom) facts in
  match satisfiable linear with
  | Left _ -> false
  | Right (eqs, _, _, _) ->
    let relations =
      List.map poly_of_row (unsubst eqs)
      @ Aux.map_some (function
          | Eq (t1, t2, _) ->
            Some (add_poly (poly_of_term t1) (scale_poly !/(-1) (poly_of_term t2)))
          | Leq _ | Opti _ | Subopti _ -> None) products in
    let target = poly_of_term t in
    let monomials = List.sort_uniq compare (concat_map (fun (mons, _) ->
        List.map fst (NumDefs.MonMap.bindings mons)) (target :: relations)) in
    let vector (mons, cst) = Array.of_list
        (cst :: List.map (fun m ->
             try NumDefs.MonMap.find m mons with Not_found -> !/0) monomials) in
    let columns = (NumDefs.MonMap.empty, !/1)
                  :: List.map (fun m -> NumDefs.MonMap.singleton m !/1, !/0)
                    (List.filter Mon.is_int monomials) in
    in_integer_span ~modulo:(List.map vector relations)
      (List.map vector columns) (vector target)

let bounded_integer_cover_points = 32

let fvs_affine af acc =
  CombMap.fold (fun vars _ acc ->
      List.fold_left (fun acc (m, _) -> VarSet.union (Coord.vars m) acc) acc vars)
    af acc

let fvs_linear_state eqs bounds =
  let vars =
    MonMap.fold (fun m w acc ->
        VarSet.union (Coord.vars m) (VarSet.union (fvs_w w) acc))
      eqs VarSet.empty in
  MonMap.fold (fun m (wl, wr) acc ->
      VarSet.union (Coord.vars m) (fvs_affine wl (fvs_affine wr acc)))
    bounds vars

(* Decide whether a solved linear system over integer coordinates can still
   admit an integer tuple, using [integer_equalities_possible] and a bounded
   cover over the tightest directly bounded coordinate. When [on_limit = true]
   (the default for reachability callers), unbounded coordinates or point-budget
   exhaustion return [true] conservatively; when [on_limit = false] (used by
   inhabitation checks), those paths succeed only when a concrete integer tuple
   is directly constructed and verified against every equation and bound. *)
let try_triangular_int_witness eqs bounds all_vars =
  let ordered =
    List.sort (fun v1 v2 -> state_cmp_v v2 v1) (VarSet.elements all_vars) in
  let eval_w values (vars, c, _) =
    List.fold_left (fun acc (m, k) ->
        let prod =
          Coord.eval values m in
        acc +/ k */ prod) c vars in
  let rec assign values = function
    | [] -> Some values
    | v :: rest ->
      match MonMap.find_opt (V [v]) eqs with
      | Some w ->
        let n = eval_w values w in
        if is_integer_num n then assign (VarMap.add v n values) rest
        else None
      | None ->
        let lo, hi =
          match MonMap.find_opt (V [v]) bounds with
          | None -> None, None
          | Some (wl, wr) ->
            let endpoint combine sides =
              match affine_map_to_list (eval_w values) sides with
              | [] -> None
              | x :: xs -> Some (List.fold_left combine x xs) in
            Option.map ceiling_num (endpoint max_num wl),
            Option.map floor_num (endpoint min_num wr) in
        match lo, hi with
        | Some l, Some h when l >/ h -> None
        | _ ->
          let x = match lo with None -> !/0 | Some k -> max_num k !/0 in
          let n = match hi with None -> x | Some k -> min_num k x in
          if is_integer_num n then assign (VarMap.add v n values) rest
          else None in
  match assign VarMap.empty ordered with
  | None -> false
  | Some values ->
    MonMap.for_all (fun m w ->
        match Coord.as_var m with
        | Some v -> VarMap.find v values =/ eval_w values w
        | None -> false) eqs
    && MonMap.for_all (fun m (wl, wr) ->
        match Coord.as_var m with
        | Some v ->
          let xv = VarMap.find v values in
          CombMap.for_all (fun ms (c, lc) -> eval_w values (ms, c, lc) <=/ xv) wl
          && CombMap.for_all (fun ms (c, lc) -> xv <=/ eval_w values (ms, c, lc)) wr
        | None -> false) bounds

let bounded_integer_cell_possible ?(on_limit=true) ~charge ~budget eqs bounds =
  let rec search eqs bounds =
    if state_has_nonlinear (eqs, bounds, [], []) then raise Nonlinear_elimination;
    if not (integer_equalities_possible eqs) then false
    else
      let pinned =
        MonMap.fold (fun m _ acc ->
            match Coord.as_var m with
            | Some v -> VarSet.add v acc | None -> acc)
          eqs VarSet.empty in
      let all_vars = fvs_linear_state eqs bounds in
      if VarSet.exists (fun v -> var_sort v <> Int_sort) all_vars then on_limit
      else
        let unpinned = VarSet.elements (VarSet.diff all_vars pinned) in
        let const_bounds v =
          match MonMap.find_opt (V [v]) bounds with
          | None -> None, None
          | Some (wl, wr) ->
            Option.map (fun (c, _) -> ceiling_num c) (CombMap.find_opt [] wl),
            Option.map (fun (c, _) -> floor_num c) (CombMap.find_opt [] wr) in
        let intervals = List.map (fun v -> v, const_bounds v) unpinned in
        if List.exists (function _, (Some l, Some h) -> l >/ h | _ -> false) intervals
        then false
        else
          match unpinned with
          | [] -> true
          | [_] when MonMap.for_all (fun _ w -> integer_w w) eqs -> true
          | _ ->
            let inconclusive () =
              if on_limit then true
              else try_triangular_int_witness eqs bounds all_vars in
            let best =
              List.fold_left (fun acc -> function
                  | v, (Some l, Some h) ->
                    let span = h -/ l in
                    (match acc with
                     | Some (_, _, _, best_span) when best_span <=/ span -> acc
                     | _ -> Some (v, l, h, span))
                  | _ -> acc)
                None intervals in
            match best with
            | None -> inconclusive ()
            | Some (v, l, h, span) ->
              if span +/ !/1 >/ !/(!budget) then inconclusive ()
              else
                let rec try_points n =
                  if n >/ h then false
                  else if !budget <= 0 then inconclusive ()
                  else (
                    decr budget;
                    let eqn = [([V [v], !/1], minus_num n, dummy_loc)] in
                    match solve ~round_int:true ~charge ~eqs ~ineqs:bounds ~eqn
                            ~cmp_v:state_cmp_v ~cmp_w:state_cmp_w (fun _ -> false) with
                    | eqs', bounds', _, _ ->
                      search eqs' bounds' || try_points (n +/ !/1)
                    | exception Terms.Contradiction _ -> try_points (n +/ !/1)) in
                try_points l in
  search eqs bounds


let satisfiable_sorted_charged ~charge ?(on_limit=true) ?(max_points = bounded_integer_cover_points) cnj =
  let budget = ref max_points in
  let accept eqs bounds =
    if state_has_nonlinear (eqs, bounds, [], []) then on_limit
    else
      let vars = fvs_linear_state eqs bounds in
      let int_vars, num_vars = VarSet.partition (fun v -> var_sort v = Int_sort) vars in
      if VarSet.is_empty int_vars then true
      else if VarSet.is_empty num_vars then
        bounded_integer_cell_possible ~on_limit ~charge ~budget eqs bounds
      else
        let facts = formula_of_state (eqs, bounds, [], []) in
        List.exists (fun cell ->
            try
              ignore (satisfiable_case_charged ~charge ~round_int:true
                        (bounded_integer_cell_possible ~on_limit ~charge ~budget) cell);
              true
            with Terms.Contradiction _ -> false)
          (project_exists_charged ~charge ~round_int:true
             ~vars:num_vars facts) in
  try
    ignore (satisfiable_case_charged ~charge ~round_int:true accept cnj);
    true
  with
  | Terms.Contradiction _ -> false
  | Projection_limit _ | Nonlinear_elimination -> on_limit
  | Coefficient_overflow _ -> on_limit

let satisfiable_sorted ?max_rows ?max_points cnj =
  satisfiable_sorted_charged ~charge:(row_charge max_rows) ?max_points cnj


let affine_validity_dual ~fresh loc columns constant eqs bounds =
  let add_row nonnegative (private_vars, cols, constant, signs) (vs,c,_ as w) =
    if w_has_nonlinear w then raise Nonlinear_elimination;
    let u = fresh () in
    let cols = List.fold_left (fun map (m,k) ->
        match m with
        | V [v] ->
          let xs,b = try VarMap.find v map with Not_found -> [],!/0 in
          VarMap.add v ((u,minus_num k)::xs,b) map
        | _ -> raise Nonlinear_elimination) cols vs in
    let signs = if nonnegative then Leq (Cst (0,1), Lin (1,1,u),loc)::signs else signs in
    VarSet.add u private_vars, cols, (u,minus_num c)::constant, signs in
  let initial = VarSet.empty, columns, constant, [] in
  let private_vars, cols, constant, signs = List.fold_left (add_row true)
      (List.fold_left (add_row false) initial (unsubst eqs)) (unsolve bounds) in
  let row (xs,b) =
    expand_w (norm_w ~cmp_v:compare (List.map (fun (v, k) -> V [v], k) xs, b, loc)) in
  let zero = Cst (0,1) in
  let dual = VarMap.fold (fun _ col facts -> Eq (row col,zero,loc)::facts)
      cols (Leq (row (constant,!/0),zero,loc)::signs) in
  private_vars, dual

(* For an affine template with the given coefficient columns and constant,
   eliminate the Farkas multipliers witnessing its validity on a linear cell. *)
let affine_validity ~fresh ~charge loc columns constant eqs bounds =
  let private_vars, dual =
    affine_validity_dual ~fresh loc columns constant eqs bounds in
  match project_exists_charged ~charge ~vars:private_vars dual with
  | [cone] -> cone
  | _ -> invalid_arg "NumLogic.affine_validity: no valid inequality of this form"

(* The numeric solver eliminates variables in descending name order.
   In ascending order every bound can already be evaluated. Choose the
   value nearest zero in the feasible interval of each coefficient. *)
let coordinate_interval eqs bounds values v =
  let eval (vars,c,_) =
    List.fold_left (fun n (m,k) ->
        let prod = Coord.eval values m in
        n +/ k */ prod) c vars in
  if MonMap.mem (V [v]) eqs then
    let n = Some (eval (MonMap.find (V [v]) eqs)) in n,n
  else
    let lo,hi = try MonMap.find (V [v]) bounds with Not_found -> affine_empty,affine_empty in
    let endpoint combine sides = match affine_map_to_list eval sides with
      | [] -> None | x::xs -> Some (List.fold_left combine x xs) in
    endpoint max_num lo, endpoint min_num hi

let nearest_in_interval (lo,hi) x =
  let x = match lo with None -> x | Some k -> max_num k x in
  match hi with None -> x | Some k -> min_num k x

(* Rows that the search for forced inequalities may derive. *)
let tight_row_limit = 8_192

let row_coefficient (vars, c, _) = function
  | None -> c
  | Some m -> Option.value ~default:(!/0) (List.assoc_opt m vars)

let rec is_affine = function
  | Mul _ -> false
  | Add ts -> List.for_all is_affine ts
  | Lin _ | Cst _ -> true

let solve_rows ?charge ?ineqn ~cmp_v rows =
  let eqs, _, _, _ =
    solve ?charge ?ineqn ~eqn:(List.map (norm_w ~cmp_v) rows)
      ~cmp_v ~cmp_w:(order_rows cmp_v) (fun _ -> false) in
  eqs

(* The equations that can bind a hidden coordinate. Solving [z = 2 x - 2 y]
   together with [1/2 = min_int z] replaces [z] with a constant, so they come
   from the conjunction rather than from the solved state. An inequality is
   an equation when these rows force it, as in a cycle of bounds. *)
let binding_rows ~cmp_v cnj =
  let eqn, ineqn = partition_map Fun.id (List.filter_map (function
      | (Eq (a,b,_) | Leq (a,b,_)) as atom when is_affine a && is_affine b ->
        (match flatten ~cmp_v atom with
         | Eq_w (_ :: _, _, _ as row) when row_fits_sides row -> Some (Left row)
         | Leq_w (_ :: _, _, _ as row) when row_fits_sides row -> Some (Right row)
         | _ -> None)
      | _ -> None) cnj) in
  if ineqn = [] then eqn else
  (* [solve] orders rows by pivot alone, and a bound costs less once a
     tighter one precedes it. A full order, tightest first, makes the row
     limit fall in the same place for every order of the conjunction. *)
  let tightest_first = List.sort (fun a b -> compare_w ~cmp_v b a) in
  let eqn = tightest_first eqn and ineqn = tightest_first ineqn in
  match solve_rows ~charge:(row_charge (Some tight_row_limit)) ~ineqn ~cmp_v eqn with
  | eqs -> eqn @ List.filter (fun row -> zero_p (subst_w ~cmp_v eqs row)) ineqn
  | exception Projection_limit _ -> eqn

(* The ways the sources witness the candidate once the hidden coordinates are
   replaced by expressions over its own. Each is a sign, with the entries of
   the candidate that a literal [min_int] reaches and the location of the
   source, the first of the two when a pair of bounds is needed. [related]
   and [sb] split the solved [rows]: [related] relates the candidate's
   coordinates to each other, and [sb] gives the hidden ones. *)
let scale_witnesses ~cmp_v ~equ ~sources ~rows ~related ~sb
    ((_, _, loc) as candidate) =
  let roots = fvs_w candidate in
  (* The candidate's coordinates stay fixed, but rows can also relate them
     to each other. The image of a hidden coordinate is then fixed only up
     to the relations from rows linked to it by shared variables. *)
  let linked = List.fold_left (fun groups row ->
      let vs = fvs_w row in
      let touching, rest = List.partition (varset_intersects vs) groups in
      List.fold_left VarSet.union vs touching :: rest) [] rows in
  let relations =
    List.map (fun (m, rhs) -> Coord.vars m, equation_of_binding m rhs)
      (MonMap.bindings related) in
  let unknown =
    let count = ref 0 in
    fun () -> incr count; Coord.of_var (VId (Num_sort, !count)) in
  (* One choice of images serves every source, so that two bounds that
     witness an equation agree on it. *)
  let shifts =
    let hidden = List.fold_left (fun acc (_, row, _) ->
        VarSet.union acc (fvs_w row)) VarSet.empty sources in
    VarSet.fold (fun v acc ->
        let near = List.find_opt (VarSet.mem v) linked in
        let free = List.filter_map (fun (vs, row) ->
            match near with
            | Some group when varset_intersects vs group -> Some (unknown (), row)
            | _ -> None) relations in
        MonMap.add (Coord.of_var v) free acc)
      (VarSet.diff hidden roots) MonMap.empty in
  (* The coefficient at [j] of a source row's image, as a row over the
     unknown shifts. *)
  let image ((vars, _, _) as row) =
    let fixed = subst_w ~cmp_v sb row in
    let free = List.concat_map (fun (m, k) ->
        List.map (fun (t, relation) -> t, mult k relation)
          (Option.value ~default:[] (MonMap.find_opt m shifts))) vars in
    fun j -> List.map (fun (t, row) -> t, row_coefficient row j) free, row_coefficient fixed j, loc in
  let coordinates (vars, _, _) = None :: List.map (fun (m, _) -> Some m) vars in
  let entries = List.filter (fun j -> row_coefficient candidate j <>/ !/0) (coordinates candidate) in
  let feasible eqn signs =
    match
      let eqs = solve_rows ~cmp_v:state_cmp_v eqn in
      solve ~strict:true ~eqs ~ineqn:signs ~cmp_v:state_cmp_v ~cmp_w:state_cmp_w (fun _ -> false)
    with
    | _ -> true
    | exception Terms.Contradiction _ -> false in
  let claims = List.map (fun (equation, ((vars, c, src_loc) as row), marked) ->
      let scale = unknown () in
      let whole = image row in
      let columns = List.sort_uniq compare
          (List.concat_map coordinates
             (candidate :: subst_w ~cmp_v sb row :: List.map snd relations)) in
      let matches = List.map (fun j ->
          let ts, k, _ = whole j in
          (scale, minus_num (row_coefficient candidate j)) :: ts, k, loc) columns in
      (* Substituting [z = x - 2 y] carries a mark on [z] to [x] and [y].
         The literal can be restored only where nothing else contributes. *)
      let intact = List.concat_map (fun m ->
          let rest = image (match m with
              | None -> vars, !/0, src_loc
              | Some m -> List.remove_assoc m vars, c, src_loc) in
          List.map (fun j -> j, rest j :: matches) entries) marked in
      let claim sign =
        let signs = [[scale, minus_num sign], !/0, loc] in
        List.filter_map (fun (j, eqn) ->
            if feasible eqn signs then Some (j, eqn, signs) else None) intact in
      equation, src_loc, claim) sources in
  let single wanted sign = Seq.filter_map (fun (equation, src_loc, claim) ->
      if equation <> wanted then None else
      match claim sign with
      | [] -> None
      | found -> Some (sign, List.map (fun (j, _, _) -> j) found, src_loc))
      (List.to_seq claims) in
  let opposite () =
    let bounds = List.to_seq (List.filter (fun (equation, _, _) -> not equation) claims) in
    Seq.concat_map (fun (_, src_loc, claim1) ->
        let above = claim1 !/1 in
        if above = [] then Seq.empty else
        Seq.filter_map (fun (_, _, claim2) ->
            let both = List.concat_map (fun (j1, eqn1, signs1) ->
                List.concat_map (fun (j2, eqn2, signs2) ->
                    if feasible (eqn1 @ eqn2) (signs1 @ signs2) then [j1; j2] else [])
                  (claim2 !/(-1))) above in
            if both = [] then None else Some (!/1, both, src_loc)) bounds) bounds in
  Seq.memoize (
    if equ then
      Seq.append (single true !/1)
        (Seq.append (single true !/(-1)) (fun () -> opposite () ()))
    else single false !/1)

(* A pivot loses the scale of [1/2 x <= min_int y]. Only a comparison
   present before flattening can supply it. In particular, combining
   [max_int x] and [-x] across the two sides must not create a source. *)
let source_scale_detail ~cmp_v cnj =
  let rec marks sign acc = function
    | Lin (j,1,v) when j = min_int -> (Some (V [v]),sign) :: acc
    | Cst (j,1) when j = min_int -> (None,sign) :: acc
    | Add ts -> List.fold_left (marks sign) acc ts
    | _ -> acc in
  let source = function
    | (Eq (a,b,_) | Leq (a,b,_)) as atom ->
      let marked = marks !/1 (marks !/(-1) [] b) a in
      if marked = [] || not (is_affine a && is_affine b) then None else
      let equation, ((vars,c,_) as row) = match flatten ~cmp_v atom with
        | Eq_w w -> true, w | Leq_w w -> false, w | _ -> assert false in
      let marked = List.filter (fun (m,s) -> row_coefficient row m =/ s */ !/min_int) marked in
      if marked = [] || not (row_fits_atom row) ||
         (is_integer_num c && List.for_all (fun (_,k) -> is_integer_num k) vars)
      then None else Some (equation, row, List.map fst marked)
    | _ -> None in
  let sources = lazy (List.filter_map source cnj) in
  let bindings = lazy (binding_rows ~cmp_v cnj) in
  let recover eqs ~equ ((vars, _, loc) as candidate) =
    let roots = fvs_w candidate in
    let is_root m = match Coord.as_var m with
      | Some v -> VarSet.mem v roots
      | None -> false in
    let cmp_v v1 v2 =
      match VarSet.mem v1 roots, VarSet.mem v2 roots with
      | true, false -> 1
      | false, true -> -1
      | _ -> cmp_v v1 v2 in
    let bindings = Lazy.force bindings in
    let bound = solve_rows ~cmp_v bindings in
    (* Solved bindings supply what the conjunction leaves open, including
       nonlinear right-hand sides that cancel after substitution. *)
    let solved = MonMap.fold (fun m rhs acc ->
        let open_ () =
          let image, _, _ = subst_w ~cmp_v bound ([m, !/1], !/0, loc) in
          List.exists (fun (m, _) -> not (is_root m)) image in
        if Coord.is_nonlin m || is_root m || not (open_ ()) then acc
        else equation_of_binding m rhs :: acc) eqs [] in
    let rows = solved @ bindings in
    let related, sb = MonMap.partition (fun m _ -> is_root m)
        (if solved = [] then bound else solve_rows ~cmp_v rows) in
    (* Substitution merges rows sorted by the order it is given. *)
    let sources = List.map (fun (equation, row, marked) ->
        equation, norm_w ~cmp_v row, marked) (Lazy.force sources) in
    let witnesses =
      scale_witnesses ~cmp_v ~equ ~sources ~rows ~related ~sb candidate in
    (* A mark that reaches [j] intact leaves [min_int] there. *)
    let rows = Seq.concat_map (fun (sign, js, _) ->
        Seq.map (fun j ->
            mult (sign */ abs_num (!/min_int // row_coefficient candidate j)) candidate)
          (List.to_seq js)) witnesses in
    let first_fit fits = Seq.find fits rows in
    (* An unsplit row has [min_int] at its largest entry, so its scale is
       unique. A split row can lift a larger entry to twice [min_int], where
       half of it may fit unsplit, so it must not win by coming first. Two
       split rows cannot both fit: one lifts the other's entry to an integer
       strictly between those bounds, and dividing by that ratio leaves a
       numerator out of range. *)
    match witnesses (), first_fit row_fits_atom with
    | Seq.Nil, _ -> Scale_miss
    | _, Some w -> Scale_recovered w
    | Seq.Cons ((_, _, src_loc), _), None ->
      let split =
        if not equ then None else
        match first_fit row_fits_split_eq with
        | None -> List.find_opt row_fits_split_eq [atom_norm_row candidate; candidate]
        | found -> found in
      match split with
      | Some w -> Scale_recovered w
      | None -> Scale_blocked src_loc in
  fun eqs ~equ candidate ->
    if Lazy.force sources = [] || w_has_nonlinear candidate then Scale_miss else
    let ((vars,_,_) as candidate) = norm_w ~cmp_v candidate in
    if vars = [] then Scale_miss else
    try recover eqs ~equ candidate
    with Terms.Contradiction _ -> Scale_miss

type subst = (NumDefs.term * Defs.loc) Defs.VarMap.t

let subst_num_formula sb phi =
  if VarMap.is_empty sb then phi
  else List.map (subst_atom (fun _ _ x -> x) sb) phi

let subst_formula sb phi =
  if VarMap.is_empty sb then phi
  else List.map (subst_atom Terms.num_v_unbox sb) phi

type residual_eq_kind =
  | Nonlinear_eq
  | Held_int_eq of var_name
  | Linear_eq

let separate_subst_aux ?charge q ~classify ~no_csts ~avoid ~keep ~keep_uni ~bvs ~apply cnj =
  (* Within one quantifier block, eliminate rational variables before
     integer ones so mixed equations like [2 y = n] stay sort-valid. *)
  let within v1 v2 =
    match var_sort v1, var_sort v2 with
    | Num_sort, Int_sort -> -1
    | Int_sort, Num_sort -> 1
    | _ -> compare v2 v1 in
  let base_cmp = make_cmp ~within q in
  let cmp_v v1 v2 =
    let c1 = VarSet.mem v1 keep and c2 = VarSet.mem v2 keep in
    if c1 <> c2 then (if c1 then 1 else -1)
    else base_cmp v1 v2 in
  let cmp_w = order_rows cmp_v in
  let eqs, _, _, _ = solve ?charge ~cnj ~cmp_v ~cmp_w q.uni_v in
  let recover = source_scale_detail ~cmp_v cnj in
  let recover_binding = source_scale_strict (recover eqs) in
  let single_eqs, comp_eqs =
    partition_map
      (function
        | V [v], w -> Left (v, w)
        | m, w -> Right (m, w))
      (MonMap.bindings eqs) in
  let c_eqn, single_eqs =
    if no_csts then
      partition_map
        (function
          | v, ([], cst, lc) -> Left (cst, (v, lc))
          | eq -> Right eq)
        single_eqs
    else [], single_eqs in
  let c_eqn = collect ~cmp_k:Num.compare_num c_eqn in
  let leq (v1, _) (v2, _) =
    if VarSet.mem v1 keep = VarSet.mem v2 keep then cmp_v v1 v2 >= 0
    else VarSet.mem v2 keep in
  let c_eqs =
    concat_map
      (fun (cst, vars) ->
         let ov, olc = maximum ~leq vars in
         let o = [V [ov], !/1] in
         map_some
           (fun (cv, lc) ->
              if cv = ov then None else Some (cv, (o, !/0, lc)))
           vars
         @ [ov, ([], cst, olc)])
      c_eqn in
  let rows = c_eqs @ single_eqs in
  let eqs, retained =
    List.partition (fun (v, _) -> not (VarSet.mem v keep)) rows in
  let can_subst v =
    not (VarSet.mem v avoid) && (keep_uni || not (q.uni_v v)) in
  let eqs = repivot_subst ?charge ~cmp_v ~can_subst ~keep ~bvs (varmap_of_assoc eqs) in
  let eqs_ok, held = VarMap.partition subsort_w eqs in
  let eqs_ok, excluded_ok = VarMap.partition (fun v _ -> can_subst v) eqs_ok in
  let held_sorted =
    List.sort (fun (v1, _) (v2, _) -> cmp_v v2 v1) (varmap_to_assoc held) in
  let retained_held, recovered, _ =
    List.fold_left (fun (kept_rows, rec_sb, pivot_sb) (v, w) ->
        let (vars', cst', loc' as w') = subst_w ?charge ~cmp_v pivot_sb w in
        if integer_w w' && can_subst v then
          kept_rows, VarMap.add v w' rec_sb, pivot_sb
        else
          let pivot_sb =
            let can_pivot (m, c) =
              (not (Coord.is_int m) || not (Num.is_integer_num c)) &&
              (match Coord.as_var m with
               | Some u ->
                 not (List.exists (fun (m', _) -> m' <> m && Coord.has_var u m') vars')
               | None -> true) in
            match List.find_opt can_pivot vars' with
            | None -> pivot_sb
            | Some (m, _) ->
              let row = (V [v], !/(-1)) :: vars', cst', loc' in
              let _, rhs_m = extract_v_subst m row in
              let rhs_m = norm_w ~cmp_v rhs_m in
              MonMap.add m rhs_m
                (MonMap.map (subst_one ?charge ~cmp_v (m, rhs_m)) pivot_sb) in
          (v, w) :: kept_rows, rec_sb, pivot_sb)
      ([], VarMap.empty, MonMap.empty) held_sorted in
  (* Later pivots can shrink oversized coefficients, so check range only when
     publishing the finished bindings. *)
  let eqs, oversized = VarMap.partition (fun _ -> row_fits_int)
      (varmap_merge eqs_ok recovered) in
  let sb = VarMap.map (fun (_, _, lc as w) -> expand_w w, lc) eqs in
  let retained =
    retained @ varmap_to_assoc excluded_ok @ List.rev retained_held
    @ varmap_to_assoc oversized in
  let eqs_mon =
    VarMap.fold (fun v w acc -> MonMap.add (V [v]) w acc) eqs MonMap.empty in
  let expand_residual row =
    match export_row recover_binding ~equ:true row with
    | Some w -> w, expand_atom_row true w
    (* Keep the solved coefficients here. Clearing an oversized denominator
       could turn a fractional binding into a pair of integer summands. *)
    | None -> row, expand_atom_row true row in
  let expand_binding ~fits_int m lc w =
    if fits_int then
      w, Eq (expand_mon_term !/1 m, expand_w w, lc)
    else
      expand_residual (diff ~cmp_v w ([m, !/1], !/0, lc)) in
  let linear_atom_kind (vars_s, cst_s, lc_s) = function
    | Eq (Lin (1, 1, v), _, _) when var_sort v = Int_sort ->
      let rhs_vars = List.filter (fun (m', _) -> m' <> V [v]) vars_s in
      if integer_w (rhs_vars, cst_s, lc_s) then Linear_eq
      else Held_int_eq v
    | _ -> Linear_eq in
  let more_single = List.map (fun (v, (_, _, lc as w)) ->
      let fits_w = row_fits_int w in
      let exported, atom = expand_binding ~fits_int:fits_w (V [v]) lc w in
      if not classify then Linear_eq, atom
      else
        let kind =
          if w_has_nonlinear w then Nonlinear_eq
          else linear_atom_kind exported atom in
        kind, atom) retained in
  let more_comp = map_some (fun (m, (_, _, lc as w)) ->
      if List.for_all (fun v -> not (VarMap.mem v eqs)) (Coord.var_list m) then
        let w' = subst_w ?charge ~cmp_v eqs_mon w in
        let fits_w' = row_fits_int w' in
        let exported, atom = expand_binding ~fits_int:fits_w' m lc w' in
        if not classify then Some (Linear_eq, atom)
        else
          let vars', _, _ = w' in
          let cancels_m =
            match List.assoc_opt m vars' with
            | Some c -> c =/ !/1
            | None -> false in
          let kind =
            if not cancels_m
               || List.exists (fun (m', _) -> m' <> m && Coord.is_nonlin m') vars'
            then Nonlinear_eq
            else if fits_w' then Linear_eq
            else linear_atom_kind exported atom in
          Some (kind, atom)
      else
        let row =
          norm_w ~cmp_v
            (subst_w ?charge ~cmp_v eqs_mon (diff ~cmp_v ([m, !/1], !/0, lc) w)) in
        if zero_p row then None
        else
          let integral = norm_by_lcd row in
          let fits_integral = row_fits_sides integral in
          let exported, atom =
            if fits_integral then
              let lhs, rhs = expand_sides integral in
              integral, Eq (lhs, rhs, lc)
            else expand_residual row in
          if not classify then Some (Linear_eq, atom)
          else
            let kind =
              if w_has_nonlinear row then Nonlinear_eq
              else linear_atom_kind exported atom in
            Some (kind, atom)) comp_eqs in
  let more_pairs = more_single @ more_comp in
  let more_classified = if classify then more_pairs else [] in
  let more = List.map snd more_pairs in
  if not apply then
    sb, more @ List.filter (function Eq _ -> false | _ -> true) cnj, more_classified
  else
    let _, ineqn, optis, suboptis = split_flatten ?charge ~cmp_v cnj in
    let ineqn = List.map (norm_by_lcd % subst_w ?charge ~cmp_v eqs_mon) ineqn in
    let optis = List.map (subst_2w ?charge ~cmp_v eqs_mon) optis in
    let suboptis = List.map (subst_2w ?charge ~cmp_v eqs_mon) suboptis in
    let ineqn = List.filter
        (function [], cst, _ when cst <=/ !/0 -> false | _ -> true)
        ineqn in
    let phi_num =
      cnj_to_num_formula ~recover:(source_scale_strict (recover eqs_mon))
        ([], ineqn, optis, suboptis) in
    sb, more @ phi_num, more_classified

let separate_subst_classified q ?(no_csts = false)
    ?(avoid = VarSet.empty) ?(keep = VarSet.empty) ?(keep_uni = true)
    ?(bvs = VarSet.empty) ~apply cnj =
  let sb, phi, eq_kinds =
    separate_subst_aux q ~classify:true ~no_csts ~avoid ~keep ~keep_uni ~bvs ~apply cnj in
  VarMap.map (fun (t, lc) -> Terms.num t, lc) sb,
  VarMap.map (fun (t, _) -> t) sb,
  phi,
  eq_kinds

let separate_subst_charged ~charge q ?(no_csts = false)
    ?(avoid = VarSet.empty) ?(keep = VarSet.empty) ?(keep_uni = true)
    ?(bvs = VarSet.empty) ~apply cnj =
  let sb, phi, _ =
    separate_subst_aux ~charge q ~classify:false ~no_csts ~avoid ~keep ~keep_uni ~bvs ~apply cnj in
  VarMap.map (fun (t, lc) -> Terms.num t, lc) sb,
  VarMap.map (fun (t, _) -> t) sb,
  phi

let separate_subst = separate_subst_charged ~charge:ignore
