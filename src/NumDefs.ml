(** Definitions for the numeric sort for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)
open Aux
open Defs

let sort = Num_sort

type term =
  | Cst of int * int                  (** [Cst (i,j)] = $(i/j)$ *)
  | Lin of int * int * var_name       (** [Lin (i,j,n)] = $(i/j)*n$ *)
  | Add of term list
  | Mul of term list

module Mon = struct
  type t = var_name list
  let sort_tag = function
    | Int_sort -> 0
    | Num_sort -> 1
    | Type_sort -> 2
    | Order_sort -> 3
    | Lattice_sort -> 4
  (* Match [Stdlib.compare] on [var_name] without polymorphic C dispatch. *)
  let compare_var v1 v2 =
    if v1 == v2 then 0 else
    match v1, v2 with
    | VId (s1, i1), VId (s2, i2) ->
      let c = Int.compare (sort_tag s1) (sort_tag s2) in
      if c <> 0 then c else Int.compare i1 i2
    | VNam (s1, n1), VNam (s2, n2) ->
      let c = Int.compare (sort_tag s1) (sort_tag s2) in
      if c <> 0 then c else String.compare n1 n2
    | VNam _, VId _ -> -1
    | VId _, VNam _ -> 1
  let rec compare m1 m2 =
    if m1 == m2 then 0 else
    match m1, m2 with
    | [v1], [v2] -> compare_var v1 v2
    | [], [] -> 0
    | [], _ -> -1
    | _, [] -> 1
    | v1 :: t1, v2 :: t2 ->
      let c = compare_var v1 v2 in
      if c <> 0 then c else compare t1 t2
  let of_var v = [v]
  let as_var = function [v] -> Some v | _ -> None
  let mul m1 m2 = List.merge compare_var m1 m2
  let vars m = vars_of_list m
  let has_var v m = List.mem v m
  let degree m = List.length m
  let is_nonlin = function _ :: _ :: _ -> true | _ -> false
  let is_int m = List.for_all (fun v -> var_sort v = Int_sort) m
  let hvsubst sb m =
    List.sort compare_var
      (List.map (fun v -> try VarMap.find v sb with Not_found -> v) m)
  let pr ppf m =
    Format.fprintf ppf "%s" (String.concat "*" (List.map var_str m))
end

module MonMap = Map.Make (Mon)

type poly = Num.num MonMap.t * Num.num

let rec fvs_term = function
  | Cst _ -> VarSet.empty
  | Lin (_, _, v) -> VarSet.singleton v
  | Add cmb | Mul cmb -> vars_of_map fvs_term cmb

let rec has_var_term v = function
  | Cst _ -> false
  | Lin (_, _, v2) -> v = v2
  | Add cmb | Mul cmb ->
    List.fold_left (fun acc t -> acc || has_var_term v t) false cmb

type atom =
  | Eq of term * term * Defs.loc
  | Leq of term * term * Defs.loc
  | Opti of term * term * Defs.loc
  | Subopti of term * term * Defs.loc
type formula = atom list

let fvs_atom = function
  | Eq (t1, t2, _)
  | Leq (t1, t2, _)
  | Opti (t1, t2, _)
  | Subopti (t1, t2, _) -> VarSet.union (fvs_term t1) (fvs_term t2)

let fvs_formula phi =
  List.fold_left VarSet.union VarSet.empty (List.map fvs_atom phi)

let atom_loc = function
  | Eq (_, _, lc) | Leq (_, _, lc) | Opti (_, _, lc)
  | Subopti (_, _, lc) -> lc

let replace_loc_atom loc = function
  | Eq (t1, t2, _) -> Eq (t1, t2, loc)
  | Leq (t1, t2, _) -> Leq (t1, t2, loc)
  | Opti (t1, t2, _) -> Opti (t1, t2, loc)
  | Subopti (t1, t2, _) -> Subopti (t1, t2, loc)

let replace_loc loc = List.map (replace_loc_atom loc)

let eq_atom a1 a2 =
  match a1, a2 with
  | Leq (t1, t2, _), Leq (t3, t4, _) -> t1=t3 && t2=t4
  | Eq (t1, t2, _), Eq (t3, t4, _)
  | Opti (t1, t2, _), Opti (t3, t4, _) -> t1=t3 && t2=t4 || t1=t4 && t2=t3
  | Subopti (t1, t2, _), Subopti (t3, t4, _) ->
    t1=t3 && t2=t4 || t1=t4 && t2=t3
  | _ -> false

let formula_inter cnj1 cnj2 =
    List.filter (fun a -> List.exists (eq_atom a) cnj2) cnj1

let subformula phi1 phi2 =
  List.for_all (fun a1 -> List.exists (eq_atom a1) phi2) phi1

(* Small fractions keep their source spelling. Larger operations use exact
   rationals before converting the reduced result to source coefficients. *)
let small_component =
  let limit = 1 lsl ((Sys.word_size-3)/2) in
  fun n -> -limit <= n && n <= limit

exception Coefficient_overflow of loc

let source_fraction_opt q =
  let r = Num.ratio_of_num q in
  let n = Ratio.numerator_ratio r and d = Ratio.denominator_ratio r in
  if Big_int.is_int_big_int n && Big_int.is_int_big_int d then
    Some (Big_int.int_of_big_int n, Big_int.int_of_big_int d)
  else None

let source_fraction q =
  match source_fraction_opt q with
  | Some fraction -> fraction
  | None -> raise (Coefficient_overflow dummy_loc)

let rational j k = Num.(div_num (num_of_int j) (num_of_int k))

let max_poly_monomials = 4096

type size_limit =
  | Expansion
  | Rows
  | Enumeration
  | Unbounded

exception Projection_limit of size_limit

let solver_size_limit_msg = function
  | Expansion ->
    Printf.sprintf
      "numerical solving exceeded its expansion limit of %d monomials"
      max_poly_monomials
  | Rows -> "numerical solving exceeded its projection row limit"
  | Enumeration -> "numerical solving exceeded its enumeration limit"
  | Unbounded -> "numerical solving needed finitely many values of an unbounded term"

let locate_size_limit name loc f =
  try f () with Projection_limit cause ->
    raise (Report_toplevel
             (solver_size_limit_msg cause ^ " in the definition of " ^ name,
              Some loc))

let add_poly (left, left_cst) (right, right_cst) =
  let mons =
    MonMap.union (fun _ a b ->
        let sum = Num.add_num a b in
        if Num.sign_num sum = 0 then None else Some sum) left right in
  if MonMap.cardinal mons > max_poly_monomials then
    raise (Projection_limit Expansion);
  mons, Num.add_num left_cst right_cst

let scale_poly c (mons, cst) =
  if Num.sign_num c = 0 then MonMap.empty, Num.num_of_int 0
  else MonMap.map (Num.mult_num c) mons, Num.mult_num c cst

let mul_poly (m1, c1) (m2, c2) =
  let n1 = MonMap.cardinal m1 + (if Num.sign_num c1 = 0 then 0 else 1) in
  let n2 = MonMap.cardinal m2 + (if Num.sign_num c2 = 0 then 0 else 1) in
  if n1 > 0 && n2 > 0 && n1 > max_poly_monomials / n2 then
    raise (Projection_limit Expansion);
  let acc = ref (add_poly (scale_poly c2 (m1, c1)) (scale_poly c1 (m2, Num.num_of_int 0))) in
  MonMap.iter (fun k1 a1 ->
      MonMap.iter (fun k2 a2 ->
          let k = Mon.mul k1 k2 in
          let p = Num.mult_num a1 a2 in
          let mons, cst = !acc in
          let mons =
            match MonMap.find_opt k mons with
            | None ->
              if Num.sign_num p = 0 then mons else (
                if MonMap.cardinal mons >= max_poly_monomials then
                  raise (Projection_limit Expansion);
                MonMap.add k p mons)
            | Some prev ->
              let sum = Num.add_num prev p in
              if Num.sign_num sum = 0 then MonMap.remove k mons
              else MonMap.add k sum mons in
          acc := mons, cst) m2) m1;
  !acc

let rec poly_of_term = function
  | Cst (j, k) -> MonMap.empty, rational j k
  | Lin (0, _, _) -> MonMap.empty, Num.num_of_int 0
  | Lin (j, k, v) -> MonMap.singleton [v] (rational j k), Num.num_of_int 0
  | Add terms ->
    List.fold_left (fun acc t -> add_poly acc (poly_of_term t))
      (MonMap.empty, Num.num_of_int 0) terms
  | Mul terms ->
    List.fold_left (fun acc t -> mul_poly acc (poly_of_term t))
      (MonMap.empty, Num.num_of_int 1) terms

let integer_poly (mons, cst) =
  Num.is_integer_num cst &&
  MonMap.for_all (fun m c -> Mon.is_int m && Num.is_integer_num c) mons

let diff_poly t1 t2 =
  add_poly (poly_of_term t1) (scale_poly (Num.num_of_int (-1)) (poly_of_term t2))

let is_zero_poly (mons, cst) = MonMap.is_empty mons && Num.sign_num cst = 0

let same_poly t1 t2 = is_zero_poly (diff_poly t1 t2)

let rec fold_product f acc = function
  | Mul terms ->
    List.fold_left (fun acc t ->
        Option.bind acc (fun a -> fold_product f a t)) (Some acc) terms
  | Add [t] -> fold_product f acc t
  | t -> f acc t

(* Each factor expands on its own. A sum expands its summands in full,
   because their monomials can cancel. *)
let poly_factors = fold_product (fun fs t ->
    let p = poly_of_term t in
    if is_zero_poly p then None else Some (p :: fs))

(* The total degree of a polynomial, or -1 for zero. *)
let poly_degree (mons, _ as p) =
  if is_zero_poly p then -1
  else MonMap.fold (fun m _ d -> max d (Mon.degree m)) mons 0

(* Over the rationals there are no zero divisors, so a product of nonzero
   polynomials has degree equal to the sum of its factors' degrees without
   expanding the product. *)
let product_degree t =
  match poly_factors [] t with
  | None -> -1
  | Some fs -> List.fold_left (fun d p -> d + poly_degree p) 0 fs

let rec additive_summands acc = function
  | Add terms -> List.fold_left additive_summands acc terms
  | t -> t :: acc

let nonlinear_summands t =
  List.filter_map (function
      | Cst _ | Lin _ -> None
      | Mul _ as s ->
        let d = product_degree s in
        if d >= 2 then Some (s, d) else None
      | Add _ -> assert false)
    (additive_summands [] t)

let has_unique_max_degree terms =
  let _, count =
    List.fold_left (fun (best, count) (_, d) ->
        if d > best then d, 1
        else if d = best then best, count + 1
        else best, count)
      (-1, 0) terms in
  count = 1

let drop_affine_poly (mons, _) =
  MonMap.filter (fun m _ -> Mon.is_nonlin m) mons, Num.num_of_int 0

(* Expand only the degree-at-least-2 part of a term, preserving original
   summand order and nested sum grouping so intermediate cancellations stay
   under [max_poly_monomials], and dropping affine monomials before merging. *)
let rec nonlinear_poly_of_term = function
  | Cst _ | Lin _ -> MonMap.empty, Num.num_of_int 0
  | Mul _ as t ->
    if product_degree t < 2 then MonMap.empty, Num.num_of_int 0
    else drop_affine_poly (poly_of_term t)
  | Add terms ->
    List.fold_left (fun acc t -> add_poly acc (nonlinear_poly_of_term t))
      (MonMap.empty, Num.num_of_int 0) terms

let is_nonlinear_poly (mons, _) =
  MonMap.exists (fun m _ -> Mon.is_nonlin m) mons

(* Summands of degree at most 1 cannot cancel a monomial of degree at least 2.
   A single summand of strictly highest degree therefore settles nonlinearity
   without expanding it; only ties at the maximal degree expand. *)
let is_nonlinear_term t =
  match nonlinear_summands t with
  | [] -> false
  | nl ->
    has_unique_max_degree nl ||
    is_nonlinear_poly (nonlinear_poly_of_term t)

let is_nonlinear_diff t1 t2 =
  if t1 = t2 then false else
  match nonlinear_summands t1, nonlinear_summands t2 with
  | [], [] -> false
  | [a, _], [b, _] when a = b -> false
  | nl1, nl2 ->
    has_unique_max_degree (nl1 @ nl2) ||
    let diff =
      add_poly (nonlinear_poly_of_term t1)
        (scale_poly (Num.num_of_int (-1)) (nonlinear_poly_of_term t2)) in
    is_nonlinear_poly diff

let rec integer_summands = function
  | Cst (_, 1) -> true
  | Lin (_, 1, v) -> var_sort v = Int_sort
  | Add terms | Mul terms -> List.for_all integer_summands terms
  | _ -> false

let rec has_mul = function
  | Mul _ -> true
  | Add ts -> List.exists has_mul ts
  | Cst _ | Lin _ -> false

let is_nonlinear_rational_poly p =
  is_nonlinear_poly p && not (integer_poly p)

let is_nonlinear_rational_term t =
  not (integer_summands t) && is_nonlinear_rational_poly (poly_of_term t)

let is_nonlinear_rational_diff t1 t2 =
  not (integer_summands t1 && integer_summands t2) &&
  is_nonlinear_rational_poly (diff_poly t1 t2)

let is_nonlinear_atom = function
  | Eq (t1, t2, _) | Leq (t1, t2, _) -> is_nonlinear_diff t1 t2
  | Opti (t1, t2, _) | Subopti (t1, t2, _) ->
    is_nonlinear_term t1 || is_nonlinear_term t2

let is_nonlinear_rational_atom = function
  | Eq (t1, t2, _) | Leq (t1, t2, _) -> is_nonlinear_rational_diff t1 t2
  | Opti (t1, t2, _) | Subopti (t1, t2, _) ->
    is_nonlinear_rational_term t1 || is_nonlinear_rational_term t2

let is_integral_atom = function
  | Eq (t1, t2, _) | Leq (t1, t2, _) ->
    (try integer_poly (diff_poly t1 t2)
     with Projection_limit Expansion -> false)
  | Opti _ | Subopti _ -> false

(* The greatest rational that divides a nonzero polynomial to integer
   coefficients: the gcd of the numerators over the lcm of the denominators. *)
let poly_content (mons, cst) =
  let add_coeff (num, den) c =
    if Num.sign_num c = 0 then num, den else
      let r = Ratio.normalize_ratio (Num.ratio_of_num c) in
      let n = Big_int.abs_big_int (Ratio.numerator_ratio r)
      and d = Ratio.denominator_ratio r in
      Big_int.gcd_big_int num n, lcm_big_int den d in
  let num, den =
    MonMap.fold (fun _ c acc -> add_coeff acc c) mons
      (add_coeff (Big_int.zero_big_int, Big_int.unit_big_int) cst) in
  Num.div_num (Num.num_of_big_int num) (Num.num_of_big_int den)

(* Over the rationals a product of nonzero polynomials mentions a variable
   exactly when one of its factors does. By Gauss's lemma its content is the
   product of the factors' contents. A product is therefore an integer
   polynomial exactly when no factor mentions a rational variable and the
   contents multiply to an integer, and the product itself is never
   expanded. *)
let integer_product t =
  match poly_factors [] t with
  | None -> true
  | Some fs ->
    List.for_all (fun (mons, _) -> MonMap.for_all (fun m _ -> Mon.is_int m) mons) fs &&
    Num.is_integer_num
      (List.fold_left (fun acc p -> Num.mult_num acc (poly_content p))
         (Num.num_of_int 1) fs)

let term_sort = function
  | Cst (j, k) when j mod k = 0 -> Int_sort
  | Lin (0, _, _) -> Int_sort
  | Lin (j, k, v) when var_sort v = Int_sort && j mod k = 0 -> Int_sort
  | (Add _ | Mul _ as t) when integer_summands t || integer_product t -> Int_sort
  | _ -> Num_sort

let add_fraction j k m n =
  if small_component j && small_component k && small_component m && small_component n
  then j*n + m*k, k*n
  else source_fraction (Num.add_num (rational j k) (rational m n))

let scale_term_with convert j k t =
  let times m n =
    if small_component j && small_component k && small_component m && small_component n
    then m*j, n*k
    else convert (Num.mult_num (rational j k) (rational m n)) in
  let scale make m n =
    (* The opposite of min_int needs one more unit than max_int. Its sum
       representation is available even inside a min/max argument. *)
    if j= -1 && k=1 && m=min_int then Add [make max_int n;make 1 n]
    else let a,b = times m n in make a b in
  let rec aux = function
    | Cst (m,n) -> scale (fun a b -> Cst (a,b)) m n
    | Lin (m,n,v) -> scale (fun a b -> Lin (a,b,v)) m n
    | Add cmb -> Add (List.map aux cmb)
    | Mul [] -> Cst (j, k)
    | Mul ((Cst _ | Lin _ as t) :: ts) -> Mul (aux t :: ts)
    | Mul ts -> Mul (Cst (j, k) :: ts) in
  if j=1 && k=1 then t else aux t

let scale_term = scale_term_with source_fraction

let scale_term_big_int k t =
  let open Big_int in
  if eq_big_int k unit_big_int then Some t
  else if eq_big_int k (minus_big_int unit_big_int) then Some (scale_term (-1) 1 t)
  else
    let small_j =
      if is_int_big_int k then
        let j = int_of_big_int k in
        if small_component j then Some j else None
      else None in
    let k_num = Num.num_of_big_int k in
    let exception Overflow in
    let times m n =
      match small_j with
      | Some j when small_component m && small_component n -> m * j, n
      | _ ->
        match source_fraction_opt (Num.mult_num k_num (rational m n)) with
        | Some p -> p
        | None -> raise Overflow in
    let rec aux = function
      | Cst (m, n) -> let a, b = times m n in Cst (a, b)
      | Lin (m, n, v) -> let a, b = times m n in Lin (a, b, v)
      | Add cmb -> Add (List.map aux cmb)
      | Mul [] -> let a, b = times 1 1 in Cst (a, b)
      | Mul ((Cst _ | Lin _ as t) :: ts) -> Mul (aux t :: ts)
      | Mul ts -> let a, b = times 1 1 in Mul (Cst (a, b) :: ts) in
    try Some (aux t) with Overflow -> None

let rec iter_term_vars f = function
  | Cst _ -> ()
  | Lin (_, _, v) -> f v
  | Add cmb | Mul cmb -> List.iter (iter_term_vars f) cmb


let subst_term ?(scale = scale_term) unbox sb t =
  let rec aux = function
    | Cst _ as i -> i
    | Lin (j, k, v) as t ->
      (try
         let t, lc = VarMap.find v sb in
         scale j k (unbox v lc t)
       with Not_found -> t)
    | Add cmb -> Add (List.map aux cmb)
    | Mul cmb -> Mul (List.map aux cmb) in
  aux t

let nsubst_term ?(scale = scale_term) sb t =
  let rec aux = function
    | Cst _ as i -> i
    | Lin (j, k, v) as t ->
      (try
         scale j k (VarMap.find v sb)
       with Not_found -> t)
    | Add cmb -> Add (List.map aux cmb)
    | Mul cmb -> Mul (List.map aux cmb) in
  aux t

let hvsubst_term sb t =
  let rec aux = function
    | Cst _ as i -> i
    | Lin (j, k, v) as t ->
      (try Lin (j, k, VarMap.find v sb)
       with Not_found -> t)
    | Add cmb -> Add (List.map aux cmb)
    | Mul cmb -> Mul (List.map aux cmb) in
  aux t

let rec term_size = function
  | Cst _
  | Lin _ -> 1
  | Add cmb | Mul cmb -> List.fold_left (fun acc t -> acc+term_size t) 1 cmb

let add t1 t2 =
  match t1, t2 with
  | Lin (j,m,v1), Lin (k,n,v2) when v1=v2 ->
    (try let a,b = add_fraction j m k n in Lin (a,b,v1)
     with Coefficient_overflow _ -> Add [t1;t2])
  | Add ds, Add es -> Add (ds @ es)
  | Add es, t | t, Add es -> Add (t::es)
  | _ -> Add [t1; t2]

let mul t1 t2 =
  match t1, t2 with
  | Cst (j, k), t | t, Cst (j, k) ->
    (try scale_term j k t
     with Coefficient_overflow _ -> Mul [t1; t2])
  | Mul ds, Mul es -> Mul (ds @ es)
  | Mul ds, t -> Mul (ds @ [t])
  | t, Mul es -> Mul (t :: es)
  | _ -> Mul [t1; t2]

let diff t1 t2 = add t1 (scale_term (-1) 1 t2)

let int_complement = function
  | Leq (a,b,loc) when term_sort a = Int_sort && term_sort b = Int_sort ->
    Some (Leq (add b (Cst (1,1)),a,loc))
  | _ -> None

let subst_atom ?scale unbox sb =
  let subst = subst_term ?scale unbox sb in
  function
  | Eq (t1, t2, loc) -> Eq (subst t1, subst t2, loc)
  | Leq (t1, t2, loc) -> Leq (subst t1, subst t2, loc)
  | Opti (t1, t2, loc) -> Opti (subst t1, subst t2, loc)
  | Subopti (t1, t2, loc) -> Subopti (subst t1, subst t2, loc)

let sum_terms = function
  | [] -> Cst (0, 1)
  | [t] -> t
  | ts -> Add ts

let nsubst_sides =
  let exception Overflow in
  let scale = scale_term_with (fun q ->
      match source_fraction_opt q with
      | Some p -> p
      | None -> raise Overflow) in
  fun sb lhs rhs ->
  try nsubst_term ~scale sb lhs, nsubst_term ~scale sb rhs
  with Overflow ->
    (* Only whole summands can cross a comparison. Split sums in both
       the operand and its replacement, leaving product factors together. *)
    let summand j k (stay, move) t =
      match scale j k t with
      | term -> term :: stay, move
      | exception Overflow ->
        (* Scaling a single summand multiplies just one coefficient.
           If neither sign fits, source_fraction reports the overflow. *)
        let term = scale_term_with (fun q -> source_fraction (Num.minus_num q)) j k t in
        stay, term :: move in
    let rec side t =
      List.fold_left (fun (stay, move) t ->
          match t with
          | Lin (j, k, v) when VarMap.mem v sb ->
            List.fold_left (summand j k) (stay, move)
              (additive_summands [] (VarMap.find v sb))
          | Mul ts ->
            let neg, ts = List.fold_left_map factor false ts in
            if neg then stay, Mul ts :: move else Mul ts :: stay, move
          | _ -> t :: stay, move)
        ([], []) (additive_summands [] t)
    and factor neg t =
      (* A negative factor reverses the whole product. Keep a difference
         inside its factor so substitution never distributes a product. *)
      match side t with
      | stay, [] -> neg, sum_terms stay
      | [], move -> not neg, sum_terms move
      | stay, move -> neg, diff (sum_terms stay) (sum_terms move) in
    let left, to_right = side lhs and right, to_left = side rhs in
    sum_terms (left @ to_left), sum_terms (right @ to_right)

let nsubst_atom sb = function
  | Eq (t1, t2, loc) ->
    let lhs, rhs = nsubst_sides sb t1 t2 in
    Eq (lhs, rhs, loc)
  | Leq (t1, t2, loc) ->
    let lhs, rhs = nsubst_sides sb t1 t2 in
    Leq (lhs, rhs, loc)
  | Opti (t1, t2, loc) ->
    Opti (nsubst_term sb t1, nsubst_term sb t2, loc)
  | Subopti (t1, t2, loc) ->
    Subopti (nsubst_term sb t1, nsubst_term sb t2, loc)

let hvsubst_atom sb = function
  | Eq (t1, t2, loc) ->
    Eq (hvsubst_term sb t1, hvsubst_term sb t2, loc)
  | Leq (t1, t2, loc) ->
    Leq (hvsubst_term sb t1, hvsubst_term sb t2, loc)
  | Opti (t1, t2, loc) ->
    Opti (hvsubst_term sb t1, hvsubst_term sb t2, loc)
  | Subopti (t1, t2, loc) ->
    Subopti (hvsubst_term sb t1, hvsubst_term sb t2, loc)

let atom_size = function
  | Eq (t1, t2, loc)
  | Leq (t1, t2, loc)
  | Opti (t1, t2, loc)
  | Subopti (t1, t2, loc) ->
    term_size t1 + term_size t2 + 1  

let formula_size = List.fold_left
    (fun s a -> s + atom_size a) 0

let iter_terms f = function
  | Eq (t1, t2, loc)
  | Leq (t1, t2, loc)
  | Opti (t1, t2, loc)
  | Subopti (t1, t2, loc) -> f t1; f t2

let rec denom = function
  | Cst (_, d) -> Big_int.(abs_big_int (big_int_of_int d))
  | Lin (_, d, _) -> Big_int.(abs_big_int (big_int_of_int d))
  | Add cmb ->
    List.fold_left (fun a t -> lcm_big_int a (denom t))
      Big_int.unit_big_int cmb
  | Mul cmb ->
    List.fold_left (fun a t -> Big_int.mult_big_int a (denom t))
      Big_int.unit_big_int cmb

open Format

let rec strip_zero_addends = function
  | Add ts ->
    let rec collect t acc = match strip_zero_addends t with
      | Add ts -> List.fold_right collect ts acc
      | Cst (0, _) -> acc
      | t -> t :: acc in
    (match List.fold_right collect ts [] with
     | [] -> Cst (0, 1)
     | [t] -> t
     | ts -> Add ts)
  | Mul ts ->
    let rec collect t acc = match strip_zero_addends t with
      | Mul ts -> List.fold_right collect ts acc
      | t -> t :: acc in
    let fs = List.fold_right collect ts [] in
    if List.exists (function Cst (0, _) -> true | _ -> false) fs then
      Cst (0, 1)
    else
      (match List.filter (function Cst (j, k) when j = k -> false | _ -> true) fs with
       | [] -> Cst (1, 1)
       | [t] -> t
       | ts -> Mul ts)
  | t -> t

let rec pr_factor ~first ppf = function
  | Add _ as t -> fprintf ppf "(%a)" pr_sum t
  | Mul _ as t -> fprintf ppf "(%a)" pr_sum t
  | Cst (m, 1) when m < 0 && not first -> fprintf ppf "(%d)" m
  | Lin (m, 1, v) when m < 0 && not first ->
    if m = -1 then fprintf ppf "(-%s)" (var_str v)
    else fprintf ppf "(%d %s)" m (var_str v)
  | Lin (m, 1, v) when m <> 1 && not first ->
    fprintf ppf "(%d %s)" m (var_str v)
  | t -> pr_sum ppf t

and pr_sum ppf = function
  | Cst (m, 1) -> fprintf ppf "%d" m
  | Cst (m, n) -> fprintf ppf "(%d/%d)" m n
  | Lin (1, 1, v) -> fprintf ppf "%s" (var_str v)
  | Lin (-1, 1, v) -> fprintf ppf "-%s" (var_str v)
  | Lin (m, 1, v) -> fprintf ppf "%d %s" m (var_str v)
  | Lin (m, n, v) -> fprintf ppf "(%d/%d) %s" m n (var_str v)
  | Add cmb -> fprintf ppf "@[<hov>%a@]" (pr_sep_list " +" pr_sum) cmb
  | Mul [] -> fprintf ppf "1"
  | Mul [t] -> pr_sum ppf t
  | Mul (t :: ts) ->
    fprintf ppf "%a" (pr_factor ~first:true) t;
    List.iter (fun f -> fprintf ppf "*%a" (pr_factor ~first:false) f) ts

let pr_term ppf t = pr_sum ppf (strip_zero_addends t)

let flatten_with_extra t =
  let rec flat (vars, extra, (j,k as cst) as acc) = function
    | Add sum -> List.fold_left flat acc sum
    | Cst (j2,k2) -> vars, extra, add_fraction j k j2 k2
    | Lin (j,k,v) -> (j,k,v)::vars, extra, cst
    | Mul _ as m -> vars, m::extra, cst in
  flat ([], [], (0,1)) t

let flatten t =
  let vars, _, cst = flatten_with_extra t in
  vars, cst

let equal_to_cst =
  let rec flatten = function
    | Add [t] -> flatten t
    | t -> t in
 function
  | Eq (t1, t2, _) ->
    (match flatten t1, flatten t2 with
     | Lin _, Cst _
     | Cst _, Lin _ -> true
     | _ -> false)
  | _ -> false

(* Simplified, i.e. non-normalizing, detection of directed opti atoms. *)
let factor_opti t1 t2 =
  let unpack (j,k,v) = Lin (j,k,v) in
  let uncst (j,k) = if j=0 then [] else [Cst (j,k)] in
  let negate j = if j=min_int then raise Not_found else -j in
  let negterms = List.map (fun (j,k,v) -> negate j,k,v) in
  let negextra = List.map (scale_term (-1) 1) in
  let negcst (j,k) = negate j,k in
  try
    let ts1, ex1, cst1 = flatten_with_extra t1
    and ts2, ex2, cst2 = flatten_with_extra t2 in
    let (j,k,v as i) = List.find (fun (j,k,v as term) ->
        j <> 0 && k <> 0 && j <> min_int && k <> min_int &&
        not (List.exists (has_var_term v) ex1) &&
        not (List.exists (has_var_term v) ex2) &&
        List.mem term ts2) ts1 in
    let vs1, ts1 = List.partition ((=) i) ts1
    and vs2, ts2 = List.partition ((=) i) ts2 in
    let ts1 = List.tl vs1 @ ts1 and ts2 = List.tl vs2 @ ts2 in
    let s = (j > 0) = (k > 0) in
    let ts1, ts2, ex1, ex2, cst1, cst2 =
      if not s then ts1, ts2, ex1, ex2, cst1, cst2
      else negterms ts1, negterms ts2, negextra ex1, negextra ex2, negcst cst1, negcst cst2 in
    Some ((abs j, abs k, v), s, Add (map_append unpack ts1 (ex1 @ uncst cst1)),
          Add (map_append unpack ts2 (ex2 @ uncst cst2)))
  with Not_found -> None
     | Coefficient_overflow _ -> None

let direct_opti t1 t2 =
  match factor_opti t1 t2 with
  | None -> None
  | Some ((j,k,v), sign, left, right) ->
      let g = gcd j k in
      let divide = scale_term (k/g) (j/g) in
      (try Some (v, sign, divide left, divide right)
       with Coefficient_overflow _ -> None)

let prim_constr_var = function
  | Opti (t1, t2, _)
  | Subopti (t1, t2, _) ->
    (match direct_opti t1 t2 with
     | Some (v, _, _, _) -> Some v
     | None -> None)
  | _ -> None

let taut_atom_or_undir_opti = function
  | Eq (t1, t2, _) -> t1 = t2
  | Leq (t1, t2, _) -> t1 = t2
  | Subopti (t1, t2, _)
  | Opti (t1, t2, _) -> direct_opti t1 t2 = None

(* A term that is zero as [pr_term] prints it, or once its constants and
   variables cancel. The polynomial is exact, so it cannot overflow. *)
let rec is_zero_term t =
  match strip_zero_addends t with
  | Cst (0, _) | Lin (0, _, _) -> true
  | Add ts when List.for_all is_zero_term ts -> true
  | Mul ts when List.exists is_zero_term ts -> true
  | t ->
    (try is_zero_poly (poly_of_term t)
     with Projection_limit Expansion -> false)

(* [t ≤ 0] with the variables of negative coefficient moved to the right,
   so that [k + -n ≤ 0] prints as [k ≤ n]. *)
let leq_zero_sides t =
  let vars, extra, (j, k) = flatten_with_extra (strip_zero_addends t) in
  let vars = List.filter (fun (j, _, _) -> j <> 0) vars in
  let positive (j, k) = (j > 0) = (k > 0) in
  if j = min_int || List.exists (fun (j, _, _) -> j = min_int) vars
  then t, Cst (0, 1)
  else
    let left, right =
      List.partition (fun (j, k, _) -> positive (j, k)) (List.rev vars) in
    let cst_left, cst_right =
      if j = 0 then [], []
      else if positive (j, k) then [Cst (j, k)], []
      else [], [Cst (-j, k)] in
    sum_terms (List.map (fun (j, k, v) -> Lin (j, k, v)) left @ extra @ cst_left),
    sum_terms (List.map (fun (j, k, v) -> Lin (-j, k, v)) right @ cst_right)

(* The two sides of the inequality that [Opti (t1, t2)] states when one of
   its terms is zero, [None] when neither is. When splitting the other
   term overflows a constant sum, as in [factor_opti], it stays whole. *)
let opti_leq_sides t1 t2 =
  let sides t =
    try leq_zero_sides t
    with Coefficient_overflow _ -> t, Cst (0, 1) in
  if is_zero_term t1 then Some (sides t2)
  else if is_zero_term t2 then Some (sides t1)
  else None

let pr_atom ppf = function
  | Eq (t1, t2, _) ->
    fprintf ppf "@[<2>%a@ =@ %a@]" pr_term t1 pr_term t2
  | Leq (t1, t2, _) ->
    fprintf ppf "@[<2>%a@ ≤@ %a@]" pr_term t1 pr_term t2
  | Opti (t1, t2, _) ->
    (* [Opti (t1, t2)] states max (t1, t2) = 0. Without a variable to
       give it a direction, it prints as an inequality when one term is
       zero, and as [0=max (t1, t2)] otherwise. *)
    (match factor_opti t1 t2 with
    | None ->
      (match opti_leq_sides t1 t2 with
       | Some (left, right) ->
         fprintf ppf "@[<2>%a@ ≤@ %a@]" pr_term left pr_term right
       | None ->
         fprintf ppf "@[<2>0=max@ (%a,@ %a)@]" pr_term t1 pr_term t2)
    | Some ((j,k,v), true, t1, t2) ->
      fprintf ppf "@[<2>%a=min@ (%a,@ %a)@]" pr_term (Lin (j,k,v))
        pr_term t1 pr_term t2
    | Some ((j,k,v), false, t1, t2) ->
      fprintf ppf "@[<2>%a=max@ (%a,@ %a)@]" pr_term (Lin (j,k,v))
        pr_term t1 pr_term t2)
  | Subopti (t1, t2, _) ->
    (* [Subopti (t1, t2)] states min (t1, t2) ≤ 0. *)
    match factor_opti t1 t2 with
    | None ->
      fprintf ppf "@[<2>min@ (%a,@ %a) ≤ 0@]" pr_term t1 pr_term t2
    | Some ((j,k,v), true, t1, t2) ->
      fprintf ppf "@[<2>%a≤max@ (%a,@ %a)@]" pr_term (Lin (j,k,v))
        pr_term t1 pr_term t2
    | Some ((j,k,v), false, t1, t2) ->
      fprintf ppf "@[<2>min@ (%a,@ %a)≤%a@]"
        pr_term t1 pr_term t2 pr_term (Lin (j,k,v))

let pr_formula ppf atoms =
  pr_sep_list " ∧" pr_atom ppf atoms
  
let pr_num_subst ppf sb =
  pr_sep_list ";" (fun ppf (v,(t,_)) ->
    fprintf ppf "%s:=%a" (var_str v) pr_term t) ppf
    (varmap_to_assoc sb)
  
let pr_nsubst ppf sb =
  pr_sep_list ";" (fun ppf (v,t) ->
    fprintf ppf "%s:=%a" (var_str v) pr_term t) ppf
    (varmap_to_assoc sb)

let term_no_parens t = match strip_zero_addends t with
  | Lin (1, 1, _) | Cst _ -> true
  | _ -> false

type ratio = Num.num
let ratio_of_pair a b = Num.(num_of_int a // num_of_int b)
let div_ratio a b = Num.(a // b)
let inv_ratio a = Num.(num_of_int 1 // a)
let equal_ratio a b = Num.(a =/ b)

type opportunity = Unseen | Redundant | Possible
type search_mode = Ordinary | Observe of opportunity ref | Recover
type fits = {
  affine : search_mode;
  joint : search_mode;
  guard : search_mode;
}
let ordinary_fits = { affine = Ordinary; joint = Ordinary; guard = Ordinary }

type guard_work_kind =
  | Guard_separator
  | Guard_validate
  | Guard_candidate
  | Guard_candidate_prep
  | Guard_other_rows

exception Guard_search_limit of string
exception Confirmation_limit
let guard_search_limit_msg = "guarded numeric abduction exhausted its work limit"
let guard_projection_limit_msg =
  "guarded numeric abduction reached repeated projection row limits"
let hidden_extremum_msg =
  "A min/max requirement constrains an index beyond its precondition or branch premise"
let source_range_error_msg =
  "Numeric inference exceeded the source coefficient range"

let located_range_error_msg source =
  if source = dummy_loc then source_range_error_msg else
  let note text place = Format.asprintf "\n%a\nNote: %s" pr_loc_long place text in
  String.concat ""
    (source_range_error_msg
     :: note "Scaling this constraint exceeds the coefficient range." source
     :: List.map (fun (beg_pos, end_pos) ->
         note "The constraint is used at this call." (make_loc beg_pos end_pos))
       (guard_calls source))

let () = Printexc.register_printer (function
    | Coefficient_overflow _ -> Some source_range_error_msg
    | _ -> None)
