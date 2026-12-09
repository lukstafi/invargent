(** Numeric sort operations for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)

let abd_rotations = ref (* 2 *)3(* 4 *)
let abd_prune_at = ref (* 4 *)6(* 10 *)
let abd_timeout_count = ref (* 500 *)1000(* 5000 *)
let abd_candidates_count = ref 100_000
let guard_abduction_work = ref 8_000_000
let search_max_rows = ref 8_192
let abd_discard_param_only = ref (* false *)true
let abd_fail_timeout_count = ref 20
let aggressive_discard = ref (* false *)true
let disjelim_rotations = ref 3
let abductive_disjelim = ref false(* true *)
let strong_int_pruning = ref false
let passing_ineq_trs = ref false
let subopti_of_cst = ref `No_sides
let revert_csts = ref true(* false *)
let discard_penalty = ref 2
let more_general = ref (* true *)false
let general_reward = ref 2
let affine_penalty = ref (* 4 *)3
let affine_threshold = ref 2
let affine_thresh_penalty = ref 3
let reward_constrn = ref 2 (* (-1) *)
let complexity_penalty = ref 2.5
let reward_locality = ref 3
let multi_levels_penalty = ref 4
let escaping_var_penalty = ref 4
let locality_vars_penalty = ref 6
let nonparam_vars_penalty = ref 6
let no_prem_var_penalty = ref 6
let no_prem_penalty_derived_only = ref true
let abduct_source_bonus = ref 0
(* special_source_bonus is used only when prefer_bound_to_local is true. *)
let special_source_bonus = ref 7
(* uplevel_penalty is used only when prefer_bound_to_outer is true. *)
let uplevel_penalty = ref 9
let prefer_bound_to_local = ref false
let prefer_bound_to_outer = ref false
let only_off_by_1 = ref false
let concl_abd_penalty = ref 4
let discourage_upper_bound = ref 6
let discourage_already_bounded = ref 4
let upper_bound_outer_penalty = ref 5
let implied_by_prem_penalty = ref 0
let implicit_eq_penalty = ref 10
let encourage_not_yet_bounded = ref 2
let discourage_equations_1 = ref 4
let discourage_equations_2 = ref 4
let implied_ineqn_compensation = ref 1
let abd_scoring = ref `Sum
let complexity_scale = ref (`LinThres (2.0, 2.0)) (* (`Pow 2.0) *)
let preserve_params = ref false(* true *)
let preserve_only_target = ref false(* true *)
let max_opti_postcond = ref 5
let max_subopti_postcond = ref 5
let opti_postcond_reward = ref 5
let primary_only_target = ref true
let excuse_case_by_common = ref (* true *)false
let verif_all_brs = ref false(* true *)
let verif_incremental = ref (* true *)false

let abd_fail_flag = Defs.num_abd_fail_flag
let abd_timeout_flag = Defs.num_abd_timeout_flag
let abd_candidates_flag = Defs.num_abd_candidates_flag

type abd_flags = {
  timeout : bool;
  candidates : bool;
  fail : bool;
}

let save_abd_flags () = {
  timeout = !abd_timeout_flag;
  candidates = !abd_candidates_flag;
  fail = !abd_fail_flag;
}

let restore_abd_flags f =
  abd_timeout_flag := f.timeout;
  abd_candidates_flag := f.candidates;
  abd_fail_flag := f.fail

let clear_abd_flags () =
  abd_timeout_flag := false;
  abd_candidates_flag := false;
  abd_fail_flag := false

let merge_abd_flags a b = {
  timeout = a.timeout || b.timeout;
  candidates = a.candidates || b.candidates;
  fail = a.fail || b.fail;
}

open Defs
open NumDefs
(* open Terms *)
open Num
open Aux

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

(* Raised by a check given [max_rows] once its derived rows, polynomial
   expansions, or extremum branch visits exceed their budget. It is not a
   verdict: the formula may be satisfiable or not. *)
exception Projection_limit
exception Nonlinear_elimination

let (!/) i = num_of_int i
type mon = NumDefs.Mon.t
type w = (mon * num) list * num * loc
type w_subst = w MonMap.t

let mon_min_var cmp_v m = List.hd (List.sort cmp_v m)

let cmp_mon cmp_v m1 m2 =
  match m1, m2 with
  | [v1], [v2] -> cmp_v v1 v2
  | _ ->
    let s1 = List.sort cmp_v m1 and s2 = List.sort cmp_v m2 in
    let c = cmp_v (List.hd s1) (List.hd s2) in
    if c <> 0 then c
    else
      let d = Stdlib.compare (List.length s2) (List.length s1) in
      if d <> 0 then d
      else
        let rec lex = function
          | [], [] -> 0
          | v1 :: t1, v2 :: t2 ->
            let c = cmp_v v1 v2 in
            if c <> 0 then c else lex (t1, t2)
          | _ -> assert false in
        lex (s1, s2)

let monmap_to_assoc m = MonMap.bindings m
let monmap_of_assoc l =
  List.fold_left (fun acc (k, v) -> MonMap.add k v acc) MonMap.empty l
let monmap_merge sb1 sb2 = MonMap.union (fun _ v1 _ -> Some v1) sb1 sb2
let concat_monmap f m =
  MonMap.fold (fun k v acc -> List.rev_append (f k v) acc) m []

let mon_has_any vars m = List.exists (fun v -> VarSet.mem v vars) m
let mon_all_in vars m = List.for_all (fun v -> VarSet.mem v vars) m
let w_has_nonlinear (mons, _, _) =
  List.exists (fun (m, _) -> Mon.is_nonlin m) mons

let w_size (vars, cst, _) =
  (if cst =/ !/0 then 0 else 1) +
    List.fold_left
      (fun acc (_, coef) -> if coef =/ !/0 then acc else acc + 1) 0 vars

let w_complexity1 bvs vars =
  let update =
    match !complexity_scale with
    | `Pow pow_scale ->
      fun kk -> kk ** pow_scale *. !complexity_penalty
    | `LinThres (thres, step) ->
      fun kk ->
        if kk < thres then kk *. !complexity_penalty
        else kk *. !complexity_penalty +. step in
  int_of_float
    (List.fold_left
       (fun acc (m, k) ->
          if mon_has_any bvs m && k <>/ !/0 then
            let r = Ratio.float_of_ratio (Num.ratio_of_num k) in
            let r' =
              Ratio.float_of_ratio (Num.ratio_of_num (!/1 // k)) in
            let kk = max (abs_float r) (abs_float r') in
            acc -. update kk
          else acc)
       0. vars)

let w_complexity2 bvs (vars, cst, _) =
  let open Big_int in
  let ratio_size r =
    pred_big_int
      (add_big_int
         (abs_big_int (Ratio.numerator_ratio r))
         (abs_big_int (Ratio.denominator_ratio r))) in
  let cc = ratio_size (Num.ratio_of_num cst) in
  let reward = big_int_of_int !opti_postcond_reward in
  List.fold_left
    (fun acc (m, k) ->
       if mon_has_any bvs m then
         sub_big_int acc (ratio_size (Num.ratio_of_num k))
       else add_big_int acc reward)
    cc vars

let compare_comb vars1 vars2 =
  let rec loop = function
    | [], [] -> 0
    | [], _ -> -1
    | _, [] -> 1
    | (m1, k1)::vars1, (m2, k2)::vars2 ->
      let c = Mon.compare m1 m2 in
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
  Format.fprintf ppf "%s*%a" (string_of_num n) Mon.pr m

let pr_w ppf (vs, cst, _ : w) =
  if vs = [] then Format.fprintf ppf "%s" (string_of_num cst)
  else Format.fprintf ppf "@[<2>%a@ +@ %s@]"
    (pr_sep_list "+" pr_vnum) vs (string_of_num cst)

let pr_sw ppf (m, w) =
  Format.fprintf ppf "@[<2>%a@ =@ %a@]" Mon.pr m pr_w w

let pr_w_subst ppf sb =
  Format.fprintf ppf "@[<2>%a@]" (pr_sep_list "," pr_sw)
    (monmap_to_assoc sb)

let pr_ineq ppf (m, (wl, wr)) =
  let wl = affine_to_ineqn wl
  and wr = affine_to_ineqn wr in
  Format.fprintf ppf "@[<2>[%a]@ ≤@ %a@ ≤@ [%a]@]"
    (pr_sep_list ";" pr_w) wl Mon.pr m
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


let mult c (vars, cst, loc as w) =
  if c =/ !/1 then w
  else if c =/ !/(-1) then
    List.map (fun (v, k) -> v, minus_num k) vars, minus_num cst, loc
  else
    List.map (fun (v, k) -> v, c */ k) vars, c */ cst, loc

let sum_w ~cmp_v (vars1, cst1, loc1 as w1) (vars2, cst2, loc2 as w2) =
  let loc = loc_union loc1 loc2 in
  (* Alternative in case arguments were not normalized:  *)
  (* let vars = map_reduce ~cmp_k:cmp_v (+/) (!/0) (vars1 @ vars2) in *)
  (* We normalize [w] combinations prior to operating on them. *)
  (* FIXME: recover normalization guarantee. *)
  let cmp_m = cmp_mon cmp_v in
  let cmp (x,_) (y,_) = cmp_m x y in
  let vars = union_merge cmp
      (fun (v1,k1) (v2,k2) ->
         if v1<>v2 then Format.printf
             "sum_w: order mism:@ w1=%a@ w2=%a@\n%!" pr_w w1 pr_w w2;
         assert (v1=v2); v1, k1+/k2)
      vars1 vars2 in
  let vars =
    List.filter (fun (_,k) -> k <>/ !/0) vars in
  vars, cst1 +/ cst2, loc

let norm_w ~cmp_v (vars, cst, loc) =
  let cmp_m = cmp_mon cmp_v in
  let vars = map_reduce ~cmp_k:cmp_m (+/) (!/0) vars in
  let vars =
    List.filter (fun (_,k) -> k <>/ !/0) vars in
  vars, cst, loc

let mul_w ?(charge=ignore) ~cmp_v (mons1, cst1, loc1) (mons2, cst2, loc2) =
  let n1 = List.length mons1 + (if cst1 =/ !/0 then 0 else 1) in
  let n2 = List.length mons2 + (if cst2 =/ !/0 then 0 else 1) in
  if n1 > 0 && n2 > 0 && n1 > NumDefs.max_poly_monomials / n2 then
    raise Projection_limit;
  if n1 > 1 && n2 > 1 then charge (n1 * n2);
  let loc = loc_union loc1 loc2 in
  let terms =
    (if cst2 =/ !/0 then [] else List.map (fun (m, k) -> m, k */ cst2) mons1)
    @ (if cst1 =/ !/0 then [] else List.map (fun (m, k) -> m, cst1 */ k) mons2)
    @ concat_map (fun (m1, k1) ->
        List.map (fun (m2, k2) -> Mon.mul m1 m2, k1 */ k2) mons2) mons1 in
  let res_mons, _, _ as res = norm_w ~cmp_v (terms, cst1 */ cst2, loc) in
  if List.length res_mons > NumDefs.max_poly_monomials then
    raise Projection_limit;
  res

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
  vars <> [] && List.for_all (fun (m, _) -> Mon.is_int m) vars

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
  if not (Mon.is_int m) ||
     not (List.for_all (fun (m', _) -> Mon.is_int m') vars) ||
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

let unsubst sb =
  MonMap.fold
    (fun m (vars, cst, loc) acc -> ((m, !/(-1))::vars, cst, loc)::acc)
    sb []

(* FIXME: no need to sort the variables? *)
let unsolve (ineqs : ineqs) : w list = concat_monmap
  (fun m (left, right) ->
    let left = affine_to_ineqn left
    and right = affine_to_ineqn right in
    List.map (fun (vars, cst, loc) -> (m, !/(-1))::vars, cst, loc)
      left @
      List.map (fun rhs ->
          let vars, cst, loc = mult !/(-1) rhs in
          (m, !/1)::vars, cst, loc)
        right)
  ineqs

let w_atom_loc = function
  | Eq_w (_, _, loc)
  | Leq_w (_, _, loc) -> loc
  | Opti_w ((_, _, lc1), (_, _, lc2))
  | Subopti_w ((_, _, lc1), (_, _, lc2)) -> loc_union lc1 lc2

let rec flatten_term ?(charge=ignore) ~cmp_v loc = function
  | Cst (j, k) -> [], !/j // !/k, loc
  | Lin (0, _, _) -> [], !/0, loc
  | Lin (j, k, v) -> [[v], !/j // !/k], !/0, loc
  | Add sum ->
    List.fold_left (fun acc t -> sum_w ~cmp_v acc (flatten_term ~charge ~cmp_v loc t))
      ([], !/0, loc) sum
  | Mul factors ->
    List.fold_left (fun acc t -> mul_w ~charge ~cmp_v acc (flatten_term ~charge ~cmp_v loc t))
      ([], !/1, loc) factors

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

let subst_mon_by_vars ~cmp_v loc eqs m =
  List.fold_left (fun acc v ->
      let factor =
        match MonMap.find_opt [v] eqs with
        | Some w_v -> w_v
        | None -> [[v], !/1], !/0, loc in
      mul_w ~cmp_v acc factor)
    ([], !/1, loc) m

(* Single-pass substitution returning [None] when [eqs] touches no monomial
   in [vars]. Because [cmp_v] is a strict total order, untouched terms stay
   in their normalized [cmp_mon cmp_v] order and merge once with the
   substituted terms instead of folding [sum_w] over every entry. *)
let subst_w_opt ~cmp_v (eqs : w_subst) (vars, cst, loc : w) : w option =
  if MonMap.is_empty eqs || vars = [] then None else
  let apply_exact (m, k) =
    match MonMap.find_opt m eqs with
    | Some w_m -> mult k w_m
    | None -> [m, k], !/0, loc in
  let expand_entry (m, k) =
    match MonMap.find_opt m eqs with
    | Some w_m -> Some (mult k w_m)
    | None ->
      if Mon.is_nonlin m && List.exists (fun v -> MonMap.mem [v] eqs) m then
        let prod_mons, prod_cst, _ = subst_mon_by_vars ~cmp_v loc eqs m in
        let expanded =
          List.fold_left (fun acc pmk -> sum_w ~cmp_v acc (apply_exact pmk))
            ([], prod_cst, loc) prod_mons in
        Some (mult k expanded)
      else None in
  let rec loop untouched_rev touched_acc changed = function
    | [] ->
      if not changed then None
      else if untouched_rev = [] then
        let res_vars, res_cst, _ = touched_acc in
        Some (res_vars, res_cst +/ cst, loc)
      else
        let touched_vars, touched_cst, _ = touched_acc in
        if touched_vars = [] then
          Some (List.rev untouched_rev, touched_cst +/ cst, loc)
        else
          let res_vars, res_cst, _ =
            sum_w ~cmp_v (List.rev untouched_rev, cst, loc) touched_acc in
          Some (res_vars, res_cst, loc)
    | mk :: rest ->
      (match expand_entry mk with
       | Some term ->
         let touched_acc =
           if changed then sum_w ~cmp_v touched_acc term else term in
         loop untouched_rev touched_acc true rest
       | None ->
         loop (mk :: untouched_rev) touched_acc changed rest) in
  loop [] ([], !/0, loc) false vars

let subst_w ~cmp_v (eqs : w_subst) (w : w) : w =
  match subst_w_opt ~cmp_v eqs w with
  | None -> w
  | Some w' -> w'

let subst_2w ~cmp_v (eqs : w_subst) (w1, w2) =
  subst_w ~cmp_v eqs w1, subst_w ~cmp_v eqs w2

let subst_if_qv ~uni_v ~bvs ~cmp_v (eqs : w_subst) (vars, _, _ as w) =
  if vars=[] then w
  else
    let all_vs = concat_map (fun (m, _) -> m) vars in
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
  MonMap.mem m sb || (Mon.is_nonlin m && List.exists (fun v -> MonMap.mem [v] sb) m)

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
let apply_sb_to_eqs ~cmp_v ~sb eqs =
  if MonMap.is_empty sb || MonMap.is_empty eqs then eqs, [] else
  let cmp_m = cmp_mon cmp_v in
  (* For linear rows, a key of [eqs] can enter [rhs'] only from an RHS of [sb];
     check [sb] once instead of probing [eqs] per updated entry. *)
  let sb_rhs_hits_eqs =
    MonMap.exists (fun _ (mons, _, _) ->
        List.exists (fun (m', _) -> sb_touches_mon eqs m') mons) sb in
  let popped = ref [] in
  let kept =
    MonMap.filter_map (fun m (_, _, rhs_loc as rhs) ->
        if sb_touches_mon sb m then (
          let full = sum_w ~cmp_v ([m, !/(-1)], !/0, rhs_loc) rhs in
          let sub = subst_w ~cmp_v sb full in
          if not (zero_p sub) then popped := sub :: !popped;
          None)
        else
          match subst_w_opt ~cmp_v sb rhs with
          | None -> Some rhs
          | Some rhs' ->
            if displaced ~cmp_m ~check_keys:(sb_rhs_hits_eqs || w_has_nonlinear rhs)
                ~is_key:(sb_touches_mon eqs) m rhs' then (
              let sub = sum_w ~cmp_v ([m, !/(-1)], !/0, rhs_loc) rhs' in
              if not (zero_p sub) then popped := sub :: !popped;
              None)
            else Some rhs')
      eqs in
  kept, !popped

let subst_one ~cmp_v (m, w) arg =
  let sb = MonMap.singleton m w in
  match subst_w_opt ~cmp_v sb arg with
  | None -> arg
  | Some w' -> w'

let apply_one_sb ~cmp_v (m_sb, w_sb) acc =
  let cmp_m = cmp_mon cmp_v in
  let sb = MonMap.singleton m_sb w_sb in
  let acc_touches m' =
    List.mem_assoc m' acc ||
    (Mon.is_nonlin m' && List.exists (fun v -> List.mem_assoc [v] acc) m') in
  let kept, popped =
    List.fold_left (fun (kept, popped) (m, (_, _, rhs_loc as rhs)) ->
        if sb_touches_mon sb m then
          let full = sum_w ~cmp_v ([m, !/(-1)], !/0, rhs_loc) rhs in
          let sub = subst_w ~cmp_v sb full in
          if zero_p sub then kept, popped
          else kept, sub :: popped
        else
          match subst_w_opt ~cmp_v sb rhs with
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

let subst_w_atom ~cmp_v eqs =
  function
  | Eq_w w -> Eq_w (subst_w ~cmp_v eqs w)
  | Leq_w w -> Leq_w (subst_w ~cmp_v eqs w)
  | Opti_w w12 -> Opti_w (subst_2w ~cmp_v eqs w12)
  | Subopti_w w12 -> Subopti_w (subst_2w ~cmp_v eqs w12)

let subst_w_formula ~cmp_v eqs = List.map (subst_w_atom ~cmp_v eqs)

let frac_of_num k =
  let k = ratio_of_num k in
  Big_int.int_of_big_int (Ratio.numerator_ratio k),
  Big_int.int_of_big_int (Ratio.denominator_ratio k)

let num_fits_int k = source_fraction_opt k <> None

let row_fits_int (vars, cst, _) =
  num_fits_int cst && List.for_all (fun (_, c) -> num_fits_int c) vars

let row_vars_fit_sides (vars, _, _) =
  List.for_all (fun (_, c) -> num_fits_int (abs_num c)) vars

let row_fits_sides (vars, cst, _ as row) =
  num_fits_int (abs_num cst) && row_vars_fit_sides row

let can_expand_w w = row_fits_int (norm_by_gcd w)

let orient_expandable_eq w =
  if can_expand_w w then Some w
  else
    let neg = mult !/(-1) w in
    if can_expand_w neg then Some neg else None

let expandable_row ~equ w =
  if equ then orient_expandable_eq w
  else if can_expand_w w then Some w else None

let can_expand_pair (w1, w2) = can_expand_w w1 && can_expand_w w2

let denom_of_num k =
  let k = ratio_of_num k in
  Ratio.denominator_ratio k

let denom_w (vars,cst,_) =
  let k = List.fold_left
      (fun acc (_,k) ->
         lcm_big_int acc (denom_of_num k))
      (denom_of_num cst) vars in
  num_of_big_int k

let expand_mon_term c m =
  let j, k = frac_of_num c in
  match m with
  | [v] -> Lin (j, k, v)
  | v :: vs ->
    if j = 1 && k = 1 then Mul (List.map (fun u -> Lin (1, 1, u)) m)
    else if j = -1 && k = 1 then Mul (Lin (-1, 1, v) :: List.map (fun u -> Lin (1, 1, u)) vs)
    else Mul (Cst (j, k) :: List.map (fun u -> Lin (1, 1, u)) m)
  | [] -> Cst (j, k)

let expand_w (vars, cst, loc) =
  let vars = List.map (fun (m, c) -> expand_mon_term c m) vars in
  let cst =
    let j, k = frac_of_num cst in
    if j=0 then [] else [Cst (j, k)] in
  match List.rev (cst @ vars) with
  | [] -> Cst (0,1)
  | [t] -> t
  | ts -> Add ts

let split_signed_vars vars = partition_map (fun (m, c) ->
    let term = expand_mon_term (abs_num c) m in
    if c >/ !/0 then Left term else Right term) vars

let expand_sides_cst (vars, cst, loc) =
  let left_vars, right_vars = split_signed_vars vars in
  let pack vars =
    match List.rev vars with
    | [] -> Cst (0,1)
    | [t] -> t
    | ts -> Add ts in
  pack left_vars, pack right_vars, cst, loc

let unexpand_sides_cst ~cmp_v ((lhs, rhs), cst, lc) =
  let lhs_w = flatten_term ~cmp_v lc lhs in
  let rhs_w = flatten_term ~cmp_v lc rhs in
  let lhs_mons, lhs_cst, _ = lhs_w in
  diff ~cmp_v (lhs_mons, cst +/ lhs_cst, lc) rhs_w

let canon_comb vars =
  List.filter (fun (_, c) -> c <>/ !/0)
    (map_reduce ~cmp_k:Mon.compare (+/) (!/0) vars)

let split_sides_w (vars, cst, loc) =
  let left, right = partition_map (fun (m, c) ->
      if c >/ !/0 then Left (m, c) else Right (m, minus_num c))
      (List.filter (fun (_, c) -> c <>/ !/0) vars) in
  canon_comb left, canon_comb right, cst, loc

let unsplit_sides_w ~cmp_v ((lhs, rhs), cst, lc) =
  let combined = lhs @ List.map (fun (m, c) -> m, minus_num c) rhs in
  norm_w ~cmp_v (combined, cst, lc)

let expand_sides (vars, cst, _) =
  let left_vars, right_vars = split_signed_vars vars in
  let left_cst, right_cst =
    let j, k = frac_of_num (abs_num cst) in
    if cst >/ !/0 then [Cst (j, k)], []
    else if cst </ !/0 then [], [Cst (j, k)]
    else [], [] in
  let pack cst vars =
    match List.rev (cst @ vars) with
    | [] -> Cst (0,1)
    | [t] -> t
    | ts -> Add ts in
  pack left_cst left_vars, pack right_cst right_vars

let expand_cst cst =
  let j, k = frac_of_num cst in Cst (j, k)

let unexpand_sides ~cmp_v ((lhs, rhs), lc) =
  diff ~cmp_v (flatten_term ~cmp_v lc lhs) (flatten_term ~cmp_v lc rhs)

let expand_atom_row equ (_, _, loc as row) =
  let left, right =
    if row_fits_sides row then expand_sides row
    else
      (* min_int is writable on the left even when its magnitude cannot be
         written on the right. Keep its original sign. *)
      expand_w row, Cst (0,1) in
  if equ then Eq (left, right, loc) else Leq (left, right, loc)

let expand_atom equ w = expand_atom_row equ (norm_by_gcd w)

let expand_atom_opt equ w =
  map_opt (expandable_row ~equ w) (expand_atom equ)

(* Internal elimination uses unbounded rationals. A row is already known to
   be contradictory here; attaching printable source terms is optional. *)
let fail_row message (_,_,loc as row) =
  let details = try
      let lhs,rhs = expand_sides (norm_by_gcd row) in
      Some (Terms.num lhs,Terms.num rhs)
    with Failure msg when msg="int_of_big_int" -> None in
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
  List.for_all (fun (m, c) -> Mon.is_int m && Num.is_integer_num c) vars

let subsort_w v w =
  var_sort v <> Int_sort || integer_w w

(* Prefer a single variable on a positive side, e.g. [height = child+1].
   A change of pivot is a row operation on the whole solved system.
   Only degree-1 variable pivots are published into the returned substitution. *)
let expand_subst ~cmp_v ~can_subst ~keep ~bvs eqs =
  let change_pivot pivot (vars, cst, loc) current =
    (* Equal names already have the representative selected by the solver.
       Flipping an alias can rename a repeated result index on every pass. *)
    let alias = match vars with
      | [[_], coef] -> coef =/ !/1 && cst =/ !/0
      | _ -> false in
    if alias || not (VarSet.mem pivot bvs) then current else
    let equation = ([pivot], !/(-1)) :: vars, cst, loc in
    let free v =
      can_subst v &&
      not (VarMap.mem v current || VarSet.mem v keep) &&
      not (List.exists (fun (m, _) -> m <> [v] && Mon.has_var v m) vars) in
    let repivot v =
      let terms, constant, loc = VarMap.find pivot current in
      if not (List.mem_assoc [v] terms) then current else
      let row = ([pivot], !/(-1)) :: terms, constant, loc in
      let _, rhs = extract_v_subst [v] row in
      let rhs = norm_w ~cmp_v rhs in
      (* Never repivot an integer variable onto a rational or fractional term:
         substituting that binding would corrupt every other integer row. *)
      if not (subsort_w v rhs) then current else
      let others = VarMap.map (subst_one ~cmp_v ([v], rhs))
          (VarMap.remove pivot current) in
      VarMap.add v rhs others in
    match expand_sides (norm_by_lcd equation) with
    | Lin (1, 1, v), _ when free v -> repivot v
    | _, Lin (1, 1, v) when free v -> repivot v
    | _ -> current in
  let rows = VarMap.fold change_pivot eqs eqs in
  VarMap.map (fun (_, _, lc as w) -> expand_w w, lc) rows, rows

let expand_formula = List.map
    (function
      | Eq_w w -> expand_atom true w
      | Leq_w w -> expand_atom false w
      | Opti_w w12 -> expand_opti w12
      | Subopti_w w12 -> expand_subopti w12)

let ans_to_num_formula (eqs, ineqs, optis, suboptis) =
  List.map (expand_atom true) (unsubst eqs)
  @ List.map (expand_atom false) (unsolve ineqs)
  @ List.map expand_opti optis
  @ List.map expand_subopti suboptis

let eqineq_to_num_formula_representable (eqn, ineqn) =
  map_some (expand_atom_opt true) eqn
  @ map_some (expand_atom_opt false) ineqn

let cnj_to_num_formula (eqn, ineqn, optis, suboptis) =
  List.map (expand_atom true) eqn
  @ List.map (expand_atom false) ineqn
  @ List.map expand_opti optis
  @ List.map expand_subopti suboptis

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

(* Transitive closure modulo constants, keeping the largest (tightest)
   constant offset for every pair of nodes. *)
let ineq_transitive_cl ~cmp_v edge_l =
  let edges = Hashtbl.create 8 in
  let nodes = Hashtbl.create 8 in
  let add_node t loc =
    if loc <> dummy_loc || not (Hashtbl.mem nodes t) then
      Hashtbl.replace nodes t loc in
  let add_tighter key (cst, _ as entry) =
    match Hashtbl.find_opt edges key with
    | Some (old_cst, _) when old_cst >=/ cst -> ()
    | _ -> Hashtbl.replace edges key entry in
  List.iter
    (fun (t1, t2, cst, loc) ->
       add_node t1 loc;
       add_node t2 dummy_loc;
       add_tighter (t1, t2) (cst, loc))
    edge_l;
  (* More edges by affine displacement. *)
  Hashtbl.iter
    (fun i lc1 ->
       Hashtbl.iter
         (fun j lc2 ->
            let vars, diff_cst, _ =
              unexpand_sides ~cmp_v ((i, j), dummy_loc) in
            if vars = [] then
              add_tighter (i, j) (minus_num diff_cst, loc_union lc1 lc2))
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
                     add_tighter (i, j) (c1 +/ c2, loc_union lc1 lc2))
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

(* Transitive closure modulo constants in exact rationals. *)
let w_transitive_cl edge_l =
  let add_tighter key (cst, loc) edges =
    match CombPairMap.find_opt key edges with
    | Some (old_cst, _) when old_cst >=/ cst -> edges
    | _ -> CombPairMap.add key (cst, loc) edges in
  let nodes, edges =
    List.fold_left (fun (nodes, edges) (t1, t2, cst, loc) ->
        let nodes = CombMap.add t2 dummy_loc (CombMap.add t1 loc nodes) in
        let edges = add_tighter (t1, t2) (cst, loc) edges in
        nodes, edges)
      (CombMap.empty, CombPairMap.empty) edge_l in
  let edges =
    CombMap.fold (fun i lc edges ->
        add_tighter (i, i) (!/0, lc) edges)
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
                  add_tighter (i, j) (c1 +/ c2, loc_union lc1 lc2) edges)
              edges node_keys)
        edges node_keys)
    edges node_keys

(* Transitive-closure table for [disjelim_aux]. Keeps the legacy [Hashtbl]
   key order when every variable coefficient fits in [int], and switches to
   exact [Num] keys when any coefficient exceeds [max_int] or equals [min_int]. *)
module type SideTable = sig
  type key
  type t
  val build : cmp_v:(var_name -> var_name -> int) -> w list -> t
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

module TermSideTable : SideTable = struct
  type key = term * term
  type t = (var_name -> var_name -> int) * (key, num * loc) Hashtbl.t
  let build ~cmp_v ws =
    cmp_v, ineq_transitive_cl ~cmp_v (List.map expand_sides_cst ws)
  let find_opt (_, edges) k = Hashtbl.find_opt edges k
  let fold f (cmp_v, edges) acc =
    Hashtbl.fold
      (fun k (cst, lc as entry) acc ->
         let entry =
           if num_fits_int cst ||
              can_expand_w (unexpand_sides_cst ~cmp_v (k, cst, lc)) then
             entry
           else
             match representable_lower_bound cst with
             | Some rcst -> rcst, lc
             | None -> entry in
         f k entry acc)
      edges acc
  let unsplit = unexpand_sides_cst
end

module ExactSideTable : SideTable = struct
  type key = (mon * num) list * (mon * num) list
  type t = (num * loc) CombPairMap.t
  let build ~cmp_v:_ ws =
    w_transitive_cl (List.map split_sides_w ws)
  let find_opt tbl k = CombPairMap.find_opt k tbl
  let fold = CombPairMap.fold
  let unsplit = unsplit_sides_w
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
  let l2 =
    let index = redund_index l1 in
    List.filter (fun e -> not (check_one_redund index e)) l2 in
  let l1 =
    let index = redund_index l2 in
    List.filter (fun e -> not (check_one_redund index e)) l1 in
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
  let all_vs = concat_map (fun (m, _) -> m) vars in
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
  let all_vs = m0 @ concat_map (fun (m, _) -> m) vars in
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
        match Mon.as_var m with Some v -> VarSet.add v acc | None -> acc)
      VarSet.empty vars in
  let nonlin_vars vars =
    List.fold_left (fun acc (m, _) ->
        if Mon.degree m >= 2 then VarSet.union (Mon.vars m) acc else acc)
      VarSet.empty vars in
  let cand = VarSet.diff (VarSet.inter (lin_vars vars1) (lin_vars vars2))
      (VarSet.union (nonlin_vars vars1) (nonlin_vars vars2)) in
  let cand = VarSet.filter
      (fun v -> Num.sign_num (List.assoc [v] vars1) =
                Num.sign_num (List.assoc [v] vars2)) cand in
  try
    let v = VarSet.choose cand in
    let s = Num.sign_num (List.assoc [v] vars1) in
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

exception Guard_search_limit of string

let guard_search_limit_msg = "guarded numeric abduction exhausted its work limit"
let guard_projection_limit_msg = "guarded numeric abduction reached repeated projection row limits"

type guard_work_kind =
  | Guard_separator
  | Guard_validate
  | Guard_candidate
  | Guard_candidate_prep
  | Guard_other_rows

type guard_search_budget = {
  spend_work : guard_work_kind -> int -> unit;
  separator_limit : unit -> unit;
  separator_exhausted : unit -> bool;
  projection_exhausted : unit -> unit;
  trace_summary : unit -> unit;
}

let active_guard_budget = ref None

let make_guard_search_budget () =
  let limit = !guard_abduction_work in
  let used = ref 0 in
  let separator = ref 0 and separator_limits = ref 0 in
  let validate = ref 0 and candidates = ref 0 and prep = ref 0 and other = ref 0 in
  (* A required projection can reach its row limit in every replay of an
     item. Each replay has its own local counter. *)
  let stops = ref 0 and max_stops = 4 in
  (* Affine separator search is an optional proposal heuristic inside
     [negation_elim]. Once four checks exceed [separating_guard_max_rows],
     skip further separator projections for this item so repeated blowups
     do not exhaust the shared work budget. Leaving the guarded search
     running still lets forbidden-branch satisfiability checks, later
     strategies, and call-key admission checks succeed or refute the item. *)
  let max_separator_limits = 4 in
  let trace_summary () =
    Trace.guard_work ~used:!used ~limit ~separator:!separator
      ~separator_limits:!separator_limits ~validate:!validate
      ~candidates:!candidates ~prep:!prep ~other:!other ~stops:!stops in
  let bucket_of = function
    | Guard_separator -> separator
    | Guard_validate -> validate
    | Guard_candidate -> candidates
    | Guard_candidate_prep -> prep
    | Guard_other_rows -> other in
  let spend_work kind =
    let bucket = bucket_of kind in
    fun n ->
      if n > limit - !used then (
        Trace.num_limit "guarded_abduction.work" !used limit;
        raise (Guard_search_limit guard_search_limit_msg));
      used := !used + n;
      bucket := !bucket + n in
  let separator_limit () =
    incr separator_limits;
    if !separator_limits = max_separator_limits then
      Trace.num_limit "guarded_abduction.separators" !separator_limits max_separator_limits in
  let separator_exhausted () = !separator_limits >= max_separator_limits in
  let projection_exhausted () =
    incr stops;
    if !stops >= max_stops then (
      Trace.num_limit "guarded_abduction.projections" !stops max_stops;
      raise (Guard_search_limit guard_projection_limit_msg)) in
  {spend_work; separator_limit; separator_exhausted; projection_exhausted; trace_summary}

let trace_guard_search_budget budget = budget.trace_summary ()

let with_guard_search_budget budget search =
  let previous = !active_guard_budget in
  active_guard_budget := Some budget;
  Fun.protect ~finally:(fun () -> active_guard_budget := previous) search

(* One count of created rows, shared by every solve it is passed to.
   Negative [n] signals an overflowed charge and trips the limit immediately. *)
let row_charge ?(on_limit=ignore) = function
  | None -> ignore
  | Some limit ->
    let rows = ref 0 in
    fun n ->
      if n < 0 || n > limit - !rows then (on_limit !rows; raise Projection_limit);
      rows := !rows + n

let charge_guard_rows ?(kind=Guard_other_rows) rows =
  match !active_guard_budget with
  | None -> rows
  | Some budget ->
    let spend = budget.spend_work kind in
    fun n -> rows n; spend n

let search_row_kind = function
  | "abd_branches.validate" | "abd_simple.validate_incr" -> Guard_validate
  | _ -> Guard_other_rows

let traced_row_charge check =
  let limit = !search_max_rows in
  row_charge ~on_limit:(fun used -> Trace.num_limit check used limit) (Some limit)

let search_row_charge check =
  charge_guard_rows ~kind:(search_row_kind check) (traced_row_charge check)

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

let solve_aux ~use_quants ?(round_int=false) ?(strict=false) ?(charge=ignore)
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
      let kept, popped = apply_sb_to_eqs ~cmp_v ~sb:eqs' eqs in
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
              | None -> subst_w ~cmp_v sb ([m, !/1], !/0, dummy_loc) in
            let from_l = affine_map_to_list (fun lhs ->
                diff ~cmp_v (subst_w ~cmp_v sb lhs) m_w) wl in
            let from_r = affine_map_to_list (fun rhs ->
                diff ~cmp_v m_w (subst_w ~cmp_v sb rhs)) wr in
            popped := from_l @ from_r @ !popped;
            None)
          else
            let needs_pop w w' =
              displaced ~cmp_m ~check_keys:(sb_rhs_hits_eqs || w_has_nonlinear w)
                ~is_key:(sb_touches_mon eqs) m w' in
            let sub_side ~is_lhs ohs af popped =
              CombMap.fold (fun mons (cst, lc) (acc_af, acc_pop) ->
                  let w = mons, cst, lc in
                  match subst_w_opt ~cmp_v sb w with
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
  and more_ineqn = ineqs'_popped @ more_ineqn' @ more_ineqn
  and more_optis = more_optis' @ more_optis
  and more_suboptis = more_suboptis' @ more_suboptis in
  let eqn = eqn @ more_eqn in
  let optis = optis @ more_optis in
  let suboptis = suboptis @ more_suboptis in
  let ineqn0 = if more_ineqn = [] then ineqn else ineqn @ more_ineqn in
  assert (not strict || eqn = []);
  let eqn =
    if MonMap.is_empty eqs then eqn
    else List.map (subst_w ~cmp_v eqs) eqn in
  let ineqn0 =
    if MonMap.is_empty eqs then ineqn0
    else List.map (subst_w ~cmp_v eqs) ineqn0 in
  let optis1 = List.map (subst_w ~cmp_v eqs) (flat2 optis) in
  let ineqn = ineqn0 @ optis1 in
  let eqn = List.map
    (fun (vars, cst, loc) ->
      List.filter (fun (_,k)->k <>/ !/0) vars, cst, loc) eqn in
  let eqn = List.sort cmp_w eqn in
  let quant_viol_cnj = ref [] in
  let reduce_popped acc popped =
    if popped = [] || acc = [] then popped else
    let acc_sb = monmap_of_assoc acc in
    List.map (subst_w ~cmp_v acc_sb) popped in
  let rec elim acc = function
    | [] -> List.rev acc
    | ((m, k)::vars, cst, loc as w)::eqn
        when storeable && quant_viol uni_v cmp_v ~storeable bvs m vars ->
      quant_viol_cnj := Eq_w w :: !quant_viol_cnj;
      let w_sb = m, mult (!/(-1) // k) (vars, cst, loc) in
      let acc, popped = apply_one_sb ~cmp_v w_sb acc in
      let popped = reduce_popped acc popped in
      let eqn = List.map (subst_one ~cmp_v w_sb) eqn in
      let eqn = if popped = [] && Mon.degree m > 1 then eqn else List.sort cmp_w (popped @ eqn) in
      elim (w_sb::acc) eqn
    | ((m, k)::vars, cst, loc)::eqn
        when use_quants &&
             quant_viol uni_v cmp_v ~storeable:false bvs m vars ->
      fail_row "Quantifier violation (numeric equation)" ((m,k)::vars,cst,loc)
    | ((m, k)::vars, cst, loc)::eqn ->
      let w_sb = m, mult (!/(-1) // k) (vars, cst, loc) in
      let acc, popped = apply_one_sb ~cmp_v w_sb acc in
      let popped = reduce_popped acc popped in
      let eqn = List.map (subst_one ~cmp_v w_sb) eqn in
      let eqn = if popped = [] && Mon.degree m > 1 then eqn else List.sort cmp_w (popped @ eqn) in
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
    else List.map (subst_w ~cmp_v eqn) ineqn in
  let eqs, eqs_popped =
    if MonMap.is_empty eqn then eqs, []
    else apply_sb_to_eqs ~cmp_v ~sb:eqn eqs in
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
      let ineqn =
        merge_one_nonredund ~cmp_w (List.sort cmp_w more_ineqn) ineqn in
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
    let m_vars, m_cst, _ as m = subst_w ~cmp_v solved_eqs m
    and n_vars, n_cst, _ as n = subst_w ~cmp_v solved_eqs n in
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
  
  (solved_eqs, ineqs, optis, suboptis), eqn0, ineqn0, WSet.elements (wset_of_list implicits),
  !quant_viol_cnj, optis1 @ more_ineqn

type num_solution = w_subst * ineqs * optis * suboptis

let solve_get_eqn ~use_quants ?(round_int=false) ?strict ?(charge=ignore)
    ?(eqs=MonMap.empty) ?(ineqs=MonMap.empty) ?(eqs'=MonMap.empty)
    ?(optis=[]) ?(suboptis=[]) ?(eqn=[]) ?(ineqn=[]) ?(cnj=[]) ?(cnj'=[])
    ~cmp_v ~cmp_w uni_v =
  let all_implicit = ref [] in
  let all_eqn = ref [] in
  let all_ineqn = ref [] in
  let all_quant_viol_cnj = ref [] in
  let rec loop ((eqs, ineqs, optis, suboptis),
                eqn0, ineqn0, implicits, quant_viol_cnj, _) =
    if implicits=[] then (
      all_eqn := eqn0 @ !all_eqn;
      all_ineqn := ineqn0 @ !all_ineqn;
      all_quant_viol_cnj := quant_viol_cnj @ !all_quant_viol_cnj;
      (eqs, ineqs, optis, suboptis))
    else (
      all_implicit := implicits @ !all_implicit;
      all_eqn := eqn0 @ !all_eqn;
      all_ineqn := ineqn0 @ !all_ineqn;
      all_quant_viol_cnj := quant_viol_cnj @ !all_quant_viol_cnj;
      loop
        (solve_aux ~use_quants ~round_int ?strict ~charge ~eqs ~ineqs ~optis ~suboptis
           ~eqn:implicits
           ~eqs':MonMap.empty
           ~ineqn:[] ~cnj:[] ~cnj':[] ~cmp_v ~cmp_w uni_v)) in
  if eqn=[] && (MonMap.is_empty eqs' || (MonMap.is_empty eqs && MonMap.is_empty ineqs)) &&
     ineqn=[] && optis=[] &&
     suboptis=[] && cnj=[] && cnj'=[]
  then (monmap_merge eqs eqs', ineqs, [], []), [], [], [], []
  else
    let (eqs,ineqs,optis,suboptis as res) =
      loop (solve_aux ~use_quants ~round_int ?strict ~charge ~eqs ~ineqs ~eqs' ~optis ~suboptis
              ~eqn ~ineqn ~cnj ~cnj' ~cmp_v ~cmp_w uni_v) in
    res, !all_eqn, !all_ineqn, !all_implicit, !all_quant_viol_cnj

let solve ?round_int ?strict ?charge
    ?eqs ?ineqs ?eqs' ?optis ?suboptis ?eqn ?ineqn ?cnj ?cnj'
    ~cmp_v ~cmp_w uni_v =
  let res, _, _, implicits, _ =
    solve_get_eqn ~use_quants:Ignore_viol ?round_int ?strict ?charge
      ?eqs ?ineqs ?eqs' ?optis ?suboptis ?eqn ?ineqn ?cnj ?cnj'
      ~cmp_v ~cmp_w uni_v in
  res

let fvs_w (vars, _, _) =
  List.fold_left (fun acc (m, _) -> VarSet.union (Mon.vars m) acc) VarSet.empty vars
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

(* Each multi-variable equation couples its variables symmetrically; a
   single-variable binding [x = c] links no two distinct variables. Index
   groups by variable with unique ids so BFS visits each reachable group once. *)
let add_group_adj id adj g =
  let entry = id, g in
  VarSet.fold (fun v m ->
      let cur = try VarMap.find v m with Not_found -> [] in
      VarMap.add v (entry :: cur) m) g adj

let eqs_var_adj_acc (eqs : w_subst) =
  MonMap.fold (fun m rhs (next_id, adj) ->
      let vs = VarSet.union (Mon.vars m) (fvs_w rhs) in
      if VarSet.cardinal vs > 1 then
        next_id + 1, add_group_adj next_id adj vs
      else next_id, adj) eqs (0, VarMap.empty)

let eqs_var_adj eqs =
  if MonMap.is_empty eqs then VarMap.empty else snd (eqs_var_adj_acc eqs)

let w_list_var_adj ~init ~start_id ws =
  snd (List.fold_left (fun (next_id, adj) w ->
      let vs = fvs_w w in
      if VarSet.cardinal vs > 1 then
        next_id + 1, add_group_adj next_id adj vs
      else next_id, adj) (start_id, init) ws)

let step_var_adj adj v (vis, sn, wk) =
  match VarMap.find_opt v adj with
  | None -> vis, sn, wk
  | Some gs ->
    List.fold_left (fun (vis, sn, wk) (id, g) ->
        if Ints.mem id sn then vis, sn, wk
        else
          let sn = Ints.add id sn in
          let vis, wk =
            VarSet.fold (fun u (vis, wk) ->
                if VarSet.mem u vis then vis, wk
                else VarSet.add u vis, u :: wk) g (vis, wk) in
          vis, sn, wk)
      (vis, sn, wk) gs

let close_vs_with_adj adj vs =
  if VarMap.is_empty adj || VarSet.is_empty vs then vs
  else
    let rec bfs visited seen = function
      | [] -> visited
      | v :: work ->
        let visited, seen, work = step_var_adj adj v (visited, seen, work) in
        bfs visited seen work in
    bfs vs Ints.empty (VarSet.elements vs)

let close_vs_with_two_adjs adj1 adj2 vs =
  if VarSet.is_empty vs then vs
  else if VarMap.is_empty adj1 then close_vs_with_adj adj2 vs
  else if VarMap.is_empty adj2 then close_vs_with_adj adj1 vs
  else
    let rec bfs visited seen1 seen2 = function
      | [] -> visited
      | v :: work ->
        let visited, seen1, work = step_var_adj adj1 v (visited, seen1, work) in
        let visited, seen2, work = step_var_adj adj2 v (visited, seen2, work) in
        bfs visited seen1 seen2 work in
    bfs vs Ints.empty Ints.empty (VarSet.elements vs)

type t_br_state = (int ref * int) * (int * Terms.hvsubst) list *
                num_solution * num_solution
type t_validation = (VarSet.t * t_br_state) list
exception Result of w_subst * ineqs * optis * suboptis * optis * suboptis * t_validation

let debug_dep = ref 0
let no_pass_msg = "Could not solve numeric SCA (algorithm step 5b)"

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
        let forms bounds = List.map (subst_w ~cmp_v sb) (affine_to_ineqn bounds) in
        let lows = wset_of_list (forms lower) in
        try MonMap.add m (List.find (fun w -> WSet.mem w lows) (forms upper)) sb
        with Not_found -> sb) MonMap.empty bounds) in
  let zero w =
    match subst_w ~cmp_v eqs w with
    | [], cst, _ -> cst =/ !/0
    | w ->
      let w = subst_w ~cmp_v (Lazy.force implicit_eqs) w in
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
  let (eqs, ineqs, optis, suboptis as state), eqn, ineqn, implicit, viol =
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
   extrema), or [None] on [int] overflow. Used at [abd_branches] so the
   downstream quadratic [guard_implies] pass stays bounded (at most 512 cases
   under the default 8,192 limit) while keeping accepted 9-extremum fixtures
   such as [opposite_result_bands] (4,608 <= 8,192) within budget. *)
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

(* Smallest number of binary extrema whose cumulative expansion exceeds [limit]. *)
let binary_extrema_cap limit =
  let rec go n prod total =
    if prod > max_int / 2 then n + 1
    else
      let next = prod * 2 in
      if next > max_int - total || total + next > limit then n + 1
      else go (n + 1) next (total + next) in
  go 0 1 0

(* Remove structurally identical extrema (including swapped arms) while
   preserving order. Once [cap] unique extrema are collected, append the
   remaining tail unchanged so no atom is silently dropped while avoiding
   quadratic pair scanning on oversized inputs. *)
let dedup_extrema ~cmp_v ~cap pairs =
  let same (a1, b1) (a2, b2) =
    (equal_w ~cmp_v a1 a2 && equal_w ~cmp_v b1 b2) ||
    (equal_w ~cmp_v a1 b2 && equal_w ~cmp_v b1 a2) in
  let rec go count seen acc = function
    | [] -> List.rev acc
    | p :: rest when count >= cap -> List.rev_append acc (p :: rest)
    | p :: rest ->
      if List.exists (same p) seen then go count seen acc rest
      else go (count + 1) (p :: seen) (p :: acc) rest in
  go 0 [] [] pairs

let choices ~cost ~charge ~cmp_v ~intro_cho_ineq optis suboptis =
  let arms = choice_arms ~cmp_v ~intro_cho_ineq optis suboptis in
  charge_choice_arms ~cost ~charge arms;
  List.map List.concat (product arms)

let case_split check ~cmp_v ~intro_cho_ineq optis suboptis =
  try
    choices ~cost:choice_expansion_cost ~charge:(traced_row_charge check)
      ~cmp_v ~intro_cho_ineq optis suboptis
  with Projection_limit ->
    let loc = List.fold_left (fun lc ((_, _, a), (_, _, b)) ->
        loc_union lc (loc_union a b)) dummy_loc (optis @ suboptis) in
    raise (Terms.NoAnswer (Num_sort, case_split_limit_msg, None, loc))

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

let search_implies ?round_int check ~cmp_v ~cmp_w uni_v eqs ineqs optis suboptis ce ci co cs =
  implies ?round_int ~charge:(search_row_charge check) ~cmp_v ~cmp_w uni_v
    eqs ineqs optis suboptis ce ci co cs

let implies_discard ~cmp_v ~cmp_w uni_v ~bvs (eqs, ineqs, optis, suboptis)
    (c_eqn, c_ineqn, c_optis, c_suboptis) =
  let eqs' =
    if !abd_discard_param_only
    then MonMap.filter (fun m _ -> mon_all_in bvs m) eqs
    else eqs in
  let ineqs' =
    if !abd_discard_param_only
    then MonMap.filter (fun m _ -> mon_all_in bvs m) ineqs
    else ineqs in
  let c_eqn' =
    if !abd_discard_param_only
    then List.filter
        (function
          | (m, _)::_, _, _ -> mon_all_in bvs m
          | _ -> false) c_eqn
    else c_eqn in
  let c_ineqn' =
    if !abd_discard_param_only
    then List.filter
        (function
          | (m, _)::_, _, _ -> mon_all_in bvs m
          | _ -> false) c_ineqn
    else c_ineqn in
  (* TODO: also for optis, suboptis *)
  if c_eqn' = [] && c_ineqn' = [] then (
    (*[* Format.printf "NumS.implies_discard: empty@\n%!"; *]*)
    (* *)
    (*[*let res =*]*)search_implies "abd_simple.implies_discard" ~cmp_v ~cmp_w uni_v
      eqs ineqs optis suboptis
      c_eqn c_ineqn c_optis c_suboptis
      (*[* in Format.printf "NumS.implies_discard: implied? %b@\n%!" res;
    res *]*)
    (* *)
    (* false *))
  else
    (*[*let res =*]*)search_implies "abd_simple.implies_discard" ~cmp_v ~cmp_w uni_v
      eqs' ineqs' optis suboptis
      c_eqn' c_ineqn' c_optis c_suboptis 
      (*[* in Format.printf "NumS.implies_discard: implied? %b@\n%!" res;
    res *]*)

(* A streamlined portion of the [solve] algorithm dealing with
   inequalities. *)
let implies_ineq ~charge ~cmp_v ~cmp_w ineqs ineq =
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

exception Timeout

let rec taut = function
  | Eq_w (vars, cst, _) -> vars=[] && cst =/ !/0
  | Leq_w (vars, cst, _) -> vars=[] && cst <=/ !/0
  | Opti_w (w1, w2) ->
    taut (Leq_w w1) && taut (Leq_w w2) &&
    (taut (Eq_w w1) || taut (Eq_w w2))
  | Subopti_w (w1, w2) ->
    taut (Leq_w w1) || taut (Leq_w w2)

(* Equality-like atoms cannot be weakened using transitivity with an
   inequality while remaining in the same class of atoms. *)
let iseq_w_atom = function
  | Eq_w _ -> true
  | Leq_w _ -> false
  | Opti_w _ -> false
  | Subopti_w _ -> false

let split_w_atom = function
  | Eq_w w -> [w], [], [], []
  | Leq_w w -> [], [w], [], []
  | Opti_w w12 -> [], [], [w12], []
  | Subopti_w w12 -> [], [], [], [w12]

let trans_w_atom ~cmp_v tr = function
  | Eq_w w -> Eq_w (sum_w ~cmp_v tr w)
  | Leq_w w -> Leq_w (sum_w ~cmp_v tr w)
  | Opti_w (w1, w2) -> Opti_w (sum_w ~cmp_v tr w1, sum_w ~cmp_v tr w2)
  | Subopti_w (w1, w2) -> Subopti_w (sum_w ~cmp_v tr w1, sum_w ~cmp_v tr w2)

(* Introduce indexes for missing variables. E.g. inupt: [[a] <= b <=
   [c]], output [[] <= a <= [b]; [a] <= b <= [c]; [b] <= c <= []]. *)
let complete_ineqs ~cmp_v ineqs =
  let ineqn = unsolve ineqs in
  let res = Hashtbl.create (MonMap.cardinal ineqs) in
  MonMap.iter (fun m m_ineqs -> Hashtbl.add res m m_ineqs) ineqs;
  List.iter
    (fun (vars, cst, lc) ->
       List.iter
         (fun ((m, coef), vars1) ->
            let c = mult (!/(-1) // coef) (vars1, cst, lc) in
            let lhs, rhs =
              try Hashtbl.find res m
              with Not_found -> affine_empty, affine_empty in
            if coef </ !/0 then
              Hashtbl.replace res m (affine_add ~is_lhs:true c lhs, rhs)
            else
              Hashtbl.replace res m (lhs, affine_add ~is_lhs:false c rhs))
         (one_out vars))
    ineqn;
  res

let revert_uni ~cmp_v ~cmp_w ~uni_v ~bvs eqn =
  let cmp_v v1 v2 =
    let c1 = uni_v v1 && not (VarSet.mem v1 bvs)
    and c2 = uni_v v2 && not (VarSet.mem v2 bvs) in
    if c1 && c2 then cmp_v v1 v2
    else if c1 then -1
    else if c2 then 1
    else cmp_v v1 v2 in
  let cmp_w (vars1, _, _) (vars2, _, _) =
    match vars1, vars2 with
    | [], [] -> 0 | _, [] -> -1 | [], _ -> 1
    | (m1, _) :: _, (m2, _) :: _ -> cmp_mon cmp_v m1 m2 in
  let eqn = List.map (norm_w ~cmp_v) eqn in
  let rev_sb, _, _, _ =
    (* Do not use quantifiers. *)
    solve ~eqn ~cmp_v ~cmp_w uni_v in
  MonMap.filter (fun m (vars, _, _) ->
      List.exists (fun v -> uni_v v && not (VarSet.mem v bvs)) m &&
      not (List.exists (fun (m', _) ->
          List.exists (fun v' -> uni_v v' && not (VarSet.mem v' bvs)) m') vars)) rev_sb

let revert_cst ~cmp_v qcmp_v uni_v eqn =
  let c_eqn, eqn = partition_map
      (function
        | [[v], coef], cst, lc -> Left (cst // coef, (v, lc))
        | eq -> Right eq)
      eqn in
  let c_eqn =
    collect ~cmp_k:Num.compare_num c_eqn in
  let leq (v1, _) (v2, _) = not (qcmp_v v1 v2 = Left_of) || uni_v v1 in
  let c_eqn =
    concat_map
      (fun (cst, vars) ->
         let ov, olc = maximum ~leq vars in
         let o = [[ov], !/1] in
         map_some
           (fun (cv, lc) ->
              if cv=ov then None
              else
                let vs =
                  if cmp_v cv ov < 0 then [[cv], !/(-1); [ov], !/1]
                  else [[ov], !/1; [cv], !/(-1)] in
                Some (vs, !/0, lc))
           vars
         @ [(o, cst, olc)]) c_eqn in
  c_eqn @ eqn

exception Omit_trans

(* TODO: perhaps include other branches in finding which variables are
   bounded by a constant. [d_ineqn] and [d_ineqs] represent the same
   inequalities, but [d_ineqs] is normalized and completed
   wrt. transitivity. *)
(* The candidates a retry of [abd] may still check, or [None] outside
   a retry. Each premise equation multiplies the candidates by the number
   of coefficients, so the constants a retry adds to a premise can make one
   search try millions of them. *)
type retry_pool = { limit : int; mutable remaining : int }
let retry_fuel : retry_pool option ref = ref None
exception Retry_exhausted
exception Candidates_exhausted

let retry_pool_usage () =
  match !retry_fuel with
  | None -> None
  | Some { limit; remaining } -> Some (limit - remaining, limit)

let spend_retry_fuel () =
  match !retry_fuel with
  | None -> ()
  | Some { remaining; _ } when remaining <= 0 -> raise Retry_exhausted
  | Some pool -> pool.remaining <- pool.remaining - 1

let with_retry_pool ~kind ?check ?limit f =
  match !retry_fuel with
  | Some _ -> Some (f ())
  | None ->
    let limit =
      match limit with
      | Some n -> max 0 n
      | None -> max 0 (min !abd_timeout_count !abd_candidates_count) in
    let pool = { limit; remaining = limit } in
    retry_fuel := Some pool;
    let exhausted = ref false in
    Fun.protect
      ~finally:(fun () ->
          retry_fuel := None;
          Trace.num_retry ~kind ~used:(limit - pool.remaining) ~limit
            ~exhausted:!exhausted)
      (fun () ->
          try Some (f ())
          with Retry_exhausted ->
            exhausted := true;
            Option.iter (fun check -> Trace.num_limit check limit limit) check;
            None)

let with_retry_budget ?check ?limit f =
  with_retry_pool ~kind:(Option.value check ~default:"retry") ?check ?limit f

let abd_cands ~spend_first ~spend_candidate
    ~cmp_v ~qcmp_v ~cmp_w ~uni_v ~orig_ren ~b_of_v ~upward_of
    ~bvs ~nonparam_vars ~discard_ineqs
    ~eqs_acc0 ~ineqs_acc0 ~optis_acc ~suboptis_acc
    ~b_ineqs ~bh_ineqs ~d_ineqn ~d_ineqs
    (vars, cst, lc as w) =
  (*[* Format.printf
    "NumS.abd_cands: w=%a@ bvs=%a@\nnonparam_vars=%a@\n\
     d_ineqs=%a@ d_ineqn=%a@\nbh_ineqs=@ %a@\n%!"
    pr_w w pr_vars bvs pr_vars nonparam_vars
    pr_hineqs d_ineqs pr_ineqn d_ineqn
    pr_hineqs bh_ineqs; *]*)
  let cands_vs =
    concat_map
      (fun ((v, coef), vars1) ->
         (*[* Format.printf
           "NumS.abd_cands: trying v=%s@\n%!" (var_str v); *]*)
         try
           let lhs, rhs = Hashtbl.find d_ineqs v in
           (* No change of sign for c because it stays on the same side. *)
           let c = mult (!/1 // abs_num coef) (vars1, cst, lc) in
           let ohs = if coef </ !/0 then lhs else rhs in
           (*[* Format.printf "NumS.abd_cands: c=%a@\n%!"
             pr_w c; *]*)
           List.map (fun d ->
               spend_first ();
               let from_d =
                 if !concl_abd_penalty > 0 then
                   (* TODO: this can be optimized: e.g. compute the
                      d_ineqn abductions directly. *)
                   let v_w = [v, !/1], !/0, dummy_loc in
                   let d_w =
                     if coef </ !/0 then diff ~cmp_v d v_w
                     else  diff ~cmp_v v_w d in
                   List.exists (equal_w ~cmp_v d_w) d_ineqn
                 else true (* here we don't care *) in
               (* Change of sign for d only when it moves to right side. *)
               let res =
                 if coef </ !/0
                 then Some from_d, norm_by_gcd (diff ~cmp_v c d)
                 else Some from_d, norm_by_gcd (sum_w ~cmp_v c d) in
               (*[* Format.printf
                 "NumS.abd_cands: from_d=%b@ res=%a@\n%!"
                 from_d pr_w (snd res); *]*)
               res)
             (affine_to_ineqn ohs)
         with Not_found -> [])
      (one_out vars) in
  let cands_cst =
    if cst =/ !/0 then []
    else map_some
        (fun (vars2, cst2, lc2) ->
           let s = sign_num cst in
           if sign_num cst2 <> s then None
           else (
             spend_first ();
             let c = mult (!/(-1) // cst) (vars, !/0, lc) in
             let d = mult (!/(-1) // cst2) (vars2, !/0, lc2) in
             (*[* Format.printf
               "NumS.abd_cands: trying s=%d@ c=%a;@ d=%a;@ res=%a@\n%!"
               s pr_w c pr_w d pr_w (if s > 0 then diff ~cmp_v d c
                                     else diff ~cmp_v c d); *]*)
             if s > 0
             then Some (Some true, norm_by_gcd (diff ~cmp_v d c))
             else Some (Some true, norm_by_gcd (diff ~cmp_v c d))))
        d_ineqn in
  let cands = List.filter
      (no_scope_viol ~cmp_v:qcmp_v ~upward_of ~bvs % snd)
      (* Remember whether [w] is the source (None) or an abduced inequality. *)
      ((None, w) :: cands_cst @ cands_vs) in
  (*[* Format.printf "abd_cands: filtered@ %a@\n%!" pr_ineqn
    (List.map snd cands); *]*)
  let less (x_ineqs, (_, x)) (y_ineqs, (_, y)) =
    spend_first ();
    let implies ineqs w =
      implies_ineq ~charge:(search_row_charge "abd_simple.rank") ~cmp_v ~cmp_w ineqs w in
    (*[* let res = *]*)
    implies y_ineqs x && not (implies x_ineqs y)
    (*[* in Format.printf "less: x=%a@ y=%a@ res=%b@\n%!"
      pr_w x pr_w y res;
      res *]*) in
  let minimal_cands =
    if !more_general
    then
      let cands = List.map
          (fun (_, w as sw) ->
             spend_candidate ();
             let (_, ineqs, _, _), _, _, _, _ =
               solve_get_eqn ~use_quants:Ignore_viol
                 ~charge:(search_row_charge "abd_simple.score")
                 ~ineqs:b_ineqs ~ineqn:[w] ~cmp_v ~cmp_w uni_v in
             ineqs, sw) cands in
      List.map snd (minimal ~less cands)
    else [] in
  let prem_vars = vars_of_map fvs_w d_ineqn in
  let down_v, skip_uplevel =
    match vars with
    | [[v], _; [v2], _] -> Some v, upward_of v2 v &&
                          (not !only_off_by_1 || cst =/ !/1)
    | (m, _)::_ -> Some (mon_min_var cmp_v m), false
    | _ -> assert false in
  (*[* if !more_general
    then Format.printf "abd_cands: minimal@ %a@\n%!"
      pr_ineqn (List.map snd minimal_cands); *]*)
  (* Promote candidates introducing constraints on unconstrained
     variables. Otherwise, penalize for size. *)
  let w_value is_orig orig_w (vars, cst, lc as w) =
    let cst_value =
      if cst =/ !/0 then 0
      else ~- !affine_penalty -
             (if abs_num cst </ !/ !affine_threshold then 0
              else !affine_thresh_penalty) in
    let discard_value =
      if WSet.mem w discard_ineqs then ~- !discard_penalty else 0 in
    let minimal =
      (* FIXME: not sure if physical comparison works. *)
      if List.exists (fun (_, w') -> w' == orig_w) minimal_cands
      then
        if !more_general && equal_w ~cmp_v orig_w w
        then !general_reward else 0
      else 0 in
    let locality =
      (* Do not reward locality multiple times. *)
      if not is_orig then 0
      else
        match vars with
        | [] -> 0
        | (m, _)::tl ->
          let v = mon_min_var cmp_v m in
          let tl_vs = concat_map (fun (m2, k2) -> List.map (fun v2 -> v2, k2) m2) tl in
          if List.for_all (fun (v2, _) -> qcmp_v v v2 = Same_params) tl_vs
             && List.for_all (fun v2 -> qcmp_v v v2 = Same_params) m
          then !reward_locality
          else
            let v_orig =
              try Hashtbl.find orig_ren v with Not_found -> v in
            (if List.exists
                (fun (v2, _) ->
                   upward_of v2 v && List.exists
                     (fun (v3, _) -> upward_of v3 v2) tl_vs) tl_vs
             then ~- !multi_levels_penalty
             else 0) +
              (if List.exists
                  (* Here we use the "original" of v *)
                  (fun (v2, _) ->
                     not (upward_of v2 v_orig) &&
                     qcmp_v v2 v_orig <> Same_params) tl_vs
               then ~- !escaping_var_penalty
               else 0) +
              !locality_vars_penalty *
                List.fold_left
                  (fun acc (v2, _) ->
                     if qcmp_v v v2 <> Same_params then acc - 1
                     else acc)
                  1 tl_vs +
              !upper_bound_outer_penalty *
                List.fold_left
                  (fun acc (v2, k2) ->
                     if upward_of v2 v_orig && k2 >/ !/0 then acc - 1
                     else acc)
                  0 tl_vs +
              !nonparam_vars_penalty *
                List.fold_left
                  (fun acc (v2, _) ->
                     if VarSet.mem v2 nonparam_vars then acc - 1
                     else acc)
                  (* We exclude the head variable from contributing. *)
                  0 tl_vs in
    let bound =
      match vars with
      | [v, k] ->
        (* A single variable bounded by a constant -- deprioritize
           if the variable is already bounded. *)
        let bounded =
          try
            let lhs, rhs = Hashtbl.find bh_ineqs v in
            k >/ !/0 && CombMap.exists (fun vars _ -> vars=[]) lhs ||
            k </ !/0 && CombMap.exists (fun vars _ -> vars=[]) rhs
          with Not_found -> false in
        if bounded then ~- !discourage_already_bounded
        else !encourage_not_yet_bounded
      | (v, k)::vars1 ->
        (* Check whether the inequality is an implicit equality. *)
        let w' = vars1, cst, lc in
        let bounded =
          try
            let lhs, rhs = Hashtbl.find bh_ineqs v in
            k >/ !/0 &&
            affine_exists (equal_w ~cmp_v w') lhs ||
            k </ !/0 &&
            affine_exists (equal_w ~cmp_v w') rhs
          with Not_found -> false in
        if bounded then ~- !discourage_equations_1 else 0
      | _ -> 0 in
    let upper_bound =
      if List.for_all (fun (_, k) -> k >/ !/0) vars
      then ~- !discourage_upper_bound else 0 in
    let complexity = w_complexity1 bvs vars in
    let constraining =
      List.fold_left
        (fun acc (m, k) ->
           try
             let lhs, rhs = Hashtbl.find bh_ineqs m in
             if List.exists (fun v -> VarSet.mem v bvs) m &&
                (k >/ !/0 && CombMap.is_empty rhs ||
                 k </ !/0 && CombMap.is_empty lhs)
             then acc + !reward_constrn
             else acc
           with Not_found -> acc)
        0 vars in
    (*[* Format.printf
      "w_value:@ is_orig=%b@ orig=%a@ w=%a;@ cst_val=%i@ \
       discard_val=%i@ locality=%i@ \
       bound=%i@ upper_bound=%i@ complexity=%i@ constraining=%i@ \
       minimal=%i@\n%!"
      is_orig pr_w orig_w pr_w w cst_value
      discard_value locality bound upper_bound
      complexity constraining minimal; *]*)
    cst_value + discard_value + locality + bound + upper_bound +
      complexity + constraining + minimal in
  let cands =
    map_some
      (fun (prem_abduced, (vars, cst, _ as w)) ->
         spend_first ();
         try
           (* This should be filtered out by verification! But
              anyway, checking here is faster. *)
           if (* contradicting premise *)
             List.exists
               (fun d_w -> contr_w false (sum_w ~cmp_v w d_w)) d_ineqn
           then raise Omit_trans;
           (* [new_eqn, new_ineqn] are used to determine the variables
              contributed to the answer and evaluate the candidate. *)
           let _, new_eqn, new_ineqn, _, new_viol as acc =
             solve_scoped ~use_quants:(Store_viol bvs)
               ~charge:(search_row_charge "abd_simple.score")
               ~eqs:eqs_acc0 ~ineqs:ineqs_acc0
               ~optis:optis_acc ~suboptis:suboptis_acc
               ~ineqn:[w] ~cmp_v ~cmp_w uni_v in
           let score_ineqn =
             concat_map
               (function
                 | Leq_w w -> if List.memq w new_ineqn then [] else [w]
                 | Eq_w w -> [w; mult !/(-1) w]
                 | Opti_w (w1, w2) | Subopti_w (w1, w2)-> [w1; w2])
               new_viol @
               new_eqn @ List.map (mult !/(-1)) new_eqn @
               new_ineqn in
           (* The last one above is equal to [w], list reversed below. *)
           let score_ineqn = List.fold_left
               (fun acc w ->
                  if taut_w false w || List.exists (equal_w ~cmp_v w) acc
                  then acc else w::acc)
               [] score_ineqn in
           let scores =
             match score_ineqn with
             | hd::tl ->
               w_value true w hd :: List.map (w_value false w) tl
             | [] -> assert false in
           let i2f = float_of_int and f2i = int_of_float in
           let special_bonus () =
             if prem_abduced = None &&
                (not !only_off_by_1 || cst =/ !/1) &&
                List.tl score_ineqn = [] then
               let nonlocal_pair =
                 match vars with
                 | ([v], _)::([v2], _)::[] -> upward_of v2 v
                 | _ -> false in
               if nonlocal_pair then !special_source_bonus else 0
             else 0 in
           let implied_ineqn_correction =
             !implied_ineqn_compensation *
               (List.length score_ineqn - 1) in
           let uplevel_score =
             if !prefer_bound_to_outer && skip_uplevel
             then match down_v, vars with
               | Some down_v, [[v], _; _] ->
                 if upward_of v down_v then ~- !uplevel_penalty else 0
               | _, [] -> ~- !uplevel_penalty
               (* Three variables or more: interestingness bonus. *)
               | _ -> 0
             else 0 in
           let implied_by_prem_score =
             if List.exists
                 (fun d_w -> taut_w false (diff ~cmp_v w d_w)) d_ineqn
             then ~- !implied_by_prem_penalty else 0 in
           let implicit_eq_score =
             if List.exists
                 (fun d_w -> taut_w true (sum_w ~cmp_v w d_w)) d_ineqn
             then ~- !implicit_eq_penalty else 0 in
           let concl_abd_score =
             if prem_abduced = Some false then ~- !concl_abd_penalty
             else 0 in
           let no_prem_vars_score =
             if !no_prem_penalty_derived_only && prem_abduced = None
             then 0
             else if
               List.exists (fun (m, _) -> List.exists (fun v -> VarSet.mem v prem_vars) m) vars
             then 0 else ~- !no_prem_var_penalty in
           let bound_vs_local =
             if !prefer_bound_to_local then special_bonus () else 0 in
           let score =
             concl_abd_score + bound_vs_local +
               uplevel_score + implied_by_prem_score +
               implicit_eq_score + no_prem_vars_score +
               (if prem_abduced = None then !abduct_source_bonus else 0) +
               (if new_eqn = [] then 0 else ~- !discourage_equations_2) +
               (if !abd_scoring = `Sum then List.fold_left (+) 0 scores
                else if !abd_scoring = `Min then maximum ~leq:(>=) scores
                else if !abd_scoring = `Max then maximum ~leq:(<=) scores
                else if !abd_scoring = `Avg then
                  f2i (i2f (List.fold_left (+) 0 scores) /.
                         i2f (List.length new_ineqn))
                else assert false)
             + implied_ineqn_correction in
           (*[* Format.printf
             "abd_cands:@ w=%a@ source=%b prem_abduced=%b@ new_eqn=%a@ \
              new_ineqn=%a@\nconcl_abd_score=%i@ \
              no_prem_vars_score=%i@ \
              implied correction=%i@ uplevel score=%i@ \
              bound vs local=%d@ implied ineq penalty=%d@ \
              implicit eq penalty=%d@\n\
              total score=%i@\n%!"
             pr_w w (prem_abduced = None) (prem_abduced = Some true)
             pr_eqn new_eqn pr_ineqn new_ineqn concl_abd_score
             no_prem_vars_score
             implied_ineqn_correction uplevel_score
             bound_vs_local implied_by_prem_score implicit_eq_score
             score; *]*)
           Some (score, (prem_abduced = None, acc, w))
         with
         | Terms.Contradiction _ (*[* as e *]*)->
           (*[* Format.printf
             "abd_cands: skipping@ w=%a@\nreason=@ %a@\n%!"
             pr_w w Terms.pr_exception e; *]*)
           None
         | Omit_trans ->
           (*[* Format.printf
             "abd_cands:@ w=%a contradicts premise@\n%!"
             pr_w w; *]*)
           None)
      cands in
  (* TODO: optimize, do not score if there is a tautology *)
  try [snd (List.find (fun (_, (_, _, w)) -> taut_w false w) cands)]
  with Not_found ->
    List.map snd
      (List.sort (fun (x, _) (y, _) -> compare y x) cands)

let rename_w ~cmp_v sb (vars, cst, lc) =
  norm_w ~cmp_v (List.map (fun (m, k) -> Mon.hvsubst sb m, k) vars, cst, lc)

let rename_w_atom ~cmp_v sb = function
  | Eq_w w -> Eq_w (rename_w ~cmp_v sb w)
  | Leq_w w -> Leq_w (rename_w ~cmp_v sb w)
  | Opti_w (w1, w2) -> Opti_w (rename_w ~cmp_v sb w1, rename_w ~cmp_v sb w2)
  | Subopti_w (w1, w2) -> Subopti_w (rename_w ~cmp_v sb w1, rename_w ~cmp_v sb w2)

let local_split ~cmp_v ~bvs ~xbvs eqn ineqn optis suboptis =
  let leq x y =
    let c = cmp_v x y in
    if c = Same_quant then VarSet.mem x bvs else c <> Right_of in
  let pick_var vs =
    let res =
      maximum ~leq (VarSet.elements vs) in
    (*[* Format.printf "pick_var: vs=%a; res=%s@\n%!" pr_vars vs
      (var_str res); *]*)
    res in
  let eqn = List.map
      (fun w -> pick_var (fvs_w w), w) eqn
  and ineqn = List.map
      (fun w -> pick_var (fvs_w w), w) ineqn
  and optis = List.map
      (fun o -> pick_var (fvs_2w o), o) optis
  and suboptis = List.map
      (fun o -> pick_var (fvs_2w o), o) suboptis in
  let split xvs = map_some
      (fun (v, a) -> if VarSet.mem v xvs then Some a else None) in
  List.map
    (fun (x, xvs) ->
       let x_eqn = split xvs eqn in
       let x_ineqn = split xvs ineqn in
       (*[* Format.printf
         "local_split: x=%d; xvs=%a@\nx_eqn=%a@\nx_ineqn=%a@\n%!"
       x pr_vars xvs pr_eqn x_eqn pr_ineqn x_ineqn; *]*)
       x, (x_eqn, x_ineqn, split xvs optis, split xvs suboptis))
    xbvs

let subst_chi ~cmp_v chi_sb pos_chi =
  List.fold_left
    (fun (acc_eqn, acc_ineqn, acc_optis, acc_suboptis)
      (i, renaming) ->
      let (eqn, ineqn, optis, suboptis) =
        try List.assoc i chi_sb
        with Not_found -> [], [], [], [] in
      let eqn = List.map (rename_w ~cmp_v renaming) eqn
      and ineqn = List.map (rename_w ~cmp_v renaming) ineqn
      and optis = List.map
          (fun (w1, w2) -> rename_w ~cmp_v renaming w1, rename_w ~cmp_v renaming w2)
          optis
      and suboptis = List.map
          (fun (w1, w2) -> rename_w ~cmp_v renaming w1, rename_w ~cmp_v renaming w2)
          suboptis in
      eqn @ acc_eqn, ineqn @ acc_ineqn,
      optis @ acc_optis, suboptis @ acc_suboptis)
    ([], [], [], []) pos_chi

let subst_chi_incr ~cmp_v ~bvs ~xbvs pos_chi a =
  let leq x y =
    cmp_v x y >= 0 in
  let v = maximum ~leq (VarSet.elements (fvs_w_atom a)) in
  List.fold_left
    (fun acc (i, renaming) ->
       if List.exists (fun (j, xvs) -> i=j && VarSet.mem v xvs) xbvs
       then rename_w_atom ~cmp_v renaming a::acc
       else acc)
    [] pos_chi

let validate_incr ~cmp_v ~cmp_w uni_v ~bvs ~xbvs validation a =
  let added_vs = fvs_w_atom a in
  (*[* Format.printf
    "NumS.abd-validate-incr:@ a=%a@\n%!" pr_w_atom a; *]*)
  (* TODO: introduce use-site substitutions *)
  try
    let validation =
      List.map
        (* We do not use [br_vs], to keep all branches updated with
           the whole partial answer. *)
        (fun (br_vs, ((brs_r, brs_n),
                      chi_pos, (d_eqs, d_ineqs, d_optis, d_suboptis),
                      (dc_eqs, dc_ineqs, dc_optis, dc_suboptis)) as br) ->
          let prem_state =
            (*[* Format.printf
              "NumS.abd-validate-incr: brs_r=%d; brs_n=%d\
               @\nv-d_eqs=%a@\nv-d_ineqs=%a\
               @\nv-d_optis=%a@\nv-d_suboptis=%a@\n%!" !brs_r brs_n
              pr_w_subst d_eqs pr_ineqs d_ineqs
              pr_optis d_optis pr_suboptis d_suboptis; *]*)
            try
              Right (solve ~charge:(search_row_charge "abd_simple.validate_incr")
                       ~eqs:d_eqs ~ineqs:d_ineqs
                       ~optis:d_optis ~suboptis:d_suboptis
                       ~cnj':[a]
                       ~cmp_v ~cmp_w uni_v)
            with Terms.Contradiction _ as e -> Left e in
          match prem_state with
          | Right (d_eqs, d_ineqs, d_optis, d_suboptis) ->
            (*[* Format.printf
              "v-d_eqs'=%a@\nv-d_ineqs'=%a@\n\
               v-d_optis'=%a@\nv-d_suboptis'=%a@\n%!"
              pr_w_subst d_eqs pr_ineqs d_ineqs pr_optis d_optis
              pr_suboptis d_suboptis; *]*)
            let u = subst_chi_incr ~cmp_v ~bvs ~xbvs chi_pos a in
            (*[* Format.printf
              "v-dc_eqs=%a@\nv-dc_ineqs=%a@\n\
               v-dc_optis=%a@\nv-dc_suboptis=%a@\n%!"
              pr_w_subst dc_eqs pr_ineqs dc_ineqs pr_optis dc_optis
              pr_suboptis dc_suboptis; *]*)
            (*[* Format.printf
              "NumS.abd-validate-incr: trying u=%a@\n%!"
              pr_w_formula u; *]*)
            let dc_eqs, dc_ineqs, dc_optis, dc_suboptis =
              solve ~charge:(search_row_charge "abd_simple.validate_incr")
                ~eqs:dc_eqs ~ineqs:dc_ineqs
                ~optis:dc_optis ~suboptis:dc_suboptis
                ~cnj':(a::u)
                ~cmp_v ~cmp_w uni_v in
            (*[* Format.printf
              "v-dc_eqs'=%a@\nv-dc_ineqs'=%a@\n\
               v-dc_optis'=%a@\nv-dc_suboptis'=%a@\n%!"
              pr_w_subst dc_eqs pr_ineqs dc_ineqs pr_optis dc_optis
              pr_suboptis dc_suboptis; *]*)
            (VarSet.union added_vs br_vs,
             ((brs_r, brs_n),
              chi_pos, (d_eqs, d_ineqs, d_optis, d_suboptis),
              (dc_eqs, dc_ineqs, dc_optis, dc_suboptis)))
          | Left e ->
            (*[* Format.printf
              "NumS.abd-validate-incr: dead premise, brs_r=%d nodead=%b@\n%!"
              !brs_r !nodeadcode; *]*)
            if !nodeadcode then (
              decr brs_r;
              if !brs_r <= 0 then (deadcode_flag := true; raise e)
              else br)
            else br)
        validation in
    (*[* Format.printf "NumS.abd-validate-incr: passed@\n%!"; *]*)
    List.iter (fun (_, ((brs_r, brs_n), _, _, _)) -> brs_r := brs_n)
      validation;
    validation
  with e ->
    List.iter (fun (_, ((brs_r, brs_n), _, _, _)) -> brs_r := brs_n)
      validation;
    raise e

(* Keep existing choices for a successful item. Only a failed item that
   encountered a numeric opportunity replays its search with affine fits.
   Only {!Proposer.with_fits} writes these references. *)
type search_mode = Ordinary | Observe of bool ref | Recover
type fits = {
  affine : search_mode;
  joint : search_mode;
  guard : search_mode;
}
let ordinary_fits = { affine = Ordinary; joint = Ordinary; guard = Ordinary }
let affine_search = ref Ordinary
let joint_search = ref Ordinary
let guard_choice = ref Ordinary

let use_fit mode = match !mode with
  | Ordinary -> false
  | Observe seen -> seen := true; false
  | Recover -> true

let use_affine_fit () = use_fit affine_search

(* A branch substitution sends each candidate affine equation to its
   residual. Row reduction on the residuals, carrying the original rows,
   returns a basis of the combinations that vanish on this branch. *)
let intersect_equations ~cmp_v rows eqs =
  let rec kernel = function
    | [] -> []
    | (row, image)::rest when zero_p image -> row :: kernel rest
    | (row, (vars, cst, _ as image))::rest ->
      let coefficient, pivot = match vars with
        | (v,k)::_ ->
          (fun (vs, _, _) -> try List.assoc v vs with Not_found -> !/0), k
        | [] -> (fun (_, c, _) -> c), cst in
      let eliminate (other, residual as pair) =
        let k = coefficient residual in
        if k =/ !/0 then pair else
          let ratio = k // pivot in
          diff ~cmp_v other (mult ratio row), diff ~cmp_v residual (mult ratio image) in
      kernel (List.map eliminate rest) in
  kernel (List.map (fun row -> row, subst_w ~cmp_v eqs row) rows)

(* The goal is g = 0 and this premise fixes v = x. Each equation
   g + k(v-x) = 0 still proves the goal under the premise. A sibling
   row fixing v = x' and g = y determines k when x' differs from x. *)
let sample_rotations ~spend_first ~cmp_v samples premises goals =
  let fit sample rotations goal =
    spend_first ();
    match subst_w ~cmp_v sample goal with
    | [], y, _ when y <>/ !/0 ->
      MonMap.fold (fun m binding acc ->
          spend_first ();
          try match binding, MonMap.find m sample with
            | ([], x, loc), ([], x', _) when x <>/ x' ->
              let k = y // (x -/ x') in
              WSet.add ([m, k], minus_num (k */ x), loc) acc
            | _ -> acc
          with Not_found -> acc) premises rotations
    | _ -> rotations in
  List.fold_left (fun rotations sample ->
      List.fold_left (fit sample) rotations goals) WSet.empty samples

let order_rows order (vars1,_,_) (vars2,_,_) =
    match vars1, vars2 with
    | [], [] -> 0
    | _, [] -> -1
    | [], _ -> 1
    | (m1,_)::_, (m2,_)::_ -> cmp_mon order m1 m2

let project_rows ~cmp_v ~rank ~eqn ~ineqn =
  let order x y =
    let k = compare (rank x) (rank y) in if k = 0 then cmp_v x y else k in
  let reorder = List.map (norm_w ~cmp_v:order) in
  let _, bounds, _, _ =
    solve ~charge:(search_row_charge "abd_simple.solve")
      ~eqn:(reorder eqn) ~ineqn:(reorder ineqn)
      ~cmp_v:order ~cmp_w:(order_rows order) (fun _ -> false) in
  bounds

(* Lower a fresh margin below the left side of the required inequality.
   Eliminating private coordinates first gives public upper bounds on the
   margin, hence also on the goal (the margin can equal the goal). *)
let projected_goal_bounds ~cmp_v ~hidden ~eqn ~ineqn ((_,_,loc) as goal) =
  let margin = Terms.fresh_num_var () in
  let rank v = if v = margin then 1 else if hidden v then 0 else 2 in
  let below = diff ~cmp_v ([[margin],!/1],!/0,loc) goal in
  let bounds = project_rows ~cmp_v ~rank ~eqn ~ineqn:(below::ineqn) in
  try let _, upper = MonMap.find [margin] bounds in
    List.map (norm_w ~cmp_v) (affine_to_ineqn upper)
  with Not_found -> []

(* Eliminate [elim] variables from the strict negation [g1 > 0 /\ g2 > 0]
   under [eqn] and [ineqn] using a fresh slack [d > 0] entered as
   [d - g1 <= 0] and [d - g2 <= 0]. Every derived inequality [r + c*d <= 0]
   with [c > 0] and no [elim] variable yields a sufficient condition
   [-r <= 0] for [g1 <= 0 \/ g2 <= 0]. *)
let projected_subopti_bounds ~spend_first ~cmp_v ~elim ~eqn ~ineqn (g1, g2) =
  let d = Terms.fresh_num_var () in
  let rank v = if v = d then 2 else if elim v then 0 else 1 in
  let strict (_, _, lc as g) = diff ~cmp_v ([[d], !/1], !/0, lc) g in
  match project_rows ~cmp_v ~rank ~eqn ~ineqn:(strict g1 :: strict g2 :: ineqn) with
  | exception Terms.Contradiction _ -> `Taut
  | bounds ->
    let has_elim vs =
      List.exists (fun (m, _) -> List.exists (fun v -> v <> d && elim v) m) vs in
    let unit_head = function
      | ((_, k) :: _, _, _) as w when abs_num k <>/ !/1 ->
        mult (!/1 // abs_num k) w
      | w -> w in
    (* Index negated rows by normalized linear coefficients via [affine_add ~is_lhs:false],
       keeping the smallest constant (weakest disjunct) in each parallel group in O(n log n). *)
    let rec collect acc = function
      | [] -> Some (affine_to_ineqn acc)
      | (vs, cst, lc) :: rest ->
        spend_first ();
        if has_elim vs then collect acc rest
        else
          match List.assoc_opt [d] vs with
          | Some slope when slope >/ !/0 ->
            let vs' = List.remove_assoc [d] vs in
            if vs' = [] then
              if cst >=/ !/0 then None
              else collect acc rest
            else
              let neg = unit_head (norm_w ~cmp_v (mult !/(-1) (vs', cst, lc))) in
              collect (affine_add ~is_lhs:false neg acc) rest
          | _ -> collect acc rest in
    match collect affine_empty (unsolve bounds) with
    | None -> `Taut
    | Some rows -> `Bounds rows

(* When a [Subopti_w] goal still mentions a rigid universal outside [bvs] with
   no existential in the goal to its right, eliminate those rigid universals
   (and branch-local existentials introduced after them) under the branch
   premise. Try witness-only bounds before pairing with or trying [bvs] bounds.
   Returns [true] when the premise already implies the goal. *)
let try_projected_subopti ~spend_first ~cmp_v ~qcmp_v ~uni_v ~bvs
    ~eqs_acc0 ~d_eqn' ~d_ineqn' ~try_trans_a pair =
  let hidden v = uni_v v && not (VarSet.mem v bvs) in
  let goal_vs = fvs_2w pair in
  let goal_ex = VarSet.filter (fun v -> not (uni_v v)) goal_vs in
  let unguarded_hidden v =
    hidden v && not (VarSet.exists (fun e -> qcmp_v v e = Left_of) goal_ex) in
  let bad_vs = VarSet.filter unguarded_hidden goal_vs in
  if VarSet.is_empty bad_vs then false
  else
    let elim v =
      unguarded_hidden v
      || (not (VarSet.mem v bvs) && not (VarSet.mem v goal_ex) &&
          VarSet.exists (fun u -> qcmp_v u v = Left_of) bad_vs) in
    let p_eqn = List.map (subst_w ~cmp_v eqs_acc0) d_eqn'
    and p_ineqn = List.map (subst_w ~cmp_v eqs_acc0) d_ineqn' in
    match projected_subopti_bounds ~spend_first ~cmp_v ~elim
            ~eqn:p_eqn ~ineqn:p_ineqn pair with
    | `Taut -> true
    | `Bounds rows ->
      let touches_bvs w =
        VarSet.exists (fun v -> VarSet.mem v bvs) (fvs_w w) in
      let witness_rows, param_rows =
        List.partition (fun w -> not (touches_bvs w)) rows in
      let rec try_pairs = function
        | [] -> ()
        | r1 :: rest ->
          List.iter (fun r2 ->
              spend_first ();
              try_trans_a (Subopti_w (r1, r2))) rest;
          try_pairs rest in
      try_pairs witness_rows;
      List.iter (fun r -> try_trans_a (Leq_w r)) witness_rows;
      List.iter (fun r1 ->
          List.iter (fun r2 ->
              spend_first ();
              try_trans_a (Subopti_w (r1, r2))) param_rows)
        witness_rows;
      try_pairs param_rows;
      List.iter (fun r -> try_trans_a (Leq_w r)) param_rows;
      false

(* Extend a goal by any combination of equations true in the current
   premise. Keep the goal last: elimination only subtracts an earlier
   row from a later one, so its coefficient stays one if it survives. *)
let joint_sample_rotations ~spend_first ~cmp_v samples premises goals =
  let directions = List.map (norm_w ~cmp_v) (unsubst premises) in
  let fit acc goal =
    let known = List.filter (fun sb ->
        spend_first ();
        let vars,_,_ = subst_w ~cmp_v sb goal in
        vars = []) samples in
    if List.length known < 2 || zero_p (subst_w ~cmp_v premises goal) then acc else
    let rows = List.fold_left (intersect_equations ~cmp_v) (directions @ [goal]) known in
    List.fold_left (fun acc row ->
        spend_first ();
        let vars,_,_ as correction = diff ~cmp_v row goal in
        if vars <> [] && List.length vars < !abd_prune_at &&
           zero_p (subst_w ~cmp_v premises correction)
        then WSet.add correction acc else acc) acc rows in
  List.fold_left fit WSet.empty goals

(* We currently do not measure satisfiability of negative constraints. *)
(* TODO: guess equalities between parameters. *)
let abd_simple ~deadcode_unsat ~round_int ~samples ~shared_br_vars ~qcmp_v ~cmp_w
    ~orig_ren ~b_of_v ~upward_of cmp_v uni_v
    ~bvs ~xbvs ~nonparam_vars ~branch_source_extrema
    ~discard ~validation ~validate
    ~neg_validate:_
    skip
    ((eqs_i, ineqs_i, optis_i, suboptis_i), src_optis_i, src_suboptis_i, done_ids)
    ((br_id, (prem_suboptis, (d_eqn, d_ineqn), (c_eqn, c_ineqn, c_optis, c_suboptis))) as br_init) =
  let saved_deadcode = !deadcode_flag in
  deadcode_flag := false;
  let skip = ref skip in
  let counter = ref 0 in
  let limit = !abd_candidates_count in
  let candidates = ref 0 in
  (* A first search spends budget before scoring or pruning candidates.
     A retry shares its existing pool for candidate checks while keeping
     preparation capped by [abd_candidates_count]. *)
  let spend_prep () =
    if !candidates >= limit then raise Candidates_exhausted;
    incr candidates in
  let spend_first, spend_candidate =
    match !retry_fuel with
    | Some _ -> spend_prep, spend_retry_fuel
    | None -> spend_prep, spend_prep in
  let charge_guard kind spend = match !active_guard_budget with
    | None -> spend
    | Some budget ->
      let spend_work = budget.spend_work kind in
      fun () -> spend (); spend_work 1 in
  let spend_first = charge_guard Guard_candidate_prep spend_first
  and spend_candidate = charge_guard Guard_candidate spend_candidate in
  (* 1 *)
  let d_eqn' = List.map (subst_w ~cmp_v eqs_i) d_eqn
  and c_eqn' = List.map (subst_w ~cmp_v eqs_i) c_eqn in
  let d_ineqn' = List.map (subst_w ~cmp_v eqs_i) d_ineqn
  and c_ineqn' = List.map (subst_w ~cmp_v eqs_i) c_ineqn
  and c_optis' = List.map (subst_2w ~cmp_v eqs_i) c_optis
  and c_suboptis' = List.map (subst_2w ~cmp_v eqs_i) c_suboptis in
  try
    (* Extract more equations implied by premise and earlier answer. *)
    (* A contradiction in premise here means the answer so far
       conflicts with a live-code branch, should be discarded. *)
    let (d_eqs0, d_ineqs0, _, _), _, _, d_implicits, _ =
      (* TODO: could we speed up abduction by using Store_viol? *)
      solve_get_eqn ~use_quants:Ignore_viol
        ~charge:(search_row_charge "abd_simple.solve") ~eqs:eqs_i ~eqs':MonMap.empty
        ~ineqs:ineqs_i ~eqn:d_eqn' ~ineqn:d_ineqn'
        ~optis:[] ~suboptis:[] ~cnj:[] ~cmp_v ~cmp_w uni_v in
    (*[* Format.printf
      "NumS.abd_simple:@ d_ineqn'=@ %a@\nd_ineqs0=@ %a@\nd_implicits=@ %a@\n%!"
      pr_ineqn d_ineqn' pr_ineqs d_ineqs0 pr_eqn d_implicits;
    *]*)
    let d_ineqs = complete_ineqs ~cmp_v d_ineqs0 in
    let base_premise =
      d_eqs0, d_ineqs0, d_ineqs, d_implicits, d_ineqn, d_ineqn' in
    let run_premise (d_eqs0, d_ineqs0, d_ineqs, d_implicits, d_ineqn, d_ineqn') =
      (* A weak extremum bound or a bound substituted by [eqs_i] can be a
         constant tautology; drop it before candidate generation so [cands_cst]
         does not use it to tighten unrelated affine goals. *)
      let d_ineqn' = List.filter (not % taut_w false) d_ineqn' in
      let d_eqn' = d_implicits @ d_eqn' in
    (* 1a *)
    let zero = [], !/0, dummy_loc in
    let rev_sb = revert_uni ~cmp_v ~cmp_w ~uni_v ~bvs d_eqn' in
    (*[* Format.printf "NumS.abd_simple: rev_sb=@ %a@\n%!"
      pr_w_subst rev_sb; *]*)
    let c_eqn0 = List.map
        (subst_if_qv ~uni_v ~bvs ~cmp_v rev_sb) c_eqn'
    and c_ineqn0 = List.map
        (* FIXME: unnecessary? We do elimination later, before solving. *)
        (subst_if_qv ~uni_v ~bvs ~cmp_v rev_sb) c_ineqn'
    and c_optis0 = List.map
        (subst_if_qv_2w ~uni_v ~bvs ~cmp_v rev_sb) c_optis'
    and c_suboptis0 = List.map
        (subst_if_qv_2w ~uni_v ~bvs ~cmp_v rev_sb) c_suboptis' in
    (*[* Format.printf
      "NumS.abd_simple:@ c_eqn0=@ %a@\nc_ineqn0=@ %a@\n%!"
      pr_eqn c_eqn0 pr_ineqn c_ineqn0;
    *]*)
    (* Test if there is a fully maximal answer at all. *)
    let b_eqs, b_ineqs, b_optis, b_suboptis =
      solve ~charge:(search_row_charge "abd_simple.solve") ~eqs:eqs_i ~ineqs:ineqs_i
        ~eqn:(c_eqn0 @ d_eqn) ~ineqn:(c_ineqn0 @ d_ineqn)
        ~optis:(optis_i @ c_optis0)
        ~suboptis:(suboptis_i @ c_suboptis0)
        ~cmp_v ~cmp_w uni_v in
    (*[* Format.printf
      "NumS.abd_simple: initial test@\nb_eqs=@ %a@\nb_ineqs=@ %a@\n%!"
      pr_w_subst b_eqs pr_ineqs b_ineqs;
    *]*)

    if not
        (search_implies ~round_int "abd_simple.initial_implies" ~cmp_v ~cmp_w uni_v
           b_eqs b_ineqs b_optis b_suboptis c_eqn c_ineqn c_optis c_suboptis)
    then (
      (*[* Format.printf
        "NumS.abd_simple: no fully maximal answer for@\nc_eqn0=%a@\n\
         c_ineqn0=%a@\nc_optis0=%a@\nc_suboptis0=%a@\n%!"
        pr_eqn c_eqn0 pr_ineqn c_ineqn0 pr_optis c_optis0
        pr_suboptis c_suboptis0;
      *]*)
      raise
        (Terms.Contradiction (Num_sort,
                              "No fully maximal abduction answer",
                              None, dummy_loc)));
    let prune (vars, _, _ as w) =
      if List.length vars < !abd_prune_at then Some w else None in
    let add_tr ks_eq eq_trs (vars,_,_ as a) =
      if vars=[] then eq_trs
      else (
        (* TODO: the transformations repeat, optimize *)
        (*[* Format.printf "add_eq/ineq_tr: a=%a@\n%!" pr_w a; *]*)
        let kas = lazmap (fun k -> mult k a) ks_eq in
        let add_kas tr =
          lazmap_some (fun ka ->
              spend_first ();
              prune (sum_w ~cmp_v ka tr)) kas in
        lazconcat_map add_kas eq_trs) in
    (*[* Format.printf
      "NumS.abd_simple: 2.@\neqs_i=@ %a@\nineqs_i=@ %a@\noptis_i=@ \
       %a@\nsuboptis_i=@ %a@\nd_eqn=@ %a@ d_ineqn=@ %a@\nc_eqn=@ \
       %a@\nc_ineqn=@ %a@\nd_ineqn'=@ %a@\nc_ineqn'=@ %a@\nd_eqn'=@ \
       %a@\n%!"
      pr_w_subst eqs_i pr_ineqs ineqs_i pr_optis optis_i pr_suboptis
      suboptis_i pr_eqn d_eqn pr_ineqn d_ineqn
      pr_eqn c_eqn pr_ineqn c_ineqn pr_ineqn d_ineqn'
      pr_ineqn c_ineqn' pr_eqn d_eqn';
    List.iter
      (fun (r_eqn, r_ineqn, r_optin, r_suboptin) ->
         Format.printf "discard:@ eqn:@ %a@ ineqn:@ %a" pr_eqn r_eqn
           pr_ineqn r_ineqn) discard;
    *]*)
    (* 3 *)
    let c_eqn0 =
      if !revert_csts then revert_cst ~cmp_v qcmp_v uni_v c_eqn0 else c_eqn0 in
    (*[* Format.printf
      "NumS.abd_simple: reverted c_eqn0=@ %a@\n%!"
      pr_eqn c_eqn0; *]*)
    (* 4 *)
    let same_pair (u1, v1) (u2, v2) =
      equal_2w ~cmp_v (u1, v1) (u2, v2) || equal_2w ~cmp_v (u1, v1) (v2, u2) in
    let keep_live_extrema eqs live src =
      if src = [] || live = [] then []
      else
        let src' = List.map (subst_2w ~cmp_v eqs) src in
        List.filter (fun p -> List.exists (same_pair p) src') live in
    let rec loop validation eq_trs
        eqs_acc0 ineqs_acc0 optis_acc suboptis_acc
        src_optis0 src_suboptis0
        c0eqn c0ineqn c0optis c0suboptis =
      (*[* let ddepth = incr debug_dep; !debug_dep in *]*)
      incr counter; if !counter > !abd_timeout_count then raise Timeout;
      let a, c0eqn, c0ineqn, c0optis, c0suboptis =
        match c0eqn, c0ineqn, c0optis, c0suboptis with
        | a::c0eqn, c0ineqn, c0optis, c0suboptis ->
          Eq_w a, c0eqn, c0ineqn, c0optis, c0suboptis
        | [], a::c0ineqn, c0optis, c0suboptis ->
          Leq_w a, [], c0ineqn, c0optis, c0suboptis
        | [], [], a::c0optis, c0suboptis ->
          Opti_w a, [], [], c0optis, c0suboptis
        | [], [], [], a::c0suboptis ->
          Subopti_w a, [], [], [], c0suboptis
        | [], [], [], [] ->
          if (!skip > 0 && (decr skip; true))
          || List.exists
               (implies_discard ~cmp_v ~cmp_w uni_v ~bvs
                  (eqs_acc0, ineqs_acc0, optis_acc, suboptis_acc))
               (discard : (w list * w list * optis * suboptis) list)
          then
            (raise
               (Terms.Contradiction
                  (Num_sort,
                   "Numeric SCA: skipping", None, dummy_loc)))
          else raise
              (Result (eqs_acc0, ineqs_acc0, optis_acc, suboptis_acc,
                       src_optis0, src_suboptis0, validation)) in
      (* 5 *)
      (* We get a substitution in [~eqs:(eqs_acc0 @ c0eqs)]
         because initial equations [c0eqs] are a solved form with
         [eqs_i], and all transformations are through equations
         absent from [eqs_acc0]. *)
      (*[* Format.printf
        "NumS.abd_simple: [%d] 5.@ a=%a @\nd_eqn=@ %a@\nineqn=@ %a@\n%!"
        ddepth pr_w_atom a pr_eqn d_eqn pr_ineqn (c0ineqn @ d_ineqn);
      *]*)
      (*[* Format.printf
        "NumS.abd_simple: loop-validation-prems:@\n%a@\n%!"
        (pr_line_list "| "
           (fun ppf (_, (_, _, s, _)) -> pr_state ppf s)) validation; *]*)
      let b_eqs, b_ineqs, b_optis, b_suboptis =
        solve ~charge:(search_row_charge "abd_simple.solve") ~eqs:eqs_acc0 ~ineqs:ineqs_acc0
          ~eqn:(c0eqn @ d_eqn) ~ineqn:(c0ineqn @ d_ineqn)
          ~optis:(optis_acc @ c0optis)
          ~suboptis:(suboptis_acc @ c0suboptis)
          ~cmp_v ~cmp_w uni_v in
      (*[* Format.printf
        "NumS.abd_simple: [%d] 5.@\nb_eqs=@ %a@\nb_ineqs=@ %a@\n%!"
        ddepth pr_w_subst b_eqs pr_ineqs b_ineqs;
      *]*)
      let discard_ineqs = wset_of_map
          (fun (_, ineqn, _, suboptis) ->
             wset_of_list
               (List.map fst suboptis @ List.map snd suboptis @ ineqn))
          discard in

      if taut a
      || search_implies ~round_int "abd_simple.loop_implies" ~cmp_v ~cmp_w uni_v
           b_eqs b_ineqs b_optis b_suboptis c_eqn c_ineqn c_optis c_suboptis
      then (
        (* 6 *)
        (*[* Format.printf
          "NumS.abd_simple: [%d] STEP 6. skip a=@ %a@\nc0remain=%a@\n%!"
          ddepth pr_w_atom a pr_eqn c0eqn;
        *]*)
        (*[* Format.printf
          "NumS.abd_simple: [%d] loop at:@\neqs=@ %a@\nineqs=@ %a@\n%!"
          ddepth pr_w_subst eqs_acc0 pr_ineqs ineqs_acc0;
        *]*)
        loop validation eq_trs eqs_acc0
          ineqs_acc0 optis_acc suboptis_acc src_optis0 src_suboptis0 c0eqn c0ineqn
          c0optis c0suboptis)
      else
        (* 7 *)
        (*[* Format.printf
          "NumS.abd_simple: [%d] STEP 7. a=@ %a@\nc0remain=%a@\n%!"
          ddepth pr_w_atom a pr_eqn c0eqn;
      *]*)
      let passes = ref false in
      let bh_ineqs = complete_ineqs ~cmp_v b_ineqs in
      let eqs_acc0_adj = eqs_var_adj eqs_acc0 in
      (* Extrema arrive in [optin]/[suboptin] with empty [new_eqn]/[new_ineqn];
         [validate_vs] below includes their variables for [validate]. *)
      let try_trans validation
          (((eqs_acc, ineqs_acc, optis_acc, suboptis_acc),
            new_eqn, new_ineqn, _, _), optin, suboptin, src_optis_in, src_suboptis_in) =
        (*[* Format.printf
          "NumS.abd_simple: trans-validation-prems:@\n%a@\n%!"
          (pr_line_list "| "
             (fun ppf (_, (_, _, s, _)) -> pr_state ppf s)) validation; *]*)
        if !aggressive_discard &&
           List.exists
             (fun (r_eqn, r_ineqn, r_optin, r_suboptin) ->
                List.exists (fun eqn ->
                    let a'vs = fvs_w eqn in
                    VarSet.cardinal a'vs > 1 &&
                    VarSet.is_empty (VarSet.diff a'vs bvs) &&
                    List.exists (equal_w ~cmp_v eqn) r_eqn)
                  new_eqn ||
                List.exists (fun ineqn ->
                    let a'vs = fvs_w ineqn in
                    VarSet.cardinal a'vs > 1 &&
                    VarSet.is_empty (VarSet.diff a'vs bvs) &&
                    List.exists (equal_w ~cmp_v ineqn) r_ineqn)
                  new_ineqn ||
                List.exists (fun optin ->
                    let a'vs = fvs_2w optin in
                    VarSet.cardinal a'vs > 1 &&
                    VarSet.is_empty (VarSet.diff a'vs bvs) &&
                    List.exists (equal_2w ~cmp_v optin) r_optin)
                  optin ||
                List.exists (fun suboptin ->
                    let a'vs = fvs_2w suboptin in
                    VarSet.cardinal a'vs > 1 &&
                    VarSet.is_empty (VarSet.diff a'vs bvs) &&
                    List.exists (equal_2w ~cmp_v suboptin) r_suboptin)
                  suboptin)
             discard
        then raise Omit_trans;
        (*[* Format.printf
          "NumS.abd_simple: [%d] 7a. validating=%b a'=@ %a@ ...@\n%!"
          ddepth (not !verif_incremental) pr_formula
          (ans_to_num_formula
             (eqs_acc, ineqs_acc, optis_acc, suboptis_acc));
        *]*)
        let all_new_vs =
          VarSet.union (vars_of_map fvs_w new_eqn)
            (vars_of_map fvs_w new_ineqn) in
        let new_vs = VarSet.inter bvs all_new_vs in
        (*[* Format.printf
          "NumS.abd_simple: [%d] approaching 7. new_vs=@ %a\
           @ crosses=%b@\n%!"
          ddepth pr_vars new_vs (crosses_xparams ~cmp_v:qcmp_v ~bvs new_vs);
        *]*)
        (* 7b *)
        if crosses_xparams ~cmp_v:qcmp_v ~bvs new_vs then raise Omit_trans;
        if not !verif_incremental then (
          (* An extremum enters the answer without passing through [new_ineqn].
             Close through pre-update [eqs_acc0] so constant-collapse steps like
             [n43 -> n76] + [n76 = 0] keep erased aliases visible to [validate]. *)
          let validate_vs =
            let raw_vs =
              if optin = [] && suboptin = [] then all_new_vs
              else VarSet.union all_new_vs (vars_of_map fvs_2w (optin @ suboptin)) in
            close_vs_with_adj eqs_acc0_adj raw_vs in
          ignore (validate validate_vs
                    (eqs_acc, ineqs_acc, optis_acc, suboptis_acc)));
        passes := true;
        (*[* Format.printf
          "NumS.abd_simple: [%d] 7a. validated@\n%!" ddepth; *]*)
        (* 7d *)
        (*[* Format.printf
          "NumS.abd_simple: [%d] 7 OK@\n%!" ddepth; *]*)
        (*[* Format.printf
          "NumS.abd_simple: [%d] loop at:\
           @\neqs=@ %a@\nineqs=@ %a@\n%!"
          ddepth pr_w_subst eqs_acc pr_ineqs ineqs_acc;
        *]*)
        let src_optis = keep_live_extrema eqs_acc optis_acc src_optis_in
        and src_suboptis = keep_live_extrema eqs_acc suboptis_acc src_suboptis_in in
        (* (try                         *)
        loop validation eq_trs eqs_acc ineqs_acc optis_acc suboptis_acc
          src_optis src_suboptis c0eqn c0ineqn c0optis c0suboptis in
      let try_trans_a ?(source_ext=false) a' =
        spend_candidate ();
        try
          (* 7a *)
          (*[* Format.printf
            "NumS.abd_simple: [%d] 7a. trying a'=@ %a@ ...@\n%!"
            ddepth pr_w_atom a';
          *]*)
          if not (no_scope_viol_atom ~cmp_v:qcmp_v ~upward_of ~bvs a')
          then raise Omit_trans;
          let validation =
            if !verif_incremental
            then validate_incr
                ~cmp_v ~cmp_w uni_v ~bvs ~xbvs validation a'
            else validation in
          let eqn, ineqn, optin, suboptin = split_w_atom a' in
          (* [new_eqn, new_ineqn] are only used to determine the
             variables contributed to the answer. *)
          let acc =
            solve_scoped ~use_quants:(Fail_viol bvs)
              ~charge:(search_row_charge "abd_simple.solve")
              ~eqs:eqs_acc0 ~ineqs:ineqs_acc0
              ~optis:(optin @ optis_acc) ~suboptis:(suboptin @ suboptis_acc)
              ~eqn ~ineqn ~cmp_v ~cmp_w uni_v in
          let src_optis_in = if source_ext then optin @ src_optis0 else src_optis0
          and src_suboptis_in = if source_ext then suboptin @ src_suboptis0 else src_suboptis0 in
          try_trans validation (acc, optin, suboptin, src_optis_in, src_suboptis_in)
        (* with Contradiction _ -> ()) *)
        with
        | Terms.Contradiction (_,msg,tys,_) (*[* as e *]*) ->
          (*[* Format.printf
            "NumS.abd_simple: A [%d] 7. invalid, error=@\n%a@\n%!"
            ddepth Terms.pr_exception e;
          *]*)
          ()
        | Omit_trans ->
          (*[* Format.printf
            "NumS.abd_simple: A [%d] 7. too weak or crossing params@\n%!"
            ddepth;
          *]*)
          () in
      let try_trans_ineq (acc', w') =
        spend_candidate ();
        try
          (* 7a *)
          (*[* Format.printf
            "NumS.abd_simple: IN [%d] 7a. trying a'=@ %a@ ...@\n%!"
            ddepth pr_ineq w';
          *]*)
          if not (no_scope_viol ~cmp_v:qcmp_v ~upward_of ~bvs w')
          then raise Omit_trans;
          let validation =
            if !verif_incremental
            then validate_incr
                ~cmp_v ~cmp_w uni_v ~bvs ~xbvs validation (Leq_w w')
            else validation in
          try_trans validation (acc', [], [], src_optis0, src_suboptis0)
        (* with Contradiction _ -> ()) *)
        with
        | Terms.Contradiction (_,msg,tys,_) (*[* as e *]*) ->
          (*[* Format.printf
            "NumS.abd_simple: IN [%d] 7. invalid, error=@\n%a@\n%!"
            ddepth Terms.pr_exception e;
          *]*)
          ()
        | Omit_trans ->
          (*[* Format.printf
            "NumS.abd_simple: IN [%d] 7. too weak or crossing params@\n%!"
            ddepth;
          *]*)
          () in
      let a0 = subst_w_atom ~cmp_v eqs_acc0 a in
      (*[* Format.printf
        "NumS.abd_simple: [%d]@ a0=%a@\n%!" ddepth pr_w_atom a0; *]*)
      (* Once one premise arm is covered, the other may imply either
         goal arm, including the one already used. *)
      let try_dominance goal =
        let g1, g2 = subst_2w ~cmp_v d_eqs0 goal in
        let match_arms common other p q =
          if taut_w false (diff ~cmp_v common p) then
            let propose arm =
              let bound = diff ~cmp_v arm q in
              try_trans_a (Leq_w (subst_if_qv ~uni_v ~bvs ~cmp_v rev_sb bound)) in
            propose other;
            propose common in
        List.iter (fun source ->
          let p1, p2 = subst_2w ~cmp_v d_eqs0 source in
          match_arms g1 g2 p1 p2; match_arms g1 g2 p2 p1;
          match_arms g2 g1 p1 p2; match_arms g2 g1 p2 p1) prem_suboptis in
      (* Under a known ordering the max demand reduces to its weaker arm.
         Subtract a premise bound on the payload to expose an independent
         input condition, e.g. r <= m+d+c and r <= m+L give d <= L-c. *)
      let try_input_bound goal =
        let goal = subst_2w ~cmp_v b_eqs goal in
        match direct_opti goal with
        | None -> ()
        | Some (_, _, _, g1, g2) ->
            let goal_vars = fvs_2w goal in
            let premises = unsolve b_ineqs in
            let try_arm g other =
              let bounds = map_some (fun w ->
                let bound = diff ~cmp_v g w in
                let vs = fvs_w bound in
                if not (VarSet.is_empty vs) &&
                   VarSet.is_empty (VarSet.inter vs goal_vars)
                then Some bound else None) premises in
              if bounds <> [] &&
                 search_implies "abd_simple.input_bound_implies"
                   ~cmp_v ~cmp_w uni_v b_eqs b_ineqs b_optis b_suboptis
                   [] [diff ~cmp_v g other] [] [] then
                List.iter (fun bound ->
                  try_trans_a (Leq_w
                    (subst_if_qv ~uni_v ~bvs ~cmp_v rev_sb bound))) bounds in
            try_arm g1 g2; try_arm g2 g1 in
      (match a0 with
       | Leq_w w ->
         let (vars,_,_) as w = subst_if_qv ~uni_v ~bvs ~cmp_v rev_sb w in
         let cands =
           abd_cands ~spend_first ~spend_candidate
             ~cmp_v ~qcmp_v ~cmp_w ~uni_v ~orig_ren ~b_of_v ~upward_of
             ~bvs ~nonparam_vars
             ~discard_ineqs ~eqs_acc0 ~ineqs_acc0 ~optis_acc ~suboptis_acc
             ~b_ineqs ~bh_ineqs ~d_ineqn:d_ineqn' ~d_ineqs w in
         (*[* Format.printf
           "NumS.abd_simple: [%d] 7. choice=%b \
            c0s=@ %a@\na=%a@\neqs_acc0=%a@\n\
            rev_sb=%a@\n%!"
           ddepth (List.length cands > 1)
           pr_ineqn (List.map (fun (_, _, row) -> row) cands) pr_w_atom a
           pr_w_subst eqs_acc0 pr_w_subst rev_sb; *]*)
         let hidden v = uni_v v && not (VarSet.mem v bvs) in
         let w_fvs = fvs_w w in
         (match cands with
          | [_,_,left; _,_,right] when VarSet.exists hidden w_fvs
              && not (equal_w ~cmp_v left right) && use_fit guard_choice ->
            (* Both rows independently discharge this goal. Replay their
               disjunction against the same scope and branch obligations. *)
            let proves_goal arm =
              try
                let eqs,ineqs,optis,suboptis =
                  solve ~charge:(search_row_charge "abd_simple.solve") ~cmp_v ~cmp_w uni_v
                    ~eqs:d_eqs0 ~ineqs:d_ineqs0 ~ineqn:[arm] in
                search_implies "abd_simple.goal_implies" ~cmp_v ~cmp_w uni_v
                  eqs ineqs optis suboptis [] [w] [] []
              with Terms.Contradiction _ -> true in
            if proves_goal left && proves_goal right then
              try_trans_a (Subopti_w (left,right))
          | _ -> ());
         (* A bound derived from the premise can fix a private witness
            before projection sees all its extremum arms. Try the source
            relation first so the witness can still vary with the key.
            Check pending source extrema in this branch, surviving source
            extrema carried from earlier branches, and source extrema of
            branches still waiting; search-generated extrema in the
            accumulator are excluded by provenance. *)
         let key_v v = uni_v v || VarSet.mem v bvs in
         let shares_witness_under eqs target_vs pair =
           let vs = fvs_2w (subst_2w ~cmp_v eqs pair) in
           VarSet.exists (fun v -> not (key_v v) && VarSet.mem v vs) target_vs in
         let shares_witness = shares_witness_under eqs_acc0 w_fvs in
         let has_source_extremum () =
           List.exists shares_witness c0optis
           || List.exists shares_witness c0suboptis
           || List.exists shares_witness src_optis0
           || List.exists shares_witness src_suboptis0
           || List.exists (fun (id, eqns, sb0, pairs) ->
                id <> br_id && not (Ints.mem id done_ids) &&
                let combined_eqs =
                  if eqns = [] then eqs_acc0
                  else if MonMap.is_empty eqs_acc0 then sb0
                  else
                    try
                      let sb, _, _, _ =
                        solve ~charge:(search_row_charge "abd_simple.pending_extrema")
                          ~eqs:eqs_acc0 ~eqn:eqns ~cmp_v ~cmp_w uni_v in
                      sb
                    with Terms.Contradiction _ | Projection_limit -> eqs_acc0 in
                let target_vs =
                  if MonMap.is_empty combined_eqs then w_fvs
                  else fvs_w (subst_w ~cmp_v combined_eqs w) in
                List.exists (shares_witness_under combined_eqs target_vs) pairs)
              branch_source_extrema in
         let cands =
           match cands with
           | _ :: _ :: _
             when VarSet.exists key_v w_fvs &&
                  VarSet.exists (fun v -> not (key_v v)) w_fvs &&
                  has_source_extremum () ->
             let source, derived = List.partition (fun (source, _, _) -> source) cands in
             if Trace.enabled () then (
               (* There is at most one source candidate. It moves only
                  when the ranked list starts with a derived row. *)
               match cands, source with
               | (false, _, _) :: _, [_, _, row] ->
                 Trace.emit ("TRACE num_abd witness-order source=[" ^
                             Trace.one_line (Format.asprintf "%a" pr_ineq row) ^ "]")
               | _ -> ());
             source @ derived
           | _ -> cands in
         List.iter (fun (_, acc, row) -> try_trans_ineq (acc, row)) cands;
         if VarSet.exists hidden w_fvs
            && use_fit joint_search then
           let upper = projected_goal_bounds ~cmp_v ~hidden ~eqn:d_eqn' ~ineqn:d_ineqn' w in
           (* Either upper bound suffices. Keeping both alternatives can
              admit callers which no single affine inequality can cover. *)
           (match upper with
            | [left; right] -> try_trans_a (Subopti_w (left, right))
            | _ -> ());
           List.iter (fun bound -> try_trans_a (Leq_w bound)) upper
       | _ ->
         (match a0 with
          | Subopti_w pair -> try_dominance pair; try_input_bound pair
          | _ -> ());
         try_trans_a ~source_ext:true a0;
         (* [try_trans_a a0] already tried the identity transform. *)
         laziter
           (fun tr ->
              if not (zero_p tr) then
              (*[* Format.printf
                "NumS.abd_simple: [%d] 7. performing tr=@ %a@ \
                 on a0=@ %a@ ...@\n%!"
                ddepth pr_w tr pr_w_atom a0;
              *]*)
              try_trans_a ~source_ext:true (trans_w_atom ~cmp_v tr a0)) eq_trs;
         (match a0 with
          | Subopti_w pair ->
            if try_projected_subopti ~spend_first ~cmp_v ~qcmp_v ~uni_v ~bvs
                 ~eqs_acc0 ~d_eqn' ~d_ineqn' ~try_trans_a:(try_trans_a ~source_ext:true) pair then (
              passes := true;
              loop validation eq_trs eqs_acc0 ineqs_acc0 optis_acc suboptis_acc
                src_optis0 src_suboptis0 c0eqn c0ineqn c0optis c0suboptis)
          | _ -> ()));
      if not !passes then (
        (* 7c *)
        (*[* Format.printf
          "NumS.abd_simple: [%d] 7b. failed a0=@ %a@ ...@\n%!"
          ddepth pr_w_atom a0;
        *]*)
        raise (Terms.Contradiction
                 (Num_sort, no_pass_msg, None, dummy_loc))) in

    (* 2 *)
    (*[* Format.printf
      "NumS.abd_simple: init-validation-prems:@\n%a@\n%!"
      (pr_line_list "| "
         (fun ppf (_, (_, _, s, _)) -> pr_state ppf s)) validation; *]*)
    try
      (* A premise equation whose rightmost variable is a rigid universal [u]
         outside [bvs] appearing nowhere else in [d_eqn'], [bvs], [acc],
         [goals], or sibling branches can only affect [eq_trs] by binding a
         downstream existential [x] (to the right of [u]). When no such
         downstream existential appears in [discard] or sibling branches,
         substituting [u] away via the equation yields an equally valid
         answer without that rotation. *)
      let fvs_sep (eqn, ineqn, optis, suboptis) =
        VarSet.union
          (vars_of_map fvs_w (eqn @ ineqn))
          (vars_of_map fvs_2w (optis @ suboptis)) in
      let used_outside_eq =
        let acc_vs =
          fvs_sep (unsubst eqs_i, unsolve ineqs_i, optis_i, suboptis_i) in
        let goal_vs =
          fvs_sep (c_eqn0, c_ineqn0, c_optis0, c_suboptis0) in
        VarSet.union shared_br_vars
          (VarSet.union bvs (VarSet.union acc_vs goal_vs)) in
      let discard_vs =
        List.fold_left (fun acc d -> VarSet.union acc (fvs_sep d))
          VarSet.empty discard in
      let goal_ex_vs =
        VarSet.filter (fun v -> not (uni_v v) && not (VarSet.mem v bvs))
          (fvs_sep (c_eqn0, c_ineqn0, c_optis0, c_suboptis0)) in
      let can_bind_for_discard u =
        VarSet.exists (fun x ->
            qcmp_v u x = Left_of &&
            (VarSet.mem x discard_vs || VarSet.mem x shared_br_vars))
          goal_ex_vs in
      let eq_tr_src =
        let rec prune eqns =
          let once = ref VarSet.empty and twice = ref VarSet.empty in
          List.iter (fun w ->
              VarSet.iter (fun v ->
                  if VarSet.mem v !once then twice := VarSet.add v !twice
                  else once := VarSet.add v !once) (fvs_w w)) eqns;
          let is_prunable w =
            let wvs = fvs_w w in
            VarSet.exists (fun u ->
                uni_v u &&
                not (VarSet.mem u used_outside_eq) &&
                not (VarSet.mem u !twice) &&
                not (VarSet.exists (fun v -> v <> u && qcmp_v u v = Left_of) wvs) &&
                not (can_bind_for_discard u))
              wvs in
          let kept = List.filter (fun w -> not (is_prunable w)) eqns in
          if List.length kept = List.length eqns then eqns
          else prune kept in
        prune d_eqn' in
      (* Without a variable-bearing premise equation, [add_tr] leaves
         [eq_trs] unchanged across rotations. *)
      let has_eq_tr = List.exists (fun (vs, _, _) -> vs <> []) eq_tr_src in
      let max_rot = if has_eq_tr then !abd_rotations else min 1 !abd_rotations in
      for rot = 1 to max_rot do
        let big_k = Array.init (rot - 1) (fun k -> !/(k+2)) in
        let big_k =
          Array.append big_k (Array.map (fun k-> !/1 // k) big_k) in
        let ks_eq =
          Array.to_list
            (Array.append [|!/1; !/(-1); !/0|]
               (Array.append
                  big_k
                  (Array.map (fun k -> !/(-1) */ k) big_k))) in
        let ks_eq = laz_of_list ks_eq in
        let eq_trs = laz_single zero in
        let add_eq_tr = add_tr ks_eq in
        let eq_trs = List.fold_left add_eq_tr eq_trs eq_tr_src in
        try
          loop validation eq_trs eqs_i ineqs_i optis_i suboptis_i
            src_optis_i src_suboptis_i c_eqn0 c_ineqn0 c_optis0 c_suboptis0
        with Terms.Contradiction _ (*[* as e *]*) ->
          (*[* Format.printf
            "NumS.abd_simple: trying more rotations because:@\n%a@\n%!"
            Terms.pr_exception e;
          *]*)
          ()
      done;
      if !abd_rotations > 0 && !abd_prune_at > 1 && c_eqn0 <> [] &&
         not (MonMap.is_empty d_eqs0) && use_affine_fit () then (
        let try_fits fit =
          let fitted = fit ~spend_first ~cmp_v samples d_eqs0 c_eqn0 in
          if not (WSet.is_empty fitted) then
            try loop validation (laz_of_list (WSet.elements fitted)) eqs_i ineqs_i optis_i suboptis_i
                src_optis_i src_suboptis_i c_eqn0 c_ineqn0 c_optis0 c_suboptis0
            with Terms.Contradiction _ -> () in
        try_fits sample_rotations;
        if use_fit joint_search then try_fits joint_sample_rotations);
      deadcode_flag := saved_deadcode || !deadcode_flag;
      None
    with Result (ans_eqs, ans_ineqs, ans_optis, ans_suboptis,
                 ans_src_optis, ans_src_suboptis, validation) ->
      deadcode_flag := saved_deadcode;
      (*[* Format.printf "NumS.abd_simple: result:\
                           @\neqs=@ %a@\nineqs=@ %a@\n%!"
        pr_w_subst ans_eqs pr_ineqs ans_ineqs; *]*)
      (*[* Format.printf
        "NumS.abd_simple: result-validation-prems:@\n%a@\n%!"
        (pr_line_list "| "
           (fun ppf (_, (_, _, s, _)) -> pr_state ppf s)) validation; *]*)
      Some (((ans_eqs, ans_ineqs, ans_optis, ans_suboptis),
             ans_src_optis, ans_src_suboptis, Ints.add br_id done_ids), validation) in
    (* Inner universal witnesses (such as opened existential quotients) are
       processed before parameters in [solve_aux], so [trans_affine] misses
       parameter guards like [lo <= hi] on [2 m <= hi + lo], and scaled integer
       witness bounds like [2 lo - 1 <= 2 m] or [-1 <= 2 n4'] stay unrounded.
       Limit completion to linear bounds where a hidden witness has non-unit
       integer coefficient (|coef| > 1): unit bounds already let [abd_cands]
       eliminate the witness in one step, and replacing their parameters with
       constant bounds over-specializes preconditions (e.g. [avl_tree.merge]
       and #179). Eliminate a non-hidden variable only when the variable set
       strictly shrinks, tighten derived integer rows with [round_closed_row],
       and stop expanding once a row reaches unit witness coefficients. When
       completion hits a contradiction, candidate budget, or row limit, fall
       back to the original premise. *)
    if not (Strategy.is_enabled Strategy.hidden_witness_bounds) then
      run_premise base_premise
    else
      let hidden_witness v = uni_v v && not (VarSet.mem v bvs) in
      let is_linear_bound (vars, _, _) =
        List.for_all (fun (m, _) -> Mon.degree m = 1) vars in
      let norm_row w = norm_by_gcd (norm_by_lcd (norm_w ~cmp_v w)) in
      let has_scaled_hidden_witness (vars, _, _) =
        List.exists (function
            | [v], coef -> hidden_witness v && abs_num coef >/ !/1
            | _ -> false) vars in
      let d_rows = unsolve d_ineqs0 in
      let witness_seeds =
        map_some (fun w ->
            if is_linear_bound w then
              let nw = norm_row w in
              if has_scaled_hidden_witness nw then Some nw else None
            else None) d_rows in
      let has_hidden_witness_candidate () =
        let max_probe_pairs = 256 in
        let probe_pairs = ref 0 in
        let exception Probe_found in
        let exception Probe_limit in
        try
          List.iter (fun nw ->
              if not (equal_w ~cmp_v (round_closed_row nw) nw) then
                raise Probe_found)
            witness_seeds;
          List.iter (fun ((vars, _, _) as w) ->
              let vs = fvs_w w in
              List.iter (function
                  | [u], coef when not (hidden_witness u) ->
                    (match Hashtbl.find_opt d_ineqs [u] with
                     | None -> ()
                     | Some (lhs, rhs) ->
                       let ohs = if coef >/ !/0 then lhs else rhs in
                       CombMap.iter (fun bvars (bcst, blc) ->
                           if !probe_pairs >= max_probe_pairs then
                             raise Probe_limit;
                           incr probe_pairs;
                           let b = bvars, bcst, blc in
                           if is_linear_bound b && VarSet.subset (fvs_w b) vs then
                             raise Probe_found)
                         ohs)
                  | _ -> ()) vars) witness_seeds;
          false
        with
        | Probe_found -> true
        | Probe_limit -> false in
      let complete_hidden_witness_bounds () =
        let max_rounds = 3 and max_derived = 64 and max_inspected = 512 in
        let seen = ref (wset_of_list (List.map norm_row d_rows)) in
        let derived = ref [] and count = ref 0 and inspected = ref 0 in
        let exception Expand_limit in
        let add_row w =
          if !count < max_derived && is_linear_bound w && not (taut_w false w)
             && VarSet.exists hidden_witness (fvs_w w) then
            let w = round_closed_row (norm_row w) in
            if not (taut_w false w) && VarSet.exists hidden_witness (fvs_w w)
               && not (WSet.mem w !seen) then (
              seen := WSet.add w !seen;
              derived := w :: !derived;
              incr count;
              Some w)
            else None
          else None in
        let seed_rounded =
          map_some (fun nw ->
              let rw = round_closed_row nw in
              if equal_w ~cmp_v rw nw then None
              else match add_row rw with
                | Some added when has_scaled_hidden_witness added -> Some added
                | _ -> None)
            witness_seeds in
        let rec expand round frontier =
          if round >= max_rounds || frontier = [] || !count >= max_derived then ()
          else
            let next = ref [] in
            (try
               List.iter (fun ((vars, cst, lc) as w) ->
                   if !count >= max_derived then raise Expand_limit;
                   let vs = fvs_w w in
                   List.iter (fun ((m, coef), vars1) ->
                       if !count >= max_derived then raise Expand_limit;
                       match m with
                       | [u] when not (hidden_witness u) ->
                         (match Hashtbl.find_opt d_ineqs m with
                          | None -> ()
                          | Some (lhs, rhs) ->
                            let ohs = if coef >/ !/0 then lhs else rhs in
                            let c = mult (!/1 // abs_num coef) (vars1, cst, lc) in
                            CombMap.iter (fun bvars (bcst, blc) ->
                                if !count >= max_derived || !inspected >= max_inspected then
                                  raise Expand_limit;
                                incr inspected;
                                let b = bvars, bcst, blc in
                                if is_linear_bound b && VarSet.subset (fvs_w b) vs then (
                                  spend_first ();
                                  let w' =
                                    if coef >/ !/0 then sum_w ~cmp_v c b
                                    else diff ~cmp_v c b in
                                  match add_row w' with
                                  | Some added when has_scaled_hidden_witness added ->
                                    next := added :: !next
                                  | _ -> ()))
                              ohs)
                       | _ -> ()) (one_out vars)) frontier
             with Expand_limit -> ());
            expand (round + 1) (List.rev !next) in
        expand 0 (seed_rounded @ witness_seeds);
        List.rev !derived in
      if witness_seeds <> [] && has_hidden_witness_candidate ()
         && Strategy.on Strategy.hidden_witness_bounds then
        let saved_candidates = !candidates
        and saved_counter = !counter
        and saved_skip = !skip
        and saved_retry_fuel = Option.map (fun p -> p.remaining) !retry_fuel in
        let restore_state () =
          candidates := saved_candidates;
          counter := saved_counter;
          skip := saved_skip;
          match !retry_fuel, saved_retry_fuel with
          | Some p, Some v -> p.remaining <- v
          | _ -> () in
        let completed_premise =
          try
            match complete_hidden_witness_bounds () with
            | [] -> None
            | extra_d_ineqn ->
              (* Cap optional witness completion below the full projection limit
                 so dense branches fall back to [base_premise] before
                 Fourier-Motzkin coefficients blow up. *)
              let hwb_limit = min !search_max_rows 1024 in
              let hwb_charge =
                charge_guard_rows ~kind:(search_row_kind "abd_simple.solve")
                  (row_charge
                     ~on_limit:(fun used ->
                         Trace.num_limit "abd_simple.solve" used hwb_limit)
                     (Some hwb_limit)) in
              let (d_eqs1, d_ineqs1, _, _), _, _, d_implicits1, _ =
                solve_get_eqn ~use_quants:Ignore_viol
                  ~charge:hwb_charge
                  ~eqs:d_eqs0 ~eqs':MonMap.empty ~ineqs:d_ineqs0
                  ~eqn:[] ~ineqn:extra_d_ineqn
                  ~optis:[] ~suboptis:[] ~cnj:[] ~cmp_v ~cmp_w uni_v in
              Some (d_eqs1, d_ineqs1, complete_ineqs ~cmp_v d_ineqs1,
                    d_implicits1 @ d_implicits,
                    extra_d_ineqn @ d_ineqn, extra_d_ineqn @ d_ineqn')
          with Terms.Contradiction _ | Projection_limit | Candidates_exhausted ->
            None in
        match completed_premise with
        | None ->
          restore_state ();
          run_premise base_premise
        | Some completed ->
          (try run_premise completed
           with Projection_limit | Candidates_exhausted | Retry_exhausted ->
             restore_state ();
             run_premise base_premise)
      else
        run_premise base_premise
  with (* failed premise/\conclusion *)
  | Terms.Contradiction _ ->
    deadcode_flag := saved_deadcode || !deadcode_flag;
    None
  | Candidates_exhausted ->
    deadcode_flag := saved_deadcode || !deadcode_flag;
    abd_candidates_flag := true;
    Trace.num_limit "abd_simple.candidates" !candidates limit;
    None
  | Timeout ->
    let hit_deadcode = !deadcode_flag in
    deadcode_flag := saved_deadcode || hit_deadcode;
    (* Keep [abd_timeout_flag] clear only when [deadcode_unsat] proves that
       no live-arm precondition over [bvs] can satisfy this branch under
       [nodeadcode]; otherwise a larger step limit might still find one. *)
    if not (!nodeadcode && hit_deadcode && deadcode_unsat br_init) then
      abd_timeout_flag := true;
    (*[* Format.printf
      "NumS.abd_simple: TIMEOUT@\neqs_i=@ %a@\nineqs_i=@ \
       %a@\noptis_i=@ %a@\nsuboptis_i=@ %a@\nd_eqn=@ %a@ d_ineqn=@ %a@\nc_eqn=@ %a@\nc_ineqn=@ %a@\n%!"
      pr_w_subst eqs_i pr_ineqs ineqs_i pr_optis optis_i
      pr_suboptis suboptis_i pr_eqn d_eqn pr_ineqn d_ineqn
      pr_eqn c_eqn pr_ineqn c_ineqn;
    *]*)
    None
  | exn ->
    deadcode_flag := saved_deadcode || !deadcode_flag;
    raise exn

let make_cmp ?(within = fun v1 v2 -> compare v2 v1) q =
  (* Order: variables more to the right in the quantifier should be more
     to the left in the sum. Keep a per-closure chain of ranked variables so
     the returned comparator is a strict total order for every [q]. *)
  if q.cmp_v == Defs.empty_q.cmp_v then
    fun v1 v2 -> if v1 == v2 then 0 else within v1 v2
  else
  let ranks = Hashtbl.create 16 in
  let ordered = ref [||] in
  let count = ref 0 in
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
  fun v1 v2 ->
    if v1 == v2 then 0
    else
      try Int.compare (Hashtbl.find ranks v1) (Hashtbl.find ranks v2)
      with Not_found ->
        if v1 = v2 then 0
        else (
          ensure v1;
          ensure v2;
          Int.compare (Hashtbl.find ranks v1) (Hashtbl.find ranks v2))


module NumAbd = struct
  type answer = w_subst * ineqs * optis * suboptis
  type accu = answer * optis * suboptis * Ints.t
  type branch =
      int * (suboptis * (w list * w list) * (w list * w list * optis * suboptis))
  type args = {
    deadcode_unsat : branch -> bool;
    round_int : bool;
    cmp_v : (var_name -> var_name -> int);
    cmp_w : (w -> w -> int);
    qcmp_v : (var_name -> var_name -> var_scope);
    b_of_v : var_name -> var_name;
    upward_of : var_name -> var_name -> bool;
    orig_ren : (var_name, var_name) Hashtbl.t;
    uni_v : (var_name -> bool);
    bvs : VarSet.t;
    xbvs : (int * VarSet.t) list;
    nonparam_vars : VarSet.t;
    samples : w_subst list;
    shared_br_vars : VarSet.t;
    branch_source_extrema : (int * w list * w_subst * (w * w) list) list}
  type br_state = t_br_state
  type validation = t_validation
  type discarded = w list * w list * optis * suboptis

  let abd_fail_timeout = abd_fail_timeout_count
  let abd_fail_flag = abd_fail_flag

  let abd_simple
      {deadcode_unsat; round_int; samples; shared_br_vars; qcmp_v; cmp_w; cmp_v; uni_v; bvs; xbvs;
       nonparam_vars; b_of_v; orig_ren; upward_of; branch_source_extrema}
      ~discard ~validation ~validate ~neg_validate acc br =
    abd_simple ~deadcode_unsat ~round_int ~samples ~shared_br_vars ~qcmp_v ~cmp_w cmp_v ~orig_ren
      ~b_of_v ~upward_of uni_v ~bvs ~xbvs ~nonparam_vars ~branch_source_extrema
      ~discard ~validation ~validate ~neg_validate 0 acc br

  let extract_ans (ans, _, _, _) = ans

  (* FIXME *)
  let discard_ans ((eqs, ineqs, optis, suboptis), _, _, _) =
    unsubst eqs, unsolve ineqs, optis, suboptis

  let concl_of_br ((_, (_, _, concl)) : branch) =
    num_to_formula (cnj_to_num_formula concl)

  let is_taut (eqs, ineqs, optis, suboptis) =
    MonMap.is_empty eqs && MonMap.is_empty ineqs && optis=[] && suboptis=[]

  let pr_branch pp (_, (_, (d_eqn, d_ineqn),
                        (c_eqn, c_ineqn, c_optis, c_suboptis))) =
    Format.fprintf pp
      "@[<2>d_eqn=%a@\nd_ineqn=%a@\n⟹@\nc_eqn=%a@\nc_ineqn=%a@\nc_optis=%a@\nc_suboptis=%a@\n@]"
      pr_eqn d_eqn pr_ineqn d_ineqn
      pr_eqn c_eqn pr_ineqn c_ineqn pr_optis c_optis pr_suboptis c_suboptis

  let pr_ans pp (eqs, ineqs, optis, suboptis) =
    Format.fprintf pp "eqs=%a@\nineqs=%a@\noptis=%a@\nsuboptis=%a@\n%!"
      pr_w_subst eqs pr_ineqs ineqs
      pr_optis optis pr_suboptis suboptis
end

module JCA = Joint.JointAbduction (NumAbd)

let empty_renaming = Hashtbl.create 0
let empty_b_of_v v = v

let fvs_br_prem (_, _, (d_eqn, d_ineqn), _) =
  vars_of_map (vars_of_map fvs_w) [d_eqn; d_ineqn]

let fvs_sep_w_formula (c_eqn, c_ineqn, c_optis, c_suboptis) =
  VarSet.union
    (vars_of_map (vars_of_map fvs_w) [c_eqn; c_ineqn])
    (vars_of_map (vars_of_map fvs_2w) [c_optis; c_suboptis])

(* Once the branch equations are known, compare a supplier's two endpoints
   with the caller's two alternatives. If one endpoint strictly misses an
   alternative by a constant, the other alternative must cover both. Otherwise project both endpoints and
   look for input conditions that also hold at recursive calls. *)
let recover_caller_bound q ~cmp_v ~cmp_w ~bvs ~upward_of ~validate ~calls checks
    (eqs, ineqs, optis, suboptis as answer) =
  let sources = concat_map (fun (prem, _) ->
    let peq, bounds, _, pairs = split_flatten ~cmp_v prem in
    if pairs = [] then [] else
    try
      let sb, _, _, _ = solve ~charge:(search_row_charge "abd_branches.recover_caller")
          ~eqs ~eqn:peq ~cmp_v ~cmp_w q.uni_v in
      let pairs = List.map (subst_2w ~cmp_v sb) pairs in
      [sb, bounds, pairs]
    with Terms.Contradiction _ -> []) checks in
  let branch state prem =
    let e, i, o, s = state in
    try
      let e, i, o, s = solve ~charge:(search_row_charge "abd_branches.recover_caller")
          ~eqs:e ~ineqs:i ~optis:o ~suboptis:s ~cnj:prem
          ~cmp_v ~cmp_w q.uni_v in
      let entails = search_implies "recover_caller_bound.branch_implies" ~cmp_v ~cmp_w q.uni_v e i o s in
      (* Disjunctions can hide a contradiction until their arms are split. *)
      if entails [] [([], !/1, dummy_loc)] [] [] then None else Some entails
    with Terms.Contradiction _ -> None in
  let proves_all state =
    let proves (prem, concl) = match branch state prem with
      | None -> (match branch answer prem with None -> true | Some _ -> false)
      | Some entails ->
        let ce, ci, co, cs = split_flatten ~cmp_v concl in
        entails ce ci co cs in
    match branch state [] with
    | None -> false
    | Some _ -> List.for_all proves checks in
  let eqs_adj = lazy (eqs_var_adj eqs) in
  let checked remaining bounds pairs =
    let candidate, new_eqn, new_ineqn, _, _ =
      solve_scoped ~use_quants:(Fail_viol bvs)
        ~charge:(search_row_charge "abd_branches.recover_caller") ~eqs ~ineqs ~optis
        ~suboptis:(pairs @ remaining) ~ineqn:bounds ~cmp_v ~cmp_w q.uni_v in
    let added = VarSet.union (vars_of_map fvs_w (new_eqn @ new_ineqn @ bounds))
        (vars_of_map fvs_2w pairs) in
    if crosses_xparams ~cmp_v:q.cmp_v ~bvs (VarSet.inter added bvs)
       || not (proves_all candidate) then None
    else
      let validate_vs = close_vs_with_adj (Lazy.force eqs_adj) added in
      (validate validate_vs candidate; Some candidate) in
  (* Pull an affine guard back through a call. If one arm is stationary
     and the other changes by a fixed increment, its sign suffices to
     preserve the disjunction at every depth. *)
  let translations = lazy (concat_map (fun (uses, prem) ->
      let peq, _, _, _ = split_flatten ~cmp_v prem in
      try
        let sb, _, _, _ = solve ~charge:(search_row_charge "abd_branches.recover_caller")
            ~eqs ~eqn:peq ~cmp_v ~cmp_w q.uni_v in
        List.map (fun (_, rn) -> rn, sb) uses
      with Terms.Contradiction _ -> []) (Lazy.force calls)) in
  let drift_guards (a, b as pair) =
    map_some (fun (rn, sb) ->
        let inputs = varmap_domain rn in
        if not (VarSet.subset (fvs_2w pair) inputs) then None else
        let change w = diff ~cmp_v (subst_w ~cmp_v sb (rename_w ~cmp_v rn w))
            (subst_w ~cmp_v sb w) in
        let da = change a and db = change b in
        let fixed w = not (zero_p w) && VarSet.subset (fvs_w w) inputs &&
          zero_p (change w) in
        if zero_p da && fixed db then Some (a, db)
        else if zero_p db && fixed da then Some (b, da)
        else None) (Lazy.force translations) in
  let project needed remaining shared sb supplier_bounds covers =
    let inputs = vars_of_map fvs_2w covers in
    (* A floor can occur on both sides with the same sign and still be an
       input. Compare opposite bounds only on indices that actually cancel. *)
    let pivots = VarSet.diff shared inputs in
    if VarSet.is_empty inputs || VarSet.is_empty pivots ||
       not (Lazy.force needed) then None else
    let pairs = List.fold_left (fun pairs p ->
        if List.exists (equal_2w ~cmp_v p) pairs then pairs else p :: pairs)
        covers (concat_map drift_guards covers) in
    let scoped = no_scope_viol_atom ~cmp_v:q.cmp_v ~upward_of ~bvs in
    if not (List.for_all (fun p -> scoped (Subopti_w p)) pairs) then None else
    (* Compare parallel bounds on the other end of the result interval.
       The projected difference may refer only to the same input indices. *)
    let lower = List.map (subst_w ~cmp_v sb) supplier_bounds in
    let bounds = concat_map (fun w ->
        let w = subst_w ~cmp_v sb w in
        if VarSet.is_empty (VarSet.inter pivots (fvs_w w)) then [] else
        map_some (fun endpoint ->
            let d = diff ~cmp_v w endpoint in
            let vs = fvs_w d in
            if not (VarSet.is_empty vs) && VarSet.subset vs inputs && scoped (Leq_w d)
            then Some d else None) lower) (unsolve ineqs) in
    let bounds = WSet.elements (wset_of_list bounds) in
    let old_deadcode = !deadcode_flag in
    try
      (* Reduce a disjunction to one arm only if the whole proposed guard
         entails it. This can expose a simple cap among several max bounds. *)
      let eqs, ineqs, opts, subs =
        solve ~charge:(search_row_charge "abd_branches.recover_caller")
          ~ineqn:bounds ~suboptis:pairs ~cmp_v ~cmp_w q.uni_v in
      let forced w = search_implies "recover_caller_bound.arm_implies" ~cmp_v ~cmp_w q.uni_v
          eqs ineqs opts subs [] [w] [] [] in
      let linear, disj = List.fold_right (fun (a, b as p) (ws, ps) ->
          if forced a then a::ws, ps else if forced b then b::ws, ps
          else ws, p::ps) pairs (bounds, []) in
      checked remaining (WSet.elements (wset_of_list linear)) disj
    with Terms.Contradiction _ -> deadcode_flag := old_deadcode; None in
  let rec replace kept = function
    | [] -> answer
    | goal::rest ->
        let remaining = List.rev_append kept rest in
        let needed = lazy (not (proves_all (eqs, ineqs, optis, remaining))) in
        let try_source (sb, lower, sources) =
          match direct_opti (subst_2w ~cmp_v sb goal) with
          | None -> None
          | Some (_, shared, _, g1, g2) ->
            let force (miss, target, endpoint, other) =
              match diff ~cmp_v miss endpoint with
              | [], gap, _ when gap >/ !/0 && Lazy.force needed ->
                let bounds = [diff ~cmp_v target endpoint; diff ~cmp_v target other] in
                let vs = vars_of_map fvs_w bounds in
                if VarSet.is_empty vs || not (VarSet.is_empty (VarSet.inter shared vs))
                   || not (List.for_all (no_scope_viol ~cmp_v:q.cmp_v
                                           ~upward_of ~bvs) bounds)
                then None else
                  let old_deadcode = !deadcode_flag in
                  (try checked remaining bounds [] with Terms.Contradiction _ ->
                    deadcode_flag := old_deadcode; None)
              | _ -> None in
            let cover p = diff ~cmp_v g1 p, diff ~cmp_v g2 p in
            let project = project needed remaining shared sb lower in
            let single (p1,p2) =
              match find_map force [g1,g2,p1,p2; g1,g2,p2,p1;
                                    g2,g1,p1,p2; g2,g1,p2,p1] with
              | Some _ as candidate -> candidate
              | None -> project [cover p1; cover p2] in
            (* With bounds max(f,a) and max(f,b) in the same premise,
               cover f separately. One caller arm need only cover a or b. *)
            let joint (a,b) (c,d) =
              let aligned =
                if equal_w ~cmp_v a c then Some (a,b,d)
                else if equal_w ~cmp_v a d then Some (a,b,c)
                else if equal_w ~cmp_v b c then Some (b,a,d)
                else if equal_w ~cmp_v b d then Some (b,a,c)
                else None in
              match aligned with
              | Some (floor,left,right) when not (equal_w ~cmp_v left right) ->
                  find_map (fun g -> project [cover floor;
                      diff ~cmp_v g left, diff ~cmp_v g right]) [g1;g2]
              | _ -> None in
            let rec siblings = function
              | [] -> None
              | p::ps -> match find_map (joint p) ps with
                | Some _ as candidate -> candidate
                | None -> siblings ps in
            match find_map single sources with
            | Some _ as candidate -> candidate
            | None -> siblings sources in
        match find_map try_source sources with
        | Some candidate -> candidate
        | None -> replace (goal::kept) rest in
  replace [] suboptis

(* FIXME: eliminate optis from premise, but first try simplifying
   them with both premise and conclusion of a branch. *)
let rec abd_branches ?(discard_dead=true) ~round_int ~kept_dead ~kept_dead_budget ~split fixed_for q ~bvs ~xbvs
    ?(orig_ren=empty_renaming) ?(b_of_v=empty_b_of_v) ~upward_of
    ~nonparam_vars ~discard ?caller_checks brs =
  let brs0 = brs and discard0 = discard in
  let want_split = !split in
  split := false;
  let calls = lazy (map_some (fun (_, uses, prem, _) ->
      if uses = [] then None else Some (uses, prem)) brs) in
  clear_abd_flags ();
  let cmp_v = make_cmp q in
  let cmp_w = order_rows cmp_v in
  let brs = List.map
      (fun (_, chi_pos, prem, concl) ->
         let d_eqn, d_ineqn, d_optis, d_suboptis =
           split_flatten ~cmp_v prem in
         let fixed = fixed_for prem in
         let d_eqn = if MonMap.is_empty fixed then d_eqn else
             let used = fvs_formula prem in
             unsubst (MonMap.filter (fun m _ -> mon_all_in used m) fixed) @ d_eqn in
         (* We normalize to reduce the number of opti and subopti
            disjunctions. Also recovers implicit equalities
            due to optis. *)
         try
           let (d_eqs,d_ineqs,d_optis,d_suboptis), _, _, d_opti_eqn, _,
               d_extremum_bounds =
             solve_aux ~charge:(search_row_charge "abd_branches.prepare")
               ~cmp_v ~cmp_w q.uni_v ~use_quants:Ignore_viol
               ~eqs:MonMap.empty ~ineqs:MonMap.empty
               ~eqs':MonMap.empty ~cnj:[] ~cnj':[]
               ~eqn:d_eqn ~ineqn:d_ineqn
               ~optis:d_optis ~suboptis:d_suboptis in
           (*[* Format.printf
             "NumS.abd: premise has %d optis, %d suboptis@\n%!"
             (List.length d_optis) (List.length d_suboptis); *]*)
           (* FIXME: [choices] now adds these inequalities, remove *)
           (* let d_ineqn = flat2 d_optis @ d_ineqn in *)
           (* Under this guard an index may already be an affine expression
              in the caller's arguments. Use that expression in the equations
              before choosing which bindings to abduce. Keep the unsplit
              premise here so the same goals apply to every disjunct. *)
           let eqn, ineqn, optis, suboptis = split_flatten ~cmp_v concl in
           let concl = List.map (subst_w ~cmp_v d_eqs) eqn, ineqn, optis, suboptis in
           let contr_exc = ref None in
           let cap = binary_extrema_cap !search_max_rows in
           let split_optis = dedup_extrema ~cmp_v ~cap d_optis
           and split_suboptis = dedup_extrema ~cmp_v ~cap d_suboptis in
           let res = map_some
               (fun opti_subopti ->
                  (* eqs come from opti, ineqs from both *)
                  let o_eqn, o_ineqn, _, _ = split_formula opti_subopti in
                  (*[* Format.printf
                    "NumS.abd-split: case@\no_eqn=%a@\no_ineqn=%a@\n%!"
                    pr_eqn o_eqn pr_ineqn o_ineqn; *]*)
                  try
                    let d_eqs,d_ineqs,_,_ =
                      solve ~charge:(search_row_charge "abd_branches.prepare") ~cmp_v ~cmp_w q.uni_v
                        ~eqs:d_eqs ~ineqs:d_ineqs
                        ~eqn:o_eqn ~ineqn:o_ineqn in
                    (*[* Format.printf
                      "NumS.abd-split: case@\nd_eqs=%a@\nd_ineqs=%a@\n%!"
                      pr_w_subst d_eqs pr_ineqs d_ineqs; *]*)
                    (* Carry weak opti bounds and collapsed subopti bounds from
                       [solve_aux] so guard pruning, abduction and validation
                       all read the same case premise. *)
                    let eqn = d_opti_eqn @ o_eqn @ d_eqn
                    and ineqn = d_extremum_bounds @ o_ineqn @ d_ineqn in
                    Some (chi_pos, d_suboptis,
                          d_eqs, d_opti_eqn, d_ineqs, (eqn, ineqn), concl)
                  with Terms.Contradiction _ as e ->
                    if !nodeadcode && !contr_exc=None
                    then contr_exc := Some e;
                    None)
               (choices ~cost:choice_arm_picks_cost
                  ~charge:(search_row_charge "abd_branches.choices")
                  ~cmp_v ~intro_cho_ineq:true split_optis split_suboptis) in
           if !nodeadcode && res=[] && !contr_exc<>None
           then (deadcode_flag := true; raise (unsome !contr_exc))
           else (
             (*[* Format.printf "NumS.abd: done splitting #=%d of=@\n%a@\n%!"
               (List.length res) pr_formula prem; *]*)
             res)
         with Terms.Contradiction _ as e ->
           if !nodeadcode then (deadcode_flag := true; raise e)
           else [])
      brs in
  (* Raise [Contradiction] from [abd] when constraints are not
     satisfiable. *)
  (* TODO: optimize -- don't redo work. *)
  let guard_brs = if discard_dead then List.concat brs else [] in
  (* The cases discarded below as dead code. A case is discarded when its
     premise contradicts the conclusions of the cases it implies. Two cases
     with equivalent premises, such as siblings from splitting one
     extremum, can each be discarded against the other, and then neither
     is checked. So a discarded case only stays out of abduction: the
     answer must still meet it, see [check_discarded]. Without
     [discard_dead], only a case whose premise is contradictory by itself
     is discarded. *)
  let discarded = ref [] in
  (*[* Format.printf "NumS.abd: brs processing past splitting@\n%!"; *]*)
  let brs = concat_map
      (fun obrs ->
         let contr_exc = ref None in
         let res = map_some
             (fun ((chi_pos, prem_suboptis,
                    d_eqs, d_opti_eqn, d_ineqs, (d_eqn, d_ineqn),
                    (c_eqn, c_ineqn, c_optis, c_suboptis)) as br) ->
               let br =
                 try
                   (* Some equations from case splitting can lead to
                      contradictory branches. We collect the context to
                      detect all such cases. *)
                   let (g_eqn, g_ineqn, g_optis, g_suboptis) =
                     List.fold_left
                       (fun (g_eqn, g_ineqn, g_optis, g_suboptis as g_acc)
                         ((_, _, _, _, _, (d2_eqn, d2_ineqn),
                           (c2_eqn, c2_ineqn, c2_optis, c2_suboptis)) as br2) ->
                         if br == br2 then g_acc
                         else if implies_case ~charge:(search_row_charge "abd_branches.guard_implies")
                             ~cmp_v ~cmp_w q.uni_v d_eqs d_ineqs
                             d2_eqn d2_ineqn [] []
                         then (
                           (*[* Format.printf
                             "implies-guard:@\nd_eqs=%a@\nd_ineqs=%a\
                             @\nd2_eqn=%a@\nc2_eqn=%a@\nd2_ineqn=%a\
                             @\nc2_ineqn=%a@\nc2_optis=%a\
                             @\nc2_suboptis=%a@\n%!"
                             pr_w_subst d_eqs pr_ineqs d_ineqs
                             pr_eqn d2_eqn pr_eqn c2_eqn pr_ineqn
                             d2_ineqn pr_ineqn c2_ineqn
                             pr_optis c2_optis pr_suboptis c2_suboptis; *]*)

                           c2_eqn @ g_eqn, c2_ineqn @ g_ineqn,
                           c2_optis @ g_optis, c2_suboptis @ g_suboptis)
                         else g_acc)
                       ([], [], [], []) guard_brs in
                   let eqs, _, _, _ = solve ~charge:(search_row_charge "abd_branches.prepare")
                       ~eqn:(g_eqn @ d_eqn) ~ineqn:(g_ineqn @ d_ineqn)
                       ~cmp_v ~cmp_w q.uni_v in
                   (* Inherit equations from weaker premises when a sibling
                      constrains its numeric index through a local alias. *)
                   let sample = match !affine_search with
                     | Ordinary | Observe _ -> None
                     | Recover ->
                       try let point, _, _, _ = solve ~charge:(search_row_charge "abd_branches.prepare")
                             ~eqs ~eqn:c_eqn ~cmp_v ~cmp_w q.uni_v in
                         Some point
                       with Terms.Contradiction _ -> None in
                   Some ((chi_pos, prem_suboptis, (d_eqn, d_ineqn),
                          (c_eqn, c_ineqn, c_optis, c_suboptis)),
                         (d_eqs, d_opti_eqn), sample)
                 with Terms.Contradiction _ as e ->
                   discarded := (chi_pos, d_eqs, d_ineqs,
                                 (d_eqn, d_ineqn),
                                 (c_eqn, c_ineqn, c_optis, c_suboptis))
                                :: !discarded;
                   if !nodeadcode then contr_exc := Some e;
                   None in
               (*if br = None then br
                 else (ignore (solve
                               ~eqn:(d_eqn @ c_eqn) ~ineqn:(d_ineqn @ c_ineqn)
                               ~cmp_v ~cmp_w q.uni_v); )*)
               br)
             obrs in
         if res=[] && !nodeadcode && !force_nodeadcode && !contr_exc<>None
         then (deadcode_flag := true; raise (unsome !contr_exc))
         else
           let brs_n = List.length res in
           let brs_r = ref brs_n in
           let brs_live = ref false in
           List.map (fun (br, (d_eqs, d_opti_eqn), sample) ->
               let (_, _, (d_eqn, d_ineqn), concl) = br in
               let br_prem_nonlin =
                 List.exists w_has_nonlinear d_eqn ||
                 List.exists w_has_nonlinear d_ineqn in
               let br_d_eq_adj =
                 let next_id, adj =
                   if MonMap.is_empty d_eqs then 0, VarMap.empty
                   else eqs_var_adj_acc d_eqs in
                 if d_opti_eqn = [] then adj
                 else w_list_var_adj ~init:adj ~start_id:next_id d_opti_eqn in
               let br_vs =
                 close_vs_with_adj br_d_eq_adj (fvs_sep_w_formula concl) in
               br, (br_vs, br_d_eq_adj, fvs_br_prem br,
                    br_prem_nonlin, brs_r, brs_live, brs_n, br), sample) res)
      brs in
  let brs, validate_brs, samples = split3 brs in
  let samples = map_some (fun entry -> entry) samples in
  (*[* Format.printf "NumS.abd: brs processing past merging@\n%!"; *]*)
  let validate added_vs (eqs, ineqs, optis, suboptis) =
    let chi_sb = lazy (
      local_split ~cmp_v:q.cmp_v ~bvs ~xbvs
        (unsubst eqs) (unsolve ineqs) optis suboptis) in
    let cand_vs = lazy (
      fvs_sep_w_formula (unsubst eqs, unsolve ineqs, optis, suboptis)) in
    let eqs_has_nonlin = lazy (
      MonMap.exists (fun m rhs -> Mon.is_nonlin m || w_has_nonlinear rhs) eqs) in
    let non_eq_state = lazy (
      if MonMap.is_empty ineqs && optis = [] && suboptis = [] then
        VarSet.empty, false
      else
        let vs =
          MonMap.fold (fun m (wl, wr) acc ->
              let acc = VarSet.union (Mon.vars m) acc in
              let add_af af a =
                CombMap.fold (fun mons _ a ->
                    List.fold_left (fun a (m', _) ->
                        VarSet.union (Mon.vars m') a) a mons) af a in
              add_af wr (add_af wl acc))
            ineqs VarSet.empty in
        let vs = List.fold_left (fun acc p -> VarSet.union (fvs_2w p) acc) vs optis in
        let vs = List.fold_left (fun acc p -> VarSet.union (fvs_2w p) acc) vs suboptis in
        let hits_key = VarSet.exists (fun v -> MonMap.mem [v] eqs) vs in
        vs, hits_key) in
    (* Under [nodeadcode], a branch entered solely for premise liveness needs
       only rational satisfiability of [cand /\ premise]. When [eqs] and the
       premise are linear and [eqs] is reduced, keys outside
       [br_prem_vs U non_eq_vs] never constrain the premise, and any remaining
       equation with a unique free RHS variable outside [br_prem_vs U non_eq_vs]
       peels away without changing satisfiability. Returns [None] when the
       premise is guaranteed live, or [Some eqs_sub] with the reduced equations
       to solve. *)
    let prem_check_eqs br_prem_vs br_prem_nonlin =
      if br_prem_nonlin || Lazy.force eqs_has_nonlin then
        if VarSet.exists (fun v -> VarSet.mem v br_prem_vs) (Lazy.force cand_vs)
        then Some eqs else None
      else
        let non_eq_vs, non_eq_hits_key = Lazy.force non_eq_state in
        if non_eq_hits_key then
          if VarSet.exists (fun v -> VarSet.mem v br_prem_vs) (Lazy.force cand_vs)
          then Some eqs else None
        else
          let exception Unreduced in
          try
            let rel_eqs =
              VarSet.fold (fun v acc ->
                  let key = [v] in
                  match MonMap.find_opt key eqs with
                  | None -> acc
                  | Some (rhs, _, _ as w) ->
                    let free_rhs =
                      List.fold_left (fun s (m, k) ->
                          if MonMap.mem m eqs then raise Unreduced;
                          match m with
                          | [u] when k <>/ !/0 &&
                                     not (VarSet.mem u br_prem_vs) &&
                                     not (VarSet.mem u non_eq_vs) ->
                            VarSet.add u s
                          | _ -> s) VarSet.empty rhs in
                    (key, w, free_rhs) :: acc) br_prem_vs [] in
            let rec peel rem =
              match rem with
              | [] -> []
              | _ ->
                let seen1 = ref VarSet.empty and seen2 = ref VarSet.empty in
                List.iter (fun (_, _, fs) ->
                    VarSet.iter (fun u ->
                        if VarSet.mem u !seen1 then seen2 := VarSet.add u !seen2
                        else seen1 := VarSet.add u !seen1) fs) rem;
                let unique = VarSet.diff !seen1 !seen2 in
                if VarSet.is_empty unique then rem
                else
                  let next = List.filter (fun (_, _, fs) ->
                      not (VarSet.exists (fun u -> VarSet.mem u unique) fs)) rem in
                  if List.length next = List.length rem then rem
                  else peel next in
            let rem = peel rel_eqs in
            if rem = [] &&
               (VarSet.is_empty non_eq_vs ||
                not (VarSet.exists (fun v -> VarSet.mem v non_eq_vs) br_prem_vs))
            then None
            else
              let eqs_sub =
                List.fold_left (fun acc (k, w, _) -> MonMap.add k w acc)
                  MonMap.empty rem in
              Some eqs_sub
          with Unreduced ->
            if VarSet.exists (fun v -> VarSet.mem v br_prem_vs) (Lazy.force cand_vs)
            then Some eqs else None in
    (*[* Format.printf
      "NumS.abd-validate:@ eqs=%a@ ineqs=%a@ optis=%a@ suboptis=%a@ \
       @\n%!"
      pr_w_subst eqs pr_ineqs ineqs pr_optis optis pr_suboptis suboptis; *]*)
    (* TODO: introduce use-site substitutions *)
    let cand_eq_adj = eqs_var_adj eqs in
    let cand_added_vs = close_vs_with_adj cand_eq_adj added_vs in
    let reset_brs () =
      List.iter (fun (_, _, _, _, brs_r, brs_live, brs_n, _) ->
          brs_r := brs_n; brs_live := false) validate_brs in
    try
      List.iter
        (fun (br_vs, br_d_eq_adj, br_prem_vs, br_prem_nonlin,
              brs_r, brs_live, (_ (*[* as brs_n *]*)),
              (chi_pos, _, (d_eqn, d_ineqn),
               (c_eqn, c_ineqn, c_optis, c_suboptis))) ->
          let touches_concl =
            varset_intersects cand_added_vs br_vs ||
            (not (VarMap.is_empty cand_eq_adj) &&
             not (VarMap.is_empty br_d_eq_adj) &&
             VarSet.exists (fun v -> VarMap.mem v br_d_eq_adj) cand_added_vs &&
             varset_intersects
               (close_vs_with_two_adjs br_d_eq_adj cand_eq_adj cand_added_vs)
               br_vs) in
          if !verif_all_brs || chi_pos <> [] || touches_concl then (
            let prem_state =
              (*[* Format.printf
                "NumS.abd-validate: brs_r=%d; brs_n=%d\
                 @\nd_eqn=%a@\nc_eqn=%a@\nd_ineqn=%a@\nc_ineqn=%a\
                 @\nc_optis=%a@\nc_suboptis=%a@\n%!" !brs_r brs_n
                pr_eqn d_eqn pr_eqn c_eqn pr_ineqn d_ineqn pr_ineqn c_ineqn
                pr_optis c_optis pr_suboptis c_suboptis; *]*)
              try
                Right (solve ~charge:(search_row_charge "abd_branches.validate")
                         ~eqs ~ineqs ~optis ~suboptis
                         ~eqn:d_eqn ~ineqn:d_ineqn ~cmp_v ~cmp_w q.uni_v)
              with Terms.Contradiction _ as e -> Left e in
            match prem_state with
            | Right (eqs,ineqs,optis,suboptis) ->
                brs_live := true;
                (*[* Format.printf
                  "v_eqs=%a@\nv_ineqs=%a@\nv_optis=%a@\nv_suboptis=%a@\n%!"
                  pr_w_subst eqs pr_ineqs ineqs pr_optis optis
                  pr_suboptis suboptis; *]*)
              let u_eqn, u_ineqn, u_optis, u_suboptis as u =
                if chi_pos = [] then [], [], [], []
                else subst_chi ~cmp_v (Lazy.force chi_sb) chi_pos in
              (*[* Format.printf
                "brc_eqn=%a@\nbrc_ineqn=%a@\nbrc_optis=%a@\n\
                 brc_suboptis=%a@\n%!"
                pr_eqn (u_eqn @ c_eqn) pr_ineqn (u_ineqn @ c_ineqn)
                pr_optis (u_optis @ c_optis)
                pr_suboptis (suboptis @ u_suboptis @ c_suboptis); *]*)
              if !verif_all_brs || touches_concl ||
                 (let u_vs = fvs_sep_w_formula u in
                  not (VarSet.is_empty u_vs) &&
                  (varset_intersects u_vs br_vs ||
                   (not (MonMap.is_empty eqs) &&
                    varset_intersects
                      (close_vs_with_adj (eqs_var_adj eqs) u_vs) br_vs)))
              then (
                try
                  let (*[* br_eqs,br_ineqs,br_optis,br_suboptis *]*) _ =
                    solve ~charge:(search_row_charge "abd_branches.validate") ~eqs ~ineqs
                      ~eqn:(u_eqn @ c_eqn) ~ineqn:(u_ineqn @ c_ineqn)
                      ~optis:(optis @ u_optis @ c_optis)
                      ~suboptis:(suboptis @ u_suboptis @ c_suboptis)
                      ~cmp_v ~cmp_w q.uni_v in
                  (*[* Format.printf
                    "br_eqs=%a@\nbr_ineqs=%a@\nbr_optis=%a@\nbr_suboptis=%a@\n%!"
                    pr_w_subst br_eqs pr_ineqs br_ineqs pr_optis br_optis
                    pr_suboptis br_suboptis; *]*)
                  ()
                with Terms.Contradiction _ as e ->
                  (* Under [-allow_dead_code], an unreachable premise hidden
                     behind remaining extrema does not require a consistent
                     conclusion. *)
                  if !nodeadcode || (optis = [] && suboptis = []) ||
                     (try
                        exists_linear_case
                          ~charge:(search_row_charge "abd_branches.validate")
                          ~cmp_v ~cmp_w q.uni_v (fun _ _ -> true)
                          eqs ineqs
                          (choice_arms ~cmp_v ~intro_cho_ineq:false optis suboptis)
                      with Projection_limit -> true)
                  then raise e)
            | Left e ->
              if !nodeadcode then (
                decr brs_r;
                if !brs_r <= 0 then (deadcode_flag := true; raise e)))
          else if !nodeadcode && not !brs_live then (
            match prem_check_eqs br_prem_vs br_prem_nonlin with
            | None -> brs_live := true
            | Some eqs_sub ->
              (try
                 ignore (solve ~charge:(search_row_charge "abd_branches.validate")
                           ~eqs:eqs_sub ~ineqs ~optis ~suboptis
                           ~eqn:d_eqn ~ineqn:d_ineqn ~cmp_v ~cmp_w q.uni_v);
                 brs_live := true
               with Terms.Contradiction _ as e ->
                 decr brs_r;
                 if !brs_r <= 0 then (deadcode_flag := true; raise e))))
        validate_brs;
      (*[* Format.printf "NumS.abd-validate: passed@\n%!"; *]*)
      reset_brs ()
    with e ->
      reset_brs ();
      raise e in
  (* Under the answer, a discarded case is dead (its premise is
     contradictory) or its conclusion follows from its premise. The premise
     keeps the bounds its normalization found. *)
  let check_discarded (eqs, ineqs, optis, suboptis) =
    let chi_sb = local_split ~cmp_v:q.cmp_v ~bvs ~xbvs
        (unsubst eqs) (unsolve ineqs) optis suboptis in
    List.iter
      (fun (chi_pos, d_eqs, d_ineqs, (d_eqn, d_ineqn),
            (c_eqn, c_ineqn, c_optis, c_suboptis)) ->
         match solve ~charge:(search_row_charge "abd_branches.check_discarded")
                 ~eqs ~ineqs ~optis ~suboptis
                 ~eqn:(unsubst d_eqs @ d_eqn)
                 ~ineqn:(unsolve d_ineqs @ d_ineqn)
                 ~cmp_v ~cmp_w q.uni_v with
         | exception Terms.Contradiction _ -> ()
         | eqs, ineqs, optis, suboptis ->
           let u_eqn, u_ineqn, u_optis, u_suboptis =
             subst_chi ~cmp_v chi_sb chi_pos in
           let c_eqn = u_eqn @ c_eqn and c_ineqn = u_ineqn @ c_ineqn in
           if not (search_implies ~round_int "abd_branches.discarded_implies" ~cmp_v ~cmp_w q.uni_v
                     eqs ineqs optis suboptis
                     c_eqn c_ineqn (u_optis @ c_optis)
                     (u_suboptis @ c_suboptis))
           then raise (Terms.Contradiction
                         (Num_sort, "A branch discarded as dead code \
                                     is live and fails its requirement",
                          None, eqineq_loc_union (c_eqn, c_ineqn))))
      (List.rev !discarded) in
  let validation =
    map_some
      (fun (br_vs, _, _, _, brs_r, _, brs_n,
            (chi_pos, _,
             (d_eqn, d_ineqn),
             (c_eqn, c_ineqn, c_optis, c_suboptis))) ->
         try
           let (eqs, ineqs, _, _ as prem) =
             solve ~charge:(search_row_charge "abd_branches.validation")
               ~eqn:d_eqn ~ineqn:d_ineqn ~cmp_v ~cmp_w q.uni_v in
           let prem_n_concl = solve ~charge:(search_row_charge "abd_branches.validation")
               ~eqs ~ineqs
               ~eqn:c_eqn ~ineqn:c_ineqn ~optis:c_optis ~suboptis:c_suboptis
               ~cmp_v ~cmp_w q.uni_v in
           Some (br_vs, ((brs_r, brs_n), chi_pos, prem, prem_n_concl))
         with Terms.Contradiction _ -> None)
      validate_brs in
  (*[* Format.printf
    "validation:@ %a@\n%!"
    (pr_line_list "| "
       (fun ppf (_, (_, _, _, s)) -> pr_state ppf s)) validation; *]*)
  (* We currently do not make use of negative constraints. *)
  let neg_validate _ = 0 in
  let shared_br_vars =
    let fvs_of_br (_, _, (d_eqn, d_ineqn), (c_eqn, c_ineqn, c_optis, c_suboptis)) =
      VarSet.union
        (vars_of_map fvs_w (d_eqn @ d_ineqn @ c_eqn @ c_ineqn))
        (vars_of_map fvs_2w (c_optis @ c_suboptis)) in
    let seen = ref VarSet.empty and shared = ref VarSet.empty in
    let add_vs vs =
      VarSet.iter (fun v ->
          if VarSet.mem v !seen then shared := VarSet.add v !shared
          else seen := VarSet.add v !seen) vs in
    List.iter (fun br -> add_vs (fvs_of_br br)) brs;
    !shared in
  let brs = List.map
      (fun (_, prem_suboptis, prem, concl) -> prem_suboptis, prem, concl)
      brs in
  let brs = List.stable_sort
      (fun (_,(pe1,pi1),_) (_,(pe2,pi2),_) ->
         (List.length pe1 + List.length pi1) -
           (List.length pe2 + List.length pi2))
      brs in
  (* An extremum can use the witness equations in the same conclusion.
     Establish those equations first, then use them at the same witnesses.
     Validation still sees the original branch and its liveness obligation.
     The caller sets [split] to ask for the split, and finds it set
     afterwards only when some branch was split. *)
  let brs, unsplit_of_id =
    if not want_split then brs, Hashtbl.create 0 else
    let unsplit_tbl = Hashtbl.create (List.length brs) in
    let idx = ref 0 in
    let split_brs = concat_map (fun ((pairs, (prem_eqs, prem_ineqs),
                                      (eqs, ineqs, optis, suboptis)) as branch) ->
        if eqs = [] || (optis = [] && suboptis = []) then (
          incr idx;
          [branch])
        else (
          let eq_id = !idx in
          incr idx;
          let ext_id = !idx in
          incr idx;
          Hashtbl.replace unsplit_tbl eq_id branch;
          Hashtbl.replace unsplit_tbl ext_id branch;
          [pairs, (prem_eqs, prem_ineqs), (eqs, [], [], []);
           pairs, (eqs @ prem_eqs, prem_ineqs), ([], ineqs, optis, suboptis)]))
        brs in
    split := List.length split_brs > List.length brs;
    split_brs, unsplit_tbl in
  (*[* Format.printf "NumS.abd: split-brs=@\n| %a@\n%!"
    (pr_line_list "| " pr_sep_br) brs;
   *]*)
  let discard =
    List.map (split_flatten ~cmp_v) discard in
  let brs = List.mapi (fun id br -> id, br) brs in
  let branch_source_extrema =
    map_some (fun (id, (_, (d_eqn, d_ineqn), (c_eqn, _, c_optis, c_suboptis))) ->
        if c_optis = [] && c_suboptis = [] then None
        else
          let live_optis, live_suboptis =
            if d_eqn = [] && d_ineqn = [] then c_optis, c_suboptis
            else
              match
                solve ~charge:(search_row_charge "abd_branches.prepare")
                  ~eqn:d_eqn ~ineqn:d_ineqn ~cmp_v ~cmp_w q.uni_v
              with
              | exception Terms.Contradiction _ -> [], []
              | exception Projection_limit -> c_optis, c_suboptis
              | p_eqs, p_ineqs, _, _ ->
                let undischarged is_opti pair =
                  try
                    not (implies_case ~round_int
                           ~charge:(search_row_charge "abd_branches.prepare")
                           ~cmp_v ~cmp_w q.uni_v p_eqs p_ineqs [] []
                           (if is_opti then [pair] else [])
                           (if is_opti then [] else [pair]))
                  with Projection_limit -> true in
                List.filter (undischarged true) c_optis,
                List.filter (undischarged false) c_suboptis in
          let pairs = live_optis @ live_suboptis in
          if pairs = [] then None
          else
            let rev_sb =
              if d_eqn = [] then MonMap.empty
              else
                try revert_uni ~cmp_v ~cmp_w ~uni_v:q.uni_v ~bvs d_eqn
                with Terms.Contradiction _ -> MonMap.empty in
            let pairs =
              if MonMap.is_empty rev_sb then pairs
              else List.map (subst_if_qv_2w ~uni_v:q.uni_v ~bvs ~cmp_v rev_sb) pairs in
            let eqns = c_eqn @ d_eqn in
            let eqns =
              if MonMap.is_empty rev_sb then eqns
              else List.filter (not % zero_p) (List.map (subst_w ~cmp_v rev_sb) eqns) in
            let sb0 =
              if eqns = [] then MonMap.empty
              else
                try
                  let sb, _, _, _ =
                    solve ~charge:(search_row_charge "abd_branches.prepare")
                      ~eqn:eqns ~cmp_v ~cmp_w q.uni_v in
                  sb
                with Terms.Contradiction _ | Projection_limit -> MonMap.empty in
            Some (id, eqns, sb0, pairs))
      brs in
  (* When [abd_simple] hits its step limit after rejecting dead-code
     candidates, check whether some single-case validated branch [j] forces
     every point of [j]'s premise into [br] (with integer witnesses for [br]'s
     hidden variables) while contradicting [br]'s linear conclusion. When that
     holds, no live-arm precondition can satisfy [br] while keeping [j] live
     at any step budget. *)
  let strict_deadcode_unsat (_, (_, (d_eqn, d_ineqn), (c_eqn, c_ineqn, _, _))) =
    if List.exists w_has_nonlinear d_eqn || List.exists w_has_nonlinear d_ineqn
       || List.exists w_has_nonlinear c_eqn || List.exists w_has_nonlinear c_ineqn
    then false
    else
      let charge = search_row_charge "abd_simple.deadcode_check" in
      let p_vs = vars_of_map fvs_w (d_eqn @ d_ineqn)
      and br_vs = vars_of_map fvs_w (d_eqn @ d_ineqn @ c_eqn @ c_ineqn) in
      let int_rhs (vs, c, _) =
        is_integer_num c &&
        List.for_all (fun (m, k) -> Mon.degree m <= 1 && is_integer_num k) vs in
      let check_branch (_, _, j_prem_vs, j_prem_nonlin, _, _, brs_n,
                        (_, _, (jd_eqn, jd_ineqn), _)) =
        if brs_n <> 1 || j_prem_nonlin then false
        else
          let keep_vs = VarSet.union bvs j_prem_vs in
          let p_hidden = VarSet.diff p_vs keep_vs
          and hidden = VarSet.diff br_vs keep_vs in
          (* Only eliminate hidden universals from [br]'s premise: an answer
             [Φ] cannot mention them, so [Φ] cannot falsify their witness. *)
          if not (VarSet.for_all q.uni_v p_hidden) then false
          else
          let elim_cmp_v x y =
            match VarSet.mem x hidden, VarSet.mem y hidden with
            | true, false -> -1 | false, true -> 1 | _ -> compare x y in
          let elim_cmp_w = order_rows elim_cmp_v in
          let visible m _ = not (mon_has_any hidden m) in
          let p_eqs, p_ineqs, _, _ =
            solve ~charge ~eqn:d_eqn ~ineqn:d_ineqn
              ~cmp_v:elim_cmp_v ~cmp_w:elim_cmp_w (fun _ -> false) in
          let exact_witness =
            VarSet.for_all (fun h ->
                match MonMap.find_opt [h] p_eqs with
                | Some rhs -> int_rhs rhs
                | None ->
                  match MonMap.find_opt [h] p_ineqs with
                  | None -> true
                  | Some (wl, wr) -> CombMap.is_empty wl || CombMap.is_empty wr)
              p_hidden in
          if not exact_witness then false
          else
            let p_vis_eqn = unsubst (MonMap.filter visible p_eqs)
            and p_vis_ineqn = unsolve (MonMap.filter visible p_ineqs) in
            let pc_vis_eqn, pc_vis_ineqn =
              try
                let pc_eqs, pc_ineqs, _, _ =
                  solve ~charge ~eqn:(d_eqn @ c_eqn) ~ineqn:(d_ineqn @ c_ineqn)
                    ~cmp_v:elim_cmp_v ~cmp_w:elim_cmp_w (fun _ -> false) in
                unsubst (MonMap.filter visible pc_eqs),
                unsolve (MonMap.filter visible pc_ineqs)
              with Terms.Contradiction _ ->
                [([], !/1, dummy_loc)], [] in
            let j_eqs, j_ineqs, _, _ =
              solve ~charge ~eqn:jd_eqn ~ineqn:jd_ineqn
                ~cmp_v ~cmp_w q.uni_v in
            implies_case ~charge ~cmp_v ~cmp_w q.uni_v
              j_eqs j_ineqs p_vis_eqn p_vis_ineqn [] [] &&
            (try
               ignore (solve ~charge ~eqs:j_eqs ~ineqs:j_ineqs
                         ~eqn:pc_vis_eqn ~ineqn:pc_vis_ineqn
                         ~cmp_v ~cmp_w q.uni_v);
               false
             with Terms.Contradiction _ -> true) in
      try
        List.exists (fun vbr ->
            try check_branch vbr with Terms.Contradiction _ -> false)
          validate_brs
      with
      | Projection_limit | Guard_search_limit _ -> false
      | Failure msg when msg = "int_of_big_int" -> false in
  let probe_joint f =
    (* Isolate [Joint.abd]'s diagnostic probes from any outer retry-pool fuel,
       guarded-search work budget, and search trace so a probe cannot exhaust
       or pollute an enclosing search while keeping its own step/candidate/row
       caps. *)
    let saved_rf = !retry_fuel
    and saved_gb = !active_guard_budget in
    Fun.protect ~finally:(fun () ->
        retry_fuel := saved_rf;
        active_guard_budget := saved_gb) (fun () ->
        retry_fuel := None;
        active_guard_budget := None;
        fst (Trace.capture ~search:false ~answers:false f)) in
  let probe_br ((id, _) as br) =
    match Hashtbl.find_opt unsplit_of_id id with
    | Some orig -> id, orig
    | None -> br in
  (* Enforced branches with an empty premise and pure-equation conclusion
     impose those equations on every valid answer. Seed [Joint.abd]'s failure
     probe with them when they share a variable with the probed branch, so a
     branch contradicting a sibling only through a forced alias is still
     recognized as unsolvable without changing the main search loop. *)
  let probe_acc =
    let raw =
      concat_map (fun (_, (_, (d_eqn, d_ineqn), (c_eqn, c_ineqn, c_optis, c_suboptis))) ->
          if d_eqn = [] && d_ineqn = [] && c_eqn <> []
             && c_ineqn = [] && c_optis = [] && c_suboptis = []
             && List.for_all (fun w ->
                    not (w_has_nonlinear w) &&
                    no_scope_viol ~cmp_v:q.cmp_v ~upward_of ~bvs w &&
                    not (crosses_xparams ~cmp_v:q.cmp_v ~bvs (VarSet.inter bvs (fvs_w w))))
                  c_eqn
          then c_eqn
          else [])
        brs in
    if raw = [] then None
    else
      try
        let (u_eqs, _, _, _), _, _, _, _ =
          solve_scoped ~use_quants:(Fail_viol bvs)
            ~charge:(search_row_charge "abd_branches.prepare")
            ~eqs:MonMap.empty ~ineqs:MonMap.empty ~optis:[] ~suboptis:[]
            ~eqn:raw ~cmp_v ~cmp_w q.uni_v in
        if MonMap.is_empty u_eqs then None
        else
          let u_vs = vars_of_map fvs_w (unsubst u_eqs) in
          let seeded = ((u_eqs, MonMap.empty, [], []), [], [], Ints.empty) in
          Some (fun (_, (_, (d_eqn, d_ineqn), (c_eqn, c_ineqn, c_optis, c_suboptis))) ->
              let br_vs =
                VarSet.union
                  (vars_of_map fvs_w (d_eqn @ d_ineqn @ c_eqn @ c_ineqn))
                  (vars_of_map fvs_2w (c_optis @ c_suboptis)) in
              if VarSet.exists (fun v -> VarSet.mem v u_vs) br_vs
              then Some seeded else None)
      with Terms.Contradiction _ | Projection_limit -> None in
  let saved_deadcode = !deadcode_flag in
  let ans =
    NumAbd.extract_ans
      (JCA.abd ~probe:probe_joint ~probe_br ?probe_acc
         {deadcode_unsat = strict_deadcode_unsat;
          round_int; samples; shared_br_vars; cmp_v; cmp_w; NumAbd.qcmp_v = q.cmp_v; orig_ren; b_of_v;
          upward_of; uni_v = q.uni_v; bvs; xbvs; nonparam_vars; branch_source_extrema}
         ~discard validation ~validate ~neg_validate
         ((MonMap.empty, MonMap.empty, [], []), [], [], Ints.empty) brs) in
  deadcode_flag := saved_deadcode;
  let ans = match caller_checks, ans with
    | Some checks, (_, _, _, _::_) when Strategy.on Strategy.recover_caller ->
        recover_caller_bound q ~cmp_v ~cmp_w ~bvs ~upward_of ~validate ~calls checks ans
    | _ -> ans in
  match check_discarded ans with
  | () -> [], ans_to_num_formula ans
  | exception (Terms.Contradiction _ as e)
    when discard_dead && Strategy.on Strategy.keep_discarded_retry ->
    (* Another answer may make the discarded cases dead: under default flags,
       shared split cases can discard each other on pass 1 and the retry kills
       them while a sibling split arm stays live. Search again with them kept,
       within the candidate budget of a retry, and report this failure if that
       search fails too. *)
    let timed_out = !abd_timeout_flag and exhausted = !abd_candidates_flag
    and failed = !abd_fail_flag in
    let restore () =
      abd_timeout_flag := timed_out;
      abd_candidates_flag := exhausted;
      abd_fail_flag := failed in
    match
      with_retry_pool ~kind:"keep-dead" ~limit:!abd_timeout_count (fun () ->
          let inner_split = ref want_split in
          let ans = abd_branches ~discard_dead:false ~round_int ~kept_dead
            ~kept_dead_budget ~split:inner_split fixed_for
            q ~bvs ~xbvs ~orig_ren ~b_of_v ~upward_of ~nonparam_vars
            ~discard:discard0 ?caller_checks brs0 in
          split := !inner_split;
          kept_dead := true;
          kept_dead_budget := retry_pool_usage ();
          ans)
    with
    | Some ans -> ans
    | None -> restore (); raise e
    | exception Retry_exhausted -> restore (); raise Retry_exhausted
    | exception (Terms.Contradiction _ | Terms.Suspect _ | Terms.NoAnswer _
                 | Projection_limit) ->
      restore (); raise e


let i2f = float_of_int

let expand_eqineqs eqs ineqs =
  let ans = List.map (expand_atom true) (unsubst eqs) in
  ans @ List.map (expand_atom false) (unsolve ineqs)



(* [atomic_impl a b] means [a] is stronger than [b], or equal in
   strength unless [a] is [Opti_w] -- prune opti atoms as side effect. *)
let atomic_impl ~cmp_v a b =
  (* On the face w = 0, a constant upper bound on w + arm also
     bounds arm. Either arm suffices for a subopti. *)
  let on_zero w arm = taut_w false (sum_w ~cmp_v w arm) in
  match a, b with
  | Eq_w w1, Eq_w w2
    -> equal_w ~cmp_v w1 w2
  | Leq_w _, Eq_w _ -> false
  | (Eq_w w1 | Leq_w w1), Leq_w w2 ->
    taut_w false (diff ~cmp_v w2 w1)
  | (Eq_w w3 | Leq_w w3), Opti_w (w1, w2) when zero_p w2 ->
    taut_w false (diff ~cmp_v w1 w3)
  | (Eq_w w3 | Leq_w w3), Opti_w (w1, w2) when zero_p w1 ->
    taut_w false (diff ~cmp_v w2 w3)
  | Eq_w w3, Opti_w (w1, w2) ->
    (* We cannot actually eliminate `opti` of distinct arguments -- it
       requires more than just an equality. *)
    equal_w ~cmp_v w1 w2 && equal_w ~cmp_v w1 w3
  | Opti_w (w1, w2), Leq_w w3 ->
    taut_w false (diff ~cmp_v w3 w1) || taut_w false (diff ~cmp_v w3 w2) ||
    (* Below, just one of the things that can be done with two equations,
       but even this is seldom useful. *)
    taut_w false (diff ~cmp_v w3 (sum_w ~cmp_v w1 w2))
  | Leq_w _, Opti_w _ -> false
  | Opti_w _, Eq_w _ -> false
  | Opti_w (w1, w2), Opti_w (w3, w4) ->
    (equal_w ~cmp_v w1 w3 && equal_w ~cmp_v w2 w4) ||
    (equal_w ~cmp_v w2 w3 && equal_w ~cmp_v w1 w4)
  | Leq_w w1, Subopti_w (w2, w3) ->
    taut_w false (diff ~cmp_v w2 w1) ||
    taut_w false (diff ~cmp_v w3 w1)
  | Eq_w w1, Subopti_w (w2, w3) ->
    taut_w false (diff ~cmp_v w2 w1) ||
    taut_w false (diff ~cmp_v w3 w1) ||
    on_zero w1 w2 || on_zero w1 w3
  | Opti_w (w1, w2), Subopti_w (w3, w4) ->
    let res =
      taut_w false (diff ~cmp_v w3 w1) ||
      taut_w false (diff ~cmp_v w4 w1) ||
      taut_w false (diff ~cmp_v w3 w2) ||
      taut_w false (diff ~cmp_v w4 w2) ||
      ((on_zero w1 w3 || on_zero w1 w4) &&
       (on_zero w2 w3 || on_zero w2 w4)) in
    (*[* Format.printf
      "implies-opt-subopti: w1=%a;@ w1=%a;@ w1=%a;@ w1=%a;@ \
       w3-w1=%a;@ w4-w1=%a;@ w3-w2=%a;@ w4-w2=%a@ res=%b@\n%!"
      pr_w w1 pr_w w2 pr_w w3 pr_w w4
      pr_w (diff ~cmp_v w3 w1) pr_w (diff ~cmp_v w4 w1)
      pr_w (diff ~cmp_v w3 w2) pr_w (diff ~cmp_v w4 w2) res; *]*)
    res
  | Subopti_w (w1, w2), Subopti_w (w3, w4) ->
    (taut_w false (diff ~cmp_v w3 w1) ||
     taut_w false (diff ~cmp_v w4 w1)) &&
    (taut_w false (diff ~cmp_v w3 w2) ||
     taut_w false (diff ~cmp_v w4 w2))
  | Subopti_w _, (Eq_w _ | Leq_w _ | Opti_w _) -> false

(* Prune atoms implied by other atoms -- only single
   other atoms are considered. *)
let prune_single_redund ~cmp_v guard_cnj cnj =
  let rec aux pareto = function
    | [] -> pareto
    | a::cnj ->
      let cnj = List.filter (not % atomic_impl ~cmp_v a) cnj in
      if List.exists (fun b -> atomic_impl ~cmp_v b a) cnj
          || List.exists (fun b -> atomic_impl ~cmp_v b a) guard_cnj
      then aux pareto cnj
      else aux (a::pareto) cnj in
  aux [] cnj

(* Dismisses contradictions. FIXME: should? *)
let project ~cmp_v ~cmp_w ineqs ineqn =
  let rec proj ineqs ineqn =
    match ineqn with
    | [] -> ineqs
    | ([], cst, _)::ineqn -> proj ineqs ineqn
    | ((m,k)::vars, cst, loc)::ineqn ->
      let left, right =
        try MonMap.find m ineqs
        with Not_found -> affine_empty, affine_empty in
      let ineq_l, ineq_r, more_ineqn = 
        let ohs = mult (!/(-1) // k) (vars, cst, loc) in
        if k >/ !/0
        then
          [], [ohs],
          affine_map_to_list (fun lhs -> diff ~cmp_v lhs ohs) left
        else
          [ohs], [],
          affine_map_to_list (fun rhs -> diff ~cmp_v ohs rhs) right
      in
      let more_ineqn = List.filter
        (function
        | [], cst, _ -> false
        | _ -> true)
        more_ineqn in
      let ineqn =
        merge cmp_w (List.sort cmp_w more_ineqn) ineqn in
      let ineqs =
        MonMap.add m
          (add_to_affine ~is_lhs:true ineq_l left,
           add_to_affine ~is_lhs:false ineq_r right) ineqs in
      proj ineqs ineqn in
  proj ineqs ineqn

exception Not_satisfiable

let strict_sat ~cmp_v ~cmp_w (ineqs : ineqs) ~strict:ineq ineqn =
  let rec proj strict ineqs ineqn =
    match ineqn with
    | [] -> ineqs
    | ([], cst, _)::ineqn when strict && cst </ !/0 ->
      proj true ineqs ineqn
    | ([], cst, _)::ineqn when not strict && cst <=/ !/0 ->
      proj false ineqs ineqn
    | ([], cst, loc)::_ ->
      raise Not_satisfiable
    | ((m,k)::vars, cst, loc)::ineqn ->
      let left, right =
        try MonMap.find m ineqs
        with Not_found -> affine_empty, affine_empty in
      let ohs = mult (!/(-1) // k) (vars, cst, loc) in
      let ineq_l, ineq_r, more_ineqn = 
        if k >/ !/0
        then
          (if not strict && affine_mem ~is_lhs:false ohs right
           then [], [], []
           else [], [ohs],
                affine_map_to_list (fun lhs -> diff ~cmp_v lhs ohs) left)
        else
          (if not strict && affine_mem ~is_lhs:true ohs left
           then [], [], []
           else [ohs], [],
                affine_map_to_list (fun rhs -> diff ~cmp_v ohs rhs) right)
      in
      let more_ineqn = List.filter
        (function
          | ([], cst, _) when strict && cst </ !/0 -> false
          | ([], cst, _) when not strict && cst <=/ !/0 -> false
          | [], cst, loc -> raise Not_satisfiable
          | w -> true)
        more_ineqn in
      let ineqn =
        merge cmp_w (List.sort cmp_w more_ineqn) ineqn in
      let ineqs =
        MonMap.add m
          (add_to_affine ~is_lhs:true ineq_l left,
           add_to_affine ~is_lhs:false ineq_r right)
          ineqs in
      proj strict ineqs ineqn in
  let res =
    try
      ignore (proj true (proj false ineqs ineqn) [ineq]);
      true
    with Not_satisfiable -> false in
  res

let sorted_strict_sat ~cmp_v ~cmp_w ineqs ~strict:((vars,_,_) as row) ineqn =
  (* The rational search can still use bounds that integer pruning would
     discard. Only the explicit weakening heuristic takes a unit step. *)
  let row =
    if !strong_int_pruning && List.for_all (fun (m,_) -> Mon.is_int m) vars then
      let vars,cst,loc = norm_by_lcd row in
      vars,cst +/ !/1,loc
    else row in
  strict_sat ~cmp_v ~cmp_w ineqs ~strict:row ineqn

(* Checks redundancy with respect to all past and remaining inequalities. *)
let keep_nonredund ~cmp_v ~cmp_w ~check ineqs l =
  (*[* Format.printf
    "NumS.keep_nonredund: ineqs=@ %a@\nl=@ %a@\n%!"
     pr_ineqs ineqs pr_ineqn l; *]*)    
  let rec loop ineqs acc drop = function
    | [] -> ineqs, acc, drop
    | a::l ->
      (*[* Format.printf
        "NumS.keep_nonredund: a=@ %a@\nacc=@ %a@\ndrop=@ %a@\n%!"
        pr_ineq a pr_ineqn acc pr_ineqn drop; *]*)    
      if check ineqs ~strict:(mult !/(-1) a) l
      then loop (project ~cmp_v ~cmp_w ineqs [a]) (a::acc) drop l
      else loop ineqs acc (a::drop) l in
  (*[* let (_, ineq_res, _ as res) = *]*) loop ineqs [] [] l (*[* in
  Format.printf
    "NumS.keep_nonredund: res=@ %a@\n%!" pr_ineqn ineq_res;
  res *]*)

(* Checks redundancy of suboptis with respect to optis and all past
   and remaining suboptis. Returns implicit inequalities and remaining
   suboptis. *)
let keep_nonredund_subopti ~cmp_v ~cmp_w ineqs optis suboptis =
  (*[* Format.printf
    "NumS.keep_nonredund-subopti: ineqs=@ %a@\noptis=@ %a@\nsuboptis=@ %a@\n%!"
    pr_ineqs ineqs pr_optis optis pr_suboptis suboptis; *]*)    
  let opti_subopti =
    case_split "prune_redund.suboptis" ~cmp_v ~intro_cho_ineq:false optis suboptis in
  let rec loop cho acc implicit drop =
    function
    | [] -> acc, implicit, drop
    | (w1, w2 as a)::suboptis
      when List.memq a acc ||
           List.mem_assq w1 implicit || List.mem_assq w2 implicit ->
      loop cho acc implicit drop suboptis
    | (([], _, _), _)::suboptis
    | (_, ([], _, _))::suboptis ->
      loop cho acc implicit drop suboptis
    | pair::rest when direct_opti pair = None ->
      loop cho (pair::acc) implicit drop rest
    | (w1, w2 as a)::suboptis ->
      let o_ineqn, dsj_pair = partition_map
          (function
            | Leq_w w when w == w1 -> Right (w1, w2)
            | Leq_w w when w == w2 -> Right (w2, w1)
            | Leq_w w when List.memq w drop -> Left []
            | Leq_w w -> Left [w]
            | Eq_w w -> Left [w; mult !/(-1) w]
            | _ -> Left [])
          cho in
      let dsj1, dsj2 as dsj_pair =
        match dsj_pair with [dsj1, dsj2] -> dsj1, dsj2 | _ -> assert false in
      let o_ineqn = List.concat o_ineqn in
      let o_case = diff ~cmp_v dsj1 dsj2 in
      let o_ineqn = o_case::o_ineqn in
      let res =
        sorted_strict_sat ~cmp_v ~cmp_w ineqs ~strict:(mult !/(-1) dsj1) o_ineqn in
      (*[* Format.printf
        "NumS.keep_nonredund-subopti: a=%a@ keep=%b@ strict=%a@ \
         +ineqn=%a@\n%!"
        pr_subopti a res pr_ineq dsj1 pr_ineqn o_ineqn; *]*)
      if not res
      then
        loop cho acc implicit (w1::w2::drop) suboptis
      else if not (sorted_strict_sat ~cmp_v ~cmp_w ineqs
                     ~strict:(mult !/(-1) o_case) o_ineqn)
      then (* dsj1 <= dsj2, so: *)
        let s =
          match direct_opti dsj_pair with
          | Some (_, _, s, _, _) -> s
          | None -> assert false in
        let dsj = if s then dsj2 else dsj1 in
        loop cho acc ((dsj, a)::implicit) drop suboptis
      else
        loop cho (a::acc) implicit drop suboptis in

  let subopti_res, implicit_res, _ =
    List.fold_left
      (fun (acc, implicit, drop) cho ->
         let acc, implicit', drop =
           loop cho acc [] drop suboptis in
         let implicit, more = List.partition
             (fun (d, a) -> List.mem_assq d implicit)
             implicit' in
         map_append snd more acc, implicit, drop)
      (loop (List.hd opti_subopti) [] [] [] suboptis)
      (List.tl opti_subopti) in
  let implicit = List.map fst implicit_res in
  (*[* Format.printf
    "NumS.keep_nonredund-subopti: subopti_res=@ %a@\nimplicit=@ %a@\n%!"
    pr_suboptis subopti_res pr_eqn implicit; *]*)
  subopti_res, implicit

(* Checks redundancy of optis with respect to past and remaining
   optis. Returns implicit equations and remaining optis. *)
let keep_nonredund_opti ~cmp_v ~cmp_w ineqs optis suboptis =
  (*[* Format.printf
    "NumS.keep_nonredund-opti: ineqs=@ %a@\noptis=@ %a@\nsuboptis=@ %a@\n%!"
    pr_ineqs ineqs pr_optis optis pr_suboptis suboptis; *]*)    
  let opti_subopti =
    case_split "prune_redund.optis" ~cmp_v ~intro_cho_ineq:false optis suboptis in
  let rec loop cho acc implicit drop =
    function
    | [] -> acc, implicit, drop
    | (w1, w2 as a)::optis
      when List.memq a acc ||
           List.mem_assq w1 implicit || List.mem_assq w2 implicit ->
      loop cho acc implicit drop optis
    | (([], _, _), _)::optis
    | (_, ([], _, _))::optis ->
      loop cho acc implicit drop optis
    | pair::rest when direct_opti pair = None ->
      loop cho (pair::acc) implicit drop rest
    | (w1, w2 as a)::optis ->
      let o_ineqn, dsj_pair = partition_map
          (function
            | Leq_w w when w == w1 -> Right (w1, w2)
            | Leq_w w when w == w2 -> Right (w2, w1)
            | Eq_w w when List.memq w drop -> Left []
            | Leq_w w -> Left [w]
            | Eq_w w -> Left [w; mult !/(-1) w]
            | _ -> Left [])
          cho in
      let dsj1, dsj2 as dsj_pair =
        match dsj_pair with [dsj1, dsj2] -> dsj1, dsj2 | _ -> assert false in
      let o_ineqn = List.concat o_ineqn in
      let o_case = diff ~cmp_v dsj1 dsj2 in
      (*[* Format.printf
        "NumS.keep_nonredund-opti:@ w1=%a@ w2=%a@ dsj1=%a@ dsj2=%a@ \
         cho=%a@ o_ineqn=%a@ o_case=%a@\n%!"
        pr_ineq w1 pr_ineq w2 pr_ineq dsj1 pr_ineq dsj2
        pr_w_formula cho pr_ineqn o_ineqn pr_ineq o_case; *]*)
      let o_ineqn' = o_case::o_ineqn in
      let res = (* disequality: both strict inequalities fail *)
        sorted_strict_sat ~cmp_v ~cmp_w ineqs ~strict:(mult !/(-1) dsj1)
          o_ineqn' ||
        sorted_strict_sat ~cmp_v ~cmp_w ineqs ~strict:dsj1
          o_ineqn' in
      (*[* Format.printf
        "NumS.keep_nonredund-opti: a=%a@ keep=%b@ strict=%a@ +ineqn'=%a@\n%!"
        pr_subopti a res pr_ineq dsj1 pr_ineqn o_ineqn'; *]*)
      if not res
      then
        loop cho acc implicit (w1::w2::drop) optis
      else if not (sorted_strict_sat ~cmp_v ~cmp_w ineqs
                     ~strict:(mult !/(-1) o_case) o_ineqn)
      then (* dsj1 <= dsj2, so: *)
        let s =
          match direct_opti dsj_pair with
          | Some (_, _, s, _, _) -> s
          | None -> assert false in
        let dsj = if s then dsj2 else dsj1 in
        loop cho acc ((dsj, a)::implicit) drop optis
      else
        loop cho (a::acc) implicit drop optis in

  let opti_res, implicit_res, _ =
    List.fold_left
      (fun (acc, implicit, drop) cho ->
         let acc, implicit', drop =
           loop cho acc [] drop optis in
         let implicit, more = List.partition
             (fun (d, a) -> List.mem_assq d implicit)
             implicit' in
         map_append snd more acc, implicit, drop)
      (loop (List.hd opti_subopti) [] [] [] optis)
      (List.tl opti_subopti) in
  let implicit = List.map fst implicit_res in
  (*[* Format.printf
    "NumS.keep_nonredund-opti: opti_res=@ %a@\nimplicit=@ %a@\n%!"
    pr_optis opti_res pr_eqn implicit; *]*)
  opti_res, implicit

let ineqn_of_eqineq_w = concat_map
    (function
      | Leq_w w -> [w]
      | Eq_w w -> [w; mult !/(-1) w]
      | _ -> [])

(* Prune atoms implied by other atoms. *)
let prune_redund ?(allow_weakening=false) ~cmp_v ~cmp_w guard formula =
  (*[* Format.printf "NumS.prune_redund:@\nguard=@ %a@\ncnj=@ %a@\n%!"
    pr_formula guard_cnj pr_formula cnj; *]*)
  (* First prune opti and subopti atoms, to avoid convoluted result
     instead of straightforward inequalities. *)
  let cnj = split_flatten ~cmp_v formula in
  let g_eqn, g_ineqn, g_optis, g_suboptis as guard_cnj =
    split_flatten ~cmp_v guard in
  let cnj = prune_single_redund ~cmp_v
      (cnj_to_w_formula guard_cnj) (cnj_to_w_formula cnj) in
  let eqn, ineqn, optis, suboptis = split_formula cnj in
  (* The initial state against which to check redundancy -- mild pruning *)
  (*let init_ineqn = List.concat
      (map_append
         (fun (w1, w2) -> [w1; w2])
         (g_optis @ optis)
         [g_ineqn]) in*)
  (* More agressive -- split choices *)
  let init_ineqn = List.concat
      (map_append
         (fun w -> [w; mult !/(-1) w])
         (g_eqn @ eqn)
         [g_ineqn]) in
  (*[* Format.printf "NumS.prune_redund:@\ninit_ineqn=@ %a@\n%!"
    pr_ineqn init_ineqn; *]*)
  let init_ineqs = project ~cmp_v ~cmp_w MonMap.empty
      (List.sort cmp_w init_ineqn) in
  let init_ineqs_for_subopti = project ~cmp_v ~cmp_w init_ineqs
      (List.sort cmp_w ineqn) in
  let suboptis, more_ineqn =
    (* FIXME: change as in the opti case *)
    if suboptis = [] then [], []
    else
      keep_nonredund_subopti ~cmp_v ~cmp_w
        init_ineqs_for_subopti optis suboptis in
  let init_ineqs_for_opti = project ~cmp_v ~cmp_w init_ineqs_for_subopti
      (List.sort cmp_w more_ineqn) in
  (*[* Format.printf "NumS.prune_redund:@\ninit_ineqs_for_opti=@ %a@\n%!"
    pr_ineqs init_ineqs_for_opti; *]*)
  let optis, more_eqn =
    if optis = [] then [], []
    else
      keep_nonredund_opti ~cmp_v ~cmp_w
        init_ineqs_for_opti optis suboptis in
  let more_eq_ineqn =
    List.sort cmp_w (more_eqn @ List.map (mult !/(-1)) more_eqn) in
  (* The derived inequalities are candidates below, so they cannot also
     be premises of their own redundancy checks. *)
  let ineqs = project ~cmp_v ~cmp_w init_ineqs more_eq_ineqn in
  let cands = more_ineqn @ ineqn in
  let ineqn =
    if cands = [] then []
    else
      (* FIXME:  ~intro_cho_ineq:true? *)
      let cap = binary_extrema_cap !search_max_rows in
      let split_optis = dedup_extrema ~cmp_v ~cap (g_optis @ optis)
      and split_suboptis = dedup_extrema ~cmp_v ~cap (g_suboptis @ suboptis) in
      let opti_subopti = case_split "prune_redund.atoms" ~cmp_v ~intro_cho_ineq:true
          split_optis split_suboptis in
      (* Keep the union of atoms kept for each disjunct. *)
      let ineqn, _ = List.fold_left
          (fun (ineqn, cands) cho ->
             let o_ineqn = ineqn_of_eqineq_w cho in
             let ineqs = project ~cmp_v ~cmp_w ineqs o_ineqn in
             let _, more_ineqn, dropped =
               keep_nonredund ~cmp_v ~cmp_w ~check:(sorted_strict_sat ~cmp_v ~cmp_w) ineqs cands in
             more_ineqn @ ineqn, dropped)
          ([], cands) opti_subopti in
      ineqn in
  (* For now, optis and suboptis are filtered only in
     [prune_single_redund] at the beginning. *)
  (*[* Format.printf "NumS.prune_redund: result@\nineqn=@ %a@\n%!"
    pr_ineqn ineqn; *]*)
  let candidate = cnj_to_num_formula (more_eqn @ eqn, ineqn, optis, suboptis) in
  (* The case analysis above proposes a simpler formula. Check its changes
     under the external guard, with the full disjunctive semantics.
     Initial supplier generalization only needs the forward implication. *)
  let has_extremum = List.exists (function Opti _ | Subopti _ -> true | _ -> false) in
  let entails source target =
    let missing = List.filter (fun a -> not (List.exists (eq_atom a) source)) target in
    missing = [] ||
    let eqn, ineqn, opt, sub = split_flatten ~cmp_v missing in
    let uni_v _ = false in
    let charge = traced_row_charge "prune_redund.entails" in
    try
      let eqs, ineqs, opts, subs =
        solve ~charge ~cnj:(guard @ source) ~cmp_v ~cmp_w uni_v in
      let cap = binary_extrema_cap !search_max_rows in
      let opts = dedup_extrema ~cmp_v ~cap opts
      and subs = dedup_extrema ~cmp_v ~cap subs in
      implies ~charge ~cmp_v ~cmp_w uni_v eqs ineqs opts subs eqn ineqn opt sub
    with
    | Terms.Contradiction _ -> true
    | Projection_limit -> false in
  if not (has_extremum guard || has_extremum formula) ||
     (allow_weakening || entails candidate formula) && entails formula candidate
  then candidate else formula

let prune_redundant q ?(allow_weakening=false) ?localvs ?(guard=[]) ~initstep cnj =
  let cmp_v = make_cmp q in
  let cmp_w = order_rows cmp_v in
  let more_guard, cnj =
    match localvs with
      | Some localvs when not initstep ->
        List.partition
          (fun c -> VarSet.is_empty (VarSet.inter localvs (fvs_atom c)))
          cnj
      | _ -> [], cnj in
  (*[* Format.printf
    "NumS.prune_redundant: guard=%a@ more_guard=%a@ res=%a@\n%!"
    pr_formula guard pr_formula more_guard pr_formula cnj; *]*)
  prune_redund ~allow_weakening ~cmp_v ~cmp_w (more_guard @ guard) cnj


let ptope_mem (type k t) (module S : SideTable with type key = k and type t = t)
    ptope w_key w_c =
  match S.find_opt ptope w_key with
  | Some (c, _) -> w_c <=/ c
  | None -> false

(* Currently, [initstep] is only used to generate more -- redundant --
   [subopti] atoms. *)
(* A supplier can spend one allowance on different result coordinates.
   Normalize each selected one-coordinate face to coefficient ±1.
   Its inward distance is affine in the result and captured parameters. *)
let aggregate_result_caps ~cmp_v ~uni_v ~result_indices ~param_bvs polytopes faces =
  if VarSet.cardinal result_indices < 2 then [] else
  let distance v =
    let bounds = map_some (fun (vars,_,_ as row) ->
        if w_has_nonlinear row || not (VarSet.subset (VarSet.remove v (fvs_w row)) param_bvs) then None
        else try
          let a = List.assoc [v] vars in
          Some (mult (minus_num (!/1 // abs_num a)) row)
        with Not_found -> None) faces in
    match bounds with
    | [] -> None | [w] -> Some w
    | _ ->
      (* The coordinate may have both a near and a far endpoint. The
         face shared by the other suppliers identifies the common origin
         of the axis segments. Ties supply no preferred direction. *)
      let score w = List.fold_left (fun n (eqs,_) ->
          if zero_p (subst_w ~cmp_v eqs w) then n+1 else n) 0 polytopes in
      match List.sort (fun (n,_) (m,_) -> compare m n)
              (List.map (fun w -> score w,w) bounds) with
      | (n,w)::(m,_)::_ when n>m -> Some w
      | _ -> None in
  match map_some distance (VarSet.elements result_indices) with
  | first::second::rest when use_affine_fit () ->
    (* Eliminate the supplier coordinates before the value of the
       objective. The projected interval has constant endpoints. *)
    let value = Terms.fresh_num_var () in
    let last a b = match a=value, b=value with
      | true,false -> 1 | false,true -> -1 | _ -> cmp_v a b in
    let maximum direction =
      let definition = diff ~cmp_v:last ([[value],!/1],!/0,dummy_loc) (norm_w ~cmp_v:last direction) in
      let upper (eqs,ineqs) = match subst_w ~cmp_v eqs direction with
        | [],c,_ -> c
        | _ ->
          let solved,bounds,_,_ = solve ~eqn:(definition :: unsubst eqs)
              ~ineqn:(unsolve ineqs) ~cmp_v:last ~cmp_w:(order_rows last) uni_v in
          if MonMap.mem [value] solved then
            match MonMap.find [value] solved with [],c,_ -> c | _ -> raise Not_found
          else fst (CombMap.find [] (snd (MonMap.find [value] bounds))) in
      try match List.map upper polytopes with
        | [] -> None | u::us -> Some (List.fold_left max_num u us)
      with Not_found -> None in
    let cap_sum = function
      | a::b::others ->
        let total = List.fold_left (sum_w ~cmp_v) a (b::others) in
        map_opt (maximum total) (fun endpoint -> diff ~cmp_v total ([],endpoint,dummy_loc))
      | _ -> None in
    let distances = first::second::rest in
    let caps = match cap_sum distances with None -> [] | Some w -> [w] in
    (* Measuring each distance in units of its own finite range recovers
       the same simplex face after rescaling separate coordinates. *)
    let scaled = map_some (fun w -> match maximum w with
        | Some u when u >/ !/0 -> Some (u, mult (!/1 // u) w)
        | _ -> None) distances in
    (match scaled with
     | (u,_)::others when List.length scaled <> List.length distances ||
           List.exists (fun (v,_) -> u <>/ v) others ->
       (match cap_sum (List.map snd scaled) with None -> caps | Some w -> caps @ [w])
     | _ -> caps)
  | _ -> []

let disjelim_aux q ~previous ~target_vs ~preserve ~bvs ~param_bvs
    ~guess ~initstep brs =
  let cmp_v = make_cmp q in
  (* Move preserved variables to the front of parameters but behind
     variables that should be eliminated. *)
  let cmp_v v1 v2 =
    let v1p = VarSet.mem v1 preserve and v2p = VarSet.mem v2 preserve
    and v1b = VarSet.mem v1 param_bvs and v2b = VarSet.mem v2 param_bvs in
    (* Preserved in front of parameters. *)
    (* v1p && v2p -> else branch *)
    if      v1p && not v2p && v2b then -1
    else if v1p && not (v2p || v2b) then 1
    else if not v1p && v1b && v2p then 1
    (* not v1p && v1b && not v2p && v2b -> else branch *)
    else if not v1p && v1b && not (v2p || v2b) then 1
    else if not (v1p || v1b) && (v2p || v2b) then -1
    (* not (v1p || v1b) && not (v2p || v2b) -> else branch *)
    else cmp_v v1 v2 in
  let cmp_w = order_rows cmp_v in
  (*[* Format.printf
    "NumS.disjelim_aux:@ target_vs=%a@ preserve=%a@ initstep=%b@\n%!"
    pr_vars target_vs pr_vars preserve initstep; *]*)
  let preserved =
    if !preserve_params then VarSet.union preserve param_bvs
    else if !preserve_only_target then target_vs
    else preserve in
  (* Case-split on [optis]. *)
  (* Discard empty disjuncts. *)
  let branches = List.filter_map (fun x -> x)
      (List.mapi (fun idx (prem, br) ->
         try
           let prem = flatten_formula ~cmp_v prem in
           (*[* Format.printf
             "NumS.disjelim: try polytope prem=@ %a@ br=@ %a@\n%!"
             pr_w_formula prem pr_formula br; *]*)
           let eqs, ineqs, optis, suboptis =
             solve ~cnj:br ~cmp_v ~cmp_w q.uni_v in
           (*[* Format.printf
             "NumS.disjelim: try polytope eqs=@ %a@\n\
              ineqs=@\n%a@\n%!"
             pr_w_subst eqs pr_ineqs ineqs; *]*)
           (* FIXME: [choices] now adds these inequalities, remove *)
           (* let opti_ineqs = flat2 optis in *)
           (* Splitting an already established arm can bring irrelevant
              indices into the result and change later caller abduction. *)
           let suboptis = List.filter (fun (a, b) ->
               let holds w =
                 implies_case ~cmp_v ~cmp_w q.uni_v eqs ineqs [] [w] [] [] in
               not (holds a || holds b)) suboptis in
           let cap = binary_extrema_cap !search_max_rows in
           let split_optis = dedup_extrema ~cmp_v ~cap optis
           and split_suboptis = dedup_extrema ~cmp_v ~cap suboptis in
           let regions = map_some
             (fun opti_subopti ->
                try
                  let o_eqn, o_ineqn, _, _ = split_formula opti_subopti in
                  (*[* Format.printf
                    "NumS.disjelim: opti_eqn=@ %a@ opti_ineqn=@ %a@\n%!"
                    pr_eqn o_eqn pr_ineqn o_ineqn; *]*)
                  let eqs, ineqs, _, _ =
                    solve ~eqs ~ineqs ~eqn:o_eqn
                      ~ineqn:o_ineqn
                      ~cmp_v ~cmp_w q.uni_v in
                  let cnj' = subst_w_formula ~cmp_v eqs prem in
                  (*[* Format.printf
                    "NumS.disjelim: polytope case@\neqs=@ %a@\n\
                     ineqs=@ %a@\nsubst prem=@ %a@\n%!"
                    pr_w_subst eqs pr_ineqs ineqs pr_w_formula cnj'; *]*)
                  let p_eqs, p_ineqs, p_optis, p_suboptis =
                    solve ~cnj' ~cmp_v ~cmp_w q.uni_v in
                  (*[* Format.printf
                    "NumS.disjelim: substituted p_ineqs=@\n%a@\n%!"
                    pr_ineqs p_ineqs; *]*)
                  (* Simplify downto preserved variables. *)
                  let eqs = MonMap.filter
                      (fun m _ -> mon_all_in preserved m) eqs in
                  let ineqs = MonMap.filter
                      (fun m _ -> mon_all_in preserved m) ineqs in
                  let p_eqs = MonMap.filter
                      (fun m _ -> mon_all_in preserved m) p_eqs in
                  let p_ineqs = MonMap.filter
                      (fun m _ -> mon_all_in preserved m) p_ineqs in
                  (*[* Format.printf
                    "NumS.disjelim: success opti_choice=@\n%a@\n%!"
                    pr_w_formula opti_subopti; *]*)
                  Some (idx, ((p_eqs, p_ineqs, p_optis, p_suboptis), (eqs, ineqs)))
                with Terms.Contradiction _ ->
                  (*[* Format.printf
                    "NumS.disjelim: failed opti_choice=@\n%a@\n%!"
                    pr_w_formula opti_subopti; *]*)
                  None)
             (case_split "disjelim.choices" ~cmp_v ~intro_cho_ineq:true
                split_optis split_suboptis) in
           if regions = [] then None else Some (regions, optis, suboptis)
         with Terms.Contradiction _ -> None)
      brs) in
  let regions, input_optis, input_suboptis = split3 branches in
  let region_idxs, region_pairs = List.split (List.concat regions) in
  let verif_polytopes, polytopes = List.split region_pairs in
  let validate ~equation common_eqn common_ineqn (w1, w2 as o) =
    (* let g = !guess_from_postcond && guess in *)
    let ineq = diff ~cmp_v w1 w2 in
    let n_ineq = mult !/(-1) ineq in
    let verif is_n is_p eqs ineqs optis suboptis =
      if is_p && not !excuse_case_by_common then true
      else
        let ineqn =
          (if is_n then n_ineq else ineq)::
            (if is_p then common_ineqn else []) in
        (*[* Format.printf
          "verif: n=%b prem=%b@ ineq=%a@ ineqs=%a@\n%!" is_n is_p
          pr_ineqn ineqn pr_ineqs ineqs; *]*)
        try
          ignore (solve ~eqs ~ineqs ~optis ~suboptis ~eqn:common_eqn ~ineqn
                    ~cmp_v ~cmp_w q.uni_v);
          true
        with Terms.Contradiction _ -> false in

    (*[* Format.printf
      "NumS.disjelim-validate: testing ineq=%a@ o=%a@\ncommon=%a@\n%!"
      pr_ineqn [ineq] pr_subopti o pr_ineqn common_ineqn; *]*)
    let prefer_left, weak_left, holds_left, fails_left =
      let pn, fn =
        List.fold_left2
          (fun (pn, fn) (p_eqs, p_ineqs, p_optis, p_suboptis) (eqs, ineqs) ->
             if
               not (verif false true p_eqs p_ineqs p_optis p_suboptis) ||
               verif false false eqs ineqs [] []
             then pn+1, fn else pn, fn+1)
          (0, 0) verif_polytopes polytopes in
      (*[* Format.printf "holds_left: pn=%d fn=%d@\n%!" pn fn; *]*)
      pn > fn, pn >= fn, fn = 0, pn = 0 in
    let prefer_right, weak_right, holds_right, fails_right =
      let pn, fn =
        List.fold_left2
        (fun (pn, fn) (p_eqs, p_ineqs, p_optis, p_suboptis) (eqs, ineqs) ->
             if
               not (verif true true p_eqs p_ineqs p_optis p_suboptis) ||
               verif true false eqs ineqs [] []
             then pn+1, fn else pn, fn+1)
        (0, 0) verif_polytopes polytopes in
      (*[* Format.printf "holds_right: pn=%d fn=%d@\n%!" pn fn; *]*)
      pn > fn, pn >= fn, fn = 0, pn = 0 in
    (*[* Format.printf
      "NumS.disjelim-validate: left=%b right=%b ineq=%a@\n%!"
      holds_left holds_right pr_ineqn [ineq];
     *]*)
    (* Feasible arm orderings rank candidates. A standalone arm in the
       result must hold throughout every supplier region. *)
    let select order arm =
      let eqn, ineqn = if equation then [arm], [] else [], [arm] in
      let proves (eqs, ineqs) =
        implies_case ~cmp_v ~cmp_w q.uni_v eqs ineqs eqn ineqn [] [] in
      let under_order (eqs, ineqs) =
        try
          let eqs, ineqs, _, _ =
            solve ~eqs ~ineqs ~ineqn:[order] ~cmp_v ~cmp_w q.uni_v in
          proves (eqs, ineqs)
        with Terms.Contradiction _ -> false in
      let params = fvs_w order in
      let expandable_arm = expandable_row ~equ:equation arm in
      if List.for_all proves polytopes then
        map_opt expandable_arm (fun arm -> Right ([], arm))
      else if initstep && expandable_arm <> None && can_expand_w order &&
          VarSet.cardinal params = 1 &&
          VarSet.subset params param_bvs && VarSet.is_empty (VarSet.inter params target_vs) &&
          List.for_all under_order polytopes
      then map_opt expandable_arm (fun arm -> Right ([order], arm))
      (* Defer mixed-parameter guesses until the result interface settles. *)
      else if guess && List.exists (fun w ->
          VarSet.cardinal (VarSet.diff (fvs_w w) target_vs) > 1) [w1; w2]
      then None else Some (Left o) in
    if weak_left && weak_right then Some (Left o)
    else if holds_left then select ineq w1
    else if holds_right then select n_ineq w2
    else None in
  (* Now restore non-redundancy needed for convex hull algo. *)
  let faces, equations = split_map
      (fun (eqs, ineqs) ->
         let eq_classes = collect ~cmp_k:(compare_w ~cmp_v)
             (List.map (fun (m, rhs) -> rhs, m)
                (monmap_to_assoc eqs)) in
         let eq_sides = concat_map
             (fun (rhs, lvs) ->
                let ws =
                  rhs::List.map
                      (fun m -> [m, !/1], !/0, dummy_loc) lvs in
                let pairs = triangle ws in
                map_some (fun (w1, w2) ->
                    let w = diff ~cmp_v w1 w2 in
                    match w with
                    | [], _, _ -> None
                    | (m, k)::_, _, _ when k </ !/0 -> Some (mult !/(-1) w)
                    | _ -> Some w)
                  pairs)
             eq_classes in
         let ineqs = unsolve ineqs in
         let faces =
           ineqs @ eq_sides @ List.map (mult !/(-1)) eq_sides in
         let _, res, _ = keep_nonredund ~cmp_v ~cmp_w ~check:(strict_sat ~cmp_v ~cmp_w) MonMap.empty faces in
         (*[* Format.printf
           "ptop-ineqs=%a@\nptop-faces=%a@\nptop-res=%a@\n%!"
           pr_ineqn ineqs pr_ineqn faces pr_ineqn res; *]*)
         res, wset_of_list eq_sides)
      polytopes in
  let common_faces =
    match faces with
    | hd::tl when !abductive_disjelim ->
      List.fold_left WSet.inter (wset_of_list hd) (List.map wset_of_list tl)
    | _ -> WSet.empty in
  let common_equations =
    match equations with
    | hd::tl -> WSet.elements (List.fold_left WSet.inter hd tl)
    | _ -> [] in
  (* Even a single fresh result can satisfy an affine equation with an
     input that the suppliers present in different bases. *)
  let result_indices = VarSet.filter (fun v -> is_numeric_sort (var_sort v))
      (VarSet.diff target_vs param_bvs) in
  let common_equations = match polytopes with
    | (first, _)::rest when VarSet.cardinal result_indices >= 2 ||
        (not (VarSet.is_empty result_indices) && not (VarSet.is_empty param_bvs) && use_affine_fit ()) ->
      let rows = List.map (norm_w ~cmp_v) (unsubst first) in
      let common = List.fold_left (fun rows (eqs, _) ->
          intersect_equations ~cmp_v rows eqs) rows rest in
      let known, _, _, _ = solve ~eqn:common_equations ~cmp_v ~cmp_w q.uni_v in
      common_equations @ List.filter (fun row ->
          not (zero_p (subst_w ~cmp_v known row))) common
    | _ -> common_equations in
  (* Drop unrepresentable equations before redundancy checks so they neither
     fail export nor cause representable inequalities to be pruned away.
     Try both orientations so a [min_int] constant is not lost to [-min_int]. *)
  let common_equations = map_some orient_expandable_eq common_equations in
  (*[* Format.printf
    "NumS.disjelim: polytope-ineqs=@\n%a@\nfaces=@\n%a@\nequations=@\n%a@\n%!"
    (pr_line_list "| " pr_ineqs) (List.map snd polytopes)
    (pr_line_list "| " pr_ineqn) faces
    (pr_line_list "| " pr_eqn) (List.map WSet.elements equations); *]*)
  let ptopes =
    if !abductive_disjelim
    then List.map2
        (fun ptope ptope_faces ->
           let ptope_specific = List.filter
               (fun w -> not (WSet.mem w common_faces)) ptope_faces in
           let specif_vs = List.fold_left
               (fun vs w -> VarSet.union vs (fvs_w w))
               VarSet.empty ptope_specific in
           let common_vs =
             VarSet.diff (vars_of_map fvs_w ptope_faces) specif_vs in
           (*[* Format.printf
             "NumS.disjelim: polytope specif_vs=%a;@ common_vs=%a;@ \
              faces=@\n%a@\n%!"
             pr_vars specif_vs pr_vars common_vs pr_ineqn ptope_faces; *]*)
           specif_vs, common_vs, ptope)
        polytopes faces
    else List.map
        (fun ptope -> VarSet.empty, VarSet.empty, ptope) polytopes in
  (* Check if a polytope face is also a face of resulting convex hull
     -- its outside does not contain any piece of any polytope (that
     contains all its variables, if abductive_disjelim is on). *)
  let check prefer face =
    let ineqn = [mult !/(-1) face] in
    let face_vs = fvs_w face in
    let res = List.for_all
        (fun (specif_vs, common_vs, (eqs, ineqs)) ->
           (* If intersects both specif_vs and common_vs, accept without
              checking. *)
           (!abductive_disjelim && prefer &&
            not (VarSet.is_empty (VarSet.diff face_vs specif_vs)) &&
            not (VarSet.is_empty (VarSet.diff face_vs common_vs))) ||
           try ignore
                 (solve ~strict:true ~eqs ~ineqs ~ineqn ~cmp_v ~cmp_w q.uni_v);
             false
           with Terms.Contradiction _ -> true)
        ptopes in
    (*[* Format.printf "NumS.disjelim-check: res=%b face=%a@\n%!"
      res pr_w face; *]*)
    res in
  let selected =
    List.map (List.partition (check true)) faces in
  (*[* Format.printf "NumS.disjelim: selected=%a@\n%!"
    (pr_line_list "| " pr_ineqn) (List.map fst selected); *]*)
  let ridges : (w * w) list = concat_map
      (fun (sel, ptope) ->
         (*[* Format.printf
           "NumS.disjelim: ridges between sel=%a;@ ptope=%a@\n%!"
           pr_ineqn sel pr_ineqn ptope; *]*)
         concat_map (fun p -> List.map (fun s->s, p) sel) ptope)
      selected in
  let angle i j = i2f (i+1) /. i2f (j+1) in
  let cands = List.map
      (fun (s, p) ->
         let pre_size = w_size s + w_size p in
         let l = Array.init
             (!disjelim_rotations + 1) (fun i ->
                 if i <= 1 then [||]
                 else Array.init (i-1) (fun j ->
                     (*[* Format.printf
                       "NumS.disjelim: ridge j+1=%d i=%d angle=%.2f@ \
                        cand=%a@\n%!" (j+1) i (angle j i) pr_w
                       (sum_w ~cmp_v (mult !/(j+1) s) (mult !/i p)); *]*)
                     angle (j+1) i,
                     (pre_size,
                      sum_w ~cmp_v (mult !/(j+1) s) (mult !/i p)))) in
         let r = Array.init
             (!disjelim_rotations + 1) (fun i ->
                 if i <= 1 then [||]
                 else Array.init (i-1) (fun j ->
                     (*[* Format.printf
                       "NumS.disjelim: ridge i=%d j+1=%d angle=%.2f@ \
                        cand=%a@\n%!" i (j+1) (angle i j) pr_w
                       (sum_w ~cmp_v (mult !/i s) (mult !/(j+1) p)); *]*)
                     angle i (j+1),
                     (pre_size,
                      sum_w ~cmp_v (mult !/i s) (mult !/(j+1) p)))) in
         (*[* Format.printf
           "NumS.disjelim: cands for ridge@ s=%a;@ p=%a@\n%a@\n%!"
           pr_w s pr_w p pr_ineqn
           (List.map (snd % snd)
              ((1., (pre_size, sum_w ~cmp_v s p)) ::
                 Array.to_list (Array.concat (Array.to_list l)) @
                 Array.to_list (Array.concat (Array.to_list r)))); *]*)
         (1., (pre_size, sum_w ~cmp_v s p)) ::
           Array.to_list (Array.concat (Array.to_list l)) @
           Array.to_list (Array.concat (Array.to_list r)))
      ridges in
  let cands = List.map (fun angles ->
      List.map snd
        (* Select the smallest value -- less [s], more [p] in [cands] *)
        (List.sort (fun (a,_) (b,_) -> compare a b) angles)) cands in
  let result = concat_map fst selected in
  let check_res (pre_size, face) = check (w_size face < pre_size) face in
  let result = map_some
      (fun cands ->
         try Some (snd (List.find check_res cands))
         with Not_found -> None) cands
               @ result in (* *)
  let sort_w (vars, cst, loc) =
    let vars = map_reduce ~cmp_k:(cmp_mon cmp_v) (+/) (!/0) vars in
    let vars =
      List.filter (fun (_,k) -> k <>/ !/0) vars in
    vars, cst, loc in
  let result = List.map sort_w result in
  (*[* Format.printf "NumS.disjelim: result=%a@\n%!"
    pr_ineqn result; *]*)
  let rec idemp ineqn = function
    | e1::(e2::_ as tl) when (* nonq_cmp_w e1 e2 = 0 *)
        equal_w ~cmp_v e1 e2 -> idemp ineqn tl
    | e::tl when List.exists (fun w -> zero_p (sum_w ~cmp_v e w)) tl ->
      (* Two inequalities forming an equation. *)
      idemp ineqn
        (List.filter (fun w -> not (zero_p (sum_w ~cmp_v e w))) tl)
    | e::tl -> idemp (e::ineqn) tl
    | [] -> ineqn in
  (* Rather than using convex hull, we get the common equations directly.
     Keep [result] unfiltered for exact rational transitive closure below, and
     filter [ineqn] before redundancy checks so an unrepresentable face cannot
     prune a representable one. *)
  let ineqn = List.filter can_expand_w (idemp [] (List.sort nonq_cmp_w result)) in
  (*[* Format.printf "NumS.disjelim: solution@\neqn=%a@\nineqn=%a@\n%!"
    pr_eqn common_equations pr_ineqn ineqn; *]*)
  let check_redund face ptope =
    (*[* Format.printf
      "NumS.disjelim-check_redund: face=%a@\nptope=%a@\n%!" pr_w face
      pr_ineqn ptope; *]*)
    let eqs, ineqs, _, _ =
      solve ~eqn:common_equations ~ineqn:ptope ~cmp_v ~cmp_w q.uni_v in
    let ineqn = [mult !/(-1) face] in
    (*[* Format.printf
      "NumS.disjelim-check_redund: neg-face %a \
       solved ptope@\neqs=%a@\nineqs=%a@\n%!"
      pr_ineqn ineqn pr_w_subst eqs pr_ineqs ineqs; *]*)
    try ignore
          (solve ~strict:true ~eqs ~ineqs ~ineqn ~cmp_v ~cmp_w q.uni_v);
      (*[* Format.printf
        "NumS.disjelim-check_redund: false face=%a@\n%!" pr_w face; *]*)
      false
    with Terms.Contradiction _ ->
      (*[* Format.printf
        "NumS.disjelim-check_redund: true face=%a@\n%!" pr_w face; *]*)
      true in
  let rec nonredundant p1 = function
    | face::p2 ->
      if check_redund face (p1 @ p2) then nonredundant p1 p2
      else nonredundant (face::p1) p2
    | [] -> p1 in
  let ineqn = nonredundant [] ineqn in
  let ineqn = List.fold_left (fun known cap ->
      if can_expand_w cap && check false cap && not (check_redund cap known)
      then nonredundant [] (cap::known) else known) ineqn
      (aggregate_result_caps ~cmp_v ~uni_v:q.uni_v ~result_indices ~param_bvs polytopes ineqn) in
  (*[* Format.printf "NumS.disjelim: nonredundant@\nineqn=%a@\n%!"
    pr_ineqn ineqn; *]*)
  (* Generating opti atoms. *)
  let brs_eqn = List.map
      (fun (_, _, (eqs, _)) ->
         let eqn = eqn_of_eqs eqs in
         eqn @ List.map (mult !/(-1)) eqn)
      ptopes in
  let (module OptS : SideTable) = choose_side_table
      (List.for_all (List.for_all row_vars_fit_sides) brs_eqn &&
       List.for_all row_vars_fit_sides result) in
  let brs_eqs = List.map (OptS.build ~cmp_v) brs_eqn in
  (*[* let pr_hasheqs ppf h =
    let eqs = OptS.fold
        (fun w_key (cst, lc) eqs ->
           OptS.unsplit ~cmp_v (w_key, cst, lc)::eqs) h [] in
    pr_eqn ppf eqs in
    Format.printf "NumS.disjelim: brs_eqs=@\n%a@\n%!"
    (pr_line_list "| " pr_hasheqs) brs_eqs; *]*)
  (* Transitive closure of resulting equations and inequalities. *)
  let result = OptS.build ~cmp_v result in
  let result = OptS.fold
      (fun w_key (cst, loc) cnj -> (w_key, cst, loc)::cnj) result [] in
  let opt_cands = map_some
      (fun (w_key, w_cst, _ as w) ->
         let inds = mapi_some
             (fun i eqs ->
                match OptS.find_opt eqs w_key with
                | Some (e_cst, _) when e_cst =/ w_cst -> Some i
                | _ -> None)
             brs_eqs in
         if inds=[] then None
         else Some (w, ints_of_list inds))
      result in
  (*[* let pr_opt_cand ppf ((w_key, w_cst, w_lc), inds) =
    Format.fprintf ppf "%a:@ %s" pr_w (OptS.unsplit ~cmp_v (w_key, w_cst, w_lc))
      (String.concat "," (List.map string_of_int
                            (Ints.elements inds))) in
    Format.printf "NumS.disjelim: opt_cands=@\n%a@\n%!"
    (pr_line_list "| " pr_opt_cand) opt_cands; *]*)  
  let allbrs =
    ints_of_list (List.mapi (fun i _ -> i) brs_eqs) in
  let optis = map_some
      (fun ((w1,inds1),(w2,inds2)) ->
         if Ints.is_empty (Ints.diff allbrs (Ints.union inds1 inds2))
         then Some (w1, w2) else None)
      (triangle opt_cands) in
  (*[* let unexpand_opti (dsj1, dsj2) =
    OptS.unsplit ~cmp_v dsj1, OptS.unsplit ~cmp_v dsj2 in
  Format.printf "NumS.disjelim: initial optis=@\n%a@\n%!"
    pr_optis (List.map unexpand_opti optis); *]*)
  let optis = List.map
      (fun (dsj1, dsj2) ->
         OptS.unsplit ~cmp_v dsj1,
         OptS.unsplit ~cmp_v dsj2)
      optis in
  (* TODO: redundant conversion, remove [unexpand_sides] and
     [expand_opti] and implement [is_directed]? *)
  let optis =
    map_some (fun (_, ovs, _, w1, w2) ->
        if !primary_only_target &&
           VarSet.is_empty (VarSet.inter ovs target_vs)
        then None
        else Some (w1, w2))
      (map_some direct_opti optis) in
  (*[* Format.printf "NumS.disjelim: optis=@\n%a@\n%!"
    pr_optis optis; *]*)
  let optis, opt_eqn =
    partition_map_some
        (validate ~equation:true common_equations ineqn) optis in
  let eq_guards, more_eqn = List.split opt_eqn in
  (*[* Format.printf "NumS.disjelim: case-filtered optis=@\n%a@\n%!"
    pr_optis optis; *]*)
  let optis =
    List.filter can_expand_pair
      (List.map snd
         (List.sort (fun (x, _) (y, _) -> Big_int.compare_big_int y x)
            (List.map
               (fun (w1, w2 as c) ->
                  Big_int.add_big_int (w_complexity2 bvs w1) (w_complexity2 bvs w2), c)
               optis))) in
  let optis = list_take !max_opti_postcond optis in
  (*[* Format.printf "NumS.disjelim: filtered optis=@\n%a@\n%!"
    pr_optis optis; *]*)
  (* Generating subopti atoms. *)
  let (module SubS : SideTable) = choose_side_table
      (List.for_all (List.for_all row_vars_fit_sides) faces) in
  let ptopes_ineqs = List.map (SubS.build ~cmp_v) faces in
  let add_subopti_cand c suboptis =
    (*[*
      let wf_of_choice = function
      | Left (w,_,_)->Leq_w w
      | Right (w1,w2,_,_,_) -> Subopti_w (w1,w2) in
      Format.printf "add_subopti: c=%a@\nsuboptis=%a@\n%!"
      pr_w_atom (wf_of_choice c)
      pr_w_formula (List.map wf_of_choice suboptis); *]*)      
    match c with
    | Left (([], _, _), _, _) -> suboptis
    | Left (([_], _, _), _, _)
      when initstep || !subopti_of_cst = `No_sides -> suboptis
    | Left (([_, s], _, _), _, _)
      when !subopti_of_cst = `Left_side && s >=/ !/0 -> suboptis
    | Left (w, _, _) ->
      if List.exists
          (function
            | Left (w2, _, _) ->
              atomic_impl ~cmp_v (Leq_w w2) (Leq_w w)
            | _ -> false) suboptis
      then suboptis
      else
        c::List.filter
            (function
              | Left (w2, _, _) ->
                not (atomic_impl ~cmp_v (Leq_w w) (Leq_w w2))
              | Right (w2, w3, _, _, _) ->
                not (atomic_impl ~cmp_v (Leq_w w) (Subopti_w (w2, w3))))
            suboptis
    | Right (([_], _, _), _, _, _, _)
      when initstep || !subopti_of_cst = `No_sides -> suboptis
    | Right (_, ([_], _, _), _, _, _)
      when initstep || !subopti_of_cst = `No_sides -> suboptis
    | Right (([_, s], _, _), _, _, _, _)
      when !subopti_of_cst = `Left_side && s >=/ !/0 -> suboptis
    | Right (_, ([_, s], _, _), _, _, _)
      when !subopti_of_cst = `Left_side && s >=/ !/0 -> suboptis
    | Right (w1, w2, _, _, _) ->
      if List.exists
          (function
            | Left (w3, _, _) ->
              atomic_impl ~cmp_v (Leq_w w3) (Subopti_w (w1, w2))
            | Right (w3, w4, _, _, _) ->
              atomic_impl ~cmp_v (Subopti_w (w3, w4)) (Subopti_w (w1, w2)))
          suboptis
      then suboptis
      else
        c::List.filter
            (function
              | Left _ -> true
              | Right (w3, w4, _, _, _) ->
                not (atomic_impl ~cmp_v (Subopti_w (w1, w2))
                       (Subopti_w (w3, w4))))
            suboptis in               
  let suboptis =
    if ptopes_ineqs = [] then []
    else SubS.fold
        (fun w_key (cst, lc) suboptis ->
           add_subopti_cand
             (Left (SubS.unsplit ~cmp_v (w_key, cst, lc),
                    w_key, lc))
             suboptis)
        (List.hd ptopes_ineqs) [] in
  let suboptis =
    if ptopes_ineqs = [] then []
    else
      List.fold_left
        (fun suboptis ptope ->
           (*[* let left, right = partition_choice suboptis in
             let left = List.map fst3 left in
             let right = List.map
               (fun (w1, w2, _, _, lc) -> w1, w2) right in
             Format.printf
             "NumS.disjelim: subopti step@\nleft=%a;@ right=%a@\nptope=%a@\n%!"
             pr_ineqn left pr_suboptis right
             (pr_transitive_cl (module SubS) ~cmp_v) ptope; *]*)
           List.fold_left (fun suboptis ->
               function
               | Left (_, w_c, _ as w, w_key, lc) as cand ->
                 if ptope_mem (module SubS) ptope w_key w_c then cand::suboptis
                 else SubS.fold
                     (fun w2_key (cst2, lc2) suboptis ->
                        let w2 =
                          SubS.unsplit ~cmp_v (w2_key, cst2, lc2) in
                        match direct_opti (w, w2) with
                        | Some (_, ovs, _, _, _)
                          when not (!primary_only_target &&
                                    VarSet.is_empty
                                      (VarSet.inter ovs target_vs)) ->
                          (*[* Format.printf
                            "subopti: w1=%a;@ w2=%a@\n%!"
                            pr_w w pr_w w2; *]*)
                          (* Pick the weaker inequality. *)
                          (match diff ~cmp_v w w2 with
                           | [], cst, _ when cst <=/ !/0 ->
                             add_subopti_cand (Left (w, w_key, lc2)) suboptis
                           | [], cst, _ ->
                             add_subopti_cand (Left (w2, w2_key, lc)) suboptis
                           | _ ->
                             add_subopti_cand
                               (Right (w, w2, w_key, w2_key,
                                       loc_union lc lc2))
                               suboptis)
                        | _ -> suboptis) ptope suboptis
               | Right ((_, w1_c, _ as w1),
                        (_, w2_c, _ as w2), w1_key, w2_key, lc) as cand ->
                 let aux w w_key w' w'_key
                     w3_key (cst3, lc3) suboptis =
                   let w3 =
                     SubS.unsplit ~cmp_v (w3_key, cst3, lc3) in
                   match direct_opti (w, w3) with
                   | Some (_, ovs, _, _, _)
                     when not (!primary_only_target &&
                               VarSet.is_empty (VarSet.inter ovs target_vs)) ->
                     (*[* Format.printf
                       "subopti-aux: w=%a;@ w'=%a@\n%!"
                       pr_w w pr_w w'; *]*)
                     (* Pick the weaker inequality. *)
                     (match diff ~cmp_v w w3 with
                      | [], cst, _ when cst <=/ !/0 ->
                        add_subopti_cand
                          (Right (w, w', w_key, w'_key, lc3)) suboptis
                      | [], cst, _ ->
                        add_subopti_cand
                          (Right (w3, w', w3_key, w'_key, lc)) suboptis
                      | _ -> suboptis)
                   | _ -> suboptis in
                 if ptope_mem (module SubS) ptope w1_key w1_c ||
                    ptope_mem (module SubS) ptope w2_key w2_c
                 then cand::suboptis
                 else SubS.fold (aux w1 w1_key w2 w2_key) ptope
                     (SubS.fold (aux w2 w2_key w1 w1_key) ptope
                        suboptis))
             [] suboptis)
        suboptis (List.tl ptopes_ineqs) in
  let suboptis = map_some
      (function
        | Left _ -> None
        | Right (w1, w2, w1_key, w2_key, lc) -> Some (w1, w2))
      suboptis in
  (*[* Format.printf "NumS.disjelim: initial suboptis=@\n%a@\n%!"
    pr_suboptis suboptis; *]*)
  let suboptis, opt_ineqn =
    partition_map_some
        (validate ~equation:false common_equations ineqn) suboptis in
  (*[* Format.printf "NumS.disjelim: case-filtered suboptis=@\n%a@\n%!"
    pr_suboptis suboptis; *]*)  
  let ineq_guards, more_ineqn = List.split opt_ineqn in
  let suboptis =
    List.filter can_expand_pair
      (List.map snd
         (List.sort (fun (x, _) (y, _) -> Big_int.compare_big_int y x)
            (List.map
               (fun (w1, w2 as c) ->
                  Big_int.add_big_int (w_complexity2 bvs w1) (w_complexity2 bvs w2), c)
               suboptis))) in
  (* While choosing the package parameters, prefer a bound with the same
     arm that captures fewer indices. Later passes can use both bounds. *)
  let with_params pairs = List.map (fun pair ->
      pair, VarSet.diff (fvs_2w pair) target_vs) pairs in
  let deferred known (left, right) params =
    List.exists (fun ((a, b), other) ->
        VarSet.subset other params && not (VarSet.equal other params) &&
        (equal_w ~cmp_v a left || equal_w ~cmp_v b left ||
         equal_w ~cmp_v a right || equal_w ~cmp_v b right)) known in
  let suboptis = if not guess then suboptis else
    let known = with_params suboptis in
    map_some (fun (pair, params) ->
        if deferred known pair params then None else Some pair) known in
  let suboptis = list_take !max_subopti_postcond suboptis in
  (*[* Format.printf "NumS.disjelim: filtered suboptis=@\n%a@\n%!"
    pr_suboptis suboptis; *]*)
  (* A supplier may already state an extremum that the face search missed.
     Only keep public bounds on the result that hold in every region. *)
  let summary = lazy (
    try Some (solve ~eqn:(more_eqn @ common_equations)
          ~ineqn:(more_ineqn @ ineqn) ~optis ~suboptis ~cmp_v ~cmp_w q.uni_v)
    with Terms.Contradiction _ -> None) in
  let supplement ?(skip=(fun _ _ -> false)) limit make_atom existing sources =
    let rec select room seen = function
      | [] -> []
      | _ when room <= 0 -> []
      | pair :: rest ->
          if not (can_expand_pair pair) then select room seen rest else
          let vs = fvs_2w pair in
          let atom = make_atom pair in
          if not (VarSet.subset vs preserved) || VarSet.is_empty (VarSet.inter vs target_vs)
             || List.exists (eq_atom atom) seen || skip pair vs then select room seen rest else
          let eqn, ineqn, opt, sub = split_flatten ~cmp_v [atom] in
          let holds (eqs, ineqs) =
            implies_case ~cmp_v ~cmp_w q.uni_v eqs ineqs eqn ineqn opt sub in
          let redundant () =
            match Lazy.force summary with
            | None -> true
            | Some (eqs, ineqs, opts, subs) ->
                implies ~cmp_v ~cmp_w q.uni_v eqs ineqs opts subs eqn ineqn opt sub in
          let seen = atom :: seen in
          if List.for_all holds polytopes && not (redundant ())
          then pair :: select (room-1) seen rest
          else select room seen rest in
    existing @ select (limit - List.length existing) (List.map make_atom existing)
        (List.concat sources) in
  (* The previous result may contain a constant arm introduced by a use.
     Transfer only its orientation and threshold. Bind every variable in
     a proposed disjunction at the definition and replay all suppliers. *)
  let thresholds = concat_map (function
    | Subopti_w (left, right) | Opti_w (left, right) ->
        map_some (function
          | [_, k], c, _ -> Some (sign_num k, c // abs_num k)
          | _ -> None) [left; right]
    | _ -> []) (flatten_formula ~cmp_v previous) in
  let compare_threshold (sign1, c1) (sign2, c2) =
    if sign1 = sign2 then compare_num c1 c2 else compare sign1 sign2 in
  let thresholds = unique_sorted ~cmp:compare_threshold thresholds in
  let candidates =
    if thresholds = [] || List.length suboptis >= !max_subopti_postcond then []
    else
      let affine_faces = WSet.elements (wset_of_list (List.concat faces)) in
      concat_map (fun (vars, _, lc as face) -> match vars with
        | [] | [_] -> []
        | _ -> concat_map (function
            | [v], k when VarSet.mem v target_vs ->
              map_some (fun (sign, c) ->
                if sign_num k = sign then Some (([[v], k], abs_num k */ c, lc), face)
                else None) thresholds
            | _ -> []) vars) affine_faces in
  (* A bound deferred by the face search can also occur verbatim in a
     constructor. Use the same interface preference before filling a slot. *)
  let known = if guess then with_params suboptis else [] in
  let skip pair vs = guess && deferred known pair (VarSet.diff vs target_vs) in
  let optis = supplement !max_opti_postcond expand_opti optis input_optis
  and suboptis = supplement ~skip !max_subopti_postcond expand_subopti suboptis
      (input_suboptis @ [candidates]) in
  List.map (expand_atom false) (List.concat (eq_guards @ ineq_guards)),
  List.map expand_opti optis @
    List.map expand_subopti suboptis @
    List.map (expand_atom true) (more_eqn @ common_equations)
  @ List.map (expand_atom false) (more_ineqn @ ineqn),
  List.combine region_idxs
    (List.map (eqineq_to_num_formula_representable % un_ans) polytopes)

let cleanup ~preserve cnj =
  List.filter
    (fun c ->
       VarSet.exists (fun p -> VarSet.mem p preserve) (fvs_atom c))
    cnj

let disjelim_indexed q ?(previous=[]) ~target_vs ~preserve ~bvs ~param_bvs ~guess ~initstep brs =
  (*[* Format.printf "NumS.disjelim: preserve=%a #brs=%d@ params=%a@ bvs=%a\
                       @\ninit brs=@\n%a@\n%!"
    pr_vars preserve (List.length brs) pr_vars param_bvs pr_vars bvs
    (pr_line_list "| " pr_br2) brs; *]*)
  match brs with
  | [] -> assert false
  | [br] ->
    let abd_cnj, cnj, dsj_brs =
      disjelim_aux q ~previous ~target_vs ~preserve ~bvs ~param_bvs
         ~guess ~initstep [br; br] in
    let dsj_brs = List.map (fun (_, f) -> 0, f) dsj_brs in
    [], abd_cnj, cleanup ~preserve cnj, dsj_brs
  | _ ->
    let abd_cnj, cnj, dsj_brs =
      disjelim_aux q ~previous ~target_vs ~preserve ~bvs ~param_bvs
         ~guess ~initstep brs in
    [], abd_cnj, cleanup ~preserve cnj, dsj_brs

let disjelim q ?previous ~target_vs ~preserve ~bvs ~param_bvs ~guess ~initstep brs =
  let avs, abd_cnj, cnj, dsj_brs =
    disjelim_indexed q ?previous ~target_vs ~preserve ~bvs ~param_bvs ~guess ~initstep brs in
  avs, abd_cnj, cnj, List.map snd dsj_brs

let simplify q ?(keepvs=VarSet.empty) ?localvs ?(guard=[]) elimvs cnj =
  let cmp_v = make_cmp q in
  let cmp_w = order_rows cmp_v in
  let eqs, ineqs, optis, suboptis =
    solve ~cnj ~cmp_v ~cmp_w q.uni_v in
  let eqs =
    MonMap.filter (fun m _ ->
        match Mon.as_var m with
        | Some v -> VarSet.mem v keepvs || not (VarSet.mem v elimvs)
        | None -> true) eqs in
  (*let ineqs =
    List.filter (fun (v,_) ->
    VarSet.mem v keepvs || not (VarSet.mem v elimvs)) ineqs in*)
  let ans = ans_to_num_formula (eqs, ineqs, optis, suboptis) in
  let ans =
    match localvs with
    | None -> prune_redund ~cmp_v ~cmp_w guard ans
    | Some localvs ->                   (* FIXME: when not initstep *)
      let more_guard, res = List.partition
          (fun c -> VarSet.is_empty (VarSet.inter localvs (fvs_atom c)))
          ans in
      prune_redund ~cmp_v ~cmp_w (more_guard @ guard) res in
  let vs = VarSet.inter elimvs (fvs_formula ans) in
  (*[* Format.printf "NumS.simplify:@\nres=%a@\n%!" pr_formula ans; *]*)
  VarSet.elements vs, ans

let converge q ?(recover_caps=false) ?localvs ?(guard=[]) ?suppliers ~initstep cnj1 cnj2 =
  let cmp_v = make_cmp q in
  let cmp_w = order_rows cmp_v in
  (*let params = map_opt params
    (List.fold_left
    (fun acc (_,ps) -> VarSet.union acc ps) VarSet.empty) in*)
  let eqs1, ineqs1, optis1, suboptis1 =
    solve ~cnj:cnj1 ~cmp_v ~cmp_w q.uni_v in
  let eqs2, ineqs2, optis2, suboptis2 =
    solve ~cnj:cnj2 ~cmp_v ~cmp_w q.uni_v in
  let ans1 = ans_to_num_formula (eqs1, ineqs1, optis1, suboptis1) in
  let ans2 = ans_to_num_formula (eqs2, ineqs2, optis2, suboptis2) in
  let eq2ineq = function
    | Eq (t1, t2, lc) -> [Leq (t1, t2, lc); Leq (t2, t1, lc)]
    | a -> [a] in
  let ans1 = concat_map eq2ineq ans1
  and ans2 = concat_map eq2ineq ans2 in
  let new_atoms = cnj2 @ ans2 in
  (* A coarse generalization can forget a bound shared by all suppliers.
     Solve their projected branches only if the summary cannot prove it. *)
  let interface, branch_states = match suppliers with
    | None -> VarSet.empty, []
    | Some (interface, branches) ->
        let branch cnj = lazy (
          try Some (solve ~cnj ~cmp_v ~cmp_w q.uni_v)
          with Terms.Contradiction _ -> None) in
        interface, List.map branch branches in
  let keep atom =
    List.exists (eq_atom atom) new_atoms ||
    let eqn, ineqn, opti, subopti = split_flatten ~cmp_v [atom] in
    let proves (eqs, ineqs, optis, suboptis) =
      implies ~cmp_v ~cmp_w q.uni_v eqs ineqs optis suboptis
        eqn ineqn opti subopti in
    proves (eqs2, ineqs2, optis2, suboptis2) ||
    (branch_states <> [] && VarSet.subset (fvs_atom atom) interface &&
     List.for_all (fun state -> match Lazy.force state with
       | Some state -> proves state
       | None -> true) branch_states) in
  let old = List.filter keep (cnj1 @ ans1) in
  let res = if not recover_caps then old else
    (* For one pass narrow a retained max bound when the supplier keeps
       one arm and tightens the other by a constant on the same indices. *)
    let smaller a b = match diff ~cmp_v a b with
      | [], c, _ -> c >/ !/0
      | _ -> false in
    let narrows (a,b) (c,d) =
      (equal_w ~cmp_v a c && smaller b d) || (equal_w ~cmp_v a d && smaller b c) ||
      (equal_w ~cmp_v b c && smaller a d) || (equal_w ~cmp_v b d && smaller a c) in
    let _, _, _, retained = split_flatten ~cmp_v old in
    let caps = List.filter (fun pair ->
        VarSet.subset (fvs_2w pair) interface && List.exists (narrows pair) retained)
        suboptis2 in
    List.map expand_subopti caps @ old in
  let more_guard, res =
    match localvs with
      | Some localvs when not initstep ->
        List.partition
          (fun c -> VarSet.is_empty (VarSet.inter localvs (fvs_atom c)))
          res
      | _ -> [], res in
  (*[* Format.printf "NumS.converge:@\nans1=@ %a@\nans2=@ %a@\nres=@ %a@\n%!"
    pr_formula ans1 pr_formula ans2 pr_formula res; *]*)
  prune_redund ~cmp_v ~cmp_w (more_guard @ guard) res


type state = w_subst * ineqs * optis * suboptis
let empty_state = MonMap.empty, MonMap.empty, [], []

let state_has_nonlinear (eqs, ineqs, optis, suboptis) =
  MonMap.exists (fun m w -> Mon.degree m >= 2 || w_has_nonlinear w) eqs ||
  MonMap.exists (fun m (wl, wr) ->
      Mon.degree m >= 2 || affine_exists w_has_nonlinear wl ||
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

let state_ordered ~cmp_v (eqs, ineqs, optis, suboptis) =
  let cmp_m = cmp_mon cmp_v in
  let rec sorted_mons = function
    | [] | [_] -> true
    | (m1, _) :: ((m2, _) :: _ as rest) -> cmp_m m1 m2 < 0 && sorted_mons rest in
  let sorted_w (mons, _, _) = sorted_mons mons in
  let pivoted m mons =
    (match mons with [] -> true | (m0, _) :: _ -> cmp_m m m0 < 0) &&
    sorted_mons mons in
  MonMap.for_all (fun m (mons, _, _) -> pivoted m mons) eqs &&
  MonMap.for_all (fun m (wl, wr) ->
      CombMap.for_all (fun mons _ -> pivoted m mons) wl &&
      CombMap.for_all (fun mons _ -> pivoted m mons) wr)
    ineqs &&
  List.for_all (fun (w1, w2) -> sorted_w w1 && sorted_w w2) optis &&
  List.for_all (fun (w1, w2) -> sorted_w w1 && sorted_w w2) suboptis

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

(* A provider whose premise is a subformula of this guard holds here.
   Requiring fewer premise atoms orders the proofs of all imported facts.
   Every provider keeps its conclusion, including the unconditional ones. *)
let abd q ~bvs ~xbvs ?orig_ren ?b_of_v ~upward_of ~nonparam_vars ?(required=true)
    ~discard ?(iter_no=2) ?trace_site ?caller_checks ?(round_int=false) brs =
  let run_split ~kept_dead ~kept_dead_budget split fixed_for =
    abd_branches ~round_int ~kept_dead ~kept_dead_budget ~split fixed_for q ~bvs ~xbvs
      ?orig_ren ?b_of_v ~upward_of ~nonparam_vars ~discard
      ?caller_checks brs in
  (* Establishing witness equations first can leave no answer where the
     whole conclusion has one: the moving-floor climb loses its stationary
     calls that way. Abduce from the original branches when the split
     ones fail, within the candidate budget of a retry. Keep the split
     attempt's failure when both fail, preserving split's step and
     candidate hints and dropping split's [abd_fail_flag] only when
     unsplit finishes within budget. *)
  let run retry_kind fixed_for =
    let pre_split_deadcode = !deadcode_flag in
    let split = ref true and kept_dead = ref false and kept_dead_budget = ref None in
    match run_split ~kept_dead ~kept_dead_budget split fixed_for with
    | ans ->
      let retry_budget = match retry_pool_usage () with
        | Some _ as b -> b
        | None -> !kept_dead_budget in
      Trace.num_abd ~iter_no ~site:trace_site ~retry:retry_kind
        ~split:(if !split then Trace.Split else Trace.Unsplit)
        ~kept_dead:!kept_dead ~round_int ?retry_budget ();
      ans
    | exception (Terms.Suspect _ as e)
      when !split && Strategy.on Strategy.unsplit_retry ->
      let timed_out = !abd_timeout_flag and exhausted = !abd_candidates_flag
      and failed = !abd_fail_flag and deadcode = !deadcode_flag in
      let keep_split_failure () =
        abd_timeout_flag := timed_out;
        abd_candidates_flag := exhausted;
        abd_fail_flag := failed;
        deadcode_flag := deadcode in
      deadcode_flag := pre_split_deadcode;
      let unsplit_kept_dead = ref false in
      let unsplit () =
        (* [unsplit] always runs inside the unsplit-fallback pool or an outer
           pool, so [retry_pool_usage ()] already carries the active budget. *)
        let ans = run_split ~kept_dead:unsplit_kept_dead
            ~kept_dead_budget:(ref None) (ref false) fixed_for in
        Trace.num_abd ~iter_no ~site:trace_site ~retry:retry_kind
          ~split:Trace.Unsplit_fallback ~kept_dead:!unsplit_kept_dead
          ~round_int ?retry_budget:(retry_pool_usage ()) ();
        ans in
      try
        match with_retry_pool ~kind:"unsplit-fallback" ~limit:!abd_timeout_count unsplit with
        | Some ans -> ans
        | None -> keep_split_failure (); raise e
      with
      | Terms.Suspect _ | Terms.Contradiction _ ->
        (* Keep split's step and candidate hints whenever split did not finish.
           When unsplit finishes within budget and split tripped only
           [abd_fail_flag] from separating equations from extrema, keep
           unsplit's clean verdict. *)
        if timed_out || exhausted
           || !abd_timeout_flag || !abd_candidates_flag || !abd_fail_flag then
          keep_split_failure ();
        raise e
      | Projection_limit ->
        keep_split_failure (); raise e
      | Failure msg when msg = "int_of_big_int" -> keep_split_failure (); raise e
      | exn -> keep_split_failure (); raise exn in
  match (try run Trace.Direct (fun _ -> MonMap.empty) with Terms.Suspect _ as first ->
    (* A retry may check as many candidates as one search may take steps.
       The retries that succeed in the examples check under a hundred
       candidates; the ones that fail could check a million. When the
       budget runs out, the retry has failed and the original failure
       stands, with the hint that a larger budget might help. *)
    let exhausted = ref false in
    let first_timed_out = !abd_timeout_flag and first_failed = !abd_fail_flag
    and first_exhausted = !abd_candidates_flag in
    let attempt f = try f () with
      | Terms.Contradiction _ | Terms.Suspect _ | Projection_limit -> None
      | Failure msg when msg = "int_of_big_int" -> None in
    let retry retry_kind fixed_for =
      let kind = match retry_kind with
        | Trace.Const_global -> "const-retry-global"
        | Trace.Const_local -> "const-retry-local"
        | Trace.Direct -> assert false in
      attempt (fun () ->
          match with_retry_pool ~kind ~limit:!abd_timeout_count (fun () ->
              run retry_kind fixed_for) with
          | Some answer -> Some answer
          | None -> exhausted := true; None) in
    let give_up () =
      abd_timeout_flag := first_timed_out || !exhausted;
      abd_fail_flag := first_failed;
      abd_candidates_flag := first_exhausted;
      raise first in
    let given = concat_map (function _,_,[],c -> c | _ -> []) brs in
    let used = vars_of_map (fun (_,_,d,_) -> fvs_formula d) brs in
    if VarSet.is_empty used then give_up ();
    let providers = map_some (function
        | _,_,(_::_ as d),(_::_ as c) -> Some (List.length d,d,c)
        | _ -> None) brs in
    let guards = lazy (unique_sorted (List.map (fun (_,_,d,_) -> d) brs)) in
    let has_candidate =
      given <> [] ||
      (providers <> [] &&
       List.exists (fun d ->
           let size = List.length d in
           List.exists (fun (n,p,_) -> n < size && subformula p d) providers)
         (Lazy.force guards)) in
    if not has_candidate || not (Strategy.on Strategy.fixed_for_retry) then give_up ();
    let constants vars cnj =
      attempt (fun () ->
          let eqs,_,_,_ = satisfiable_case_charged
              ~charge:(search_row_charge "abd.retry_constants") (fun _ _ -> true) cnj in
          Some (MonMap.filter (fun m (vs,_,_) ->
              match Mon.as_var m with
              | Some v -> vs=[] && VarSet.mem v vars
              | None -> false) eqs)) in
    let global = match constants used given with
      | None -> give_up () | Some fixed -> fixed in
    let result = if MonMap.is_empty global then None else
        retry Trace.Const_global (fun _ -> global) in
    match result with Some answer -> answer | None ->
      if providers=[] then give_up ();
      let local = map_some (fun d ->
          let size = List.length d in
          let supplied = concat_map (fun (n,p,c) ->
              if n < size && subformula p d then c else []) providers in
          if supplied=[] then None else
            match constants (fvs_formula d) (given @ d @ supplied) with
            | Some fixed when not (MonMap.for_all (fun m _ -> MonMap.mem m global) fixed) ->
              Some (d,fixed)
            | _ -> None) (Lazy.force guards) in
      if local=[] then give_up ();
      let fixed_for d = try List.assoc d local with Not_found -> global in
      match retry Trace.Const_local fixed_for with
      | Some answer -> answer | None -> give_up ()) with
  | answer -> answer
  | exception Projection_limit ->
    if required then
      Option.iter (fun budget -> budget.projection_exhausted ()) !active_guard_budget;
    let loc = List.fold_left (fun loc (_, _, prem, concl) ->
        List.fold_left (fun loc atom -> loc_union loc (atom_loc atom)) loc (prem @ concl))
        dummy_loc brs in
    raise (Terms.NoAnswer (Num_sort, abd_projection_limit_msg, None, loc))


let intersect_integer_bound (lo, hi) (b, d) =
  let tighten op x = function None -> Some x | Some y -> Some (op x y) in
  if b </ !/0 then tighten max_num (ceiling_num (d // b)) lo, hi
  else if b >/ !/0 then lo, tighten min_num (floor_num (d // b)) hi
  else if d </ !/0 then raise Not_found else lo, hi

let interval_rows phi =
  concat_map (function
      | Leq_w w -> [w]
      | Eq_w w -> [w; mult !/(-1) w]
      | Opti_w _ | Subopti_w _ -> []) (flatten_formula ~cmp_v:compare phi)

let two_variable_bounds x y phi =
  map_some (fun (vars, c, _) ->
      if List.exists (fun (m, _) -> m <> [x] && m <> [y]) vars then None else
      let coef v = try List.assoc [v] vars with Not_found -> !/0 in
      Some (coef x, coef y, minus_num c)) (interval_rows phi)

let finite_integer_bounds rows =
  match List.fold_left intersect_integer_bound (None, None) rows with
  | Some lo, Some hi when lo <=/ hi -> lo, hi
  | _ -> raise Not_found

let package_offsets (formal, result, post) =
  finite_integer_bounds (map_some (fun (a, b, d) ->
      if a =/ minus_num b then Some (b, d) else None)
      (two_variable_bounds formal result post))

(* Restrict the scalar call parameter at each sampled input, then eliminate
   the intercept from lo <= slope * input + intercept <= hi. *)
let sample_interval_keys ~piecewise ~index ~key ~samples ~bands ~package pre loc =
  let first, last = package_offsets package in
  let input_rows = two_variable_bounds index key pre in
  let at x =
    let bounds = finite_integer_bounds (List.map (fun (a,b,d) -> b, d -/ a */ x) input_rows) in
    let avoid intervals (l,u) =
      let left = !/l -/ last -/ !/1 and right = !/u -/ first +/ !/1 in
      concat_map (fun (lo,hi) ->
          (if lo <=/ left then [lo, min_num hi left] else []) @
          (if right <=/ hi then [max_num lo right, hi] else [])) intervals in
    match List.fold_left avoid [bounds] bands with
    | (lo,hi) :: rest when piecewise || rest = [] -> x,lo,hi
    | _ -> raise Not_found in
  let sample x =
    let point = Eq (Lin (1,1,index), Cst (x,1), loc) in
    match satisfiable (point :: pre) with
    | Left _ -> None
    | Right _ -> Some (at (!/x)) in
  (* A scalar argument may have no indexed constructors. Unary bounds and
     the arms of a written min/max can still name its observations. *)
  let samples = if samples <> [] || not piecewise then samples else
      let endpoints = function
        | [([v],a)], b, _ when v = index ->
          let root = minus_num b // a in
          map_some (fun n -> try Some (int_of_num n) with
              Failure msg when msg = "int_of_big_int" -> None) [floor_num root; ceiling_num root]
        | _ -> [] in
      concat_map (function
          | Eq_w w | Leq_w w -> endpoints w
          | Opti_w (a,b) | Subopti_w (a,b) -> endpoints a @ endpoints b)
        (flatten_formula ~cmp_v:compare pre) in
  map_some sample (unique_sorted samples)

let fit_interval_calls ?(piecewise=true) ~index ~key ~samples ~bands ~package pre loc =
  try
    let rows = sample_interval_keys ~piecewise ~index ~key ~samples ~bands ~package pre loc in
    let line rows (lower,upper) =
      let slope = match lower, upper with
        | Some a, Some b when a >/ b -> raise Not_found
        | Some a, _ when a >/ !/0 -> a
        | _, Some b when b </ !/0 -> b
        | _ -> !/0 in
      let offset (x,lo,_) = lo -/ slope */ x in
      let intercept = match rows with
        | first :: rest -> List.fold_left (fun c row -> max_num c (offset row)) (offset first) rest
        | [] -> raise Not_found in
      slope, intercept in
    (* Every line must clear every lower bound. Each additional upper row
       restricts its slope, even if the line is active on only a prefix. *)
    let cap rows bounds (y,_,hi) = List.fold_left (fun bounds (x,lo,_) ->
        intersect_integer_bound bounds (y -/ x, hi -/ lo)) bounds rows in
    let representable n =
      let v = int_of_num n in
      (* Extremum terms are also stored with their sign reversed. *)
      if v = min_int then raise Not_found else v in
    let term (m,c) = add (Lin (representable m,1,index)) (Cst (representable c,1)) in
    let key_term = Lin (1,1,key) in
    let envelope reflect =
      let signed a = if reflect then minus_num a else a in
      let rows = if reflect then List.map (fun (x,l,u) -> x, signed u, signed l) rows else rows in
      let empty = None, None in
      let rec cover lines bounds = function
        | [] -> List.rev (line rows bounds :: lines)
        | row :: rest ->
          let next = cap rows bounds row in
          match next with
          | Some a, Some b when a >/ b ->
            let previous = line rows bounds in
            let start = cap rows empty row in
            (match start with Some l, Some u when l >/ u -> raise Not_found | _ -> ());
            cover (previous :: lines) start rest
          | _ -> cover lines next rest in
      let lines = cover [] empty rows in
      let extremum out a b =
        let side x = if reflect then NumDefs.diff x out else NumDefs.diff out x in
        Opti (side a, side b, loc) in
      let rec graph = function
        | [a;b] -> [extremum key_term a b]
        | a::b::rest ->
          let tmp = Lin (1,1,Terms.fresh_num_var ()) in
          extremum tmp a b :: graph (tmp::rest)
        | _ -> raise Not_found in
      graph (List.map (fun (m,c) -> term (signed m,signed c)) lines) in
    (* Join the sampled lower endpoints with integer slopes. Across a gap
       of d units use floor(dy/d), then its successor on the last remainder
       units. A slope change contributes delta * max(0, x - breakpoint). *)
    let interpolate () =
      let rec segments = function
        | (x,lo,_) :: ((y,next,_) :: _ as tail) ->
          let dx = y -/ x and dy = next -/ lo in
          let slope = floor_num (dy // dx) in
          let remainder = dy -/ slope */ dx in
          let rest = segments tail in
          (x,slope) :: (if remainder =/ !/0 then rest else (y -/ remainder,slope +/ !/1) :: rest)
        | _ -> [] in
      match rows, segments rows with
      | (_,lo,_) :: _, (x,slope) :: rest ->
        let initial = term (slope, lo -/ slope */ x) in
        let _, hinges, sum = List.fold_left (fun (old, hinges, sum) (at, slope) ->
            if old =/ slope then old, hinges, sum else
            let step = Terms.fresh_num_var () in
            let neg_step = Lin (-1,1,step) in
            let shifted = add neg_step (term (!/1, minus_num at)) in
            slope, Opti (neg_step, shifted, loc) :: hinges,
            Lin (representable (slope -/ old),1,step) :: sum)
            (slope, [], [initial]) rest in
        Eq (key_term, Add (List.rev sum), loc) :: List.rev hinges
      | _ -> raise Not_found in
    let attempt f = try Some (f ()) with Not_found -> None
      | Failure msg when msg = "int_of_big_int" -> None in
    match rows with
    | [] -> []
    | [_] when not piecewise -> []
    | _ ->
      let affine () =
        let slopes = List.fold_left (cap rows) (None,None) rows in
        [Eq (key_term, term (line rows slopes), loc)] in
      (match attempt affine with
       | Some answer -> [answer]
       | None when piecewise ->
         map_some attempt [(fun () -> envelope false); (fun () -> envelope true); interpolate]
       | None -> [])
  with Not_found -> []
     | Failure msg when msg = "int_of_big_int" -> []

let fit_interval_call ~index ~key ~samples ~bands ~package pre loc =
  match fit_interval_calls ~piecewise:false ~index ~key ~samples ~bands ~package pre loc with
  | [[a]] -> Some a | _ -> None

(* Choose the greatest legal key under the written upper bounds, or the
   least above the lower bounds by reflection. The only observations used
   in a bound are indices exposed by arguments of the recursive call. *)
let symbolic_interval_calls ~inputs ~key ~bands ~package pre loc =
  let cmp_v = compare in
  let const x = [], x, loc in
  let var v = [[v],!/1], !/0, loc in
  let fresh () = var (Terms.fresh_num_var ()) in
  let rows = interval_rows pre in
  let graph first last sign =
    let cap (vars,c,_) =
      let coef = try List.assoc [key] vars with Not_found -> !/0 in
      let vars = List.remove_assoc [key] vars in
      if coef */ sign <=/ !/0 ||
         List.exists (fun (m,_) -> match Mon.as_var m with
             | Some v -> not (VarSet.mem v inputs)
             | None -> true) vars
      then None else
      let vars,c,_ = mult (minus_num sign // coef) (vars,c,loc) in
      if List.for_all (fun (_,a) -> is_integer_num a) vars
      then Some (vars, floor_num c, loc) else None in
    let caps = unique_sorted ~cmp:nonq_cmp_w (map_some cap rows) in
    let forbidden = List.map (fun (l,u) ->
        let a = !/l -/ last and b = !/u -/ first in
        if sign =/ !/1 then a,b else minus_num b,minus_num a) bands in
    (* Stepping below a lower band cannot reenter a band already passed.
       Coalesce adjacent or overlapping integer bands to shorten the graph. *)
    let merge acc (a,b) = match acc with
      | (l,u)::rest when a <=/ u +/ !/1 -> (l,max_num b u)::rest
      | _ -> (a,b)::acc in
    let holes = List.fold_left merge [] (List.sort (fun (a,_) (b,_) -> compare_num a b) forbidden) in
    let extremum minimum out a b =
      let side x =
        let vs,c,_ as w = if minimum then diff ~cmp_v out x else diff ~cmp_v x out in
        (* Negation is used by the term representation as well. *)
        let fits n = abs_num n <=/ !/max_int in
        if not (fits c && List.for_all (fun (_,a) -> fits a) vs) then raise Not_found;
        expand_w w in
      Opti (side a, side b, loc) in
    let rec remove x atoms = function
      | [] -> raise Not_found
      | (a,b)::rest ->
        (* The ramp is a-1 at b and b+1 at the next integer. Clipping
           it between a-1 and x gives x outside [a,b] and a-1 inside. *)
        let slope = b -/ a +/ !/2 in
        let floor = const (a -/ !/1) in
        let ramp = sum_w ~cmp_v floor (mult slope (diff ~cmp_v x (const b))) in
        let step = fresh () in
        let out = if rest = [] then mult sign (var key) else fresh () in
        let atoms = extremum true out x step :: extremum false step floor ramp :: atoms in
        if rest = [] then List.rev atoms else remove out atoms rest in
    match caps with
    | [] -> raise Not_found
    | first::rest ->
      let bound,atoms = List.fold_left (fun (x,atoms) upper ->
          let out = fresh () in out, extremum true out x upper :: atoms) (first,[]) rest in
      remove bound atoms holes in
  try
    let first,last = package_offsets package in
    map_some (fun sign -> try Some (graph first last sign) with
        | Not_found -> None
        | Failure msg when msg = "int_of_big_int" -> None) [!/1; !/(-1)]
  with Not_found -> []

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
    List.exists (fun (m, _) -> Mon.degree m >= 2 && mon_has_any vars m) mons in
  let check_exact eqs bounds =
    if exact &&
       (MonMap.exists (fun m w ->
            (Mon.degree m >= 2 && mon_has_any vars m) || hidden_nonlinear_w w) eqs ||
        MonMap.exists (fun m (wl, wr) ->
            (Mon.degree m >= 2 && mon_has_any vars m) ||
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
        let pair = subst_2w ~cmp_v eqs pair in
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

(* Linear-only helpers for cyclic-value routines ([Cycles]). Any row with a
   degree >= 2 monomial raises [Not_found], so linear point/polyhedron checks
   never accept spurious monomial-relaxed solutions. *)
module CycleLinear = struct
  type lin_w = (var_name * num) list * num * loc
  type w = lin_w
  type w_subst = w VarMap.t
  type w_atom =
    | Eq_w of w | Leq_w of w | Opti_w of (w * w) | Subopti_w of (w * w)

  let lin_of_w (mons, c, lc) : lin_w =
    List.map (function [v], k -> v, k | _ -> raise Not_found) mons, c, lc

  let w_of_lin (vs, c, lc) : (mon * num) list * num * loc =
    List.map (fun (v, k) -> [v], k) vs, c, lc

  let compare_comb vars1 vars2 =
    let rec loop = function
      | [], [] -> 0
      | [], _ -> -1
      | _, [] -> 1
      | (v1, k1)::vars1, (v2, k2)::vars2 ->
        let c = compare v1 v2 in
        if c <> 0 then c
        else
          let c = compare_num k1 k2 in
          if c <> 0 then c
          else loop (vars1, vars2) in
    loop (vars1, vars2)

  module CombMap = Map.Make (struct
      type t = (var_name * num) list
      let compare = compare_comb
    end)

  let state_cmp_v = state_cmp_v
  let zero_p (vs, c, _) = vs = [] && c =/ !/0
  let fvs_w (vs, _, _) = vars_of_list (List.map fst vs)
  let mult c (vs, cst, lc) = List.map (fun (v, k) -> v, c */ k) vs, c */ cst, lc
  let norm_w ~cmp_v w = lin_of_w (norm_w ~cmp_v (w_of_lin w))
  let sum_w ~cmp_v w1 w2 = lin_of_w (sum_w ~cmp_v (w_of_lin w1) (w_of_lin w2))
  let diff ~cmp_v w1 w2 = lin_of_w (diff ~cmp_v (w_of_lin w1) (w_of_lin w2))
  let equal_w ~cmp_v w1 w2 = zero_p (diff ~cmp_v w1 w2)
  let compare_w ~cmp_v w1 w2 =
    match diff ~cmp_v w1 w2 with
    | [], cst, _ -> Num.compare_num cst !/0
    | (_, k)::_, _, _ -> Num.compare_num k !/0
  let subst_w ~cmp_v sb w =
    let sb = VarMap.fold (fun v rhs acc -> MonMap.add [v] (w_of_lin rhs) acc) sb MonMap.empty in
    lin_of_w (subst_w ~cmp_v sb (w_of_lin w))
  let flatten ~cmp_v a =
    match flatten ~cmp_v a with
    | Eq_w w -> Eq_w (lin_of_w w)
    | Leq_w w -> Leq_w (lin_of_w w)
    | Opti_w (w1, w2) -> Opti_w (lin_of_w w1, lin_of_w w2)
    | Subopti_w (w1, w2) -> Subopti_w (lin_of_w w1, lin_of_w w2)
  let split_flatten ~cmp_v phi =
    let eq, leq, opt, subopt = split_flatten ~cmp_v phi in
    List.map lin_of_w eq, List.map lin_of_w leq,
    List.map (fun (a, b) -> lin_of_w a, lin_of_w b) opt,
    List.map (fun (a, b) -> lin_of_w a, lin_of_w b) subopt
  let expand_cst = expand_cst
  let expand_w w = expand_w (w_of_lin w)
  let expand_atom equ w = expand_atom equ (w_of_lin w)
  let taut_ineq (vs, c, _) = vs = [] && c <=/ !/0
  let integer_w (vars, cst, _) =
    Num.is_integer_num cst &&
    List.for_all (fun (v, c) -> var_sort v = Int_sort && Num.is_integer_num c) vars
  let subsort_w v w =
    var_sort v <> Int_sort || integer_w w
end

let cycle_rows phi =
  let open CycleLinear in
  let eq,leq,opt,subopt = split_flatten ~cmp_v:state_cmp_v phi in
  if opt<>[] || subopt<>[] then raise Not_found;
  eq @ List.map (mult !/(-1)) eq @ leq

let eval_w point (vs,c,_) = List.fold_left (fun r (v,k) ->
    try r +/ k */ VarMap.find v point with Not_found -> r) c vs

(* Incremental feasibility for linear half-spaces in a small public space.
   If the current feasible point violates a new closed half-space, their
   intersection is feasible exactly when its boundary contains a feasible
   point. Substitution on that boundary removes a coordinate. *)
let cycle_point ?(pivot=(fun () -> ())) rows =
  let open CycleLinear in
  let rec solve rows =
    let rec add point kept = function
      | [] -> Some point
      | row::rest when eval_w point row <=/ !/0 -> add point (row::kept) rest
      | ([],_,_)::_ -> None
      | (((v,k)::vs,c,lc) as row)::rest ->
        pivot ();
        let boundary = mult (!/(-1) // k) (vs,c,lc) in
        let replace = subst_w ~cmp_v:state_cmp_v (VarMap.singleton v boundary) in
        match solve (List.rev_map replace kept) with
        | None -> None
        | Some p -> add (VarMap.add v (eval_w p boundary) p) (row::kept) rest in
    add VarMap.empty [] rows in
  solve rows

(* Normalize a row by the magnitude of its leading coefficient so positive
   scalar multiples share a direction while keeping their sign. *)
let normalize_cycle_row ((vs,c,_) as w) =
  let lead = match vs with (_,k)::_ -> k | [] -> c in
  if lead =/ !/0 then w else CycleLinear.mult (!/1 // abs_num lead) w

(* Same normalized linear part with a smaller or equal constant is implied
   without calling the LP solver. *)
let row_dominated (vs1,c1,_) (vs2,c2,_) =
  c1 <=/ c2 && List.length vs1 = List.length vs2 &&
  List.for_all2 (fun (v1,k1) (v2,k2) -> v1 = v2 && k1 =/ k2) vs1 vs2

(* A nonempty polyhedron entails a row iff its homogenized cone has no
   point with violation at least one. A recession violation can be added to
   any feasible base point. Keep all intermediate coefficients rational.
   Returns [None] on entailment or [Some (q, scale)] violating [row]. *)
let cycle_entails_counterexample ?lp_count ?pivot parent loc =
  let open CycleLinear in
  let cmp_v = state_cmp_v and scale = Terms.fresh_num_var () in
  let lift (vs,c,lc) = norm_w ~cmp_v ((scale,c)::vs,!/0,lc) in
  let cone = ([scale,!/(-1)],!/0,loc)::List.map lift parent in
  let norm_parent = List.map normalize_cycle_row parent in
  fun ((vars,c,_) as row) ->
    if vars=[] then (if c <=/ !/0 then None else Some (VarMap.empty, !/1))
    else
      let norm_row = normalize_cycle_row row in
      if List.exists (row_dominated norm_row) norm_parent then None
      else (
        (match lp_count with Some r -> incr r | None -> ());
        let vs,_,lc = mult !/(-1) (lift row) in
        match cycle_point ?pivot ((vs,!/1,lc)::cone) with
        | None -> None
        | Some q ->
          let s = try VarMap.find scale q with Not_found -> !/0 in
          Some (VarMap.remove scale q, s))

let cycle_entails ?pivot parent loc =
  let ce = cycle_entails_counterexample ?pivot parent loc in
  fun row -> ce row = None

(* Turn a homogenized violation [(q, s)] of [row] into a feasible point of
   [parent] where [row > 0], shifting [pt] along a recession ray when [s = 0]. *)
let witness_point pt (q, s) row =
  if s >/ !/0 then VarMap.map (fun x -> x // s) q
  else
    let v0 = eval_w pt row in
    let t = max_num !/1 (!/1 -/ v0) in
    VarMap.merge (fun _ a b -> match a, b with
        | Some x, Some y -> Some (x +/ t */ y)
        | Some x, None -> Some x
        | None, Some y -> Some (t */ y)
        | None, None -> None) pt q

(* Isolate an index in an affine row. For a negative coefficient an
   inequality gives a lower bound on this index. *)
let cycle_bound v (vs,c,lc) =
  let k = List.assoc v vs in
  k,CycleLinear.mult (!/(-1) // k) (List.remove_assoc v vs,c,lc)

(* Two lower bounds can compute |u| at a fresh witness. Keep the original
   rows as evidence, including their orientation, regardless of row order. *)
let cycle_abs v allowed rows =
  let open CycleLinear in
  let bounds = map_some (fun row -> try
      let k,rhs = cycle_bound v row in
      if k </ !/0 && VarSet.subset (fvs_w rhs) allowed then Some (rhs,row) else None
    with Not_found -> None) rows in
  let rec pair = function
    | [] -> raise Not_found
    | (u,r)::rest ->
      let opposite = mult !/(-1) u in
      try let _,s = List.find (fun (w,_) -> equal_w ~cmp_v:state_cmp_v w opposite) bounds in
          u,[r;s]
      with Not_found -> pair rest in
  pair bounds

(* Build an acyclic, sort-valid equality substitution from the equalities
   present in [parent] (opposing inequality pairs [w <= 0] and [-w <= 0],
   which [cycle_rows] emits for every [Eq] atom). Used to reduce candidate
   witnesses like [n/2] to [m] when the premise asserts [n = 2 m]. *)
let premise_eq_subst hidden parent =
  let open CycleLinear in
  let cmp_v = state_cmp_v in
  let eqs = List.filter (fun w ->
      List.exists (equal_w ~cmp_v (mult !/(-1) w)) parent) parent in
  let rec solve sb = function
    | [] -> sb
    | row :: rest ->
      let (vs, _, _) as row = subst_w ~cmp_v sb row in
      let candidates = List.filter_map (fun (v, k) ->
          if VarSet.mem v hidden || k =/ !/0 then None else
          let rhs = snd (cycle_bound v row) in
          if subsort_w v rhs then Some (v, k, rhs) else None) vs in
      let pick = match List.find_opt (fun (_, k, _) -> abs_num k =/ !/1) candidates with
        | Some hit -> Some hit
        | None -> (match candidates with hit :: _ -> Some hit | [] -> None) in
      match pick with
      | None -> solve sb rest
      | Some (v, _, rhs) ->
        let step = VarMap.singleton v rhs in
        let sb = VarMap.add v rhs (VarMap.map (subst_w ~cmp_v step) sb) in
        solve sb rest in
  solve VarMap.empty eqs

(* A written lift can give straight-line definitions for its private
   indices. Choose a tight absolute value when the caller settles its sign.
   The remaining rows are verified on the full caller after substitution. *)
let cycle_opening parent hidden eq leq loc =
  let open CycleLinear in
  let cmp_v = state_cmp_v and entails = cycle_entails parent loc in
  let prem_sb = premise_eq_subst hidden parent in
  let normalize v w =
    if subsort_w v w then Some w
    else
      let w' = subst_w ~cmp_v prem_sb w in
      if subsort_w v w' then Some w' else None in
  let known = VarSet.diff (List.fold_left (fun vs w -> VarSet.union vs (fvs_w w))
      VarSet.empty (eq @ leq)) hidden in
  let rec open_rows pending eq leq =
    if VarSet.is_empty pending then
      List.for_all entails (eq @ List.map (mult !/(-1)) eq @ leq)
    else
      let from_eq = map_some (fun row -> match VarSet.elements (VarSet.inter pending (fvs_w row)) with
          | [v] ->
            Option.map (fun w -> v, w) (normalize v (snd (cycle_bound v row)))
          | _ -> None) eq in
      let choices = if from_eq<>[] then from_eq else
          map_some (fun v -> try
              let u,_ = cycle_abs v known leq in
              match normalize v u with
              | None -> None
              | Some u ->
                let neg = mult !/(-1) u in
                if entails neg then Some (v,u) else if entails u then Some (v,neg) else None
            with Not_found -> None) (VarSet.elements pending) in
      if choices=[] then false else
      let sb = varmap_of_assoc choices in
      let replace = subst_w ~cmp_v sb in
      open_rows (VarSet.diff pending (varmap_domain sb)) (List.map replace eq) (List.map replace leq) in
  open_rows (VarSet.inter hidden (List.fold_left (fun vs w -> VarSet.union vs (fvs_w w))
      VarSet.empty (eq @ leq))) eq leq

let cycle_coefficient v vs = try List.assoc v vs with Not_found -> !/0

(* The projection of a conjunctive lift is convex. On each line through a
   caller cell it suffices to open the finite endpoints and lift its unbounded
   directions into the recession cone. Recurse on endpoint hyperplanes. This
   checks whole caller families even when a tight witness changes sign. *)
let cycle_fibres parent hidden eq leq loc =
  let open CycleLinear in
  let cmp_v = state_cmp_v and budget = ref !abd_timeout_count in
  let vars rows = List.fold_left (fun vs w -> VarSet.union vs (fvs_w w)) VarSet.empty rows in
  let feasible = function [] -> true | rows -> cycle_point rows<>None in
  let rec cover parent eq leq =
    if !budget<=0 then false else (
      decr budget;
      not (feasible parent) || cycle_opening parent hidden eq leq loc ||
      if VarSet.exists (fun v -> var_sort v = Int_sort) hidden then false else
      let public = VarSet.diff (vars (parent @ eq @ leq)) hidden in
      if VarSet.is_empty public then false else
      let pivot v =
        let lower,upper = List.fold_left (fun (lo,hi) row -> try
            let k,w = cycle_bound v row in if k </ !/0 then w::lo,hi else lo,w::hi
          with Not_found -> lo,hi) ([],[]) parent in
        let unique = unique_sorted ~cmp:(compare_w ~cmp_v) in
        let lower = unique lower and upper = unique upper in
        try let fixed = List.find (fun l -> List.exists (equal_w ~cmp_v l) upper) lower in
            1,v,[fixed],[]
        with Not_found ->
          let ends = unique (lower @ upper) in
          let ends = if ends=[] then [[],!/0,loc] else ends in
          let rays = (if lower=[] then [!/(-1)] else []) @ (if upper=[] then [!/1] else []) in
          List.length ends+List.length rays,v,ends,rays in
      let _,v,ends,rays = List.hd (List.sort (fun (a,_,_,_) (b,_,_,_) -> compare a b)
          (List.map pivot (VarSet.elements public))) in
      List.for_all (fun sign ->
          let at_infinity (vs,_,lc) = List.filter (fun (p,_) -> VarSet.mem p hidden) vs,
            sign */ cycle_coefficient v vs,lc in
          cycle_opening [] hidden (List.map at_infinity eq) (List.map at_infinity leq) loc) rays &&
      List.for_all (fun w ->
          let replace = subst_w ~cmp_v (VarMap.singleton v w) in
          cover (List.filter (fun row -> not (taut_ineq row)) (List.map replace parent))
            (List.map replace eq) (List.map replace leq)) ends) in
  cover parent eq leq

(* A definition of a hidden index: a linear term, or the absolute value of
   one. Each term mentions only known indices and earlier definitions. *)
type opening_def = Opening_eq of term | Opening_abs of term

let expand_opening_defs defs =
  List.map (function
      | v, `Eq w -> v, Opening_eq (CycleLinear.expand_w w)
      | v, `Abs u -> v, Opening_abs (CycleLinear.expand_w u)) defs

(* Fourier-Motzkin projection, choosing the pivot with the fewest output
   rows and merging parallel half-spaces at every stage. *)
let project_cycle_rows ?limit ?(reduce=false) vars initial loc =
  let open CycleLinear in
  let cmp_v = state_cmp_v in
  let limit = Option.value limit ~default:(List.length initial * List.length initial) in
  let constraints rows =
    let faces = List.fold_left (fun faces (vs,c,_) -> match vs with
        | [] -> if c >/ !/0 then raise Not_found else faces
        | (_,lead)::_ ->
          let scale = abs_num lead in
          let dir = List.map (fun (v,k) -> v,k // scale) vs and c = c // scale in
          let c = try max_num c (CombMap.find dir faces) with Not_found -> c in
          CombMap.add dir c faces) CombMap.empty rows in
    CombMap.fold (fun vs c acc -> (vs,c,loc)::acc) faces [] in
  let discard_implied rows =
    let rec take kept = function
      | [] -> List.rev kept
      | r::rest ->
        if cycle_entails (List.rev_append kept rest) loc r then take kept rest
        else take (r::kept) rest in
    take [] rows in
  let rec eliminate rows = function
    | [] -> rows
    | vars ->
      let split v =
        let upper,lower,keep = List.fold_left (fun (u,l,r) ((vs,_,_) as w) ->
            let k = try List.assoc v vs with Not_found -> !/0 in
            if k >/ !/0 then mult (!/1 // k) w::u,l,r
            else if k </ !/0 then u,mult (!/(-1) // k) w::l,r else u,l,w::r)
            ([],[],[]) rows in
        List.length upper * List.length lower + List.length keep,v,(upper,lower,keep) in
      let n,v,(upper,lower,keep) = List.hd (List.sort (fun (a,_,_) (b,_,_) -> compare a b)
          (List.map split vars)) in
      if n>limit then (
        if not reduce then raise Not_found;
        let smaller = discard_implied rows in
        if List.length smaller=List.length rows then raise Not_found;
        eliminate smaller vars)
      else
      let next = concat_map (fun u -> List.map (sum_w ~cmp_v u) lower) upper in
      eliminate (constraints (List.rev_append next keep)) (List.filter ((<>) v) vars) in
  eliminate (constraints initial) vars

let project_cycle_domain ?(preserve_int=false) ?(premise_eqs=VarMap.empty) hidden domain loc =
  let open CycleLinear in
  let cmp_v = state_cmp_v in
  let eq,leq,opt,subopt = split_flatten ~cmp_v domain in
  if opt<>[] || subopt<>[] then raise Not_found;
  let int_ok v w =
    subsort_w v w ||
    (not (VarMap.is_empty premise_eqs) && subsort_w v (subst_w ~cmp_v premise_eqs w)) in
  (* A hidden integer variable bounded on only one side (all positive or all
     negative coefficients) always has an integer witness by taking a
     sufficiently large or small integer, so its bounds drop exactly.
     When bounded on both sides, Fourier-Motzkin elimination is still exact
     over the integers if every lower bound or every upper bound is an
     integer-sorted affine form ([int_ok v rhs]): the maximum of the lower
     bounds or minimum of the upper bounds supplies an integral witness. *)
  let rec eliminate_int limit hidden rows =
    let split_bounds v =
      List.fold_left (fun (lo, hi) ((vs, _, _) as row) ->
          match List.assoc_opt v vs with
          | Some k when k </ !/0 -> snd (cycle_bound v row) :: lo, hi
          | Some k when k >/ !/0 -> lo, snd (cycle_bound v row) :: hi
          | _ -> lo, hi) ([], []) rows in
    let int_vars =
      VarSet.to_seq hidden |> Seq.filter (fun v -> var_sort v = Int_sort) in
    match Seq.find (fun v ->
        let lo, hi = split_bounds v in lo = [] || hi = []) int_vars with
    | Some v ->
      let rows = List.filter (fun (vs, _, _) -> not (List.mem_assoc v vs)) rows in
      eliminate_int limit (VarSet.remove v hidden) rows
    | None ->
      let exact_two_sided =
        Seq.filter_map (fun v ->
            let lo, hi = split_bounds v in
            if List.for_all (int_ok v) lo || List.for_all (int_ok v) hi then
              Some (List.length lo * List.length hi, v)
            else None) int_vars
        |> List.of_seq
        |> List.sort (fun (a, _) (b, _) -> compare a b) in
      match exact_two_sided with
      | [] -> hidden, rows
      | (_, v) :: _ ->
        let rows = project_cycle_rows ~limit ~reduce:true [v] rows loc in
        eliminate_int limit (VarSet.remove v hidden) rows in
  let rec substitute hidden equations inequalities =
    let private_term (vs,_,_) = List.exists (fun (v,_) -> VarSet.mem v hidden) vs in
    match List.partition private_term equations with
    | [],public ->
      let rows = public @ List.map (mult !/(-1)) public @ inequalities in
      let limit = List.length rows * List.length rows in
      if not preserve_int then
        project_cycle_rows ~limit ~reduce:true (VarSet.elements hidden) rows loc
      else
        let hidden_int, hidden_num =
          VarSet.partition (fun v -> var_sort v = Int_sort) hidden in
        (* Projecting rational hidden variables first is always exact and can
           uncover integer-sorted or one-sided bounds on remaining integers. *)
        let rows =
          if VarSet.is_empty hidden_num then rows
          else project_cycle_rows ~limit ~reduce:true (VarSet.elements hidden_num) rows loc in
        let hidden_int, rows = eliminate_int limit hidden_int rows in
        (* Rational Fourier-Motzkin projection is not exact for remaining
           two-sided integer witnesses with non-integer bounds on both sides. *)
        if not (VarSet.is_empty hidden_int) then raise Not_found;
        project_cycle_rows ~limit ~reduce:true [] rows loc
    | (vs,c,lc)::others,public ->
      let candidates = List.filter_map (fun (v,k) ->
          if not (VarSet.mem v hidden) then None else
          let value = mult (!/(-1) // k) (List.remove_assoc v vs,c,lc) in
          if not preserve_int || int_ok v value then Some (v,k,value) else None) vs in
      let v,_,value = match List.find_opt (fun (_,k,_) -> abs_num k =/ !/1) candidates with
        | Some hit -> hit
        | None -> (match candidates with hit::_ -> hit | [] -> raise Not_found) in
      let replace = subst_w ~cmp_v (VarMap.singleton v value) in
      substitute (VarSet.remove v hidden) (List.rev_append (List.map replace others) public)
        (List.map replace inequalities) in
  substitute hidden eq leq

(* The tight opening of the hidden indices of [opening] under [premise],
   validated on the whole premise: on each cell where the absolute values
   have fixed signs the definitions are affine, and every residual row of
   the opening must follow. Defining rows hold identically by construction;
   rows independent of every absolute value are checked once at the root;
   signs entailed by the current cell do not branch. Coverage proved by
   fibres or projection does not give a term, so it gives no opening here. *)
let instance_opening ?lp_count ~premise ~hidden opening loc =
  let open CycleLinear in
  let cmp_v = state_cmp_v and max_cells = 64 in
  let count_point rows =
    (match lp_count with Some r -> incr r | None -> ());
    cycle_point rows in
  try
    let parent = cycle_rows premise in
    match count_point parent with
    | None -> None
    | Some root_pt ->
    let eq,leq,opt,subopt = split_flatten ~cmp_v opening in
    if opt<>[] || subopt<>[] then None else
    let prem_sb = premise_eq_subst hidden parent in
    let normalize v w =
      if subsort_w v w then Some w
      else
        let w' = subst_w ~cmp_v prem_sb w in
        if subsort_w v w' then Some w' else None in
    let vars rows = List.fold_left (fun vs w -> VarSet.union vs (fvs_w w)) VarSet.empty rows in
    let pending = VarSet.inter hidden (vars (eq @ leq)) in
    let known = VarSet.diff (vars (parent @ eq @ leq)) hidden in
    let without used rows = List.filter (fun r -> not (List.memq r used)) rows in
    let rec define known pending affine_sb eq_rem leq_rem defs =
      if VarSet.is_empty pending then Some (List.rev defs, eq_rem, leq_rem) else
      (* Substitute earlier pure-affine definitions before checking sort
         validity so chains like [2 y = n ∧ k = 2 y] simplify to [k = n],
         and reduce by premise equalities so [n = 2 m] simplifies [n/2] to [m]. *)
      let expand w = subst_w ~cmp_v affine_sb w in
      let from_eq = List.find_map (fun row ->
          match VarSet.elements (VarSet.inter pending (fvs_w row)) with
          | [v] ->
            let w = expand (snd (cycle_bound v row)) in
            Option.map (fun w -> v, `Eq w, [row], []) (normalize v w)
          | _ -> None) eq_rem in
      let choice = match from_eq with Some c -> Some c | None ->
        List.find_map (fun v -> try
            let u,used = cycle_abs v known leq_rem in
            let u = expand u in
            Option.map (fun u -> v, `Abs u, [], used) (normalize v u)
          with Not_found -> None) (VarSet.elements pending) in
      match choice with
      | None -> None
      | Some (v,d,used_eq,used_leq) ->
        let affine_sb = match d with
          | `Eq w -> VarMap.add v w affine_sb
          | `Abs _ -> affine_sb in
        define (VarSet.add v known) (VarSet.remove v pending) affine_sb
          (without used_eq eq_rem) (without used_leq leq_rem) ((v,d)::defs) in
    match define known pending VarMap.empty eq leq [] with
    | None -> None
    | Some (defs, res_eq, res_leq) ->
      let fixed_sb, abs_vars = List.fold_left (fun (sb, avs) -> function
          | v, `Eq w ->
            let w = subst_w ~cmp_v sb w in
            if VarSet.is_empty (VarSet.inter (fvs_w w) avs) then
              VarMap.add v w sb, avs
            else sb, VarSet.add v avs
          | v, `Abs _ -> sb, VarSet.add v avs) (VarMap.empty, VarSet.empty) defs in
      let sub_fixed = subst_w ~cmp_v fixed_sb in
      let res_eq = List.map sub_fixed res_eq and res_leq = List.map sub_fixed res_leq in
      let is_fixed w = VarSet.is_empty (VarSet.inter (fvs_w w) abs_vars) in
      let root_eq, leaf_eq = List.partition is_fixed res_eq
      and root_leq, leaf_leq = List.partition is_fixed res_leq in
      let root_entails = cycle_entails_counterexample ?lp_count parent loc in
      let root_ok =
        List.for_all (fun w -> root_entails w = None && root_entails (mult !/(-1) w) = None) root_eq &&
        List.for_all (fun w -> root_entails w = None) root_leq in
      if not root_ok then None else
      let leaf_rows = leaf_eq @ List.map (mult !/(-1)) leaf_eq @ leaf_leq in
      let splits_left = ref (max_cells - 1) in
      let rec cells pt cell sb = function
        | [] ->
          let sub = subst_w ~cmp_v sb in
          let rows = List.map sub leaf_rows in
          if not (List.for_all (fun w -> eval_w pt w <=/ !/0) rows) then false else
          let entails = cycle_entails_counterexample ?lp_count cell loc in
          List.for_all (fun w -> entails w = None) rows
        | (v,`Eq w)::rest -> cells pt cell (VarMap.add v (subst_w ~cmp_v sb w) sb) rest
        | (v,`Abs u)::rest ->
          let u = subst_w ~cmp_v sb u in
          match u with
          | [],c,_ ->
            let w = if c >=/ !/0 then u else mult !/(-1) u in
            cells pt cell (VarMap.add v w sb) rest
          | _ ->
            let neg_u = mult !/(-1) u in
            let entails = cycle_entails_counterexample ?lp_count cell loc in
            let branch pt_pos pt_neg =
              if !splits_left <= 0 then raise Not_found;
              decr splits_left;
              cells pt_pos (neg_u::cell) (VarMap.add v u sb) rest &&
              cells pt_neg (u::cell) (VarMap.add v neg_u sb) rest in
            let val_u = eval_w pt u in
            if val_u >/ !/0 then (
              match entails neg_u with
              | None -> cells pt cell (VarMap.add v u sb) rest
              | Some ce -> branch pt (witness_point pt ce neg_u))
            else if val_u </ !/0 then (
              match entails u with
              | None -> cells pt cell (VarMap.add v neg_u sb) rest
              | Some ce -> branch (witness_point pt ce u) pt)
            else (
              match entails neg_u with
              | None -> cells pt cell (VarMap.add v u sb) rest
              | Some ce_neg ->
                match entails u with
                | None -> cells pt cell (VarMap.add v neg_u sb) rest
                | Some ce_pos ->
                  branch (witness_point pt ce_pos u) (witness_point pt ce_neg neg_u)) in
      if leaf_rows <> [] && not (cells root_pt parent VarMap.empty defs) then None else
      Some (expand_opening_defs defs)
  with Not_found | Terms.Contradiction _ -> None
     | Failure msg when msg = "int_of_big_int" -> None

(* At a plain value alias the caller's public arguments are already known.
   Substitute those arguments before discarding the source scheme's private
   coordinates. Equality pivots can remove most of the local variables. *)
let cycle_alias ~premise ~hidden opening loc =
  let open CycleLinear in
  try
    let parent = cycle_rows premise in
    cycle_point parent<>None &&
    let eq,leq,opt,subopt = split_flatten ~cmp_v:state_cmp_v opening in
    (opt=[] && subopt=[] &&
     (cycle_fibres parent hidden eq leq loc ||
      Option.is_some (instance_opening ~premise ~hidden opening loc)) ||
     let premise_eqs = premise_eq_subst hidden parent in
     List.for_all (cycle_entails parent loc)
       (project_cycle_domain ~preserve_int:true ~premise_eqs hidden opening loc))
  with Not_found | Terms.Contradiction _ -> false
     | Failure msg when msg = "int_of_big_int" -> false

let atom_violations positive =
  let zero = Cst (0,1) in function
  | Eq (a,b,lc) -> [[positive lc a b]; [positive lc b a]]
  | Leq (a,b,lc) -> [[positive lc a b]]
  | Subopti (a,b,lc) -> [[positive lc a zero; positive lc b zero]]
  | Opti (a,b,lc) -> [[positive lc a zero]; [positive lc b zero];
                       [positive lc zero a; positive lc zero b]]

(* Match upper bounds across a scalar opening. A disjunct can supply a
   candidate slope, but only the original formulas can certify a key. *)
let conditional_key ~scope ~key ~result ~admission ~post ~bands ~required loc =
  let cmp_v = compare and zero = Cst (0,1) in
  let has_in_composite v vs =
    List.exists (fun (m, _) -> Mon.degree m >= 2 && Mon.has_var v m) vs in
  let coeff v (vs,_,_) =
    if has_in_composite v vs then !/0
    else Option.value (List.assoc_opt [v] vs) ~default:!/0 in
  let without v (vs,c,lc) = List.remove_assoc [v] vs,c,lc in
  let upper phi =
    let rows = concat_map (function
        | Leq_w w -> [w]
        | Eq_w w -> [w; mult !/(-1) w]
        | Subopti_w (a,b) | Opti_w (a,b) -> [a;b])
        (flatten_formula ~cmp_v phi) in
    List.filter_map (fun w ->
        let c = coeff result w in
        if c >/ !/0 then Some (mult (minus_num !/1 // c) (without result w))
        else None) rows in
  let gap = Lin (1,1,Terms.fresh_num_var ()) in
  let positive loc a b = Leq (Add [b;gap],a,loc) in
  let charge = row_charge (Some 20000) in
  let attempts = ref 0 in
  let possible ~strict facts =
    charge 1;
    match satisfiable_charged ~charge facts with
    | Left _ -> false
    | Right state ->
      not strict || not (implies_cnj_charged ~charge state [Leq (gap,zero,loc)]) in
  let valid cell ~strict term =
    incr attempts;
    if !attempts > 128 then raise Projection_limit;
    let subst = List.map (NumDefs.subst_atom (fun _ _ t -> t)
                           (VarMap.singleton key (term,loc))) in
    let holds pre conclusion =
      List.for_all (fun a ->
          List.for_all (fun bad -> not (possible ~strict:true (pre @ bad)))
            (atom_violations positive a)) conclusion in
    let pre = admission @ cell in
    holds pre (subst admission) &&
    let opening = subst post @ pre in
    List.for_all (fun band -> not (possible ~strict (opening @ band))) bands &&
    holds opening required in
  try
    let bounds = upper required in
    let candidates = concat_map (fun cap ->
        let c = coeff key cap in
        if c =/ !/0 then [] else
        List.filter_map (fun bound ->
            charge 1;
            let w = mult (!/1 // c) (diff ~cmp_v bound (without key cap)) in
            if VarSet.subset (fvs_w w) scope && subsort_w key w
            then Some (expand_w w) else None)
          bounds) (upper post) |> unique_sorted in
    match List.find_opt (valid [] ~strict:false) candidates with
    | Some t -> Some (Terms.WParams [Terms.Alien (Terms.Num_term t)])
    | None ->
      (* A key-only arm of the outer postcondition can remove its other
         bound. Put the strict complement of that arm on the first cell. *)
      let guards = concat_map (function
          | Subopti (a,b,_) -> List.filter (fun t ->
              let vs = fvs_term t in
              VarSet.mem key vs && VarSet.subset vs scope) [a;b]
          | _ -> []) post |> unique_sorted in
      List.find_map (fun g ->
          match List.find_opt (valid [positive loc g zero] ~strict:true) candidates with
          | None -> None
          | Some yes ->
            Option.map (fun no -> Terms.WIfLt (zero,g,yes,no))
              (List.find_opt (valid [Leq (g,zero,loc)] ~strict:false) candidates)) guards
  with Projection_limit | Nonlinear_elimination | Terms.Contradiction _ -> None
     | Failure msg when msg = "int_of_big_int" -> None

(* A countermodel either satisfies an opening's postcondition or violates
   an admission atom. Each strict violation gets the same positive slack:
   finitely many positive differences have a positive minimum. *)
let conditional_satisfiable_charged ~charge pre openings =
  let satisfiable = satisfiable_charged ~charge in
  let implies_cnj = implies_cnj_charged ~charge in
  let d = Terms.fresh_num_var () in
  let gap = Lin (1,1,d) and zero = Cst (0,1) in
  let positive loc a b = Leq (Add [b;gap],a,loc) in
  let violations = atom_violations positive in
  let rec possible state strict openings =
    charge 1;
    match openings with
    | [] -> not strict || not (implies_cnj state [Leq (gap,zero,dummy_loc)])
    | (admits,post)::rest ->
      let branch strict facts = match satisfiable ~state facts with
        | Left _ -> false | Right next -> possible next strict rest in
      branch strict post ||
      List.exists (fun atom -> not (implies_cnj state [atom]) &&
          List.exists (branch true) (violations atom)) admits in
  match satisfiable pre with Left _ -> false | Right state -> possible state false openings

let conditional_satisfiable ?max_rows pre openings =
  conditional_satisfiable_charged ~charge:(row_charge max_rows) pre openings

let project_single_cell ?max_rows ~vars ~admission phi =
  let charge = row_charge max_rows in
  let cells = project_exists_charged ~charge ~vars phi in
  let linear = function Eq _ | Leq _ -> true | _ -> false in
  let live = concat_map (fun cell ->
      match satisfiable_charged ~charge (admission @ cell) with
      | Left _ -> []
      | Right state when List.for_all linear cell -> [cell, state]
      | Right state ->
        (* Elimination can leave an extremum on public coordinates. Its
           arms can supply facets of the linear cell we are looking for. *)
        let cases = ref [] in
        ignore (state_has_case ~charge (fun eqs bounds ->
            charge 1;
            let state = eqs, bounds, [], [] in
            cases := (formula_of_state state, state) :: !cases;
            false) state);
        !cases) cells in
  let entails cell = List.for_all (fun (_, state) ->
      charge (List.length cell);
      implies_cnj_charged ~charge state cell) live in
  match live with
  | [] -> None
  | _ ->
    let cells = List.map fst live in
    match List.find_opt entails cells with
    | Some _ as cell -> cell
    | None ->
      (* A facet of a convex union of linear cells comes from a boundary
         of one of the cells. Test coverage, since a gap may still remain. *)
      let rows = concat_map (function
          | Eq (a,b,loc) -> [Leq (a,b,loc); Leq (b,a,loc)]
          | Leq _ as a -> [a]
          | _ -> []) (List.concat cells) in
      let cell = List.filter (fun a -> entails [a]) (unique_sorted rows) in
      let impossible = [Leq (Cst (1,1), Cst (0,1), dummy_loc)] in
      if conditional_satisfiable_charged ~charge (admission @ cell)
          (List.map (fun c -> c, impossible) cells)
      then None else Some cell

(* At a final uncovered region the strict inequalities use one positive
   slack. For a fixed observation, feasibility persists as the slack tends
   to zero. Project all rational coordinates except the payload and slack.
   In a row a*r + b*d + c <= 0, the endpoint a*r+c=0 survives iff b<=0. *)
let integer_observation_possible ~slack ~result vars facts =
  let hidden = VarSet.remove slack (VarSet.remove result vars) in
  let tighten bounds (vs,c,lc as w) =
    if w_has_nonlinear w then raise Nonlinear_elimination;
    let strict = try List.assoc [slack] vs >/ !/0 with Not_found -> false in
    let row = List.remove_assoc [slack] vs,c,lc in
    let vs,c,_ = if strict then norm_by_lcd row else row in
    let a = try List.assoc [result] vs with Not_found -> !/0 in
    (* After clearing denominators a*r+c is integral. *)
    let upper = if strict then minus_num c -/ !/1 else minus_num c in
    match intersect_integer_bound bounds (a,upper) with
    | Some l,Some h when l >/ h -> raise Not_found
    | bounds -> bounds in
  let rec fits bounds rows = try match rows with
    | [] -> true
    | Leq_w w :: rest -> fits (tighten bounds w) rest
    | Eq_w w :: rest -> fits (tighten (tighten bounds w) (mult !/(-1) w)) rest
    | Subopti_w (a,b) :: rest ->
      fits bounds (Leq_w a :: rest) || fits bounds (Leq_w b :: rest)
    | Opti_w (a,b) :: rest ->
      fits bounds (Eq_w a :: Leq_w b :: rest) || fits bounds (Leq_w a :: Eq_w b :: rest)
    with Not_found -> false in
  List.exists (fun cell -> fits (None,None) (flatten_formula ~cmp_v:compare cell))
    (project_exists ~vars:hidden facts)

(* After projecting to native coordinates, an integer solution of the
   solved equalities exists iff the target lies in the integer span of
   their coefficient columns. Euclidean column operations preserve that
   span. At each row one pivot remains and its coefficient is forced. *)
let integer_equalities_possible eqs =
  let equations = unsubst eqs and zero = !/0 in
  if List.exists w_has_nonlinear equations then raise Nonlinear_elimination;
  List.for_all (fun (_,c,_) -> c =/ zero) equations ||
  let rows = Array.of_list (List.map norm_by_lcd equations) in
  let target = Array.map (fun (_,c,_) -> minus_num c) rows in
  let subtract column q pivot =
    Array.mapi (fun i a -> a -/ q */ pivot.(i)) column in
  let rec spans row columns target =
    if row = Array.length rows then true else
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
  let vars = Array.fold_left (fun vars row -> VarSet.union vars (fvs_w row)) VarSet.empty rows in
  let column v = Array.map (fun (terms,_,_) ->
      try List.assoc [v] terms with Not_found -> zero) rows in
  spans 0 (List.map column (VarSet.elements vars)) target

let bounded_integer_cover_points = 32

let fvs_affine af acc =
  CombMap.fold (fun vars _ acc ->
      List.fold_left (fun acc (m, _) -> VarSet.union (Mon.vars m) acc) acc vars)
    af acc

let fvs_linear_state eqs bounds =
  let vars =
    MonMap.fold (fun m w acc ->
        VarSet.union (Mon.vars m) (VarSet.union (fvs_w w) acc))
      eqs VarSet.empty in
  MonMap.fold (fun m (wl, wr) acc ->
      VarSet.union (Mon.vars m) (fvs_affine wl (fvs_affine wr acc)))
    bounds vars

(* Decide whether a solved linear system over integer coordinates can still
   admit an integer tuple, using [integer_equalities_possible] and a bounded
   cover over the tightest directly bounded coordinate. Fails closed to [true]
   on unbounded coordinates or point-budget exhaustion; lets [Projection_limit]
   propagate so callers can distinguish row-budget exhaustion from an exact
   witness. *)
let bounded_integer_cell_possible ~charge ~budget eqs bounds =
  let rec search eqs bounds =
    if state_has_nonlinear (eqs, bounds, [], []) then raise Nonlinear_elimination;
    if not (integer_equalities_possible eqs) then false
    else
      let pinned =
        MonMap.fold (fun m _ acc ->
            match Mon.as_var m with
            | Some v -> VarSet.add v acc | None -> acc)
          eqs VarSet.empty in
      let all_vars = fvs_linear_state eqs bounds in
      if VarSet.exists (fun v -> var_sort v <> Int_sort) all_vars then true
      else
        let unpinned = VarSet.elements (VarSet.diff all_vars pinned) in
        let const_bounds v =
          match MonMap.find_opt [v] bounds with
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
            | None -> true
            | Some (v, l, h, span) ->
              if span +/ !/1 >/ !/(!budget) then true
              else
                let rec try_points n =
                  if n >/ h then false
                  else if !budget <= 0 then true
                  else (
                    decr budget;
                    let eqn = [([[v], !/1], minus_num n, dummy_loc)] in
                    match solve ~round_int:true ~charge ~eqs ~ineqs:bounds ~eqn
                            ~cmp_v:state_cmp_v ~cmp_w:state_cmp_w (fun _ -> false) with
                    | eqs', bounds', _, _ ->
                      search eqs' bounds' || try_points (n +/ !/1)
                    | exception Terms.Contradiction _ -> try_points (n +/ !/1)) in
                try_points l in
  search eqs bounds

(* Project onto integer coordinates before rounding. In a primitive row
   u+c <= 0, u is an integer linear form. At positive infinitesimal slack
   a positive slack coefficient makes the inequality strict. Rounding each
   such side gives a rational relaxation of the joint integer problem, and
   the bounded point cover excludes finite empty intersections without
   implied equalities. *)
let integer_tuple_possible ~slack ~coordinates vars facts =
  let visible = VarSet.add slack coordinates in
  let hidden = VarSet.diff vars visible in
  let rounded (vs,c,lc as w) =
    if w_has_nonlinear w then raise Nonlinear_elimination;
    let strict = try List.assoc [slack] vs >/ !/0 with Not_found -> false in
    expand_w (round_integer_row ~strict (List.remove_assoc [slack] vs,c,lc)) in
  let leq w = Leq (rounded w,Cst (0,1),dummy_loc) in
  let neg w = mult !/(-1) w in
  let sides = function
    | Leq_w w -> [leq w]
    | Eq_w w -> [leq w; leq (neg w)]
    | Subopti_w (a,b) -> [Subopti (rounded a,rounded b,dummy_loc)]
    | Opti_w (a,b) ->
      [leq a; leq b; Subopti (rounded (neg a),rounded (neg b),dummy_loc)] in
  let charge = row_charge (Some !search_max_rows) in
  let budget = ref bounded_integer_cover_points in
  List.exists (fun cell ->
      let constraints = concat_map sides (flatten_formula ~cmp_v:compare cell) in
      try
        ignore (satisfiable_case_exn ~round_int:true
                  (bounded_integer_cell_possible ~charge ~budget) constraints);
        true
      with Terms.Contradiction _ -> false)
    (project_exists ~vars:hidden facts)

let satisfiable_sorted_charged ~charge ?(on_limit=true) ?(max_points = bounded_integer_cover_points) cnj =
  let budget = ref max_points in
  let accept eqs bounds =
    if state_has_nonlinear (eqs, bounds, [], []) then on_limit
    else
      let vars = fvs_linear_state eqs bounds in
      let int_vars, num_vars = VarSet.partition (fun v -> var_sort v = Int_sort) vars in
      if VarSet.is_empty int_vars then true
      else if VarSet.is_empty num_vars then
        bounded_integer_cell_possible ~charge ~budget eqs bounds
      else
        let facts = formula_of_state (eqs, bounds, [], []) in
        List.exists (fun cell ->
            try
              ignore (satisfiable_case_charged ~charge ~round_int:true
                        (bounded_integer_cell_possible ~charge ~budget) cell);
              true
            with Terms.Contradiction _ -> false)
          (project_exists_charged ~charge ~round_int:true
             ~vars:num_vars facts) in
  try
    ignore (satisfiable_case_charged ~charge ~round_int:true accept cnj);
    true
  with
  | Terms.Contradiction _ -> false
  | Projection_limit | Nonlinear_elimination -> on_limit
  | Failure msg when msg = "int_of_big_int" -> on_limit

let satisfiable_sorted ?max_rows ?max_points cnj =
  satisfiable_sorted_charged ~charge:(row_charge max_rows) ?max_points cnj

let int_coordinates = VarSet.filter (fun v -> var_sort v = Int_sort)

let sorted_point_possible ~slack state =
  if state_has_nonlinear state then raise Nonlinear_elimination;
  let facts = formula_of_state state in
  let vars = fvs_formula facts in
  let coordinates = int_coordinates vars in
  match VarSet.elements coordinates with
  | [] -> true
  | [result] -> integer_observation_possible ~slack ~result vars facts
  | _ -> integer_tuple_possible ~slack ~coordinates vars facts

let project_posts _ ~witnesses posts =
  concat_map (project_exists ~vars:witnesses) posts

let project_sorted_posts ~pre ~admissions slack ~witnesses posts =
  let integers,others = VarSet.partition (fun v -> var_sort v = Int_sort) witnesses in
  if VarSet.is_empty integers then project_posts slack ~witnesses posts else
  let admissions = if admissions = [] then [[]] else admissions in
  let integral cell = List.exists (fun admission ->
      match satisfiable (cell @ admission @ pre) with
      | Left _ -> false
      | Right state ->
        try sorted_point_possible ~slack state
        with Projection_limit -> true) admissions in
  concat_map (fun post ->
      let cells = project_exists ~vars:others post in
      if VarSet.is_empty (VarSet.inter integers (fvs_formula post)) then cells else
      (* A surviving cell still overapproximates the witnesses at each key. *)
      concat_map (project_exists ~vars:integers) (List.filter integral cells)) posts

type common_result =
  | Covered
  | Uncovered of { exact : bool; none_covered : bool }

(* Can an observation satisfy every typing of these arguments?
   First project the private package witnesses. A refuting tuple is admitted
   and violates every cell of that projection. Eliminate its coordinates,
   then look for an observation outside every projected refutation. *)
let check_common_result ~project ~realized ~keys ~witnesses ~admissions ~posts pre =
  let d = Terms.fresh_num_var () in
  let gap = Lin (1,1,d) and zero = Cst (0,1) in
  let nonpositive = [Leq (gap,zero,dummy_loc)] in
  let extend state facts = match satisfiable ~state facts with
    | Right next when not (implies_cnj next nonpositive) -> Some next
    | _ -> None in
  let positive lc a b = Leq (Add [b;gap],a,lc) in
  (* At d=0+, u+c*d > 0 means u>=0 when c>0, and u>0 otherwise.
     Apply the test after projecting the tuple: the admissible positive gaps
     may tend to zero with the observation. *)
  let positive_near_zero lc a b =
    match flatten ~cmp_v:compare (Leq (a,b,lc)) with
    | Leq_w (vs,c,lc) ->
      let slope = try List.assoc [d] vs with Not_found -> !/0 in
      let bound = expand_w (List.remove_assoc [d] vs,c,lc) in
      Leq ((if slope >/ !/0 then zero else gap),bound,lc)
    | _ -> assert false in
  let complements positive = concat_map (atom_violations positive) in
  match satisfiable pre with
  | Left _ -> Covered
  | Right initial ->
    let cells = project d ~witnesses posts in
    let failed_posts = List.map (complements positive) cells in
    let rec refutations state facts = function
      | [] -> lazy (LazCons (project_exists ~vars:keys facts,laznil))
      | choices::rest -> lazconcat_map (fun more -> match extend state more with
          | None -> laznil | Some next -> refutations next (more @ facts) rest)
          (laz_of_list choices) in
    let escape cell = complements positive_near_zero cell in
    (* An outer observation can use arbitrarily small positive slack. If
       its state cannot meet a cell at any positive slack, skip that cell. *)
    let rec uncovered accepts state = function
      | [] -> accepts state
      | cell::rest -> match extend state cell with
        | None -> uncovered accepts state rest
        | Some _ -> List.exists (fun facts -> match extend state facts with
            | None -> false | Some next -> uncovered accepts next rest) (escape cell) in
    (* Stop as soon as one refutation covers the whole guard. Otherwise
       retain the cells for the final joint coverage test. *)
    let exact = ref true in
    let realized state =
      if state_has_nonlinear state then raise Nonlinear_elimination;
      try realized ~slack:d state
      with
      | Projection_limit -> exact := false; true
      | Failure msg when msg = "int_of_big_int" -> exact := false; true in
    let rec collect seen = function
      | lazy LazNil ->
        let seen = unique_sorted seen in
        if not (uncovered realized initial seen) then Covered
        else
          let none_covered =
            not (List.exists (fun cell ->
                match extend initial cell with
                | None -> false
                | Some state -> realized state) seen) in
          Uncovered { exact = !exact; none_covered }
      | lazy (LazCons (cells,tail)) ->
        if List.for_all (fun cell -> uncovered (fun _ -> true) initial [cell]) cells
        then collect (List.rev_append cells seen) tail
        else Covered in
    collect [] (refutations initial [] (admissions :: failed_posts))

let common_result_check ?(alternatives=[]) ~keys ~witnesses ~admissions ~post pre =
  let posts = if alternatives = [] then [post] else alternatives in
  check_common_result ~project:(project_sorted_posts ~pre ~admissions)
    ~realized:sorted_point_possible ~keys ~witnesses ~admissions ~posts pre

let common_result_possible ~keys ~witnesses ~admissions ~post pre =
  match check_common_result ~project:project_posts ~realized:(fun ~slack:_ _ -> true)
      ~keys ~witnesses ~admissions ~posts:[post] pre with
  | Covered -> false
  | Uncovered _ -> true

type quant_block =
  | Forall of Defs.VarSet.t
  | Exists of Defs.VarSet.t

(* A rational polyhedron with explicit strict inequalities [(a, b, loc)]
   standing for [a < b]. Keeping strict rows separate from [Leq] lets
   complementation flip [<] and [<=] across arbitrary quantifier alternations
   without reusing a slack variable across levels. *)
type linear_cell = {
  closed : formula;
  strict : (term * term * Defs.loc) list;
}

let empty_cell = { closed = []; strict = [] }

let is_tautology_region = function
  | [{ closed = []; strict = [] }] -> true
  | _ -> false

let fvs_cell { closed; strict } =
  List.fold_left (fun acc (a, b, _) ->
      VarSet.union acc (VarSet.union (fvs_term a) (fvs_term b)))
    (fvs_formula closed) strict

let fvs_region r =
  List.fold_left (fun acc c -> VarSet.union acc (fvs_cell c)) VarSet.empty r

let encode_cell d { closed; strict } =
  if strict = [] then closed else
  let gap = Lin (1, 1, d) in
  closed @ List.map (fun (a, b, lc) -> Leq (Add [a; gap], b, lc)) strict

(* After projecting with slack [d > 0] entering only as [+1 * d] in [Leq]
   rows, every projected [Leq] row keeps [coeff(d) >= 0] and no [Eq] or
   extremum mentions [d]. A positive [d] coefficient means strict [< 0]. *)
let decode_cell d phi =
  let zero = Cst (0, 1) in
  let rec aux closed strict = function
    | [] -> Some { closed = List.rev closed; strict = List.rev strict }
    | (Leq (_, _, _) as atom) :: rest ->
      (match flatten ~cmp_v:compare atom with
       | Leq_w (vs, c, lc) ->
         let slope = match List.assoc_opt [d] vs with Some s -> s | None -> !/0 in
         assert (slope >=/ !/0);
         let vs = List.remove_assoc [d] vs in
         if slope =/ !/0 then
           if vs = [] then
             if c >/ !/0 then None else aux closed strict rest
           else aux (atom :: closed) strict rest
         else if vs = [] then
           if c >=/ !/0 then None else aux closed strict rest
         else
           aux closed ((expand_w (vs, c, lc), zero, lc) :: strict) rest
       | _ -> assert false)
    | atom :: rest ->
      assert (not (VarSet.mem d (fvs_atom atom)));
      aux (atom :: closed) strict rest in
  aux [] [] phi

let cell_satisfiable_charged ~charge cell =
  charge 1;
  if cell.strict = [] then
    match satisfiable_charged ~charge cell.closed with
    | Left _ -> false
    | Right st ->
      if state_has_nonlinear st then raise Nonlinear_elimination else true
  else
    let d = Terms.fresh_num_var () in
    let zero = Cst (0, 1) in
    match satisfiable_charged ~charge (encode_cell d cell) with
    | Left _ -> false
    | Right st ->
      if state_has_nonlinear st then raise Nonlinear_elimination
      else not (implies_cnj_charged ~charge st [Leq (Lin (1, 1, d), zero, dummy_loc)])

let cell_violations { closed; strict } =
  let closed_viols = concat_map (fun atom ->
      List.map (fun es -> [], es)
        (atom_violations (fun lc a b -> (b, a, lc)) atom)) closed in
  let strict_viols = List.map (fun (a, b, lc) -> [Leq (b, a, lc)], []) strict in
  closed_viols @ strict_viols

let region_project_exists_charged ~charge ~vars region =
  if VarSet.is_empty vars then region else
  let project_cell cell =
    charge 1;
    if VarSet.is_empty (VarSet.inter vars (fvs_cell cell)) then
      if cell_satisfiable_charged ~charge cell then [cell] else []
    else if cell.strict = [] then
      map_some (fun phi ->
          let c = { closed = phi; strict = [] } in
          if cell_satisfiable_charged ~charge c then Some c else None)
        (project_exists_charged ~charge ~vars cell.closed)
    else
      let d = Terms.fresh_num_var () in
      map_some (fun phi ->
          match decode_cell d phi with
          | None -> None
          | Some c ->
            if cell_satisfiable_charged ~charge c then Some c else None)
        (project_exists_charged ~charge ~vars (encode_cell d cell)) in
  unique_sorted (concat_map project_cell region)

let complement_region_charged ~charge ~context region =
  let zero = Cst (0, 1) in
  let from_ctx ctx =
    charge 1;
    let d = Terms.fresh_num_var () in
    let gap = Lin (1, 1, d) in
    let nonpositive = [Leq (gap, zero, dummy_loc)] in
    let extend state facts =
      charge 1;
      match satisfiable_charged ~charge ~state facts with
      | Right next when not (implies_cnj_charged ~charge next nonpositive) -> Some next
      | _ -> None in
    match extend empty_state (encode_cell d ctx) with
    | None -> []
    | Some st0 ->
      let rec go state acc_closed acc_strict = function
        | [] ->
          charge 1;
          [{ closed = acc_closed; strict = acc_strict }]
        | cell :: rest ->
          (match extend state (encode_cell d cell) with
           | None -> go state acc_closed acc_strict rest
           | Some _ ->
             concat_map (fun (ec, es) ->
                 let facts = ec @ List.map (fun (a, b, lc) -> Leq (Add [a; gap], b, lc)) es in
                 match extend state facts with
                 | None -> []
                 | Some next -> go next (ec @ acc_closed) (es @ acc_strict) rest)
               (cell_violations cell)) in
      go st0 ctx.closed ctx.strict region in
  unique_sorted (concat_map from_ctx context)

let region_project_forall_charged ~charge ~vars ~admission region =
  if is_tautology_region region then region
  else if admission = [] && VarSet.is_empty (VarSet.inter vars (fvs_region region)) then region
  else
    let bad = complement_region_charged ~charge
        ~context:[{ closed = admission; strict = [] }] region in
    let bad_outer = region_project_exists_charged ~charge ~vars bad in
    complement_region_charged ~charge ~context:[empty_cell] bad_outer

let dedup_atoms atoms =
  let is_refl = function Eq (t1, t2, _) -> t1 = t2 | _ -> false in
  let rec aux acc = function
    | [] -> List.rev acc
    | a :: rest ->
      if is_refl a || List.exists (eq_atom a) acc then aux acc rest
      else aux (a :: acc) rest in
  aux [] atoms

let dedup_strict strict =
  let rec aux acc = function
    | [] -> List.rev acc
    | (a, b, _ as s) :: rest ->
      if List.exists (fun (a', b', _) -> a = a' && b = b') acc then aux acc rest
      else aux (s :: acc) rest in
  aux [] strict

let region_intersect_charged ~charge ?(context=[]) r1 r2 =
  if r1 = [] || r2 = [] then [] else
  let zero = Cst (0, 1) in
  let d = Terms.fresh_num_var () in
  let gap = Lin (1, 1, d) in
  let nonpositive = [Leq (gap, zero, dummy_loc)] in
  let base_st =
    if context = [] then Some empty_state
    else match satisfiable_charged ~charge context with
      | Left _ -> None | Right st -> Some st in
  match base_st with
  | None -> []
  | Some base_st ->
    let extend state facts =
      charge 1;
      match satisfiable_charged ~charge ~state facts with
      | Right next when not (implies_cnj_charged ~charge next nonpositive) -> Some next
      | _ -> None in
    concat_map (fun c1 ->
        charge 1;
        match extend base_st (encode_cell d c1) with
        | None -> []
        | Some st1 ->
          map_some (fun c2 ->
              match extend st1 (encode_cell d c2) with
              | None -> None
              | Some _ ->
                Some { closed = dedup_atoms (c1.closed @ c2.closed);
                       strict = dedup_strict (c1.strict @ c2.strict) }) r2) r1
    |> unique_sorted

let quantified_clauses_valid ?max_rows ~prefix clauses =
  let all_forall, all_bound = List.fold_left (fun (fvs, all) block ->
      let vs = match block with Forall vs | Exists vs -> vs in
      if not (VarSet.is_empty (VarSet.inter all vs)) then
        invalid_arg "NumS.quantified_clauses_valid: overlapping quantifier blocks";
      let fvs = match block with Forall _ -> VarSet.union fvs vs | Exists _ -> fvs in
      fvs, VarSet.union all vs) (VarSet.empty, VarSet.empty) prefix in
  List.iter (fun (adm, post) ->
      if not (VarSet.subset (fvs_formula adm) all_forall) then
        invalid_arg "NumS.quantified_clauses_valid: admission variable not bound by Forall";
      if not (VarSet.subset (fvs_formula post) all_bound) then
        invalid_arg "NumS.quantified_clauses_valid: post variable not bound in prefix")
    clauses;
  let charge = row_charge max_rows in
  let exception Refuted in
  let init_clause (adm, post) =
    charge 1;
    let adm = dedup_atoms adm in
    let post = dedup_atoms post in
    let adm_live = adm = [] ||
      (match satisfiable_charged ~charge adm with Right _ -> true | Left _ -> false) in
    if not adm_live then None
    else
      (* Satisfiable constant admission atoms are tautologies; drop them so
         every remaining atom belongs to a [Forall] block. *)
      let adm = List.filter (fun a -> not (VarSet.is_empty (fvs_atom a))) adm in
      let region =
        if post = [] then [empty_cell]
        else match satisfiable_charged ~charge post with
          | Left _ -> []
          | Right _ -> [{ closed = post; strict = [] }] in
      if is_tautology_region region then None
      else if adm = [] && region = [] then raise Refuted
      else Some (adm, region) in
  let same_adm a1 a2 = subformula a1 a2 && subformula a2 a1 in
  let group_by_adm comp =
    let rec insert (adm, region) = function
      | [] -> [adm, [region]]
      | (a, rs) :: rest when same_adm a adm -> (a, region :: rs) :: rest
      | item :: rest -> item :: insert (adm, region) rest in
    List.fold_left (fun acc item -> insert item acc) [] comp in
  let intersect_all ~context = function
    | [] -> assert false
    | first :: others ->
      List.fold_left (region_intersect_charged ~charge ~context) first others in
  let rec group_components = function
    | [] -> []
    | (ex0, c0) :: rest ->
      let rec grow exs comp pending =
        let joined, remaining = List.partition (fun (ex, _) ->
            not (VarSet.is_empty (VarSet.inter exs ex))) pending in
        if joined = [] then comp, remaining
        else
          let exs = List.fold_left (fun acc (ex, _) -> VarSet.union acc ex) exs joined in
          grow exs (List.rev_append (List.map snd joined) comp) remaining in
      let comp, remaining = grow ex0 [c0] rest in
      comp :: group_components remaining in
  let elim_block conjuncts = function
    | Forall vars ->
      map_some (fun (adm, region) ->
          let adm_here, adm_outer = List.partition (fun a ->
              not (VarSet.is_empty (VarSet.inter vars (fvs_atom a)))) adm in
          let region = region_project_forall_charged ~charge ~vars ~admission:adm_here region in
          if is_tautology_region region then None
          else if adm_outer = [] && region = [] then raise Refuted
          else Some (adm_outer, region))
        conjuncts
    | Exists vars ->
      let untouched, active = List.fold_left (fun (untouched, active) (adm, region) ->
          let ex = VarSet.inter vars (fvs_region region) in
          if VarSet.is_empty ex then (adm, region) :: untouched, active
          else untouched, (ex, (adm, region)) :: active) ([], []) conjuncts in
      let solved = map_some (function
          | [] -> None
          | [(adm, region)] ->
            let ex = VarSet.inter vars (fvs_region region) in
            let region = region_project_exists_charged ~charge ~vars:ex region in
            if is_tautology_region region then None
            else if adm = [] && region = [] then raise Refuted
            else Some (adm, region)
          | comp ->
            (* Merge conjuncts sharing the exact same admission before
               expanding any remaining per-conjunct admission atoms. *)
            let grouped = List.map (fun (adm, rs) ->
                adm, intersect_all ~context:adm rs) (group_by_adm comp) in
            match grouped with
            | [] -> None
            | [(adm, merged)] ->
              let ex = VarSet.inter vars (fvs_region merged) in
              let region = region_project_exists_charged ~charge ~vars:ex merged in
              if is_tautology_region region then None
              else if adm = [] && region = [] then raise Refuted
              else Some (adm, region)
            | (adm0, _) :: rest as grouped ->
              let adm_common = List.filter (fun a ->
                  List.for_all (fun (adm, _) -> List.exists (eq_atom a) adm) rest) adm0 in
              let materialized = List.map (fun (adm, region) ->
                  let adm_extra = List.filter (fun a ->
                      not (List.exists (eq_atom a) adm_common)) adm in
                  if adm_extra = [] then region
                  else
                    let neg_extra = complement_region_charged ~charge
                        ~context:[empty_cell] [{ closed = adm_extra; strict = [] }] in
                    unique_sorted (neg_extra @ region)) grouped in
              let merged = intersect_all ~context:adm_common materialized in
              let ex = VarSet.inter vars (fvs_region merged) in
              let region = region_project_exists_charged ~charge ~vars:ex merged in
              if is_tautology_region region then None
              else if adm_common = [] && region = [] then raise Refuted
              else Some (adm_common, region))
          (group_components active) in
      List.rev_append untouched solved in
  try
    let conjuncts = map_some init_clause clauses in
    let final = List.fold_left elim_block conjuncts (List.rev prefix) in
    List.for_all (fun (_, region) -> region <> []) final
  with Refuted -> false

(* A disjunct may leave a key free. Two opposite rays can also isolate
   an endpoint: the linear admission forces one arm's term nonnegative,
   so that arm can hold only at equality. Wider separated intervals can
   still benefit from the ordinary component probes. *)
let has_conditional_key_bound ~keys phi =
  let direction key (vars,_,_) =
    if List.exists (fun (m, _) -> Mon.degree m >= 2 && Mon.has_var key m) vars then 0
    else try sign_num (List.assoc [key] vars) with Not_found -> 0 in
  let linear = lazy (satisfiable (List.filter (function Eq _ | Leq _ -> true | _ -> false) phi)) in
  let boundary t loc = match Lazy.force linear with
    | Left _ -> false
    | Right state ->
      implies_cnj state [Leq (Cst (0,1),t,loc)] &&
      (match satisfiable ~state [Eq (t,Cst (0,1),loc)] with Right _ -> true | Left _ -> false) in
  List.exists (function
      | Subopti (a,b,loc) as atom ->
        let sides = match flatten ~cmp_v:compare atom with
          | Subopti_w (u,v) -> List.map (fun k -> direction k u,direction k v) keys
          | _ -> assert false in
        List.exists (fun (u,v) -> (u=0) <> (v=0)) sides ||
        (List.exists (fun (u,v) -> u*v < 0) sides && (boundary a loc || boundary b loc))
      | _ -> false) phi

(* A guarded graph can select different affine keys across an unbounded
   change of package width. Keep the key inside the call's permitted interval
   even where no choice avoids the guard. Such calls still have to be checked. *)
let guarded_interval_call ?(checks=[]) ~inputs ~key ~result ~bands ~post pre loc =
  let var v = [[v],!/1], !/0, loc in
  let const c = [],c,loc in
  let sub a b = diff ~cmp_v:compare a b in
  let integral (vars,c,_) =
    is_integer_num c && List.for_all (fun (_,a) -> is_integer_num a) vars in
  let bounds v shift phi =
    let row (vars,c,_ as w) =
      if w_has_nonlinear w then None else
      let coef = try List.assoc [v] vars with Not_found -> !/0 in
      if coef =/ !/0 then None else
      let rest = List.remove_assoc [v] vars,c,loc in
      let vs,c,_ = sub (mult (minus_num !/1 // coef) rest) shift in
      if List.for_all (function ([v],_) -> VarSet.mem v inputs | _ -> false) vs
      then begin
        (* A fractional endpoint could discard the only integer witness. *)
        let bound = vs,c,loc in
        if not (integral bound) then raise Not_found;
        Some (coef </ !/0, bound)
      end else None in
    let lo,hi = List.partition fst (map_some row (interval_rows phi)) in
    unique_sorted ~cmp:nonq_cmp_w (List.map snd lo), unique_sorted ~cmp:nonq_cmp_w (List.map snd hi) in
  let term (vs,c,_ as w) =
    let check n = let j,_ = frac_of_num n in if j = min_int then raise Not_found in
    check c; List.iter (fun (_,a) -> check a) vs; expand_w w in
  let atoms = ref [] in
  let emit a = atoms := a :: !atoms in
  let fresh () = var (Terms.fresh_num_var ()) in
  let extreme minimum out a b =
    let side x = term (if minimum then sub out x else sub x out) in
    emit (Opti (side a, side b, loc)) in
  let combine minimum = function
    | [] -> raise Not_found
    | first::rest -> List.fold_left (fun a b ->
        let out = fresh () in extreme minimum out a b; out) first rest in
  try
    let lows,highs = bounds key (const !/0) pre
    and firsts,lasts = bounds result (var key) post in
    let lower = combine false lows and upper = combine true highs in
    let first = combine false firsts and last = combine true lasts in
    let linear t = match flatten ~cmp_v:compare (Leq (t,Cst (0,1),loc)) with
      | Leq_w w when not (w_has_nonlinear w) && integral w -> w | _ -> raise Not_found in
    let bands = List.map (fun (l,u) -> linear l,linear u) bands in
    let half = !/1 // !/2 in
    let threshold u = sub (sum_w ~cmp_v:compare u (const half)) first in
    (* Select lo at a negative test and hi at a positive one. At a
       rational tie the interval stays inhabited. On integer operands
       the half-unit tests below never tie. *)
    let choose out lo hi test =
      emit (Leq (term lo, term out, loc));
      emit (Leq (term out, term hi, loc));
      emit (Subopti (term (mult !/(-1) test), term (sub out lo), loc));
      emit (Subopti (term test, term (sub hi out), loc)) in
    let step anchor x (l,u) =
      let left = sub (sub l last) (const !/1) in
      let down = fresh () and next = fresh () in
      extreme true down x left;
      choose next down x (sub (match anchor with None -> x | Some a -> a) (threshold u));
      match sub l u with
      | [],c,_ -> if c <=/ !/0 then next else x
      | gap ->
        let out = fresh () in
        choose out next x (sub gap (const half)); out in
    (match bands with
     | [] -> raise Not_found
     | [_,u] ->
       (* If the largest legal key cannot pass to the right of this band,
          any legal key avoiding it on the left can be replaced by the least. *)
       choose (var key) lower upper (sub upper (threshold u))
     | ((vars,_,_),_)::_ ->
       let ordered = List.for_all (fun ((vs,_,_),_) -> compare_comb vs vars = 0) bands in
       let bands = List.sort (fun (l,_) (m,_) -> nonq_cmp_w m l) bands in
       (* When every package contains upper+first, its position determines
          which side of each band a legal opening can use. Otherwise a strict
          move passes a new left end; at most one full sweep per band suffices. *)
       let anchor = if ordered then None else
           let shared = Leq (term (sum_w ~cmp_v:compare upper first),
                             term (sum_w ~cmp_v:compare lower last),loc) in
           match satisfiable (pre @ !atoms) with
           | Right state when implies_cnj state [shared] -> Some upper
           | _ -> None in
       let rec sweep n x = if n=0 then x else sweep (n-1) (List.fold_left (step anchor) x bands) in
       let finish = sweep (if ordered || anchor <> None then 1 else List.length bands) upper in
       extreme false (var key) lower finish);
    let graph = List.rev !atoms in
    (* Other key-dependent constraints may narrow or disconnect the interval.
       Verify them for the chosen key under the original public premise, whose
       key has its own fresh name. The graph itself is total by construction. *)
    let extra = List.filter (fun atom ->
        if not (VarSet.mem key (NumDefs.fvs_atom atom)) then false else
        match atom with
        | Eq _ | Leq _ -> not (VarSet.subset (NumDefs.fvs_atom atom) (VarSet.add key inputs))
        | _ -> true) pre in
    let covered = extra = [] ||
      let rename = VarMap.singleton key (Terms.fresh_num_var ()) in
      let original = List.map (NumDefs.hvsubst_atom rename) pre in
      match satisfiable (original @ graph) with
      | Right state -> implies_cnj state extra | _ -> false in
    (* Replay openings in the written package before committing to a
       whole-definition search. No private residual from abduction is available
       here. A shared policy must justify every proposed exclusion. *)
    if not covered then [] else if checks = [] then [graph] else
    let state = satisfiable_exn (pre @ graph @ post) in
    let r = Lin (1,1,result) in
    if List.for_all (fun (l,u) -> match satisfiable ~state [Leq (l,r,loc); Leq (r,u,loc)] with
        | Left _ -> true | Right _ -> false) checks then [graph] else []
  with Not_found | Nonlinear_elimination | Terms.Contradiction _ -> []
     | Failure msg when msg = "int_of_big_int" -> []

let holds ?cmp_v q avs (state : state) cnj : state =
  let cmp_v = match cmp_v with Some c -> c | None -> make_cmp q in
  let cmp_w = order_rows cmp_v in
  let eqs, ineqs, optis, suboptis = rekey_state ~cmp_v ~cmp_w state in
  let state, _, _, _, _ = solve_scoped ~use_quants:(Fail_viol avs)
      ~eqs ~ineqs ~optis ~suboptis ~cnj ~cmp_v ~cmp_w q.uni_v in
  state

let abductive_holds ?cmp_v q ~bvs (state : state) cnj =
  let cmp_v = match cmp_v with Some c -> c | None -> make_cmp q in
  let cmp_w = order_rows cmp_v in
  let eqs, ineqs, optis, suboptis = rekey_state ~cmp_v ~cmp_w state in
  let state, _, _, _, quant_viol_cnj =
    solve_scoped ~use_quants:(Store_viol bvs)
      ~eqs ~ineqs ~optis ~suboptis ~cnj ~cmp_v ~cmp_w q.uni_v in
  state, expand_formula quant_viol_cnj

(* For an affine template with the given coefficient columns and constant,
   eliminate the Farkas multipliers witnessing its validity on a linear cell. *)
let affine_validity ~charge loc columns constant eqs bounds =
  let add_row nonnegative (private_vars, cols, constant, signs) (vs,c,_ as w) =
    if w_has_nonlinear w then raise Not_found;
    let u = Terms.fresh_num_var () in
    let cols = List.fold_left (fun map (m,k) ->
        match m with
        | [v] ->
          let xs,b = try VarMap.find v map with Not_found -> [],!/0 in
          VarMap.add v ((u,minus_num k)::xs,b) map
        | _ -> raise Not_found) cols vs in
    let signs = if nonnegative then Leq (Cst (0,1), Lin (1,1,u),loc)::signs else signs in
    VarSet.add u private_vars, cols, (u,minus_num c)::constant, signs in
  let initial = VarSet.empty, columns, constant, [] in
  let private_vars, cols, constant, signs = List.fold_left (add_row true)
      (List.fold_left (add_row false) initial (unsubst eqs)) (unsolve bounds) in
  let row (xs,b) =
    expand_w (norm_w ~cmp_v:compare (List.map (fun (v, k) -> [v], k) xs, b, loc)) in
  let zero = Cst (0,1) in
  let dual = VarMap.fold (fun _ col facts -> Eq (row col,zero,loc)::facts)
      cols (Leq (row (constant,!/0),zero,loc)::signs) in
  match project_exists_charged ~charge ~vars:private_vars dual with
  | [cone] -> cone
  | _ -> raise Not_found

(* The numeric solver eliminates variables in descending name order.
   In ascending order every bound can already be evaluated. Choose the
   value nearest zero in the feasible interval of each coefficient. *)
let coordinate_interval eqs bounds values v =
  let eval (vars,c,_) =
    List.fold_left (fun n (m,k) ->
        let prod = List.fold_left (fun acc u -> acc */ VarMap.find u values) !/1 m in
        n +/ k */ prod) c vars in
  if MonMap.mem [v] eqs then
    let n = Some (eval (MonMap.find [v] eqs)) in n,n
  else
    let lo,hi = try MonMap.find [v] bounds with Not_found -> affine_empty,affine_empty in
    let endpoint combine sides = match affine_map_to_list eval sides with
      | [] -> None | x::xs -> Some (List.fold_left combine x xs) in
    endpoint max_num lo, endpoint min_num hi

let nearest_in_interval (lo,hi) x =
  let x = match lo with None -> x | Some k -> max_num k x in
  match hi with None -> x | Some k -> min_num k x

let constant_witness ~max_rows ~integer value phi loc =
  let charge = row_charge (Some max_rows) in
  let coordinate = Terms.fresh_var (if integer then Int_sort else Num_sort) in
  let facts = Eq (Lin (1,1,coordinate),value,loc) :: phi in
  let variables = VarSet.elements (fvs_formula facts) in
  let found = ref None in
  let sample eqs bounds =
    charge 1;
    if state_has_nonlinear (eqs, bounds, [], []) then false else
    let rec assign values = function
    | [] ->
      found := Some (expand_cst (VarMap.find coordinate values));
      true
    | x::rest ->
      let lo,hi = coordinate_interval eqs bounds values x in
      let choose n =
        charge 1;
        assign (VarMap.add x n values) rest in
      if var_sort x <> Int_sort then choose (nearest_in_interval (lo,hi) (!/0)) else
      let lo,hi = Option.map ceiling_num lo,Option.map floor_num hi in
      match lo,hi with
      | Some l,Some h when l >/ h -> false
      | _ ->
        let nearest = nearest_in_interval (lo,hi) (!/0) in
        let rec retry offset =
          let above = nearest +/ offset and below = nearest -/ offset in
          let fits_above = Option.fold ~none:true ~some:(fun h -> above <=/ h) hi
          and fits_below = Option.fold ~none:true ~some:(fun l -> l <=/ below) lo in
          (fits_above && choose above) || (fits_below && choose below) ||
          ((fits_above || fits_below) && retry (offset +/ !/1)) in
        choose nearest || retry (!/1) in
    assign VarMap.empty variables in
  (try ignore (satisfiable_case_charged ~charge sample facts)
   with Terms.Contradiction _ -> ());
  !found

let bounded_integer_points ~max_rows ~max_points value formulas loc =
  let charge = row_charge (Some max_rows) in
  let coordinate = Terms.fresh_num_var () in
  let link = Eq (Lin (1,1,coordinate),value,loc) in
  let points = ref [] in
  let rec add hi n =
    if n <=/ hi then (
      if not (List.exists ((=/) n) !points) then (
        if List.length !points >= max_points then raise Projection_limit;
        points := n :: !points);
      add hi (n +/ !/1)) in
  let collect eqs bounds =
    charge 1;
    if state_has_nonlinear (eqs, bounds, [], []) then raise Nonlinear_elimination;
    (match coordinate_interval eqs bounds VarMap.empty coordinate with
     | Some lo,Some hi -> add (floor_num hi) (ceiling_num lo)
     | _ -> raise Projection_limit);
    (* Keep visiting the linear cases to cover every interval. *)
    false in
  List.iter (fun phi ->
      let facts = link :: phi in
      let hidden = VarSet.remove coordinate (fvs_formula facts) in
      List.iter (fun cell ->
          try ignore (satisfiable_case_charged ~charge collect cell)
          with Terms.Contradiction _ -> ())
        (project_exists_charged ~charge ~vars:hidden facts)) formulas;
  List.map expand_cst !points

(* The largest number of rows one check of [separating_guard] may derive.
   In the test suite no check there derives more than 14. Before the
   variable limit below, the checks of [kept_tap] (driver 28) that took 4
   to 16 s each kept over 2,000. *)
let separating_guard_max_rows = 1000

let guard_separator_exhausted () =
  match !active_guard_budget with
  | None -> false
  | Some budget -> budget.separator_exhausted ()

let separating_guard_charge () =
  let on_limit _ =
    Option.iter (fun budget -> budget.separator_limit ()) !active_guard_budget in
  let rows = row_charge ~on_limit (Some separating_guard_max_rows) in
  let rows = match !active_guard_budget with
    | None -> rows
    | Some budget ->
      fun n ->
        if budget.separator_exhausted () then raise Projection_limit;
        rows n in
  charge_guard_rows ~kind:Guard_separator rows

(* Valid affine inequalities on a cell form a polyhedral cone in the
   coefficients of the inequality. Farkas multipliers give its existential
   description. Project them away before comparing the forbidden and live
   cells, so a live cell may keep any one of its points. *)
let solve_forbidden ~charge forbidden =
  let rec loop states = function
    | [] -> Some (List.rev states)
    | (cnj, _) :: rest ->
      match satisfiable_charged ~charge:(charge ()) cnj with
      | Left _ -> loop states rest
      | Right state -> loop (state :: states) rest in
  try loop [] forbidden with Projection_limit | Nonlinear_elimination -> None

let separating_guard_of_states ~variables ~live ~forbidden_states ~fuel ~accept loc =
  if forbidden_states = [] || guard_separator_exhausted () then None else
  (* Every solve here is capped. Running out of rows ends the search like
     running out of fuel: no guard is found. *)
  let charge = separating_guard_charge in
  let satisfiable ?state cnj = satisfiable_charged ~charge:(charge ()) ?state cnj
  and satisfiable_exn ?state cnj =
    satisfiable_case_charged ~charge:(charge ()) ?state (fun _ _ -> true) cnj
  and implies_cnj state cnj = implies_cnj_charged ~charge:(charge ()) state cnj in
  try
  let fresh = Terms.fresh_num_var in
  let normal = VarSet.fold (fun v cols -> VarMap.add v (fresh ()) cols)
      variables VarMap.empty in
  let offset = fresh () in
  let spend () = if !fuel <= 0 then raise Not_found else decr fuel in
  let validity columns constant eqs bounds =
    spend ();
    affine_validity ~charge:(charge ()) loc columns constant eqs bounds in
  let columns = VarMap.map (fun a -> [a,!/1],!/0) normal in
  let case_cones state =
    let cases = ref [] in
    let collect eqs bounds =
      cases := validity columns [offset,!/1] eqs bounds :: !cases; false in
    (* Returning false asks the visitor to continue through every feasible arm. *)
    ignore (state_has_case ~charge:(charge ()) collect state);
    !cases in
  let forbidden_cones = concat_map case_cones forbidden_states in
  (* Without a satisfiable forbidden cell there is nothing to separate from;
     solving over [live_cones] alone would synthesize an arbitrary bound. *)
  if forbidden_cones = [] then None else
  let live_cones = List.map (fun state -> List.concat (case_cones state)) live in
  let names = List.sort compare (offset :: List.map snd (varmap_to_assoc normal)) in
  let model (eqs,bounds,_,_) =
    let assign values v =
      VarMap.add v (nearest_in_interval (coordinate_interval eqs bounds values v) (!/0)) values in
    let values = List.fold_left assign VarMap.empty names in
    let vs = List.map (fun (v,a) -> [v],VarMap.find a values) (varmap_to_assoc normal) in
    expand_w (norm_w ~cmp_v:compare (vs,VarMap.find offset values,loc)) in
  (* All projected rows are homogeneous. A common rescaling turns finitely
     many strict violations into weak inequalities with unit margins. *)
  let violation lc x y = Leq (Add [y; Cst (1,1)],x,lc) in
  let rec select state = function
    | [] -> Some (model state)
    | cone::rest -> find_map (fun atom ->
        find_map (fun side ->
            spend ();
            match satisfiable ~state side with
            | Left _ -> None | Right next -> select next rest)
          (atom_violations violation atom)) cone in
  let full = !fuel in
  let attempt f = fuel := full;
    try f () with Not_found | Projection_limit | Nonlinear_elimination -> None in
  let single cone = select (satisfiable_exn cone) live_cones in
  match attempt (fun () -> match single (List.concat forbidden_cones) with
      | None -> None | Some w -> accept [w]) with
  | Some _ as answer -> answer
  | None when List.length forbidden_cones <= 1 || guard_separator_exhausted () -> None
  | None ->
    let cones = List.map satisfiable_exn forbidden_cones in
    (* In different cells independently selected normals may preserve
       different tuples. Fix witnesses first, then solve one linear
       coefficient system per forbidden cell at the very same points. *)
    let samples state =
      let facts = formula_of_state state in
      let hidden = VarSet.diff (fvs_formula facts) variables in
      let cases = ref [] in
      let collect eqs bounds = spend (); cases := (eqs,bounds)::!cases; false in
      List.iter (fun cell -> match satisfiable cell with
          | Left _ -> ()
          | Right st ->
            ignore (state_has_case ~charge:(charge ()) collect st))
        (project_exists_charged ~charge:(charge ()) ~vars:hidden facts);
      !cases in
    (* With the other witnesses fixed, coefficients in each surviving system
       K already protect them. A new point x is blocked exactly when every
       (a,c) in K satisfies a.x+c <= 0. Dualize K with coefficient (x,1).
       The last live cell must miss all of these blocking polyhedra at once. *)
    let evaluation = VarMap.fold (fun v a cols -> VarMap.add a ([v,!/1],!/0) cols)
        normal (VarMap.singleton offset ([],!/1)) in
    let last_point states cells yield =
      let blocked = List.map (fun (eqs,bounds,_,_) -> validity evaluation [] eqs bounds) states in
      let slack = fresh () in
      let e = Lin (1,1,slack) in
      let positive lc x y = Leq (Add [y;e],x,lc) in
      let last a b = match a=slack,b=slack with
        | true,false -> 1 | false,true -> -1 | _ -> state_cmp_v a b in
      let rec outside state = function
        | [] ->
          let eqs,bounds,_,_ = solve ~charge:(charge ())
              ~cnj:(formula_of_state state)
              ~cmp_v:last ~cmp_w:(order_rows last) (fun _ -> false) in
          let choose values v x = nearest_in_interval (coordinate_interval eqs bounds values v) x in
          let gap = choose VarMap.empty slack (!/1) in
          if gap <=/ !/0 then None else
          let point = VarSet.fold (fun v values -> VarMap.add v (choose values v (!/0)) values)
              variables (VarMap.singleton slack gap) in
          yield point
        | region::rest -> find_map (fun atom -> find_map (fun side ->
              spend ();
              match satisfiable ~state side with
              | Right next when not (implies_cnj next [Leq (e,Cst (0,1),loc)]) ->
                outside next rest
              | _ -> None) (atom_violations positive atom)) region in
      find_map (fun (eqs,bounds) -> outside (eqs,bounds,[],[]) blocked) cells in
    let refinable = ref false in
    let rec fit grid states = function
      | [] -> accept (List.map model states)
      | cells::rest ->
        let at_point point =
          let vs = VarMap.fold (fun v a xs -> ([a],VarMap.find v point)::xs) normal [[offset],!/1] in
          let face = Leq (Cst (1,1),expand_w (norm_w ~cmp_v:compare (vs,!/0,loc)),loc) in
          try fit grid (List.map (fun st -> satisfiable_exn ~state:st [face]) states) rest
          with Terms.Contradiction _ -> None in
        if rest=[] then last_point states cells at_point else
        let sample (eqs,bounds) =
          let rec assign values = function
            | [] -> at_point values
            | v::vs ->
              let lo,hi as limits = coordinate_interval eqs bounds values v in
              (match lo,hi with Some l,Some h when l =/ h -> () | _ -> refinable := true);
              let middle = match lo,hi with Some l,Some h -> [(l +/ h) // !/2] | _ -> [] in
              let ends = map_some (fun x -> x) [lo;hi] in
              let values_at_v = unique_sorted ~cmp:compare_num
                  (middle @ ends @ List.map (nearest_in_interval limits) grid) in
              find_map (fun x -> spend (); assign (VarMap.add v x values) vs) values_at_v in
          assign VarMap.empty (VarSet.elements variables) in
        find_map sample cells in
    attempt (fun () ->
        let faces = List.map (fun cone -> match single cone with
            | Some form -> form | None -> raise Not_found) forbidden_cones in
        match accept faces with Some _ as guard -> guard | None ->
        let degrees cells = List.fold_left (fun n (eqs,_) ->
            max n (VarSet.fold (fun v count -> if MonMap.mem [v] eqs then count else count+1)
                     variables 0)) 0 cells in
        (* Any point retained in a smaller live region also witnesses a
           containing one. Apply this only after private indices are projected. *)
        let subset a b = List.for_all (fun (ae,ab) ->
            List.exists (fun (be,bb) ->
                spend (); implies_cnj (ae,ab,[],[]) (expand_eqineqs be bb)) b) a in
        let required = List.fold_left (fun old st ->
            let cells = samples st in
            if List.exists (fun prior -> subset prior cells) old then old
            else cells :: List.filter (fun prior -> not (subset cells prior)) old) [] live in
        let cases = List.map (fun c -> degrees c,c) required in
        let cases = List.map snd (List.stable_sort (fun (a,_) (b,_) -> compare a b) cases) in
        (* Increasing numerator and denominator bounds eventually include
           every rational witness tuple. Endpoints and midpoints also work
           when a coordinate has no small rational in its interval. *)
        let rec refine height grid =
          refinable := false;
          match fit grid cones cases with
          | Some _ as answer -> answer
          | None when not !refinable -> None
          | None ->
            spend ();
            let n = height+1 in
            let rec add k grid = if k > n then grid else
                let a = !/k // !/n and b = !/n // !/k in
                add (k+1) (a :: b :: minus_num a :: minus_num b :: grid) in
            refine n (unique_sorted ~cmp:compare_num (add 1 grid)) in
        refine 0 [!/0])
  with Projection_limit | Nonlinear_elimination -> None

let separating_guard ~variables ~live ~forbidden ~fuel ~accept loc =
  if guard_separator_exhausted () then None else
  match solve_forbidden ~charge:separating_guard_charge forbidden with
  | None | Some [] -> None
  | Some forbidden_states ->
    separating_guard_of_states ~variables ~live ~forbidden_states ~fuel ~accept loc

(* The fuel of [separating_guard] bounds the number of satisfiability
   checks, and [separating_guard_max_rows] the rows one check may create.
   Eliminating variables from the cones costs more with each dimension of
   the coefficient space: with four guard variables a single check created
   thousands of rows. So over more variables, search for a guard on at
   most three of them, fewest first, all sharing the fuel. The guards found
   in the examples have two variables. *)
let separating_guard_max_variables = 3

let sparse_separating_guard ~variables ~live ~forbidden_states ~fuel ~accept loc =
  if forbidden_states = [] || guard_separator_exhausted () then None else
  let search variables =
    separating_guard_of_states ~variables ~live ~forbidden_states ~fuel ~accept loc in
  if VarSet.cardinal variables <= separating_guard_max_variables
  then search variables else
    let vs = VarSet.elements variables in
    let rec search_subsets k chosen = function
      | _ when guard_separator_exhausted () -> None
      | _ when k = 0 -> search chosen
      | [] -> None
      | v::vs ->
        match search_subsets (k - 1) (VarSet.add v chosen) vs with
        | Some _ as guard -> guard
        | None -> search_subsets k chosen vs in
    let rec of_size k =
      if k > separating_guard_max_variables || guard_separator_exhausted () then None else
        match search_subsets k VarSet.empty vs with
        | None -> of_size (k+1)
        | guard -> guard in
    of_size 1

let negation_elim_pre_solved q ~bvs ~verif_cns neg_cns =
  let live = List.map snd verif_cns in
  (*[* Format.printf "NumS.negation_elim:@\nneg_cns=@ %a@\n%!"
    (pr_line_list "| " pr_formula) (List.map (fun (cnj, _, _) -> cnj) neg_cns); *]*)
  (*[* Format.printf "verif_cns=@ %a@\n%!"
    (pr_line_list "| " pr_state) live; *]*)
  if neg_cns = [] then [] else
  (* Pre-solve any forbidden branch the caller has not already solved: drop
     branches proved unsatisfiable so syntactic negation, [choose], and
     [sparse_separating_guard] never run on impossible guards, and reuse the
     solved states across [excludes] and every subset in
     [sparse_separating_guard]. Keep entries whose check hits the row cap so
     budget exhaustion falls back conservatively, without charging the shared
     guard-work budget before [sparse_separating_guard] is actually entered. *)
  let neg_cns, forbidden_states, hit_limit =
    let rec loop kept states hit = function
      | [] -> List.rev kept, List.rev states, hit
      | (bad, loc, Some state) :: rest ->
        loop (((bad, loc), Some state) :: kept) (state :: states) hit rest
      | (bad, loc, None) :: rest ->
        let outcome =
          try Some (satisfiable_charged
                      ~charge:(row_charge (Some separating_guard_max_rows))
                      bad)
          with Projection_limit -> None in
        match outcome with
        | Some (Left _) -> loop kept states hit rest
        | Some (Right state) ->
          loop (((bad, loc), Some state) :: kept) (state :: states) hit rest
        | None ->
          loop (((bad, loc), None) :: kept) states true rest in
    loop [] [] false neg_cns in
  if neg_cns = [] then [] else
  let contradicted state d =
    try ignore (satisfiable_exn ~state d); false
    with Terms.Contradiction _ -> true in
  let validated_num d =
    List.fold_left
      (fun count state -> if contradicted state d then count + 1 else count)
      0 live in
  let killed prem d =
    try contradicted (Lazy.force prem) d
    with Terms.Contradiction _ -> true in
  let score d =
    let broken, refuted =
      List.fold_left
        (fun (broken, refuted as acc) (prem, full) ->
           if not (contradicted full d) then acc
           else
             broken + 1,
             if killed prem d then refuted else refuted + 1)
        (0, 0) verif_cns in
    broken, refuted, formula_size d in
  let better (b1, r1, s1) (b2, r2, s2) =
    b1 < b2 || (b1 = b2 && (r1 < r2 || (r1 = r2 && s1 > s2))) in
  let strictly_better_br (b1, r1, _) (b2, r2, _) =
    b1 < b2 || (b1 = b2 && r1 < r2) in
  let cmp_v = make_cmp q in
  let cmp_w = order_rows cmp_v in
  let cmp_v v1 v2 =
    let c1 = q.uni_v v1 && not (VarSet.mem v1 bvs)
    and c2 = q.uni_v v2 && not (VarSet.mem v2 bvs) in
    if c1 && c2 then cmp_v v1 v2
    else if c1 then -1
    else if c2 then 1
    else cmp_v v1 v2 in
  let uni_v v = q.uni_v v && not (VarSet.mem v bvs) in
  let revert cnj =
    let rev_sb, _, _, _ =
      (* Do not use quantifiers. *)
      solve ~cnj ~cmp_v ~cmp_w q.uni_v in
    MonMap.fold (fun m w acc ->
        match m with
        | [v] when uni_v v -> VarMap.add v (expand_w w) acc
        | _ -> acc) rev_sb VarMap.empty in
  (* The formula will be conjoined to the branches. Note that the
          branch will be non-recursive.  *)
  let public = List.map
      (fun ((cnj, loc), _) ->
         let rev_sb = revert cnj in
         let cnj = List.map (nsubst_atom rev_sb) cnj in
         (*[* Format.printf
           "NumS.negation_elim: rev_sb=%a@\nneg-cnj=%a@\n%!"
           pr_nsubst rev_sb pr_formula cnj; *]*)
         let guard_cnj, cnj = List.partition
             (fun a -> VarSet.exists uni_v (fvs_atom a)) cnj in
         prune_redund ~cmp_v ~cmp_w guard_cnj cnj, loc) neg_cns in
  let try_candidate ?(cmp=better) ?key ((_, sel) as acc) d =
    let key = match key with Some k -> k | None -> score d in
    if cmp key sel then (d, key) else acc in
  let try_leq ?cmp loc acc lhs rhs =
    let w = NumDefs.diff lhs rhs in
    let k = denom w in
    match NumDefs.scale_term_big_int (Big_int.minus_big_int k) w with
    | None -> acc
    | Some lhs -> try_candidate ?cmp acc [Leq (lhs, Cst (-1, 1), loc)] in
  (* An equality in [cnj] (for example from sibling-branch enrichment) can
     make [NumS.simplify] rewrite a guard inequality onto a different variable.
     When direct atoms still break a live branch, stream deduplicated
     inequalities obtained by eliminating one shared linear variable using a
     linear equation in [cnj], bounded by [!abd_timeout_count], and adopt a
     rewrite only when it strictly improves [(broken, refuted)] so larger
     rewrites never displace a direct candidate on an equal score. *)
  let try_rewritten_leqs loc cnj acc =
    let eq_rows = map_some (function
        | Eq (lhs, rhs, lc) ->
          let vars, _, _ as row =
            diff ~cmp_v (flatten_term ~cmp_v lc lhs) (flatten_term ~cmp_v lc rhs) in
          if vars <> [] && List.for_all (fun (m, _) -> List.length m = 1) vars
          then Some row else None
        | _ -> None) cnj in
    if eq_rows = [] then acc
    else
      let seen = Hashtbl.create 16 in
      let leq_rows = map_some (function
          | Leq (lhs, rhs, lc) ->
            let row =
              diff ~cmp_v (flatten_term ~cmp_v lc lhs) (flatten_term ~cmp_v lc rhs) in
            (match expand_atom_opt false row with
             | Some (Leq (l, r, _)) -> Hashtbl.replace seen (l, r) ()
             | _ -> ());
            Some row
          | _ -> None) cnj in
      let budget = ref !abd_timeout_count in
      let best = ref acc in
      let exception Rewrite_done in
      let stop () =
        !budget <= 0 ||
        match !best with _, (0, _, _) -> true | _ -> false in
      (try
         List.iter (fun (eq_vars, _, _ as eq_w) ->
             List.iter (fun (ineq_vars, _, _ as ineq_w) ->
                 List.iter (fun (m, c_eq) ->
                     if stop () then raise Rewrite_done;
                     match m with
                     | [_] when c_eq <>/ !/0 ->
                       (match List.assoc_opt m ineq_vars with
                        | Some c_in when c_in <>/ !/0 ->
                          decr budget;
                          let elim_w =
                            sum_w ~cmp_v ineq_w (mult (minus_num (c_in // c_eq)) eq_w) in
                          let elim_vars, _, _ = elim_w in
                          if elim_vars <> [] then
                            (match expand_atom_opt false elim_w with
                             | Some (Leq (lhs, rhs, _))
                               when not (Hashtbl.mem seen (lhs, rhs)) ->
                               Hashtbl.add seen (lhs, rhs) ();
                               best := try_leq ~cmp:strictly_better_br loc !best lhs rhs
                             | _ -> ())
                        | _ -> ())
                     | _ -> ()) eq_vars) leq_rows) eq_rows
       with Rewrite_done -> ());
      !best in
  let n_live = List.length live in
  let res = concat_map (fun (cnj,loc) ->
         let acc = List.fold_left
             (fun acc c ->
                (*[* Format.printf "NumS.negation_elim: try c=@ %a@\n%!"
                  pr_atom c; *]*)
                match c with
                  | Leq (lhs, rhs, _) -> try_leq loc acc lhs rhs
                  | Eq (lhs, rhs, _) ->
                    let w = NumDefs.diff lhs rhs in
                    let k = denom w in
                    let acc, d1_zero =
                      match NumDefs.scale_term_big_int (Big_int.minus_big_int k) w with
                      | None -> acc, false
                      | Some lhs1 ->
                        let d1 = [Leq (lhs1, Cst (-1, 1), loc)] in
                        let (d1N, _, _) as key = score d1 in
                        try_candidate ~key acc d1, d1N = 0 in
                    if d1_zero then acc
                    else
                      (match NumDefs.scale_term_big_int k w with
                       | None -> acc
                       | Some lhs2 -> try_candidate acc [Leq (lhs2, Cst (-1, 1), loc)])
                  | Opti _ -> acc
                  | Subopti (t1, t2, _) ->
                    let k1 = denom t1 and k2 = denom t2 in
                    (match NumDefs.scale_term_big_int (Big_int.minus_big_int k1) t1,
                           NumDefs.scale_term_big_int (Big_int.minus_big_int k2) t2 with
                     | Some lhs1, Some lhs2 ->
                       try_candidate acc
                         [Leq (lhs1, Cst (-1, 1), loc);
                          Leq (lhs2, Cst (-1, 1), loc)]
                     | _ -> acc))
             ([], (n_live, n_live, 0)) cnj in
         let d, _ =
           match acc with
           | _, (0, _, _) -> acc
           | _ -> try_rewritten_leqs loc cnj acc in
         (*[* Format.printf "NumS.negation_elim: selected d=@ %a@\n%!"
           pr_formula d; *]*)
         d) public in
  (*[* Format.printf "NumS.negation_elim:@\nres=@ %a@\n%!"
    pr_formula res; *]*)
  (* A fixed unit gap can eliminate a live fractional instance, and two
     independently chosen sides can eliminate it only in conjunction.
     Retry with one strict separating alternative per forbidden branch. *)
  let excludes formula = List.for_all (fun ((bad, _), state_opt) ->
      let sat = match state_opt with
        | Some state -> satisfiable ~state formula
        | None -> satisfiable (formula @ bad) in
      match sat with Left _ -> true | Right _ -> false) neg_cns in
  if live = [] || (validated_num res = 0 && excludes res) then res else
  let gap = Terms.fresh_num_var () in
  let epsilon = Lin (1,1,gap) and zero = Cst (0,1) in
  let positive loc a b = Leq (Add [b;epsilon],a,loc) in
  let nonpositive = [Leq (epsilon,zero,dummy_loc)] in
  let choices = List.map (fun (cnj,loc) ->
      concat_map (fun a -> atom_violations (fun _ -> positive loc) a) cnj) public in
  let rec specialize chosen denominator =
    let subst = VarMap.singleton gap (Cst (1,denominator)) in
    let formula = List.map (nsubst_atom subst) chosen in
    if validated_num formula = 0 then
      (if excludes formula then Some formula else None)
    else if denominator = max_int then None
    else specialize chosen (if denominator > max_int / 2 then max_int else 2 * denominator) in
  let fuel = ref !abd_timeout_count in
  let rec choose states chosen = function
    | [] -> specialize chosen 1
    | alternatives::rest ->
      find_map (fun side ->
          if !fuel <= 0 then None else (
            decr fuel;
            try
              let extend state =
                let next = satisfiable_exn ~state side in
                if implies_cnj next nonpositive then raise Not_found;
                next in
              choose (List.map extend states) (List.rev_append side chosen) rest
            with Terms.Contradiction _ | Not_found -> None)) alternatives in
  try match choose live [] choices with
    | Some formula -> formula
    | None ->
      if hit_limit then (
        Option.iter (fun budget -> budget.separator_limit ()) !active_guard_budget;
        res)
      else
        let variables = vars_of_map (fun (cnj,_) -> fvs_formula cnj) public in
        let loc = List.fold_left (fun lc ((_,next), _) -> loc_union lc next) dummy_loc neg_cns in
        let accept forms =
          let chosen = List.map (fun w -> Leq (epsilon,w,loc)) forms in
          let has_margin state = match satisfiable ~state chosen with
            | Left _ -> false | Right next -> not (implies_cnj next nonpositive) in
          if List.for_all has_margin live then specialize chosen 1 else None in
        (match sparse_separating_guard ~variables ~live ~forbidden_states
                 ~fuel:(ref !abd_timeout_count) ~accept loc with
         | Some guard -> guard | None -> res)
  with Not_found -> res | Failure msg when msg = "int_of_big_int" -> res

let negation_elim q ~bvs ~verif_cns neg_cns =
  let verif_cns = List.map (fun st -> Lazy.from_val st, st) verif_cns in
  negation_elim_pre_solved q ~bvs ~verif_cns
    (List.map (fun (cnj, loc) -> cnj, loc, None) neg_cns)

type subst = (term * loc) VarMap.t

let subst_num_formula sb phi =
  if VarMap.is_empty sb then phi
  else List.map (subst_atom (fun _ _ x->x) sb) phi

let subst_formula sb phi =
  if VarMap.is_empty sb then phi
  else List.map (subst_atom Terms.num_v_unbox sb) phi

let separate_subst_aux q ~no_csts ~avoid ~keep ~keep_uni ~bvs ~apply cnj =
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
  let eqs, _, _, _ =
    solve ~cnj ~cmp_v ~cmp_w q.uni_v in
  let single_eqs, comp_eqs =
    partition_map
      (function
        | [v], w -> Left (v, w)
        | m, w -> Right (m, w))
      (MonMap.bindings eqs) in
  let c_eqn, single_eqs =
    if no_csts
    then partition_map
        (function
          | v, ([], cst, lc) -> Left (cst, (v, lc))
          | eq -> Right eq)
        single_eqs
    else [], single_eqs in
  let c_eqn =
    collect ~cmp_k:Num.compare_num c_eqn in
  let leq (v1, _) (v2, _) =
    if VarSet.mem v1 keep = VarSet.mem v2 keep then cmp_v v1 v2 >= 0
    else VarSet.mem v2 keep in
  let c_eqs =
    concat_map
      (fun (cst, vars) ->
         let ov, olc = maximum ~leq vars in
         let o = [[ov], !/1] in
         map_some
           (fun (cv, lc) ->
              if cv=ov then None else Some (cv, (o, !/0, lc)))
           vars
         @ [ov, ([], cst, olc)])
      c_eqn in
  let rows = c_eqs @ single_eqs in
  let eqs, retained = List.partition (fun (v, _) -> not (VarSet.mem v keep)) rows in
  let can_subst v =
    not (VarSet.mem v avoid) && (keep_uni || not (q.uni_v v)) in
  let _, eqs = expand_subst ~cmp_v ~can_subst ~keep ~bvs (varmap_of_assoc eqs) in
  (* An integer variable cannot take a rational or fractional binding, and a
     variable excluded by [avoid] or [uni_v] keeps its defining equation
     rather than being dropped by the caller's substitution filter.
     When several integer variables share the same non-integer RHS (for
     instance through a kept or outer rational variable), eliminate the
     later substitutable ones in terms of the earliest retained representative. *)
  let eqs_ok, held = VarMap.partition subsort_w eqs in
  let eqs_ok, excluded_ok = VarMap.partition (fun v _ -> can_subst v) eqs_ok in
  let held_sorted =
    List.sort (fun (v1, _) (v2, _) -> cmp_v v2 v1) (varmap_to_assoc held) in
  let retained_held, recovered, _ =
    List.fold_left (fun (kept_rows, rec_sb, pivot_sb) (v, w) ->
        let (vars', cst', loc' as w') = subst_w ~cmp_v pivot_sb w in
        if integer_w w' && can_subst v then
          kept_rows, VarMap.add v w' rec_sb, pivot_sb
        else
          let pivot_sb =
            let can_pivot (m, c) =
              (not (Mon.is_int m) || not (Num.is_integer_num c)) &&
              (match Mon.as_var m with
               | Some u ->
                 not (List.exists (fun (m', _) -> m' <> m && Mon.has_var u m') vars')
               | None -> true) in
            match List.find_opt can_pivot vars' with
            | None -> pivot_sb
            | Some (m, _) ->
              let row = ([v], !/(-1)) :: vars', cst', loc' in
              let _, rhs_m = extract_v_subst m row in
              let rhs_m = norm_w ~cmp_v rhs_m in
              MonMap.add m rhs_m (MonMap.map (subst_one ~cmp_v (m, rhs_m)) pivot_sb) in
          (v, w) :: kept_rows, rec_sb, pivot_sb)
      ([], VarMap.empty, MonMap.empty) held_sorted in
  let eqs = varmap_merge eqs_ok recovered in
  let sb = VarMap.map (fun (_, _, lc as w) -> expand_w w, lc) eqs in
  let retained = retained @ varmap_to_assoc excluded_ok @ List.rev retained_held in
  let eqs_mon = VarMap.fold (fun v w acc -> MonMap.add [v] w acc) eqs MonMap.empty in
  let more_single = List.map (fun (v, (_, _, lc as w)) ->
      Eq (Lin (1, 1, v), expand_w w, lc)) retained in
  let more_comp = map_some (fun (m, (_, _, lc as w)) ->
      if List.for_all (fun v -> not (VarMap.mem v eqs)) m then
        Some (Eq (expand_w ([m, !/1], !/0, lc), expand_w (subst_w ~cmp_v eqs_mon w), lc))
      else
        let row = norm_w ~cmp_v (subst_w ~cmp_v eqs_mon (diff ~cmp_v ([m, !/1], !/0, lc) w)) in
        if zero_p row then None
        else
          let lhs, rhs = expand_sides (norm_by_lcd row) in
          Some (Eq (lhs, rhs, lc))) comp_eqs in
  let more = more_single @ more_comp in
  (*[* Format.printf
    "NumS.separate_subst: no_csts=%b@ eq-keys=%a@ sb=%a@\n%!"
    no_csts pr_vars (varmap_domain eqs)
    pr_num_subst sb; *]*)
  if not apply
  then
    sb, more @ List.filter (function Eq _ -> false | _ -> true) cnj
  else
    let _, ineqn, optis, suboptis = split_flatten ~cmp_v cnj in
    (* FIXME: drop [keep] variables before substituting? *)
    let ineqn = List.map (norm_by_lcd % subst_w ~cmp_v eqs_mon) ineqn in
    let optis = List.map (subst_2w ~cmp_v eqs_mon) optis in
    let suboptis = List.map (subst_2w ~cmp_v eqs_mon) suboptis in
    let ineqn = List.filter
        (function [], cst, _ when cst <=/ !/0 -> false | _ -> true)
        ineqn in
    let phi_num = cnj_to_num_formula ([], ineqn, optis, suboptis) in
    (*[* Format.printf "NumS.separate_subst: bvs=%a@ phi=%a@\n%!"
      pr_vars bvs pr_formula phi_num; *]*)
    sb, more @ phi_num
         
(* TODO: move to VarMap-based solutions? *)
let separate_subst q ?(no_csts=false)
    ?(avoid=VarSet.empty) ?(keep=VarSet.empty) ?(keep_uni=true)
    ?(bvs=VarSet.empty) ~apply cnj =
  (*[* Format.printf "NumS.separate_subst: keep=%a@ bvs=%a@ cnj=%a@\n%!"
    pr_vars keep pr_vars bvs pr_formula cnj; *]*)
  let sb, phi = (* separate_num_subst *)
    separate_subst_aux q ~no_csts ~avoid ~keep ~keep_uni ~bvs ~apply cnj in
  (*[* Format.printf "NumS.separate_subst: res phi=%a@\n%!"
    pr_formula phi; *]*)
  VarMap.map (fun (t, lc) -> Terms.num t, lc) sb,
  VarMap.map (fun (t,lc) -> t) sb,
  phi

let unexpand_cst lhs rhs loc =
  let unpack = function
    | Cst (i, j) -> [], !/i // !/j
    | (Lin _ | Mul _) as t -> [t], !/0
    | Add ts ->
      match List.rev ts with
      | Cst (i, j) :: vars -> vars, !/i // !/j
      | vars -> vars, !/0 in
  let lhs_vars, lhs_cst = unpack lhs in
  let rhs_vars, rhs_cst = unpack rhs in
  let lhs = if lhs_vars = [] then Cst (0, 1) else Add lhs_vars in
  let rhs = if rhs_vars = [] then Cst (0, 1) else Add rhs_vars in
  lhs, rhs, lhs_cst -/ rhs_cst, loc

let add_cst t j k =
  assert (k > 0);
  match t with
  | Add ts -> Add (ts @ [Cst (j, k)])
  | t -> Add [t; Cst (j, k)]

let expand_of_cst_opt lhs rhs cst =
  let left () = Option.map (fun (j, k) -> add_cst lhs j k, rhs) (source_fraction_opt cst)
  and right () = Option.map (fun (j, k) -> lhs, add_cst rhs j k) (source_fraction_opt (minus_num cst)) in
  match sign_num cst with
  | 0 -> Some (lhs, rhs)
  | s when s > 0 ->
    (match left () with
     | Some _ as r -> r
     | None ->
       (* -min_int exceeds max_int on the left, so write min_int on the right. *)
       right ())
  | _ ->
    (match right () with
     | Some _ as r -> r
     | None ->
       (* min_int cannot be negated to the right without wrapping; keep it on the left. *)
       left ())

let cst_fits_expand cst =
  num_fits_int cst || num_fits_int (minus_num cst)

let transitive_cl q cnj =
  let cmp_v = make_cmp q in
  let eqs, ineqs, other =
    List.fold_left (fun (eqs, ineqs, other) a ->
        match a with
        | Eq (t1, t2, loc) ->
          let (_, _, cst, _ as e1) = unexpand_cst t1 t2 loc in
          let e2 = unexpand_cst t2 t1 loc in
          (* Keep input atoms whose combined two-sided constants exceed int,
             so only unrepresentable derived edges are dropped. *)
          let other = if cst_fits_expand cst then other else a :: other in
          e2 :: e1 :: eqs, ineqs, other
        | Leq (t1, t2, loc) ->
          let (_, _, cst, _ as e) = unexpand_cst t1 t2 loc in
          let other = if cst_fits_expand cst then other else a :: other in
          eqs, e :: ineqs, other
        | a -> eqs, ineqs, a :: other)
      ([], [], []) cnj in
  let eqs = List.rev eqs and ineqs = List.rev ineqs and other = List.rev other in
  let eqs = ineq_transitive_cl ~cmp_v eqs in
  let cmp_v v1 v2 = Stdlib.compare v1 v2 in
  let ineqs = ineq_transitive_cl ~cmp_v ineqs in
  let cnj = Hashtbl.fold
      (fun (i,j) (cst, lc) cnj ->
         if i<j then
           match expand_of_cst_opt i j cst with
           | Some (lhs, rhs) -> Eq (lhs, rhs, lc)::cnj
           | None -> cnj
         else cnj)
      eqs [] in
  let cnj = Hashtbl.fold
      (fun (i,j) (cst, lc) cnj ->
         match expand_of_cst_opt i j cst with
         | Some (lhs, rhs) -> Leq (lhs, rhs, lc)::cnj
         | None ->
           match representable_lower_bound cst with
           | Some rcst ->
             (match expand_of_cst_opt i j rcst with
              | Some (lhs, rhs) -> Leq (lhs, rhs, lc)::cnj
              | None -> cnj)
           | None -> cnj)
      ineqs cnj in
  other @ cnj

(* Eliminate fresh pattern-bound numeric variables defined by linear equations
   in a branch premise. Every remaining atom restricts [protected] and must be
   entailed before the branch counts as unconditional. *)
let residual_premise_guards ~protected phi =
  let cmp_v = state_cmp_v in
  let rec eliminate acc = function
    | [] -> List.rev acc
    | Eq_w (vars, _, _ as w) :: rest ->
      (match List.find_opt (function
           | [v], _ ->
             not (VarSet.mem v protected) &&
             not (List.exists (fun (m, _) -> Mon.degree m >= 2 && Mon.has_var v m) vars)
           | _ -> false) vars with
       | Some ([v], _) ->
         let _, rhs = extract_v_subst [v] w in
         let sb = MonMap.singleton [v] (norm_w ~cmp_v rhs) in
         let subst = subst_w_formula ~cmp_v sb in
         eliminate [] (subst (List.rev_append acc rest))
       | _ -> eliminate (Eq_w w :: acc) rest)
    | atom :: rest -> eliminate (atom :: acc) rest in
  try expand_formula (eliminate [] (flatten_formula ~cmp_v phi))
  with Failure msg when msg = "int_of_big_int" -> phi

(* A nonempty invariant satisfying [guard] and [step] must admit a step in the
   recession cone of [guard], i.e. [A (v' - v) + B (z' - z) <= 0] for fresh
   copies [z'] of non-parameter variables. When [guard @ step] is satisfiable
   but adding those homogeneous differences is not, Farkas's lemma exhibits a
   linear ranking functional bounded below on [guard] that decreases strictly
   on every step, refuting any nonempty invariant. *)
let refutes_recursive_step ?max_rows ~params ~guard step =
  Terms.preserving_fresh_ids @@ fun () ->
  let linear = List.filter (function
      | (Eq _ | Leq _) as a -> not (NumDefs.is_nonlinear_atom a)
      | Opti _ | Subopti _ -> false) in
  let guard = linear guard in
  if guard = [] || params = [] then None else
  let step = List.filter (function
      | Eq _ | Leq _ -> true
      | Opti _ | Subopti _ -> false) step in
  let base = guard @ step in
  try
    match satisfiable ?max_rows base with
    | Left _ -> None
    | Right state ->
      let param_map = varmap_of_assoc params in
      let ren = VarSet.fold (fun v acc ->
          let target =
            try VarMap.find v param_map
            with Not_found -> Terms.fresh_num_var () in
          VarMap.add v target acc) (fvs_formula guard) VarMap.empty in
      let recession = List.map (function
          | Eq (t1, t2, lc) ->
            Eq (Add [hvsubst_term ren t1; t2], Add [t1; hvsubst_term ren t2], lc)
          | Leq (t1, t2, lc) ->
            Leq (Add [hvsubst_term ren t1; t2], Add [t1; hvsubst_term ren t2], lc)
          | Opti _ | Subopti _ -> assert false) guard in
      match satisfiable ?max_rows ~state recession with
      | Left (Terms.Contradiction (_, _, _, lc)) -> Some lc
      | Left _ -> Some dummy_loc
      | Right _ -> None
  with Projection_limit | Nonlinear_elimination -> None
     | Failure msg when msg = "int_of_big_int" -> None

module Linear = struct
  include CycleLinear
  let implies_cnj_charged = implies_cnj_charged
  let search_row_charge = search_row_charge
  let cycle_rows = cycle_rows
  let cycle_point = cycle_point
  let normalize_cycle_row = normalize_cycle_row
  let cycle_entails = cycle_entails
  let cycle_bound = cycle_bound
  let cycle_abs = cycle_abs
  let cycle_coefficient = cycle_coefficient
  let cycle_fibres = cycle_fibres
  let expand_opening_defs = expand_opening_defs
  let project_cycle_rows ?reduce vars initial loc =
    project_cycle_rows ?reduce vars initial loc
  let project_cycle_domain ?preserve_int hidden domain loc =
    project_cycle_domain ?preserve_int hidden domain loc
end
