(** Numeric sort operations for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)

let early_num_abduction = ref (* false *)true
let abd_rotations = ref (* 2 *)3(* 4 *)
let abd_prune_at = ref (* 4 *)6(* 10 *)
let abd_timeout_count = ref (* 500 *)1000(* 5000 *)
let abd_candidates_count = ref 100_000
let guard_abduction_work = ref 12_000_000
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

let abd_fail_flag = ref false
let abd_timeout_flag = ref false
let abd_candidates_flag = ref false

let keep_abd_failure original =
  let timed_out = !abd_timeout_flag and exhausted = !abd_candidates_flag
  and failed = !abd_fail_flag in
  fun () ->
    abd_timeout_flag := timed_out;
    abd_candidates_flag := exhausted;
    abd_fail_flag := failed;
    raise original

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

let (!/) i = num_of_int i
type w = (var_name * num) list * num * loc
type w_subst = w VarMap.t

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
       (fun acc (v, k) ->
          if VarSet.mem v bvs && k <>/ !/0 then
            let r = Ratio.float_of_ratio (Num.ratio_of_num k) in
            let r' =
              Ratio.float_of_ratio (Num.ratio_of_num (!/1 // k)) in
            let kk = max (abs_float r) (abs_float r') in
            acc -. update kk
          else acc)
       0. vars)

let w_complexity2 bvs (vars, cst, _) =
  let rcst = Num.ratio_of_num cst in
  let cc =
    abs (Big_int.int_of_big_int (Ratio.numerator_ratio rcst)) +
      abs (Big_int.int_of_big_int
             (Ratio.denominator_ratio rcst)) - 1 in
  List.fold_left
    (fun acc (v, k) ->
       if VarSet.mem v bvs then
         let r = Num.ratio_of_num k in
         let kk =
           abs (Big_int.int_of_big_int (Ratio.numerator_ratio r)) +
             abs (Big_int.int_of_big_int
                    (Ratio.denominator_ratio r)) - 1 in
         acc - kk
       else acc + !opti_postcond_reward)
    cc vars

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

module CombMap = Map.Make (struct type t = (var_name * num) list
                           let compare = compare_comb end)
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

type ineqs = (affine * affine) VarMap.t
type optis = (w * w) list
type suboptis = (w * w) list

let pr_vnum ppf (v, n) =
  Format.fprintf ppf "%s*%s" (string_of_num n) (var_str v)

let pr_w ppf (vs, cst, _ : w) =
  if vs = [] then Format.fprintf ppf "%s" (string_of_num cst)
  else Format.fprintf ppf "@[<2>%a@ +@ %s@]"
    (pr_sep_list "+" pr_vnum) vs (string_of_num cst)

let pr_sw ppf (v, w) =
  Format.fprintf ppf "@[<2>%s@ =@ %a@]" (var_str v) pr_w w

let pr_w_subst ppf sb =
  Format.fprintf ppf "@[<2>%a@]" (pr_sep_list "," pr_sw)
    (varmap_to_assoc sb)

let pr_ineq ppf (v, (wl, wr)) =
  let wl = affine_to_ineqn wl
  and wr = affine_to_ineqn wr in
  Format.fprintf ppf "@[<2>[%a]@ ≤@ %s@ ≤@ [%a]@]"
    (pr_sep_list ";" pr_w) wl (var_str v)
    (pr_sep_list ";" pr_w) wr

let pr_ineqs ppf (ineqs : ineqs) =
  pr_sep_list "," pr_ineq ppf (varmap_to_assoc ineqs)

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


let mult c (vars, cst, loc) =
  List.map (fun (v,k) -> v, c */ k) vars, c */ cst, loc

let sum_w ~cmp_v (vars1, cst1, loc1 as w1) (vars2, cst2, loc2 as w2) =
  let loc = loc_union loc1 loc2 in
  (* Alternative in case arguments were not normalized:  *)
  (* let vars = map_reduce ~cmp_k:cmp_v (+/) (!/0) (vars1 @ vars2) in *)
  (* We normalize [w] combinations prior to operating on them. *)
  (* FIXME: recover normalization guarantee. *)
  let cmp (x,_) (y,_) = cmp_v x y in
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
  let vars = map_reduce ~cmp_k:cmp_v (+/) (!/0) vars in
  let vars =
    List.filter (fun (_,k) -> k <>/ !/0) vars in
  vars, cst, loc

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
  vars <> [] && List.for_all (fun (v, _) -> var_sort v = Int_sort) vars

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
let round_bound ~is_lhs v (vars, cst, loc) =
  if var_sort v <> Int_sort ||
     not (List.for_all (fun (v, _) -> var_sort v = Int_sort) vars) ||
     (is_integer_num cst && List.for_all (fun (_, k) -> is_integer_num k) vars)
  then vars, cst, loc
  else
    let sign = if is_lhs then !/1 else !/(-1) in
    let vars, cst, loc =
      mult sign ((v, !/(-1)) :: vars, cst, loc) in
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
  VarMap.fold
    (fun v (vars, cst, loc) acc -> ((v, !/(-1))::vars, cst, loc)::acc)
    sb []

(* FIXME: no need to sort the variables? *)
let unsolve (ineqs : ineqs) : w list = concat_varmap
  (fun v (left, right) ->
    let left = affine_to_ineqn left
    and right = affine_to_ineqn right in
    List.map (fun (vars, cst, loc) -> (v, !/(-1))::vars, cst, loc)
      left @
      List.map (fun rhs ->
          let vars, cst, loc = mult !/(-1) rhs in
          (v, !/1)::vars, cst, loc)
        right)
  ineqs

let w_atom_loc = function
  | Eq_w (_, _, loc)
  | Leq_w (_, _, loc) -> loc
  | Opti_w ((_, _, lc1), (_, _, lc2))
  | Subopti_w ((_, _, lc1), (_, _, lc2)) -> loc_union lc1 lc2

let flatten ~cmp_v a : w_atom =
  (* We no longer have min/max subterms *)
  let rec flat (vars, cst, loc as acc) = function
    | Add sum ->
      List.fold_left flat acc sum
    | Cst (j,k) -> (vars, cst +/ (!/j // !/k), loc)
    | Lin (j,k,v) -> ((v, !/j // !/k)::vars, cst, loc) in
  let collect t1 t2 loc =
    let zero = [], !/0, loc in
    let w1 = flat zero t1 in
    let w2 = flat zero t2 in
    diff ~cmp_v (norm_w ~cmp_v w1) (norm_w ~cmp_v w2) in
  match a with
  | Eq (t1, t2, loc) ->
    Eq_w (collect t1 t2 loc)
  | Leq (t1, t2, loc) ->
    Leq_w (collect t1 t2 loc)
  | Opti (t1, t2, loc) ->
    let zero = [], !/0, loc in
    let w1 = flat zero t1 in
    let w2 = flat zero t2 in
    Opti_w (norm_w ~cmp_v w1, norm_w ~cmp_v w2)
  | Subopti (t1, t2, loc) ->
    let zero = [], !/0, loc in
    let w1 = flat zero t1 in
    let w2 = flat zero t2 in
    Subopti_w (norm_w ~cmp_v w1, norm_w ~cmp_v w2)

let flatten_formula ~cmp_v cnj = List.map (flatten ~cmp_v) cnj

let subst_w ~cmp_v (eqs : w_subst) (vars, cst, loc : w) : w =
  let sums = List.map
    (fun (v,k) ->
      try let vars, cst, _ = mult k (VarMap.find v eqs) in vars, cst
      with Not_found -> [v,k], !/0)
    vars in
  let vars, csts = List.split sums in
  let vars = map_reduce ~cmp_k:cmp_v (+/) (!/0) (List.concat vars) in
  let vars =
    List.filter (fun (_,k) -> k <>/ !/0) vars in
  let cst = List.fold_left (+/) cst csts in
  vars, cst, loc

let subst_2w ~cmp_v (eqs : w_subst) (w1, w2) =
  subst_w ~cmp_v eqs w1, subst_w ~cmp_v eqs w2

(* FIXME: can we assume normalized form, i.e. that the rightmost
   variable is first? *)
let subst_if_qv ~uni_v ~bvs ~cmp_v (eqs : w_subst) (vars, _, _ as w) =
  if vars=[] then w
  else
    let v, _ = maximum
        (* Order is increasing from right to left, we want the rightmost. *)
        ~leq:(fun (v1, _) (v2, _) -> cmp_v v1 v2 >= 0) vars in
    (* FIXME: [uni_v v] implies [mem v bvs], right? *)
    if uni_v v || VarSet.mem v bvs
    then subst_w ~cmp_v eqs w
    else w

let subst_if_qv_2w ~uni_v ~bvs ~cmp_v (eqs : w_subst) (w1, w2) =
  subst_if_qv ~uni_v ~bvs ~cmp_v eqs w1,
  subst_if_qv ~uni_v ~bvs ~cmp_v eqs w2

let subst_ineqs ~cmp_v eqs ineqs = List.map
  (fun (v, (left, right)) ->
    v, (wset_map (subst_w ~cmp_v eqs) left,
        wset_map (subst_w ~cmp_v eqs) right))
  ineqs

let subst_eqs ~cmp_v ~sb eqs = VarMap.map
  (fun eq -> subst_w ~cmp_v sb eq) eqs

let subst_one ~cmp_v (v, w) (vars, cst, loc as arg) =
  try
    let k, vars = pop_assoc v vars in
    let w_vs, w_cst, w_loc = mult k w in
    let vars = map_reduce ~cmp_k:cmp_v (+/) (!/0) (w_vs @ vars) in
    let vars =
      List.filter (fun (_,k) -> k <>/ !/0) vars in
    let cst = w_cst +/ cst in
    vars, cst, loc
  with Not_found -> arg

let subst_one_sb ~cmp_v w_sb sb =
  List.map (fun (v, w) -> v, subst_one ~cmp_v w_sb w) sb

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

let denom_of_num k =
  let k = ratio_of_num k in
  Ratio.denominator_ratio k

let denom_w (vars,cst,_) =
  let k = List.fold_left
      (fun acc (_,k) ->
         lcm_big_int acc (denom_of_num k))
      (denom_of_num cst) vars in
  num_of_big_int k

let expand_w (vars, cst, loc) =
  let vars = List.map
      (fun (v,c) ->
         let j, k = frac_of_num c in
         Lin (j, k, v)) vars in
  let cst =
    let j, k = frac_of_num cst in
    if j=0 then [] else [Cst (j, k)] in
  match List.rev (cst @ vars) with
  | [] -> Cst (0,1)
  | [t] -> t
  | ts -> Add ts

let split_signed_vars vars = partition_map (fun (v,c) ->
    let j,k = frac_of_num (abs_num c) in
    let term = Lin (j,k,v) in
    if c >/ !/0 then Left term else Right term) vars

let expand_sides_cst (vars, cst, loc) =
  let left_vars, right_vars = split_signed_vars vars in
  let pack vars =
    match List.rev vars with
    | [] -> Cst (0,1)
    | [t] -> t
    | ts -> Add ts in
  pack left_vars, pack right_vars, cst, loc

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

let unexpand_sides_cst ~cmp_v ((lhs, rhs), cst, lc) =
  let unlin = function
    | Lin (i, j, v) -> v, !/i // !/j
    | _ -> assert false in
  let unpack = function
    | Cst (i, j) -> [], !/i // !/j, lc
    | Lin (i, j, v) -> [v, !/i // !/j], !/0, lc
    | Add ts ->
      match List.rev ts with
      | Cst (i, j) :: vars -> List.map unlin vars, !/i // !/j, lc
      | vars -> List.map unlin vars, !/0, lc in
  let lhs_vars, lhs_cst, _ = unpack lhs in
  diff ~cmp_v (norm_w ~cmp_v (lhs_vars, cst +/ lhs_cst, lc))
    (norm_w ~cmp_v (unpack rhs))

let unexpand_sides ~cmp_v ((lhs, rhs), lc) =
  let unlin = function
    | Lin (i, j, v) -> v, !/i // !/j
    | _ -> assert false in
  let unpack = function
    | Cst (i, j) -> [], !/i // !/j, lc
    | Lin (i, j, v) -> [v, !/i // !/j], !/0, lc
    | Add ts ->
      match List.rev ts with
      | Cst (i, j) :: vars -> List.map unlin vars, !/i // !/j, lc
      | vars -> List.map unlin vars, !/0, lc in
  diff ~cmp_v (norm_w ~cmp_v (unpack lhs)) (norm_w ~cmp_v (unpack rhs))

let expand_atom equ (_,_,loc as w) =
  let row = norm_by_gcd w in
  let left,right = try expand_sides row with Failure msg when msg="int_of_big_int" ->
      (* min_int is writable on the left even when its magnitude cannot be
         written on the right. Keep its original sign. *)
      expand_w row,Cst (0,1) in
  if equ then Eq (left, right, loc) else Leq (left, right, loc)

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

let extract_v_subst v (vars, cst, loc) =
  let j, vars = pop_assoc v vars in
  v, mult (!/(-1) // j) (vars, cst, loc)

(* Prefer a single variable on a positive side, e.g. [height = child+1].
   A change of pivot is a row operation on the whole solved system. *)
let expand_subst ~cmp_v ~keep ~bvs eqs =
  let change_pivot pivot (vars, cst, loc) current =
    (* Equal names already have the representative selected by the solver.
       Flipping an alias can rename a repeated result index on every pass. *)
    let alias = match vars with
      | [_, coef] -> coef =/ !/1 && cst =/ !/0
      | _ -> false in
    if alias || not (VarSet.mem pivot bvs) then current else
    let equation = (pivot, !/(-1)) :: vars, cst, loc in
    let free v = not (VarMap.mem v current || VarSet.mem v keep) in
    let repivot v =
      let terms, constant, loc = VarMap.find pivot current in
      if not (List.mem_assoc v terms) then current else
      let row = (pivot, !/(-1)) :: terms, constant, loc in
      let _, rhs = extract_v_subst v row in
      let rhs = norm_w ~cmp_v rhs in
      let others = VarMap.map (subst_one ~cmp_v (v, rhs))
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

let eqineq_to_num_formula (eqn, ineqn) =
  List.map (expand_atom true) eqn
  @ List.map (expand_atom false) ineqn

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
  VarMap.fold
    (fun v (vars,cst,loc) acc -> ((v,!/(-1))::vars,cst,loc)::acc) eqs []

let eqineq_loc_union (eqn, ineqn) =
  List.fold_left loc_union dummy_loc
    (List.map (fun (_,_,lc) -> lc) (eqn @ ineqn))

let un_ans (eqs, ineqs) = unsubst eqs, unsolve ineqs

(* TODO: make wider use of [clean] pruning. *)
let clean_ws preserve iseq eqs = List.filter
    (fun (vars,_,_ as w) ->
       let res =
         List.for_all (fun (v,_) -> VarSet.mem v preserve) vars &&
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

(* Transitive closure modulo constants. *)
let ineq_transitive_cl ~cmp_v edge_l =
  let edges = Hashtbl.create 8 in
  let nodes = Hashtbl.create 8 in
  List.iter
    (fun (t1, t2, cst, loc) ->
       Hashtbl.replace nodes t1 (cst, loc);
       Hashtbl.replace nodes t2 (!/0, dummy_loc);
       Hashtbl.replace edges (t1, t2) (cst, loc))
    edge_l;
  (* More edges by affine displacement. *)
  Hashtbl.iter
    (fun i (c1, lc1) ->
       Hashtbl.iter
         (fun j (c2, lc2) ->
            let vars, _, _ =
              unexpand_sides ~cmp_v ((i, j), dummy_loc) in
            let cst = c1 -/ c2 in
            let w = vars, cst, dummy_loc in
            if taut_w false w
            then Hashtbl.add edges (i, j) (cst, loc_union lc1 lc2))
         nodes) nodes;
  (* Floyd-Warshall algo *)
  let add i j k =
    if not (Hashtbl.mem edges (i, j)) then
      let c1, lc1 = Hashtbl.find edges (i, k)
      and c2, lc2 = Hashtbl.find edges (k, j) in
      let lc = loc_union lc1 lc2 in
      Hashtbl.add edges (i, j) (c1 +/ c2, lc) in
  Hashtbl.iter
    (fun k _ ->
       Hashtbl.iter
         (fun i _ ->
            Hashtbl.iter
              (fun j _ -> try add i j k with Not_found -> ())
              nodes) nodes) nodes;
  edges

let pr_transitive_cl ~cmp_v ppf edges =
  let ineqn = Hashtbl.fold
    (fun key (cst, lc) ineqn ->
      unexpand_sides_cst ~cmp_v (key, cst, lc)::ineqn)
    edges [] in
  pr_ineqn ppf ineqn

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
  let vs = map_some
      (fun (v, _) -> if VarSet.mem v bvs then Some v else None) vars in
  let leq v1 v2 = cmp_v v1 v2 <> Right_of in
  if vs = [] then true
  else
    let v = maximum ~leq vs in
    (*[* Format.printf "no_scope_viol: v=%s@ " (var_str v);
    let res = *]*)
    List.for_all
      (fun (u, _) ->
         (*[* Format.printf "u=%s bvs=%b cmp=%s up=%b@ " (var_str u)
           (VarSet.mem u bvs) (var_scope_str (cmp_v v u))
           (upward_of u v); *]*)
         (* Case of a parameter candidate. *)
         not (VarSet.mem u bvs) && cmp_v v u = Left_of ||
         u == v || upward_of u v || cmp_v v u = Same_params)
      vars
      (*[* in Format.printf "@\n%!"; res *]*)

let no_scope_viol_atom ~cmp_v ~upward_of ~bvs = function
  | Leq_w w -> no_scope_viol ~cmp_v ~upward_of ~bvs w
  | Eq_w w -> no_scope_viol ~cmp_v ~upward_of ~bvs w
  | Opti_w ((vars1, cst1, lc1), (vars2, _, _)) ->
    no_scope_viol ~cmp_v ~upward_of ~bvs (vars1 @ vars2, cst1, lc1)
  | Subopti_w ((vars1, cst1, lc1), (vars2, _, _)) ->
    no_scope_viol ~cmp_v ~upward_of ~bvs (vars1 @ vars2, cst1, lc1)

(* Assumption: [v] is downstream of all [vars] *)
(* TODO: understand why the equivalent of [Terms.quant_viol] utterly
   fails here. *)
(* FIXME: fail on out-of-scope parameters. *)
let quant_viol uni_v cmp_v ~storeable bvs v0 vars =
  (* FIXME: v should already be to the right of vars. *)
  let leq v1 v2 = cmp_v v1 v2 >= 0 in
  let v = maximum ~leq (v0::List.map fst vars) in
  let res = uni_v v &&
            if storeable then VarSet.mem v bvs
            else not (VarSet.mem v bvs) in
  (*[* let v1 = match vars with (v1,_)::_ -> v1 | _ -> v0 in
  if res then
   Format.printf
     "NumS.quant_viol: v=%s; v0=%s; v1=%s; cmp0=%d; cmp1=%d; \
      uni(v)=%b; bvs(v)=%b@\n%!"
    (var_str v) (var_str v0) (var_str v1) (cmp_v v v0) (cmp_v v v1)
    (uni_v v) (VarSet.mem v bvs);
  *]*)
  res

let split_formula cnj =
  List.fold_left (fun (eqn, ineqn, optis, suboptis) ->
      function
      | Eq_w w -> w::eqn, ineqn, optis, suboptis
      | Leq_w w -> eqn, w::ineqn, optis, suboptis
      | Opti_w w12 -> eqn, ineqn, w12::optis, suboptis
      | Subopti_w w12 -> eqn, ineqn, optis, w12::suboptis)
    ([],[],[],[]) cnj

let split_flatten ~cmp_v cnj = split_formula (flatten_formula ~cmp_v cnj)

(* Note: w1 and w2 are just passed without change, unlike what
   [NumDefs.direct_opti] does. *)
let direct_opti ((vars1,cst1,lc1 as w1), (vars2,cst2,lc2 as w2)) =
  let vs1 = vars_of_list (List.map fst vars1)
  and vs2 = vars_of_list (List.map fst vars2) in
  let cand = VarSet.inter vs1 vs2 in
  let cand = VarSet.filter
      (fun v -> Num.sign_num (List.assoc v vars1) =
                Num.sign_num (List.assoc v vars2)) cand in
  try
    let v = VarSet.choose cand in
    let s = Num.sign_num (List.assoc v vars1) in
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

(* Raised by a check given [max_rows] once its projection steps have
   derived more rows than that: one per pair of opposite bounds combined,
   kept or not, and one per row the closure of bounds derives. It is not a
   verdict: the formula may be satisfiable or not. *)
exception Projection_limit
exception Guard_search_limit of string

let guard_search_limit_msg = "guarded numeric abduction exhausted its work limit"
let guard_projection_limit_msg = "guarded numeric abduction reached repeated projection row limits"

type guard_search_budget = {
  spend_work : int -> unit;
  projection_exhausted : unit -> unit;
}

let active_guard_budget = ref None

let make_guard_search_budget () =
  let limit = !guard_abduction_work in
  let used = ref 0 in
  let spend_work n =
    if n > limit - !used then (
      Trace.num_limit "guarded_abduction.work" !used limit;
      raise (Guard_search_limit guard_search_limit_msg));
    used := !used + n in
  (* A required projection can reach its row limit in every replay of an
     item. Each replay has its own local counter. *)
  let stops = ref 0 and max_stops = 4 in
  let projection_exhausted () =
    incr stops;
    if !stops >= max_stops then (
      Trace.num_limit "guarded_abduction.projections" !stops max_stops;
      raise (Guard_search_limit guard_projection_limit_msg)) in
  {spend_work; projection_exhausted}

let with_guard_search_budget budget search =
  let previous = !active_guard_budget in
  active_guard_budget := Some budget;
  Fun.protect ~finally:(fun () -> active_guard_budget := previous) search

(* One count of created rows, shared by every solve it is passed to. *)
let row_charge ?(on_limit=ignore) = function
  | None -> ignore
  | Some limit ->
    let rows = ref 0 in
    fun n ->
      if n > limit - !rows then (on_limit !rows; raise Projection_limit);
      rows := !rows + n

let charge_guard_rows rows =
  match !active_guard_budget with
  | None -> rows
  | Some budget -> fun n -> rows n; budget.spend_work n

let search_row_charge check =
  let limit = !search_max_rows in
  charge_guard_rows
    (row_charge ~on_limit:(fun used -> Trace.num_limit check used limit) (Some limit))

let trans_affine ?(charge=ignore) ~cmp_v (ineqs : ineqs) ~is_lhs wn =
  let rec proj acc wn =
    match wn with
    | [] -> acc
    | ([], _, _ as w)::wn -> proj (affine_add ~is_lhs w acc) wn
    | ((v,k)::vars, cst, loc as w)::wn ->
      let left, right =
        try VarMap.find v ineqs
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
  let eqs =
    if VarMap.is_empty eqs' then eqs
    else varmap_merge (subst_eqs ~cmp_v ~sb:eqs' eqs) eqs' in
  (* A substitution can round both sides of an old pivot inward. Pair
     the updated sides, including bounds from a rational premise state. *)
  let ineqs, ineqn =
    if round_int then VarMap.empty, unsolve ineqs @ ineqn
    else ineqs, ineqn in
  let eqs_implicits = ref [] in
  let round_rows rows =
    if round_int then List.map round_closed_row rows else rows in
  let subst_side_ineq ~is_lhs v sb ohs w =
    let vars, cst, lc as w' = subst_w ~cmp_v sb w in
    if affine_mem ~is_lhs:(not is_lhs) w' ohs
    then eqs_implicits := ((v,!/(-1))::vars,cst,lc) :: !eqs_implicits;
    w' in
  let ineqs = if VarMap.is_empty eqs' then ineqs else VarMap.mapi
      (fun v (wl,wr) ->
        affine_map ~is_lhs:true
          (subst_side_ineq ~is_lhs:true v eqs' wr) wl,
        affine_map ~is_lhs:false
          (subst_side_ineq ~is_lhs:false v eqs' wl) wr)
      ineqs in
  let more_eqn, more_ineqn, more_optis, more_suboptis =
    split_flatten ~cmp_v cnj in
  let more_eqn', more_ineqn', more_optis', more_suboptis' =
    split_formula cnj' in
  let more_eqn = more_eqn' @ more_eqn
  and more_ineqn = more_ineqn' @ more_ineqn
  and more_optis = more_optis' @ more_optis
  and more_suboptis = more_suboptis' @ more_suboptis in
  let eqn = eqn @ more_eqn in
  let optis = optis @ more_optis in
  let suboptis = suboptis @ more_suboptis in
  let ineqn0 = if more_ineqn = [] then ineqn else ineqn @ more_ineqn in
  (*[* Format.printf "NumS.solve: start ineqn0=@ %a@\n%!"
    pr_ineqn ineqn0; *]*)
  assert (not strict || eqn = []);
  let eqn =
    if VarMap.is_empty eqs then eqn
    else List.map (subst_w ~cmp_v eqs) eqn in
  let ineqn0 =
    if VarMap.is_empty eqs then ineqn0
    else List.map (subst_w ~cmp_v eqs) ineqn0 in
  let optis1 = List.map (subst_w ~cmp_v eqs) (flat2 optis) in
  let ineqn = ineqn0 @ optis1 in
  (*[* Format.printf "NumS.solve: subst1 ineqn0=@ %a@\n%!"
    pr_ineqn ineqn0; *]*)
  let eqn = List.map
    (fun (vars, cst, loc) ->
      List.filter (fun (v,k)->k <>/ !/0) vars, cst, loc) eqn in
  let eqn = List.sort cmp_w eqn in
  (*[* Format.printf "NumS.solve: start@ eqn=@ %a@ ineqn=@ %a@\n%!"
    pr_eqn eqn pr_ineqn ineqn; *]*)
  let quant_viol_cnj = ref [] in
  let rec elim acc = function
    | [] -> List.rev acc
    | ((v, k)::vars, cst, loc as w)::eqn
        when storeable && quant_viol uni_v cmp_v ~storeable bvs v vars ->
      quant_viol_cnj := Eq_w w :: !quant_viol_cnj;
      let w_sb = v, mult (!/(-1) // k) (vars, cst, loc) in
      let acc = subst_one_sb ~cmp_v w_sb acc in
      let eqn = List.map (subst_one ~cmp_v w_sb) eqn in
      elim (w_sb::acc) eqn
    | ((v, k)::vars, cst, loc)::eqn
        when use_quants &&
             quant_viol uni_v cmp_v ~storeable:false bvs v vars ->
      (*[* Format.printf "NumS.solve: fail--quant viol eq=@ %a@\n%!"
        pr_w ((v, k)::vars, cst, loc); *]*)
      fail_row "Quantifier violation (numeric equation)" ((v,k)::vars,cst,loc)
    | ((v, k)::vars, cst, loc)::eqn ->
      let w_sb = v, mult (!/(-1) // k) (vars, cst, loc) in
      let acc = subst_one_sb ~cmp_v w_sb acc in
      let eqn = List.map (subst_one ~cmp_v w_sb) eqn in
      elim (w_sb::acc) eqn
    | ([], cst, loc)::eqn when cst =/ !/0 -> elim acc eqn
    | ([], cst, loc)::eqn ->
      (*[* Format.printf "NumS.solve: fail-- eq=@ %a@\n%!"
        pr_w ([], cst, loc); *]*)
      let msg =
        "Failed numeric equation ("^Num.string_of_num cst^"=0)" in
      raise (Terms.Contradiction (Num_sort, msg, None, loc)) in
  (*[* Format.printf "NumS.solve: solving eqs...@\n%!"; *]*)
  (* [eqn0] and [ineqn0] store the unprocessed but substituted new
     equations and inequalities. *)
  let eqn0 = eqn in
  let eqn = varmap_of_assoc (elim [] eqn) in
  let new_eqvars =
    VarSet.union (varmap_domain eqn) (varmap_domain eqs') in
  (*[* Format.printf "NumS.solve: solved eqn=@ %a@\n%!"
    pr_w_subst eqn; *]*)
  let ineqn = if VarMap.is_empty eqn then ineqn
    else List.map (subst_w ~cmp_v eqn) ineqn in
  (*[* Format.printf "NumS.solve: subst2 ineqn=@ %a@\n%!"
    pr_ineqn ineqn; *]*)
  let eqs = if VarMap.is_empty eqn then eqs
    else subst_eqs ~cmp_v ~sb:eqn eqs in
  (* inequalities [left <= v] and [v <= right] *)
  let ineqs = if VarMap.is_empty eqn then ineqs else
      VarMap.mapi (fun v (wl, wr) ->
        affine_map ~is_lhs:true
          (subst_side_ineq ~is_lhs:true v eqn wr) wl,
        affine_map ~is_lhs:false
          (subst_side_ineq ~is_lhs:false v eqn wl) wr) ineqs in
  (*[* Format.printf "NumS.solve: simplified eqn=@ %a@\n%!"
    pr_w_subst eqn; *]*)
  let more_ineqn =
    concat_varmap
      (fun v w ->
        try
          let left, right = VarMap.find v ineqs in
          affine_map_to_list (fun lhs -> diff ~cmp_v lhs w) left @
            affine_map_to_list (fun rhs -> diff ~cmp_v w rhs) right
        with Not_found -> [])
      eqn in
  let ineqs = VarMap.filter
      (fun v _ -> not (VarSet.mem v new_eqvars)) ineqs in
  let ineqn = List.sort cmp_w (more_ineqn @ ineqn) in
  (*[* Format.printf "NumS.solve:@\neqs=%a@\nsimplified ineqn=@ %a@\n%!"
    pr_w_subst (varmap_merge eqn eqs) pr_ineqn ineqn; *]*)
  let project v (vars, cst, loc as lhs) rhs =
    if equal_w ~cmp_v lhs rhs
    then
      let w = (v, !/(-1))::vars, cst, loc in
      if strict then
        fail_row "Failed numeric strict inequality" w
      else Right (norm_w ~cmp_v w)
    else Left (diff ~cmp_v lhs rhs) in
  let rec proj (ineqs : ineqs) implicits ineqn0 =
    (*[* Format.printf
      "NumS.solve-project:@\nineqs=%a@\nimplicits=%a@\nineqn0=@ %a@\n%!"
      pr_ineqs ineqs pr_eqn implicits pr_ineqn ineqn0; *]*)  
    let handle_proj v k vars cst loc ineqn =
      let trans_affine = trans_affine ~charge ~cmp_v ineqs in
      let left, right =
        try VarMap.find v ineqs
        with Not_found -> affine_empty, affine_empty in
      let ineq_l, ineq_r, (more_ineqn, more_implicits) =
        (* Change sides wrt. to variable [v]. *)
        let ohs = mult (!/(-1) // k) (vars, cst, loc) in
        if k >/ !/0
        then
          (if not strict && affine_mem ~is_lhs:false ohs right
           then [], [], ([], [])
           else (charge (CombMap.cardinal left);
                 [], [ohs],
                 affine_partition_map (fun lhs -> project v lhs ohs) left))
        else
          (if not strict && affine_mem ~is_lhs:true ohs left
           then [], [], ([], [])
           else (charge (CombMap.cardinal right);
                 [ohs], [],
                 affine_partition_map (fun rhs -> project v ohs rhs) right)) in
      (*[* Format.printf
        "NumS.solve-project: try v=%s@\nmore_ineqn=@ %a@\nmore_impl=@ %a@\n%!"
        (var_str v) pr_ineqn more_ineqn pr_eqn more_implicits; *]*)  
      let more_ineqn = List.filter
        (function
        | [], cst, _
          when (strict && cst </ !/0) || (not strict && cst <=/ !/0) ->
          false
        | [], cst, loc ->
          fail_row "Failed numeric inequality" ([v,!/(-1)],cst,loc)
        | _ -> true)
        (round_rows more_ineqn) in
      let ineqn =
        merge_one_nonredund ~cmp_w (List.sort cmp_w more_ineqn) ineqn in
      let trans_affine ~is_lhs rows =
        let bounds = trans_affine ~is_lhs rows in
        if round_int then
          affine_map ~is_lhs (round_bound ~is_lhs v) bounds
        else bounds in
      let more_ineqs =
        affine_union ~is_lhs:true
          (trans_affine ~is_lhs:true ineq_l) left,
        affine_union ~is_lhs:false
          (trans_affine ~is_lhs:false ineq_r) right in
      (*[* Format.printf
        "NumS.solve-project: res v=%s@\nmore_ineqn=@ %a@\nineqs_v=@ %a@\n%!"
        (var_str v) pr_ineqn more_ineqn
        pr_ineqs (VarMap.singleton v more_ineqs); *]*)  
      let ineqs = VarMap.add v more_ineqs ineqs in
      proj ineqs (more_implicits @ implicits) ineqn in
    match ineqn0 with
    | [] -> ineqs, implicits
    | ([], cst, _)::ineqn
        when (strict && cst </ !/0) || (not strict && cst <=/ !/0) ->
      proj ineqs implicits ineqn
    | ([], cst, loc)::_ ->
        (*[* Format.printf "NumS.solve: fail-- ineq=@ %a@\n%!"
          pr_w ([], cst, loc); *]*)
      raise (Terms.Contradiction
               (Num_sort,
                "Failed numeric inequality (cst="^
                  Num.string_of_num cst^")",
                None, loc))
    | ((v, k)::vars, cst, loc as w)::ineqn
        when storeable && quant_viol uni_v cmp_v ~storeable bvs v vars ->
      let old_ineq =
        try
          let lhs, rhs = VarMap.find v ineqs in
          let ohs = mult (!/(-1) // k) (vars, cst, loc) in
          if k >/ !/0 then affine_mem ~is_lhs:false ohs rhs
          else affine_mem ~is_lhs:true ohs lhs
        with Not_found -> false in
      if not old_ineq then
        quant_viol_cnj := Leq_w w :: !quant_viol_cnj;
      handle_proj v k vars cst loc ineqn
    | ((v, k)::vars, cst, loc)::ineqn
        when use_quants &&
             quant_viol uni_v cmp_v ~storeable:false bvs v vars ->
        (*[* Format.printf "NumS.solve: fail--quant viol ineq=@ %a@\n%!"
          pr_w ((v, k)::vars, cst, loc); *]*)
      fail_row "Quantifier violation (numeric inequality)" ((v,k)::vars,cst,loc)
    | ((v,k)::vars, cst, loc)::ineqn ->
      handle_proj v k vars cst loc ineqn in
  let solved_eqs = varmap_merge eqn eqs in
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
  (*[* Format.printf "NumS.solve: solving ineqs...@\nineqn=%a@\n%!"
    pr_ineqn ineqn; *]*)
  let ineqs, implicits = proj ineqs (more_implicits @ !eqs_implicits)
      (keep_one_nonredund ~index:affine_empty (round_rows (more_ineqn @ ineqn))) in
  (*[* Format.printf "NumS.solve: done@\nineqs=@ %a@\n%!"
    pr_ineqs ineqs; *]*)
  
  (solved_eqs, ineqs, optis, suboptis), eqn0, ineqn0, WSet.elements (wset_of_list implicits),
  !quant_viol_cnj, optis1 @ more_ineqn

type num_solution = w_subst * ineqs * optis * suboptis

let solve_get_eqn ~use_quants ?(round_int=false) ?strict ?(charge=ignore)
    ?(eqs=VarMap.empty) ?(ineqs=VarMap.empty) ?(eqs'=VarMap.empty)
    ?(optis=[]) ?(suboptis=[]) ?(eqn=[]) ?(ineqn=[]) ?(cnj=[]) ?(cnj'=[])
    ~cmp_v ~cmp_w uni_v =
  (*[* Format.printf
    "NumS.main-solve: start@\ninit_st=@ %a@\neqn=%a@\nineqn=%a@\n\
     cnj=%a@\ncnj'=%a@\n%!"
    pr_state (eqs, ineqs, optis, suboptis) pr_eqn eqn pr_ineqn ineqn
    pr_formula cnj pr_w_formula cnj'; *]*)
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
      (*[* Format.printf "solve: implicits=%a@\n%!"
        pr_eqn implicits; *]*)
      all_implicit := implicits @ !all_implicit;
      all_eqn := eqn0 @ !all_eqn;
      all_ineqn := ineqn0 @ !all_ineqn;
      all_quant_viol_cnj := quant_viol_cnj @ !all_quant_viol_cnj;
      loop
        (solve_aux ~use_quants ~round_int ?strict ~charge ~eqs ~ineqs ~optis ~suboptis
           ~eqn:implicits
           ~eqs':VarMap.empty
           ~ineqn:[] ~cnj:[] ~cnj':[] ~cmp_v ~cmp_w uni_v)) in
  if eqn=[] && (VarMap.is_empty eqs || VarMap.is_empty eqs') &&
     ineqn=[] && optis=[] &&
     suboptis=[] && cnj=[] && cnj'=[]
  then (varmap_merge eqs eqs', ineqs, [], []), [], [], [], []
  else
    let (eqs,ineqs,optis,suboptis as res) =
      loop (solve_aux ~use_quants ~round_int ?strict ~charge ~eqs ~ineqs ~eqs' ~optis ~suboptis
              ~eqn ~ineqn ~cnj ~cnj' ~cmp_v ~cmp_w uni_v) in
    (*[* Format.printf "NumS.main-solve: done@\n%a@\n@\n%!"
      pr_state res; *]*)
    res, !all_eqn, !all_ineqn, !all_implicit, !all_quant_viol_cnj

let solve ?round_int ?strict ?charge
    ?eqs ?ineqs ?eqs' ?optis ?suboptis ?eqn ?ineqn ?cnj ?cnj'
    ~cmp_v ~cmp_w uni_v =
  let res, _, _, implicits, _ =
    solve_get_eqn ~use_quants:Ignore_viol ?round_int ?strict ?charge
      ?eqs ?ineqs ?eqs' ?optis ?suboptis ?eqn ?ineqn ?cnj ?cnj'
      ~cmp_v ~cmp_w uni_v in
  (*[* if implicits <> []
  then Format.printf "NumS.main-solve: implicits=@ %a@\n%!"
      pr_ineqn implicits; *]*)
  res

let fvs_w (vars, _, _) = vars_of_list (List.map fst vars)
let fvs_2w (w1, w2) = VarSet.union (fvs_w w1) (fvs_w w2)
let fvs_w_atom = function
  | Eq_w w
  | Leq_w w -> fvs_w w
  | Opti_w (w1, w2)
  | Subopti_w (w1, w2) -> VarSet.union (fvs_w w1) (fvs_w w2)
let fvs_w_formula = List.fold_left
    (fun acc a -> VarSet.union (fvs_w_atom a) acc) VarSet.empty

type t_br_state = (int ref * int) * (int * Terms.hvsubst) list *
                num_solution * num_solution
type t_validation = (VarSet.t * t_br_state) list
exception Result of w_subst * ineqs * optis * suboptis * t_validation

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
    let bounds = List.sort (fun (v, _) (u, _) -> cmp_v u v) (varmap_to_assoc ineqs) in
    List.fold_left (fun sb (v, (lower, upper)) ->
      if CombMap.is_empty lower || CombMap.is_empty upper then sb
      else
        let forms bounds = List.map (subst_w ~cmp_v sb) (affine_to_ineqn bounds) in
        let lows = wset_of_list (forms lower) in
        try VarMap.add v (List.find (fun w -> WSet.mem w lows) (forms upper)) sb
        with Not_found -> sb) VarMap.empty bounds) in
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

let choices ~cmp_v ~intro_cho_ineq optis suboptis =
  List.map List.concat (product (choice_arms ~cmp_v ~intro_cho_ineq optis suboptis))

(* The remaining extremum atoms are disjunctions. Keep all of them in the
   state returned to callers, but visit only as many linear cases as needed. *)
let rec exists_linear_case ?round_int ?charge ?(charge_branch=ignore) ~cmp_v ~cmp_w uni_v accepts eqs ineqs = function
  | [] -> accepts eqs ineqs
  | arms :: rest ->
    List.exists (fun arm ->
        charge_branch 1;
        let eqn, ineqn, _, _ = split_formula arm in
        try
          let eqs, ineqs, _, _ =
            solve ?round_int ?charge ~eqs ~ineqs ~eqn ~ineqn ~cmp_v ~cmp_w uni_v in
          exists_linear_case ?round_int ?charge ~charge_branch ~cmp_v ~cmp_w uni_v accepts eqs ineqs rest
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
    then VarMap.filter (fun v _ -> VarSet.mem v bvs) eqs
    else eqs in
  let ineqs' =
    if !abd_discard_param_only
    then VarMap.filter (fun v _ -> VarSet.mem v bvs) ineqs
    else ineqs in
  let c_eqn' =
    if !abd_discard_param_only
    then List.filter
        (function
          | (v, _)::_, _, _ -> VarSet.mem v bvs
          | _ -> false) c_eqn
    else c_eqn in
  let c_ineqn' =
    if !abd_discard_param_only
    then List.filter
        (function
          | (v, _)::_, _, _ -> VarSet.mem v bvs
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
    let handle_proj v k vars cst loc ineqn =
      let trans_affine = trans_affine ~charge ~cmp_v ineqs in
      let left, right =
        try VarMap.find v ineqs
        with Not_found -> affine_empty, affine_empty in
      let ineq_l, ineq_r, more_ineqn =
        (* Change sides wrt. to variable [v]. *)
        let ohs = mult (!/(-1) // k) (vars, cst, loc) in
        if k >/ !/0
        then (
          charge (CombMap.cardinal left);
          [], [ohs], affine_map ~is_lhs:true
            (fun lhs -> project v lhs ohs) left)
        else (
          charge (CombMap.cardinal right);
          [ohs], [], affine_map ~is_lhs:false
            (fun rhs -> project v ohs rhs) right) in
      let more_ineqn = affine_to_ineqn more_ineqn in
      (*[* Format.printf
        "NumS.impl-project: try v=%s@\nmore_ineqn=@ %a@\n%!"
        (var_str v) pr_ineqn more_ineqn; *]*)  
      let more_ineqn = List.filter
          (function
            | [], cst, _ when cst </ !/0 ->
              false
            | [], cst, loc ->
              (*[* Format.printf "NumS.implies_ineq: fail-- ineq.2=@ %a@\n%!"
                pr_w ([], cst, loc); *]*)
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
      (*[* Format.printf
        "NumS.impl-project: res v=%s@\nmore_ineqn=@ %a@\nineqs_v=@ %a@\n%!"
        (var_str v) pr_ineqn more_ineqn
        pr_ineqs (VarMap.singleton v more_ineqs); *]*)  
      let ineqs = VarMap.add v more_ineqs ineqs in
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
  let res = Hashtbl.create (VarMap.cardinal ineqs) in
  VarMap.iter (fun v v_ineqs -> Hashtbl.add res v v_ineqs) ineqs;
  List.iter
    (fun (vars, cst, lc) ->
       List.iter
         (fun ((v, coef), vars1) ->
            let c = mult (!/(-1) // coef) (vars1, cst, lc) in
            let lhs, rhs =
              try Hashtbl.find res v
              with Not_found -> affine_empty, affine_empty in
            if coef </ !/0 then
              Hashtbl.replace res v (affine_add ~is_lhs:true c lhs, rhs)
            else
              Hashtbl.replace res v (lhs, affine_add ~is_lhs:false c rhs))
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
  let eqn = List.map (norm_w ~cmp_v) eqn in
  let rev_sb, _, _, _ =
    (* Do not use quantifiers. *)
    solve ~eqn ~cmp_v ~cmp_w uni_v in
  VarMap.filter (fun v (vars, _, _) ->
      uni_v v && not (VarSet.mem v bvs) &&
      not (List.exists (fun (v', _) ->
          uni_v v' && not (VarSet.mem v' bvs)) vars)) rev_sb

let revert_cst cmp_v uni_v eqn =
  let c_eqn, eqn = partition_map
      (function
        | [v, coef], cst, lc -> Left (cst // coef, (v, lc))
        | eq -> Right eq)
      eqn in
  let c_eqn =
    collect ~cmp_k:Num.compare_num c_eqn in
  let leq (v1, _) (v2, _) = not (cmp_v v1 v2 = Left_of) || uni_v v1 in
  let c_eqn =
    concat_map
      (fun (cst, vars) ->
         let ov, olc = maximum ~leq vars in
         let o = [ov, !/1] in
         map_some
           (fun (cv, lc) ->
              if cv=ov then None else Some ((cv, !/(-1))::o, !/0, lc))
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
let retry_fuel = ref None
exception Retry_exhausted
exception Candidates_exhausted

let spend_retry_fuel () =
  match !retry_fuel with
  | None -> ()
  | Some fuel when fuel <= 0 -> raise Retry_exhausted
  | Some fuel -> retry_fuel := Some (fuel - 1)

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
    | [v, _; v2, _] -> v, upward_of v2 v &&
                          (not !only_off_by_1 || cst =/ !/1)
    | (v, _)::_ -> v, false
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
        | (v, _)::tl ->
          if List.for_all (fun (v2, _) -> qcmp_v v v2 = Same_params) tl
          then !reward_locality
          else
            let v_orig =
              try Hashtbl.find orig_ren v with Not_found -> v in
            (if List.exists
                (fun (v2, _) ->
                   upward_of v2 v && List.exists
                     (fun (v3, _) -> upward_of v3 v2) tl) tl
             then ~- !multi_levels_penalty
             else 0) +
              (if List.exists
                  (* Here we use the "original" of v *)
                  (fun (v2, _) ->
                     (*[*
                       let b1 = try b_of_v v_orig
                       with Not_found -> v_orig in
                       let b2 = try b_of_v v2 with Not_found -> v2 in
                       Format.printf
                       "w_val_cmp: v=%s o=%s p=%s -- v2=%s p2=%s is upw=%b \
                        cmp(v2,v)=%s@\n%!"
                       (var_str v) (var_str v_orig) (var_str b1)
                       (var_str v2) (var_str b2)
                       (upward_of v2 v_orig)
                       (var_scope_str (qcmp_v v2 v_orig)); *]*)
                     not (upward_of v2 v_orig) &&
                     qcmp_v v2 v_orig <> Same_params) tl
               then ~- !escaping_var_penalty
               else 0) +
              !locality_vars_penalty *
                List.fold_left
                  (fun acc (v2, _) ->
                     if qcmp_v v v2 <> Same_params then acc - 1
                     else acc)
                  1 tl +
              !upper_bound_outer_penalty *
                List.fold_left
                  (fun acc (v2, k2) ->
                     if upward_of v2 v_orig && k2 >/ !/0 then acc - 1
                     else acc)
                  0 tl +
              !nonparam_vars_penalty *
                List.fold_left
                  (fun acc (v2, _) ->
                     if VarSet.mem v2 nonparam_vars then acc - 1
                     else acc)
                  (* We exclude the head variable from contributing. *)
                  0 tl in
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
        (fun acc (v, k) ->
           try
             let lhs, rhs = Hashtbl.find bh_ineqs v in
             if VarSet.mem v bvs &&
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
                 | (v, _)::(v2, _)::[] -> upward_of v2 v
                 | _ -> false in
               if nonlocal_pair then !special_source_bonus else 0
             else 0 in
           let implied_ineqn_correction =
             !implied_ineqn_compensation *
               (List.length score_ineqn - 1) in
           let uplevel_score =
             if !prefer_bound_to_outer && skip_uplevel
             then match vars with
               | [v, _; _] ->
                 (*[* Format.printf "uplevel: down_v=%s v=%s up=%b@\n%!"
                   (var_str down_v) (var_str v) (upward_of v down_v); *]*)
                 if upward_of v down_v then ~- !uplevel_penalty else 0
               | [] -> ~- !uplevel_penalty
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
               List.exists (fun (v, _) -> VarSet.mem v prem_vars) vars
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

let rename_w sb (vars, cst, lc) =
  List.map
    (fun (v, k as sv) ->
       try VarMap.find v sb, k
       with Not_found -> sv)
    vars,
  cst, lc

let rename_w_atom sb = function
  | Eq_w w -> Eq_w (rename_w sb w)
  | Leq_w w -> Leq_w (rename_w sb w)
  | Opti_w (w1, w2) -> Opti_w (rename_w sb w1, rename_w sb w2)
  | Subopti_w (w1, w2) -> Subopti_w (rename_w sb w1, rename_w sb w2)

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

let subst_chi chi_sb pos_chi =
  List.fold_left
    (fun (acc_eqn, acc_ineqn, acc_optis, acc_suboptis)
      (i, renaming) ->
      let (eqn, ineqn, optis, suboptis) =
        try List.assoc i chi_sb
        with Not_found -> [], [], [], [] in
      let eqn = List.map (rename_w renaming) eqn
      and ineqn = List.map (rename_w renaming) ineqn
      and optis = List.map
          (fun (w1, w2) -> rename_w renaming w1, rename_w renaming w2)
          optis
      and suboptis = List.map
          (fun (w1, w2) -> rename_w renaming w1, rename_w renaming w2)
          suboptis in
      eqn @ acc_eqn, ineqn @ acc_ineqn,
      optis @ acc_optis, suboptis @ acc_suboptis)
    ([], [], [], []) pos_chi

let subst_chi_incr ~cmp_v ~bvs ~xbvs pos_chi a =
  let leq x y =
    (* let c = cmp_v x y in
       if c = Same_quant then VarSet.mem x bvs else c <> Right_of *)
    cmp_v x y >= 0 in
  let v = maximum ~leq (VarSet.elements (fvs_w_atom a)) in
  (*[* Format.printf
    "subst_chi: v=%s pos_chi=%a@ xbvs=@ %a@\n%!" (var_str v)
    pr_ints (ints_of_list (List.map fst pos_chi))
    (pr_sep_list
       "| " (fun ppf (i, vs) -> Format.fprintf ppf "%d->%a" i pr_vars vs))
    xbvs; *]*)
  List.fold_left
    (fun acc (i, renaming) ->
       if List.exists (fun (j, xvs) -> i=j && VarSet.mem v xvs) xbvs
       then rename_w_atom renaming a::acc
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
   encountered a numeric opportunity replays its search with affine fits. *)
type affine_search = Ordinary | Observe of bool ref | Recover
let affine_search = ref Ordinary
let joint_search = ref Ordinary
let guard_choice = ref Ordinary

let use_fit mode = match !mode with
  | Ordinary -> false
  | Observe seen -> seen := true; false
  | Recover -> true

let use_affine_fit () = use_fit affine_search

let run_in_mode setting mode search =
  let previous = !setting in
  setting := mode;
  try let result = search () in setting := previous; result
  with exn -> setting := previous; raise exn

let with_retry strategy setting search =
  match !setting with
  | Recover | Observe _ -> search ()
  | Ordinary ->
    let seen = ref false in
    try run_in_mode setting (Observe seen) search with
    | (Terms.NoAnswer _ | Terms.Contradiction _) as original
      when !seen && Strategy.on strategy ->
      let keep_failure = keep_abd_failure original in
      (try run_in_mode setting Recover search with
       | Terms.NoAnswer _ | Terms.Contradiction _ -> keep_failure ()
       | Failure msg when msg = "int_of_big_int" -> keep_failure ())

let with_affine_retry search = with_retry Strategy.affine_retry affine_search search

let observe_guard_choices search =
  let seen = ref false in
  let result = run_in_mode guard_choice (Observe seen) search in
  result, !seen

let with_combined_guards search = run_in_mode guard_choice Recover search

(* Affine recovery can run on a tentative call policy. Joint recovery runs
   outside those policies so an existing successful declaration finishes first. *)
let with_joint_retry search =
  with_retry Strategy.joint_retry joint_search (fun () -> match !joint_search with
      | Recover -> run_in_mode affine_search Recover search
      | Ordinary | Observe _ -> search ())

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
      VarMap.fold (fun v binding acc ->
          spend_first ();
          try match binding, VarMap.find v sample with
            | ([], x, loc), ([], x', _) when x <>/ x' ->
              let k = y // (x -/ x') in
              WSet.add ([v, k], minus_num (k */ x), loc) acc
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
    | (v1,_)::_, (v2,_)::_ -> order v1 v2

(* Lower a fresh margin below the left side of the required inequality.
   Eliminating private coordinates first gives public upper bounds on the
   margin, hence also on the goal (the margin can equal the goal). *)
let projected_goal_bounds ~cmp_v ~hidden ~eqn ~ineqn ((_,_,loc) as goal) =
  let margin = Terms.fresh_num_var () in
  let rank v = if v = margin then 1 else if hidden v then 0 else 2 in
  let order x y =
    let k = compare (rank x) (rank y) in if k = 0 then cmp_v x y else k in
  let reorder = List.map (norm_w ~cmp_v:order) in
  let below = diff ~cmp_v ([margin,!/1],!/0,loc) goal in
  let _,bounds,_,_ =
    solve ~charge:(search_row_charge "abd_simple.solve")
      ~eqn:(reorder eqn) ~ineqn:(reorder (below::ineqn))
      ~cmp_v:order ~cmp_w:(order_rows order) (fun _ -> false) in
  try let _, upper = VarMap.find margin bounds in
    List.map (norm_w ~cmp_v) (affine_to_ineqn upper)
  with Not_found -> []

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
let abd_simple ~round_int ~samples ~qcmp_v ~cmp_w
    ~orig_ren ~b_of_v ~upward_of cmp_v uni_v
    ~bvs ~xbvs ~nonparam_vars ~discard ~validation ~validate
    ~neg_validate:_
    skip (eqs_i, ineqs_i, optis_i, suboptis_i)
    (prem_suboptis, (d_eqn, d_ineqn), (c_eqn, c_ineqn, c_optis, c_suboptis)) =
  let skip = ref skip in
  let counter = ref 0 in
  let limit = !abd_candidates_count in
  let candidates = ref 0 in
  (* A first search also spends budget before scoring or pruning candidates.
     A retry shares its existing pool with other calls to simple abduction. *)
  let spend_first, spend_candidate =
    match !retry_fuel with
    | Some _ -> ignore, spend_retry_fuel
    | None ->
      let spend () =
        if !candidates >= limit then raise Candidates_exhausted;
        incr candidates in
      spend, spend in
  let charge_guard spend = match !active_guard_budget with
    | None -> spend
    | Some budget -> fun () -> spend (); budget.spend_work 1 in
  let spend_first = charge_guard spend_first
  and spend_candidate = charge_guard spend_candidate in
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
        ~charge:(search_row_charge "abd_simple.solve") ~eqs:eqs_i ~eqs':VarMap.empty
        ~ineqs:ineqs_i ~eqn:d_eqn' ~ineqn:d_ineqn'
        ~optis:[] ~suboptis:[] ~cnj:[] ~cmp_v ~cmp_w uni_v in
    (*[* Format.printf
      "NumS.abd_simple:@ d_ineqn'=@ %a@\nd_ineqs0=@ %a@\nd_implicits=@ %a@\n%!"
      pr_ineqn d_ineqn' pr_ineqs d_ineqs0 pr_eqn d_implicits;
    *]*)
    let d_ineqs = complete_ineqs ~cmp_v d_ineqs0 in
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
      if !revert_csts then revert_cst qcmp_v uni_v c_eqn0 else c_eqn0 in
    (*[* Format.printf
      "NumS.abd_simple: reverted c_eqn0=@ %a@\n%!"
      pr_eqn c_eqn0; *]*)
    (* 4 *)
    let rec loop validation eq_trs
        eqs_acc0 ineqs_acc0 optis_acc suboptis_acc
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
                       validation)) in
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
          ineqs_acc0 optis_acc suboptis_acc c0eqn c0ineqn
          c0optis c0suboptis)
      else
        (* 7 *)
        (*[* Format.printf
          "NumS.abd_simple: [%d] STEP 7. a=@ %a@\nc0remain=%a@\n%!"
          ddepth pr_w_atom a pr_eqn c0eqn;
      *]*)
      let passes = ref false in
      let bh_ineqs = complete_ineqs ~cmp_v b_ineqs in
      (* FIXME: do opti or subopti atoms make it to here? *)
      let try_trans validation
          (((eqs_acc, ineqs_acc, optis_acc, suboptis_acc),
            new_eqn, new_ineqn, _, _), optin, suboptin) =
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
            ((* VarSet.union *) (vars_of_map fvs_w new_ineqn)
            (* (VarSet.union (vars_of_map fvs_2w optin) *)
            (*    (vars_of_map fvs_2w suboptin)) *)) in
        let new_vs = VarSet.inter bvs all_new_vs in
        (*[* Format.printf
          "NumS.abd_simple: [%d] approaching 7. new_vs=@ %a\
           @ crosses=%b@\n%!"
          ddepth pr_vars new_vs (crosses_xparams ~cmp_v:qcmp_v ~bvs new_vs);
        *]*)
        (* 7b *)
        if crosses_xparams ~cmp_v:qcmp_v ~bvs new_vs then raise Omit_trans;
        if not !verif_incremental then
          ignore (validate all_new_vs
                    (eqs_acc, ineqs_acc, optis_acc, suboptis_acc));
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
        (* (try                         *)
        loop validation eq_trs eqs_acc ineqs_acc optis_acc suboptis_acc
          c0eqn c0ineqn c0optis c0suboptis in
      let try_trans_a a' =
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
          try_trans validation (acc, optin, suboptin)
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
          try_trans validation (acc', [], [])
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
         (match cands with
          | [_,_,left; _,_,right] when List.exists (fun (v,_) -> hidden v) vars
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
            relation first so the witness can still vary with the key. *)
         let key_v v = uni_v v || VarSet.mem v bvs in
         let shares_witness pair =
           let vs = fvs_2w (subst_2w ~cmp_v eqs_acc0 pair) in
           List.exists (fun (v, _) -> not (key_v v) && VarSet.mem v vs) vars in
         let cands =
           match cands with
           | _ :: _ :: _
             when List.exists (fun (v, _) -> key_v v) vars &&
                  List.exists (fun (v, _) -> not (key_v v)) vars &&
                  (List.exists shares_witness c0optis || List.exists shares_witness c0suboptis) ->
             let source, derived = List.partition (fun (source, _, _) -> source) cands in
             source @ derived
           | _ -> cands in
         List.iter (fun (_, acc, row) -> try_trans_ineq (acc, row)) cands;
         if List.exists (fun (v,_) -> hidden v) vars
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
         try_trans_a a0;
         (* [try_trans_a a0] already tried the identity transform. *)
         laziter
           (fun tr ->
              if not (zero_p tr) then
              (*[* Format.printf
                "NumS.abd_simple: [%d] 7. performing tr=@ %a@ \
                 on a0=@ %a@ ...@\n%!"
                ddepth pr_w tr pr_w_atom a0;
              *]*)
              try_trans_a (trans_w_atom ~cmp_v tr a0)) eq_trs);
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
      (* Without a variable-bearing premise equation, [add_tr] leaves
         [eq_trs] unchanged across rotations. *)
      let has_eq_tr = List.exists (fun (vs, _, _) -> vs <> []) d_eqn' in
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
        let eq_trs = List.fold_left add_eq_tr eq_trs d_eqn' in
        try
          loop validation eq_trs eqs_i ineqs_i optis_i suboptis_i
            c_eqn0 c_ineqn0 c_optis0 c_suboptis0
        with Terms.Contradiction _ (*[* as e *]*) ->
          (*[* Format.printf
            "NumS.abd_simple: trying more rotations because:@\n%a@\n%!"
            Terms.pr_exception e;
          *]*)
          ()
      done;
      if !abd_rotations > 0 && !abd_prune_at > 1 && c_eqn0 <> [] &&
         not (VarMap.is_empty d_eqs0) && use_affine_fit () then (
        let try_fits fit =
          let fitted = fit ~spend_first ~cmp_v samples d_eqs0 c_eqn0 in
          if not (WSet.is_empty fitted) then
            try loop validation (laz_of_list (WSet.elements fitted)) eqs_i ineqs_i optis_i suboptis_i
                c_eqn0 c_ineqn0 c_optis0 c_suboptis0
            with Terms.Contradiction _ -> () in
        try_fits sample_rotations;
        if use_fit joint_search then try_fits joint_sample_rotations);
      None
    with Result (ans_eqs, ans_ineqs, ans_optis, ans_suboptis, validation) ->
      (*[* Format.printf "NumS.abd_simple: result:\
                           @\neqs=@ %a@\nineqs=@ %a@\n%!"
        pr_w_subst ans_eqs pr_ineqs ans_ineqs; *]*)
      (*[* Format.printf
        "NumS.abd_simple: result-validation-prems:@\n%a@\n%!"
        (pr_line_list "| "
           (fun ppf (_, (_, _, s, _)) -> pr_state ppf s)) validation; *]*)
      Some ((ans_eqs, ans_ineqs, ans_optis, ans_suboptis), validation)
  with (* failed premise/\conclusion *)
  | Terms.Contradiction _ -> None
  | Candidates_exhausted ->
    abd_candidates_flag := true;
    Trace.num_limit "abd_simple.candidates" !candidates limit;
    None
  | Timeout ->
    abd_timeout_flag := true;
    (*[* Format.printf
      "NumS.abd_simple: TIMEOUT@\neqs_i=@ %a@\nineqs_i=@ \
       %a@\noptis_i=@ %a@\nsuboptis_i=@ %a@\nd_eqn=@ %a@ d_ineqn=@ %a@\nc_eqn=@ %a@\nc_ineqn=@ %a@\n%!"
      pr_w_subst eqs_i pr_ineqs ineqs_i pr_optis optis_i
      pr_suboptis suboptis_i pr_eqn d_eqn pr_ineqn d_ineqn
      pr_eqn c_eqn pr_ineqn c_ineqn;
    *]*)
    None

let make_cmp q v1 v2 =
  (* Order: variables more to the right in the quantifier should be more
     to the left in the sum. *)
  match q.cmp_v v1 v2 with
  | Left_of -> 1
  | Right_of -> -1
  | Same_params -> compare v2 v1
  | Same_quant -> compare v2 v1


module NumAbd = struct
  type accu = w_subst * ineqs * optis * suboptis
  type args = {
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
    samples : w_subst list}
  type answer = accu
  type br_state = t_br_state
  type validation = t_validation
  type discarded = w list * w list * optis * suboptis
  (** Unsplit premise disjunctions, linear premise case, conclusion. *)
  type branch =
      suboptis * (w list * w list) * (w list * w list * optis * suboptis)

  let abd_fail_timeout = abd_fail_timeout_count
  let abd_fail_flag = abd_fail_flag

  let abd_simple
      {round_int; samples; qcmp_v; cmp_w; cmp_v; uni_v; bvs; xbvs; nonparam_vars;
       b_of_v; orig_ren; upward_of}
      ~discard ~validation ~validate ~neg_validate acc br =
    abd_simple ~round_int ~samples ~qcmp_v ~cmp_w cmp_v ~orig_ren ~b_of_v ~upward_of
      uni_v ~bvs ~xbvs ~nonparam_vars
      ~discard ~validation ~validate ~neg_validate 0 acc br

  let extract_ans ans = ans

  (* FIXME *)
  let discard_ans (eqs, ineqs, optis, suboptis) =
    unsubst eqs, unsolve ineqs, optis, suboptis

  let concl_of_br ((_, _, concl) : branch) =
    num_to_formula (cnj_to_num_formula concl)

  let is_taut (eqs, ineqs, optis, suboptis) =
    VarMap.is_empty eqs && VarMap.is_empty ineqs && optis=[] && suboptis=[]

  let pr_branch pp (_, (d_eqn, d_ineqn),
                    (c_eqn, c_ineqn, c_optis, c_suboptis)) =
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

let fvs_br_concl (_, _, _, _,
            (c_eqn, c_ineqn, c_optis, c_suboptis)) =
  VarSet.union
    (vars_of_map (vars_of_map fvs_w) [c_eqn; c_ineqn])
    (vars_of_map (vars_of_map fvs_2w) [c_optis; c_suboptis])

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
  let checked remaining bounds pairs =
    let candidate, new_eqn, new_ineqn, _, _ =
      solve_scoped ~use_quants:(Fail_viol bvs)
        ~charge:(search_row_charge "abd_branches.recover_caller") ~eqs ~ineqs ~optis
        ~suboptis:(pairs @ remaining) ~ineqn:bounds ~cmp_v ~cmp_w q.uni_v in
    let added = VarSet.union (vars_of_map fvs_w (new_eqn @ new_ineqn @ bounds))
        (vars_of_map fvs_2w pairs) in
    if crosses_xparams ~cmp_v:q.cmp_v ~bvs (VarSet.inter added bvs)
       || not (proves_all candidate) then None
    else (validate added candidate; Some candidate) in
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
        let change w = diff ~cmp_v (subst_w ~cmp_v sb (rename_w rn w))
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
let rec abd_branches ?(discard_dead=true) ~round_int ~kept_dead ~split fixed_for q ~bvs ~xbvs
    ?(orig_ren=empty_renaming) ?(b_of_v=empty_b_of_v) ~upward_of
    ~nonparam_vars ~discard ?(iter_no=2) ?caller_checks brs =
  let brs0 = brs and discard0 = discard in
  let want_split = !split in
  split := false;
  let calls = lazy (map_some (fun (_, uses, prem, _) ->
      if uses = [] then None else Some (uses, prem)) brs) in
  abd_timeout_flag := false;
  abd_candidates_flag := false;
  let cmp_v = make_cmp q in
  let cmp_w (vars1,cst1,_) (vars2,cst2,_) =
    match vars1, vars2 with
    | [], [] -> 0
    | _, [] -> -1
    | [], _ -> 1
    | (v1,_)::_, (v2,_)::_ -> cmp_v v1 v2 in
  (*[* Format.printf "NumS.abd: iter_no=%d@ bvs=%s@\n%!"
    iter_no
    (String.concat "," (List.map var_str (VarSet.elements bvs))); *]*)
  (*[* Format.printf "NumS.abd: brs=@\n| %a@\n%!"
    (pr_line_list "| " pr_br4) brs;
   *]*)
  let brs = List.map
      (fun (nonrecursive_branch, chi_pos, prem, concl) ->
         (*[* Format.printf "NumS.abd: splitting premise=@\n%a@\n%!"
           pr_formula prem; *]*)
         let d_eqn, d_ineqn, d_optis, d_suboptis =
           split_flatten ~cmp_v prem in
         let fixed = fixed_for prem in
         let d_eqn = if VarMap.is_empty fixed then d_eqn else
             let used = fvs_formula prem in
             unsubst (VarMap.filter (fun v _ -> VarSet.mem v used) fixed) @ d_eqn in
         (* We normalize to reduce the number of opti and subopti
            disjunctions. Also recovers implicit equalities
            due to optis. *)
         try
           let (d_eqs,d_ineqs,d_optis,d_suboptis), _, _, d_opti_eqn, _,
               d_extremum_bounds =
             solve_aux ~charge:(search_row_charge "abd_branches.prepare")
               ~cmp_v ~cmp_w q.uni_v ~use_quants:Ignore_viol
               ~eqs:VarMap.empty ~ineqs:VarMap.empty
               ~eqs':VarMap.empty ~cnj:[] ~cnj':[]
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
                    Some (nonrecursive_branch, chi_pos, d_suboptis,
                          d_eqs, d_ineqs, (eqn, ineqn), concl)
                  with Terms.Contradiction _ as e ->
                    if !nodeadcode && !contr_exc=None
                    then contr_exc := Some e;
                    None)
               (choices ~cmp_v ~intro_cho_ineq:true d_optis d_suboptis) in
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
             (fun ((nonrecursive_branch, chi_pos, prem_suboptis,
                    d_eqs, d_ineqs, (d_eqn, d_ineqn),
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
                   Some ((nonrecursive_branch, chi_pos, prem_suboptis, (d_eqn, d_ineqn),
                          (c_eqn, c_ineqn, c_optis, c_suboptis)), sample)
                 with Terms.Contradiction _ as e ->
                   discarded := (nonrecursive_branch, chi_pos, d_eqs, d_ineqs,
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
           List.map (fun (br, sample) ->
               br, (fvs_br_concl br, brs_r, brs_n, br), sample) res)
      brs in
  let brs, validate_brs, samples = split3 brs in
  let samples = map_some (fun entry -> entry) samples in
  (*[* Format.printf "NumS.abd: brs processing past merging@\n%!"; *]*)
  let validate added_vs (eqs, ineqs, optis, suboptis) =
    let chi_sb = local_split ~cmp_v:q.cmp_v ~bvs ~xbvs
        (unsubst eqs) (unsolve ineqs) optis suboptis in
    (*[* Format.printf
      "NumS.abd-validate:@ eqs=%a@ ineqs=%a@ optis=%a@ suboptis=%a@ \
       @\n%!"
      pr_w_subst eqs pr_ineqs ineqs pr_optis optis pr_suboptis suboptis; *]*)
    (* TODO: introduce use-site substitutions *)
    try
      List.iter
        (fun (br_vs, brs_r, (_ (*[* as brs_n *]*)),
              (_, chi_pos, _, (d_eqn, d_ineqn),
               (c_eqn, c_ineqn, c_optis, c_suboptis))) ->
          if !verif_all_brs || chi_pos <> [] ||
             VarSet.exists (fun v -> VarSet.mem v br_vs) added_vs
          then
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
                (*[* Format.printf
                  "v_eqs=%a@\nv_ineqs=%a@\nv_optis=%a@\nv_suboptis=%a@\n%!"
                  pr_w_subst eqs pr_ineqs ineqs pr_optis optis
                  pr_suboptis suboptis; *]*)
              let u_eqn, u_ineqn, u_optis, u_suboptis as u =
                subst_chi chi_sb chi_pos in
              (*[* Format.printf
                "brc_eqn=%a@\nbrc_ineqn=%a@\nbrc_optis=%a@\n\
                 brc_suboptis=%a@\n%!"
                pr_eqn (u_eqn @ c_eqn) pr_ineqn (u_ineqn @ c_ineqn)
                pr_optis (u_optis @ c_optis)
                pr_suboptis (suboptis @ u_suboptis @ c_suboptis); *]*)
              if !verif_all_brs ||
                 VarSet.exists (fun v -> VarSet.mem v br_vs) added_vs ||
                 VarSet.exists (fun v -> VarSet.mem v br_vs)
                   (fvs_sep_w_formula u)
              then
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
            | Left e ->
              if !nodeadcode then (
                decr brs_r;
                if !brs_r <= 0 then (deadcode_flag := true; raise e)))
        validate_brs;
      (*[* Format.printf "NumS.abd-validate: passed@\n%!"; *]*)
      List.iter (fun (_, brs_r, brs_n, _) -> brs_r := brs_n) validate_brs
    with e ->
      List.iter (fun (_, brs_r, brs_n, _) -> brs_r := brs_n) validate_brs;
      raise e in
  (* Under the answer, a discarded case is dead (its premise is
     contradictory) or its conclusion follows from its premise. The premise
     keeps the bounds its normalization found. [deferred] holds the
     equations returned beside the answer. On the first iteration
     recursive branches wait for the invariants, and so do their discarded
     cases. *)
  let check_discarded ~deferred (eqs, ineqs, optis, suboptis) =
    let chi_sb = local_split ~cmp_v:q.cmp_v ~bvs ~xbvs
        (unsubst eqs) (unsolve ineqs) optis suboptis in
    List.iter
      (fun (nonrecursive_branch, chi_pos, d_eqs, d_ineqs, (d_eqn, d_ineqn),
            (c_eqn, c_ineqn, c_optis, c_suboptis)) ->
         if iter_no > 1 || !early_num_abduction || nonrecursive_branch then
           match solve ~charge:(search_row_charge "abd_branches.check_discarded")
                   ~eqs ~ineqs ~optis ~suboptis
                   ~eqn:(deferred @ unsubst d_eqs @ d_eqn)
                   ~ineqn:(unsolve d_ineqs @ d_ineqn)
                   ~cmp_v ~cmp_w q.uni_v with
           | exception Terms.Contradiction _ -> ()
           | eqs, ineqs, optis, suboptis ->
             let u_eqn, u_ineqn, u_optis, u_suboptis =
               subst_chi chi_sb chi_pos in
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
      (fun (br_vs, brs_r, brs_n,
            (_, chi_pos, _,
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
  let brs, unproc_brs =
    if iter_no > 1 || !early_num_abduction
    then brs, []
    else List.partition
        (fun (nonrecursive_branch, _, _, _, _) -> nonrecursive_branch) brs in
  let brs = List.map
      (fun (_, chi_pos, prem_suboptis, prem, concl) -> prem_suboptis, prem, concl)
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
  let brs =
    if not want_split then brs else
    let split_brs = concat_map (fun ((pairs, (prem_eqs, prem_ineqs),
                                      (eqs, ineqs, optis, suboptis)) as branch) ->
        if eqs = [] || (optis = [] && suboptis = []) then [branch]
        else [pairs, (prem_eqs, prem_ineqs), (eqs, [], [], []);
              pairs, (eqs @ prem_eqs, prem_ineqs), ([], ineqs, optis, suboptis)])
        brs in
    split := List.length split_brs > List.length brs;
    split_brs in
  (*[* Format.printf "NumS.abd: split-brs=@\n| %a@\n%!"
    (pr_line_list "| " pr_sep_br) brs;
   *]*)
  (*[* Format.printf "NumS.abd: unproc_brs=@\n| %a@\n%!"
    (pr_line_list "| " pr_sep_br)
    (List.map
       (fun (_, _, prem_suboptis, prem, concl) -> prem_suboptis, prem, concl)
       unproc_brs);
   *]*)
  let discard =
    List.map (split_flatten ~cmp_v) discard in
  let elim_uni =
    (* FIXME: rethink *)
    concat_map
      (fun (_,_,_,_,(concl_eqs, _, _, _)) ->
         List.filter
           (function
             | Eq (Lin (_,_,v), Lin (_,_,w), lc)
               when q.uni_v v && q.uni_v w -> false
             | Eq (Lin (_,_,b), t, lc)
               when q.uni_v b &&
                    Terms.var_not_left_of q b (Terms.num t) -> true
             | Eq (t, Lin (_,_,b), lc)
               when q.uni_v b &&
                    Terms.var_not_left_of q b (Terms.num t) -> true
             | _ -> false)
           (List.map (expand_atom true) concl_eqs))
      unproc_brs in
  let ans = JCA.abd
      {round_int; samples; cmp_v; cmp_w; NumAbd.qcmp_v = q.cmp_v; orig_ren; b_of_v;
       upward_of; uni_v = q.uni_v; bvs; xbvs; nonparam_vars}
      ~discard validation ~validate ~neg_validate
      (VarMap.empty, VarMap.empty, [], []) brs in
  let ans = match caller_checks, ans with
    | Some checks, (_, _, _, _::_) when Strategy.on Strategy.recover_caller ->
        recover_caller_bound q ~cmp_v ~cmp_w ~bvs ~upward_of ~validate ~calls checks ans
    | _ -> ans in
  let deferred, _, _, _ = split_flatten ~cmp_v elim_uni in
  match check_discarded ~deferred ans with
  | () -> [], elim_uni @ ans_to_num_formula ans
  | exception (Terms.Contradiction _ as e)
    when discard_dead && Strategy.on Strategy.keep_discarded_retry ->
    (* Another answer may make the discarded cases dead: under default flags,
       shared split cases can discard each other on pass 1 and the retry kills
       them while a sibling split arm stays live. Search again with them kept,
       within the candidate budget of a retry, and report this failure if that
       search fails too. *)
    let timed_out = !abd_timeout_flag and exhausted = !abd_candidates_flag
    and failed = !abd_fail_flag in
    let outer = !retry_fuel in
    if outer = None then retry_fuel := Some !abd_timeout_count;
    try
      Fun.protect ~finally:(fun () -> retry_fuel := outer) (fun () ->
          let inner_split = ref want_split in
          let ans = abd_branches ~discard_dead:false ~round_int ~kept_dead ~split:inner_split fixed_for
            q ~bvs ~xbvs ~orig_ren ~b_of_v ~upward_of ~nonparam_vars
            ~discard:discard0 ~iter_no ?caller_checks brs0 in
          split := !inner_split;
          kept_dead := true;
          ans)
    with Terms.Contradiction _ | Terms.Suspect _ | Terms.NoAnswer _
       | Retry_exhausted | Projection_limit ->
      abd_timeout_flag := timed_out;
      abd_candidates_flag := exhausted;
      abd_fail_flag := failed;
      raise e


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
    | ([], cst, _)::ineqn (* when cst <=/ !/0 *) -> proj ineqs ineqn
    | ((v,k)::vars, cst, loc)::ineqn ->
      let left, right =
        try VarMap.find v ineqs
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
        | [], cst, _ (* when cst <=/ !/0 *) -> false
        | _ -> true)
        more_ineqn in
      (*[* Format.printf
        "NumS.project: v=%s@\nmore_ineqn=@ %a@\n%!"
        (var_str v) pr_ineqn more_ineqn; *]*)  
      let ineqn =
        merge cmp_w (List.sort cmp_w more_ineqn) ineqn in
      let ineqs =
        VarMap.add v
          (add_to_affine ~is_lhs:true ineq_l left,
           add_to_affine ~is_lhs:false ineq_r right) ineqs in
      proj ineqs ineqn in
  proj ineqs ineqn

exception Not_satisfiable

let strict_sat ~cmp_v ~cmp_w (ineqs : ineqs) ~strict:ineq ineqn =
  (*[* Format.printf
    "NumS.strict-sat: test strict=%a@\nineqs=@ %a@\nineqn=@ %a@\n%!"
     pr_ineq ineq pr_ineqs ineqs pr_ineqn ineqn; *]*)  
  let rec proj strict ineqs ineqn =
    match ineqn with
    | [] -> ineqs
    | ([], cst, _)::ineqn when strict && cst </ !/0 ->
      proj true ineqs ineqn
    | ([], cst, _)::ineqn when not strict && cst <=/ !/0 ->
      proj false ineqs ineqn
    | ([], cst, loc)::_ ->
      raise Not_satisfiable
    | ((v,k)::vars, cst, loc)::ineqn ->
      let left, right =
        try VarMap.find v ineqs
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
      (*[* Format.printf
        "NumS.strict-sat-proj: v=%s k=%s@ ohs=%a@\nleft=@ \
         %a@\nright=@ %a@\nmore_ineqn=@ %a@\nrem_ineqn=@ %a@\n%!"
        (var_str v) (string_of_num k) pr_w ohs pr_eqn
        (affine_to_ineqn left) pr_eqn (affine_to_ineqn right)
        pr_ineqn more_ineqn pr_ineqn ineqn; *]*)  
      let more_ineqn = List.filter
        (function
          | ([], cst, _) when strict && cst </ !/0 ->
            false
          | ([], cst, _) when not strict && cst <=/ !/0 ->
            false
          | [], cst, loc -> raise Not_satisfiable
          | w -> true)
        more_ineqn in
      let ineqn =
        merge cmp_w (List.sort cmp_w more_ineqn) ineqn in
      let ineqs =
        VarMap.add v
          (add_to_affine ~is_lhs:true ineq_l left,
           add_to_affine ~is_lhs:false ineq_r right)
          ineqs in
      proj strict ineqs ineqn in
  let res =
    try
      ignore (proj true (proj false ineqs ineqn) [ineq]);
      true
    with Not_satisfiable -> false in
  (*[* Format.printf
    "NumS.strict-sat: result %b@\n%!" res; *]*)
  res

let sorted_strict_sat ~cmp_v ~cmp_w ineqs ~strict:((vars,_,_) as row) ineqn =
  (* The rational search can still use bounds that integer pruning would
     discard. Only the explicit weakening heuristic takes a unit step. *)
  let row =
    if !strong_int_pruning && List.for_all (fun (v,_) -> var_sort v = Int_sort) vars then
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
  let opti_subopti = choices ~cmp_v ~intro_cho_ineq:false optis suboptis in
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

let ineqn_of_eqineq_w = concat_map
    (function
      | Leq_w w -> [w]
      | Eq_w w -> [w; mult !/(-1) w]
      | _ -> [])

(* Checks redundancy of optis with respect to past and remaining
   optis. Returns implicit equations and remaining optis. *)
let keep_nonredund_opti ~cmp_v ~cmp_w ineqs optis suboptis =
  (*[* Format.printf
    "NumS.keep_nonredund-opti: ineqs=@ %a@\noptis=@ %a@\nsuboptis=@ %a@\n%!"
    pr_ineqs ineqs pr_optis optis pr_suboptis suboptis; *]*)    
  let opti_subopti = choices ~cmp_v ~intro_cho_ineq:false optis suboptis in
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
  let init_ineqs = project ~cmp_v ~cmp_w VarMap.empty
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
  (* FIXME:  ~intro_cho_ineq:true? *)
  let opti_subopti = choices ~cmp_v ~intro_cho_ineq:true
      (g_optis @ optis) (g_suboptis @ suboptis) in
  (* Keep the union of atoms kept for each disjunct. *)
  let ineqn, _ = List.fold_left
      (fun (ineqn, cands) cho ->
         let o_ineqn = ineqn_of_eqineq_w cho in
         let ineqs = project ~cmp_v ~cmp_w ineqs o_ineqn in
         let _, more_ineqn, dropped =
           keep_nonredund ~cmp_v ~cmp_w ~check:(sorted_strict_sat ~cmp_v ~cmp_w) ineqs cands in
         more_ineqn @ ineqn, dropped)
      ([], more_ineqn @ ineqn) opti_subopti in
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
    try
      let eqs, ineqs, opts, subs = solve ~cnj:(guard @ source) ~cmp_v ~cmp_w uni_v in
      implies ~cmp_v ~cmp_w uni_v eqs ineqs opts subs eqn ineqn opt sub
    with Terms.Contradiction _ -> true in
  if not (has_extremum guard || has_extremum formula) ||
     (allow_weakening || entails candidate formula) && entails formula candidate
  then candidate else formula

let prune_redundant q ?(allow_weakening=false) ?localvs ?(guard=[]) ~initstep cnj =
  (*[* Format.printf
    "NumS.prune_redundant: initstep=%b localvs=%a@\ncnj=@ %a@\n%!"
    initstep pr_vars (match localvs with Some vs->vs|None->VarSet.empty)
    pr_formula cnj; *]*)
  let cmp_v = make_cmp q in
  let cmp_w (vars1,_,_) (vars2,_,_) =
    match vars1, vars2 with
    | [], [] -> 0
    | _, [] -> -1
    | [], _ -> 1
    | (v1,_)::_, (v2,_)::_ -> cmp_v v1 v2 in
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


let ptope_mem ptope w_key w_c =
  try w_c <=/ fst (Hashtbl.find ptope w_key)
  with Not_found -> false

(* Currently, [initstep] is only used to generate more -- redundant --
   [subopti] atoms. *)
(* A supplier can spend one allowance on different result coordinates.
   Normalize each selected one-coordinate face to coefficient ±1.
   Its inward distance is affine in the result and captured parameters. *)
let aggregate_result_caps ~cmp_v ~uni_v ~result_indices ~param_bvs polytopes faces =
  if VarSet.cardinal result_indices < 2 then [] else
  let distance v =
    let bounds = map_some (fun (vars,_,_ as row) ->
        if not (VarSet.subset (VarSet.remove v (fvs_w row)) param_bvs) then None
        else try
          let a = List.assoc v vars in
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
      let definition = diff ~cmp_v:last ([value,!/1],!/0,dummy_loc) direction in
      let upper (eqs,ineqs) = match subst_w ~cmp_v eqs direction with
        | [],c,_ -> c
        | _ ->
          let solved,bounds,_,_ = solve ~eqn:(definition :: unsubst eqs)
              ~ineqn:(unsolve ineqs) ~cmp_v:last ~cmp_w:(order_rows last) uni_v in
          if VarMap.mem value solved then
            match VarMap.find value solved with [],c,_ -> c | _ -> raise Not_found
          else fst (CombMap.find [] (snd (VarMap.find value bounds))) in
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
  let branches = map_some
      (fun (prem, br) ->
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
                  let eqs = VarMap.filter
                      (fun v _ -> VarSet.mem v preserved) eqs in
                  let ineqs = VarMap.filter
                      (fun v _ -> VarSet.mem v preserved) ineqs in
                  let p_eqs = VarMap.filter
                      (fun v _ -> VarSet.mem v preserved) p_eqs in
                  let p_ineqs = VarMap.filter
                      (fun v _ -> VarSet.mem v preserved) p_ineqs in
                  (*[* Format.printf
                    "NumS.disjelim: success opti_choice=@\n%a@\n%!"
                    pr_w_formula opti_subopti; *]*)
                  Some ((p_eqs, p_ineqs, p_optis, p_suboptis), (eqs, ineqs))
                with Terms.Contradiction _ ->
                  (*[* Format.printf
                    "NumS.disjelim: failed opti_choice=@\n%a@\n%!"
                    pr_w_formula opti_subopti; *]*)
                  None)
             (choices ~cmp_v ~intro_cho_ineq:true optis suboptis) in
           if regions = [] then None else Some (regions, optis, suboptis)
         with Terms.Contradiction _ -> None)
      brs in
  let regions, input_optis, input_suboptis = split3 branches in
  let verif_polytopes, polytopes = List.split (List.concat regions) in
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
      if List.for_all proves polytopes then Some (Right ([], arm))
      else if initstep && VarSet.cardinal params = 1 &&
          VarSet.subset params param_bvs && VarSet.is_empty (VarSet.inter params target_vs) &&
          List.for_all under_order polytopes
      then Some (Right ([order], arm))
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
             (List.map (fun (v, rhs) -> rhs, v)
                (varmap_to_assoc eqs)) in
         let eq_sides = concat_map
             (fun (rhs, lvs) ->
                let ws =
                  rhs::List.map
                      (fun v -> [v, !/1], !/0, dummy_loc) lvs in
                (*[* Format.printf "eq_class:@ %a@\n%!" pr_eqn ws; *]*)
                let pairs = triangle ws in
                map_some (fun (w1, w2) ->
                    let w = diff ~cmp_v w1 w2 in
                    match w with
                    | [], _, _ -> None
                    | (v, k)::_, _, _ when k </ !/0 -> Some (mult !/(-1) w)
                    | _ -> Some w)
                  pairs)
             eq_classes in
         let ineqs = unsolve ineqs in
         let faces =
           ineqs @ eq_sides @ List.map (mult !/(-1)) eq_sides in
         let _, res, _ = keep_nonredund ~cmp_v ~cmp_w ~check:(strict_sat ~cmp_v ~cmp_w) VarMap.empty faces in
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
    let vars = map_reduce ~cmp_k:cmp_v (+/) (!/0) vars in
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
  (* Rather than using convex hull, we get the common equations directly. *)
  let ineqn = idemp [] (List.sort nonq_cmp_w result) in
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
      if check false cap && not (check_redund cap known)
      then nonredundant [] (cap::known) else known) ineqn
      (aggregate_result_caps ~cmp_v ~uni_v:q.uni_v ~result_indices ~param_bvs polytopes ineqn) in
  (*[* Format.printf "NumS.disjelim: nonredundant@\nineqn=%a@\n%!"
    pr_ineqn ineqn; *]*)
  (* Generating opti atoms. *)
  let brs_eqs = List.map
      (fun (_, _, (eqs, _)) ->
         let eqn = eqn_of_eqs eqs in
         let eqn = eqn @ List.map (mult !/(-1)) eqn in
         ineq_transitive_cl ~cmp_v (List.map expand_sides_cst eqn))
      ptopes in
  (*[* let pr_hasheqs ppf h =
    let eqs = Hashtbl.fold
        (fun (lhs, rhs) (cst, lc) eqs ->
           Eq (Add [lhs; expand_cst cst], rhs, lc)::eqs) h [] in
    pr_formula ppf eqs in
    Format.printf "NumS.disjelim: brs_eqs=@\n%a@\n%!"
    (pr_line_list "| " pr_hasheqs) brs_eqs; *]*)
  (* Transitive closure of resulting equations and inequalities. *)
  let result = List.map expand_sides_cst result in
  let result = ineq_transitive_cl ~cmp_v result in
  let result = Hashtbl.fold
      (fun w_key (cst, loc) cnj -> (w_key, cst, loc)::cnj) result [] in
  let opt_cands = map_some
      (fun ((w_lhs, w_rhs as w_key), w_cst, w_lc as w) ->
         let inds = mapi_some
             (fun i eqs ->
                try
                  let e_cst, e_lc = Hashtbl.find eqs w_key in
                  if e_cst =/ w_cst then Some i else None
                with Not_found -> None)
             brs_eqs in
         if inds=[] then None
         else Some (w, ints_of_list inds))
      result in
  (*[* let pr_opt_cand ppf (((w_lhs, w_rhs), w_cst, w_lc), inds) =
    Format.fprintf ppf "%a:@ %s" pr_atom (Eq (w_lhs, w_rhs, w_lc))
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
    unexpand_sides_cst ~cmp_v dsj1, unexpand_sides_cst ~cmp_v dsj2 in
  Format.printf "NumS.disjelim: initial optis=@\n%a@\n%!"
    pr_optis (List.map unexpand_opti optis); *]*)
  let optis = List.map
      (fun (dsj1, dsj2) ->
         unexpand_sides_cst ~cmp_v dsj1,
         unexpand_sides_cst ~cmp_v dsj2)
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
    List.map snd
      (List.sort (fun (x, _) (y, _) -> y - x)
         (List.map
            (fun (w1, w2 as c) ->
               w_complexity2 bvs w1 + w_complexity2 bvs w2, c)
            optis)) in
  let optis = list_take !max_opti_postcond optis in
  (*[* Format.printf "NumS.disjelim: filtered optis=@\n%a@\n%!"
    pr_optis optis; *]*)
  (* Generating subopti atoms. *)
  let ptopes_ineqs = List.map
      (fun ptope ->
         let p_ineqs = List.map expand_sides_cst ptope in
         ineq_transitive_cl ~cmp_v p_ineqs)
      faces in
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
    else Hashtbl.fold
        (fun w_key (cst, lc) suboptis ->
           add_subopti_cand
             (Left (unexpand_sides_cst ~cmp_v (w_key, cst, lc),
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
             (pr_transitive_cl ~cmp_v) ptope; *]*)
           List.fold_left (fun suboptis ->
               function
               | Left (_, w_c, _ as w, w_key, lc) as cand ->
                 if ptope_mem ptope w_key w_c then cand::suboptis
                 else Hashtbl.fold
                     (fun w2_key (cst2, lc2) suboptis ->
                        let w2 =
                          unexpand_sides_cst ~cmp_v (w2_key, cst2, lc2) in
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
                     unexpand_sides_cst ~cmp_v (w3_key, cst3, lc3) in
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
                 if ptope_mem ptope w1_key w1_c ||
                    ptope_mem ptope w2_key w2_c
                 then cand::suboptis
                 else Hashtbl.fold (aux w1 w1_key w2 w2_key) ptope
                     (Hashtbl.fold (aux w2 w2_key w1 w1_key) ptope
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
    List.map snd
      (List.sort (fun (x, _) (y, _) -> y - x)
         (List.map
            (fun (w1, w2 as c) ->
               w_complexity2 bvs w1 + w_complexity2 bvs w2, c)
            suboptis)) in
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
        | _ -> concat_map (fun (v, k) ->
            if not (VarSet.mem v target_vs) then [] else
            map_some (fun (sign, c) ->
              if sign_num k = sign then Some (([v, k], abs_num k */ c, lc), face)
              else None) thresholds) vars) affine_faces in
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
  List.map (eqineq_to_num_formula % un_ans) polytopes

let cleanup ~preserve cnj =
  List.filter
    (fun c ->
       VarSet.exists (fun p -> VarSet.mem p preserve) (fvs_atom c))
    cnj

let disjelim q ?(previous=[]) ~target_vs ~preserve ~bvs ~param_bvs ~guess ~initstep brs =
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
    [], abd_cnj, cleanup ~preserve cnj, dsj_brs
  | _ ->
    let abd_cnj, cnj, dsj_brs =
      disjelim_aux q ~previous ~target_vs ~preserve ~bvs ~param_bvs
         ~guess ~initstep brs in
    [], abd_cnj, cleanup ~preserve cnj, dsj_brs

let simplify q ?(keepvs=VarSet.empty) ?localvs ?(guard=[]) elimvs cnj =
  (*[* Format.printf "NumS.simplify: elimvs=%s;@\ncnj=@ %a@\n%!"
    (String.concat "," (List.map var_str (VarSet.elements elimvs)))
    pr_formula cnj; *]*)
  (* FIXME: does [elimvs] give correct order of vars? Write test. *)
  let cmp_v = make_cmp q in
  let cmp_w (vars1,_,_) (vars2,_,_) =
    match vars1, vars2 with
    | [], [] -> 0
    | _, [] -> -1
    | [], _ -> 1
    | (v1,_)::_, (v2,_)::_ -> cmp_v v1 v2 in
  let eqs, ineqs, optis, suboptis =
    solve ~cnj ~cmp_v ~cmp_w q.uni_v in
  let eqs =
    VarMap.filter (fun v _ ->
        VarSet.mem v keepvs || not (VarSet.mem v elimvs)) eqs in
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
  (*[* Format.printf
    "NumS.converge: initstep=%b localvs=%a@\ncnj1=@ %a@\ncnj2=@ %a@\n%!"
    initstep pr_vars (match localvs with Some vs->vs|None->VarSet.empty)
    pr_formula cnj1 pr_formula cnj2; *]*)
  let cmp_v = make_cmp q in
  let cmp_w (vars1,_,_) (vars2,_,_) =
    match vars1, vars2 with
    | [], [] -> 0
    | _, [] -> -1
    | [], _ -> 1
    | (v1,_)::_, (v2,_)::_ -> cmp_v v1 v2 in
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
let empty_state = VarMap.empty, VarMap.empty, [], []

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
let state_cmp_w (xs,_,_) (ys,_,_) = match xs, ys with
  | [], [] -> 0 | _, [] -> -1 | [], _ -> 1
  | (x,_)::_, (y,_)::_ -> state_cmp_v x y

let state_has_case ?round_int ?charge ?charge_branch accepts (eqs, bounds, optis, suboptis) =
  exists_linear_case ?round_int ?charge ?charge_branch ~cmp_v:state_cmp_v ~cmp_w:state_cmp_w (fun _ -> false) accepts eqs bounds
    (choice_arms ~cmp_v:state_cmp_v ~intro_cho_ineq:false optis suboptis)

let satisfiable_case_charged ~charge ?round_int ?charge_branch ?state accepts cnj =
  let eqs, ineqs, optis, suboptis = match state with
    | None -> None, None, None, None
    | Some (eqs, ineqs, optis, suboptis) ->
      Some eqs, Some ineqs, Some optis, Some suboptis in
  let uni_v _ = false in
  let cmp_v = state_cmp_v and cmp_w = state_cmp_w in
  let eqs, ineqs, optis, suboptis =
    solve ~charge ?round_int ?eqs ?ineqs ?optis ?suboptis ~cnj ~cmp_v ~cmp_w uni_v in
  if not (state_has_case ~charge ?round_int ?charge_branch accepts (eqs,ineqs,optis,suboptis)) then (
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
  let run_split ~kept_dead split fixed_for =
    abd_branches ~round_int ~kept_dead ~split fixed_for q ~bvs ~xbvs
      ?orig_ren ?b_of_v ~upward_of ~nonparam_vars ~discard ~iter_no
      ?caller_checks brs in
  (* Establishing witness equations first can leave no answer where the
     whole conclusion has one: the moving-floor climb loses its stationary
     calls that way. Abduce from the original branches when the split
     ones fail, within the candidate budget of a retry. Keep the split
     attempt's failure and its hints when both fail. *)
  let run retry_kind fixed_for =
    let split = ref true and kept_dead = ref false in
    match run_split ~kept_dead split fixed_for with
    | ans ->
      Trace.num_abd ~iter_no ~site:trace_site ~retry:retry_kind
        ~split:(if !split then Trace.Split else Trace.Unsplit)
        ~kept_dead:!kept_dead;
      ans
    | exception (Terms.Suspect _ as e)
      when !split && Strategy.on Strategy.unsplit_retry ->
      let timed_out = !abd_timeout_flag and exhausted = !abd_candidates_flag
      and failed = !abd_fail_flag in
      let keep_split_failure () =
        abd_timeout_flag := timed_out;
        abd_candidates_flag := exhausted;
        abd_fail_flag := failed in
      let unsplit_kept_dead = ref false in
      let unsplit () =
        run_split ~kept_dead:unsplit_kept_dead (ref false) fixed_for in
      let ans =
        try
          if !retry_fuel <> None then unsplit () else (
            retry_fuel := Some !abd_timeout_count;
            Fun.protect ~finally:(fun () -> retry_fuel := None)
              (fun () -> try unsplit () with Retry_exhausted -> raise e))
        with
        | Terms.Suspect _ | Terms.Contradiction _ | Projection_limit ->
          keep_split_failure (); raise e
        | Failure msg when msg = "int_of_big_int" -> keep_split_failure (); raise e
        | exn -> keep_split_failure (); raise exn in
      Trace.num_abd ~iter_no ~site:trace_site ~retry:retry_kind
        ~split:Trace.Unsplit_fallback ~kept_dead:!unsplit_kept_dead;
      ans in
  match (try run Trace.Direct (fun _ -> VarMap.empty) with Terms.Suspect _ as first ->
    (* A retry may check as many candidates as one search may take steps.
       The retries that succeed in the examples check under a hundred
       candidates; the ones that fail could check a million. When the
       budget runs out, the retry has failed and the original failure
       stands, with the hint that a larger budget might help. *)
    let retry retry_kind fixed_for =
      let outer = !retry_fuel in
      if outer = None then
        retry_fuel := Some !abd_timeout_count;
      Fun.protect ~finally:(fun () -> retry_fuel := outer)
        (fun () -> run retry_kind fixed_for) in
    let exhausted = ref false in
    let first_timed_out = !abd_timeout_flag and first_failed = !abd_fail_flag
    and first_exhausted = !abd_candidates_flag in
    let attempt f = try Some (f ()) with
      | Terms.Contradiction _ | Terms.Suspect _ | Projection_limit -> None
      | Retry_exhausted -> exhausted := true; None
      | Failure msg when msg = "int_of_big_int" -> None in
    let give_up () =
      abd_timeout_flag := first_timed_out || !exhausted;
      abd_fail_flag := first_failed;
      abd_candidates_flag := first_exhausted;
      raise first in
    let active = List.filter (fun (ordinary,_,_,_) ->
        ordinary || iter_no > 1 || !early_num_abduction) brs in
    let given = concat_map (function _,_,[],c -> c | _ -> []) active in
    let used = vars_of_map (fun (_,_,d,_) -> fvs_formula d) brs in
    if VarSet.is_empty used then give_up ();
    let providers = map_some (function
        | _,_,(_::_ as d),(_::_ as c) -> Some (List.length d,d,c)
        | _ -> None) active in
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
          VarMap.filter (fun v (vs,_,_) -> vs=[] && VarSet.mem v vars) eqs) in
    let global = match constants used given with
      | None -> give_up () | Some fixed -> fixed in
    let result = if VarMap.is_empty global then None else
        attempt (fun () -> retry Trace.Const_global (fun _ -> global)) in
    match result with Some answer -> answer | None ->
      if providers=[] then give_up ();
      let local = map_some (fun d ->
          let size = List.length d in
          let supplied = concat_map (fun (n,p,c) ->
              if n < size && subformula p d then c else []) providers in
          if supplied=[] then None else
            match constants (fvs_formula d) (given @ d @ supplied) with
            | Some fixed when not (VarMap.for_all (fun v _ -> VarMap.mem v global) fixed) ->
              Some (d,fixed)
            | _ -> None) (Lazy.force guards) in
      if local=[] then give_up ();
      let fixed_for d = try List.assoc d local with Not_found -> global in
      match attempt (fun () -> retry Trace.Const_local fixed_for) with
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
      if List.exists (fun (v, _) -> v <> x && v <> y) vars then None else
      let coef v = try List.assoc v vars with Not_found -> !/0 in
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
        | [(v,a)], b, _ when v = index ->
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
  let var v = [v,!/1], !/0, loc in
  let fresh () = var (Terms.fresh_num_var ()) in
  let rows = interval_rows pre in
  let graph first last sign =
    let cap (vars,c,_) =
      let coef = try List.assoc key vars with Not_found -> !/0 in
      let vars = List.remove_assoc key vars in
      if coef */ sign <=/ !/0 || List.exists (fun (v,_) -> not (VarSet.mem v inputs)) vars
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

let implies_cnj_charged ~charge ?round_int (eqs, ineqs, optis, suboptis) cnj =
  let uni_v _ = false in
  let cmp_v = state_cmp_v and cmp_w = state_cmp_w in
  let c_eqn, c_ineqn, c_optis, c_suboptis = split_flatten ~cmp_v cnj in
  implies ~charge ?round_int ~cmp_v ~cmp_w uni_v eqs ineqs optis suboptis
    c_eqn c_ineqn c_optis c_suboptis

let implies_cnj ?max_rows ?round_int state cnj =
  implies_cnj_charged ~charge:(row_charge max_rows) ?round_int state cnj

(* Solve each hidden-dependent linear case with private variables first.
   The solver has paired every lower bound with every upper bound. Its
   remaining bounds for a pivot mention only later variables, so a valuation
   of the retained rows extends in reverse pivot order over the rationals.
   With rounding, the rows still contain the integer projection. *)
let project_exists_charged ~charge ?round_int ?(charge_cases=false) ~vars phi =
  let shared,dependent = List.partition (fun atom ->
      VarSet.is_empty (VarSet.inter vars (fvs_atom atom))) phi in
  if dependent=[] then [shared] else
  let cmp_v x y = match VarSet.mem x vars, VarSet.mem y vars with
    | true,false -> -1 | false,true -> 1 | _ -> compare x y in
  let cmp_w (xs,_,_) (ys,_,_) = match xs,ys with
    | [],[] -> 0 | [],_ -> -1 | _,[] -> 1
    | (x,_)::_,(y,_)::_ -> cmp_v x y in
  let visible x _ = not (VarSet.mem x vars) in
  let independent pair = VarSet.is_empty (VarSet.inter vars (fvs_2w pair)) in
  let unrestricted _ = false in
  try
    let eqs,bounds,optis,suboptis =
      solve ~charge ?round_int ~cnj:dependent ~cmp_v ~cmp_w unrestricted in
    (* An equation can move a whole extremum onto public coordinates. Keep
       that atom intact so the projected domain still fits a single scheme. *)
    let common_o,branch_o = List.partition independent optis
    and common_s,branch_s = List.partition independent suboptis in
    let shared = shared @ formula_of_state (VarMap.empty,VarMap.empty,common_o,common_s) in
    let rec visit eqs bounds public cells = function
      | [] ->
        let linear = expand_eqineqs (VarMap.filter visible eqs) (VarMap.filter visible bounds) in
        List.rev_append public linear :: cells
      | (exact,pair)::rest ->
        (* An earlier arm may have determined the last private coordinate.
           The residual extremum can then travel intact with this cell. *)
        let pair = subst_2w ~cmp_v eqs pair in
        if independent pair then
          let atom = if exact then expand_opti pair else expand_subopti pair in
          visit eqs bounds (atom::public) cells rest
        else
          List.fold_left (fun cells arm -> match cells with
              | []::_ -> cells
              | _ ->
                if charge_cases then charge 1;
                try
                  let eqs,bounds,_,_ =
                    solve ~charge ?round_int ~eqs ~ineqs:bounds ~cnj':arm ~cmp_v ~cmp_w unrestricted in
                  visit eqs bounds public cells rest
                with Terms.Contradiction _ -> cells) cells
            (extremum_arms ~cmp_v ~intro_cho_ineq:false ~exact pair) in
    let pending = List.map (fun pair -> true,pair) branch_o @
                  List.map (fun pair -> false,pair) branch_s in
    let cells = visit eqs bounds [] [] pending in
    match cells with
    | []::_ -> [shared]
    | _ -> List.map (fun cell -> shared @ cell) (unique_sorted cells)
  with Terms.Contradiction _ -> []

let project_exists ?max_rows ?round_int ?charge_cases ~vars phi =
  project_exists_charged ~charge:(row_charge max_rows) ?round_int ?charge_cases ~vars phi

let cycle_rows phi =
  let eq,leq,opt,subopt = split_flatten ~cmp_v:state_cmp_v phi in
  if opt<>[] || subopt<>[] then raise Not_found;
  eq @ List.map (mult !/(-1)) eq @ leq

let cycle_maps params fields loc =
  let linear t = match flatten ~cmp_v:state_cmp_v (Leq (t,Cst (0,1),loc)) with
    | Leq_w row -> row | _ -> assert false in
  List.map (fun args -> varmap_of_assoc (List.map2 (fun v t -> v,linear t) params args)) fields

type cycle_domain = Outside_directions | Empty_cycle | Cycle_guard of formula

(* Exact root domain for a recursive constructor whose fields at this same
   value have affine images of the public index vector. A live guard normal
   needs one upper bound. Pull it through each field, retaining its positive
   scale. Projection chooses bounds that prove every recursive instance. *)
let affine_cycle_guard ~params ~guard ~fields loc =
  let cmp_v = state_cmp_v and zero = Cst (0,1) in
  let normalize = function [] -> raise Not_found | (_,k)::_ as vs ->
    let scale = abs_num k in List.map (fun (v,t) -> v,t // scale) vs,scale in
  try
    let rows = cycle_rows guard and maps = cycle_maps params fields loc in
    let normals rows = map_some (function [],_,_ -> None
        | vs,_,_ -> Some (fst (normalize vs))) rows in
    (* The first pullbacks include the opposite oblique normal in a
       reflection. Further pullbacks must close in the resulting library. *)
    let basis = normals rows @ concat_map (fun sb -> normals (List.map (subst_w ~cmp_v sb) rows)) maps in
    let allowed dir = match dir with
      | [v,_] -> List.mem v params
      | _ -> List.exists (fun known -> compare_comb dir known=0) basis in
    let caps = ref CombMap.empty and queue = Queue.create () and obligations = ref [] in
    let cap dir =
      if not (allowed dir) then raise Not_found;
      try CombMap.find dir !caps with Not_found ->
        let v = Terms.fresh_num_var () in
        caps := CombMap.add dir v !caps;
        Queue.add (dir,v) queue; v in
    let bound (vars,c,_) = match vars with
      | [] -> expand_cst c
      | _ -> let dir,scale = normalize vars in
        expand_w ([cap dir,scale],c,loc) in
    let require a b = obligations := Leq (a,b,loc) :: !obligations in
    List.iter (fun row -> require (bound row) zero) rows;
    while not (Queue.is_empty queue) do
      let dir,v = Queue.take queue in
      let face = dir,!/0,loc and upper = Lin (1,1,v) in
      require (expand_w face) upper;
      List.iter (fun sb -> require (bound (subst_w ~cmp_v sb face)) upper) maps
    done;
    let private_vars = CombMap.fold (fun _ v vs -> VarSet.add v vs) !caps VarSet.empty in
    match project_exists ~vars:private_vars !obligations with
    | [] -> Empty_cycle
    | [domain] -> (match satisfiable domain with
        | Right _ -> Cycle_guard domain | Left _ -> Empty_cycle)
    | _ -> Outside_directions
  with Not_found -> Outside_directions
     | Failure msg when msg = "int_of_big_int" -> Outside_directions

let eval_w point (vs,c,_) = List.fold_left (fun r (v,k) ->
    try r +/ k */ VarMap.find v point with Not_found -> r) c vs

(* Incremental feasibility for linear half-spaces in a small public space.
   If the current feasible point violates a new closed half-space, their
   intersection is feasible exactly when its boundary contains a feasible
   point. Substitution on that boundary removes a coordinate. *)
let cycle_point ?(pivot=(fun () -> ())) rows =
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
  if lead =/ !/0 then w else mult (!/1 // abs_num lead) w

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
  k,mult (!/(-1) // k) (List.remove_assoc v vs,c,lc)

(* Two lower bounds can compute |u| at a fresh witness. Keep the original
   rows as evidence, including their orientation, regardless of row order. *)
let cycle_abs v allowed rows =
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

(* A written lift can give straight-line definitions for its private
   indices. Choose a tight absolute value when the caller settles its sign.
   The remaining rows are verified on the full caller after substitution. *)
let cycle_opening parent hidden eq leq loc =
  let cmp_v = state_cmp_v and entails = cycle_entails parent loc in
  let known = VarSet.diff (List.fold_left (fun vs w -> VarSet.union vs (fvs_w w))
      VarSet.empty (eq @ leq)) hidden in
  let rec open_rows pending eq leq =
    if VarSet.is_empty pending then
      List.for_all entails (eq @ List.map (mult !/(-1)) eq @ leq)
    else
      let from_eq = map_some (fun row -> match VarSet.elements (VarSet.inter pending (fvs_w row)) with
          | [v] -> Some (v,snd (cycle_bound v row)) | _ -> None) eq in
      let choices = if from_eq<>[] then from_eq else
          map_some (fun v -> try
              let u,_ = cycle_abs v known leq in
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
  let cmp_v = state_cmp_v and budget = ref !abd_timeout_count in
  let vars rows = List.fold_left (fun vs w -> VarSet.union vs (fvs_w w)) VarSet.empty rows in
  let feasible = function [] -> true | rows -> cycle_point rows<>None in
  let rec cover parent eq leq =
    if !budget<=0 then false else (
      decr budget;
      not (feasible parent) || cycle_opening parent hidden eq leq loc ||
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

(* sqrt(n/d) = sqrt(n*d)/d. Return an exact rational root when it exists,
   or a rational upper bound for use in a sufficient implication. *)
let cycle_sqrt_upper q =
  let r = ratio_of_num q in
  let n = Ratio.numerator_ratio r and d = Ratio.denominator_ratio r in
  let product = Big_int.mult_big_int n d in
  let root = Big_int.sqrt_big_int product in
  let top = if Big_int.eq_big_int (Big_int.mult_big_int root root) product then root
    else Big_int.succ_big_int root in
  num_of_big_int top // num_of_big_int d

(* Certify the public guards and a fresh tight opening at each field. The
   single radius lies below every cap, including where the tightest cap
   changes. All implications left to the affine solver are rational. *)
let check_folded_fields ~params ~guard maps base (us,_,_ as u) (vs,_,_ as v) weight caps loc =
  let cmp_v = state_cmp_v in
  let neg w = mult !/(-1) w in
  let r = [Terms.fresh_num_var (),!/1],!/0,loc in
  let outer = List.map (fun (_,cap) -> diff ~cmp_v r cap) caps @
              List.map (fun w -> diff ~cmp_v w r) [u;neg u] @ [neg r] @ base in
  let zero_open = u::neg u::v::neg v::List.map (fun (_,cap) -> neg cap) caps @ base in
  if cycle_point zero_open=None then false else
  let entails = cycle_entails outer loc in
  let columns = List.map (fun p -> p,cycle_coefficient p us,cycle_coefficient p vs) params in
  let rec pivots = function
    | [] -> raise Not_found
    | (i,a,b)::rest ->
      try let j,c,d = List.find (fun (_,c,d) -> a */ d <>/ b */ c) rest in
          i,j,a,b,c,d,a */ d -/ b */ c
      with Not_found -> pivots rest in
  let i,j,a,b,c,d,det = pivots columns in
  let components (ws,_,_ as w) =
    let l = cycle_coefficient i ws and h = cycle_coefficient j ws in
    let m = (l */ d -/ b */ h) // det and n = (a */ h -/ l */ c) // det in
    m,n,diff ~cmp_v w (sum_w ~cmp_v (mult m u) (mult n v)) in
  let inv_scale = cycle_sqrt_upper (!/1 // weight) in
  let support w = entails w ||
    let m,n,remainder = components w in
    let test m n =
      let rest = diff ~cmp_v w (sum_w ~cmp_v (mult m u) (mult n v)) in
      entails (sum_w ~cmp_v rest (mult (cycle_sqrt_upper (m */ m +/ n */ n // weight)) r)) in
    test m n || List.exists (fun (_,cap) ->
        (* Remove the slack direction of this cap before taking a support
           in the measured plane. This also works after affine reindexing. *)
        let a,b,(vs,c,_) = components cap and ws,k,_ = remainder in
        let factors = map_some (fun (p,d) -> let v = cycle_coefficient p ws in
            if v =/ !/0 then None else Some (v // d)) vs in
        let factors = if c =/ !/0 then factors else k // c :: factors in
        List.exists (fun f -> test (m -/ f */ a) (n -/ f */ b)) factors) caps in
  List.for_all support (cycle_rows guard) && List.for_all (fun sb ->
      let sub = subst_w ~cmp_v sb in
      let a,b,off1 = components (sub u) and c,d,off2 = components (sub v) in
      let gain2 = max_num (a */ a +/ weight */ c */ c) (b */ b // weight +/ d */ d) +/
                  inv_scale */ abs_num (a */ b +/ weight */ c */ d) in
      let gain = cycle_sqrt_upper gain2 in
      zero_p off1 && zero_p off2 && List.for_all support (List.map sub base) &&
      List.for_all (fun (s,cap) -> entails (diff ~cmp_v
          (mult (gain */ (!/1 +/ s */ s // (!/2 */ weight))) r) (sub cap))) caps) maps

(* A definition of a hidden index: a linear term, or the absolute value of
   one. Each term mentions only known indices and earlier definitions. *)
type opening_def = Opening_eq of term | Opening_abs of term

(* Match a planar folded norm to the actual rows of a written scheme,
   returning its tight-opening definitions when [check] accepts the caps.
   A relaxed fold can only increase length. Tight folds preserve length and
   map the preceding wedge into the next one. All private rows must be
   accounted for before using this certificate. *)
let with_folded_domain ~params domain loc check =
  let cmp_v = state_cmp_v and public = vars_of_list params in
  let eq,leq,opt,subopt = split_flatten ~cmp_v domain in
  if opt<>[] || subopt<>[] then raise Not_found;
  let is_public w = VarSet.subset (fvs_w w) public in
  let deq,eq = List.partition is_public eq and dleq,leq = List.partition is_public leq in
  let base = deq @ List.map (mult !/(-1)) deq @ dleq in
  let hidden = VarSet.diff (fvs_formula domain) public in
  let starts = map_some (fun v -> try let u,used = cycle_abs v public leq in Some (v,u,used)
      with Not_found -> None) (VarSet.elements hidden) in
  let without used rows = List.filter (fun row -> not (List.memq row used)) rows in
  let finish defs x y c s weight u v rows =
    let wedge,terminal = List.partition (fun (vs,_,_) -> cycle_coefficient x vs </ !/0) rows in
    match wedge,terminal with
    | [wedge],_::_ ->
      let cy,(slope,offset,_) = cycle_bound y wedge in
      let k = match slope with [p,k] when p=x && offset =/ !/0 && cy >/ !/0 -> k
        | _ -> raise Not_found in
      let cap row =
        let cx,(vs,b,lc) = cycle_bound x row in
        let a = minus_num (cycle_coefficient y vs) in
        let bound = List.remove_assoc y vs,b,lc in
        if cx <=/ !/0 || not (is_public bound) || a </ !/0 ||
           (weight -/ a */ a) */ k >/ !/2 */ a then raise Not_found;
        a,bound in
      if k */ c >=/ s && check base u v weight (List.map cap terminal)
      then Some (List.rev defs) else None
    | _ -> None in
  let rec chain defs fresh x y previous u v eq leq =
    match eq,previous with
    | [],Some (c,s,weight) when VarSet.is_empty fresh ->
      (try finish defs x y c s weight u v leq with Not_found -> None)
    | [],_ -> None
    | _ -> List.find_map (fun ((vs,b,_) as row) ->
        try
          let next = match List.filter (fun (p,_) -> p<>x && p<>y) vs with
            | [p,_] when VarSet.mem p fresh && b =/ !/0 -> p | _ -> raise Not_found in
          let _,((terms,_,_) as rhs) = cycle_bound next row in
          let c = cycle_coefficient x terms and b = cycle_coefficient y terms in
          if c <=/ !/0 || c >=/ !/1 || b <=/ !/0 then raise Not_found;
          let s = (!/1 -/ c */ c) // b in
          let weight = b // s in
          let fits = match previous with None -> c */ c <=/ b */ s | Some (pc,ps,prior) ->
              weight =/ prior && ps */ (c */ c -/ b */ s) <=/ !/2 */ pc */ c */ s in
          if not fits then raise Not_found;
          let raw = norm_w ~cmp_v ([y,c;x,minus_num s],!/0,loc) in
          let allowed = vars_of_list [x;y] in
          List.find_map (fun p -> try
              if p=next then raise Not_found;
              let w,used = cycle_abs p allowed leq in
              if equal_w ~cmp_v w raw || equal_w ~cmp_v w (mult !/(-1) raw) then
                let defs = (p, `Abs w) :: (next, `Eq rhs) :: defs in
                chain defs (VarSet.remove p (VarSet.remove next fresh)) next p (Some (c,s,weight)) u v
                  (without [row] eq) (without used leq)
              else None
            with Not_found -> None) (VarSet.elements fresh)
        with Not_found -> None) eq in
  List.find_map (fun (x,u,rx) -> List.find_map (fun (y,v,ry) ->
      if x=y then None else
      let defs = [y, `Abs v; x, `Abs u] in
      chain defs (VarSet.remove y (VarSet.remove x hidden)) x y None u v eq (without (rx @ ry) leq))
      starts) starts

let expand_opening_defs defs =
  List.map (function
      | v, `Eq w -> v, Opening_eq (expand_w w)
      | v, `Abs u -> v, Opening_abs (expand_w u)) defs

let folded_cycle_defs ~params ~guard maps domain loc =
  try
    with_folded_domain ~params domain loc (fun base u v weight caps ->
        check_folded_fields ~params ~guard maps base u v weight caps loc)
  with Not_found | Terms.Contradiction _ -> None
     | Failure msg when msg = "int_of_big_int" -> None

let folded_cycle ~params ~guard maps domain loc =
  folded_cycle_defs ~params ~guard maps domain loc <> None

let is_folded_domain ~params domain loc =
  try with_folded_domain ~params domain loc (fun _ _ _ _ _ -> true) <> None
  with Not_found -> false

(* Fourier-Motzkin projection, choosing the pivot with the fewest output
   rows and merging parallel half-spaces at every stage. *)
let project_cycle_rows ?(reduce=false) vars initial loc =
  let cmp_v = state_cmp_v in
  let limit = List.length initial * List.length initial in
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

let project_cycle_domain hidden domain loc =
  let cmp_v = state_cmp_v in
  let eq,leq,opt,subopt = split_flatten ~cmp_v domain in
  if opt<>[] || subopt<>[] then raise Not_found;
  let rec substitute hidden equations inequalities =
    let private_term (vs,_,_) = List.exists (fun (v,_) -> VarSet.mem v hidden) vs in
    match List.partition private_term equations with
    | [],public ->
      project_cycle_rows ~reduce:true (VarSet.elements hidden) (public @ List.map (mult !/(-1)) public @ inequalities) loc
    | (vs,c,lc)::others,public ->
      let candidates = List.filter (fun (v,_) -> VarSet.mem v hidden) vs in
      let v,k = try List.find (fun (_,k) -> abs_num k =/ !/1) candidates
        with Not_found -> List.hd candidates in
      let value = mult (!/(-1) // k) (List.remove_assoc v vs,c,lc) in
      let replace = subst_w ~cmp_v (VarMap.singleton v value) in
      substitute (VarSet.remove v hidden) (List.rev_append (List.map replace others) public)
        (List.map replace inequalities) in
  substitute hidden eq leq

let linear_cycle_check ?pivot ~guard maps cell_rows loc =
  let parents = List.filter (fun rs -> cycle_point ?pivot rs<>None) cell_rows in
  let children = List.map (fun sb -> List.map (List.map (subst_w ~cmp_v:state_cmp_v sb)) cell_rows) maps in
  parents<>[] && List.for_all (fun parent ->
      let includes = List.for_all (cycle_entails ?pivot parent loc) in
      List.for_all (List.exists includes) children && includes (cycle_rows guard)) parents

(* For one required field T, look for a second-order orbit of the guard g.
   If (T-r)(T-a)g=0 with r>=a>0, safety along T^n implies (T-a)g<=0:
   divide by r^n when r>a, or by n*r^(n-1) at a repeated root. *)
let quadratic_cycle_limit sb g =
  let cmp_v = state_cmp_v in
  let pull = subst_w ~cmp_v sb and minus = diff ~cmp_v in
  let coefficient (vs,_,_) = match vs with
    | (v,_)::_ -> (fun (xs,_,_) -> cycle_coefficient v xs)
    | [] -> (fun (_,c,_) -> c) in
  if zero_p g then None else
  let next = pull g in
  let after = pull next and first = coefficient g in
  let u = first next // first g and v = first after // first g in
  let h = minus next (mult u g) in
  if zero_p h then None else
  let second = coefficient h in
  let k = minus after (mult v g) in
  let trace = second k // second h in
  if not (equal_w ~cmp_v k (mult trace h)) then None else
  let disc = trace */ trace +/ !/4 */ (v -/ trace */ u) in
  if disc </ !/0 then None else
  let root = cycle_sqrt_upper disc in
  let a = (trace -/ root) // !/2 in
  if root */ root <>/ disc || a <=/ !/0 then None
  else Some (minus next (mult a g))

(* Each queued row is necessary at the root of the recursive value. Pull
   it back through every required field. Once the queue is empty, the
   retained rows form an inductive domain containing every possible typing. *)
let word_cycle_guard ~params ~guard ~fields loc =
  let cmp_v = state_cmp_v and fuel = ref !abd_timeout_count in
  let spend () = decr fuel; if !fuel < 0 then raise Not_found in
  try
    let maps = cycle_maps params fields loc and initial = cycle_rows guard in
    let rec close rows frontier = match frontier with
      | [] ->
        if cycle_point ~pivot:spend rows=None then Empty_cycle
        else if linear_cycle_check ~pivot:spend ~guard maps [rows] loc then
          Cycle_guard (List.rev_map (fun w -> Leq (expand_w w,Cst (0,1),loc)) rows)
        else Outside_directions
      | _ ->
        let pull (rows,next) row =
          List.fold_left (fun (rows,next) sb ->
              spend ();
              let image = subst_w ~cmp_v sb row in
              if cycle_entails ~pivot:spend rows loc image then rows,next
              else image::rows,image::next) (rows,next) maps in
        let rows,next = List.fold_left pull (rows,[]) frontier in
        if next<>[] && cycle_point ~pivot:spend rows=None then Empty_cycle
        else close rows (List.rev next) in
    (try close initial initial with Not_found ->
       fuel := !abd_timeout_count;
       let add rows row = List.fold_left (fun rows sb ->
           spend ();
           match quadratic_cycle_limit sb row with
           | Some limit when not (cycle_entails ~pivot:spend (initial @ rows) loc limit) -> limit::rows
           | _ -> rows) rows maps in
       match List.fold_left add [] initial with
       | [] -> Outside_directions
       | limits -> let seed = initial @ limits in close seed seed)
  with Not_found | Terms.Contradiction _ -> Outside_directions
     | Failure msg when msg="int_of_big_int" -> Outside_directions

(* At a plain value alias the caller's public arguments are already known.
   Substitute those arguments before discarding the source scheme's private
   coordinates. Equality pivots can remove most of the local variables. *)
let cycle_alias ~premise ~hidden opening loc =
  try
    let parent = cycle_rows premise in
    cycle_point parent<>None &&
    let eq,leq,opt,subopt = split_flatten ~cmp_v:state_cmp_v opening in
    (opt=[] && subopt=[] && cycle_fibres parent hidden eq leq loc ||
     List.for_all (cycle_entails parent loc) (project_cycle_domain hidden opening loc))
  with Not_found | Terms.Contradiction _ -> false
     | Failure msg when msg = "int_of_big_int" -> false

(* The tight opening of the hidden indices of [opening] under [premise],
   validated on the whole premise: on each cell where the absolute values
   have fixed signs the definitions are affine, and every residual row of
   the opening must follow. Defining rows hold identically by construction;
   rows independent of every absolute value are checked once at the root;
   signs entailed by the current cell do not branch. Coverage proved by
   fibres or projection does not give a term, so it gives no opening here. *)
let instance_opening ?lp_count ~premise ~hidden opening loc =
  (* Cap feasible sign cells rather than the static count of absolute values
     so premises that settle early signs still validate. *)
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
    let vars rows = List.fold_left (fun vs w -> VarSet.union vs (fvs_w w)) VarSet.empty rows in
    let pending = VarSet.inter hidden (vars (eq @ leq)) in
    let known = VarSet.diff (vars (parent @ eq @ leq)) hidden in
    let without used rows = List.filter (fun r -> not (List.memq r used)) rows in
    let rec define known pending eq_rem leq_rem defs =
      if VarSet.is_empty pending then Some (List.rev defs, eq_rem, leq_rem) else
      let from_eq = List.find_map (fun row ->
          match VarSet.elements (VarSet.inter pending (fvs_w row)) with
          | [v] -> Some (v,`Eq (snd (cycle_bound v row)),[row],[]) | _ -> None) eq_rem in
      let choice = match from_eq with Some c -> Some c | None ->
        List.find_map (fun v -> try
            let u,used = cycle_abs v known leq_rem in Some (v,`Abs u,[],used)
          with Not_found -> None) (VarSet.elements pending) in
      match choice with
      | None -> None
      | Some (v,d,used_eq,used_leq) ->
        define (VarSet.add v known) (VarSet.remove v pending)
          (without used_eq eq_rem) (without used_leq leq_rem) ((v,d)::defs) in
    match define known pending eq leq [] with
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

(* A constant negative second difference makes every later guard equivalent
   to x >= 2*k*z-k^2 for k>=0, with z'=z-1 and x'=x-2*z+1. On z<=N it
   suffices to take k<=N. Reflecting [0,N] about its midpoint halves the
   number of tangents, using one fresh absolute-value witness per fold. *)
let quadratic_cycle_coordinates guard maps loc =
  let cmp_v = state_cmp_v in
  let sb,g = match maps,cycle_rows guard with
    | [sb],[g] -> sb,g | _ -> raise Not_found in
  let delta row = diff ~cmp_v (subst_w ~cmp_v sb row) row in
  let first = delta g in
  let accel = match delta first with
    | [],c,_ when c </ !/0 -> minus_num c | _ -> raise Not_found in
  sum_w ~cmp_v ([],!/1 // !/2,loc) (mult (!/1 // accel) first), mult (!/(-2) // accel) g

let quadratic_fold witness n z x loc =
  let minus = diff ~cmp_v:state_cmp_v and plus = sum_w ~cmp_v:state_cmp_v in
  let scalar c = [],c,loc in
  let rec fold n z x rows =
    if n =/ !/1 then mult !/(-1) x :: minus (minus (mult !/2 z) (scalar !/1)) x :: rows
    else
      let c = n // !/2 in
      let d = minus z (scalar c) in
      let u = witness d in
      let next = plus (minus x (mult n z)) (scalar (c */ c)) in
      fold c u next (minus d u :: minus (mult !/(-1) d) u :: rows) in
  fold n z x [minus z (scalar n)]

(* Recognize the whole written lift up to row order, positive scaling and
   renaming, and return its tight-opening definitions in dependency order.
   Extra constraints could prevent a fresh opening at the child. *)
let quadratic_fold_defs ~guard maps hidden domain loc =
  try
    let z,x = quadratic_cycle_coordinates guard maps loc in
    let minus = diff ~cmp_v:state_cmp_v and equal = equal_w ~cmp_v:state_cmp_v in
    let actual = List.map normalize_cycle_row (cycle_rows domain) in
    let has rows w = List.exists (equal (normalize_cycle_row w)) rows in
    let remaining = ref hidden and defs = ref [] in
    let witness d =
      let variable v = [v,!/1],!/0,loc in
      let v = List.find (fun v -> let u = variable v in
          has actual (minus d u) && has actual (minus (mult !/(-1) d) u)) (VarSet.elements !remaining) in
      remaining := VarSet.remove v !remaining;
      defs := (v, `Abs d) :: !defs;
      variable v in
    let n = power_num !/2 (!/(VarSet.cardinal hidden)) in
    let expected = List.map normalize_cycle_row (quadratic_fold witness n z x loc) in
    if List.for_all (has actual) expected && List.for_all (has expected) actual
    then Some (List.rev !defs)
    else None
  with Not_found | Terms.Contradiction _ -> None
     | Failure msg when msg = "int_of_big_int" -> None

let replay_quadratic_fold ~guard maps hidden domain loc =
  quadratic_fold_defs ~guard maps hidden domain loc <> None

let cycle_fold_opening ~params ~guard ~fields domain loc =
  try
    let hidden = VarSet.diff (fvs_formula domain) (vars_of_list params) in
    if VarSet.is_empty hidden then None else
    let maps = cycle_maps params fields loc in
    match quadratic_fold_defs ~guard maps hidden domain loc with
    | Some defs -> Some (expand_opening_defs defs)
    | None -> Option.map expand_opening_defs (folded_cycle_defs ~params ~guard maps domain loc)
  with Not_found | Terms.Contradiction _ -> None
     | Failure msg when msg = "int_of_big_int" -> None

(* Check a union of convex cells directly against the constructor. A field
   can use a different cell at its child. Projecting the hidden coordinates
   lets a child choose its own witnesses. *)
let replay_cycle ~params ~guard ~fields domain loc =
  let cmp_v = state_cmp_v in
  let maps = cycle_maps params fields loc in
  let check cells =
    try
      let children = List.map (fun sb -> List.map (fun cell ->
          List.map (fun row -> Leq (expand_w (subst_w ~cmp_v sb row),Cst (0,1),loc))
            (cycle_rows cell)) cells) maps in
      let feasible = map_some (fun cell -> match satisfiable cell with
          | Left _ -> None | Right state -> Some state) cells in
      let entails state goal =
        implies_cnj_charged ~charge:(search_row_charge "replay_cycle.implies") state goal in
      feasible<>[] && List.for_all (fun state ->
          entails state guard && List.for_all (List.exists (entails state)) children)
        feasible
    with Not_found -> false in
  try
    let hidden = VarSet.diff (fvs_formula domain) (vars_of_list params) in
    if VarSet.is_empty hidden then check [domain] else
    let validate cells =
      try linear_cycle_check ~guard maps (List.map cycle_rows cells) loc
      with Not_found -> check cells in
    replay_quadratic_fold ~guard maps hidden domain loc ||
    (try folded_cycle ~params ~guard maps domain loc with Not_found -> false) ||
    validate [domain] ||
    (* A projected face can have larger coefficients than every source atom.
       Keep it in rational arithmetic when it is used only for this proof. *)
    (try linear_cycle_check ~guard maps [project_cycle_domain hidden domain loc] loc
     with Not_found -> validate (project_exists ~vars:hidden domain))
  with Terms.Contradiction _ | Projection_limit -> false
     | Failure msg when msg = "int_of_big_int" -> false

module RateMap = Map.Make (struct type t = num let compare = compare_num end)

let cycle_det (a,b,c) (d,e,f) (g,h,i) =
  a */ (e */ i -/ f */ h) -/ b */ (d */ i -/ f */ g) +/ c */ (d */ h -/ e */ g)

(* Homogenize each caller and take the section T + lambda = 1. The cone
   bounds on both measured axes make this a bounded three-dimensional
   polytope. lambda=0 includes recession directions. A convex norm fits an
   affine cap on the whole section iff it fits at all its vertices. *)
let cycle_radial_vertices ~params ~express ~weight demands loc =
  let public = vars_of_list params and fuel = ref !abd_timeout_count in
  let vertices demand =
    let hidden = VarSet.diff (fvs_formula demand) public in
    let constraints = project_cycle_domain hidden demand loc in
    let rows = List.map (fun w -> let a,b,t,c = express w in
        (a,b,c -/ t),minus_num t) constraints in
    let rows = ((!/0,!/0,!/(-1)),!/0)::((!/0,!/0,!/1),!/1)::rows in
    let rec pairs f = function [] -> () | h::rest -> List.iter (f h) rest; pairs f rest in
    let found = ref [] in
    let rec triples = function
      | [] -> ()
      | ((a,b,c),rhs)::rest ->
        pairs (fun ((d,e,f),rhs2) ((g,h,i),rhs3) ->
            decr fuel; if !fuel<0 then raise Not_found;
            let col1 = a,d,g and col2 = b,e,h and col3 = c,f,i in
            let det = cycle_det col1 col2 col3 in
            if det <>/ !/0 then (
              let rhs = rhs,rhs2,rhs3 in
              let x = cycle_det rhs col2 col3 // det and y = cycle_det col1 rhs col3 // det
              and z = cycle_det col1 col2 rhs // det in
              if List.for_all (fun ((a,b,c),k) -> a*/x +/ b*/y +/ c*/z <=/ k) rows then
                found := (x*/x +/ weight*/y*/y,!/1 -/ z,z)::!found)) rest;
        triples rest in
    triples rows;
    if !found=[] then raise Not_found;
    !found in
  concat_map vertices demands

(* Synthesize a folded disk with a conical cap at zero slack and future
   guard caps at positive slack. The proposal is replayed on every field
   and must supply witnesses for each written caller before publication. *)
let planar_cycle_guard ~exact_only ~params ~guard ~fields ~demands loc =
  let cmp_v = state_cmp_v and zero = Cst (0,1) in
  let row xs c = norm_w ~cmp_v (xs,c,loc) in
  let variable v = row [v,!/1] !/0 in
  let le w = Leq (expand_w w,zero,loc) in
  let equal w = Eq (expand_w w,zero,loc) in
  let neg w = mult !/(-1) w in
  try
    if List.length params<>3 || (demands=[] && not exact_only) then raise Not_found;
    let maps = cycle_maps params fields loc and guards = cycle_rows guard in
    let callers = List.map cycle_rows demands in
    if not (List.for_all (fun rs -> cycle_point rs<>None &&
        List.for_all (cycle_entails rs loc) guards) callers) then raise Not_found;
    let coordinates (vs,_,_) = match List.map (fun p -> cycle_coefficient p vs) params with
      | [x;y;z] -> x,y,z | _ -> raise Not_found in
    let matrix sb = List.map (fun p -> coordinates (VarMap.find p sb)) params in
    let volume = function [x;y;z] -> abs_num (cycle_det x y z) | _ -> raise Not_found in
    let neutral_possible = exact_only && List.exists (fun sb -> volume (matrix sb) =/ !/1) maps in
    let periodic_trace tr = List.exists ((=/) tr) [!/(-2);!/(-1);!/0;!/1;!/2] in
    let plus = sum_w ~cmp_v and minus = diff ~cmp_v in
    let propose sb g =
        (* On a conjugate of (rotation, expanding slack), the determinant
           gives the real rate. The quadratic factor of the characteristic
           polynomial separates the rotating guard from the slack and centre. *)
        let rows = matrix sb in
        let rate = volume rows and trace = match rows with [(a,_,_);(_,b,_);(_,_,c)] ->
            a +/ b +/ c | _ -> raise Not_found in
        let twice = trace -/ rate in
        if rate <=/ !/1 || abs_num twice >=/ !/2 then raise Not_found;
        if exact_only && not neutral_possible && not (periodic_trace twice) then raise Not_found;
        let act = subst_w ~cmp_v sb in
        let once = act g in
        let real = plus (minus (act once) (mult twice once)) g in
        let factor = rate */ rate -/ twice */ rate +/ !/1 in
        let slack = mult (!/(-1) // ((rate -/ !/1) */ factor)) (minus (act real) real) in
        let centre = mult (!/1 // (!/2 -/ twice)) (plus real (mult factor slack)) in
        (match centre with [],_,_ -> () | _ -> raise Not_found);
        let u = plus (minus g centre) slack in
        let cosine = twice // !/2 in
        let sin2 = !/1 -/ cosine */ cosine in
        let scale = cycle_sqrt_upper sin2 in
        let v = mult (!/1 // scale) (minus (act u) (mult cosine u)) in
        let weight = scale */ scale // sin2 in
        let col1 = coordinates u and col2 = coordinates v and col3 = coordinates slack in
        let volume = cycle_det col1 col2 col3 in
        if volume =/ !/0 then raise Not_found;
        let express w =
          let column = coordinates w in
          let a = cycle_det column col2 col3 // volume and b = cycle_det col1 column col3 // volume
          and t = cycle_det col1 col2 column // volume in
          match minus w (plus (mult a u) (plus (mult b v) (mult t slack))) with
          | [],c,_ -> a,b,t,c | _ -> raise Not_found in
        let actions = List.map (fun field ->
            let image base = express (subst_w ~cmp_v field base) in
            let a,b,t,c = image slack in
            if a <>/ !/0 || b <>/ !/0 || c <>/ !/0 || t </ !/1 || (not exact_only && t =/ !/1)
            then raise Not_found;
            let plane w = match image w with a,b,t,c when t =/ !/0 && c =/ !/0 -> a,b
              | _ -> raise Not_found in
            let a,b = plane u and c,d = plane v in
            if a */ a +/ weight */ c */ c <>/ !/1 || b */ b +/ weight */ d */ d <>/ weight ||
               a */ b +/ weight */ c */ d <>/ !/0 then raise Not_found;
            t,(a,b,c,d)) maps in
        let rates = List.map fst actions in
        let push growth w queue =
          let group = try RateMap.find growth queue with Not_found -> [] in
          RateMap.add growth (w::group) queue in
        let advance growth w queue =
          List.fold_left2 (fun q sb r -> push (growth */ r) (subst_w ~cmp_v sb w) q) queue maps rates in
        if exact_only then (
          (* At negative slack, repeated use of an expanding field violates
             g: the measured component stays bounded and the slack diverges.
             For a finite orbit, the least-growth word at each normal gives
             its strongest guard on nonnegative slack. *)
          if List.exists (fun w -> let _,_,t,_ = express w in t >/ !/0) guards then raise Not_found;
          let neutral = map_some (fun (r,m) -> if r =/ !/1 then Some m else None) actions in
          let reflections = List.filter (fun (a,b,c,d) -> a*/d -/ b*/c </ !/0) neutral in
          let moves_forever = List.exists (fun (a,b,c,d) ->
              a*/d -/ b*/c >/ !/0 && not (periodic_trace (a +/ d))) neutral ||
            List.exists (fun (a,b,c,d) -> List.exists (fun (e,f,g,h) ->
                not (periodic_trace (a*/e +/ b*/g +/ c*/f +/ d*/h))) reflections) reflections in
          if moves_forever then (
            (* At each fixed slack the neutral rotation bounds the entire
               plane by the orbit of g. Its only invariant polygon is {0}.
               Every polyhedral typing must therefore lie on the slack axis. *)
            let rows = [u;neg u;v;neg v;neg slack] @ guards in
            if linear_cycle_check ~guard maps [rows] loc
            then Some (equal u :: equal v :: le (neg slack) :: guard) else None)
          else
          let rec close seen rows queue =
            if RateMap.is_empty queue then
              let rows = neg slack :: rows in
              if linear_cycle_check ~guard maps [rows] loc then Some (List.rev_map le rows) else None
            else
              let growth,frontier = RateMap.min_binding queue in
              let add (seen,rows,queue) w =
                let a,b,t,c = express w in
                let key = row (List.map2 (fun p k -> p,k) params [a;b;t // growth]) c in
                if List.exists (equal_w ~cmp_v key) seen then seen,rows,queue else (
                  (* A finite rational planar isometry group has at most
                     twelve elements, including its reflections. *)
                  if List.length seen >= 12 * List.length guards then raise Not_found;
                  key::seen,w::rows,advance growth w queue) in
              let seen,rows,queue = List.fold_left add (seen,rows,RateMap.remove growth queue) frontier in
              close seen rows queue in
          close [] [] (RateMap.singleton (!/1) guards))
        else
        let rate = List.fold_left min_num (List.hd rates) (List.tl rates) in
        let caps = map_some (fun guard ->
            let a,b,t,c = express guard in
            let normal = cycle_sqrt_upper (a */ a +/ b */ b // weight) in
            if normal =/ !/0 then None else (
              if t >/ !/0 || c >/ !/0 then raise Not_found;
              Some (minus_num c,minus_num t,normal))) guards in
        if caps=[] then raise Not_found;
        let requested w = List.for_all (fun rs -> cycle_entails rs loc w) callers in
        if not (requested (neg slack)) then raise Not_found;
        let axes = [u;neg u;v;neg v] in
        let rec box k =
          if k >/ !/max_int // !/2 then raise Not_found;
          if List.for_all (fun axis -> requested (diff ~cmp_v axis (mult k slack))) axes
          then mult ((!/1 +/ weight) */ k) slack else box (!/2 */ k) in
        let cone = box !/1 in
        let bounds growth = cone :: List.map (fun (c,k,normal) ->
            mult (!/1 // normal) (plus (mult (k */ growth) slack) (row [] c))) caps in
        let x0 = Terms.fresh_num_var () and y0 = Terms.fresh_num_var () in
        let absolute v w = List.map (fun side -> le (diff ~cmp_v side (variable v))) [w;neg w] in
        let start = guard @ [le (neg slack)] @ absolute x0 u @ absolute y0 v in
        let rec fold bounds a prevx prevy atoms =
          let z = weight */ a */ a in
          let c = (!/1 -/ z) // (!/1 +/ z) and s = !/2 */ a // (!/1 +/ z) in
          let i = Terms.fresh_num_var () and j = Terms.fresh_num_var () in
          let next = equal (row [i,!/1;prevx,minus_num c;prevy,minus_num (weight */ s)] !/0) ::
                     absolute j (row [prevy,c;prevx,minus_num s] !/0) in
          let atoms = List.rev_append next atoms in
          let cap = row [i,!/1;j,weight */ a] !/0 in
          let terminal = le (row [j,c;i,minus_num s] !/0) ::
              List.map (fun bound -> le (diff ~cmp_v cap bound)) bounds in
          let candidate = List.rev_append atoms terminal in
          if folded_cycle ~params ~guard maps candidate loc then (
            let hidden = VarSet.diff (fvs_formula candidate) (vars_of_list params) in
            let eq,leq,_,_ = split_flatten ~cmp_v candidate in
            if List.for_all (fun caller -> cycle_fibres caller hidden eq leq loc) callers
            then candidate else fold bounds (a // !/2) i j atoms)
          else fold bounds (a // !/2) i j atoms in
        let certificate growth prefix =
          fold (bounds growth) (!/1 // !/2) x0 y0 (List.rev_append (List.map le prefix) (List.rev start)) in
        let vertices = try Some (cycle_radial_vertices ~params ~express ~weight demands loc)
          with Not_found -> None in
        let fits strict growth points = List.for_all (fun (q,t,z) ->
            q =/ !/0 || List.for_all (fun (c,k,n) ->
                let rhs = c */ z +/ k */ growth */ t in
                let lhs = n */ n */ q and bound = rhs */ rhs in
                if strict then lhs </ bound else lhs <=/ bound) caps) points in
        (* Preserve a tight opening on the one-step boundary whenever the
           rational fold can realize it. Strict radial headroom is sufficient. *)
        let first = if (match vertices with Some vs -> fits false rate vs | None -> true)
          then (try Some (certificate rate []) with Failure msg when msg="int_of_big_int" -> None)
          else None in
        match first,vertices with Some _,_ | None,None -> first
        | None,Some points ->
          let fuel = ref !abd_timeout_count in
          let extend growth w queue =
            fuel := !fuel - List.length maps; if !fuel<0 then raise Not_found;
            advance growth w queue in
          let rec visit retained extra queue =
            if RateMap.is_empty queue then (
              (* Every successor already follows from the retained guards. *)
              let exact = guard @ (le (neg slack)::List.rev_map le extra) in
              if linear_cycle_check ~guard maps [cycle_rows exact] loc then Some exact else None)
            else
              let growth,frontier = RateMap.min_binding queue in
              if growth >/ rate && fits true growth points then Some (certificate growth extra) else
              let queue = RateMap.remove growth queue in
              let keep (retained,extra,queue) w =
                if cycle_entails retained loc w then retained,extra,queue
                else if not (requested w) then raise Not_found
                else w::retained,w::extra,extend growth w queue in
              let retained,extra,queue = List.fold_left keep (retained,extra,queue)
                  (unique_sorted ~cmp:(compare_w ~cmp_v) frontier) in
              visit retained extra queue in
          visit (neg slack::guards) [] (List.fold_left (fun q w -> extend !/1 w q) RateMap.empty guards)
    in
    let rec choices = function
      | [] -> None
      | (sb,g)::rest ->
        match (try propose sb g with Not_found -> None
                 | Failure msg when msg="int_of_big_int" -> None) with
        | Some _ as result -> result | None -> choices rest in
    let try_maps sbs = choices (concat_map (fun sb -> List.map (fun g -> sb,g) guards) sbs) in
    (match try_maps maps with Some _ as found -> found | None ->
       let compose a b = VarMap.map (subst_w ~cmp_v a) b in
       let products = concat_map (fun a -> map_some (fun b -> if a==b then None else
           Some (compose a b)) maps) maps in
       match try_maps products with Some _ as found -> found | None ->
       if not neutral_possible then None else
       (* Two neutral reflections can supply the turn while a third field
          supplies the expanding direction required to separate the frame. *)
       let turn sb = match matrix sb with
         | [((a,_,_) as x);((_,b,_) as y);((_,_,c) as z)] ->
           cycle_det x y z =/ !/1 && abs_num (a +/ b +/ c -/ !/1) </ !/2
         | _ -> false in
       let rotations = List.filter turn products in
       let rec expanding = function [] -> None | sb::rest ->
         if volume (matrix sb) <=/ !/1 then expanding rest else
         match try_maps (List.map (compose sb) rotations) with
         | Some _ as found -> found | None -> expanding rest in
       expanding maps)
  with Not_found | Terms.Contradiction _ -> None
     | Failure msg when msg="int_of_big_int" -> None

let exact_planar_cycle_guard ~params ~guard ~fields loc =
  planar_cycle_guard ~exact_only:true ~params ~guard ~fields ~demands:[] loc

let quadratic_caller_guard ~params ~guard ~fields ~demands loc =
  let fuel = ref !abd_timeout_count in
  let spend () = decr fuel; if !fuel<0 then raise Not_found in
  let atom w = Leq (expand_w w,Cst (0,1),loc) in
  try
    let z,x = quadratic_cycle_coordinates guard (cycle_maps params fields loc) loc in
    let u = Terms.fresh_num_var () and v = Terms.fresh_num_var () in
    let link i w = Eq (Lin (1,1,i),expand_w w,loc) in
    let largest = ref !/1 in
    let caller demand =
      let relation = link u z :: link v x :: demand in
      let hidden = VarSet.remove u (VarSet.remove v (fvs_formula relation)) in
      let rows = List.map (fun (vs,c,_) -> cycle_coefficient u vs,cycle_coefficient v vs,c)
          (project_cycle_domain hidden relation loc) in
      (* The axes split even a strip or a whole line into pointed cells.
         Every vertex lies at a pair of boundaries; rays parallel a boundary.
         Evaluate the worst integer tangent at a nearest nonnegative integer. *)
      let boundaries = (!/1,!/0,!/0)::(!/0,!/1,!/0)::rows in
      let feasible z x = List.for_all (fun (a,b,c) -> a*/z +/ b*/x +/ c <=/ !/0) rows in
      let ray z x =
        if (z >/ !/0 || x </ !/0) &&
           List.for_all (fun (a,b,_) -> a*/z +/ b*/x <=/ !/0) rows then raise Not_found in
      let found = ref false in
      let rec pairs = function
        | [] -> ()
        | (a,b,c)::rest ->
          List.iter (fun (d,e,f) ->
              spend ();
              let det = a*/e -/ b*/d in
              if det <>/ !/0 then (
                let z = (b*/f -/ c*/e) // det and x = (c*/d -/ a*/f) // det in
                if feasible z x then (
                  let k = max_num !/0 (floor_num (z +/ !/1 // !/2)) in
                  if x </ !/2 */ k */ z -/ k */ k then raise Not_found;
                  found := true;
                  largest := max_num !largest z))) rest;
          pairs rest in
      pairs boundaries;
      if !found then List.iter (fun (a,b,_) -> ray b (minus_num a); ray (minus_num b) a) boundaries;
      !found in
    let live = List.map caller demands in
    if not (List.mem true live) then raise Not_found;
    let rec horizon n = if n >=/ !largest then n else (spend (); horizon (!/2 */ n)) in
    let fresh _ = [Terms.fresh_num_var (),!/1],!/0,loc in
    Some (List.rev_map atom (quadratic_fold fresh (horizon !/1) z x loc))
  with Not_found | Terms.Contradiction _ -> None
     | Failure msg when msg="int_of_big_int" -> None

let folded_caller_guard ~params ~guard ~fields ~demands loc =
  match planar_cycle_guard ~exact_only:false ~params ~guard ~fields ~demands loc with
  | Some _ as result -> result
  | None -> quadratic_caller_guard ~params ~guard ~fields ~demands loc

(* A guard a.p <= b*t+c with b>0 and c>=0 licenses the cone
   ||p||_infty <= (b/||a||_1)*t. Try both signs of each public coordinate
   as t. Only a cone preserved by every actual field is a usable seed. *)
let caller_cycle_guard ~params ~guard ~fields ~demands loc =
  let cmp_v = state_cmp_v in
  let unique = unique_sorted ~cmp:(compare_w ~cmp_v) in
  let atom w = Leq (expand_w w,Cst (0,1),loc) in
  try
    let states = map_some (fun d -> match satisfiable d with
        | Left _ -> None | Right state -> Some state) demands in
    if states=[] then raise Not_found;
    let guards = cycle_rows guard and maps = cycle_maps params fields loc in
    let covered states rows =
      let atoms = List.map atom rows in List.filter (fun s -> implies_cnj s atoms) states in
    let seed t sign =
      let caps = map_some (fun (vs,c,_) ->
          let b = try minus_num (sign */ List.assoc t vs) with Not_found -> !/0 in
          let norm = List.fold_left (fun a (v,k) -> if v=t then a else a +/ abs_num k) !/0 vs in
          if c >/ !/0 || b </ !/0 || (norm >/ !/0 && b =/ !/0) then raise Not_found;
          if norm =/ !/0 then None else Some (b // norm)) guards in
      let radius = match caps with [] -> raise Not_found | r::rs -> List.fold_left min_num r rs in
      let face v s = norm_w ~cmp_v ([v,s; t,minus_num (sign */ radius)],!/0,loc) in
      let cone = concat_map (fun v -> if v=t then [] else [face v !/1; face v !/(-1)]) params in
      if replay_cycle ~params ~guard ~fields (List.map atom cone) loc then Some cone else None in
    let seeds = concat_map (fun t -> map_some (fun sign ->
        try seed t sign with Not_found -> None) [!/1;!/(-1)]) params in
    if seeds=[] then raise Not_found;
    (* Every convex inductive region already licenses the identity and all
       convex combinations of its field maps. Remove redundant generators
       before unfolding; a stuttering field would otherwise pin F(P) to P. *)
    let identity = varmap_of_assoc (List.map (fun v -> v,([v,!/1],!/0,loc)) params) in
    let redundant target alternatives =
      let weights = List.map (fun sb -> Terms.fresh_num_var (),sb) (identity::alternatives) in
      let weighted coefficient rhs =
        let row = List.map (fun (w,sb) -> w,coefficient sb) weights in
        Eq (expand_w (norm_w ~cmp_v (row,minus_num rhs,loc)),Cst (0,1),loc) in
      let equations = concat_map (fun v ->
          let constant sb = let _,c,_ = VarMap.find v sb in c in
          let entry u sb = let vs,_,_ = VarMap.find v sb in
            try List.assoc u vs with Not_found -> !/0 in
          weighted constant (constant target) :: List.map (fun u ->
              weighted (entry u) (entry u target)) params) params in
      let nonnegative = List.map (fun (w,_) -> Leq (Cst (0,1),Lin (1,1,w),loc)) weights in
      match satisfiable (weighted (fun _ -> !/1) !/1 :: nonnegative @ equations) with
      | Left _ -> false | Right _ -> true in
    let rec extreme kept = function
      | [] -> kept
      | sb::rest -> if redundant sb (List.rev_append kept rest) then extreme kept rest
        else extreme (sb::kept) rest in
    let maps = extreme [] maps in
    let pull rows = unique (concat_map (fun sb -> List.map (subst_w ~cmp_v sb) rows) maps) in
    (* F(P) = guard ∩ pre(P). A verified seed is contained in F(seed).
       Keep exact guards at each prefix. At equal depths try all seeds before
       growing the next level, and charge each generated pullback to the
       existing numerical search budget. *)
    let fuel = ref !abd_timeout_count in
    let advance rows =
      List.iter (fun _ -> fuel := !fuel - List.length rows;
          if !fuel<0 then raise Not_found) maps;
      pull rows in
    let best = ref (0,[]) in
    let rec search prefix level active tails =
      let wanted = List.length active in
      let enough tail =
        let count = List.length (covered active tail) in
        if count > fst !best then best := count,List.rev_append prefix tail;
        count=wanted in
      if tails<>[] && wanted>0 && not (List.exists enough tails) then
        let active = covered active level in
        if List.length active > fst !best then (
          let tails = map_some (fun tail -> let next = advance tail in
              if List.length tail=List.length next &&
                 List.for_all2 (equal_w ~cmp_v) tail next then None else Some next) tails in
          if tails<>[] then search (List.rev_append level prefix) (advance level) active tails) in
    (* An excluded later use or an unrepresentable large coefficient should
       not hide a scheme already found for an earlier caller. *)
    (try search [] guards states (List.map unique seeds)
     with Not_found -> () | Failure msg when msg = "int_of_big_int" -> ());
    let count,rows = !best in
    if count=0 then None else
    let extra = List.filter (fun row -> not (List.exists (equal_w ~cmp_v row) guards)) (unique rows) in
    let extra = List.map atom extra in
    if replay_cycle ~params ~guard ~fields (guard @ extra) loc then Some extra else None
  with Not_found | Terms.Contradiction _ -> None
     | Failure msg when msg = "int_of_big_int" -> None

(* Each component of a guard is an affine function on the public indices.
   The diagonal entries (and 1 for the constant coordinate) suggest rational
   eigenvalues. Verify the projections so a change of basis or a Jordan block
   can only make this proposal unavailable. *)
let spectral_cycle_guard ~params ~guard ~fields loc =
  let cmp_v = state_cmp_v in
  let zero = [],!/0,loc in
  let same = equal_w ~cmp_v and plus = sum_w ~cmp_v in
  let term v = Lin (1,1,v) in
  try
    let maps = cycle_maps params fields loc in
    let project parts sb =
      let eigenvalues = unique_sorted ~cmp:compare_num (!/1 :: List.map (fun v ->
          let vs,_,_ = VarMap.find v sb in
          try List.assoc v vs with Not_found -> !/0) params) in
      concat_map (fun row ->
          let components = map_some (fun rate ->
              let component = List.fold_left (fun p other ->
                  if rate =/ other then p else mult (!/1 // (rate -/ other))
                    (diff ~cmp_v (subst_w ~cmp_v sb p) (mult other p))) row eigenvalues in
              if zero_p component then None else
              if same (subst_w ~cmp_v sb component) (mult rate component)
              then Some component else raise Not_found) eigenvalues in
          if not (same row (List.fold_left plus zero components)) then raise Not_found;
          components) parts in
    let bounds = ref [] and stability = ref [] in
    let cap row =
      let v = Terms.fresh_num_var () in
      bounds := Leq (expand_w row,term v,loc) :: !bounds;
      [v,!/1],!/0,loc in
    let le a b = Leq (expand_w a,expand_w b,loc) in
    let protect row =
      let components = List.fold_left project [row] maps in
      let images component =
        let slope sb =
          let image = subst_w ~cmp_v sb component in
          let vs,c,_ = component and ws,d,_ = image in
          let rate = match vs with
            | [] -> d // c
            | (v,k)::_ -> (try List.assoc v ws with Not_found -> !/0) // k in
          if not (same image (mult rate component)) then raise Not_found;
          rate in
        let rates = List.map slope maps in
        if List.for_all (fun r -> r =/ !/1) rates then (fun _ _ -> component) else
          let upper = cap component in
          let changes_sign = List.exists (fun r -> r </ !/0) rates in
          let reflected = if changes_sign then cap (mult !/(-1) component) else upper in
          let protect_face face opposite =
            if List.exists (fun r -> r >=/ !/0 && r </ !/1) rates then
              bounds := le zero face :: !bounds;
            if List.exists (fun r -> r >/ !/1) rates then
              stability := le face zero :: !stability;
            List.iter (fun r -> if r </ !/0 then
                stability := le (mult (abs_num r) opposite) face :: !stability)
              (unique_sorted ~cmp:compare_num rates) in
          protect_face upper reflected;
          if changes_sign then protect_face reflected upper;
          let rates = Array.of_list rates in
          fun i j ->
            let r = rates.(i) */ rates.(j) in
            if r </ !/0 then mult (abs_num r) reflected else mult r upper in
      let faces = List.map images components in
      (* Check the first observation at its actual indices. After two fields
         only the products of common eigenvalues matter, in either order. *)
      let rec pairs i = function
        | [] -> []
        | _::rest as maps -> List.mapi (fun j _ ->
            le (List.fold_left (fun sum image -> plus sum (image i (i+j))) zero faces) zero)
            maps @ pairs (i+1) rest in
      List.map (fun sb -> le (subst_w ~cmp_v sb row) zero) maps @ pairs 0 maps in
    let entry = concat_map protect (cycle_rows guard) in
    let future = !stability @ entry in
    let domain = guard @ !bounds @ future in
    (* Check the actual field maps against the complete scheme, keeping its
       private caps fixed through each recursive occurrence. *)
    if replay_cycle ~params ~guard ~fields domain loc then Some (!bounds,future) else None
  with Not_found -> None
     | Failure msg when msg = "int_of_big_int" -> None

(* The closed convex hull of two nonempty polyhedra: write x=y+(x-y)
   and scale their constant terms by t and 1-t. Project one coordinate
   at a time. If an explicit hull becomes large, retain both typings in
   the extended disjunctive form below. *)
let cycle_hull ~params left right loc =
  let cmp_v = state_cmp_v in
  let prune phi =
    let rec take kept = function
      | [] -> List.rev kept
      | row::rest ->
        if implies_cnj (satisfiable_exn (List.rev_append kept rest)) [row] then take kept rest
        else take (row::kept) rest in
    take [] phi in
  let left = cycle_rows (prune left) and right = cycle_rows (prune right) in
  let t = Terms.fresh_num_var () and part = List.map (fun _ -> Terms.fresh_num_var ()) params in
  let pieces = varmap_of_assoc (List.combine params part) in
  let lift first (vs,c,lc) =
    let split = List.map (fun (v,k) -> VarMap.find v pieces, (if first then k else minus_num k)) vs in
    if first then norm_w ~cmp_v ((t,c)::split,!/0,lc)
    else norm_w ~cmp_v ((t,minus_num c)::(split @ vs),c,lc) in
  let needs_scale = List.exists (fun (_,c,_) -> c <>/ !/0) (left @ right) in
  let initial = List.map (lift true) left @ List.map (lift false) right in
  let vars,initial = if needs_scale then
      t::part, ([t,!/(-1)],!/0,loc)::([t,!/1],!/(-1),loc)::initial else part,initial in
  prune (List.map (expand_atom false) (project_cycle_rows vars initial loc))

(* The caps have a feasible choice at every public index. A private slack
   above each branch's violations encodes their union with one minimum.
   The common reference keeps that minimum printable in source syntax. *)
let join_cycle_guards ~params ~fields ~old ~guard ~bounds ~future loc =
  let all = guard @ bounds @ future in
  let state = satisfiable_exn all in
  if implies_cnj state old then None else
  let earlier = satisfiable_exn old in
  let hidden = VarSet.diff (fvs_formula all) (vars_of_list params) in
  let public = match project_exists ~vars:hidden all with [p] -> p | _ -> raise Not_found in
  if implies_cnj earlier public then Some all else
  let hull = try
      let hull = cycle_hull ~params old public loc in
      if implies_cnj earlier hull && implies_cnj state hull && replay_cycle ~params ~guard ~fields hull loc
      then Some hull else None
    with Not_found | Terms.Contradiction _ -> None
       | Failure msg when msg = "int_of_big_int" -> None in
  match hull with Some _ -> hull | None ->
  let reference = List.hd params in
  let branch rows =
    let s = Terms.fresh_num_var () in
    let gap = Add [Lin (1,1,s); Lin (-1,1,reference)] in
    let bound a b = Leq (a,Add [b;gap],loc) in
    let atoms = concat_map (function
        | Leq (a,b,_) -> [bound a b]
        | Eq (a,b,_) -> [bound a b; bound b a]
        | _ -> raise Not_found) rows in
    gap,atoms in
  let common,future = List.partition (fun a -> implies_cnj earlier [a]) future in
  let shared = guard @ common in
  let state = satisfiable_exn shared in
  let old = List.filter (fun a -> not (implies_cnj state [a])) old in
  let left,l = branch old and right,r = branch future in
  Some (shared @ bounds @ l @ r @ [Subopti (left,right,loc)])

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
  let coeff v (vs,_,_) = Option.value (List.assoc_opt v vs) ~default:!/0 in
  let without v (vs,c,lc) = List.remove_assoc v vs,c,lc in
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
            if VarSet.subset (fvs_w w) scope then Some (expand_w w) else None)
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
  with Projection_limit | Terms.Contradiction _ -> None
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
  let tighten bounds (vs,c,lc) =
    let strict = try List.assoc slack vs >/ !/0 with Not_found -> false in
    let row = List.remove_assoc slack vs,c,lc in
    let vs,c,_ = if strict then norm_by_lcd row else row in
    let a = try List.assoc result vs with Not_found -> !/0 in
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
      try List.assoc v terms with Not_found -> zero) rows in
  spans 0 (List.map column (VarSet.elements vars)) target

(* Project onto integer coordinates before rounding. In a primitive row
   u+c <= 0, u is an integer linear form. At positive infinitesimal slack
   a positive slack coefficient makes the inequality strict. Rounding each
   such side gives a rational relaxation of the joint integer problem. *)
let integer_tuple_possible ~slack ~coordinates vars facts =
  let visible = VarSet.add slack coordinates in
  let hidden = VarSet.diff vars visible in
  let rounded (vs,c,lc) =
    let strict = try List.assoc slack vs >/ !/0 with Not_found -> false in
    expand_w (round_integer_row ~strict (List.remove_assoc slack vs,c,lc)) in
  let leq w = Leq (rounded w,Cst (0,1),dummy_loc) in
  let neg w = mult !/(-1) w in
  let sides = function
    | Leq_w w -> [leq w]
    | Eq_w w -> [leq w; leq (neg w)]
    | Subopti_w (a,b) -> [Subopti (rounded a,rounded b,dummy_loc)]
    | Opti_w (a,b) ->
      [leq a; leq b; Subopti (rounded (neg a),rounded (neg b),dummy_loc)] in
  List.exists (fun cell ->
      let constraints = concat_map sides (flatten_formula ~cmp_v:compare cell) in
      try ignore (satisfiable_case_exn (fun eqs _ -> integer_equalities_possible eqs) constraints); true
      with Terms.Contradiction _ -> false)
    (project_exists ~vars:hidden facts)

let int_coordinates = VarSet.filter (fun v -> var_sort v = Int_sort)

let sorted_point_possible ~slack state =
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
      | Right state -> sorted_point_possible ~slack state) admissions in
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
      let slope = try List.assoc d vs with Not_found -> !/0 in
      let bound = expand_w (List.remove_assoc d vs,c,lc) in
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
      try realized ~slack:d state
      with Failure msg when msg = "int_of_big_int" ->
        exact := false; true in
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
         let slope = match List.assoc_opt d vs with Some s -> s | None -> !/0 in
         assert (slope >=/ !/0);
         let vs = List.remove_assoc d vs in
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
    | Left _ -> false | Right _ -> true
  else
    let d = Terms.fresh_num_var () in
    let zero = Cst (0, 1) in
    match satisfiable_charged ~charge (encode_cell d cell) with
    | Left _ -> false
    | Right st -> not (implies_cnj_charged ~charge st [Leq (Lin (1, 1, d), zero, dummy_loc)])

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
        (project_exists_charged ~charge ~charge_cases:true ~vars cell.closed)
    else
      let d = Terms.fresh_num_var () in
      map_some (fun phi ->
          match decode_cell d phi with
          | None -> None
          | Some c ->
            if cell_satisfiable_charged ~charge c then Some c else None)
        (project_exists_charged ~charge ~charge_cases:true ~vars (encode_cell d cell)) in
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
    try sign_num (List.assoc key vars) with Not_found -> 0 in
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
  let var v = [v,!/1], !/0, loc in
  let const c = [],c,loc in
  let sub a b = diff ~cmp_v:compare a b in
  let integral (vars,c,_) =
    is_integer_num c && List.for_all (fun (_,a) -> is_integer_num a) vars in
  let bounds v shift phi =
    let row (vars,c,_) =
      let coef = try List.assoc v vars with Not_found -> !/0 in
      if coef =/ !/0 then None else
      let rest = List.remove_assoc v vars,c,loc in
      let vs,c,_ = sub (mult (minus_num !/1 // coef) rest) shift in
      if List.for_all (fun (v,_) -> VarSet.mem v inputs) vs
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
      | Leq_w w when integral w -> w | _ -> raise Not_found in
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
  with Not_found | Terms.Contradiction _ -> []
     | Failure msg when msg = "int_of_big_int" -> []

let holds q avs (eqs, ineqs, optis, suboptis : state) cnj : state =
  let cmp_v = make_cmp q in
  let cmp_w (vars1,_,_) (vars2,_,_) =
    match vars1, vars2 with
    | [], [] -> 0
    | _, [] -> -1
    | [], _ -> 1
    | (v1,_)::_, (v2,_)::_ -> cmp_v v1 v2 in
  let state, _, _, _, _ = solve_scoped ~use_quants:(Fail_viol avs)
      ~eqs ~ineqs ~optis ~suboptis ~cnj ~cmp_v ~cmp_w q.uni_v in
  state

let abductive_holds q ~bvs (eqs, ineqs, optis, suboptis : state) cnj =
  let cmp_v = make_cmp q in
  let cmp_w (vars1,_,_) (vars2,_,_) =
    match vars1, vars2 with
    | [], [] -> 0
    | _, [] -> -1
    | [], _ -> 1
    | (v1,_)::_, (v2,_)::_ -> cmp_v v1 v2 in
  let state, _, _, _, quant_viol_cnj =
    solve_scoped ~use_quants:(Store_viol bvs)
      ~eqs ~ineqs ~optis ~suboptis ~cnj ~cmp_v ~cmp_w q.uni_v in
  state, expand_formula quant_viol_cnj

(* For an affine template with the given coefficient columns and constant,
   eliminate the Farkas multipliers witnessing its validity on a linear cell. *)
let affine_validity ~charge loc columns constant eqs bounds =
  let add_row nonnegative (private_vars, cols, constant, signs) (vs,c,_) =
    let u = Terms.fresh_num_var () in
    let cols = List.fold_left (fun map (v,k) ->
        let xs,b = try VarMap.find v map with Not_found -> [],!/0 in
        VarMap.add v ((u,minus_num k)::xs,b) map) cols vs in
    let signs = if nonnegative then Leq (Cst (0,1), Lin (1,1,u),loc)::signs else signs in
    VarSet.add u private_vars, cols, (u,minus_num c)::constant, signs in
  let initial = VarSet.empty, columns, constant, [] in
  let private_vars, cols, constant, signs = List.fold_left (add_row true)
      (List.fold_left (add_row false) initial (unsubst eqs)) (unsolve bounds) in
  let row (xs,b) = expand_w (norm_w ~cmp_v:compare (xs,b,loc)) in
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
    List.fold_left (fun n (u,k) -> n +/ k */ VarMap.find u values) c vars in
  if VarMap.mem v eqs then
    let n = Some (eval (VarMap.find v eqs)) in n,n
  else
    let lo,hi = try VarMap.find v bounds with Not_found -> affine_empty,affine_empty in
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
  (try ignore (satisfiable_case_charged ~charge ~charge_branch:charge sample facts)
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
    (match coordinate_interval eqs bounds VarMap.empty coordinate with
     | Some lo,Some hi -> add (floor_num hi) (ceiling_num lo)
     | _ -> raise Projection_limit);
    (* Keep visiting the linear cases to cover every interval. *)
    false in
  List.iter (fun phi ->
      let facts = link :: phi in
      let hidden = VarSet.remove coordinate (fvs_formula facts) in
      List.iter (fun cell ->
          try ignore (satisfiable_case_charged ~charge ~charge_branch:charge collect cell)
          with Terms.Contradiction _ -> ())
        (project_exists_charged ~charge ~charge_cases:true ~vars:hidden facts)) formulas;
  List.map expand_cst !points

(* The largest number of rows one check of [separating_guard] may derive.
   In the test suite no check there derives more than 14. Before the
   variable limit below, the checks of [kept_tap] (driver 28) that took 4
   to 16 s each kept over 2,000. *)
let separating_guard_max_rows = 1000

(* Valid affine inequalities on a cell form a polyhedral cone in the
   coefficients of the inequality. Farkas multipliers give its existential
   description. Project them away before comparing the forbidden and live
   cells, so a live cell may keep any one of its points. *)
let separating_guard ~variables ~live ~forbidden ~fuel ~accept loc =
  (* Every solve here is capped. Running out of rows ends the search like
     running out of fuel: no guard is found. *)
  let charge () = charge_guard_rows (row_charge (Some separating_guard_max_rows)) in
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
  let forbidden_cones = concat_map (fun (cnj,_) -> match satisfiable cnj with
      | Left _ -> [] | Right state -> case_cones state) forbidden in
  let live_cones = List.map (fun state -> List.concat (case_cones state)) live in
  let names = List.sort compare (offset :: List.map snd (varmap_to_assoc normal)) in
  let model (eqs,bounds,_,_) =
    let assign values v =
      VarMap.add v (nearest_in_interval (coordinate_interval eqs bounds values v) (!/0)) values in
    let values = List.fold_left assign VarMap.empty names in
    let vs = List.map (fun (v,a) -> v,VarMap.find a values) (varmap_to_assoc normal) in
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
    try f () with Not_found | Projection_limit -> None in
  let single cone = select (satisfiable_exn cone) live_cones in
  match attempt (fun () -> match single (List.concat forbidden_cones) with
      | None -> None | Some w -> accept [w]) with
  | Some _ as answer -> answer
  | None when List.length forbidden_cones <= 1 -> None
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
          let vs = VarMap.fold (fun v a xs -> (a,VarMap.find v point)::xs) normal [offset,!/1] in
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
            max n (VarSet.fold (fun v count -> if VarMap.mem v eqs then count else count+1)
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
  with Projection_limit -> None

(* The fuel of [separating_guard] bounds the number of satisfiability
   checks, and [separating_guard_max_rows] the rows one check may create.
   Eliminating variables from the cones costs more with each dimension of
   the coefficient space: with four guard variables a single check created
   thousands of rows. So over more variables, search for a guard on at
   most three of them, fewest first, all sharing the fuel. The guards found
   in the examples have two variables. *)
let separating_guard_max_variables = 3

let sparse_separating_guard ~variables ~live ~forbidden ~fuel ~accept loc =
  let search variables =
    separating_guard ~variables ~live ~forbidden ~fuel ~accept loc in
  if VarSet.cardinal variables <= separating_guard_max_variables
  then search variables else
    let rec subsets k = function
      | _ when k = 0 -> [[]]
      | [] -> []
      | v::vs -> List.map (fun s -> v::s) (subsets (k-1) vs) @ subsets k vs in
    let vs = VarSet.elements variables in
    let rec of_size k =
      if k > separating_guard_max_variables then None else
        match find_map (fun s -> search (vars_of_list s)) (subsets k vs) with
        | None -> of_size (k+1)
        | guard -> guard in
    of_size 1

let negation_elim q ~bvs ~verif_cns neg_cns =
  (*[* Format.printf "NumS.negation_elim:@\nneg_cns=@ %a@\n%!"
    (pr_line_list "| " pr_formula) (List.map fst neg_cns); *]*)
  (*[* Format.printf "verif_cns=@ %a@\n%!"
    (pr_line_list "| " pr_state) verif_cns; *]*)
  let validated_num d =
    List.fold_left
      (fun count state ->
         try ignore (satisfiable_exn ~state d); count
         with Terms.Contradiction _ -> count + 1)
      0 verif_cns in
  let cmp_v = make_cmp q in
  let cmp_w (vars1,_,_) (vars2,_,_) =
    match vars1, vars2 with
    | [], [] -> 0
    | _, [] -> -1
    | [], _ -> 1
    | (v1,_)::_, (v2,_)::_ -> cmp_v v1 v2 in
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
    VarMap.map expand_w
      (VarMap.filter (fun v _ -> uni_v v) rev_sb) in
  (* The formula will be conjoined to the branches. Note that the
          branch will be non-recursive.  *)
  let public = List.map
      (fun (cnj, loc) ->
         let rev_sb = revert cnj in
         let cnj = List.map (nsubst_atom rev_sb) cnj in
         (*[* Format.printf
           "NumS.negation_elim: rev_sb=%a@\nneg-cnj=%a@\n%!"
           pr_nsubst rev_sb pr_formula cnj; *]*)
         let guard_cnj, cnj = List.partition
             (fun a -> VarSet.exists uni_v (fvs_atom a)) cnj in
         prune_redund ~cmp_v ~cmp_w guard_cnj cnj, loc) neg_cns in
  let res = concat_map (fun (cnj,loc) ->
         let d, _, _ = List.fold_left
             (fun (sel, selN, selS as acc) c ->
                (*[* Format.printf "NumS.negation_elim: try c=@ %a@\n%!"
                  pr_atom c; *]*)
                match c with
                  | Leq (lhs, rhs, lc) ->
                    let w = NumDefs.diff lhs rhs in
                    let k = denom w in
                    let lhs = NumDefs.scale_term ~-k 1 w in
                    let d = [Leq (lhs, Cst (-1, 1), loc)] in
                    let dN = validated_num d
                    and dS = formula_size d in
                    if dN < selN ||
                       dN=selN && dS > selS
                    then (d, dN, dS) else acc
                  | Eq (lhs, rhs, lc) ->
                    let w = NumDefs.diff lhs rhs in
                    let k = denom w in
                    let lhs1 = NumDefs.scale_term ~-k 1 w in
                    let d1 = [Leq (lhs1, Cst (-1, 1), loc)] in
                    let d1N = validated_num d1
                    and d1S = formula_size d1 in
                    let _, selN, selS as acc =
                      if d1N < selN ||
                       d1N=selN && d1S > selS
                      then (d1, d1N, d1S) else acc in
                    if d1N=0 then acc
                    else
                      let lhs2 = NumDefs.scale_term k 1 w in
                      let d2 = [Leq (lhs2, Cst (-1, 1), loc)] in
                      let d2N = validated_num d2
                      and d2S = formula_size d2 in
                      if d2N < selN ||
                       d2N=selN && d2S > selS
                      then (d2, d2N, d2S) else acc
                  | Opti _ -> acc
                  | Subopti (t1, t2, lc) ->
                    let k1 = denom t1 in
                    let lhs1 = NumDefs.scale_term ~-k1 1 t1 in
                    let k2 = denom t2 in
                    let lhs2 = NumDefs.scale_term ~-k2 1 t2 in
                    let d =
                      [Leq (lhs1, Cst (-1, 1), loc);
                       Leq (lhs2, Cst (-1, 1), loc)] in
                    let dN = validated_num d
                    and dS = formula_size d in
                    if dN < selN ||
                       dN=selN && dS > selS
                    then (d, dN, dS) else acc)
             ([], List.length verif_cns, 0) cnj in
         (*[* Format.printf "NumS.negation_elim: selected d=@ %a@\n%!"
           pr_formula d; *]*)
         d) public in
  (*[* Format.printf "NumS.negation_elim:@\nres=@ %a@\n%!"
    pr_formula res; *]*)
  (* A fixed unit gap can eliminate a live fractional instance, and two
     independently chosen sides can eliminate it only in conjunction.
     Retry with one strict separating alternative per forbidden branch. *)
  let excludes formula = List.for_all (fun (bad,_) ->
      match satisfiable (formula @ bad) with Left _ -> true | Right _ -> false) neg_cns in
  if neg_cns = [] || verif_cns = [] || (validated_num res = 0 && excludes res) then res else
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
  try match choose verif_cns [] choices with
    | Some formula -> formula
    | None ->
      let variables = vars_of_map (fun (cnj,_) -> fvs_formula cnj) public in
      let loc = List.fold_left (fun lc (_,next) -> loc_union lc next) dummy_loc neg_cns in
      let accept forms =
        let chosen = List.map (fun w -> Leq (epsilon,w,loc)) forms in
        let has_margin state = match satisfiable ~state chosen with
          | Left _ -> false | Right next -> not (implies_cnj next nonpositive) in
        if List.for_all has_margin verif_cns then specialize chosen 1 else None in
      (match sparse_separating_guard ~variables ~live:verif_cns ~forbidden:neg_cns
               ~fuel:(ref !abd_timeout_count) ~accept loc with
       | Some guard -> guard | None -> res)
  with Not_found -> res | Failure msg when msg = "int_of_big_int" -> res

type subst = (term * loc) VarMap.t

let subst_num_formula sb phi =
  if VarMap.is_empty sb then phi
  else List.map (subst_atom (fun _ _ x->x) sb) phi

let subst_formula sb phi =
  if VarMap.is_empty sb then phi
  else List.map (subst_atom Terms.num_v_unbox sb) phi

(* match q.cmp_v v1 v2 with
  | Left_of -> 1
  | Right_of -> -1
  | Same_params -> compare v2 v1
  | Same_quant -> compare v2 v1
 *)
let separate_subst_aux q ~no_csts ~keep ~bvs ~apply cnj =
  let cmp_v = make_cmp q in
  let cmp_v v1 v2 =
    let c1 = VarSet.mem v1 keep and c2 = VarSet.mem v2 keep in
    if c1 && c2 then cmp_v v1 v2
    else if c1 then 1
    else if c2 then -1
    else cmp_v v1 v2 in
  let cmp_w (vars1,_,_) (vars2,_,_) =
    match vars1, vars2 with
    | [], [] -> 0
    | _, [] -> -1
    | [], _ -> 1
    | (v1,_)::_, (v2,_)::_ -> cmp_v v1 v2 in
  let eqs, _, _, _ =
    solve ~cnj ~cmp_v ~cmp_w q.uni_v in
  let c_eqn, eqs =
    if no_csts
    then partition_map
        (function
          | v, ([], cst, lc) -> Left (cst, (v, lc))
          | eq -> Right eq)
        (varmap_to_assoc eqs)
    else [], varmap_to_assoc eqs in
  let c_eqn =
    collect ~cmp_k:Num.compare_num c_eqn in
  let leq (v1, _) (v2, _) =
    if VarSet.mem v1 keep = VarSet.mem v2 keep then cmp_v v1 v2 >= 0
    else VarSet.mem v2 keep in
  let c_eqs =
    concat_map
      (fun (cst, vars) ->
         let ov, olc = maximum ~leq vars in
         let o = [ov, !/1] in
         map_some
           (fun (cv, lc) ->
              if cv=ov then None else Some (cv, (o, !/0, lc)))
           vars
         @ [ov, ([], cst, olc)])
      c_eqn in
  let rows = c_eqs @ eqs in
  let eqs, retained = List.partition (fun (v, _) -> not (VarSet.mem v keep)) rows in
  let sb, eqs = expand_subst ~cmp_v ~keep ~bvs (varmap_of_assoc eqs) in
  (* The rational pivot is useful for elimination, but it may erase an
     integer variable whose equation constrains the published type. *)
  let sb, held = VarMap.partition (fun v (t, _) ->
      subsort (NumDefs.term_sort t) (var_sort v)) sb in
  let retained = retained @ VarSet.fold (fun v rows ->
      (v, VarMap.find v eqs) :: rows) (varmap_domain held) [] in
  let eqs = VarMap.filter (fun v _ -> not (VarMap.mem v held)) eqs in
  let more = List.map (fun (v, (_, _, lc as w)) ->
      Eq (Lin (1, 1, v), expand_w w, lc)) retained in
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
    let ineqn = List.map (norm_by_lcd % subst_w ~cmp_v eqs) ineqn in
    let optis = List.map (subst_2w ~cmp_v eqs) optis in
    let suboptis = List.map (subst_2w ~cmp_v eqs) suboptis in
    let ineqn = List.filter
        (function [], cst, _ when cst <=/ !/0 -> false | _ -> true)
        ineqn in
    let phi_num = cnj_to_num_formula ([], ineqn, optis, suboptis) in
    (*[* Format.printf "NumS.separate_subst: bvs=%a@ phi=%a@\n%!"
      pr_vars bvs pr_formula phi_num; *]*)
    sb, more @ phi_num
         
(* TODO: move to VarMap-based solutions? *)
let separate_subst q ?(no_csts=false)
    ?(keep=VarSet.empty) ?(bvs=VarSet.empty) ~apply cnj =
  (*[* Format.printf "NumS.separate_subst: keep=%a@ bvs=%a@ cnj=%a@\n%!"
    pr_vars keep pr_vars bvs pr_formula cnj; *]*)
  let sb, phi = (* separate_num_subst *)
    separate_subst_aux q ~no_csts ~keep ~bvs ~apply cnj in
  (*[* Format.printf "NumS.separate_subst: res phi=%a@\n%!"
    pr_formula phi; *]*)
  VarMap.map (fun (t, lc) -> Terms.num t, lc) sb,
  VarMap.map (fun (t,lc) -> t) sb,
  phi

let unexpand_cst lhs rhs loc =
  let unpack = function
    | Cst (i, j) -> [], !/i // !/j
    | Lin _ as t -> [t], !/0
    | Add ts ->
      match List.rev ts with
      | Cst (i, j) :: vars -> vars, !/i // !/j
      | vars -> vars, !/0 in
  let lhs_vars, lhs_cst = unpack lhs in
  let rhs_vars, rhs_cst = unpack rhs in
  let lhs = if lhs_vars = [] then Cst (0, 1) else Add lhs_vars in
  let rhs = if rhs_vars = [] then Cst (0, 1) else Add rhs_vars in
  lhs, rhs, lhs_cst -/ rhs_cst, loc

let expand_of_cst lhs rhs cst =
  let j, k = frac_of_num cst in
  assert (k > 0);
  if j>0 then
    match lhs with
    | Add ts -> Add (ts @ [Cst (j, k)]), rhs
    | t -> Add ([t; Cst (j, k)]), rhs
  else if j<0 then
    match rhs with
    | Add ts -> lhs, Add (ts @ [Cst ((-1)*j, k)])
    | t -> lhs, Add ([t; Cst ((-1)*j, k)])
  else lhs, rhs

let transitive_cl q cnj =
  let cmp_v = make_cmp q in
  let eqs = concat_map
    (function
      | Eq (t1, t2, loc) ->
        [unexpand_cst t1 t2 loc; unexpand_cst t2 t1 loc]
      | _ -> [])
    cnj in
  let ineqs = concat_map
    (function
      | Leq (t1, t2, loc) ->
        [unexpand_cst t1 t2 loc]
      | _ -> [])
    cnj in
  let other = map_some
    (function Eq _ | Leq _ -> None | a -> Some a)
    cnj in
  let eqs = ineq_transitive_cl ~cmp_v eqs in
  let cmp_v v1 v2 = Stdlib.compare v1 v2 in
  let ineqs = ineq_transitive_cl ~cmp_v ineqs in
  let cnj = Hashtbl.fold
      (fun (i,j) (cst, lc) cnj ->
         if i<j then
           let lhs, rhs = expand_of_cst i j cst in
           Eq (lhs, rhs, lc)::cnj else cnj)
      eqs [] in
  let cnj = Hashtbl.fold
      (fun (i,j) (cst, lc) cnj ->
         let lhs, rhs = expand_of_cst i j cst in
         Leq (lhs, rhs, lc)::cnj)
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
      (match List.find_opt (fun (v, _) -> not (VarSet.mem v protected)) vars with
       | Some (v, _) ->
         let _, rhs = extract_v_subst v w in
         let sb = VarMap.singleton v (norm_w ~cmp_v rhs) in
         let subst = subst_w_formula ~cmp_v sb in
         eliminate [] (subst (List.rev_append acc rest))
       | None -> eliminate (Eq_w w :: acc) rest)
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
      | Eq _ | Leq _ -> true
      | Opti _ | Subopti _ -> false) in
  let guard = linear guard in
  if guard = [] || params = [] then None else
  let step = linear step in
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
  with Projection_limit -> None
     | Failure msg when msg = "int_of_big_int" -> None
