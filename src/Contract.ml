(** Checking that inference honors written type schemes as rigid contracts (#468). *)

open Defs
open Terms
open Aux

type outcome =
  | Satisfied
  | Strengthened of Defs.var_name list * Terms.formula
  | Undetermined of string

type refusal_origin =
  | Source
  | Interface of { file : string; annotated : bool }

type verdict = {
  name : string;
  loc : Defs.loc;
  local : bool;
  written : Terms.typ_scheme;
  published : Terms.typ_scheme;
  flexible : bool;
  origin : refusal_origin;
  outcome : outcome;
}

type local_solved = {
  ls_binder_images : (int * Terms.typ) list;
  ls_branch_facts : Terms.formula;
}

type item_solved = {
  published_scheme : Terms.typ_scheme option;
  binder_images : (Defs.var_name * Terms.typ) list;
  locals : ((Defs.loc * string) * local_solved) list;
}

let empty_item_solved = {
  published_scheme = None;
  binder_images = [];
  locals = [];
}

type entailment =
  | Unsat_premise
  | Unimplied of Terms.formula
  | Limit of string

let numeric = map_some (function Terms.A (Num_atom a) -> Some a | _ -> None)
let ordered = map_some (function Terms.A (Order_atom a) -> Some a | _ -> None)
let latticed = map_some (function Terms.A (Lattice_atom a) -> Some a | _ -> None)

(* Combine like summands in linear numeric terms so syntactic checks and
   reported atoms do not show unsimplified [n + -1 + 1]. *)
let linear_of_term t =
  let open Num in
  let exception Nonlinear in
  let rec flat (vars, cst as acc) = function
    | NumDefs.Add sum -> List.fold_left flat acc sum
    | NumDefs.Cst (j, k) -> vars, cst +/ (num_of_int j // num_of_int k)
    | NumDefs.Lin (j, k, v) ->
      let c = num_of_int j // num_of_int k in
      (match List.assoc_opt v vars with
       | Some c' -> (v, c' +/ c) :: List.remove_assoc v vars
       | None -> (v, c) :: vars), cst
    | NumDefs.Mul _ -> raise Nonlinear in
  try
    let vars, cst = flat ([], num_of_int 0) t in
    Some (List.rev (List.filter (fun (_, c) -> sign_num c <> 0) vars), cst)
  with Nonlinear -> None

let term_of_linear (vars, cst) =
  let open Num in
  let summands =
    List.map (fun (v, c) -> let j, k = NumDefs.source_fraction c in NumDefs.Lin (j, k, v)) vars
    @ (if sign_num cst = 0 then []
       else let j, k = NumDefs.source_fraction cst in [NumDefs.Cst (j, k)]) in
  match summands with
  | [] -> NumDefs.Cst (0, 1)
  | [t] -> t
  | ts -> NumDefs.Add ts

let norm_num_term t =
  match linear_of_term t with
  | Some lin -> (try term_of_linear lin with NumDefs.Coefficient_overflow _ -> t)
  | None -> t

let rec norm_num_typ = function
  | TVar _ as t -> t
  | TCons (n, args) -> TCons (n, List.map norm_num_typ args)
  | Fun (a, b) -> Fun (norm_num_typ a, norm_num_typ b)
  | Alien (Num_term t) -> Alien (Num_term (norm_num_term t))
  | Alien _ as t -> t

(* [t <= 0] with a positive coefficient of each variable and no negative
   constant, or [default] where a coefficient does not fit. *)
let leq_of_nonpositive ?default t lc =
  let default = Option.value default ~default:(NumDefs.Leq (t, NumDefs.Cst (0, 1), lc)) in
  match linear_of_term t with
  | Some (vars, cst) ->
    let pos, neg = List.partition (fun (_, c) -> Num.sign_num c > 0) vars in
    let neg_pos = List.map (fun (v, c) -> v, Num.minus_num c) neg in
    let lhs_cst, rhs_cst =
      if Num.sign_num cst >= 0 then cst, Num.num_of_int 0
      else Num.num_of_int 0, Num.minus_num cst in
    (try
       let lhs = term_of_linear (pos, lhs_cst)
       and rhs = term_of_linear (neg_pos, rhs_cst) in
       NumDefs.Leq (lhs, rhs, lc)
     with NumDefs.Coefficient_overflow _ -> default)
  | None -> default

let is_zero_term t =
  match norm_num_term t with
  | NumDefs.Cst (0, _) -> true
  | _ -> false

let norm_num_atom = function
  | Terms.A (Num_atom a) ->
    let n = norm_num_term in
    Terms.A (Num_atom (match a with
        | NumDefs.Eq (t1, t2, lc) -> NumDefs.Eq (n t1, n t2, lc)
        | NumDefs.Leq (t1, t2, lc) -> NumDefs.Leq (n t1, n t2, lc)
        | NumDefs.Opti (t1, t2, lc) ->
          let t1 = n t1 and t2 = n t2 in
          if is_zero_term t1 then leq_of_nonpositive t2 lc
          else if is_zero_term t2 then leq_of_nonpositive t1 lc
          else NumDefs.Opti (t1, t2, lc)
        | NumDefs.Subopti (t1, t2, lc) -> NumDefs.Subopti (n t1, n t2, lc)))
  | Eqty (t1, t2, lc) -> Eqty (norm_num_typ t1, norm_num_typ t2, lc)
  | atom -> atom

let canonical_linear_diff t1 t2 =
  let open Num in
  let neg_term t =
    match linear_of_term t with
    | Some (vs, c) -> Some (List.map (fun (v, k) -> v, minus_num k) vs, minus_num c)
    | None -> None in
  match linear_of_term t1, neg_term t2 with
  | Some (vs1, c1), Some (vs2, c2) ->
    let merged = List.fold_left (fun acc (v, k) ->
        match List.assoc_opt v acc with
        | Some k' -> (v, k' +/ k) :: List.remove_assoc v acc
        | None -> (v, k) :: acc) vs1 vs2 in
    let merged =
      List.filter (fun (_, k) -> sign_num k <> 0) merged
      |> List.sort (fun (v1, _) (v2, _) -> compare v1 v2) in
    Some (merged, c1 +/ c2)
  | _ -> None

let scale_linear factor (vs, c) =
  let open Num in
  List.map (fun (v, k) -> v, k // factor) vs, c // factor

let eq_linear (vs1, c1) (vs2, c2) =
  let open Num in
  c1 =/ c2 && List.length vs1 = List.length vs2
  && List.for_all2 (fun (v1, k1) (v2, k2) -> v1 = v2 && k1 =/ k2) vs1 vs2

let norm_leq_linear (vs, c as lin) =
  let open Num in
  match vs with
  | (_, k) :: _ -> scale_linear (abs_num k) lin
  | [] -> [], if sign_num c < 0 then num_of_int (-1)
              else if sign_num c > 0 then num_of_int 1 else num_of_int 0

let norm_eq_linear (vs, c as lin) =
  let open Num in
  match vs with
  | (_, k) :: _ -> scale_linear k lin
  | [] -> [], if sign_num c = 0 then num_of_int 0 else num_of_int 1

let is_trivial_atom = function
  | Eqty (t1, t2, _) -> t1 = t2
  | Terms.A (Num_atom (NumDefs.Eq (t1, t2, _))) ->
    (match canonical_linear_diff t1 t2 with
     | Some ([], c) -> Num.sign_num c = 0
     | _ -> t1 = t2)
  | Terms.A (Num_atom (NumDefs.Leq (t1, t2, _))) ->
    (match canonical_linear_diff t1 t2 with
     | Some ([], c) -> Num.sign_num c <= 0
     | _ -> t1 = t2)
  | Terms.A (Order_atom (OrderDefs.Eq (t1, t2, _) | OrderDefs.Leq (t1, t2, _))) ->
    t1 = t2
  | Terms.A (Lattice_atom (LatticeDefs.Eq (t1, t2, _) | LatticeDefs.Leq (t1, t2, _))) ->
    t1 = t2
  | _ -> false

let rec canon_typ = function
  | TVar _ as t -> t
  | TCons (n, args) -> TCons (n, List.map canon_typ args)
  | Fun (a, b) -> Fun (canon_typ a, canon_typ b)
  | Alien (Num_term (NumDefs.Lin (1, 1, v))) -> TVar v
  | Alien (Order_term (OrderDefs.OVar v)) -> TVar v
  | Alien (Lattice_term (LatticeDefs.LVar v)) -> TVar v
  | Alien (Num_term t) -> Alien (Num_term (norm_num_term t))
  | Alien _ as t -> t

let same_atom a b =
  eq_atom a b ||
  match a, b with
  | Eqty (a1, a2, _), Eqty (b1, b2, _) ->
    let a1 = canon_typ a1 and a2 = canon_typ a2
    and b1 = canon_typ b1 and b2 = canon_typ b2 in
    (a1 = b1 && a2 = b2) || (a1 = b2 && a2 = b1)
  | Terms.A (Num_atom (NumDefs.Leq (a1, a2, _))),
    Terms.A (Num_atom (NumDefs.Leq (b1, b2, _))) ->
    (match canonical_linear_diff a1 a2, canonical_linear_diff b1 b2 with
     | Some l1, Some l2 -> eq_linear (norm_leq_linear l1) (norm_leq_linear l2)
     | _ -> false)
  | Terms.A (Num_atom (NumDefs.Eq (a1, a2, _))),
    Terms.A (Num_atom (NumDefs.Eq (b1, b2, _))) ->
    (match canonical_linear_diff a1 a2, canonical_linear_diff b1 b2 with
     | Some l1, Some l2 -> eq_linear (norm_eq_linear l1) (norm_eq_linear l2)
     | _ -> false)
  | Terms.A (Num_atom (NumDefs.Subopti (a1, a2, _))),
    Terms.A (Num_atom (NumDefs.Subopti (b1, b2, _)))
  | Terms.A (Num_atom (NumDefs.Opti (a1, a2, _))),
    Terms.A (Num_atom (NumDefs.Opti (b1, b2, _))) ->
    let zero = NumDefs.Cst (0, 1) in
    (* Compare unscaled canonical addend lists so reordered sums like
       [1 + -i] vs [-i + 1] match while scaled extrema like [2 a1] vs [a1]
       still go through the solver (#183). *)
    let same_branch x y =
      match canonical_linear_diff x zero, canonical_linear_diff y zero with
      | Some l1, Some l2 -> eq_linear l1 l2
      | _ -> false in
    (same_branch a1 b1 && same_branch a2 b2)
    || (same_branch a1 b2 && same_branch a2 b1)
  | _ -> false

let unimplied_checked ?(max_rows = 4096) ?(round_int = false) premise goal =
  if goal = [] then Unimplied []
  else
    let premise = List.map norm_num_atom premise in
    let goal = List.map norm_num_atom goal in
    (* Drop tautologies and atoms already present in [premise] before invoking
       Fourier-Motzkin, so identical large polyhedra (e.g. folded_cyclic_value)
       do not hit projection row limits. *)
    let goal =
      List.filter (fun a ->
          not (is_trivial_atom a) && not (List.exists (same_atom a) premise))
        goal in
    if goal = [] then Unimplied []
    else
    try
      match NumLogic.satisfiable ~max_rows (numeric premise) with
      | Left _ -> Unsat_premise
      | Right num_state ->
        let poset = OrderDefs.current_order () in
        match OrderLogic.satisfiable poset (ordered premise) with
        | Left _ -> Unsat_premise
        | Right ord_state ->
          let lposet = LatticeDefs.current_lattice () in
          match LatticeLogic.satisfiable lposet (latticed premise) with
          | Left _ -> Unsat_premise
          | Right lat_state ->
            let implies_atom = function
              | Terms.A (Num_atom a) ->
                NumLogic.implies_cnj ~max_rows num_state [a]
                || (round_int && not (NumDefs.is_nonlinear_atom a)
                    && NumLogic.implies_cnj ~max_rows ~round_int:true num_state [a])
              | Terms.A (Order_atom a) ->
                OrderLogic.implies_cnj poset ord_state [a]
              | Terms.A (Lattice_atom a) ->
                LatticeLogic.implies_cnj lposet lat_state [a]
              | _ -> false in
            Unimplied (List.filter (fun a -> not (implies_atom a)) goal)
    with
    | NumLogic.Projection_limit _ -> Limit "numeric projection limit"
    | NumLogic.Nonlinear_elimination -> Limit "nonlinear elimination limit"
    | NumDefs.Coefficient_overflow _ -> Limit "numeric coefficient overflow"

(* The arguments are now those of one occurrence, so two formal parameters
   can have become equal or differ by a constant. *)
let simplify_package ~premise (hidden, guard, payload) =
  let exception Skip in
  let numeric_atom = function
    | A (Num_atom a) -> not (NumDefs.is_nonlinear_atom a)
    | _ -> false in
  let implies facts atom =
    match unimplied_checked facts [A (Num_atom atom)] with
    | Unimplied [] -> true
    | Unimplied _ -> false
    | Unsat_premise | Limit _ -> raise Skip in
  (* Each step may use the surviving earlier atoms and the untouched
     later ones. In particular two duplicates cannot erase each other. *)
  let pass f atoms =
    let rec loop left = function
      | [] -> List.rev left
      | a :: rest ->
        let facts () = premise @ List.rev_append left rest in
        match f facts a with
        | None -> loop left rest
        | Some b -> loop (b :: left) rest in
    loop [] atoms in
  let settle facts = function
    | A (Num_atom ((NumDefs.Opti (a,b,lc) | Subopti (a,b,lc)) as atom)) as original ->
      let leq a b = match canonical_linear_diff a b with
        | Some ([], c) -> Num.sign_num c <= 0
        | _ -> implies (facts ()) (Leq (a,b,lc)) in
      let replace smaller larger =
        let result = match atom with
          | NumDefs.Subopti _ -> leq_of_nonpositive smaller lc
          | _ ->
            let l, r = NumDefs.leq_zero_sides (norm_num_term larger) in
            if VarSet.is_empty (VarSet.inter (vars_of_list hidden) (NumDefs.fvs_term l))
            then NumDefs.Eq (r,l,lc) else NumDefs.Eq (l,r,lc) in
        Some (A (Num_atom result)) in
      if leq a b then replace a b
      else if leq b a then replace b a
      else Some original
    | a -> Some a in
  let prune facts = function
    | A (Num_atom (NumDefs.Leq _ as a)) when implies (facts ()) a -> None
    | a -> Some a in
  try
    if not (List.for_all numeric_atom guard && List.for_all numeric_atom premise)
    then None else
    let simplified = pass prune (pass settle guard) in
    if simplified = guard then None else Some (hidden, simplified, payload)
  with Skip | NumDefs.Projection_limit _ -> None
     | NumDefs.Coefficient_overflow _ -> None

(* Certify feasibility / counterexamples before declaring [Strengthened],
   so incomplete entailment proofs (order diamonds, integer parity, nonlinear
   products) never produce false missing-atom reports. *)
type feasibility =
  | Feas_sat
  | Feas_unsat
  | Feas_unknown of string

type atom_verdict =
  | Atom_entailed
  | Atom_counterexample
  | Atom_unknown of string

let has_int_var_num atoms =
  VarSet.exists (fun v -> var_sort v = Int_sort) (NumDefs.fvs_formula atoms)

let has_non_lin_or_ext_num atoms =
  List.exists (fun a ->
      NumDefs.is_nonlinear_atom a
      || match a with NumDefs.Opti _ | NumDefs.Subopti _ -> true | _ -> false)
    atoms

let check_num_feasible ~max_rows atoms =
  if atoms = [] then Feas_sat
  else if List.exists NumDefs.is_nonlinear_atom atoms then
    Feas_unknown "nonlinear numeric entailment"
  else
    try
      if not (NumLogic.satisfiable_sorted ~max_rows atoms) then Feas_unsat
      else
        match NumQuery.constant_witness ~max_rows ~integer:false
                (NumDefs.Cst (0, 1)) atoms dummy_loc with
        | Some _ -> Feas_sat
        | None -> Feas_unknown "numeric counterexample search limit"
    with
    | NumLogic.Projection_limit _ -> Feas_unknown "numeric projection limit"
    | NumLogic.Nonlinear_elimination -> Feas_unknown "nonlinear elimination limit"
    | NumDefs.Coefficient_overflow _ ->
      Feas_unknown "numeric coefficient overflow"

let num_has_counterexample ~max_rows w_num a =
  if List.exists NumDefs.is_nonlinear_atom (a :: w_num) then
    Atom_unknown "nonlinear numeric entailment"
  else if not (has_int_var_num (a :: w_num))
       && not (has_non_lin_or_ext_num (a :: w_num)) then
    (* Pure linear rational arithmetic: Fourier-Motzkin [implies_cnj] is complete,
       so a failed implication proof certifies a rational counterexample. *)
    Atom_counterexample
  else
    (* Check one conjunctive violation branch [hi_1 > lo_1 /\ ... /\ hi_m > lo_m]. *)
    let check_branch pairs =
      let is_int (hi, lo, _) =
        subsort (NumDefs.term_sort (NumDefs.diff hi lo)) Int_sort in
      if List.for_all is_int pairs then
        let neg = List.map (fun (hi, lo, lc) ->
            NumDefs.Leq (NumDefs.Add [lo; NumDefs.Cst (1, 1)], hi, lc)) pairs in
        match check_num_feasible ~max_rows (neg @ w_num) with
        | Feas_sat -> Atom_counterexample
        | Feas_unsat -> Atom_entailed
        | Feas_unknown r -> Atom_unknown r
      else
        (* For rational or mixed terms, [lo + 1/k <= hi] is a sound sufficient
           condition for [lo < hi], never for entailment. *)
        let rec try_shifts = function
          | [] -> Atom_unknown "strict numeric counterexample not found"
          | k :: rest ->
            let neg = List.map (fun ((hi, lo, lc) as p) ->
                let eps = if is_int p then NumDefs.Cst (1, 1) else NumDefs.Cst (1, k) in
                NumDefs.Leq (NumDefs.Add [lo; eps], hi, lc)) pairs in
            match check_num_feasible ~max_rows (neg @ w_num) with
            | Feas_sat -> Atom_counterexample
            | Feas_unsat -> try_shifts rest
            | Feas_unknown _ when rest <> [] -> try_shifts rest
            | Feas_unknown r -> Atom_unknown r in
        try_shifts [1; 1024; 1_000_000] in
    let rec check_any unknown = function
      | [] ->
        (match unknown with
         | None -> Atom_entailed
         | Some r -> Atom_unknown r)
      | branch :: rest ->
        match check_branch branch with
        | Atom_counterexample -> Atom_counterexample
        | Atom_entailed -> check_any unknown rest
        | Atom_unknown r ->
          let unknown = match unknown with Some _ -> unknown | None -> Some r in
          check_any unknown rest in
    let branches = NumLogic.atom_violations (fun lc hi lo -> hi, lo, lc) a in
    check_any None branches

let order_has_counterexample w_ord a =
  let poset = OrderDefs.current_order () in
  let n = OrderDefs.poset_size poset in
  if n > 64 then Atom_unknown "order poset exceeds counterexample search limit"
  else
    let check_leq t1 t2 =
      let vals_of t = match OrderDefs.poset_term_const_id poset t with
        | Some id -> [id]
        | None -> List.init n Fun.id in
      let found = ref false in
      List.iter (fun e1 ->
          if not !found then
            List.iter (fun e2 ->
                if not !found && not (OrderDefs.poset_leq_id poset e1 e2) then
                  let extra = [
                    OrderDefs.Eq (t1, OrderDefs.poset_term_of_id poset e1, dummy_loc);
                    OrderDefs.Eq (t2, OrderDefs.poset_term_of_id poset e2, dummy_loc);
                  ] in
                  if OrderLogic.has_finite_model ~force_search:true poset (extra @ w_ord) then
                    found := true)
              (vals_of t2))
        (vals_of t1);
      if !found then Atom_counterexample else Atom_entailed in
    match a with
    | OrderDefs.Leq (t1, t2, _) -> check_leq t1 t2
    | OrderDefs.Eq (t1, t2, _) ->
      match check_leq t1 t2 with
      | Atom_counterexample -> Atom_counterexample
      | Atom_entailed -> check_leq t2 t1
      | Atom_unknown r -> Atom_unknown r

let check_premise_feasible ~max_rows premise =
  let premise = List.map norm_num_atom premise in
  let w_ord = ordered premise and w_lat = latticed premise and w_num = numeric premise in
  let ord_ok =
    if w_ord = [] then true
    else OrderLogic.has_finite_model ~force_search:true (OrderDefs.current_order ()) w_ord in
  if not ord_ok then Feas_unsat
  else
    let lat_ok =
      if w_lat = [] then true
      else Aux.is_right (LatticeLogic.satisfiable (LatticeDefs.current_lattice ()) w_lat) in
    if not lat_ok then Feas_unsat
    else check_num_feasible ~max_rows w_num

let index_var_of_typ = function
  | TVar v
  | Alien (Num_term (NumDefs.Lin (1, 1, v)))
  | Alien (Order_term (OrderDefs.OVar v))
  | Alien (Lattice_term (LatticeDefs.LVar v)) -> Some v
  | _ -> None

let freshening_vars vs =
  let fresh, sb = List.fold_left (fun (vs, sb) v ->
      let w = fresh_var (var_sort v) in
      w :: vs, VarMap.add v w sb) ([], VarMap.empty) vs in
  List.rev fresh, sb

let typ_order_vars ty =
  let seen = ref VarSet.empty and rev = ref [] in
  let add v =
    if not (VarSet.mem v !seen) then (
      seen := VarSet.add v !seen;
      rev := v :: !rev) in
  let rec go = function
    | TVar v -> add v
    | TCons (_, args) -> List.iter go args
    | Fun (a, b) -> go a; go b
    | Alien (Num_term t) -> VarSet.iter add (NumDefs.fvs_term t)
    | Alien (Order_term t) -> VarSet.iter add (OrderDefs.fvs_term t)
    | Alien (Lattice_term t) -> VarSet.iter add (LatticeDefs.fvs_term t) in
  go ty;
  List.rev !rev

let formula_order_vars phi =
  let seen = ref VarSet.empty and rev = ref [] in
  List.iter (fun a ->
      VarSet.iter (fun v ->
          if not (VarSet.mem v !seen) then (
            seen := VarSet.add v !seen;
            rev := v :: !rev)) (fvs_atom a)) phi;
  List.rev !rev

let unique_list xs =
  let seen = ref VarSet.empty and rev = ref [] in
  List.iter (fun v ->
      if not (VarSet.mem v !seen) then (
        seen := VarSet.add v !seen;
        rev := v :: !rev)) xs;
  List.rev !rev

let index_of v xs =
  let rec aux i = function
    | [] -> max_int
    | x :: _ when x = v -> i
    | _ :: tl -> aux (i + 1) tl in
  aux 0 xs

let orient_pair ~w_set ~w_order a b =
  match index_var_of_typ a, index_var_of_typ b with
  | Some u, Some v when VarSet.mem u w_set && VarSet.mem v w_set ->
    if index_of v w_order < index_of u w_order then b, a else a, b
  | None, Some v when VarSet.mem v w_set -> b, a
  | _ -> a, b

let make_eq_atom ~w_set ~w_order a b =
  let a = norm_num_typ a and b = norm_num_typ b in
  if a = b then []
  else
    let a, b = orient_pair ~w_set ~w_order a b in
    if typ_is_numeric a && typ_is_numeric b then
      [Terms.A (Num_atom (NumDefs.Eq (NumLogic.num_of a, NumLogic.num_of b, dummy_loc)))]
    else if typ_is_order a && typ_is_order b then
      [Terms.A (Order_atom (OrderDefs.Eq (OrderLogic.order_of a, OrderLogic.order_of b, dummy_loc)))]
    else if typ_is_lattice a && typ_is_lattice b then
      [Terms.A (Lattice_atom (LatticeDefs.Eq (LatticeLogic.lattice_of a, LatticeLogic.lattice_of b, dummy_loc)))]
    else
      [Eqty (a, b, dummy_loc)]

(* The definition that an equation gives to a variable in [private_set]: a
   numeric one with coefficient ±1, or an order or lattice one that is a side
   of the equation. *)
let linear_definition private_set = function
  | Terms.A (Num_atom (NumDefs.Eq (t1, t2, _))) ->
    (match linear_of_term (NumDefs.Add [t1; NumDefs.scale_term (-1) 1 t2]) with
     | None -> None
     | Some (vars, cst) ->
       List.find_map (fun (v, c) ->
           if not (VarSet.mem v private_set)
              || not (Num.eq_num (Num.abs_num c) (Num.num_of_int 1)) then None
           else
             let rest = List.remove_assoc v vars in
             let sign = Num.minus_num c in
             let rhs_lin =
               List.map (fun (u, k) -> u, Num.mult_num sign k) rest,
               Num.mult_num sign cst in
             (try
                let rhs = term_of_linear rhs_lin in
                if not (VarSet.mem v (NumDefs.fvs_term rhs))
                   && subsort (NumDefs.term_sort rhs) (var_sort v)
                then Some (v, Alien (Num_term rhs))
                else None
              with NumDefs.Coefficient_overflow _ -> None)) vars)
  | _ -> None

let direct_definition private_set = function
  | Terms.A (Order_atom (OrderDefs.Eq (OrderDefs.OVar v, t, _)))
    when VarSet.mem v private_set && not (VarSet.mem v (OrderDefs.fvs_term t)) ->
    Some (v, Alien (Order_term t))
  | Terms.A (Order_atom (OrderDefs.Eq (t, OrderDefs.OVar v, _)))
    when VarSet.mem v private_set && not (VarSet.mem v (OrderDefs.fvs_term t)) ->
    Some (v, Alien (Order_term t))
  | Terms.A (Lattice_atom (LatticeDefs.Eq (LatticeDefs.LVar v, t, _)))
    when VarSet.mem v private_set && not (VarSet.mem v (LatticeDefs.fvs_term t)) ->
    Some (v, Alien (Lattice_term t))
  | Terms.A (Lattice_atom (LatticeDefs.Eq (t, LatticeDefs.LVar v, _)))
    when VarSet.mem v private_set && not (VarSet.mem v (LatticeDefs.fvs_term t)) ->
    Some (v, Alien (Lattice_term t))
  | _ -> None

(* Eliminate any private numeric variable defined linearly with coefficient ±1. *)
let elim_linear_private ~private_set atoms =
  let rec loop rem_priv atoms =
    match List.find_map (linear_definition rem_priv) atoms with
    | None -> rem_priv, atoms
    | Some (v, rhs) ->
      let sb = VarMap.singleton v (rhs, dummy_loc) in
      let atoms = List.filter_map (fun a ->
          let a' = norm_num_atom (subst_atom sb a) in
          match a' with
          | Terms.A (Num_atom (NumDefs.Eq (t1, t2, _))) when t1 = t2 -> None
          | _ -> Some a') atoms in
      loop (VarSet.remove v rem_priv) atoms in
  loop private_set atoms

(* Eliminate any private order or lattice variable given by a direct equation. *)
let elim_direct_ord_lat ~private_set atoms =
  let rec loop rem_priv atoms =
    match List.find_map (direct_definition rem_priv) atoms with
    | None -> rem_priv, atoms
    | Some (v, rhs) ->
      let sb = VarMap.singleton v (rhs, dummy_loc) in
      let atoms = List.filter_map (fun a ->
          let a' = subst_atom sb a in
          match a' with
          | Terms.A (Order_atom (OrderDefs.Eq (t1, t2, _))) when t1 = t2 -> None
          | Terms.A (Lattice_atom (LatticeDefs.Eq (t1, t2, _))) when t1 = t2 -> None
          | _ -> Some a') atoms in
      loop (VarSet.remove v rem_priv) atoms in
  loop private_set atoms

let is_extremum = function
  | NumDefs.Opti _ | NumDefs.Subopti _ -> true
  | NumDefs.Eq _ | NumDefs.Leq _ -> false

let dedup_atoms atoms =
  List.fold_left (fun acc a ->
      if List.exists (same_atom a) acc then acc else a :: acc) [] atoms
  |> List.rev

exception Undecided

(* The inequality [sum c_i v_i + cst <= 0] with integer coefficients that have
   no common factor. Over integers the constant is rounded, which loses no
   solution. [exact] says that it was not. *)
let integer_row (vars, cst) =
  let open Num in
  let vars, cst, () = NumLogic.norm_by_gcd (NumLogic.norm_by_lcd (vars, cst, ())) in
  let rounded = if List.for_all (fun (v, _) -> var_sort v = Int_sort) vars
    then ceiling_num cst else cst in
  vars, rounded, rounded =/ cst

(* What is left to show for [chosen] and [inner] to have values that meet every
   clause, whatever values that meet [facts] the other variables take. A clause
   is an atom with its premise. A value of an [inner] variable may depend on all
   the others, and that of a [chosen] one on all but [later].

   Each variable is eliminated only by a step that leaves it a value: an
   equation defines it, or each of its lower bounds is paired with each of its
   upper bounds. An integer has to fit between them. For [x <= a v] and
   [b v <= y] over the integers, one does where [(a-1) (b-1) <= a y - b x]
   (the dark shadow of the Omega test), and with [a] or [b] equal to 1 only
   there. The answer has the clauses left that [facts] do not prove. Where they
   hold, the values exist. It is [None] whenever such a step is missing or a
   solver stops at a limit. *)
let eliminate_witnesses ?(entails = fun premise goal -> unimplied_checked ~round_int:true premise goal)
    ~facts ~chosen ~inner ~later clauses =
  let open Num in
  let zero = num_of_int 0 and one = num_of_int 1 in
  let proved (prem, a) =
    match entails (prem @ facts) [a] with
    | Unimplied rest -> rest = []
    | Unsat_premise -> true
    | Limit _ -> false in
  (* The clauses that [facts] leave to show, each once. *)
  let unproved clauses =
    let repeats (prem, a) (prem', a') =
      same_atom a a' && List.equal same_atom prem prem' in
    List.rev (List.fold_left (fun acc clause ->
        if proved clause || List.exists (repeats clause) acc then acc
        else clause :: acc) [] clauses) in
  let mentions vs a = not (VarSet.disjoint vs (fvs_atom a)) in
  let difference t1 t2 = NumDefs.Add [t1; NumDefs.scale_term (-1) 1 t2] in
  (* An equation between integers gets integer coefficients that have no common
     factor, which shows the ones that are 1. *)
  let norm a = match norm_num_atom a with
    | Terms.A (Num_atom (NumDefs.Eq (t1, t2, loc))) as a ->
      (match linear_of_term (difference t1 t2) with
       | Some (vars, _ as row) when List.for_all (fun (v, _) -> var_sort v = Int_sort) vars ->
         let vars, cst, exact = integer_row row in
         if exact then
           Terms.A (Num_atom (NumDefs.Eq (term_of_linear (vars, cst), NumDefs.Cst (0, 1), loc)))
         else a
       | _ -> a)
    | a -> a in
  (* A step of Euclid's algorithm on an equation between integers: [a v + b w]
     takes the values of [a v + (b - q a) w], where [v] stands for [v + q w].
     The steps reach a coefficient 1 where the [inner] ones have no common
     factor. Any other equation is left alone: its steps could undo these. *)
  let reduction inner = function
    | [], Terms.A (Num_atom (NumDefs.Eq (t1, t2, _))) ->
      Option.bind (linear_of_term (difference t1 t2)) (fun row ->
          let vars, _, exact = integer_row row in
          let mine = List.filter (fun (v, _) -> VarSet.mem v inner) vars in
          let coprime = match mine, NumLogic.norm_by_gcd (mine, zero, ()) with
            | (_, c) :: _, ((_, c') :: _, _, ()) -> c =/ c'
            | _ -> false in
          let by_size (_, a) (_, b) = compare_num (abs_num a) (abs_num b) in
          match List.sort by_size mine with
          | (v, a) :: (w, b) :: _
            when exact && coprime && List.for_all (fun (v, _) -> var_sort v = Int_sort) vars ->
            let t = term_of_linear ([v, one; w, minus_num (floor_num (b // a))], zero) in
            Some (VarMap.singleton v (Alien (Num_term t), dummy_loc))
          | _ -> None)
    | _ -> None in
  let rec define chosen inner clauses =
    let definition = List.find_map (function
        | [], a ->
          let find vs = match linear_definition vs a with
            | None -> direct_definition vs a
            | found -> found in
          (match find inner with
           | None -> Option.bind (find chosen) (fun (v, t) ->
               if VarSet.disjoint later (fvs_typ t) then Some (v, t) else None)
           | found -> found)
        | _ -> None) clauses in
    match definition with
    | None ->
      (match List.find_map (reduction inner) clauses with
       | None -> chosen, inner, clauses
       | Some sb ->
         define chosen inner (unproved (List.map (fun (prem, a) ->
             List.map norm_num_atom (subst_formula sb prem),
             norm (subst_atom sb a)) clauses)))
    | Some (v, t) ->
      let subst norm phi = List.map norm
          (subst_formula (VarMap.singleton v (t, dummy_loc)) phi) in
      (* A chosen variable depends on what its definition mentions. *)
      let inherited = if VarSet.mem v chosen then VarSet.inter inner (fvs_typ t)
        else VarSet.empty in
      define (VarSet.remove v (VarSet.union chosen inherited))
        (VarSet.remove v (VarSet.diff inner inherited))
        (unproved (List.concat_map (fun (prem, a) ->
             List.map (fun a -> subst norm_num_atom prem, a) (subst norm [a])) clauses)) in
  let row t = match linear_of_term t with
    | None -> raise Undecided
    | Some row -> integer_row row in
  let nonpositive t =
    norm_num_atom (Terms.A (Num_atom (NumDefs.Leq (t, NumDefs.Cst (0, 1), dummy_loc)))) in
  let eliminate clauses v =
    let on_v, rest = List.partition (fun (_, a) -> VarSet.mem v (fvs_atom a)) clauses in
    if on_v = [] then clauses
    (* The variable could also falsify the premise. *)
    else if List.exists (fun (prem, _) -> VarSet.mem v (fvs_formula prem)) clauses
    then raise Undecided
    else
      let extrema, bounds = List.partition_map (function
          | prem, Terms.A (Num_atom (NumDefs.Opti (a, b, _))) ->
            Either.Left [prem, row a; prem, row b]
          | prem, Terms.A (Num_atom (NumDefs.Leq (a, b, _))) ->
            Either.Right [prem, row (difference a b)]
          | prem, Terms.A (Num_atom (NumDefs.Eq (a, b, _))) ->
            Either.Right [prem, row (difference a b); prem, row (difference b a)]
          | _ -> raise Undecided) on_v in
      let coefficient (_, (vars, _, _)) =
        Option.value ~default:zero (List.assoc_opt v vars) in
      let extremum = List.concat extrema in
      (* The variable can cancel out of a bound, which then stays to be shown. *)
      let free, bounds = List.partition (fun r -> coefficient r =/ zero)
          (List.concat bounds) in
      let is_lower r = coefficient r </ zero in
      let integral (_, (vars, _, _)) =
        List.for_all (fun (w, _) -> var_sort w = Int_sort) vars in
      let lower, upper = List.partition is_lower (extremum @ bounds) in
      (* The least of the upper bounds, or the greatest of the lower ones, is a
         value for the variable where nothing else bounds it on that side. *)
      (match extrema with
       | [] -> ()
       | [[_, (_, _, exact1) as r1; _, (_, _, exact2) as r2]]
         when exact1 && exact2 && coefficient r1 =/ coefficient r2
              && (var_sort v <> Int_sort || integral r1 && integral r2)
              && abs_num (coefficient r1) =/ one
              && List.for_all (fun r -> is_lower r <> is_lower r1) bounds -> ()
       | _ -> raise Undecided);
      let pair (prem1, (vars1, cst1, _) as l) (prem2, (vars2, cst2, _) as u) =
        let a = abs_num (coefficient l) and b = coefficient u in
        let margin =
          if var_sort v <> Int_sort then zero
          else if integral l && integral u then (a -/ one) */ (b -/ one)
          else raise Undecided in
        let scale c = List.map (fun (w, d) -> w, c */ d) in
        let sum = term_of_linear
            (scale b vars1 @ scale a vars2, b */ cst1 +/ a */ cst2 +/ margin) in
        let prem = dedup_atoms (prem1 @ prem2) in
        let shadow = prem, nonpositive sum in
        (* Here [v] stands for the least integer that meets the lower bound. *)
        let least_fits () =
          let bound c (vars, cst) = nonpositive (term_of_linear (scale c vars, cst)) in
          proved (bound one (vars1, cst1)
                  :: bound (minus_num one) (vars1, one -/ a -/ cst1) :: prem,
                  bound one (vars2, cst2)) in
        if margin >/ zero && not (proved shadow) && least_fits () then None
        else Some shadow in
      if List.compare_length_with lower 32 > 0 || List.compare_length_with upper 32 > 0
      then raise Undecided;
      let free = List.map (fun (prem, (vars, cst, _)) ->
          prem, nonpositive (term_of_linear (vars, cst))) free in
      unproved (free @ List.concat_map (fun l -> List.filter_map (pair l) upper) lower) @ rest in
  try
    let chosen, inner, clauses = define chosen inner
        (unproved (List.map (fun (prem, a) ->
             List.map norm_num_atom prem, norm a) clauses)) in
    let clauses = List.fold_left eliminate clauses (VarSet.elements inner) in
    if List.exists (fun (prem, a) ->
        mentions chosen a && not (VarSet.disjoint later (fvs_formula (a :: prem)))) clauses
    then raise Undecided;
    Some (List.fold_left eliminate clauses (VarSet.elements chosen))
  with Undecided | NumDefs.Coefficient_overflow _ -> None

let has_witnesses ?entails ~facts ~chosen ~inner ~later clauses =
  eliminate_witnesses ?entails ~facts ~chosen ~inner ~later clauses = Some []

(* [0 <= n] for the row [-n <= 0] that the elimination gives. *)
let with_positive_sides = function
  | Terms.A (Num_atom (NumDefs.Leq (t1, t2, lc) as a)) as atom ->
    (match NumDefs.Add [t1; NumDefs.scale_term (-1) 1 t2] with
     | t -> Terms.A (Num_atom (leq_of_nonpositive ~default:a t lc))
     | exception NumDefs.Coefficient_overflow _ -> atom)
  | a -> a

(* The dark shadow can ask for more than a value needs, so the atoms have to
   prove what the elimination leaves. *)
let project ~inner atoms =
  match eliminate_witnesses ~facts:[] ~chosen:VarSet.empty ~inner ~later:VarSet.empty
          (List.map (fun a -> [], a) atoms) with
  | None -> None
  | Some clauses ->
    let left = List.map snd clauses in
    match unimplied_checked ~round_int:true atoms left with
    | Unimplied [] | Unsat_premise -> Some (List.map with_positive_sides left)
    | Unimplied _ | Limit _ -> None

(* Whether integers for the [inner] variables exist wherever rational ones do,
   at integer values of the other variables. Each side of an atom has to be a
   sum of integers where [inner] enters as [v], [-v] or [v - w]. Such bounds on
   [inner] form a network, whose vertices are integral. An extremum picks one
   of its sides, so that every choice of sides leaves such a network. *)
let integral_bounds ~inner atoms =
  let open Num in
  let row t = match linear_of_term t with
    | None -> false
    | Some row ->
      let vars, _, exact = integer_row row in
      exact && List.for_all (fun (v, _) -> var_sort v = Int_sort) vars
      && (match List.filter (fun (v, _) -> VarSet.mem v inner) vars with
          | [] -> true
          | [_, c] -> abs_num c =/ num_of_int 1
          | [_, c; _, d] -> abs_num c =/ num_of_int 1 && c +/ d =/ num_of_int 0
          | _ -> false) in
  List.for_all (function
      | Terms.A (Num_atom (NumDefs.Eq (t1, t2, _) | NumDefs.Leq (t1, t2, _))) ->
        row (NumDefs.Add [t1; NumDefs.scale_term (-1) 1 t2])
      | Terms.A (Num_atom (NumDefs.Opti (t1, t2, _) | NumDefs.Subopti (t1, t2, _))) ->
        row t1 && row t2
      | _ -> false) atoms

let lacks_raw_inner ?(binder_images = []) ?ex_pairs ~ambient
    ~written:(w_vs, w_phi, w_ty) ~published:(s_vs, s_phi, s_ty) () =
  if binder_images = [] && (w_vs, w_phi, w_ty) = (s_vs, s_phi, s_ty) then
    let id_sb = List.fold_left (fun acc v -> VarMap.add v (TVar v, dummy_loc) acc)
        VarMap.empty s_vs in
    Satisfied, id_sb, w_phi
  else
  let w_order = unique_list (w_vs @ typ_order_vars w_ty @ formula_order_vars w_phi) in
  let w_set = vars_of_list w_order in
  let premise_all = ambient @ w_phi in
  let w_all_vars = VarSet.union w_set (fvs_formula premise_all) in
  match Terms.unify ~use_quants:false empty_q premise_all with
  | exception Contradiction _ -> Satisfied, VarMap.empty, []
  | w_sep ->
    if List.exists (function CFalse _ -> true | _ -> false) w_sep.cnj_so then
      Satisfied, VarMap.empty, []
    else
      let w_typ_sb = w_sep.cnj_typ in
      let w_num = w_sep.cnj_num
      and w_ord = w_sep.cnj_ord
      and w_lat = w_sep.cnj_lat in
      let w_premise_atoms =
        List.map (fun a -> Terms.A (Num_atom a)) w_num
        @ List.map (fun a -> Terms.A (Order_atom a)) w_ord
        @ List.map (fun a -> Terms.A (Lattice_atom a)) w_lat in
      let s_vs_f, ren_s = freshening_vars s_vs in
      let s_set = vars_of_list s_vs_f in
      let s_phi' = hvsubst_formula ren_s s_phi in
      let s_ty' = hvsubst_typ ren_s s_ty in
      let binder_images' =
        List.map (fun (w, t) -> w, hvsubst_typ ren_s t) binder_images in
      let sigma_s = ref VarMap.empty in
      let eq_reqs = ref [] in
      let pending_params = ref [] in
      let rec match_pair a b =
        let a = norm_num_typ (subst_typ !sigma_s a)
        and b = norm_num_typ (subst_typ w_typ_sb b) in
        if a = b then ()
        else match a, b with
          | Fun (a1, a2), Fun (b1, b2) ->
            match_pair a1 b1; match_pair a2 b2
          | TCons (c1, args1), TCons (c2, args2)
            when c1 = c2 && List.length args1 = List.length args2 ->
            List.iter2 match_pair args1 args2
          | TCons (Extype _ as c1, args1), TCons (Extype _ as c2, args2)
            when c1 <> c2 && ex_pairs <> None ->
            let pairs = Option.get ex_pairs in
            pairs := (TCons (c1, args1), TCons (c2, args2)) :: !pairs;
            pending_params := !pending_params @ [args1, args2]
          | _ ->
            (match index_var_of_typ a with
             | Some s when VarSet.mem s s_set
                           && not (VarSet.mem s (fvs_typ b))
                           && typ_fits_sort b (var_sort s) ->
               sigma_s := update_one_sb s (b, dummy_loc) !sigma_s
             | _ ->
               eq_reqs := !eq_reqs @ make_eq_atom ~w_set ~w_order a b) in
      (* Match the type first so argument/earlier written binders bind published
         variables in written type order (e.g. [m] before [k] in [bad]), then
         process [binder_images] for guard-only binders and specializations. *)
      match_pair s_ty' w_ty;
      let bare_imgs, compound_imgs =
        List.partition (fun (_, t) ->
            match index_var_of_typ t with
            | Some s -> VarSet.mem s s_set
            | None -> false) binder_images' in
      let by_w_order (w1, _) (w2, _) =
        compare (index_of w1 w_order) (index_of w2 w_order) in
      List.iter (fun (w, t) -> match_pair t (TVar w)) (List.sort by_w_order bare_imgs);
      List.iter (fun (w, t) -> match_pair t (TVar w)) (List.sort by_w_order compound_imgs);
      (* Package parameters are ordered by variable name, not by role, so
         they bind only the published variables that the rest of the type
         left unmatched (e.g. [∀n[n ≤ 0]. ∃k[n ≤ k]. ...]). *)
      List.iter (fun (args1, args2) ->
          let args1 = List.map (fun x -> norm_num_typ (subst_typ !sigma_s x)) args1
          and args2 = List.map (fun y -> norm_num_typ (subst_typ w_typ_sb y)) args2 in
          if List.length args1 = List.length args2
             && List.for_all2 (fun x y ->
                 let sx = typ_sort x and sy = typ_sort y in
                 sx = sy || (is_numeric_sort sx && is_numeric_sort sy)) args1 args2
          then
            List.iter2 (fun x y ->
                match index_var_of_typ (norm_num_typ (subst_typ !sigma_s x)) with
                | Some s when VarSet.mem s s_set && not (VarMap.mem s !sigma_s)
                              && not (VarSet.mem s (fvs_typ y))
                              && typ_fits_sort y (var_sort s) ->
                  sigma_s := update_one_sb s (y, dummy_loc) !sigma_s
                | _ -> ()) args1 args2) !pending_params;
      let apply_sigma atoms =
        List.map (fun a -> norm_num_atom (subst_atom !sigma_s a)) atoms in
      Option.iter (fun pairs ->
          pairs := List.rev_map (fun (a, b) ->
              norm_num_typ (subst_typ !sigma_s a),
              norm_num_typ (subst_typ w_typ_sb b)) !pairs) ex_pairs;
      let match_reqs = apply_sigma !eq_reqs in
      let phi_reqs = apply_sigma s_phi' in
      let sigma_orig =
        List.fold_left (fun acc s ->
            match VarMap.find_opt s ren_s with
            | None -> acc
            | Some sf ->
              let t = subst_typ !sigma_s (TVar sf) in
              VarMap.add s (t, dummy_loc) acc)
          VarMap.empty s_vs in
      (* Decompose type equalities under the written type substitution so mixed
         equations like [a = Integer m] reduce to index checks. *)
      let decompose_type_eqs atoms =
        let type_missing = ref [] and index_extra = ref [] in
        let rec check_eq orig_a orig_b t1 t2 =
          let t1 = norm_num_typ t1 and t2 = norm_num_typ t2 in
          if t1 = t2 then ()
          else match t1, t2 with
            | Fun (a1, a2), Fun (b1, b2) ->
              check_eq a1 b1 a1 b1; check_eq a2 b2 a2 b2
            | TCons (c1, args1), TCons (c2, args2)
              when c1 = c2 && List.length args1 = List.length args2 ->
              List.iter2 (fun x y -> check_eq x y x y) args1 args2
            | _ when typ_is_numeric t1 && typ_is_numeric t2 ->
              index_extra := !index_extra @ make_eq_atom ~w_set ~w_order t1 t2
            | _ when typ_is_order t1 && typ_is_order t2 ->
              index_extra := !index_extra @ make_eq_atom ~w_set ~w_order t1 t2
            | _ when typ_is_lattice t1 && typ_is_lattice t2 ->
              index_extra := !index_extra @ make_eq_atom ~w_set ~w_order t1 t2
            | _ ->
              let oa, ob = orient_pair ~w_set ~w_order orig_a orig_b in
              type_missing := Eqty (oa, ob, dummy_loc) :: !type_missing in
        let other = List.filter_map (function
            | Eqty (t1, t2, _) ->
              check_eq t1 t2 (subst_typ w_typ_sb t1) (subst_typ w_typ_sb t2);
              None
            | CFalse _ as a ->
              type_missing := a :: !type_missing;
              None
            | a -> Some a) atoms in
        List.rev !type_missing, other @ !index_extra in
      let type_phi, idx_phi = decompose_type_eqs phi_reqs in
      let type_match, idx_match = decompose_type_eqs match_reqs in
      let type_reqs = dedup_atoms (type_phi @ type_match) in
      (* Share witness renaming across type equations and index constraints so
         an index exposed by type specialization (e.g. [a = Num y /\ 0 <= y]) is
         neither renamed independently nor projected away as unconstrained. *)
      let exposed_in_type = VarSet.inter s_set (fvs_formula type_reqs) in
      let exposed_ren, exposed_vars =
        if VarSet.is_empty exposed_in_type then VarMap.empty, []
        else
          let _, ren, rev_ws =
            VarSet.fold (fun v (used, sb, acc) ->
                let w = next_var used (var_sort v) in
                VarSet.add w used, VarMap.add v w sb, w :: acc)
              exposed_in_type (w_all_vars, VarMap.empty, []) in
          ren, List.rev rev_ws in
      let apply_exposed_formula atoms =
        if VarMap.is_empty exposed_ren then atoms
        else hvsubst_formula exposed_ren atoms in
      let sigma_orig =
        if VarMap.is_empty exposed_ren then sigma_orig
        else VarMap.map (fun (t, lc) -> hvsubst_typ exposed_ren t, lc) sigma_orig in
      let type_reqs = apply_exposed_formula type_reqs in
      (* Track origin (`Phi vs `Match) for pruning match equations before
         precondition atoms. *)
      let tagged_idx =
        List.map (fun a -> `Phi, a) (apply_exposed_formula idx_phi)
        @ List.map (fun a -> `Match, a) (apply_exposed_formula idx_match) in
      let all_idx = List.map snd tagged_idx in
      let rem_priv = VarSet.inter s_set (fvs_formula all_idx) in
      let rem_priv, all_idx, tagged_idx =
        if VarSet.is_empty rem_priv then rem_priv, all_idx, tagged_idx
        else
          let rem_priv, all_idx' = elim_linear_private ~private_set:rem_priv all_idx in
          let rem_priv, all_idx' = elim_direct_ord_lat ~private_set:rem_priv all_idx' in
          let tagged' = List.map (fun a ->
              let tag = if List.exists (fun (t, b) -> t = `Match && eq_atom a b) tagged_idx
                then `Match else `Phi in
              tag, a) all_idx' in
          rem_priv, all_idx', tagged' in
      let exposed_set = vars_of_list exposed_vars in
      let mentions_exposed atoms =
        not (VarSet.is_empty exposed_set)
        && not (VarSet.is_empty (VarSet.inter exposed_set (fvs_formula atoms))) in
      let undetermined_reason = ref None in
      let linked_undetermined = ref None in
      let set_undetermined ?(linked = false) reason =
        if !undetermined_reason = None then undetermined_reason := Some reason;
        if linked && !linked_undetermined = None then linked_undetermined := Some reason in
      let is_private_atom a =
        not (VarSet.is_empty (VarSet.inter rem_priv (fvs_atom a))) in
      let pub_tagged, priv_atoms =
        List.partition (fun (_, a) -> not (is_private_atom a)) tagged_idx in
      let priv_atoms = List.map snd priv_atoms in
      let extra_pub = ref [] in
      (* Drop private numeric variables that occur only with one sign across
         linear inequalities (and in no equalities, extrema, or nonlinear
         atoms). Over both Z and Q, a finite system of purely lower (or purely
         upper) linear bounds on an unshared existential is always satisfiable. *)
      let rec elim_one_sided_num rem atoms =
        let pick = VarSet.fold (fun v acc ->
            match acc with
            | Some _ -> acc
            | None ->
              let sign = ref 0 and ok = ref true and seen = ref false in
              List.iter (fun a ->
                  if !ok && VarSet.mem v (NumDefs.fvs_atom a) then (
                    seen := true;
                    match a with
                    | NumDefs.Leq (t1, t2, _) ->
                      (match canonical_linear_diff t1 t2 with
                       | Some (vs, _) ->
                         (match List.assoc_opt v vs with
                          | Some k ->
                            let s = Num.sign_num k in
                            if !sign = 0 then sign := s
                            else if !sign <> s then ok := false
                          | None ->
                            (* Syntactic occurrence with zero net coefficient
                               hides a public constraint after cancellation;
                               decline elimination so it is never dropped. *)
                            ok := false)
                       | None -> ok := false)
                    | NumDefs.Eq _ | NumDefs.Opti _ | NumDefs.Subopti _ ->
                      ok := false)) atoms;
              if !ok && !seen && !sign <> 0 then Some v else None) rem None in
        match pick with
        | None -> rem, atoms
        | Some v ->
          let rem' = VarSet.remove v rem in
          let atoms' = List.filter (fun a -> not (VarSet.mem v (NumDefs.fvs_atom a))) atoms in
          elim_one_sided_num rem' atoms' in
      (* Discharge private numeric existentials. *)
      let priv_num = numeric priv_atoms in
      let priv_num_linked =
        mentions_exposed (List.map (fun a -> Terms.A (Num_atom a)) priv_num) in
      let rem_num = VarSet.inter rem_priv (NumDefs.fvs_formula priv_num) in
      let rem_num, priv_num = elim_one_sided_num rem_num priv_num in
      if not (VarSet.is_empty rem_num) then (
        let all_rat = VarSet.for_all (fun v -> var_sort v = Num_sort) rem_num in
        let has_ext = List.exists (fun a ->
            is_extremum a && not (VarSet.is_empty (VarSet.inter rem_num (NumDefs.fvs_atom a))))
            priv_num in
        if all_rat && not has_ext then (
          try
            match NumLogic.project_exists ~max_rows:4096 ~vars:rem_num priv_num with
            | [projected] ->
              extra_pub := !extra_pub @ List.map (fun a -> `Phi, Terms.A (Num_atom a)) projected
            | [] ->
              set_undetermined ~linked:priv_num_linked
                "unsatisfiable private numeric existential"
            | _ ->
              set_undetermined ~linked:priv_num_linked
                "disjunctive rational existential projection"
          with
          | NumLogic.Nonlinear_elimination ->
            set_undetermined ~linked:priv_num_linked "nonlinear elimination limit"
          | NumLogic.Projection_limit _ ->
            set_undetermined ~linked:priv_num_linked "numeric projection limit"
          | NumDefs.Coefficient_overflow _ ->
            set_undetermined ~linked:priv_num_linked "numeric coefficient overflow")
        else
          (try
             match NumLinear.instance_opening ~premise:w_num ~hidden:rem_num priv_num dummy_loc with
             | Some defs ->
               let sb_ok = List.for_all (fun (v, d) ->
                   match d with
                   | NumLinear.Opening_eq t -> subsort (NumDefs.term_sort t) (var_sort v)
                   | NumLinear.Opening_abs _ -> false) defs in
               if sb_ok then (
                 let sb = List.fold_left (fun acc (v, d) ->
                     match d with
                     | NumLinear.Opening_eq t -> VarMap.add v (Alien (Num_term t), dummy_loc) acc
                     | NumLinear.Opening_abs _ -> acc) VarMap.empty defs in
                 let inst = List.map (fun a ->
                     norm_num_atom (subst_atom sb (Terms.A (Num_atom a)))) priv_num in
                 if List.exists (fun a ->
                     not (VarSet.is_empty (VarSet.inter rem_num (fvs_atom a)))) inst then
                   set_undetermined ~linked:priv_num_linked "unwitnessed integer existential"
                 else
                   extra_pub := !extra_pub @ List.map (fun a -> `Phi, a) inst)
               else set_undetermined ~linked:priv_num_linked "unwitnessed integer existential"
             | None -> set_undetermined ~linked:priv_num_linked "unwitnessed integer existential"
           with
           | NumLogic.Projection_limit _ ->
             set_undetermined ~linked:priv_num_linked "numeric projection limit"
           | NumLogic.Nonlinear_elimination ->
             set_undetermined ~linked:priv_num_linked "nonlinear elimination limit"
           | NumDefs.Coefficient_overflow _ ->
             set_undetermined ~linked:priv_num_linked "numeric coefficient overflow"));
      (* Discharge private order existentials. *)
      let priv_ord = ordered priv_atoms in
      let priv_ord_linked =
        mentions_exposed (List.map (fun a -> Terms.A (Order_atom a)) priv_ord) in
      let rem_ord = VarSet.inter rem_priv (OrderDefs.fvs_formula priv_ord) in
      if not (VarSet.is_empty rem_ord) then (
        let scope_ord = VarSet.filter (fun v -> var_sort v = Order_sort) w_all_vars in
        match OrderLogic.find_witness (OrderDefs.current_order ()) ~premise:w_ord
                ~scope:scope_ord ~hidden:(VarSet.elements rem_ord) priv_ord with
        | Some _ -> ()
        | None -> set_undetermined ~linked:priv_ord_linked "unwitnessed order existential");
      (* Discharge private lattice existentials. *)
      let priv_lat = latticed priv_atoms in
      let priv_lat_linked =
        mentions_exposed (List.map (fun a -> Terms.A (Lattice_atom a)) priv_lat) in
      let rem_lat = VarSet.inter rem_priv (LatticeDefs.fvs_formula priv_lat) in
      if not (VarSet.is_empty rem_lat) then (
        let scope_lat = VarSet.filter (fun v -> var_sort v = Lattice_sort) w_all_vars in
        match SearchConfig.find_lattice_witness ~premise:w_lat ~scope:scope_lat
                ~hidden:(VarSet.elements rem_lat) priv_lat with
        | Some _ -> ()
        | None -> set_undetermined ~linked:priv_lat_linked "unwitnessed lattice existential");
      let pub_tagged = pub_tagged @ !extra_pub in
      let pub_atoms = dedup_atoms (List.map snd pub_tagged) in
      let goal_public = type_reqs @ pub_atoms in
      let finish_undetermined reason =
        match check_premise_feasible ~max_rows:4096 w_premise_atoms with
        | Feas_unsat -> Satisfied, sigma_orig, goal_public
        | Feas_sat | Feas_unknown _ -> Undetermined reason, sigma_orig, goal_public in
      let finish_strengthened missing =
        let missing_fvs = fvs_formula missing in
        let witnesses = List.filter (fun v -> VarSet.mem v missing_fvs) exposed_vars in
        match check_premise_feasible ~max_rows:4096 w_premise_atoms with
        | Feas_unsat -> Satisfied, sigma_orig, goal_public
        | Feas_sat -> Strengthened (witnesses, missing), sigma_orig, goal_public
        | Feas_unknown reason -> Undetermined reason, sigma_orig, goal_public in
      match unimplied_checked ~max_rows:4096 ~round_int:true w_premise_atoms pub_atoms with
      | Unsat_premise -> Satisfied, sigma_orig, goal_public
      | Limit reason ->
        (match !linked_undetermined with
         | Some r -> finish_undetermined r
         | None ->
           if mentions_exposed pub_atoms then finish_undetermined reason
           else if type_reqs <> [] then finish_strengthened type_reqs
           else finish_undetermined reason)
      | Unimplied cand_idx ->
        (* Certify every unproved index atom with a sort-aware counterexample so
           an incomplete proof never turns into a false [Strengthened] verdict. *)
        let missing_idx =
          List.filter_map (fun a ->
              let verdict = match a with
                | Terms.A (Num_atom na) -> num_has_counterexample ~max_rows:4096 w_num na
                | Terms.A (Order_atom oa) -> order_has_counterexample w_ord oa
                | Terms.A (Lattice_atom _) ->
                  (* Open-world distributive lattice: [LatticeLogic.implies_cnj] is
                     exact; enumerating declared constants misses unnamed joins/meets. *)
                  Atom_counterexample
                | _ -> Atom_counterexample in
              match verdict with
              | Atom_counterexample -> Some a
              | Atom_entailed -> None
              | Atom_unknown reason ->
                set_undetermined ~linked:(mentions_exposed [a]) reason;
                None) cand_idx in
        let is_match_atom a =
          List.exists (fun (t, b) -> t = `Match && eq_atom a b) pub_tagged
          && not (List.exists (fun (t, b) -> t = `Phi && eq_atom a b) pub_tagged) in
        let prune atoms =
          (* Try dropping match equations first so [bad] keeps [n ≤ m] and
             drops [k = m] when entailed under [k = max (m, n) ∧ n ≤ m]. *)
          let match_a, phi_a = List.partition is_match_atom atoms in
          let drop_redundant pool candidates =
            List.fold_left (fun kept a ->
                let others = List.filter (fun b -> not (eq_atom a b)) kept in
                match unimplied_checked ~max_rows:4096 ~round_int:true
                        (w_premise_atoms @ others) [a] with
                | Unimplied [] | Unsat_premise -> others
                | Unimplied _ | Limit _ -> kept)
              pool candidates in
          let kept = drop_redundant (phi_a @ match_a) match_a in
          drop_redundant kept phi_a in
        let missing_idx = if missing_idx = [] then [] else prune missing_idx in
        let missing = type_reqs @ missing_idx in
        (match !linked_undetermined with
         | Some reason -> finish_undetermined reason
         | None ->
           if missing <> [] then
             finish_strengthened missing
           else
             match !undetermined_reason with
             | None -> Satisfied, sigma_orig, goal_public
             | Some reason -> finish_undetermined reason)

let lacks_raw ?(binder_images = []) ?ex_pairs ~ambient ~written ~published () =
  try lacks_raw_inner ~binder_images ?ex_pairs ~ambient ~written ~published ()
  with NumDefs.Coefficient_overflow _ ->
    Undetermined "numeric coefficient overflow", VarMap.empty, []

let lacks ?binder_images ~ambient ~written ~published () =
  preserving_fresh_ids (fun () ->
      lacks_raw ?binder_images ~ambient ~written ~published ())

let rec typ_has_extype = function
  | TVar _ | Alien _ -> false
  | Fun (a, b) -> typ_has_extype a || typ_has_extype b
  | TCons (Extype _, _) -> true
  | TCons (CNam _, args) -> List.exists typ_has_extype args

let atom_has_extype = function
  | Eqty (a, b, _) | PredVarB (_, a, b, _) | RetType (a, b, _) ->
    typ_has_extype a || typ_has_extype b
  | PredVarU (_, t, _) | NotEx (t, _) -> typ_has_extype t
  | A _ | CFalse _ -> false

let scheme_has_extype (_, phi, ty) =
  typ_has_extype ty || List.exists atom_has_extype phi

let unfold_package ~views ~extra_packages ctx_scheme = function
  | TCons ((Extype _ as tag), args) as pkg_ty ->
    (match List.assoc_opt pkg_ty views with
     | Some body -> Some body
     | None ->
       let decl = match List.assoc_opt tag extra_packages with
         | Some _ as d -> d
         | None ->
           Option.map (fun (vs, phi, fields, cn, pvs) ->
               vs, phi, fields, cn, List.map (fun v -> TVar v) pvs)
             (Hashtbl.find_opt sigma tag) in
       Option.bind decl (package_body ctx_scheme args))
  | _ -> None

(* The body of a package under variables that occur nowhere else. *)
let opened_package pkg =
  Option.map (fun (evs, phi, ty) ->
      let evs, renaming = freshening_vars evs in
      evs, hvsubst_formula renaming phi, hvsubst_typ renaming ty)
    (unfold_package ~views:[] ~extra_packages:[] ([], [], pkg) pkg)

let packages_of_typ ty =
  let rec go found = function
    | TVar _ | Alien _ -> found
    | Fun (a, b) -> go (go found a) b
    | TCons (Extype _, _) as pkg -> pkg :: found
    | TCons (CNam _, args) -> List.fold_left go found args in
  List.rev (go [] ty)

let same_type_modulo_extypes ex_pairs t1 t2 =
  let rec go a b =
    let a = norm_num_typ a and b = norm_num_typ b in
    if a = b then true
    else match a, b with
      | Fun (a1, a2), Fun (b1, b2) -> go a1 b1 && go a2 b2
      | TCons (c1, args1), TCons (c2, args2)
        when c1 = c2 && List.length args1 = List.length args2 ->
        List.for_all2 go args1 args2
      | TCons (Extype _ as c1, args1), TCons (Extype _ as c2, args2)
        when c1 <> c2 ->
        ex_pairs := (TCons (c1, args1), TCons (c2, args2)) :: !ex_pairs;
        true
      | _ -> false in
  go t1 t2

(* Syntactic tautology check under the identity variable mapping (ignoring
   source locations). Handles identical round-tripped schemes with guard-only
   or high-dimensional numeric binders without invoking projection. *)
let syntactic_entails ~ambient ~written:(w_vs, w_phi, w_ty)
    ~published:(s_vs, s_phi, s_ty) =
  let w_set = vars_of_list w_vs and s_set = vars_of_list s_vs in
  if not (VarSet.subset s_set w_set) then None
  else
    let pairs = ref [] in
    if not (same_type_modulo_extypes pairs s_ty w_ty) then None
    else
      let prem = ambient @ w_phi in
      if List.for_all (fun a -> List.exists (same_atom a) prem) s_phi then
        let id_sb = List.fold_left (fun acc v -> VarMap.add v (TVar v, dummy_loc) acc)
            VarMap.empty s_vs in
        Some (List.rev !pairs, id_sb, w_phi)
      else None

let check_interface_scheme ?(views = []) ?(written_packages = [])
    ~written ~published () =
  preserving_fresh_ids @@ fun () ->
  let rec check_rec ~depth ~ambient ~w_pkgs ~p_pkgs ~p_views ~written ~published =
    if depth > 16 then Undetermined "nested existential package depth limit"
    else
      let fast = syntactic_entails ~ambient ~written ~published in
      let outcome, pairs_list, sigma_orig, goal = match fast with
        | Some (pairs_list, id_sb, goal) ->
          Satisfied, pairs_list, id_sb, goal
        | None ->
          if not (scheme_has_extype written || scheme_has_extype published) then
            let outcome, sigma_orig, goal = lacks_raw ~ambient ~written ~published () in
            outcome, [], sigma_orig, goal
          else
            let pairs = ref [] in
            let outcome, sigma_orig, goal =
              lacks_raw ~ex_pairs:pairs ~ambient ~written ~published () in
            outcome, !pairs, sigma_orig, goal in
      match outcome with
      | Strengthened _ | Undetermined _ -> outcome
      | Satisfied ->
        if pairs_list = [] then Satisfied
        else
        let w_vs, w_phi, w_ty = written in
        let ambient' = ambient @ w_phi @ goal in
        let apply_view_opt pkg =
          List.find_map (fun (v_pkg, v_body) ->
              if norm_num_typ (subst_typ sigma_orig v_pkg) = pkg then
                let evs, v_phi, v_ty = v_body in
                (* The view's witnesses are fresh only for the published
                   scheme; freshen them so that the matched outer scope
                   cannot capture them. *)
                let evs, ren = freshening_vars evs in
                let v_phi = hvsubst_formula ren v_phi
                and v_ty = hvsubst_typ ren v_ty in
                Some (evs,
                      List.map (fun a -> norm_num_atom (subst_atom sigma_orig a)) v_phi,
                      norm_num_typ (subst_typ sigma_orig v_ty))
              else None) p_views in
        let rec check_pairs = function
          | [] -> Satisfied
          | (pub_pkg_sub, writ_pkg) :: rest ->
            let p_body_opt =
              match apply_view_opt pub_pkg_sub with
              | Some _ as res -> res
              | None ->
                unfold_package ~views:[] ~extra_packages:p_pkgs
                  (w_vs, ambient', w_ty) pub_pkg_sub in
            let w_body_opt =
              unfold_package ~views:[] ~extra_packages:w_pkgs
                (w_vs, ambient', w_ty) writ_pkg in
            (match p_body_opt, w_body_opt with
             | Some p_body, Some w_body ->
               (* Bidirectional equivalence: forward verifies [published] packs
                  into [written] (naming concrete missing atoms on failure);
                  backward checks the converse and fails closed as [Undetermined]. *)
               (match check_rec ~depth:(depth + 1) ~ambient:ambient'
                        ~w_pkgs:p_pkgs ~p_pkgs:w_pkgs ~p_views:[]
                        ~written:p_body ~published:w_body with
                | (Strengthened _ | Undetermined _) as fail -> fail
                | Satisfied ->
                  match check_rec ~depth:(depth + 1) ~ambient:ambient'
                          ~w_pkgs ~p_pkgs ~p_views:[]
                          ~written:w_body ~published:p_body with
                  | Satisfied -> check_pairs rest
                  | Strengthened _ | Undetermined _ ->
                    Undetermined "existential package is not equivalent to the interface package")
             | _ ->
               Undetermined "missing existential package definition") in
        check_pairs pairs_list in
  check_rec ~depth:0 ~ambient:[] ~w_pkgs:written_packages ~p_pkgs:[]
    ~p_views:views ~written ~published

type equivalence =
  | Equivalent
  | Distinct
  | Undecided_equivalence of string

(* An atom without what a written form can vary: the grouping of a numeric term,
   and the factor of an atom, which the writer of interfaces changes. A sum
   stands for its comparison with zero, and an extremum for that of the greater
   or the lesser of two sums. *)
type atom_form =
  | Sum_leq of NumDefs.poly
  | Sum_eq of NumDefs.poly
  | Max_eq of NumDefs.poly * NumDefs.poly
  | Min_leq of NumDefs.poly * NumDefs.poly
  | Other_form of Terms.atom

let atom_form a =
  let sum t =
    let (mons, cst) as poly = NumDefs.poly_of_term t in
    if NumDefs.MonMap.is_empty mons && Num.sign_num cst = 0 then poly
    else NumDefs.(scale_poly (Num.div_num (Num.num_of_int 1) (poly_content poly)) poly) in
  let difference t1 t2 = sum (NumDefs.Add [t1; NumDefs.scale_term (-1) 1 t2]) in
  let atom = match a with
    | Eqty (t1, t2, _) ->
      (match make_eq_atom ~w_set:VarSet.empty ~w_order:[] (canon_typ t1) (canon_typ t2) with
       | [a] -> a
       | _ -> Eqty (canon_typ t1, canon_typ t2, dummy_loc))
    | a -> a in
  match norm_num_atom atom with
  | Terms.A (Num_atom a) ->
    (match a with
     | NumDefs.Leq (t1, t2, _) -> Sum_leq (difference t1 t2)
     | NumDefs.Eq (t1, t2, _) -> Sum_eq (difference t1 t2)
     | NumDefs.Opti (t1, t2, _) -> Max_eq (sum t1, sum t2)
     | NumDefs.Subopti (t1, t2, _) -> Min_leq (sum t1, sum t2))
  | a -> Other_form (replace_loc_atom dummy_loc a)

(* Match two closed schemes up to the names of their bound variables, the sides
   of an equation, the order of constraints and what [atom_form] leaves out. A
   package matches by its content, since each reading of a file numbers packages
   anew. Without [constraints], only the types are matched. [accept] gets the map
   from the variables of [s1] to those of [s2], and can ask for another one. A
   variable of a package matches only one of the same package: [scopes] numbers
   the packages that are open. *)
let match_schemes ~constraints s1 s2 accept =
  let exception Too_many_steps in
  let steps = ref 100_000 in
  let charge () =
    decr steps;
    if !steps < 0 then raise_notrace Too_many_steps in
  let var (there, back, scopes as env) v w k =
    charge ();
    match VarMap.find_opt v there, VarMap.find_opt w back with
    | Some w', Some _ -> w' = w && k env
    | None, None ->
      var_sort v = var_sort w && VarMap.find_opt v scopes = VarMap.find_opt w scopes
      && k (VarMap.add v w there, VarMap.add w v back, scopes)
    | _ -> false in
  let last_scope = ref 0 in
  let open_scope (there, back, scopes) vs =
    incr last_scope;
    there, back, List.fold_left (fun scopes v -> VarMap.add v !last_scope scopes) scopes vs in
  let rec in_order item env xs ys k = match xs, ys with
    | [], [] -> k env
    | x :: xs, y :: ys -> item env x y (fun env -> in_order item env xs ys k)
    | _ -> false in
  (* Files mostly agree on the names too, so items with the same [key] are
     tried first. *)
  let in_any_order key item env xs ys k =
    let rec go env xs ys = match xs with
      | [] -> k env
      | x :: xs ->
        let rec pick skipped = function
          | [] -> false
          | y :: rest ->
            charge ();
            item env x y (fun env -> go env xs (List.rev_append skipped rest))
            || pick (y :: skipped) rest in
        let same, others = List.partition (fun y -> key x = key y) ys in
        pick [] (same @ others) in
    List.compare_lengths xs ys = 0 && go env xs ys in
  let either_way item env (a1, a2) (b1, b2) k =
    in_any_order ignore item env [a1; a2] [b1; b2] k in
  let sum env (mons1, cst1) (mons2, cst2) k =
    Num.eq_num cst1 cst2
    && in_any_order fst (fun env (vs, c1) (ws, c2) k ->
        Num.eq_num c1 c2 && in_any_order Fun.id var env vs ws k)
      env (NumDefs.MonMap.bindings mons1) (NumDefs.MonMap.bindings mons2) k in
  let num env a b k = sum env (NumDefs.poly_of_term a) (NumDefs.poly_of_term b) k in
  let order env a b k = match a, b with
    | OrderDefs.OVar v, OrderDefs.OVar w -> var env v w k
    | _ -> a = b && k env in
  let rec lattice env a b k = match a, b with
    | LatticeDefs.LVar v, LatticeDefs.LVar w -> var env v w k
    | LatticeDefs.Join (a1, a2), LatticeDefs.Join (b1, b2)
    | LatticeDefs.Meet (a1, a2), LatticeDefs.Meet (b1, b2) ->
      either_way lattice env (a1, a2) (b1, b2) k
    | _ -> a = b && k env in
  let rec typ env a b k = match a, b with
    | TVar v, TVar w -> var env v w k
    | Fun (a1, a2), Fun (b1, b2) -> typ env a1 b1 (fun env -> typ env a2 b2 k)
    | TCons (Extype _, _), TCons (Extype _, _) ->
      (match opened_package a, opened_package b with
       | Some (vs1, _, _ as s1), Some (vs2, _, _ as s2) ->
         scheme (open_scope env (vs1 @ vs2)) s1 s2 k
       | _ -> false)
    | TCons (c1, args1), TCons (c2, args2) -> c1 = c2 && in_order typ env args1 args2 k
    | Alien (Num_term a), Alien (Num_term b) -> num env a b k
    | Alien (Order_term a), Alien (Order_term b) -> order env a b k
    | Alien (Lattice_term a), Alien (Lattice_term b) -> lattice env a b k
    | _ -> false
  and atom env a b k = match a, b with
    | Sum_leq a, Sum_leq b -> sum env a b k
    | Sum_eq a, Sum_eq b ->
      sum env a b k || sum env a (NumDefs.scale_poly (Num.num_of_int (-1)) b) k
    | Max_eq (a1, a2), Max_eq (b1, b2) | Min_leq (a1, a2), Min_leq (b1, b2) ->
      either_way sum env (a1, a2) (b1, b2) k
    | Other_form a, Other_form b -> other_atom env a b k
    | _ -> false
  and other_atom env a b k = match a, b with
    | Eqty (a1, a2, _), Eqty (b1, b2, _) -> either_way typ env (a1, a2) (b1, b2) k
    | Terms.A (Order_atom a), Terms.A (Order_atom b) ->
      (match a, b with
       | OrderDefs.Leq (a1, a2, _), OrderDefs.Leq (b1, b2, _) ->
         order env a1 b1 (fun env -> order env a2 b2 k)
       | OrderDefs.Eq (a1, a2, _), OrderDefs.Eq (b1, b2, _) ->
         either_way order env (a1, a2) (b1, b2) k
       | _ -> false)
    | Terms.A (Lattice_atom a), Terms.A (Lattice_atom b) ->
      (match a, b with
       | LatticeDefs.Leq (a1, a2, _), LatticeDefs.Leq (b1, b2, _) ->
         lattice env a1 b1 (fun env -> lattice env a2 b2 k)
       | LatticeDefs.Eq (a1, a2, _), LatticeDefs.Eq (b1, b2, _) ->
         either_way lattice env (a1, a2) (b1, b2) k
       | _ -> false)
    | CFalse _, CFalse _ -> k env
    | _ -> false
  (* The type goes first: it determines most variables of the constraints. *)
  and scheme env (_, phi1, ty1) (_, phi2, ty2) k =
    typ env (canon_typ ty1) (canon_typ ty2) (fun env ->
        if constraints then
          let forms = List.map (fun a -> replace_loc_atom dummy_loc a, atom_form a) in
          in_any_order fst (fun env (_, a) (_, b) k -> atom env a b k)
            env (forms phi1) (forms phi2) k
        else k env) in
  try scheme (VarMap.empty, VarMap.empty, VarMap.empty) s1 s2
        (fun (there, _, _) -> accept there)
  with Too_many_steps | NumDefs.Projection_limit _ -> false

let same_declaration s1 s2 =
  preserving_fresh_ids @@ fun () ->
  let solved (vs, phi, ty) =
    let sep = Terms.unify ~use_quants:false empty_q phi in
    vs,
    List.map (fun a -> Terms.A (Num_atom a)) sep.cnj_num
    @ List.map (fun a -> Terms.A (Order_atom a)) sep.cnj_ord
    @ List.map (fun a -> Terms.A (Lattice_atom a)) sep.cnj_lat
    @ sep.cnj_so,
    norm_num_typ (subst_typ sep.cnj_typ ty) in
  (* Whether every constraint, the packages' included, has a solution. *)
  let rec feasible ambient scheme =
    match solved scheme with
    | exception Contradiction _ -> Feas_unsat
    | _, phi, _ when List.exists (function CFalse _ -> true | _ -> false) phi -> Feas_unsat
    | _, phi, ty ->
      let ambient = ambient @ phi in
      List.fold_left (fun verdict pkg ->
          if verdict <> Feas_sat then verdict
          else match opened_package pkg with
            | Some body -> feasible ambient body
            | None -> Feas_unknown "missing existential package definition")
        (check_premise_feasible ~max_rows:4096 ambient) (packages_of_typ ty) in
  if match_schemes ~constraints:true s1 s2 (fun _ -> true) then Equivalent
  else
    match solved s1, solved s2 with
    | exception Contradiction _ -> Distinct
    | (vs1, phi1, ty1 as solved1), (vs2, phi2, ty2 as solved2) ->
      (* A variable that only a package mentions is a parameter of the package,
         and those are listed by name. Beside the type, it is matched by its
         place instead. The types can match in several ways, as [m + n] does. *)
      let max_matchings = 24 in
      let matchings = ref [] in
      ignore (match_schemes ~constraints:false solved1 solved2 (fun matched ->
          let pairs = List.filter_map (fun v ->
              Option.map (fun w -> v, w) (VarMap.find_opt v matched)) vs1 in
          if not (List.mem pairs !matchings) then matchings := pairs :: !matchings;
          List.compare_length_with !matchings max_matchings >= 0));
      let beside ty vars = TCons (tuple, ty :: List.map (fun v -> TVar v) vars) in
      let covered written published = check_interface_scheme ~written ~published () in
      let compare_with pairs =
        let s1 = vs1, phi1, beside ty1 (List.map fst pairs)
        and s2 = vs2, phi2, beside ty2 (List.map snd pairs) in
        match covered s1 s2, covered s2 s1 with
        | Strengthened _, _ | _, Strengthened _ -> Distinct
        | Undetermined reason, _ | _, Undetermined reason -> Undecided_equivalence reason
        | Satisfied, Satisfied -> Equivalent in
      (* Two types can be equivalent though no matching of variables shows it. *)
      let rec first_equivalent verdict = function
        | [] -> verdict
        | pairs :: rest ->
          match compare_with pairs, verdict with
          | Equivalent, _ -> Equivalent
          | Distinct, _ -> first_equivalent verdict rest
          | Undecided_equivalence _ as undecided, Distinct -> first_equivalent undecided rest
          | Undecided_equivalence _, _ -> first_equivalent verdict rest in
      match first_equivalent Distinct (List.rev ([] :: List.filter (( <> ) []) !matchings)) with
      | Equivalent ->
        (* Where a constraint has no solution, coverage holds whatever the types
           are. Such a declaration has to be written the same way. *)
        (match feasible [] s1 with
         | Feas_sat -> Equivalent
         | Feas_unsat -> Distinct
         | Feas_unknown reason -> Undecided_equivalence reason)
      | Distinct when List.compare_length_with !matchings max_matchings >= 0 ->
        Undecided_equivalence "too many ways to match the variables"
      | verdict -> verdict

let covers_written_domain written published =
  match lacks ~ambient:[] ~written ~published () with
  | Satisfied, _, _ -> true
  | (Strengthened _ | Undetermined _), _, _ -> false

(* Collect every local written scheme of a source expression keyed by [(loc, name)]. *)
let collect_local_written exprs =
  let tbl = Hashtbl.create 8 in
  let rec go = function
    | Var _ | Num _ | String _ | AssertFalse _ | Hole _ -> ()
    | NumCoef (_, a, _) | RuntimeFailure (a, _) -> go a
    | NumAdd (a, b, _) | App (a, b, _) | Letin (_, _, a, b, _) -> go a; go b
    | Cons (_, args, _) -> List.iter go args
    | AssertLeq (a, b, c, _) | AssertEqty (a, b, c, _) -> go a; go b; go c
    | Lam (_, cls, _) | ExLam (_, cls, _) ->
      List.iter (fun (_, gs, b) ->
          List.iter (fun (g1, g2) -> go g1; go g2) gs; go b) cls
    | Letrec (_, w_opt, x, e1, e2, lc) ->
      Option.iter (fun w -> Hashtbl.replace tbl (lc, x) w) w_opt;
      go e1; go e2 in
  List.iter go exprs;
  tbl

(* Apply an enclosing published->written substitution only to free variables of
   a local scheme (not its own quantified binders). *)
let subst_local_scheme sigma (s_vs, s_phi, s_ty) =
  let bound = vars_of_list s_vs in
  let outer_sb = VarMap.filter (fun v _ -> not (VarSet.mem v bound)) sigma in
  if VarMap.is_empty outer_sb then s_vs, s_phi, s_ty
  else
    let s_phi = List.map (fun a -> norm_num_atom (subst_atom outer_sb a)) s_phi in
    let s_ty = norm_num_typ (subst_typ outer_sb s_ty) in
    s_vs, s_phi, s_ty

let subst_outer_formula sigma phi =
  if VarMap.is_empty sigma then phi
  else List.map (fun a -> norm_num_atom (subst_atom sigma a)) phi

(* Alpha-rename a written scheme's own binders into fresh unique variables so
   same-name shadowing cannot conflate an inner binder with an outer one in
   [ambient], while keeping original user spellings for reports. *)
let enter_written_scope ~alpha_env ~spelling ~own_binders (w_vs, w_phi, w_ty) =
  let own_fresh, own_ren = freshening_vars own_binders in
  let alpha_env' =
    VarMap.union (fun _ _ inner -> Some inner) alpha_env own_ren in
  let own_alpha = vars_of_list own_fresh in
  let spelling' =
    List.fold_left2 (fun acc orig fresh -> VarMap.add fresh orig acc)
      spelling own_binders own_fresh in
  let w_vs' = List.map (fun v ->
      match VarMap.find_opt v alpha_env' with Some u -> u | None -> v) w_vs in
  let w_phi' = hvsubst_formula alpha_env' w_phi in
  let w_ty' = hvsubst_typ alpha_env' w_ty in
  alpha_env', spelling', own_alpha, (w_vs', w_phi', w_ty')

(* Render missing atoms back in the user's written variable spellings, renaming
   any outer variable whose spelling collides with the inner scheme's own
   binders. Names are compared as they print, since a generated variable can
   print like a written one. A new name avoids every name of the written
   schemes and of the inferred type. *)
let render_for_user ~own_binders ~own_alpha ~witnesses ~spelling
    ~published:(p_vs, p_phi, p_ty) atoms =
  let printed v = VNam (Type_sort, var_str v) in
  let printed_names vs = vars_of_list (List.map printed vs) in
  let used = ref (printed_names own_binders) in
  let written = printed_names (varmap_codom spelling) in
  let shown = VarSet.union written
      (printed_names (p_vs @ VarSet.elements
                        (VarSet.union (fvs_formula p_phi) (fvs_typ p_ty)))) in
  let take name = used := VarSet.add (printed name) !used; name in
  let free name = not (VarSet.mem (printed name) !used) in
  let fresh v = take (next_var (VarSet.union shown !used) (var_sort v)) in
  let witness_set = vars_of_list witnesses in
  let fvs = VarSet.union witness_set (fvs_formula atoms) in
  let ren = VarSet.fold (fun v acc ->
      if VarSet.mem v own_alpha then
        match VarMap.find_opt v spelling with
        | Some orig -> VarMap.add v orig acc
        | None -> acc
      else
        let name =
          if VarSet.mem v witness_set then fresh v else
            match VarMap.find_opt v spelling with
            | Some orig when free orig -> take orig
            (* The program has no name for [v]. The inferred type, printed in
               the same report, shows it under its own. *)
            | None when free v && not (VarSet.mem (printed v) written) -> take v
            | Some _ | None -> fresh v in
        VarMap.add v name acc)
      fvs VarMap.empty in
  let witnesses' = List.map (fun v ->
      match VarMap.find_opt v ren with Some w -> w | None -> v) witnesses in
  witnesses', hvsubst_formula ren atoms

let check_item ?(solved = empty_item_solved) source items =
  preserving_fresh_ids @@ fun () ->
  let source_def = match source with
    | LetRecVal (_, x, e, w_opt, tests, loc) ->
      Some (x, loc, w_opt, e :: tests, true)
    | LetVal (_, p, e, w_opt, loc) ->
      Some (item_name_of_pat p, loc, w_opt, [e], false)
    | OrderDecl _ | LatticeDecl _ | TypConstr _ | PrimTyp _
    | ValConstr _ | PrimVal _ -> None in
  match source_def with
  | None -> []
  | Some (top_name, top_loc, top_w_opt, source_exprs, _is_rec) ->
    let annot_def = List.find_map (function
        | ILetRecVal (_, _, e, sch, tests, _, _, _) -> Some (e, tests, sch)
        | ILetVal (_, _, e, sch, _, _, _, _) -> Some (e, [], sch)
        | _ -> None) items in
    match annot_def with
    | None -> []
    | Some (annot_e, annot_tests, annot_sch) ->
      let local_tbl = collect_local_written source_exprs in
      let verdicts = ref [] in
      let check_one ~alpha_env ~spelling ~sigma ~ambient ~local ~name ~loc
          ~written_orig ~flexible ~published ~binder_images ~branch_facts =
        let w_vs, w_phi, w_ty = written_orig in
        let own_binders =
          if local then unique_list w_vs
          else unique_list (w_vs @ typ_order_vars w_ty @ formula_order_vars w_phi) in
        let alpha_env', spelling', own_alpha, ((w_vs', w_phi', _) as written_alpha) =
          enter_written_scope ~alpha_env ~spelling ~own_binders written_orig in
        let published_alpha =
          if local then subst_local_scheme sigma published else published in
        let branch_alpha =
          if local then subst_outer_formula sigma branch_facts else [] in
        let binder_images_alpha =
          let rewrite_img t_img =
            if local then
              let s_bound = vars_of_list (let vs, _, _ = published in vs) in
              let outer_sb = VarMap.filter (fun v _ -> not (VarSet.mem v s_bound)) sigma in
              norm_num_typ (subst_typ outer_sb t_img)
            else t_img in
          match binder_images with
          | `By_var imgs ->
            List.filter_map (fun (w_orig, t_img) ->
                match VarMap.find_opt w_orig alpha_env' with
                | Some w_u when VarSet.mem w_u own_alpha || not local ->
                  Some (w_u, rewrite_img t_img)
                | _ -> None) imgs
          | `By_index imgs ->
            List.filter_map (fun (idx, t_img) ->
                match List.nth_opt w_vs' idx with
                | Some w_u -> Some (w_u, rewrite_img t_img)
                | None -> None) imgs in
        let outcome, sigma_this, goal =
          lacks_raw ~binder_images:binder_images_alpha
            ~ambient:(ambient @ branch_alpha)
            ~written:written_alpha
            ~published:published_alpha () in
        let outcome = match outcome with
          | Satisfied -> Satisfied
          | Undetermined reason -> Undetermined reason
          | Strengthened (witnesses, atoms) ->
            let witnesses', atoms' =
              render_for_user ~own_binders ~own_alpha ~witnesses ~spelling:spelling'
                ~published atoms in
            Strengthened (witnesses', atoms') in
        let verdict = {
          name; loc; local;
          written = written_orig;
          published;
          flexible;
          origin = Source;
          outcome;
        } in
        let sigma' =
          if local then
            let s_bound = vars_of_list (let vs, _, _ = published in vs) in
            let outer = VarMap.filter (fun v _ -> not (VarSet.mem v s_bound)) sigma in
            VarMap.union (fun _ _ inner -> Some inner) outer sigma_this
          else sigma_this in
        let ambient' = ambient @ branch_alpha @ w_phi' @ goal in
        verdict, alpha_env', spelling', sigma', ambient' in
      let rec walk_expr ~alpha_env ~spelling ~sigma ~ambient = function
        | Var _ | Num _ | String _ | AssertFalse _ | Hole _ -> ()
        | NumCoef (_, a, _) | RuntimeFailure (a, _) ->
          walk_expr ~alpha_env ~spelling ~sigma ~ambient a
        | NumAdd (a, b, _) | App (a, b, _) | Letin (_, _, a, b, _) ->
          walk_expr ~alpha_env ~spelling ~sigma ~ambient a;
          walk_expr ~alpha_env ~spelling ~sigma ~ambient b
        | Cons (_, args, _) ->
          List.iter (walk_expr ~alpha_env ~spelling ~sigma ~ambient) args
        | AssertLeq (a, b, c, _) | AssertEqty (a, b, c, _) ->
          walk_expr ~alpha_env ~spelling ~sigma ~ambient a;
          walk_expr ~alpha_env ~spelling ~sigma ~ambient b;
          walk_expr ~alpha_env ~spelling ~sigma ~ambient c
        | Lam (_, cls, _) | ExLam (_, cls, _) ->
          List.iter (fun (_, gs, b) ->
              List.iter (fun (g1, g2) ->
                  walk_expr ~alpha_env ~spelling ~sigma ~ambient g1;
                  walk_expr ~alpha_env ~spelling ~sigma ~ambient g2) gs;
              walk_expr ~alpha_env ~spelling ~sigma ~ambient b) cls
        | Letrec (_, (sch, _, Written), x, e1, e2, lc) ->
          (match Hashtbl.find_opt local_tbl (lc, x) with
           | None ->
             walk_expr ~alpha_env ~spelling ~sigma ~ambient e1;
             walk_expr ~alpha_env ~spelling ~sigma ~ambient e2
           | Some { scheme = w_orig; flexible } ->
             let ls = List.assoc_opt (lc, x) solved.locals in
             let binder_images = match ls with Some l -> l.ls_binder_images | None -> [] in
             let branch_facts = match ls with Some l -> l.ls_branch_facts | None -> [] in
             let v, alpha_env', spelling', sigma', ambient' =
               check_one ~alpha_env ~spelling ~sigma ~ambient ~local:true
                 ~name:x ~loc:lc ~written_orig:w_orig ~flexible
                 ~published:sch ~binder_images:(`By_index binder_images) ~branch_facts in
             (* Walk inner body before appending [v] so verdicts are innermost first. *)
             walk_expr ~alpha_env:alpha_env' ~spelling:spelling'
               ~sigma:sigma' ~ambient:ambient' e1;
             verdicts := v :: !verdicts;
             walk_expr ~alpha_env ~spelling ~sigma ~ambient e2)
        | Letrec (_, (_, _, Inferred), _, e1, e2, _) ->
          walk_expr ~alpha_env ~spelling ~sigma ~ambient e1;
          walk_expr ~alpha_env ~spelling ~sigma ~ambient e2 in
      let top_verdict, alpha0, spelling0, sigma0, ambient0 =
        match top_w_opt with
        | None -> None, VarMap.empty, VarMap.empty, VarMap.empty, []
        | Some { scheme = w_orig; flexible } ->
          let published = Option.value solved.published_scheme ~default:annot_sch in
          let v, alpha', spelling', sigma', ambient' =
            check_one ~alpha_env:VarMap.empty ~spelling:VarMap.empty
              ~sigma:VarMap.empty ~ambient:[] ~local:false
              ~name:top_name ~loc:top_loc ~written_orig:w_orig ~flexible
              ~published ~binder_images:(`By_var solved.binder_images) ~branch_facts:[] in
          Some v, alpha', spelling', sigma', ambient' in
      walk_expr ~alpha_env:alpha0 ~spelling:spelling0 ~sigma:sigma0 ~ambient:ambient0 annot_e;
      (* Tests of [LetRecVal] are parsed and checked outside the definition's
         own written scope ([Parser.mly:360], [Checker.ml:638]). *)
      List.iter (walk_expr ~alpha_env:VarMap.empty ~spelling:VarMap.empty
                   ~sigma:VarMap.empty ~ambient:[]) annot_tests;
      let inner_first = List.rev !verdicts in
      match top_verdict with
      | None -> inner_first
      | Some v -> inner_first @ [v]

let one_line pr x =
  let buf = Buffer.create 80 in
  let ppf = Format.formatter_of_buffer buf in
  Format.pp_set_margin ppf 1_000_000;
  Format.pp_set_max_indent ppf 999_999;
  pr ppf x;
  Format.pp_print_flush ppf ();
  String.concat " " (List.filter (( <> ) "")
                       (List.map String.trim
                          (String.split_on_char '\n' (Buffer.contents buf))))

let format_strengthened witnesses atoms =
  let body = String.concat " ∧ " (List.map (one_line pr_atom) atoms) in
  match witnesses with
  | [] -> body
  | ws ->
    "∃" ^ String.concat ", " (List.map var_str ws) ^ ". " ^ body

let with_extra_packages extra_packages f =
  if extra_packages = [] then f ()
  else
    let added = List.filter_map (fun (tag, (vs, phi, fields, cn, params)) ->
        if Hashtbl.mem sigma tag then None
        else
          let pvs = List.filter_map (function TVar v -> Some v | _ -> None) params in
          Hashtbl.add sigma tag (vs, phi, fields, cn, pvs);
          Some tag) extra_packages in
    Fun.protect
      ~finally:(fun () -> List.iter (Aux.hashtbl_remove_all sigma) added)
      f

let format_one v =
  match v.origin, v.outcome with
  | _, Satisfied -> ""
  | Source, Strengthened (witnesses, atoms) ->
    Printf.sprintf
      "The written type of %s is a contract, and the inferred type needs more:\n\
      \  %s\n\
      \  written: %s\n\
      \  inferred: %s"
      v.name
      (format_strengthened witnesses atoms)
      (one_line pr_typscheme v.written)
      (one_line pr_typscheme v.published)
  | Source, Undetermined reason ->
    Printf.sprintf
      "The written type of %s is a contract, and the check could not decide whether it entails the inferred type (%s):\n\
      \  written: %s\n\
      \  inferred: %s"
      v.name reason
      (one_line pr_typscheme v.written)
      (one_line pr_typscheme v.published)
  | Interface { file; annotated }, Strengthened (witnesses, atoms) ->
    let kind = if annotated then "annotated" else "inferred" in
    Printf.sprintf
      "The interface %s requires a more general type for %s, and the %s type needs more:\n\
      \  %s\n\
      \  interface: %s\n\
      \  %s: %s"
      file v.name kind
      (format_strengthened witnesses atoms)
      (one_line pr_typscheme v.written)
      kind (one_line pr_typscheme v.published)
  | Interface { file; annotated }, Undetermined reason ->
    Printf.sprintf
      "The interface %s could not be verified for %s (%s):\n\
      \  interface: %s\n\
      \  %s: %s"
      file v.name reason
      (one_line pr_typscheme v.written)
      (if annotated then "annotated" else "inferred")
      (one_line pr_typscheme v.published)

let failing_rigid verdicts =
  List.filter (fun v ->
      not v.flexible && match v.outcome with
      | Satisfied -> false
      | Strengthened _ | Undetermined _ -> true)
    verdicts

let format_advice v =
  match v.origin with
  | Source ->
    "The search chose this answer; it does not prove that the written type fails.\n\
     Write the atoms in the precondition, or add _ to let inference add them."
  | Interface { file; annotated = true } ->
    Printf.sprintf
      "The source annotation fixes the type of %s; the search did not choose it.\n\
       Change the annotation, update the interface %s, or run with -update to regenerate the interface."
      v.name file
  | Interface { file; annotated = false } ->
    Printf.sprintf
      "The search chose this answer; it does not prove that the interface type fails.\n\
       Update the interface %s, or run with -update to regenerate it."
      file

let format_refusal ?(extra_packages = []) verdicts =
  with_extra_packages extra_packages @@ fun () ->
  (* The error that carries this message has the location of the first
     refusal, so the message locates only the later ones. *)
  let located v =
    if v.loc = dummy_loc then format_one v
    else Format.asprintf "%a\n%s" pr_loc_long v.loc (format_one v) in
  (* Advice that names its definition is not shared with a neighbour. *)
  let rec lines format = function
    | [] -> []
    | v :: (next :: _ as rest) when format_advice next = format_advice v ->
      format v :: lines located rest
    | v :: rest -> format v :: format_advice v :: lines located rest in
  String.concat "\n" (lines format_one (failing_rigid verdicts))

let refuse ?(extra_packages = []) verdicts =
  match failing_rigid verdicts with
  | [] -> ()
  | primary :: _ as failing ->
    raise (Report_toplevel (format_refusal ~extra_packages failing, Some primary.loc))
