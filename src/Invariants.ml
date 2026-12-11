(** Solving second-order i.e. formula variables for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)
let early_postcond_abd = ref true(* false *)
(* Should be greater than the last disj_step. *)
let timeout_count = ref 11
let timeout_flag = Defs.iter_timeout_flag
let pure_lattice_budget_bypass = ref true
let last_solve_pass = ref (-1)
let unfinished_postcond_flag = Defs.unfinished_postcond_flag
let use_prior_discards = ref (* false *)true
let use_solution_in_postcond = ref false (* true *)
let same_with_assertions = ref false
let drop_crossparam_at_2 = ref true
(* Captures where the repeat step is/are. *)
let disj_step = [|1; 1; 2; 3; 4; 8|]

open Defs
open Terms
open Aux
type chi_subst = (int * (var_name list * formula)) list

type q_with_bvs = {
  op : quant_ops;
  cmp_v : var_name -> var_name -> var_scope;
  uni_v : var_name -> bool;
  positive_b : var_name -> bool;
  (** Whether a binary predicate variable. *)
  is_chiK : int -> bool;
  (** Add local variables of [chi(b)] instance, paired with keys
      -- corresponding variables of formal [chi(delta)]. *)
  add_b_vs_of : var_name -> hvsubst -> unit;
  b_vs : (var_name, VarSet.t) Hashtbl.t;
  b_qvs : (var_name, var_name list) Hashtbl.t;
  (** Renaming into [b_qvs], redundant but more idiot-proof *)
  b_renaming : (var_name, hvsubst) Hashtbl.t;
  add_bchi : var_name -> int -> posi:bool -> chiK:bool -> unit;
  (** The [a0] variable at the introduction point of existential type. *)
  chiK_anchor : (int, var_name) Hashtbl.t;
  get_recbvs : unit -> VarSet.t;
  param_renaming : var_name -> bool;
  find_b : int -> var_name list;
  find_b_of_v : var_name -> var_name;
  find_chi : var_name -> int;
  mutable allbvs : VarSet.t;
  mutable allchi : Ints.t;
  mutable negbs : var_name list;
  recover_escaping : (int, subst) Hashtbl.t;
}
  
let new_q q_ops =
  let posi_b = Hashtbl.create 8 in
  let chiK_i = Hashtbl.create 8 in
  let chiK_anchor = Hashtbl.create 8 in
  let positive_b v = Hashtbl.mem posi_b v in
  let is_chiK i = Hashtbl.mem chiK_i i in
  let b_vs = Hashtbl.create 16 in
  let b_renaming = Hashtbl.create 16 in
  let b_qvs = Hashtbl.create 16 in
  let chi_b = Hashtbl.create 16 in
  let b_chi = Hashtbl.create 16 in
  let v_b = Hashtbl.create 16 in
  let recbvs = ref VarSet.empty in
  let param_ren = Hashtbl.create 16 in
  let orig_ren = Hashtbl.create 16 in
  let get_recbvs () = !recbvs in
  let param_renaming v =
    Hashtbl.mem param_ren v in
  let find_b i = Hashtbl.find_all chi_b i in
  let find_b_of_v v = Hashtbl.find v_b v in
  let find_chi b = Hashtbl.find b_chi b in
  let rec add_bchi b i ~posi ~chiK =
    Hashtbl.replace v_b b b;
    if Hashtbl.mem b_chi b
    then (
      let old = Hashtbl.find b_chi b in
      (*[* Format.printf "add_bchi: exist old=%d chi%d(%s);@ posi=%b@\n%!"
        old i (var_str b) posi; *]*)
      assert (old = i)
    ) else (
      (*[* Format.printf "add_bchi: chi%d(%s);@ posi=%b@\n%!"
        i (var_str b) posi; *]*)
      if posi then Hashtbl.add posi_b b ()
      else q.negbs <- b::q.negbs;
      if chiK then Hashtbl.add chiK_i i ()
      else if not posi then recbvs := VarSet.add b !recbvs;
      q.allchi <- Ints.add i q.allchi;
      Hashtbl.add chi_b i b;
      Hashtbl.add b_chi b i;
      q.add_b_vs_of b (VarMap.singleton delta b))
  and add_b_vs_of b rvs =
    let b_is_chiK =
      try is_chiK (find_chi b)
      (* Not_found means we're adding "virtual" variables to anchor. *)
      with Not_found -> Hashtbl.replace posi_b b (); true in
    let qvs = try Hashtbl.find b_qvs b with Not_found -> [] in
    let rvs = VarMap.filter
      (fun _ v -> not (List.mem v qvs)) rvs in
    let vs = varmap_codom rvs in
    let vss = vars_of_list vs in
    if not (positive_b b) && not b_is_chiK
    then recbvs := VarSet.union vss !recbvs;
    if not (positive_b b) && b_is_chiK
    then VarMap.iter
        (fun o v ->
           Hashtbl.add orig_ren v o;
           if VarSet.mem o !recbvs then Hashtbl.add param_ren v ())
        rvs;
    List.iter (fun v -> q_ops.same_as v b; Hashtbl.replace v_b v b) vs;
    q.allbvs <- VarSet.union q.allbvs vss;
    if Hashtbl.mem posi_b b
    then List.iter (fun v -> Hashtbl.add posi_b v ()) vs;
    try
      let ovs = Hashtbl.find b_vs b in
      Hashtbl.replace b_vs b (VarSet.union ovs vss);
      let orenaming = Hashtbl.find b_renaming b in
      Hashtbl.replace b_renaming b (varmap_merge rvs orenaming);
      Hashtbl.replace b_qvs b (vs @ qvs)
    with Not_found ->
      (* FIXME: b_vs contains b, but b_qvs doesn't, right? *)
      Hashtbl.add b_vs b (vars_of_list (b::vs));
      Hashtbl.add b_renaming b rvs;
      Hashtbl.add b_qvs b vs
  and q = {
    op = q_ops; cmp_v = q_ops.cmp_v; uni_v = q_ops.uni_v;
    add_b_vs_of; allchi = Ints.empty; chiK_anchor;
    b_vs; b_renaming; b_qvs; allbvs = VarSet.empty;
    add_bchi; find_b; find_b_of_v; find_chi; is_chiK;
    positive_b; negbs = []; get_recbvs; param_renaming;
    recover_escaping = Hashtbl.create 8;
  } in
  q, orig_ren

let modify_q ~uni_vars q =
  let q_uni = q.uni_v in
  let uni_v v = if VarSet.mem v uni_vars then true else q_uni v in
  let op = {q.op with uni_v} in
  {q with op; uni_v}  

let renaming_sb = VarMap.map (fun w -> TVar w, dummy_loc)
let renaming_assoc sb = varmap_of_assoc
    (List.map (fun (v, w) -> v, (TVar w, dummy_loc)) sb)

(* Return renaming of [vs], creating fresh [rvs] pairs when needed and,
   unless [readonly], adding them as locals of [b] in [q].
   [self_owned] means [vs] will be reused as new [b] parameters. *)
let matchup_vars ?(readonly=false) ~self_owned q b vs =
  let orvs = try Hashtbl.find q.b_renaming b with Not_found -> assert false in
  let nvs = List.filter (fun v->not (VarMap.mem v orvs)) vs in
  let nrvs =
    if self_owned
    then List.map (fun v->v, v) nvs
    else List.map (fun v->v, freshen_var v) nvs in
  let nrvs = varmap_of_assoc nrvs in
  (*[* Format.printf "matchup_vars: b=%s;@ vs=%s;@ orvs=%s;@ nrvs=%s@\n%!"
    (var_str b)
    (String.concat ", " (List.map var_str vs))
    (String.concat ", "
       (List.map (fun (v,w)->var_str v^":="^var_str w)
          (varmap_to_assoc orvs)))
    (String.concat ", "
       (List.map (fun (v,w)->var_str v^":="^var_str w)
          (varmap_to_assoc nrvs))); *]*)
  if not readonly then q.add_b_vs_of b nrvs;
  (* [orvs] stores a [delta] substitution, [delta] is absent from [vs] *)
  varmap_merge nrvs orvs

let sb_atom_PredU q posi psb = function
  | PredVarU (i, (TVar b as t), loc) ->
    (try
       let vs, phi = List.assoc i psb in
       (*[* Format.printf
         "sb_atom_pred: U posi=%b@ chi%d(%s)=@ %a@\n%!"
         posi i (var_str b) pr_ans (vs,phi); *]*)
       let renaming =
         renaming_sb (matchup_vars ~self_owned:(not posi) q b vs) in
       replace_loc loc
         (sb_phi_unary t (subst_formula renaming phi))
     with Not_found ->
       (*[* Format.printf
         "sb_atom_pred: Not_found U posi=%b@ chi%d(%s)@\n%!"
         posi i (var_str b); *]*)
       [])  
  | PredVarB _ -> []
  | a -> [a]

let sb_formula_PredU q posi psb phi =
  concat_map (sb_atom_PredU q posi psb) phi

let sb_brs_PredU q sol brs = List.map
  (fun (nonrecursive_branch, prem, concl) ->
    nonrecursive_branch,
    map_some                            (* chi_pos *)
      (function PredVarU (i,t,_) -> Some (i, t) | _ -> None) concl,
    map_some                            (* chiK_neg *)
      (function PredVarB (i,t1,t2,lc) -> Some (i,t1,t2,lc) | _ -> None) prem,
    map_some                            (* chiK_pos *)
      (function PredVarB (i,t1,t2,lc) -> Some (i,t1,t2,lc) | _ -> None) concl,
    sb_formula_PredU q false sol prem,
    sb_formula_PredU q true sol concl)
  brs

let sb_PredB q posi psb (i, t1, t2, lc) =
  match t1 with TVar b ->
    (try
       let vs, phi = List.assoc i psb in
       (*[* Format.printf
         "sb_chiK: chi%d(%s,%a)=@ %a@\n%!"
         i (var_str b) pr_ty t2 pr_ans (vs,phi); *]*)
       let renaming =
         renaming_sb (matchup_vars ~self_owned:posi q b vs) in
       (*[* Format.printf
         "sb_chiK: chi%d(%s,%a) renaming@ %a@\n%!"
         i (var_str b) pr_ty t2 pr_subst renaming; *]*)
       replace_loc lc
         (sb_phi_binary t1 t2 (subst_formula renaming phi))
     with Not_found -> [])
  | _ -> []

let sb_PredB_par q psb (i, t2) =
  try
    let vs, phi = List.assoc i psb in
    (*[* Format.printf
      "sb_chiK_par: chi%d(%a)=@ %a@\n%!"
      i pr_ty t2 pr_ans (vs,phi); *]*)
    (* We need to replace delta' so we use sb_phi_binary. *)
    sb_phi_binary t2 t2 phi
  with Not_found -> []

let sb_brs_PredB q rol par brs = List.map
  (fun (nonrecursive_branch, chi_pos, chiK_neg, chiK_pos, prem, concl) ->
    nonrecursive_branch, chi_pos, chiK_pos,
    concat_map (sb_PredB q false rol) chiK_neg @ prem,
    (* This will only substitute the unary chiK predicates. *)
    concat_map (sb_PredB_par q par) chi_pos @
    (* The below substitution roughly equivalent effect to the above
       substitution -- the above fixes parameters once globally, the
       commented-out fixes the same parameters for each case. *)
    (* concat_map (sb_PredB q true par) chiK_pos @ *)
      concl)
  brs

let sb_atom_pred ?(readonly=false) q posi rol sol = function
  | PredVarU (i, (TVar b as t), loc) as a ->
    if readonly && not (Hashtbl.mem q.b_renaming b) then [a] else
    (try
       let vs, phi = List.assoc i sol in
       (*[* Format.printf
         "sb_atom_pred: U posi=%b@ chi%d(%s)=@ %a@\n%!"
         posi i (var_str b) pr_ans (vs,phi); *]*)
       let renaming =
         renaming_sb (matchup_vars ~readonly ~self_owned:(not posi) q b vs) in
       replace_loc loc
         (sb_phi_unary t (subst_formula renaming phi))
     with Not_found -> [a])  
  | PredVarB (i, (TVar b as t1), t2, loc) as a ->
    if readonly && not (Hashtbl.mem q.b_renaming b) then [a] else
    (try
       let vs, phi = List.assoc i rol in
       (*[* Format.printf
         "sb_atom_pred: B posi=%b@ chi%d(%s,%a)=@ %a@\n%!"
         posi i (var_str b) pr_ty t2 pr_ans (vs,phi); *]*)
       let renaming =
         renaming_sb (matchup_vars ~readonly ~self_owned:posi q b vs) in
       replace_loc loc
         (sb_phi_binary t1 t2 (subst_formula renaming phi))
     with Not_found -> [a])
  | a -> [a]

let sb_formula_pred ?readonly q posi rol sol phi =
  concat_map (sb_atom_pred ?readonly q posi rol sol) phi

(* Using "script kappa" because "script chi" is not available. *)
let pr_chi_subst ppf chi_sb =
  pr_sep_list ";" (fun ppf (i,ans) ->
    Format.fprintf ppf "X%d:=%a" i pr_ans ans) ppf chi_sb

let pr_bchi_subst ppf chi_sb =
  pr_sep_list ";" (fun ppf (v,ans) ->
    Format.fprintf ppf "X(%s):=%a" (var_str v) pr_ans ans) ppf chi_sb

type state = subst * NumS.state * OrderS.state * LatticeS.state

let empty_state : state =
  VarMap.empty, NumS.empty_state, OrderS.empty_state, LatticeS.empty_state

let holds ?num_cmp q ~avs (ty_st, num_st, ord_st, lat_st) cnj =
  let {cnj_typ=ty_st; cnj_num; cnj_ord; cnj_lat; cnj_so=_} =
    solve ~use_quants:true ~sb:ty_st q.op cnj in
  let num_st =
    if cnj_num = [] then num_st
    else NumS.holds ?cmp_v:num_cmp q.op avs num_st cnj_num in
  let ord_st = OrderS.holds q.op avs ord_st cnj_ord in
  let lat_st = LatticeS.holds q.op avs lat_st cnj_lat in
  ty_st, num_st, ord_st, lat_st

let satisfiable ?max_rows ?charge q (ty_st, num_st, ord_st, lat_st) cnj =
  let {cnj_typ=ty_st; cnj_num; cnj_ord; cnj_lat; cnj_so=_} =
    solve ~use_quants:false ~sb:ty_st q.op cnj in
  let num_st = match charge with
    | Some charge ->
      (match NumS.satisfiable_charged ~charge ~state:num_st cnj_num with
       | Aux.Right st -> st
       | Aux.Left exn -> raise exn)
    | None -> NumS.satisfiable_exn ?max_rows ~state:num_st cnj_num in
  let ord_st = OrderS.satisfiable_exn ~state:ord_st cnj_ord in
  let lat_st = LatticeS.satisfiable_exn ~state:lat_st cnj_lat in
  ty_st, num_st, ord_st, lat_st

let implies q (ty_st, num_st, ord_st, lat_st) cnj =
  let {cnj_typ; cnj_num; cnj_ord; cnj_lat; cnj_so=_} =
    solve ~use_quants:false q.op
      (subst_formula ty_st cnj) in
  let {cnj_typ=res_ty; cnj_num=res_num; cnj_ord=res_ord; cnj_lat=res_lat; cnj_so=_} =
    solve ~use_quants:false ~sb:ty_st q.op
      (to_formula cnj_typ) in
  (*[* Format.printf
    "Invariants.implies: cnj_typ=%a;@ res_ty=%a;@ res_num=%a@\n%!"
    pr_subst cnj_typ pr_subst res_ty NumDefs.pr_formula res_num; *]*)
  (*[* let res = *]*)
  VarMap.is_empty cnj_typ && res_num = [] && res_ord = [] && res_lat = []
  && NumS.implies_cnj num_st cnj_num && OrderS.implies_cnj ord_st cnj_ord
  && LatticeS.implies_cnj lat_st cnj_lat
    (*[* in Format.printf "Invariants.implies: res=%b@\n%!" res; res *]*)

(* 4, 6 *)
let abductive_holds ?num_cmp q ~avs ~bvs (ty_st, num_st, ord_st, lat_st) cnj =
  let {cnj_typ=ty_st; cnj_num; cnj_ord; cnj_lat; cnj_so=_} =
    solve ~use_quants:true ~sb:ty_st q.op cnj in
  (* No need to use avs. *)
  let num_st, more_num =
    if cnj_num = [] then num_st, []
    else NumS.abductive_holds ?cmp_v:num_cmp q.op ~bvs num_st cnj_num in
  let ord_st, more_ord = OrderS.abductive_holds
      q.op ~bvs ord_st cnj_ord in
  let lat_st, more_lat = LatticeS.abductive_holds
      q.op ~bvs lat_st cnj_lat in
  (* 5 *)
  let old_num, more_num = List.partition
      (fun c -> List.exists (NumDefs.eq_atom c) cnj_num) more_num in
  let old_ord, more_ord = List.partition
      (fun c -> List.exists (OrderDefs.eq_atom c) cnj_ord) more_ord in
  let old_lat, more_lat = List.partition
      (fun c -> List.exists (LatticeDefs.eq_atom c) cnj_lat) more_lat in
  (ty_st, num_st, ord_st, lat_st),
  NumS.num_to_formula old_num @ OrderS.formula_of_sort old_ord
  @ LatticeS.formula_of_sort old_lat,
  NumS.num_to_formula more_num @ OrderS.formula_of_sort more_ord
  @ LatticeS.formula_of_sort more_lat

let reachable_assert_msg = "assert false is reachable"

let is_reachable_assert = function
  | NoAnswer (_, msg, _, _) | Contradiction (_, msg, _, _) ->
    msg = reachable_assert_msg
  | _ -> false

let check_neg_clause q ans (cnj, loc) =
  try
    let {cnj_typ=_; cnj_num=num_cn; cnj_ord=ord_cn; cnj_lat=lat_cn; cnj_so=_} =
      unify ~use_quants:false q.op (ans @ cnj) in
    if num_cn = [] && ord_cn = [] && lat_cn = [] then
      raise (NoAnswer (Type_sort, reachable_assert_msg, None, loc));
    let num_sat =
      num_cn = [] ||
      (Aux.is_right (NumS.satisfiable num_cn) &&
       NumS.satisfiable_sorted ~max_rows:!NumS.search_max_rows num_cn) in
    let ord_sat = ord_cn = [] || Aux.is_right (OrderS.satisfiable ord_cn) in
    let lat_sat = lat_cn = [] || Aux.is_right (LatticeS.satisfiable lat_cn) in
    if num_sat && ord_sat && lat_sat then
      let sort =
        if lat_cn <> [] && num_cn = [] && ord_cn = [] then Lattice_sort
        else if ord_cn <> [] && num_cn = [] then Order_sort
        else Num_sort in
      raise (NoAnswer (sort, reachable_assert_msg, None, loc))
  with Contradiction _ -> ()

let discard_of_sep ~empty_disc sort s_discard =
  (* The complication is because we do not always do alien subterm dissociation. *)
  let disc =
    match sort with
    | Type_sort ->
      (* Abduction answer variables do not have an effect on checking the
         discard list anyway. *)
      {empty_disc with at_typ = [], s_discard.cnj_typ}
    | Int_sort | Num_sort ->
      {empty_disc with at_num = s_discard.cnj_num}
    | Order_sort ->
      {empty_disc with at_ord = s_discard.cnj_ord}
    | Lattice_sort ->
      {empty_disc with at_lat = s_discard.cnj_lat} in
  if disc <> empty_disc || sort <> Type_sort then sort, disc
  else if s_discard.cnj_num <> [] then
    Num_sort, {empty_disc with at_num = s_discard.cnj_num}
  else if s_discard.cnj_ord <> [] then
    Order_sort, {empty_disc with at_ord = s_discard.cnj_ord}
  else if s_discard.cnj_lat <> [] then
    Lattice_sort, {empty_disc with at_lat = s_discard.cnj_lat}
  else sort, empty_disc

let add_discard sort s_discard discard =
  match sort with
  | Type_sort ->
    {discard with at_typ = s_discard.at_typ :: discard.at_typ}
  | Int_sort | Num_sort ->
    {discard with at_num = s_discard.at_num :: discard.at_num}
  | Order_sort ->
    {discard with at_ord = s_discard.at_ord :: discard.at_ord}
  | Lattice_sort ->
    {discard with at_lat = s_discard.at_lat :: discard.at_lat}

(* Pure-lattice progress check for continuing past [!timeout_count] without
   changing the timeout behavior of type, numeric, or order inference.
   Termination argument:
   1. A finite set of declared generators and predicate parameters generates
      a finite free distributive lattice, leaving only finitely many
      semantically distinct lattice constraint formulas (up to
      [LatticeS.equiv_formula]).
   2. Once non-lattice components have converged, [pure_lattice_progress]
      keys each pass by the semantic snapshot [(rol2, sol2, discard_lat)],
      comparing [rol2] and [sol2] entrywise by [LatticeS.equiv_formula] and
      comparing [discard_lat] as a set modulo [LatticeS.equiv_formula]
      (and [LatticeS.abd] also filters out candidates implying any discard,
      so [discard_lat] holds only semantically distinct entries).
   3. Because the quotient state space is finite, [seen] can grow only
      finitely many times. If an earlier semantic state recurs without
      converging, [pure_lattice_progress] returns [false], so the loop
      immediately halts with [exhausted] ("Answers do not converge"). *)
let pure_lattice_parts ~dissoc_abdsj ~dropped_from_sol ~rol1 ~rol2 ~sol1 ~sol2 =
  if not !pure_lattice_budget_bypass || dissoc_abdsj || dropped_from_sol then None else
  let non_lat_part phi =
    List.filter (function A (Lattice_atom _) -> false | _ -> true) phi in
  let lat_part phi =
    map_some (function A (Lattice_atom a) -> Some a | _ -> None) phi in
  let non_lat_same_sol = List.for_all2 (fun (_, (_, a2)) (_, (_, a1)) ->
      subformula (non_lat_part a2) (non_lat_part a1)) sol2 sol1 in
  let non_lat_same_rol = List.for_all2 (fun (_, (_, a2)) (_, (_, a1)) ->
      let n1 = non_lat_part a1 and n2 = non_lat_part a2 in
      subformula n2 n1 && subformula n1 n2) rol2 rol1 in
  if not (non_lat_same_sol && non_lat_same_rol) then None else
  let snap_rol = List.map (fun (i, (_, a)) -> i, lat_part a) rol2 in
  let snap_sol = List.map (fun (i, (_, a)) -> i, lat_part a) sol2 in
  let has_lat =
    List.exists (fun (_, l) -> l <> []) snap_rol
    || List.exists (fun (_, l) -> l <> []) snap_sol in
  if not has_lat then None else Some (snap_rol, snap_sol)

let pure_lattice_progress ~seen ~dissoc_abdsj ~dropped_from_sol
    ~rol1 ~rol2 ~sol1 ~sol2 ~discard_lat =
  match pure_lattice_parts ~dissoc_abdsj ~dropped_from_sol ~rol1 ~rol2 ~sol1 ~sol2 with
  | None -> false
  | Some (snap_rol, snap_sol) ->
  let snap = snap_rol, snap_sol, discard_lat in
  let subset_discard d1 d2 =
    List.for_all (fun f1 -> List.exists (LatticeS.equiv_formula f1) d2) d1 in
  let same_snap (r1, s1, d1) (r2, s2, d2) =
    subset_discard d1 d2 && subset_discard d2 d1 &&
    List.length r1 = List.length r2 &&
    List.length s1 = List.length s2 &&
    List.for_all2 (fun (i1, f1) (i2, f2) ->
        i1 = i2 && LatticeS.equiv_formula f1 f2) r1 r2 &&
    List.for_all2 (fun (i1, f1) (i2, f2) ->
        i1 = i2 && LatticeS.equiv_formula f1 f2) s1 s2 in
  if List.exists (same_snap snap) !seen then false
  else (seen := snap :: !seen; true)

let hidden_extremum_msg = Infer.hidden_extremum_msg
let unreachable_arm_msg = Infer.unreachable_arm_msg

let hidden_extremum_budget = 12
let hidden_extremum_row_budget () = max 20000 !NumS.search_max_rows
let hidden_extremum_budget_msg =
  "Too many min/max requirements on hidden indices to verify"

(* Explicit iteration and numeric budget stops; term-abduction step timeouts
   are excluded because discarding the only valid type can spin term search. *)
let is_solver_limit_with (flags : Defs.solver_flags) = function
  | NoAnswer (Type_sort, "Answers do not converge", _, _) -> true
  | NoAnswer (Num_sort, msg, _, _) ->
    msg = NumS.abd_projection_limit_msg
    || msg = NumS.case_split_limit_msg
    || msg = NumS.guard_search_limit_msg
    || msg = NumS.guard_projection_limit_msg
    || (msg = "numerical abduction failed"
        && (flags.num_timeout || flags.num_candidates || flags.num_fail))
  | Contradiction (Num_sort, msg, _, _) -> msg = hidden_extremum_budget_msg
  | _ -> false

let is_solver_limit exn =
  is_solver_limit_with
    { Defs.empty_solver_flags with
      num_timeout = !NumS.abd_timeout_flag;
      num_candidates = !NumS.abd_candidates_flag;
      num_fail = !NumS.abd_fail_flag }
    exn

let owner_predicate q b = PredVarU (q.find_chi b, TVar b, dummy_loc)

type export = {
  owner : var_name;
  guard : NumDefs.formula;
  instantiated : NumDefs.formula;
  refusal : exn;
}

type extremum_check =
  | Covered of NumDefs.formula option
  | Export of export

(* The final residual is assumed at every negative branch, and it is
   dropped when the scheme is published. The solver can leave a min/max
   atom that relates a universal index
   (a scheme parameter, a pattern-bound index, or an opened existential
   witness) to a hidden index, one that is neither universal nor a
   parameter. Group the residual's numeric atoms by shared hidden indices;
   equations join a group, so an alias of an index counts as that index.
   Any group with an extremum and at least one non-hidden key must have
   witnesses for its hidden indices at every admitted tuple of keys,
   respecting quantifier order: a hidden index quantified before a
   universal key cannot vary with it.

   Three layers decide a group:
   1. Unconditionally under the owning predicates' solved invariants (fast
      path; total extrema such as [k = max(n, 3)] pass here and stay in
      the residual).
   2. The unconditional obligation fallback (#70, #180): abduction can add
      atoms to the residual that no branch requires, so resolve each
      type-live branch's conclusion in its own premise type context (keeping
      GADT arms that refine a type variable differently decoupled while
      anchoring shared unrefined conclusion type equalities across arms),
      group with the residual's equations, and check under the owning
      invariants.
   3. The branch-premise obligation check (#76, #128, #180): a requirement on
      a pattern-bound or guarded index may hold only under its branch's
      premise (constructor guard, [when] guard, or opened postcondition).
      Each relevant live branch is prepared under its own premise (with
      shared unrefined conclusion type equalities anchored across arms and
      strictly outer defining equalities eliminated where scope allows).
      When the prepared branches form a premise chain with no witness before
      any public key, each branch is checked independently. Otherwise all
      prepared branches are checked jointly under their own guards,
      eliminating alternating quantifier blocks in [q.cmp_v] order.

   When layer 2 or 3 accepts a group, only conclusions whose whole premise
   the invariants imply replace it in the returned numeric residual, so a
   branch-conditional requirement never leaks into an unrelated
   [assert false] check. A replacement can join groups that were checked
   apart, so the returned residual is rechecked unconditionally as a whole
   with no fallback. A failed group may instead propose a linear guard
   for one owner. Its hidden indices must all follow its keys, and the
   guard must preserve live branch premises. The caller replays inference
   with that guard before trusting the residual. *)
let check_hidden_extrema q ~can_export ?(check_strategy = true) ~written ~brs rol sol residual =
  let owners = List.filter (fun b -> not (q.is_chiK (q.find_chi b))) q.negbs in
  let owned b = Hashtbl.find q.b_vs b in
  let params = List.fold_left (fun vs b -> VarSet.union vs (owned b))
      VarSet.empty owners in
  let is_public v = VarSet.mem v params || q.uni_v v in
  let hidden a = VarSet.filter (fun v -> not (is_public v))
      (NumDefs.fvs_atom a) in
  let extremum = function
    | NumDefs.Opti _ | NumDefs.Subopti _ -> true | _ -> false in
  let rec group vs post rest =
    let joined, rest = List.partition
        (fun a -> not (VarSet.is_empty (VarSet.inter vs (hidden a)))) rest in
    if joined = [] then vs, post, rest
    else group (List.fold_left (fun vs a -> VarSet.union vs (hidden a)) vs joined)
        (joined @ post) rest in
  let instance b = sb_atom_pred q false rol sol (owner_predicate q b) in
  let invariant_of bs = (solve ~use_quants:false q.op (concat_map instance bs)).cnj_num in
  let solved_residual = solve ~use_quants:false q.op residual in
  let ty_res = to_formula solved_residual.cnj_typ in
  let residual = solved_residual.cnj_num in
  let align_written b =
    let solved = solve ~use_quants:false q.op (ty_res @ instance b) in
    let shape = subst_typ solved.cnj_typ (TVar b) in
    let interface = fvs_typ shape in
    let keep = VarSet.inter interface (owned b) in
    let pre = match written with
      | Some (id, ty, pre) when id = q.find_chi b ->
        (* Align the two types before reading the written bounds in
           the owner's coordinates. Branch-local facts play no part. *)
        let pre = (solve ~use_quants:false q.op
                     (Eqty (shape, ty, formula_loc pre) :: pre)).cnj_num in
        let _, _, pre = NumS.separate_subst q.op ~keep ~apply:true pre in
        pre
      | _ -> [] in
    keep, pre in
  (* Carry the definition's written precondition in the owner's coordinates so
     the hidden-index check sees bounds that normalization or abduction did not
     copy into [sol], including written extrema. *)
  let written_bounds_of =
    let table = Hashtbl.create 2 in
    fun b ->
      match Hashtbl.find_opt table b with
      | Some pre -> pre
      | None ->
        let pre =
          if written = None then []
          else
            try
              let keep, pre = align_written b in
              if pre = [] then []
              else
                let extra_vs = VarSet.diff (NumDefs.fvs_formula pre) keep in
                let pre =
                  if VarSet.is_empty extra_vs then pre
                  else
                    let sb = VarSet.fold (fun v m ->
                        VarMap.add v (freshen_var v) m) extra_vs VarMap.empty in
                    List.map (NumDefs.hvsubst_atom sb) pre in
                (match NumS.satisfiable ~max_rows:(hidden_extremum_row_budget ())
                         (invariant_of [b] @ pre) with
                 | Left _ -> []
                 | Right _ -> pre)
            with Contradiction _ | Not_found | NumS.Projection_limit _ -> []
               (* align_written calls NumS.separate_subst, which overflows int on oversized coefficients. *)
               | Failure msg when msg = "int_of_big_int" -> [] in
        Hashtbl.add table b pre;
        pre in
  (* Drop satisfiable written components disconnected from [seeds], and fall back
     to linear written bounds when connected extrema exceed the check budget so
     the unbounded single-clause check cannot blow up on guard-only extrema. *)
  let relevant_written seeds pre =
    let rec collect vs acc rest =
      let joined, rest = List.partition
          (fun a -> not (VarSet.is_empty (VarSet.inter vs (NumDefs.fvs_atom a)))) rest in
      if joined = [] then acc
      else
        let vs = List.fold_left (fun vs a ->
            VarSet.union vs (NumDefs.fvs_atom a)) vs joined in
        collect vs (joined @ acc) rest in
    let conn = collect seeds [] pre in
    if List.length (List.filter extremum conn) > hidden_extremum_budget then
      List.filter (fun a -> not (extremum a)) conn
    else conn in
  let owner_invariant keys =
    let matching = List.filter
        (fun b -> not (VarSet.is_empty (VarSet.inter keys (owned b)))) owners in
    let base = invariant_of matching in
    let seeds = VarSet.union keys (NumDefs.fvs_formula base) in
    base @ concat_map (fun b -> relevant_written seeds (written_bounds_of b)) matching in
  let is_num_live prem_num =
    let adm = owner_invariant (NumDefs.fvs_formula prem_num) @ prem_num in
    Aux.is_right (NumS.satisfiable adm) in
  let num_eqs = List.filter (function NumDefs.Eq _ -> true | _ -> false) in
  (* The residual's equations name a branch's local indices by the
     parameters they stand for. *)
  let aliases = num_eqs residual in
  let numeric phi =
    try Some (solve ~use_quants:false q.op phi).cnj_num with Contradiction _ -> None in
  (* Shared lazy branch table preserving [sb_formula_pred] order, since
     [matchup_vars] mutates [q]. *)
  let clauses = lazy (
    let invariant =
      try Some (satisfiable q empty_state (concat_map instance owners))
      with Contradiction _ -> None in
    List.map (fun (_, raw_prem, concl) ->
        let prem = sb_formula_pred q false rol sol raw_prem in
        (* The whole premise, type equations included. *)
        let unconditional =
          match invariant with
          | None -> false
          | Some invariant ->
            try implies q invariant prem
            with Contradiction _ -> false in
        raw_prem, prem, unconditional, sb_formula_pred q true rol sol concl) brs) in
  let ty_eqs = List.filter (function Eqty _ -> true | _ -> false) in
  let ty_vars_of a =
    VarSet.filter (fun v -> var_sort v = Type_sort) (fvs_atom a) in
  let outer_concls_of rows raw_prem =
    concat_map (fun (p, _, _, c) ->
        if subformula p raw_prem && not (subformula raw_prem p) then c else []) rows in
  let prem_solved_of rows raw_prem prem =
    try Some (solve ~use_quants:false q.op
                (ty_res @ ty_eqs (outer_concls_of rows raw_prem) @ prem))
    with Contradiction _ -> None in
  let prem_num_of rows raw_prem prem =
    match prem_solved_of rows raw_prem prem with
    | None -> None
    | Some s -> Some s.cnj_num in
  (* Couple conclusion type equalities that survive per-branch premise solving
     whenever a type variable is shared across at least two branches or
     precedes a public key under [q.cmp_v] (preserving outer type scope even
     when nested branches inherit the binding). Each newly bound type variable
     [a] gets fresh numeric anchors at [a]'s quantifier scope so both hidden
     and public indices link symmetrically without leaking into arms that
     refine [a]. *)
  let anchor_shared_ty ~public_vars new_ty_lists =
    let ty_counts = List.fold_left (fun acc new_ty ->
        let tvs = List.fold_left (fun s a ->
            VarSet.union s (ty_vars_of a)) VarSet.empty new_ty in
        VarSet.fold (fun v m ->
            let n = match VarMap.find_opt v m with Some n -> n | None -> 0 in
            VarMap.add v (n + 1) m) tvs acc)
      VarMap.empty new_ty_lists in
    let needs_anchor a =
      VarSet.exists (fun v ->
          (match VarMap.find_opt v ty_counts with Some n -> n >= 2 | None -> false) ||
          VarSet.exists (fun u -> q.cmp_v v u = Left_of) public_vars)
        (ty_vars_of a) in
    let kept_per_branch = List.map (List.filter needs_anchor) new_ty_lists in
    let kept_all = List.concat kept_per_branch in
    if kept_all = [] then
      Some (VarSet.empty, VarMap.empty, List.map (fun _ -> []) new_ty_lists)
    else
      try
        let base_ty = solved_residual.cnj_typ in
        let solved = solve ~use_quants:false q.op (ty_res @ kept_all) in
        let extra_req = ref VarSet.empty in
        let anchors = ref VarMap.empty in
        let anchored_eqs = VarMap.fold (fun a (t, loc) acc ->
            if VarMap.mem a base_ty then acc
            else
              let num_vs = VarSet.filter
                  (fun v -> is_numeric_sort (var_sort v)) (fvs_typ t) in
              let fresh_sb = VarSet.fold (fun v sb ->
                  let fv = freshen_var v in
                  extra_req := VarSet.add fv !extra_req;
                  anchors := VarMap.add fv a !anchors;
                  VarMap.add v (TVar fv, loc) sb) num_vs VarMap.empty in
              let t = if VarMap.is_empty fresh_sb then t
                else subst_typ fresh_sb t in
              Eqty (TVar a, t, loc) :: acc) solved.cnj_typ [] in
        let anchored_sb =
          (solve ~use_quants:false q.op (ty_res @ anchored_eqs)).cnj_typ in
        let link_nums = List.map (fun kept ->
            if kept = [] then []
            else (solve ~use_quants:false ~sb:anchored_sb q.op kept).cnj_num)
          kept_per_branch in
        Some (!extra_req, !anchors, link_nums)
      with Contradiction _ -> None in
  let public_vars_of nums_of rows_used =
    let add_pub acc f =
      VarSet.union acc (VarSet.filter is_public (NumDefs.fvs_formula f)) in
    List.fold_left (fun acc ((_, _, prem_num, _, _) as row) ->
        add_pub (add_pub acc prem_num) (nums_of row))
      (add_pub VarSet.empty aliases) rows_used in
  (* Per-branch obligations resolved under each branch's own premise type
     context, plus unconditional conclusions whose whole premise the invariants
     imply. Layer 2 uses unfiltered per-branch numeric obligations; Layer 3
     relevance subtracts equalities already derived from [ty_res @ ty_eqs prem]
     alone so redundant premise equalities never pull an unrelated arm in. *)
  let obligations = lazy (
    let rows = Lazy.force clauses in
    match numeric (concat_map (fun (_, _, u, c) -> if u then c else []) rows) with
    | None -> None
    | Some facts ->
      (* Premise solving drops type contradictions. Numeric contradictions
         stay until the fallback to numerically live rows below. *)
      let live_rows = map_some (fun (raw_prem, prem, _, concl) ->
          match prem_solved_of rows raw_prem prem with
          | None -> None
          | Some solved_prem ->
            let prem_typ = solved_prem.cnj_typ in
            let concl_solved =
              if concl = [] then Some ([], [], [])
              else
                let prem_only = match numeric (ty_res @ ty_eqs prem) with
                  | None -> [] | Some c -> c in
                match solve ~use_quants:false ~sb:prem_typ q.op concl with
                | exception Contradiction _ -> None
                | full ->
                  let concl_num = List.filter (fun a ->
                      not (List.exists (NumDefs.eq_atom a) prem_only))
                    full.cnj_num in
                  (* [full.cnj_typ] is idempotent, so bindings outside
                     [dom(prem_typ)] normalize branch-local alias chains and
                     expose unrefined variables reached through refined ones. *)
                  let new_ty = VarMap.fold (fun a (t, loc) acc ->
                      if VarMap.mem a prem_typ then acc
                      else Eqty (TVar a, t, loc) :: acc) full.cnj_typ [] in
                  Some (full.cnj_num, concl_num, new_ty) in
            Some (raw_prem, prem, solved_prem.cnj_num, concl, concl_solved))
        rows in
      let build_with rows_used =
        let public_vars = public_vars_of (fun (_, _, _, _, cs) ->
            match cs with None -> [] | Some (full_num, _, _) -> full_num) rows_used in
        let new_ty_lists = List.map (fun (_, _, _, _, cs) ->
            match cs with None -> [] | Some (_, _, new_ty) -> new_ty) rows_used in
        match anchor_shared_ty ~public_vars new_ty_lists with
        | None -> None
        | Some (_, oblig_anchors, link_nums) ->
          let has_concl_contra = ref false in
          let all_l2_parts = ref [] in
          let branch_obligs =
            List.map2 (fun (raw_prem, prem, prem_num, concl, cs) link_num ->
                let oblig_opt = match cs with
                  | None -> has_concl_contra := true; None
                  | Some (full_num, concl_num, new_ty) ->
                    all_l2_parts := (full_num @ link_num) :: !all_l2_parts;
                    Some (concl_num @ link_num, new_ty) in
                raw_prem, prem, prem_num, concl, oblig_opt)
              rows_used link_nums in
          let all_l2 = List.concat (List.rev !all_l2_parts) in
          let all_rel = concat_map (fun (_, _, _, _, ob) ->
              match ob with None -> [] | Some (nums, _) -> nums) branch_obligs in
          Some (all_l2 @ aliases, all_rel @ aliases, oblig_anchors,
                !has_concl_contra, branch_obligs, facts @ aliases) in
      match build_with live_rows with
      | Some _ as res -> res
      | None ->
        (* A numerically unreachable arm can disagree on an unrefined type
           variable without invalidating live arms; retry on live arms only. *)
        build_with (List.filter (fun (_, _, prem_num, _, _) -> is_num_live prem_num) live_rows)) in
  let scope_var anchors v =
    match VarMap.find_opt v anchors with Some a -> a | None -> v in
  (* Build quantifier blocks from outermost to innermost by grouping witnesses
     by the set of public keys each precedes under [q.cmp_v]. If those sets
     do not form a nested chain (e.g. a non-preorder test [cmp_v]), fall back
     soundly to the promoted split. [anchors] maps synthetic witness variables
     back to the type variable whose quantifier scope they inherit. *)
  let build_quant_prefix ~anchors ~all_keys ~all_witnesses =
    let univ_keys = VarSet.filter is_public all_keys in
    let non_pub_keys = VarSet.diff all_keys univ_keys in
    let inner, outer = VarSet.partition
        (fun w -> not (VarSet.exists (fun u -> q.cmp_v (scope_var anchors w) u = Left_of) univ_keys))
        all_witnesses in
    let promoted =
      (if VarSet.is_empty outer then [] else [NumS.Exists outer]) @
      (if VarSet.is_empty all_keys then [] else [NumS.Forall all_keys]) @
      (if VarSet.is_empty inner then [] else [NumS.Exists inner]) in
    if VarSet.is_empty all_witnesses || VarSet.is_empty univ_keys then
      promoted, promoted, inner
    else
      let by_after =
        VarSet.fold (fun w acc ->
            let sw = scope_var anchors w in
            let after = VarSet.filter (fun u -> q.cmp_v sw u = Left_of) univ_keys in
            let rec insert = function
              | [] -> [after, VarSet.singleton w]
              | (s, ws) :: rest when VarSet.equal s after -> (s, VarSet.add w ws) :: rest
              | item :: rest -> item :: insert rest in
            insert acc)
          all_witnesses [] in
      let groups = List.sort (fun (s1, _) (s2, _) ->
          compare (VarSet.cardinal s2) (VarSet.cardinal s1)) by_after in
      let rec is_nested = function
        | [] | [_] -> true
        | (s1, _) :: ((s2, _) :: _ as rest) ->
          VarSet.subset s2 s1 && is_nested rest in
      if not (is_nested groups) then promoted, promoted, inner
      else
        let push_forall vs acc =
          if VarSet.is_empty vs then acc else NumS.Forall vs :: acc in
        let push_exists vs acc =
          if VarSet.is_empty vs then acc else NumS.Exists vs :: acc in
        let rec build prev_keys acc = function
          | [] -> List.rev (push_forall (VarSet.union prev_keys non_pub_keys) acc)
          | [(s, ws)] when VarSet.is_empty s ->
            let acc = push_forall (VarSet.union prev_keys non_pub_keys) acc in
            List.rev (push_exists ws acc)
          | (s, ws) :: rest ->
            let slice = VarSet.diff prev_keys s in
            let acc = push_forall slice acc in
            let acc = push_exists ws acc in
            build s acc rest in
        build univ_keys [] groups, promoted, inner in
  let has_alternation prefix =
    let foralls = List.fold_left (fun n -> function
        | NumS.Forall _ -> n + 1 | NumS.Exists _ -> n) 0 prefix in
    foralls >= 2 in
  let with_owner_admission ?(dedup_extra=false) (witnesses_i, extra_admission, post_i) =
    let keys_i = VarSet.diff (NumDefs.fvs_formula post_i) witnesses_i in
    let base_keys_i = VarSet.union keys_i (NumDefs.fvs_formula extra_admission) in
    let owner_admission = owner_invariant base_keys_i in
    (* Drop extra atoms already in the owner admission. A proposed cell
       carries written bounds even when the owner admission filters them
       out or freshens their private variables. *)
    let extra_admission =
      if dedup_extra then
        List.filter (fun a -> not (List.exists (NumDefs.eq_atom a) owner_admission))
          extra_admission
      else extra_admission in
    witnesses_i, owner_admission @ extra_admission, post_i in
  let witness_vars clauses =
    List.fold_left (fun acc (ws, _, _) -> VarSet.union acc ws) VarSet.empty clauses in
  let admission_mentions_witness witnesses clauses =
    List.exists (fun (_, adm, _) ->
        not (VarSet.disjoint witnesses (NumDefs.fvs_formula adm))) clauses in
  (* [Some true] when witnesses exist at every admitted key, [None] when
     the group is past the budget. *)
  let check_quantified_clauses ?(anchors=VarMap.empty) clauses_list =
    let all_witnesses = witness_vars clauses_list in
    if admission_mentions_witness all_witnesses clauses_list then Some false
    (* Projection splits every extremum into its two arms. *)
    else if List.exists (fun (_, _, post_i) ->
        List.length (List.filter extremum post_i) > hidden_extremum_budget) clauses_list
    then None
    else
      let active = List.filter (fun (_, _, post_i) -> post_i <> []) clauses_list in
      if active = [] then Some true
      else
        let post_vars = List.fold_left (fun acc (_, _, p) ->
            VarSet.union acc (NumDefs.fvs_formula p)) VarSet.empty active in
        let active_witnesses = VarSet.inter all_witnesses post_vars in
        let all_keys = VarSet.diff
            (List.fold_left (fun acc (_, adm, p) ->
                 VarSet.union acc (VarSet.union (NumDefs.fvs_formula adm)
                                     (NumDefs.fvs_formula p)))
               VarSet.empty active)
            active_witnesses in
        let exact, promoted, inner =
          build_quant_prefix ~anchors ~all_keys ~all_witnesses:active_witnesses in
        let run_qe prefix pairs =
          try Some (NumS.quantified_clauses_valid
                      ~max_rows:(hidden_extremum_row_budget ())
                      ~prefix pairs)
          with NumS.Projection_limit _ | NumS.Nonlinear_elimination -> None
             (* Quantified elimination exports projected cells to int-based formulas; fail closed on overflow. *)
             | Failure msg when msg = "int_of_big_int" -> None
             | Not_found -> Some false in
        match active with
        | [_, admission, post] ->
          (* Keep the lazy, unbounded single-clause check as the fast path so
             existing acceptances keep their cost and verdict. *)
          let fast =
            try Some (NumS.common_result_possible ~keys:all_keys
                        ~witnesses:inner ~admissions:[admission] ~post [])
            with NumS.Nonlinear_elimination -> None
               | Not_found -> Some false in
          if fast = Some true || not (has_alternation exact) then fast
          else run_qe exact [admission, post]
        | _ ->
          let pairs = List.map (fun (_, adm, post) -> adm, post) active in
          if has_alternation exact then
            match run_qe promoted pairs with
            | Some true -> Some true
            | Some false -> run_qe exact pairs
            | None -> None
          else run_qe exact pairs in
  let witnessed ?(anchors=VarMap.empty) ?(extra_admission=[]) witnesses post =
    check_quantified_clauses ~anchors
      [with_owner_admission ~dedup_extra:true (witnesses, extra_admission, post)] in
  (* Eliminate defining equalities from strictly outer branches so guard
     operands and [let] arithmetic resolve to universal indices without
     importing abduced residual equations or current-branch conclusions. *)
  let outer_eq_subst rows raw_prem prem =
    let outer_concls = outer_concls_of rows raw_prem in
    match numeric (ty_res @ ty_eqs prem @ outer_concls) with
    | None -> VarMap.empty
    | Some outer_num ->
      let eqs = num_eqs outer_num in
      if eqs = [] then VarMap.empty
      else
        let keep = VarSet.filter is_public (NumDefs.fvs_formula eqs) in
        try
          let _, nsb, _ = NumS.separate_subst q.op ~keep ~apply:false eqs in
          nsb
        with Contradiction _ -> VarMap.empty in
  let check_branch_obligations oblig_anchors required branch_obligs =
    let rows = Lazy.force clauses in
    let relevant = List.filter (fun (_, _, _, concl, oblig_opt) ->
        if concl = [] then false else
        match oblig_opt with
        | None -> true
        | Some (nums, _) ->
          List.exists (fun a ->
              not (VarSet.is_empty (VarSet.inter required (hidden a)))) nums)
      branch_obligs in
    let relevant_live = List.filter
        (fun (_, _, prem_num, _, _) -> is_num_live prem_num) relevant in
    if relevant_live = [] then Some true
    else
      let required =
        VarSet.filter (fun v -> not (VarMap.mem v oblig_anchors)) required in
      let public_vars = public_vars_of (fun (_, _, _, _, oblig_opt) ->
          match oblig_opt with None -> [] | Some (nums, _) -> nums) relevant_live in
      let joint_ty_opt =
        let new_ty_lists = List.map (fun (_, _, _, _, oblig_opt) ->
            match oblig_opt with None -> [] | Some (_, new_ty) -> new_ty)
          relevant_live in
        anchor_shared_ty ~public_vars new_ty_lists in
      match joint_ty_opt with
      | None -> Some false
      | Some (extra_required, anchors, link_nums) ->
        let required = VarSet.union required extra_required in
        let relevant_with_links = List.combine relevant_live link_nums in
        let raw_clauses = List.map (fun ((raw_prem, prem, prem_num, _, _), _) ->
            let active_concl = concat_map (fun (p, _, _, c) ->
                if subformula p raw_prem then c else []) rows in
            let active_links = concat_map (fun ((p, _, _, _, _), ln) ->
                if subformula p raw_prem then ln else []) relevant_with_links in
            match numeric (ty_res @ ty_eqs prem @ active_concl) with
            | None ->
              let contra = [NumDefs.Leq (Cst (1, 1), Cst (0, 1), dummy_loc)] in
              raw_prem, prem_num, VarSet.empty, contra, VarMap.empty
            | Some concl_num ->
              let required_b, post_b, _ =
                group required [] (concl_num @ active_links @ aliases) in
              (* Restrict [outer_eq_subst] locally for quantified proofs so an
                 outer witness is never erased into a later universal key. *)
              let nsb =
                VarMap.filter (fun v t ->
                    not (VarSet.exists (fun u -> q.cmp_v (scope_var anchors v) u = Left_of)
                           (NumDefs.fvs_term t)))
                  (outer_eq_subst rows raw_prem prem) in
              raw_prem, prem_num, required_b, post_b, nsb)
          relevant_with_links in
        let witness_counts = List.fold_left (fun acc (_, _, req_b, _, _) ->
            VarSet.fold (fun v m ->
                let n = match VarMap.find_opt v m with Some n -> n | None -> 0 in
                VarMap.add v (n + 1) m) req_b acc)
          VarMap.empty raw_clauses in
        let shared_witness v =
          match VarMap.find_opt v witness_counts with Some n -> n >= 2 | None -> false in
        let prepared = List.map (fun (raw_prem, prem_num, required_b, post_b, nsb) ->
            let subst = if VarMap.is_empty nsb then fun f -> f
              else List.map (NumDefs.nsubst_atom nsb) in
            let prem_num = subst prem_num in
            let kept_eqs = VarMap.fold (fun v t acc ->
                if VarSet.mem v required_b && shared_witness v then
                  NumDefs.Eq (Lin (1, 1, v), t, dummy_loc) :: acc
                else acc) nsb [] in
            let post_b = kept_eqs @ subst post_b in
            let required_b = VarSet.inter required_b (NumDefs.fvs_formula post_b) in
            raw_prem, with_owner_admission (required_b, prem_num, post_b))
          raw_clauses in
        let clauses_prepared = List.map snd prepared in
        let all_witnesses = witness_vars clauses_prepared in
        if admission_mentions_witness all_witnesses clauses_prepared then Some false
        else
          let is_chain = List.for_all (fun (p1, _) ->
              List.for_all (fun (p2, _) -> subformula p1 p2 || subformula p2 p1)
                prepared) prepared in
          (* Independent per-branch checks are sound on a chain only when no
             shared witness precedes any public key of the prepared clauses. *)
          let has_outer_witness =
            match clauses_prepared with
            | [] | [_] -> false
            | _ ->
              let all_public = VarSet.filter is_public
                  (List.fold_left (fun acc (_, adm, post) ->
                       VarSet.union acc (VarSet.union (NumDefs.fvs_formula adm)
                                           (NumDefs.fvs_formula post)))
                     VarSet.empty clauses_prepared) in
              VarSet.exists (fun w ->
                  VarSet.exists (fun u -> q.cmp_v (scope_var anchors w) u = Left_of) all_public)
                all_witnesses in
          if is_chain && not has_outer_witness then
            let combine acc verdict = match acc, verdict with
              | Some false, _ | _, Some false -> Some false
              | None, _ | _, None -> None
              | Some true, Some true -> Some true in
            List.fold_left (fun acc clause ->
                if acc = Some false then acc
                else combine acc (check_quantified_clauses ~anchors [clause]))
              (Some true) clauses_prepared
          else
            check_quantified_clauses ~anchors clauses_prepared in
  let keeps_live_branches cell =
    let rows = Lazy.force clauses in
    List.for_all (fun (raw_prem, prem, _, _) ->
        match prem_num_of rows raw_prem prem with
        | None -> true
        | Some prem_num ->
          let sb = outer_eq_subst rows raw_prem prem in
          let subst = List.map (NumDefs.nsubst_atom sb) in
          let prem_sub = subst prem_num in
          let cell_sub = subst cell in
          let seeds = VarSet.union (NumDefs.fvs_formula prem_sub)
              (NumDefs.fvs_formula cell_sub) in
          let owner_written = concat_map (fun b ->
              if List.exists (function PredVarU (_, TVar b', _) -> b' = b | _ -> false) raw_prem
              then relevant_written seeds (written_bounds_of b) else []) owners in
          match NumS.satisfiable (owner_written @ prem_sub) with
          | Left _ -> true
          | Right state ->
            match NumS.satisfiable ~state cell_sub with
            | Left _ -> false | Right _ -> true) rows in
  let proposal witnesses post keys refusal =
    match List.filter (fun b -> VarSet.subset keys (owned b)) owners with
    | [b] when Strategy.is_enabled Strategy.export_precondition ->
      (try
         let keep, written = align_written b in
         let base = invariant_of [b] in
         let admission = base @ written in
         let admitted_keys = VarSet.union keys (NumDefs.fvs_formula admission) in
         if not (VarSet.subset admitted_keys keep) ||
            not (VarSet.is_empty (VarSet.inter admitted_keys witnesses)) ||
            VarSet.exists (fun w ->
                VarSet.exists (fun u -> q.cmp_v w u = Left_of) admitted_keys) witnesses
         then raise Not_found;
         match NumS.project_single_cell ~max_rows:10000 ~vars:witnesses ~admission post with
         | Some cell ->
           let state = NumS.satisfiable_exn (base @ cell) in
           let cell = cell @ List.filter (fun a -> not (NumS.implies_cnj state [a])) written in
           if witnessed ~extra_admission:cell witnesses post <> Some true ||
              not (keeps_live_branches cell)
           then raise Not_found;
           let renaming = Hashtbl.find q.b_renaming b in
           let inverse = VarSet.fold (fun v inverse ->
               let formals = VarMap.filter (fun _ w -> v = w) renaming in
               match VarSet.elements (varmap_domain formals) with
               | [formal] -> VarMap.add v formal inverse
               | [] when not (VarMap.mem v renaming) -> inverse
               | _ -> raise Not_found) (NumDefs.fvs_formula cell) VarMap.empty in
           let guard = List.map (NumDefs.hvsubst_atom inverse) cell in
           if not check_strategy || Strategy.on Strategy.export_precondition
           then Some (Export {owner=b; guard; instantiated=cell; refusal})
           else None
         | _ -> None
       with Not_found | NumS.Projection_limit _ | NumS.Nonlinear_elimination | Contradiction _ -> None
          (* align_written and project_single_cell export source-level guards that must fit in int. *)
          | Failure msg when msg = "int_of_big_int" -> None)
    | _ -> None in
  let exception Proposed of extremum_check in
  (* The first pass starts a group at each extremum. The recheck of a
     replaced residual starts one at every atom with a hidden index, since
     a replacement can leave a restriction with no extremum in it. *)
  let rec check ~fallback replaced kept atoms =
    match List.find_opt
            (fun a -> (extremum a || not fallback) && not (VarSet.is_empty (hidden a)))
            atoms with
    | None -> replaced, kept @ atoms
    | Some seed ->
      let witnesses, post, rest = group (hidden seed) [] atoms in
      let keys = VarSet.diff (NumDefs.fvs_formula post) witnesses in
      let loc = match List.filter (fun l -> l <> dummy_loc)
                        (List.map NumDefs.atom_loc (seed :: post)) with
        | l :: _ -> l | [] -> dummy_loc in
      let fail msg = raise (Contradiction (Num_sort, msg, None, loc)) in
      let verdict = if VarSet.is_empty keys then Some true else witnessed witnesses post in
      let refuse () =
        let refusal = Contradiction (Num_sort, hidden_extremum_msg, None, loc) in
        match if fallback && can_export && verdict = Some false
              then proposal witnesses post keys refusal else None with
        | Some export -> raise (Proposed export)
        | None -> raise refusal in
      match verdict with
      | Some true -> check ~fallback replaced (post @ kept) rest
      | first ->
      match if fallback then Lazy.force obligations else None with
      | None ->
        if first = None then fail hidden_extremum_budget_msg else refuse ()
      | Some (all_l2, all_rel, oblig_anchors, has_concl_contra, branch_obligs, facts) ->
        let fallback_verdict =
          match if has_concl_contra then Some false
                else
                  let req_l2, post_all, _ = group witnesses [] all_l2 in
                  witnessed ~anchors:oblig_anchors req_l2 post_all with
          | Some true -> Some true
          | Some false | None ->
            let required, _, _ = group witnesses [] all_rel in
            check_branch_obligations oblig_anchors required branch_obligs in
        match fallback_verdict with
        | Some true ->
          let _, facts, _ = group witnesses [] facts in
          check ~fallback true (facts @ kept) rest
        | None -> fail hidden_extremum_budget_msg
        | Some false -> refuse () in
  match check ~fallback:true false [] residual with
  | false, _ -> Covered None
  | true, replaced ->
    ignore (check ~fallback:false false [] replaced);
    Covered (Some replaced)
  | exception Proposed export -> export

let check_hidden_extrema_clauses q_ops ~owners ~brs sol residual =
  let has_pred phi = List.exists (function
      | PredVarU _ | PredVarB _ -> true | _ -> false) phi in
  if List.exists (fun (prem, concl) -> has_pred prem || has_pred concl) brs then
    invalid_arg "Invariants.check_hidden_extrema_clauses: uninstantiated predicate variable";
  let q, _ = new_q q_ops in
  List.iter (fun (chi, b, params) ->
      q.add_bchi b chi ~posi:false ~chiK:false;
      let rvs = List.fold_left (fun acc v -> VarMap.add v v acc)
          VarMap.empty params in
      q.add_b_vs_of b rvs) owners;
  let brs = List.map (fun (prem, concl) -> true, prem, concl) brs in
  match check_hidden_extrema q ~brs [] sol residual
          ~can_export:false ~written:None with
  | Covered replaced -> replaced
  | Export _ -> assert false

type q_view = q_with_bvs

let make_q_view ~op ~positive_b ~is_chiK ~add_b_vs_of ~b_vs ~b_qvs ~b_renaming
    ~add_bchi ~chiK_anchor ~get_recbvs ~param_renaming ~find_b ~find_b_of_v
    ~find_chi ~allbvs ~allchi ~negbs ~recover_escaping : q_view = {
  op;
  cmp_v = op.cmp_v;
  uni_v = op.uni_v;
  positive_b;
  is_chiK;
  add_b_vs_of;
  b_vs;
  b_qvs;
  b_renaming;
  add_bchi;
  chiK_anchor;
  get_recbvs;
  param_renaming;
  find_b;
  find_b_of_v;
  find_chi;
  allbvs;
  allchi;
  negbs;
  recover_escaping;
}

let check_hidden_extrema_live q ~can_export ~written ~brs ~rol ~sol residual =
  check_hidden_extrema q ~can_export ~check_strategy:false ~written ~brs rol sol residual

(* 10 *)
let strat q bvs b ans =
  let (_, ans_r), ans = fold_map
      (fun (pvs, ans_r) c ->
         let vs = VarSet.elements (VarSet.diff (fvs_atom c) pvs) in
         let vs = List.filter
             (fun v -> q.cmp_v b v = Left_of) vs in
         let loc = atom_loc c in
         let is_uni v = q.uni_v v && not (VarSet.mem v bvs) in 
         if List.exists is_uni vs then
           (let bad = List.find is_uni vs in
            raise (NoAnswer
                     (var_sort bad, "Escaping universal variable",
                      Some (TVar b, TVar bad), loc)));
         let avs = List.map freshen_var vs in
         let ans_r =
           add_to_varmap
             (List.map2 (fun a b -> b, (TVar a, loc)) avs vs)
             ans_r in
         (VarSet.union pvs (vars_of_list vs), ans_r),
         (avs, subst_atom ans_r c))
      (VarSet.empty, VarMap.empty) ans in
  let avs, ans_l = List.split ans in
  List.concat avs, ans_l, ans_r

let split do_postcond ~avs ans negchi_locs ~bvs ~cand_bvs q =
  (* 1 FIXME: do we really need this? *)
  let cmp_v v1 v2 =
    let a = q.cmp_v v1 v2 in
    if a <> Same_quant then a
    else
      let c1 = VarSet.mem v1 q.allbvs
      and c2 = VarSet.mem v2 q.allbvs in
      if c1 && c2 then Same_quant
      else if c1 then Left_of
      else if c2 then Right_of
      else Same_quant in
  let negbs =
    if do_postcond then q.negbs
    else List.filter (fun b->not (q.is_chiK (q.find_chi b))) q.negbs in
  (* Need to be ordered from leftmost in the quantifier prefix. *)
  (* FIXME: check that it's guaranteed. *)
  let negbs = List.rev negbs in
  let context = ref empty_state in
  let rec loop ~avs ~bvs ans discard sol =
    (* 2 *)
    (*[* Format.printf
      "split-loop: starting@ avs=%a@\nans=@ %a@\nsol=@ %a@\n%!"
      pr_vars avs pr_formula ans
      pr_bchi_subst (List.map (fun (b,a)->b,([],a)) sol); *]*)
    let ans0, ab_eqs = List.partition
        (function
          | Eqty (TVar a, TVar b, _)
            when not (q.uni_v a) && VarSet.mem b q.allbvs &&
                 cmp_v a b = Right_of -> false
          | Eqty (TVar b, TVar a, _)
            when not (q.uni_v a) && VarSet.mem b q.allbvs &&
                 cmp_v a b = Right_of -> false
          | _ -> true) ans in
    (* 3 *)
    let ans_cand = List.map
        (fun b ->
           (*[* Format.printf "@\nsplit-loop-3: b=%s@ target=%a@\n%!"
             (var_str b) pr_vars (Hashtbl.find q.b_vs b); *]*)
           let xbvs = VarSet.add b (Hashtbl.find q.b_vs b) in
           let postcond = q.is_chiK (q.find_chi b) in
           let ans = List.filter
               (fun c ->
                  let cvs = fvs_atom c in
                  let prim_constr_v = prim_constr_var c in
                  let xbvs_prim_constr =
                    match prim_constr_v with
                    | None -> false | Some v -> VarSet.mem v xbvs in
                  (*[* Format.printf
                    "c=%a@\nxbvs_prim_constr=%b@\n%!"
                    pr_atom c xbvs_prim_constr; *]*)
                  VarSet.exists (fun cv -> VarSet.mem cv xbvs) cvs &&
                  VarSet.for_all
                    (fun cv ->
                       (*[* Format.printf
                         "cv=%s, %s, up=%b, down=%b, uni=%b, xbvs=%b, bvs=%b;@ "
                         (var_str cv)
                         (var_scope_str (q.cmp_v cv b))
                         (q.op.upward_of cv b) (q.op.upward_of b cv)
                       (q.uni_v cv) (VarSet.mem cv xbvs)
                       (VarSet.mem cv bvs); *]*)
                       not (q.uni_v cv) || VarSet.mem cv xbvs ||
                       (* FIXME: postcond? *)
                       (postcond || VarSet.mem cv bvs) &&
                       Some cv <> prim_constr_v &&
                       (xbvs_prim_constr && VarSet.mem cv bvs ||
                        q.cmp_v cv b = Left_of))
                    cvs)
               ans0 in
           b, ans)
        negbs in
    (*[* Format.printf "@\nsplit-loop-3: ans1=@\n%a@\n%!"
      pr_bchi_subst
      (List.map (fun (b,a)->b, (VarSet.elements (Hashtbl.find q.b_vs b),a))
         ans_cand); *]*)
    (* 7 *)
    let init_res = List.filter
        (fun c -> not (List.exists (List.memq c % snd) ans_cand)) ans0 in
    (*[* Format.printf "split-loop-6: ans0=@\n%a@\ninit_res=%a@\n%!"
      pr_formula ans0 pr_formula init_res; *]*)
    (* Share one [make_cmp] order across this pass's [holds] and per-atom
       [abductive_holds] calls; [q.add_b_vs_of] only runs after the loop. *)
    let num_cmp = NumS.make_cmp q.op in
    let init_state =
      try holds ~num_cmp q ~avs empty_state init_res
      with Contradiction _ as e -> raise (convert e) in
    (* 5, 7 *)
    (* TODO: would it be better to implement it through
       [connected ~validate]? *)
    let ans_res = ref init_res and state = ref init_state in
    let ans_ps, more_ans =
      List.split
        (List.map
           (fun (b,ans) ->
              let ans, more =
                List.split
                  (List.map
                     (fun c ->
                        try
                          let state', old_ans, more_ans =
                            abductive_holds ~num_cmp q ~avs ~bvs !state [c] in
                          state := state';
                          let more_ans = List.filter
                              (fun c -> not (implies q !context [c]))
                              more_ans in
                          context := satisfiable q !context old_ans;
                          (* If the original atom holds under the
                             quantifier given [more_ans], keep it in
                             the residuum. *)
                          if old_ans = [] then ans_res := c :: !ans_res;
                          (*[* Format.printf
                              "split-more: b=%s; c=%a@\n\
                               old_ans=@ %a@\nmore_ans=@ %a@\n%!"
                              (var_str b) pr_atom c pr_formula old_ans
                              pr_formula more_ans; *]*)
                          old_ans, more_ans
                        with Contradiction _ (*[*as e*]*) ->
                          context := satisfiable q !context [c];
                          (*[* Format.printf
                            "split-rejected: b=%s; c=%a@\nbecause: %a@\n%!"
                            (var_str b) pr_atom c pr_exception e; *]*)
                          [c], []) ans) in
              (b, List.concat ans), List.concat more)
           ans_cand) in
    let more_ans = List.concat more_ans in
    (*[* Format.printf
      "split-loop-7: ans+=@\n%a@\nmore_ans=%a@\nans_res=%a@\n%!"
      pr_bchi_subst (List.map (fun (b,a)->b,([],a)) ans_ps)
      pr_formula more_ans pr_formula !ans_res; *]*)
    let ans_res = more_ans @ !ans_res in    
    let more_discard = concat_map snd ans_ps in
    let bvs = ref bvs in
    (* 9 *)
    let ans_strat = List.map
        (fun (b, ans_p) ->
           let (avs_p, ans_l, ans_r) = strat q !bvs b ans_p in
           (*[* Format.printf "select: ans_l(%s)=@ %a@\n%!"
             (var_str b) pr_formula ans_l; *]*)
           (* Negatively occurring [b] "owns" these formal parameters *)
           q.add_b_vs_of b (varmap_of_assoc (List.map (fun v->v,v) avs_p));
           bvs := add_vars avs_p !bvs;
           (* 10 *)
           let ans0 = List.assoc b sol in
           let ans = ans0 @ ans_l in
           (* 11 *)
           let avs0 = VarSet.inter avs (fvs_formula ans) in
           (* 12.a *)
           let avs = VarSet.union avs0 (vars_of_list avs_p) in
           (b, avs), (b, ans), (avs_p, ans_r))
        ans_ps in
    let avss, sol', more = split3 ans_strat in
    let bvs = !bvs in
    let nvs = List.fold_left
        (fun avs (_,bvs) -> VarSet.union avs bvs) VarSet.empty avss in
    let avs_ps, ans_rs = List.split more in
    (* 12.b *)
    let avss = List.map
        (fun (b, avs) ->
           let lbs = List.filter
               (fun b' -> q.cmp_v b b' = Right_of) negbs in
           let uvs = List.fold_left VarSet.union VarSet.empty
               (List.map (flip List.assoc avss) lbs) in
           VarSet.diff avs uvs)
        avss in
    (* 13 *)
    let ans_p = varmap_concat ans_rs in
    (*[* Format.printf "split: ans_p=@ %a@ --@ ans_res=@ %a@\n%!"
      pr_subst ans_p pr_formula ans_res; *]*)
    let ans_res = to_formula ans_p @ subst_formula ans_p ans_res in
    (*[* Format.printf "split: ans_res'=@ %a@\n%!"
      pr_formula ans_res; *]*)
    let avsl = List.map VarSet.elements avss in
    let ans_res = ab_eqs @ ans_res in
    (* 14 *)
    if not (VarSet.is_empty nvs) || more_ans <> []
    then
      (* 15 *)
      let avs = VarSet.diff avs
          (List.fold_left VarSet.union VarSet.empty avss) in
      let ans_res', discard', sol' =
        loop ~avs ~bvs ans_res (more_discard @ discard) sol' in (* *)
      (* 16 *)
      ans_res', discard',
      List.map2
        (fun avs (b, (avs', ans')) -> b, (avs@avs', ans')) avsl sol'
    else
      (* 17 *)
      ans_res, more_discard @ discard,
      List.map2 (fun avs (b, ans) -> b, (avs, ans)) avsl sol' in
  let solT = List.map (fun b->b, []) negbs in
  let ans_res, discard, sol =
    loop ~avs:(vars_of_list avs) ~bvs ans [] solT in
  ans_res, discard, sol

module For_tests = struct
  let split_invariant op ~owner ~params =
    let q, _ = new_q op in
    q.add_bchi owner 0 ~posi:false ~chiK:false;
    q.add_b_vs_of owner params;
    let bvs = q.get_recbvs () in
    bvs, fun ans ->
      ignore (split false ~avs:[] ans (Hashtbl.create 0) ~bvs ~cand_bvs:bvs q)
end

(** Eliminate provided variables if they do not contribute to
    constraints and generally simplify the formula. *)
(* FIXME: cleanup, also see FIXME at converge *)
let simplify q_ops ~bvs ?keepvs ?guard ?initstep (vs, cnj) =
  let vs = vars_of_list vs in
  (*[* Format.printf "simplify: keepvs=%a@ vs=%a@ cnj=%a@\n%!"
    (pr_some pr_vars) keepvs pr_vars vs pr_formula cnj; *]*)
  let cmp_v v1 v2 =
    let c1 = VarSet.mem v1 vs and c2 = VarSet.mem v2 vs in
    if c1 && c2 then Same_params
    else if c1 then Right_of
    else if c2 then Left_of
    else q_ops.Defs.cmp_v v1 v2 in
  let q = {q_ops with cmp_v} in
  let {cnj_typ=ty_ans; cnj_num=num_ans; cnj_ord=ord_ans; cnj_lat=lat_ans; cnj_so=_} =
    unify ~use_quants:false q cnj in
  (*[* Format.printf "simplify: ty ";
  List.iter
    (function
      | v, (TVar v2, _) ->
        Format.printf "v=%s %s v2=%s;@ "
          (var_str v) (var_scope_str (q_ops.cmp_v v v2)) (var_str v2)
      | _ -> ())
    (varmap_to_assoc ty_ans);
  Format.printf "@\n%!"; *]*)
  (* Remove "orphaned" variables. *)
  let sb, ty_ans = VarMap.partition
      (fun v -> function
        | (TVar v2, _)
          when q_ops.cmp_v v v2 = Same_params &&
               (VarSet.mem v vs || VarSet.mem v2 vs) &&
               not (VarSet.mem v vs && VarSet.mem v2 vs) -> true
        | _ -> false) ty_ans in
  let sb = List.map
      (function
        | v, (TVar v2, _) as sv
          when q_ops.cmp_v v v2 = Same_params &&
               VarSet.mem v2 vs &&
               not (VarSet.mem v vs) -> sv
        | v, (TVar v2, lc) -> v2, (TVar v, lc)
        | _ -> assert false)
      (varmap_to_assoc sb) in
  let sb = varmap_of_assoc sb in
  let ty_ans = subst_sb ~sb ty_ans in
  (* We "cheat": eliminate variables introduced later, so that
     convergence check has easier job (i.e. just syntactic). *)
  let ty_sb, ty_ans = VarMap.partition
      (fun v -> function
        | (TVar v2, _)
          when VarSet.mem v vs && VarSet.mem v2 vs && v < v2 -> true
        | _ -> false) ty_ans in
  let ty_sb = List.map
      (function
        | v, (TVar v2, lc) -> v2, (TVar v, lc)
        | _ -> assert false)
      (varmap_to_assoc ty_sb) in
  let ty_sb = varmap_of_assoc ty_sb in
  (*[* Format.printf "simplify: vs=%a@ sb=%a@ ty_sb=%a@\n%!" pr_vars vs
    pr_subst sb pr_subst ty_sb; *]*)
  let ty_ans = update_sb ~more_sb:ty_sb ty_ans in
  let ty_ans, keepvs' =
    match keepvs with
    | None -> ty_ans, VarSet.empty
    | Some keepvs ->
      VarMap.filter (fun v _ -> VarSet.mem v keepvs) ty_ans, keepvs in
  let num_sb, num_nsb, num_ans =
    NumS.separate_subst q ~keep:(VarSet.diff keepvs' vs) ~bvs
      ~no_csts:true ~apply:true num_ans in
  let ord_sb, _, ord_ans =
    OrderS.separate_subst q ~keep:(VarSet.diff keepvs' vs) ~bvs
      ~no_csts:true ~apply:true ord_ans in
  let lat_sb, _, lat_ans =
    LatticeS.separate_subst q ~keep:(VarSet.diff keepvs' vs) ~bvs
      ~no_csts:true ~apply:true lat_ans in
  (* Keep the same representative in the result type and its side constraints.
     In particular a local alias must not replace a captured parameter. *)
  (*[* Format.printf "simplify:@\nnum_sb=%a@\nnum_ans0=%a@\n%!"
    pr_subst num_sb NumDefs.pr_formula num_ans; *]*)
  let num_ans = List.map (NumDefs.nsubst_atom num_nsb) num_ans in
  let guard_num = map_opt guard
    (fun cnj -> (sep_formulas cnj).cnj_num) in
  let guard_ord = map_opt guard
    (fun cnj -> (sep_formulas cnj).cnj_ord) in
  let guard_lat = map_opt guard
    (fun cnj -> (sep_formulas cnj).cnj_lat) in
  let localvs =
    match initstep with
    | None | Some true -> None
    | Some false -> Some vs in
  (* Passing [localvs] will prune atoms with non-local variables. *)
  let _, num_ans' =
    NumS.simplify q ?keepvs ?localvs ?guard:guard_num VarSet.empty num_ans in
  let _, ord_ans' =
    OrderS.simplify q ?keepvs ?localvs ?guard:guard_ord VarSet.empty ord_ans in
  let lat_surviving, lat_ans' =
    LatticeS.simplify q ?keepvs ?localvs ?guard:guard_lat VarSet.empty lat_ans in
  (*[* Format.printf "simplify:@\nnum_ans=%a@\nnum_ans'=%a@\n%!"
    NumDefs.pr_formula num_ans NumDefs.pr_formula num_ans'; *]*)
  let alien_sb = varmap_merge num_sb (varmap_merge ord_sb lat_sb) in
  let ty_ans = subst_sb ~sb:alien_sb ty_ans in
  let ty_sb, ty_ans =
    match keepvs with
    | Some keepvs ->
      VarMap.partition
        (fun v _ -> VarSet.mem v vs || not (VarSet.mem v keepvs)) ty_ans
    | None ->
      VarMap.partition (fun v _ -> VarSet.mem v vs) ty_ans in
  let ans = to_formula ty_ans
            @ NumS.formula_of_sort num_ans'
            @ OrderS.formula_of_sort ord_ans'
            @ LatticeS.formula_of_sort lat_ans' in
  let vs = VarSet.inter (add_vars lat_surviving vs) (fvs_formula ans) in
  (*[* Format.printf "simplify: vs=%a@ ty_sb=%a@ num_sb=%a@ ans=%a@\n%!"
    pr_vars vs pr_subst ty_sb pr_subst num_sb pr_formula ans; *]*)
  varmap_merge ty_sb alien_sb, (vs, ans)

let vsimplify q_ops ~bvs ?keepvs ?guard ?initstep ans =
  let num_sb, (vs, ans) = simplify q_ops ~bvs ?keepvs ?guard ?initstep ans in
  num_sb, (VarSet.elements vs, ans)

(** Generally simplify the formula. Do not normalize non-type sort atoms. *)
let prune_redund q_ops ?localvs ?guard ~initstep (vs, cnj) =
  let vs = vars_of_list vs in
  (*[* Format.printf "simplify: vs=%a@ cnj=%a@\n%!"
    pr_vars vs pr_formula cnj; *]*)
  let cmp_v v1 v2 =
    let c1 = VarSet.mem v1 vs and c2 = VarSet.mem v2 vs in
    if c1 && c2 then Same_params
    else if c1 then Right_of
    else if c2 then Left_of
    else q_ops.Defs.cmp_v v1 v2 in
  let q_ops = {q_ops with cmp_v} in
  let {cnj_typ=ty_ans; cnj_num=num_ans; cnj_ord=ord_ans; cnj_lat=lat_ans; cnj_so=_} =
    unify ~use_quants:false q_ops cnj in
  (* We "cheat": eliminate variables introduced earlier, so that
     convergence check has easier job (i.e. just syntactic). *)
  let ty_sb, ty_ans = VarMap.partition
      (fun v -> function
        | (TVar v2, _)
          when VarSet.mem v vs && VarSet.mem v2 vs && v < v2 -> true
        | _ -> false) ty_ans in
  let ty_sb = List.map
      (function
        | v, (TVar v2, lc) -> v2, (TVar v, lc)
        | _ -> assert false)
      (varmap_to_assoc ty_sb) in
  let ty_sb = varmap_of_assoc ty_sb in
  let ty_ans = update_sb ~more_sb:ty_sb ty_ans in
  let guard_num = map_opt guard
    (fun cnj -> (sep_formulas cnj).cnj_num) in
  let guard_ord = map_opt guard
    (fun cnj -> (sep_formulas cnj).cnj_ord) in
  let guard_lat = map_opt guard
    (fun cnj -> (sep_formulas cnj).cnj_lat) in
  let num_ans =
    NumS.prune_redundant q_ops ?localvs ?guard:guard_num ~initstep num_ans in
  let ord_ans =
    OrderS.prune_redundant q_ops ?localvs ?guard:guard_ord ~initstep ord_ans in
  let lat_ans =
    LatticeS.prune_redundant q_ops ?localvs ?guard:guard_lat ~initstep lat_ans in
  (*[* Format.printf "prune-simplified:@\nnum_ans=%a@\n%!"
    NumDefs.pr_formula num_ans; *]*)
  let ty_sb, ty_ans = VarMap.partition
      (fun v _ -> VarSet.mem v vs && v <> delta && v <> delta') ty_ans in
  let ans = to_formula ty_ans
            @ NumS.formula_of_sort num_ans
            @ OrderS.formula_of_sort ord_ans
            @ LatticeS.formula_of_sort lat_ans in
  let vs = VarSet.inter vs (fvs_formula ans) in
  (*[* Format.printf "prune-simplify: vs=%a@ ty_sb=%a@ ans=%a@\n%!"
    pr_vars vs pr_subst ty_sb pr_formula ans; *]*)
  VarSet.elements vs, ans

(* Rebuilding the same supplier on a backtrack can allocate new binders.
   Its previously rejected instances are keyed by those binders at each
   opening. Reuse them only for an exact variant of the complete proposal. *)
let retry_witness_names ~occupied ~fresh ~parameters (old_vs, old_phi) (vs, phi) =
  if List.length old_vs <> List.length vs then VarMap.empty else
  try
    let names = List.fold_left2 (fun names v old ->
        if v = old then names
        else if var_sort v = var_sort old && VarSet.mem v fresh &&
                not (VarSet.mem v parameters || VarSet.mem old occupied)
        then VarMap.add v old names
        else raise Not_found) VarMap.empty vs old_vs in
    if VarMap.is_empty names then names else
    let renamed = hvsubst_formula names phi in
    if subformula renamed old_phi && subformula old_phi renamed then names else VarMap.empty
  with Not_found -> VarMap.empty

(* Two openings can impose incompatible type equalities on a provisional
   result. Backtrack to the proposal that joined those openings. *)
exception Inconsistent_proposal of sort * exn

(* Rename the new solution to match variables of the old solution. *)
let converge q_ops ~occupied ~fresh ~initstep ?guard ~branches ~check_only ~recover_caps
    (vs1, cnj1) (vs2, cnj2) =
  (*[* Format.printf
    "converge: check_only=%b@ vs1=%a@ vs2=%a@\ncnj1=%a@\ncnj2=%a\n%!"
    check_only pr_vars (vars_of_list vs1) pr_vars (vars_of_list vs2)
    pr_formula cnj1 pr_formula cnj2; *]*)
  let {cnj_typ=c1_ty; cnj_num=c1_num; cnj_ord=c1_ord; cnj_lat=c1_lat; cnj_so=c1_so} =
    try unify ~use_quants:false q_ops cnj1 with
    | Contradiction (sort, _, _, _) as exn -> raise (Inconsistent_proposal (sort, exn)) in
  let {cnj_typ=c2_ty; cnj_num=c2_num; cnj_ord=c2_ord; cnj_lat=c2_lat; cnj_so=c2_so} =
    unify ~use_quants:false q_ops cnj2 in
  let recover_param c_ty cnj =
    try match
        List.find
          (function Eqty (t1, t2, _) -> t1=tdelta' || t2=tdelta'
                  | _ -> false) cnj
      with
      | Eqty (TVar v, tpar, lc) when v = delta' ->
        tpar, lc, VarMap.remove delta' c_ty
      | Eqty (tpar, TVar v, lc) when v = delta' ->
        tpar, lc, VarMap.remove delta' c_ty
      | _ -> assert false
    with Not_found -> TCons (tuple, []), dummy_loc, c_ty in
  let tpar_old, _, c1_ty = recover_param c1_ty cnj1 in
  let tpar_new, lc_new, c2_ty = recover_param c2_ty cnj2 in
  assert (c1_so = []); assert (c2_so = []);
  (* Recover old variable names. *)
  let pms_old = fvs_typ tpar_old and pms_new = fvs_typ tpar_new in
  let vs_old = VarSet.diff (vars_of_list vs1) pms_old in
  let vs_new = VarSet.diff (VarSet.inter fresh (vars_of_list vs2)) pms_new in
  (* Matching result positions suggest names for fresh witnesses. Reuse a
     name only once, and only if it is absent from every incoming supplier.
     Other positions can still match when one part of the shape changes. *)
  let coefficient a b = Num.(num_of_int a // num_of_int b) in
  let pair old_v new_v (used, names as acc) =
    if var_sort old_v = var_sort new_v &&
       VarSet.mem old_v vs_old && VarSet.mem new_v vs_new &&
       not (VarSet.mem old_v used || VarMap.mem new_v names)
    then VarSet.add old_v used, VarMap.add new_v old_v names
    else acc in
  let rec match_types old_ty new_ty acc =
    match old_ty, new_ty with
    | TVar v, TVar w when var_sort v = var_sort w -> pair v w acc
    | TVar v, Alien (Num_term (NumDefs.Lin (a,b,w)))
      when is_numeric_sort (var_sort v) && a = b -> pair v w acc
    | Alien (Num_term (NumDefs.Lin (a,b,v))), TVar w
      when is_numeric_sort (var_sort w) && a = b -> pair v w acc
    | Alien (Num_term (NumDefs.Lin (a,b,v))), Alien (Num_term (NumDefs.Lin (c,d,w)))
      when a <> 0 && c <> 0 && Num.(coefficient a b =/ coefficient c d) -> pair v w acc
    | TVar v, Alien (Order_term (OrderDefs.OVar w))
      when var_sort v = Order_sort -> pair v w acc
    | Alien (Order_term (OrderDefs.OVar v)), TVar w
      when var_sort w = Order_sort -> pair v w acc
    | Alien (Order_term (OrderDefs.OVar v)), Alien (Order_term (OrderDefs.OVar w)) ->
      pair v w acc
    | TVar v, Alien (Lattice_term (LatticeDefs.LVar w))
      when var_sort v = Lattice_sort -> pair v w acc
    | Alien (Lattice_term (LatticeDefs.LVar v)), TVar w
      when var_sort w = Lattice_sort -> pair v w acc
    | Alien (Lattice_term (LatticeDefs.LVar v)), Alien (Lattice_term (LatticeDefs.LVar w)) ->
      pair v w acc
    | TCons (f, xs), TCons (g, ys) when f = g && List.length xs = List.length ys ->
      List.fold_left2 (fun acc x y -> match_types x y acc) acc xs ys
    | Fun (x, y), Fun (x', y') -> match_types y y' (match_types x x' acc)
    | _ -> acc in
  let match_bindings compare_values old_map new_map acc =
    VarMap.fold (fun v value acc ->
        if VarMap.mem v old_map then compare_values (VarMap.find v old_map) value acc
        else acc) new_map acc in
  let acc = match_bindings (fun (t,_) (u,_) -> match_types t u) c1_ty c2_ty
      (VarSet.union occupied (fvs_formula cnj2), VarMap.empty) in
  (* If a common outer index equals the same multiple of a local index on
     both passes, its equations also suggest a correspondence. *)
  let outer_equations locals atoms =
    varmap_of_assoc (map_some NumDefs.(function
      | Eq (Lin (a,b,v), Lin (c,d,w), _) when a <> 0 && c <> 0 ->
        let ratio = Num.(coefficient c d // coefficient a b) in
        if VarSet.mem w locals && not (VarSet.mem v locals) then Some (v, (ratio,w))
        else if VarSet.mem v locals && not (VarSet.mem w locals)
        then Some (w, (Num.(num_of_int 1 // ratio), v))
        else None
      | _ -> None) atoms) in
  let _, names = match_bindings
      (fun (a,v) (b,w) acc -> if Num.(a =/ b) then pair v w acc else acc)
      (outer_equations (vars_of_list vs1) c1_num)
      (outer_equations (vars_of_list vs2) c2_num) acc in
  let rename v = try VarMap.find v names with Not_found -> v in
  let c2_ty = VarMap.fold (fun v (t,loc) sb ->
      VarMap.add (rename v) (hvsubst_typ names t, loc) sb) c2_ty VarMap.empty in
  let c2_num = List.map (NumDefs.hvsubst_atom names) c2_num in
  let c2_ord = List.map (OrderDefs.hvsubst_atom names) c2_ord in
  let c2_lat = List.map (LatticeDefs.hvsubst_atom names) c2_lat in
  let vs2 = vars_of_list (List.map rename vs2) in
  let localvs = VarSet.diff vs2 pms_new in
  (*[* Format.printf "converge: initstep=%b localvs=%a@\n%!"
    initstep pr_vars localvs; *]*)
  let guard_num = map_opt guard
      (fun cnj -> (sep_formulas cnj).cnj_num) in
  let guard_ord = map_opt guard
      (fun cnj -> (sep_formulas cnj).cnj_ord) in
  let guard_lat = map_opt guard
      (fun cnj -> (sep_formulas cnj).cnj_lat) in
  let c_num =
    if check_only
    then NumS.prune_redundant q_ops ~allow_weakening:initstep
        ~localvs ?guard:guard_num ~initstep c2_num
    else
      let branches = List.map (fun branch ->
        List.map (NumDefs.hvsubst_atom names) (sep_formulas branch).cnj_num) branches in
      let public_vars types params = VarSet.union (fvs_typ params)
          (fvs_typ (subst_typ types tdelta)) in
      let interface = VarSet.inter (public_vars c1_ty tpar_old)
          (public_vars c2_ty tpar_new) in
      NumS.converge q_ops ~recover_caps ~localvs ?guard:guard_num ~suppliers:(interface, branches)
        ~initstep c1_num c2_num in
  let c_ord =
    if check_only
    then OrderS.prune_redundant q_ops ~localvs ?guard:guard_ord ~initstep c2_ord
    else OrderS.converge q_ops ~localvs ?guard:guard_ord ~initstep c1_ord c2_ord in
  let c_lat =
    if check_only
    then LatticeS.prune_redundant q_ops ~localvs ?guard:guard_lat ~initstep c2_lat
    else LatticeS.converge q_ops ~localvs ?guard:guard_lat ~initstep c1_lat c2_lat in
  let res = to_formula c2_ty
            @ NumS.formula_of_sort c_num
            @ OrderS.formula_of_sort c_ord
            @ LatticeS.formula_of_sort c_lat in
  let res_vs = fvs_formula res in
  let res_pms = VarSet.elements (VarSet.inter pms_new res_vs) in
  let res_tpar = TCons
      (tuple, List.map (fun v -> TVar v) res_pms) in
  (*[* Format.printf
    "converge: check_only=%b vs2=%a@\nc2_ty=%a@\nc2_num=%a@\nc_num=%a@\n%!"
    check_only pr_vars vs2
    pr_subst c2_ty NumDefs.pr_formula c2_num NumDefs.pr_formula c_num; *]*)
  names, res_tpar,
  (VarSet.elements (VarSet.inter res_vs vs2),
   Eqty (tdelta', res_tpar, lc_new)::res)


let neg_constrns = ref true

type discard_entry =
  (var_name list * subst,
   NumDefs.formula, OrderDefs.formula, LatticeDefs.formula, unit) sep_sorts

let empty_disc : discard_entry = {at_typ=[],VarMap.empty; at_num=[]; at_ord=[]; at_lat=[]; at_so=()}
let empty_dl : Abduction.discarded = {at_typ=[]; at_num=[]; at_ord=[]; at_lat=[]; at_so=()}

(* A call can exclude an input pattern if every legal assignment strategy
   has a play reaching the call. Separate samples can use different plays. *)
let forced_call_guard (q : quant_ops) branches =
  let first_order = function Eqty _ | A (Num_atom _) -> true | _ -> false in
  let facts = map_some (fun (prem, concl) ->
      let concl = List.filter first_order concl in
      if concl = [] then None else Some (prem, concl)) branches in
  let known checked = concat_map (fun (prem, concl) ->
      if subformula prem checked then concl else []) facts in
  let unconditional = known [] in
  let normalize context =
    let solved = unify ~use_quants:false q context in
    let keep = VarSet.filter q.uni_v (NumDefs.fvs_formula solved.cnj_num) in
    let numeric, _, _ = NumS.separate_subst q ~keep ~apply:false solved.cnj_num in
    fun tests -> subst_formula numeric (subst_formula solved.cnj_typ tests) in
  let initial = lazy (normalize unconditional) in
  let numeric a = atom_sort a = Num_sort in
  let state = lazy (NumS.satisfiable (NumS.sort_formula (List.filter numeric unconditional))) in
  let entailed guard = List.for_all numeric guard &&
    match Lazy.force state with
    | Left _ -> false
    | Right st -> NumS.implies_cnj st (NumS.sort_formula guard) in
  let dual = {q with uni_v = (fun v -> not (q.uni_v v))} in
  fun guard -> guard = [] || entailed guard || List.for_all first_order guard &&
    try
      (* A prefix of the guard licenses equations for later tests. Keep its
         own tests in the obligation before using any of those equations. *)
      let parents = map_some (fun (prem, _) ->
          if prem <> [] && subformula prem guard && not (subformula guard prem)
          then Some prem else None) facts in
      let parents = List.stable_sort (fun a b -> compare (List.length a) (List.length b)) parents in
      let checked, tests, rewrite = List.fold_left (fun (checked, tests, rewrite) prem ->
          let more = formula_diff prem checked in
          if more = [] then checked, tests, rewrite else
          let checked = more @ checked in
          checked, rewrite more @ tests, normalize (checked @ known checked))
          ([], [], Lazy.force initial) parents in
      let tests = rewrite (formula_diff guard checked) @ tests in
      let solved = unify ~use_quants:false q tests in
      let indices = NumDefs.fvs_formula solved.cnj_num in
      let fixed_indices = VarSet.for_all q.uni_v indices in
      let visible v w = q.cmp_v v w <> Left_of in
      (* Construct the type at its move in the dual game. A free witness
         can be fixed in advance unless the numeric strategy needs to choose
         it later. An opposing move must already be visible. *)
      let term_witness v (t, _) = q.uni_v v && VarSet.for_all (fun w ->
          visible v w || q.uni_v w && (fixed_indices || not (VarSet.mem w indices)))
          (fvs_typ t) in
      solved.cnj_ord = [] && solved.cnj_lat = [] && solved.cnj_so = [] &&
      VarMap.for_all term_witness solved.cnj_typ &&
      (if fixed_indices then is_right (NumS.satisfiable solved.cnj_num)
       else List.for_all (function NumDefs.Eq _ | NumDefs.Leq _ -> true | _ -> false)
           solved.cnj_num &&
         (ignore (NumS.holds dual VarSet.empty NumS.empty_state solved.cnj_num); true))
    with Contradiction _ -> false

let call_input_samples q branches sites =
  let domains anchor = map_some (function
      | Eqty (TVar v, (Fun _ as arrow), _)
      | Eqty ((Fun _ as arrow), TVar v, _) when v = anchor ->
        Some (arg_types arrow)
      | _ -> None) in
  let calls = concat_map (fun (_, guard, conclusion) ->
      (* Read the actual arrow on the guarded row, including aliases of an
         argument and arrows introduced by passing a function as a value. *)
      let local = lazy (
        let facts = concat_map (fun (_, p, c) -> if subformula p guard then c else []) branches in
        let eqs = List.filter (function Eqty _ -> true | _ -> false) (guard @ facts) in
        (unify ~use_quants:false q.op eqs).cnj_typ) in
      concat_map (function
          | PredVarU (i, TVar v, _) when not (q.is_chiK i) ->
            (try match subst_typ (Lazy.force local) (TVar v) with
               | Fun _ as arrow -> [i, arg_types arrow]
               | _ -> []
             with Contradiction _ -> [])
          | _ -> []) conclusion) sites in
  let instance formals actuals =
    let ren = VarSet.fold (fun v sb -> VarMap.add v (freshen_var v) sb)
        (fvs_typs actuals) VarMap.empty in
    let rec equations fs xs = match fs, xs with
      | f::fs, x::xs -> Eqty (f, hvsubst_typ ren x, dummy_loc) :: equations fs xs
      | _ -> [] in
    try
      let sample = unify ~use_quants:false q.op (equations formals actuals) in
      if VarMap.is_empty sample.cnj_typ && sample.cnj_num = []
         && sample.cnj_ord = [] && sample.cnj_lat = []
      then None else Some sample
    with Contradiction _ -> None in
  concat_map (function
      | _, [PredVarU (i, TVar v, _)], conclusion ->
        concat_map (fun formals -> map_some (fun (j, actuals) ->
            if i = j then instance formals actuals else None) calls)
          (domains v conclusion)
      | _ -> []) branches

(* An external package opening may demand a type before its captured
   parameters are known. Keep the calls that constrain the input, infer
   a proposal, then restore every opening for the next full pass. *)
let opens_result_at_caller ~is_rec_exchi prem =
  not (List.exists (function PredVarU _ -> true | _ -> false) prem) &&
  List.exists (function PredVarB (i, _, _, _) -> is_rec_exchi i | _ -> false) prem

(* Strip numeric guards from external callers of recursive predicates. Returns
   [None] when no external caller carries a numeric guard. *)
let strengthen_guarded_callers ~is_chiK brs =
  let external_premise p =
    not (List.exists (function PredVarU _ -> true | _ -> false) p) in
  let numeric = function Terms.A (Num_atom _) -> true | _ -> false in
  let guarded_calls = map_some (fun (_, p, c) ->
      let recursive_call = function
        | PredVarU (i, _, _) -> not (is_chiK i)
        | _ -> false in
      if external_premise p && List.exists numeric p && List.exists recursive_call c
      then Some (p, List.filter numeric p) else None) brs in
  if guarded_calls = [] then None
  else
    let strengthen ((role, p, c) as row) =
      if external_premise p then
        let removed = concat_map (fun (guard, tests) ->
            if subformula guard p then tests else []) guarded_calls in
        role, formula_diff p removed, c
      else row in
    Some (List.map strengthen brs)

(* Reject a recursive predicate whose unconditionally reached self-calls leave
   the recession cone of its unconditional linear guards. Only equations forced
   by the original branches are used, never tentative aliases from [sol1]. *)
let check_recursive_guards q chi_rec branches chi_ids =
  preserving_fresh_ids @@ fun () ->
  let max_rows = 4096 in
  let rec template_of_typ slots = function
    | TVar v when is_numeric_sort (var_sort v) ->
      let s = fresh_var (var_sort v) in
      slots := s :: !slots;
      TVar s
    | Alien (Num_term t) ->
      let s = fresh_var (NumDefs.term_sort t) in
      slots := s :: !slots;
      TVar s
    | TVar v when var_sort v = Order_sort ->
      TVar (fresh_var Order_sort)
    | Alien (Order_term _) ->
      TVar (fresh_var Order_sort)
    | TVar v when var_sort v = Lattice_sort ->
      TVar (fresh_var Lattice_sort)
    | Alien (Lattice_term _) ->
      TVar (fresh_var Lattice_sort)
    | TVar _ ->
      TVar (fresh_typ_var ())
    | TCons (c, args) ->
      TCons (c, List.map (template_of_typ slots) args)
    | Fun (t1, t2) ->
      Fun (template_of_typ slots t1, template_of_typ slots t2) in
  let instantiate_template ty =
    let slots = ref [] in
    let ty = template_of_typ slots ty in
    ty, List.rev !slots in
  let check_chi chi_id =
    if not (Hashtbl.mem chi_rec chi_id) then () else
    let b = match List.filter (not % q.positive_b) (q.find_b chi_id) with
      | [b] -> b
      | _ -> raise Exit in
    let b_root = VarSet.singleton b in
    let candidates = map_some (fun (_, prem, concl) ->
        let has_self = List.exists (function
            | PredVarU (i, TVar v, _) -> i = chi_id && v = b
            | _ -> false) prem in
        let plain_prem = List.for_all (function
            | PredVarU (i, TVar v, _) -> i = chi_id && v = b
            | PredVarU _ | PredVarB _ | A (Order_atom _) | CFalse _ -> false
            | _ -> true) prem in
        if not (has_self && plain_prem) then None else
        let extra_prem = List.filter (function
            | PredVarU (i, TVar v, _) when i = chi_id && v = b -> false
            | NotEx _ -> false
            | _ -> true) prem in
        Some (extra_prem, concl)) branches in
    let q_protect protected =
      let cmp_v v1 v2 =
        let c1 = VarSet.mem v1 protected and c2 = VarSet.mem v2 protected in
        if c1 && c2 then Same_quant
        else if c1 then Left_of
        else if c2 then Right_of
        else q.op.Defs.cmp_v v1 v2 in
      {q.op with cmp_v} in
    let non_pred_atoms = List.filter (function
        | PredVarU _ | PredVarB _ | NotEx _ -> false
        | _ -> true) in
    let unify_state raw_atoms =
      let u =
        try unify ~use_quants:false (q_protect b_root) raw_atoms
        with Contradiction _ -> raise Exit in
      if u.cnj_ord <> [] || u.cnj_lat <> [] then raise Exit;
      match NumS.satisfiable ~max_rows u.cnj_num with
      | Left _ -> raise Exit
      | Right num_state ->
        let protected =
          VarMap.fold (fun v (t, _) acc ->
              VarSet.add v (VarSet.union (fvs_typ t) acc))
            u.cnj_typ (VarSet.union b_root (NumDefs.fvs_formula u.cnj_num)) in
        u.cnj_typ, u.cnj_num, num_state, protected in
    let rec fixpoint accepted pending raw_atoms ty_sb num_cn num_state protected =
      let newly_accepted, still_pending = List.partition (fun (extra_prem, _) ->
          try
            let u = unify ~use_quants:false (q_protect protected)
                (subst_formula ty_sb extra_prem) in
            if u.cnj_ord <> [] || u.cnj_lat <> [] then false
            else if VarMap.exists (fun v _ -> VarSet.mem v protected) u.cnj_typ then false
            else
              let residual = NumS.residual_premise_guards ~protected u.cnj_num in
              residual = [] || NumS.implies_cnj ~max_rows num_state residual
          with Contradiction _ | NumS.Projection_limit _ -> false) pending in
      if newly_accepted = [] then accepted, raw_atoms, ty_sb, num_cn else
      let more_atoms = concat_map (fun (extra_prem, concl) ->
          extra_prem @ non_pred_atoms concl) newly_accepted in
      let raw_atoms = more_atoms @ raw_atoms in
      let ty_sb, num_cn, num_state, protected = unify_state raw_atoms in
      fixpoint (newly_accepted @ accepted) still_pending raw_atoms ty_sb num_cn num_state protected in
    let uncond, guarded = List.partition (fun (extra_prem, _) -> extra_prem = []) candidates in
    if uncond = [] then () else
    let seed_atoms = concat_map (fun (_, concl) -> non_pred_atoms concl) uncond in
    let ty_sb0, num_cn0, num_state0, protected0 = unify_state seed_atoms in
    let accepted, raw_atoms, ty_sb, guard_num =
      fixpoint uncond guarded seed_atoms ty_sb0 num_cn0 num_state0 protected0 in
    let guard_linear = NumS.linear_atoms guard_num in
    if guard_linear = [] then () else
    let b_ty = subst_typ ty_sb (TVar b) in
    let from_ty, slots_from = instantiate_template b_ty in
    if slots_from = [] then () else
    let from_eq = Eqty (TVar b, from_ty, dummy_loc) in
    let guard_with_slots =
      match
        try Some (unify ~use_quants:false (q_protect b_root) (from_eq :: raw_atoms))
        with Contradiction _ -> None
      with
      | None -> raise Exit
      | Some u -> NumS.linear_atoms u.cnj_num in
    List.iter (fun (_, concl) ->
        List.iter (function
            | PredVarU (i, TVar b', pred_loc) when i = chi_id && b' <> b ->
              let to_ty, slots_to = instantiate_template b_ty in
              let params = List.combine slots_from slots_to in
              let to_eq = Eqty (TVar b', to_ty, dummy_loc) in
              (match
                 try Some (unify ~use_quants:false (q_protect b_root)
                             (to_eq :: from_eq :: raw_atoms))
                 with Contradiction _ -> None
               with
               | None -> ()
               | Some u ->
                 match NumS.refutes_recursive_step ~max_rows ~params
                         ~guard:guard_with_slots u.cnj_num with
                 | None -> ()
                 | Some conflict_loc ->
                   let eq_locs = map_some (function
                       | Eqty (TVar v, _, lc) when v = b' -> Some lc
                       | Eqty (_, TVar v, lc) when v = b' -> Some lc
                       | _ -> None) concl in
                   let call_loc =
                     match find_map (fun lc -> match lc.call_guards with
                         | ((beg_pos, end_pos), _) :: _ -> Some (make_loc beg_pos end_pos)
                         | [] -> None) eq_locs with
                     | Some lc -> lc
                     | None ->
                       match List.find_opt (fun lc -> lc <> dummy_loc) eq_locs with
                       | Some lc -> lc
                       | None -> pred_loc in
                   let origins =
                     let raw = match conflict_loc.call_guards with
                       | _ :: _ -> List.map snd conflict_loc.call_guards
                       | [] ->
                         if conflict_loc = dummy_loc then []
                         else [Some (conflict_loc.beg_pos, conflict_loc.end_pos)] in
                     match List.filter ((<>) None) raw with
                     | _ :: _ as known -> unique_sorted known
                     | [] -> [None] in
                   let loc =
                     if call_loc = dummy_loc then conflict_loc else
                     let use = call_loc.beg_pos, call_loc.end_pos in
                     {call_loc with
                      call_guards = List.map (fun origin -> use, origin) origins} in
                   raise (Contradiction (Num_sort,
                       "Recursive call leaves the guard domain", None, loc)))
            | _ -> ()) concl) accepted in
  List.iter (fun chi_id ->
      try check_chi chi_id
      with Exit | NumS.Projection_limit _ -> ()) chi_ids

let solve_constraints check_only arms on_unreachable_arm written q_ops new_ex_types exty_res_chi brs =
  (* DEBUG *)
  (*[* List.iter
    (fun (prem,concl) ->
       try ignore (solve ~use_quants:false q_ops (prem@concl))
       with Contradiction _ as e ->
         Format.printf
           "solve: bad branch@\n%a@ ⟹@ %a@\nreason: %a@\n%!"
           pr_formula prem pr_formula concl pr_exception e;
    )
    brs; *]*)
  (* Also returns the growing renaming of use-site arguments to
     postcondition parameters. *)
  let q, orig_ren = new_q q_ops in
  (* Unfortunately we cannot delegate [upward_of] directly to [q.op] *)
  let upward_of v1 v2 =
    let b1 = try q.find_b_of_v v1 with Not_found -> v1 in
    let b2 = try q.find_b_of_v v2 with Not_found -> v2 in
    q.op.upward_of b1 b2 in
  (* let cmp_v = q.cmp_v and uni_v = q.uni_v in *)
  let tpar_vs = Hashtbl.create 16 in
  List.iter
    (fun (prem,concl) ->
       List.iter
         (function
           | PredVarB (i, _, TVar a, _) ->
             (*[* Format.printf "PredVarB: prem i=%d a=%s@\n%!"
               i (var_str a); *]*)
             Hashtbl.replace tpar_vs a ()
           | PredVarB _ -> assert false
           | Eqty (TCons (Extype _, [TVar a]), _, _)
           | Eqty (_, TCons (Extype _, [TVar a]), _) ->
             (*[* Format.printf "Eqty-exty: prem a=%s@\n%!"
               (var_str a); *]*)
             Hashtbl.replace tpar_vs a ()
           | _ -> ()) prem;
       List.iter
         (function
           | PredVarB (i, _, TVar a, _) ->
             (*[* Format.printf "PredVarB: concl i=%d a=%s@\n%!"
               i (var_str a); *]*)
             Hashtbl.replace tpar_vs a ()
           | PredVarB _ -> assert false
           | Eqty (TCons (Extype _, [TVar a]), _, _)
           | Eqty (_, TCons (Extype _, [TVar a]), _) ->
             (*[* Format.printf "Eqty-exty: concl a=%s@\n%!"
               (var_str a); *]*)
             Hashtbl.replace tpar_vs a ()
           | _ -> ()) concl;
    ) brs;
  let raw_neg_brs, brs = List.partition
      (fun (_,concl) -> List.exists
          (function CFalse _ -> true | _ -> false) concl) brs in
  (* Variables not in quantifier will behave like rightmost. *)
  (* Enrich the negative branches -- they need it. *)
  let neg_brs = List.map
      (fun (prem,concl) ->
         let more = concat_map snd
             (List.filter (fun (prem2, _) -> list_diff prem2 prem = [])
                brs) in
         more @ prem, concl)
      raw_neg_brs in
  (*[* Format.printf "solve: pos_brs=@ %a@\n%!" Infer.pr_rbrs brs; *]*)
  (*[* Format.printf "solve: neg_brs=@ %a@\n%!" Infer.pr_rbrs neg_brs; *]*)
  let neg_cns = List.map
      (fun (prem, concl) ->
         let loc =
           match List.find (function CFalse _ -> true | _ -> false) concl
           with CFalse loc -> loc | _ -> assert false in
         prem, loc)
      neg_brs in
  (*[* Format.printf "solve: neg_cns=@ %a@\n%!" Infer.pr_rbrs
    (List.map (fun (cnj,_) -> cnj, []) neg_cns); *]*)
  (* An inferred exclusion tests the current solution. Asking abduction
     to make a live branch impossible can restart on a fresh local index.
     All exclusions are checked together with the final residual below. *)
  let search_negatives = List.filter (fun (_, loc) -> not (List.mem loc check_only)) neg_cns in
  let negchi_locs = Hashtbl.create 8 in
  let alphasK = Hashtbl.create 8 in
  let chi_rec = Hashtbl.create 2 in
  (* FIXME: rethink which parts need to be done for negative brs too *)
  List.iter
    (fun (prem, concl) ->
       List.iter
         (function
           | PredVarU (i, TVar b, lc_p) ->
             let lc_c = formula_loc concl in
             Hashtbl.add negchi_locs b (loc_union lc_p lc_c);
             Hashtbl.replace chi_rec i ();
             q.add_bchi b i ~posi:false ~chiK:false
           | PredVarB (i, TVar b, TVar _, lc_p) ->
             let lc_c = formula_loc concl in
             Hashtbl.add negchi_locs b (loc_union lc_p lc_c);
             q.add_bchi b i ~posi:false ~chiK:true
           | PredVarU _ | PredVarB _ -> assert false
           | _ -> ()) prem;
       List.iter
         (function
           | PredVarB (i, TVar b, TVar a, _) ->
             Hashtbl.replace alphasK a ();
             q.add_bchi b i ~posi:true ~chiK:true
           | PredVarB _ -> assert false
           | _ -> ()) concl;
    ) brs;
  (* Negative branches can hold the sole occurrence of a predicate variable
     or an existential anchor; register those so [sb_formula_pred] and
     [lift_ex_types] find them without altering live-branch registrations. *)
  List.iter
    (fun (prem, concl) ->
       List.iter
         (function
           | PredVarU (i, TVar b, lc_p) when not (Hashtbl.mem q.b_renaming b) ->
             let lc_c = formula_loc concl in
             Hashtbl.add negchi_locs b (loc_union lc_p lc_c);
             (* Mark defined unary predicates consistently with [brs], distinguishing
                them from existential [chiK] anchors in [nonrecursive_branch]. *)
             Hashtbl.replace chi_rec i ();
             q.add_bchi b i ~posi:false ~chiK:false
           | PredVarB (i, TVar b, TVar _, lc_p)
             when q.is_chiK i && not (Hashtbl.mem q.b_renaming b) ->
             let lc_c = formula_loc concl in
             Hashtbl.add negchi_locs b (loc_union lc_p lc_c);
             q.add_bchi b i ~posi:false ~chiK:true
           | _ -> ()) prem)
    raw_neg_brs;
  List.iter
    (fun (_, concl) ->
       List.iter
         (function
           | PredVarU (i, TVar a, _) when q.is_chiK i ->
             Hashtbl.add q.chiK_anchor i a
           | PredVarU (i, TVar b, _) when not (q.is_chiK i) ->
             q.add_bchi b i ~posi:true ~chiK:false
           | PredVarU _ -> assert false
           | _ -> ()) concl;
    ) brs;
  List.iter
    (fun (_, concl) ->
       List.iter
         (function
           | PredVarU (i, TVar a, _)
             when q.is_chiK i && not (Hashtbl.mem q.chiK_anchor i) ->
             Hashtbl.add q.chiK_anchor i a
           | _ -> ()) concl)
    raw_neg_brs;
  let exty_of_chi = Hashtbl.create 4 in
  List.iter
    (fun (ety, _) ->
       match Hashtbl.find sigma (Extype ety) with
       | _, (PredVarB (chi,_,_,_))::_, _, _, _ ->
         Hashtbl.add exty_of_chi chi ety
       | _ -> assert false)
    new_ex_types;
  let is_rec_exchi exchi =
    let exty = Hashtbl.find exty_of_chi exchi in
    Hashtbl.mem exty_res_chi exty in
  let brs = List.map
      (fun (prem,concl) ->
         not (List.exists (function
             | PredVarU (i, _, _) -> Hashtbl.mem chi_rec i
             | _ -> false) concl) &&
         not (List.exists (function
             | PredVarB (i, _, _, _) -> is_rec_exchi i
             | _ -> false) prem),
         prem, concl)
      brs in
  (* Written fractional numeric atoms (from contracts, constructors, or opened
     packages) remain admissible in pre-abduction integer entailment, while
     fractional bounds inferred on earlier passes are excluded so rational
     abduction still tightens them. *)
  let written_frac =
    concat_map
      (fun (_, prem, concl) ->
         map_some (function
             | A (Num_atom ((NumDefs.Eq _ | NumDefs.Leq _) as a))
               when not (Abduction.is_integral_num_atom a) -> Some a
             | _ -> None)
           (prem @ concl))
      brs in
  let allow_fractional =
    if written_frac = [] then fun _ -> false
    else fun a -> List.exists (NumDefs.eq_atom a) written_frac in
  let bparams iter_no =
    if iter_no = 0 && not !early_postcond_abd then q.get_recbvs ()
    else
      List.fold_left
        (fun bvs b ->
           (*[* Format.printf
             "solve: bvs += %s -> %a@\n%!"
             (var_str b) pr_vars (Hashtbl.find q.b_vs b); *]*)
           VarSet.union bvs (Hashtbl.find q.b_vs b))
        VarSet.empty q.negbs in
  (* keys in sorted order! *)
  let solT = List.map
      (fun i -> i, ([], []))
      (Ints.elements q.allchi) in
  let rolT, solT = List.partition (q.is_chiK % fst) solT in
  (*[* Format.printf "rol-chiK: %a@\nsol-chi: %a@\n%!"
    pr_ints (ints_of_list (List.map fst rolT))
    pr_ints (ints_of_list (List.map fst solT)); *]*)
  (*[* Format.printf "chiK_anchor:";
  Hashtbl.iter (fun k v -> Format.printf "@ %d->%s" k (var_str v))
    q.chiK_anchor; Format.printf "@\n%!"; *]*)
  let exhausted loc =
    timeout_flag := true;
    raise (NoAnswer (Type_sort, "Answers do not converge", None, loc)) in
  let initstep = ref true in
  let fallback_postcond = ref false in
  let last_pass = ref (-1) in
  (* Discarding the primary candidate after a reachable [assert false] still
     tries alternatives that might exclude it; if none succeeds, report the
     original reachable [assert false] and its solver flags rather than a
     secondary abduction failure from the exhausted retry. Explicit solver
     limits still surface because the retry did not finish searching. *)
  let preserve_reachable_assert err retry =
    match err with
    | Aux.Left (_, e) when is_reachable_assert e ->
      let saved_flags = Defs.save_solver_flags ()
      and saved_pass = !last_pass in
      let keep_original () =
        Defs.restore_solver_flags saved_flags;
        last_pass := saved_pass;
        last_solve_pass := saved_pass;
        err in
      (* Clear numeric budget flags so [is_solver_limit] only sees limits hit
         by the retry itself, not stale flags from an earlier recovered pass. *)
      NumS.clear_abd_flags ();
      (try
         match retry () with
         | Aux.Right _ as res ->
           NumS.restore_abd_flags
             (NumS.merge_abd_flags saved_flags (Defs.save_solver_flags ()));
           res
         | Aux.Left (_, retry_e) as limit when is_solver_limit retry_e -> limit
         | Aux.Left _ -> keep_original ()
       with
       | (NoAnswer _ | Contradiction _) as retry_e when is_solver_limit retry_e ->
         raise retry_e
       | NoAnswer _ | Contradiction _ -> keep_original ())
    | _ -> retry () in
  let fallback_keep_err ~orig_e ~saved_flags err retry =
    let keep () =
      Defs.restore_solver_flags saved_flags;
      err in
    match retry () with
    | Aux.Right _ as answer -> answer
    | Aux.Left (_, retry_e) as limit
      when is_reachable_assert orig_e && is_solver_limit retry_e ->
      limit
    | Aux.Left _ -> keep ()
    | exception ((NoAnswer _ | Contradiction _) as retry_e) ->
      if is_reachable_assert orig_e && is_solver_limit retry_e then
        raise retry_e;
      keep ()
    | exception Failure msg when msg = "int_of_big_int" -> keep () in
  let seen_lat_states = ref [] in
  (* Count every [loop] entry so [finish] retries cannot cycle below
     [!timeout_count] without advancing [iter_no]. *)
  let pass_count = ref 0 in
  let over_budget () = !pass_count > !timeout_count in
  let rec loop ~branches ?(call_inputs=[]) ?retry_proposal ?supplier_pass ~jump_at iter_no discard rol1 sol1 ans1_res =
    incr pass_count;
    last_pass := iter_no;
    last_solve_pass := iter_no;
    Trace.pass ~pass_count:!pass_count ~restart:!fallback_postcond ~retry:(retry_proposal <> None)
      ~supplier:(supplier_pass = Some iter_no) iter_no;
    try
    (* A failed postcondition can restart inference from the base cases.
       After the jump, give the restarted approximation time to develop.
       Each such restart gets a longer window, within the overall timeout. *)
    let jump_at =
      if !fallback_postcond && iter_no > jump_at then
        if iter_no > (max_int - 1) / 2 then max_int else 2 * iter_no + 1
      else jump_at in
    (* 1 *)
    let dropped_from_sol = ref false in
    let sol1 =
      if !drop_crossparam_at_2 && iter_no = 2 then
        List.map
          (fun (i, (vs, cnj)) ->
             i,
             (vs,
              List.filter
                (fun c ->
                   let cvs = fvs_atom c in
                   let res =
                     atom_sort c <> Type_sort &&
                     VarSet.exists (fun v1 ->
                         VarSet.exists (fun v2 -> upward_of v1 v2)
                           cvs) cvs in
                   if res then dropped_from_sol := true;
                   not res)
                cnj)) sol1
      else sol1 in
    (*[* Format.printf
      "solve: substituting invariants at step 1@\n%!"; *]*)
    let brs0 = sb_brs_PredU q sol1 branches in
    let get_g_par rol =
      List.map (fun (i, _) ->
          try
            let pv =
              find_some
                (fun (_, _, _, chiK_pos, _, _) ->
                   try
                     Some (find_some
                             (fun (j, t1, t2, lc) ->
                                if j = i then Some t2 else None)
                             chiK_pos)
                   with Not_found -> None)
                brs0 in
            let pms =
              find_some
                (function
                  | Eqty (v, tpar, lc) when v = tdelta' ->
                    Some (Eqty (pv, tpar, lc))
                  | _ -> None)
                (snd (List.assoc i rol)) in
            i, ([], [pms])
          with Not_found -> i, ([], []))
        rol in
    let g_par = get_g_par rol1 in
    (*[* Format.printf
      "solve: substituting postconds at step 1@\n%!"; *]*)
    let brs1 = sb_brs_PredB q rol1 g_par brs0 in
    (* Collect all relevant constraints together. *)
    let verif_brs = map_some
        (fun (nonrecursive_branch, chi_pos, chiK, prem, _) ->
           let allconcl = concat_map
               (fun (_, _, _, prem2, concl2) ->
                  (*[* Format.printf
                    "solve-verif_brs: subformula? %b@\nprem2=%a@\nprem=%a@\n%!"
                    (subformula prem2 prem)
                    pr_formula prem2 pr_formula prem; *]*)
                  if subformula prem2 prem
                  then concl2 else [])
               brs1 in
           (* Even though a correct program should not have dead
              cases other than dead code -- [prem] unsatisfiable --
              it does not make sense to keep dead cases for validation. *)
           let dead_case =
             try
               ignore
                 (satisfiable q empty_state
                    (prem @ allconcl));
               false
             with Contradiction _ (*[* as e *]*) ->
               (*[* Format.printf
                 "verif_brs: dead premise case: prem=@ %a@\nallconcl=@ \
                  %a@\nexc=@ %a@\n%!"
                 pr_formula prem pr_formula allconcl pr_exception e; *]*)
               true in
           if dead_case then None
           else
             Some (nonrecursive_branch, chi_pos, chiK, prem, allconcl))
        brs1 in
    (*[* Format.printf "solve: loop iter_no=%d@\nsol=@ %a@\n%!"
      iter_no pr_chi_subst sol1; *]*)
    (*[* Format.printf "brs=@ %a@\n%!" Infer.pr_rbrs5 brs1; *]*)
    (* Guard to prune postconditions. *)
    (* FIXME: is here the right place to collect it, or after
       variable lifting? *)
    let guard = concat_map
        (fun (_,(_,cnj)) -> cnj) sol1 in
    let old_initstep = !initstep in
    initstep := !fallback_postcond || iter_no < disj_step.(2);
    fallback_postcond := false;
    let sol1, brs1, abdsjelim, dissoc_abdsj, g_rol, g_rol_brs =
      if iter_no < disj_step.(0)
      then sol1, brs1, [], false, rol1,
           List.map (fun (i, ans) -> i, ans, []) rol1
      else
        (* 2 *)
        (* The [t2] arguments should become equal in the solution! *)
        let g_collect broad =
          collect
            (concat_map
               (fun (nonrecursive_branch, chi_pos, chiK_pos, prem, concl) ->
                  if nonrecursive_branch || broad
                  then
                    List.map
                      (fun (i,t1,t2,lc) ->
                         let phi =
                           Eqty (tdelta, t1, lc) :: prem @ concl in
                         (*[* Format.printf
                           "chiK: i=%d@ t1=%a@ t2=%a@ prem=%a@\nphi=%a@\n%!"
                           i pr_ty t1 pr_ty t2
                           pr_formula prem pr_formula phi;
                         *]*)
                         i, (prem, phi))
                      chiK_pos
                      (*[* else if chiK_pos <> [] then (
                    Format.printf "chiK: skipped %a@\n%!" pr_ints
                      (ints_of_list
                         (List.map (fun (i,_,_,_) -> i)
                            chiK_pos)); []) *]*)
                  else [])
               verif_brs) in
        let g_rol = g_collect (not !initstep) in
        (*[* Format.printf
          "g_rol: g_collect keys %a@\n%!"
          pr_ints (ints_of_list (List.map fst g_rol)); *]*)
        let g_rol_all =
          if !initstep then lazy (g_collect true)
          else lazy [] in
        (* 2 *)
        (* let dsj_preserve exchi =
           let exty = Hashtbl.find exty_of_chi exchi in
           try
            let chi = Hashtbl.find exty_res_chi exty in
            let _, ans = List.assoc chi sol1 in
            fvs_formula ans
           with Not_found -> VarSet.empty in *)
        let bvs = bparams iter_no in    (* for [disjelim] *)
        let abdsjelim = ref [] in
        let dissoc_abdsj = ref false in
        let g_rol_brs = List.map
            (fun (i, (_, old_ans)) ->
               let anchor =
                 try Hashtbl.find q.chiK_anchor i
                 with Not_found -> assert false in
               (*[* Format.printf
                 "solve: iter_no=%d initstep/fallback=%b disjelim \
                  for %d,@ #brs=%d of %d, anchor=%s@\n%!" iter_no
                 !initstep i
                 (try List.length (List.assoc i g_rol)
                  with Not_found -> 0)
                 (try List.length (List.assoc i (Lazy.force g_rol_all))
                  with Not_found -> 0) (var_str anchor); *]*)
               try
                 let previous_type = find_map (function
                     | Eqty (TVar v, t, _) when v = delta -> Some t
                     | Eqty (t, TVar v, _) when v = delta -> Some t
                     | _ -> None) old_ans in
                 let cnjs =
                   try List.assoc i g_rol
                   with Not_found -> List.assoc i (Lazy.force g_rol_all) in
                 (* let preserve =
                    VarSet.add delta (dsj_preserve i) in *)
                 let param_bvs =
                   VarSet.filter
                     (fun v ->
                        let b1 = try q.find_b_of_v v with Not_found -> v in
                        (*[*
                        Format.printf "@ v=%s b1=%s up=%b ren=%b,"
                          (var_str v) (var_str b1)
                          (upward_of b1 anchor) (q.param_renaming v); *]*)
                        upward_of b1 anchor && not (q.param_renaming v))
                     bvs in
                 (*[* Format.printf "@\n%!"; *]*)
                 (* [usb] is additional abductive the answer. *)
                 let up_of_anchor v = upward_of v anchor in
                 (* Caller contributions in the stored answer may still
                    contain equations between two structured types. *)
                 let previous = NumS.sort_formula (List.rev (List.filter
                     (fun atom -> atom_sort atom = Num_sort) old_ans)) in
                 let dissoc, g_abd, (g_vs, g_ans), g_brs =
                   DisjElim.disjelim q_ops ?previous_type ~previous
                     ~bvs ~param_bvs (* ~preserve *)
                     ~up_of_anchor
                     ~do_num:(disj_step.(1) <= iter_no)
                     ~guess:((iter_no < disj_step.(4)))
                     ~initstep:!initstep
                     ~residuum:(if !use_solution_in_postcond
                                then ans1_res else []) cnjs in
                 dissoc_abdsj := !dissoc_abdsj || dissoc;
                 (*[* Format.printf
                   "solve-3: disjelim pre-simpl g_ans=%a@\n%!"
                   pr_formula g_ans; *]*)
                 abdsjelim := g_abd @ !abdsjelim;
                 let ans = g_vs, g_ans in
                 i,
                 (* FIXME: unnecessary? *)
                 (if !initstep
                  then connected [delta] ans
                  else ans),
                 g_brs
               with Not_found ->
                 (*[* Format.printf
                   "solve: disjelim branches for %d not found [2]@\n%!"
                   i; *]*)
                 i, ([], []), [])
            rol1 in
        (*[* let g_rol = List.map
            (fun (i, ans, _) -> i, ans) g_rol_brs in *]*)
        let abdsjelim = List.filter
            (* eliminate old parameter tracking *)
            (function
              | Eqty (TVar v, TCons (cn, _), _) when cn = tuple ->
                not (Hashtbl.mem tpar_vs v)
              | _ -> true)
            !abdsjelim in
        (*[* Format.printf
          "solve: iter_no=%d@\nabdsjelim=%a@\n@\ng_rol.A=%a@\n%!"
          iter_no pr_formula abdsjelim pr_chi_subst g_rol;
        *]*)
        (* 4a *)
        (* Collected invariants, for filtering postconditions. *)
        let lift_ex_types i (g_vs, g_ans) =
          (* let keepvs =
             add_vars [delta; delta'] (VarSet.union localvs bvs) in *)
          (*[* Format.printf
            "lift_ex_types: i=%d g_vs=%a@ init g_ans=%a@\n%!"
            i pr_vars (vars_of_list g_vs) pr_formula g_ans;
          *]*)
          (* 3 *)
          let fvs = VarSet.diff (fvs_formula g_ans)
              (vars_of_list [delta; delta']) in
          let localvs = VarSet.inter (vars_of_list g_vs) fvs in
          let anchor =
            try Hashtbl.find q.chiK_anchor i
            with Not_found -> assert false in
          let pvs, e_vs = VarSet.partition
              (fun v -> upward_of v anchor) fvs in
          let e_vs = VarSet.elements e_vs in
          let pvs = VarSet.diff pvs localvs in
          let pvs = VarSet.elements pvs in
          (* FIXME: ensure universal variables are eliminated? *)
          let pvs, uvs = List.partition
              (fun v -> not (q.uni_v v) ||
                        VarSet.mem v bvs) pvs in
          let targs = List.map (fun v -> TVar v) pvs in
          let tpar = TCons (tuple, targs) in
          let phi =
            Eqty (tdelta', tpar, dummy_loc)
            :: g_ans in
          (*[* Format.printf
            "lift_ex_types: anchor=%s@ fvs=%a@ pvs=%a@ uvs=%a@ tpar=%a@ \
             g_ans=%a@ e_vs=%a@ phi=%a@\n%!" (var_str anchor)
            pr_vars fvs pr_vars (vars_of_list pvs) pr_vars (vars_of_list uvs)
            pr_ty tpar pr_formula g_ans
            pr_vars (vars_of_list e_vs) pr_formula phi;
          *]*)
          (* FIXME: g_vs should be ignored? *)
          e_vs, phi in
        (* 4b *)
        (* Each fresh supplier witness may reuse an unoccupied old binder.
           A name shared by two packages or used by the surrounding constraints
           keeps its meaning in both. Reserve targets across the whole pass. *)
        let context = VarSet.union (fvs_formula guard) (fvs_formula abdsjelim) in
        let occupied, fixed = List.fold_left
            (fun (seen, shared) (_, (_, ans), branches) ->
               let names = VarSet.union (fvs_formula ans)
                   (vars_of_map fvs_formula branches) in
               VarSet.union seen names, VarSet.union shared (VarSet.inter seen names))
            (context, context) g_rol_brs in
        let _, g_rol = rev_fold_map2
            (fun used (i, old) (j, (fresh, _ as incoming), branches) ->
               assert (i = j);
               let lifted = lift_ex_types i incoming in
               let fresh = VarSet.diff (vars_of_list fresh) fixed in
               let names, tpar, (vs, phi as result) =
                 converge q.op ~occupied:used ~fresh
                   ~guard ~branches ~initstep:!initstep
                   ~recover_caps:(supplier_pass = Some iter_no)
                   ~check_only:(!initstep || old_initstep ||
                                iter_no < jump_at)
                   old lifted in
               let names, (vs, _ as result) = match retry_proposal with
                 | None -> names, result
                 | Some previous ->
                   let occupied = add_vars (varmap_codom names)
                       (VarSet.union used (fvs_formula phi)) in
                   let extra = retry_witness_names ~occupied ~fresh ~parameters:(fvs_typ tpar)
                       (List.assoc i previous) result in
                   let rename v = try VarMap.find v extra with Not_found -> v in
                   varmap_merge (VarMap.map rename names) extra,
                   (List.map rename vs, hvsubst_formula extra phi) in
               let anchor = Hashtbl.find q.chiK_anchor i in
               if vs <> [] then q.add_b_vs_of anchor
                   (varmap_of_assoc (List.map (fun v -> v,v) vs));
               let branches = List.map (hvsubst_formula names) branches in
               let used = VarMap.fold (fun _ v acc -> VarSet.add v acc) names used in
               used, ((i, tpar), (i, result, branches)))
            occupied (List.rev rol1) (List.rev g_rol_brs) in
        let tpars, g_rol_brs = List.split g_rol in
        let g_rol = List.map (fun (i, ans2, _) -> i, ans2) g_rol_brs in
        (* FIXME: recheck this definition of [g_par] *)
        let g_par = get_g_par g_rol in
        (*[* Format.printf
          "solve: loop iter_no=%d@ g_par=%a@\ng_rol.B=@ %a@\n%!"
          iter_no pr_chi_subst g_par pr_chi_subst g_rol; *]*)
        (* 5 *)
        let esb = List.map
            (fun (i, tpar) ->
               let n = Extype (Hashtbl.find exty_of_chi i) in
               n, fun old ->
                 (*[* Format.printf "esb-6: old=%a new=%a@\n%!"
                   pr_ty (TCons (n, old))
                   pr_ty (TCons (n, [tpar])); *]*)
                 TCons (n, [tpar]))
            tpars in
        let esb_formula = List.map
            (function
              | Eqty (t1, t2, lc) ->
                Eqty (n_subst_typ esb t1, n_subst_typ esb t2, lc)
              | a -> a) in
        let sol1 = List.map
            (fun (i, (vs, old_phi)) ->
               let recover_escaping =
                 try Hashtbl.find q.recover_escaping i
                 with Not_found -> VarMap.empty in
               let phi = subst_formula recover_escaping
                   (esb_formula old_phi) in
               match List.find_opt (not % q.positive_b) (q.find_b i) with
               | None -> i, (vs, phi)
               | Some b ->
               let fvs = VarSet.elements
                   (VarSet.diff (fvs_formula phi)
                      (vars_of_list (delta::delta'::vs))) in
               let ibvs = Hashtbl.find q.b_vs b in
               (* Restored parameters. *)
               let rvs = List.filter
                   (fun v -> VarSet.mem v ibvs && not (List.mem v vs))
                   fvs in
               let nvs = List.filter
                   (fun v -> q.cmp_v b v = Left_of) fvs in
               let nvs =
                 varmap_of_assoc (List.map (fun v -> v, freshen_var v) nvs) in
               let escaping_sb = renaming_sb nvs in
               Hashtbl.replace q.recover_escaping
                 i (varmap_merge escaping_sb recover_escaping);
               let phi = subst_formula escaping_sb phi in
               (*[* Format.printf
                 "lift-params: i=%d@ vs=%a@ fvs=%a@ nvs=%a@ \
                  phi=%a@ phi'=%a@\n%!"
                 i pr_vars (vars_of_list vs)
                 pr_vars (vars_of_list fvs)
                 pr_vars (vars_of_list (varmap_codom nvs)) pr_formula old_phi
                 pr_formula phi; *]*)
               if not (VarMap.is_empty nvs) then q.add_b_vs_of b nvs;
               i, (varmap_codom nvs @ rvs @ vs, phi))
            sol1 in
        (*[* Format.printf
          "solve: substituting invariants at step 5@\n%!"; *]*)
        let brs0 = sb_brs_PredU q sol1 branches in
        (*[* Format.printf
          "solve: substituting postconds at step 5@\n%!"; *]*)
        let brs1 = sb_brs_PredB q g_rol g_par brs0 in
        sol1, brs1, abdsjelim, !dissoc_abdsj, g_rol, g_rol_brs in
    (*[* Format.printf
      "solve-loop: iter_no=%d -- ex. brs substituted@\n%!"
      iter_no; *]*)
    (*[* Format.printf "orig_ren=@ %a@\nbrs=@ %a@\n%!"
      pr_subst (renaming_assoc (Hashtbl.fold (fun k v sb -> (k, v)::sb)
                                  orig_ren []))
      Infer.pr_rbrs5 brs1; *]*)
    (* 7a *)
    let neg_cns1 = List.map
        (fun (prem,loc) -> sb_formula_pred q false g_rol sol1 prem, loc)
        search_negatives in
    let bvs = bparams iter_no in
    let recbvs = q.get_recbvs () in
    let nonparam_vars =
      List.fold_left
        (fun bvs b ->
           try
             let chi = q.find_chi b in
             if q.is_chiK chi then (
               (*[* Format.printf
                 "solve: nonparam_vs += %s -> %a@\n%!"
                 (var_str b) pr_vars (Hashtbl.find q.b_vs b); *]*)
               VarSet.union bvs (Hashtbl.find q.b_vs b))
             else bvs
           with Not_found -> bvs)
        VarSet.empty q.negbs in
    let early_chiKbs =
      if iter_no>0 || !early_postcond_abd then VarSet.empty
      else VarSet.diff (bparams 1) bvs in
    (* 6 *)
    let brs1 = List.map
        (fun (nonrecursive_branch, chi_pos, _, prem, concl) ->
           let chi_pos = List.map
               (fun (i, t) ->
                  match t with
                  | TVar b ->
                    (try
                       let vs, _ = List.assoc i sol1 in
                       (* Should not have variables not already in
                          the quantifier. *)
                       let renaming =
                         matchup_vars ~self_owned:true(* false *) q b vs in
                       (*[* Format.printf
                         "br_chi_pos: chi%d(%s)@ lvs=%a;@ rvs=%a@\n%!"
                         i (var_str b)
                         pr_vars (varmap_domain renaming)
                         pr_vars (vars_of_list (varmap_codom renaming));
                       *]*)
                       i, renaming
                     with Not_found -> i, VarMap.empty)
                  | _ -> assert false)
               chi_pos in
           let concl =
             if iter_no>0 || !early_postcond_abd then concl
             else
               List.filter
                 (fun a->VarSet.is_empty
                     (VarSet.inter (fvs_atom a) early_chiKbs))
                 concl in
           nonrecursive_branch, chi_pos, prem, concl) brs1 in
    let brs1 =
      if abdsjelim=[] then brs1
      else (true, [], [], abdsjelim)::brs1 in
    let xbvs = Hashtbl.fold
        (fun x xvs acc ->
           try
             (*[* Format.printf
               "xbvs: ? x=%s pos=%b xvs=%a@ %!"
               (var_str x) (q.positive_b x) pr_vars xvs;
             Format.printf "b=%d@\n%!" (q.find_chi x); *]*)
             (* FIXME: make sure to include postconditions with
                original parameters. *)
             if q.positive_b x then acc
             else (q.find_chi x, xvs)::acc
           with Not_found -> acc)
        q.b_vs [] in
    let answer =
      try
        let cand_bvs, alien_eqs, (vs, ans) =
          (* A failed guess at an earlier approximation can become part of
             a solution after widening. A retry at this pass keeps its cuts. *)
          Abduction.abd q.op ~bvs ~xbvs ~orig_ren ~call_inputs
            ~allow_fractional
            ~recover_caller:(rol1 <> [] && retry_proposal = None && not !initstep &&
                             not old_initstep && iter_no >= jump_at)
            ~b_of_v:q.find_b_of_v ~upward_of
            ~nonparam_vars ~iter_no ~trace_site:"main"
            ~discard brs1 neg_cns1 in
        (*[* Format.printf
          "solve: iter_no=%d abd answer=@ %a@\n%!"
          iter_no pr_formula ans; *]*)
        (* 7b *)
        (* Check negative constraints ("assert false" clauses) once
           all positive constraints have been involved in answering. *)
        if !neg_constrns && iter_no > 1 then
          List.iter (check_neg_clause q ans) neg_cns1;
        let ans_res, more_discard, ans_sol =
          split (iter_no>0 || !early_postcond_abd)
            ~avs:vs ans negchi_locs ~bvs ~cand_bvs q in
        (*[* Format.printf
          "solve: loop -- answer split@ more_discard=@ %a@\nans_res=@ %a@\n%!"
          pr_formula more_discard pr_formula ans_res; *]*)
        Aux.Right (alien_eqs, ans_res, more_discard, ans_sol)
      with
      (* it does not seem to make a difference *)
      | (NoAnswer (sort, msg, tys, lc)
        | Contradiction (sort, msg, tys, lc)) as e ->
        (*[* Format.printf
          "Fallback: iter_no=%d; sort=%s;@ error=@\n%a@\n%!"
          iter_no (sort_str sort) pr_exception e;
        *]*)
        Aux.Left (sort, e) in
    match answer with
    | Aux.Left _ as e -> e
    | Aux.Right (alien_eqs, ans_res, more_discard, ans_sol) ->
      let more_discard =
        if VarMap.is_empty alien_eqs then more_discard
        else subst_formula alien_eqs more_discard in
      (* 11 *)
      let finish supplier_pass rol2 sol2 =
        (* start fresh at (iter_no+1) *)
        match loop ~branches ?supplier_pass ~jump_at (iter_no+1)
                (if !use_prior_discards then discard else empty_dl)
                rol2 sol2 ans_res
        with Aux.Right _ as res -> res
           | Aux.Left (orig_sort, e) as orig_err ->
             (*[* Format.printf
               "solve-finish: fallback call iter_no=%d sort=%s@\ndisc=%a@\n%!"
               iter_no (sort_str orig_sort) pr_formula more_discard; *]*)
             let sort, s_discard =
               discard_of_sep ~empty_disc orig_sort (sep_formulas more_discard) in
             if s_discard = empty_disc then (
               (*[* Format.printf
                 "solve-finish: fallback has no discard@\ndisc.typ=%a@ \
                  disc.num=%a@\n%!" pr_subst (snd s_discard.at_typ)
                 NumDefs.pr_formula s_discard.at_num; *]*)
               raise e);
             (*[* Format.printf
               "solve-finish: ultimately sort=%s@ disc_ty=%a@ disc_num=%a@\n%!"
               (sort_str sort) pr_subst (snd s_discard.at_typ)
               NumDefs.pr_formula s_discard.at_num; *]*)
             let prev_discard_lat = discard.at_lat in
             let discard = add_discard sort s_discard discard in
             let retry () =
               let allow_lattice_retry () =
                 sort = Lattice_sort &&
                 pure_lattice_parts ~dissoc_abdsj ~dropped_from_sol:!dropped_from_sol
                   ~rol1 ~rol2 ~sol1 ~sol2 <> None &&
                 not (List.exists (LatticeS.equiv_formula s_discard.at_lat)
                        prev_discard_lat) in
               if over_budget () && not (allow_lattice_retry ()) then
                 let loc = match e with
                   | NoAnswer (_, _, _, lc) | Contradiction (_, _, _, lc)
                     when lc <> dummy_loc -> lc
                   | _ -> formula_loc more_discard in
                 exhausted loc
               else
                 loop ~branches ~call_inputs ~retry_proposal:g_rol ?supplier_pass
                   ~jump_at iter_no discard rol1 sol1 ans_res in
             if is_reachable_assert e then
               preserve_reachable_assert orig_err retry
             else if sort = Type_sort then (
               (* Discarding the only valid type can spin term abduction to its
                  step or backtrack cap; keep the original pass's error and
                  flags when the term-abduction retry finds no alternative. *)
               let saved_flags = Defs.save_solver_flags ()
               and saved_pass = !last_pass in
               let keep_original () =
                 Defs.restore_solver_flags saved_flags;
                 last_pass := saved_pass;
                 last_solve_pass := saved_pass;
                 orig_err in
               match retry () with
               | Aux.Left (Type_sort, NoAnswer (Type_sort, "term abduction failed", _, _)) ->
                 keep_original ()
               | res -> res
               | exception NoAnswer (Type_sort, "term abduction failed", _, _) ->
                 keep_original ())
             else retry () in
      (* 7-8 *)
      (* Avoid substituting [bvs] -- treat them like leftmost. *)
      let ans_sb, _ =
        let cmp_v v1 v2 =
          let c1 = VarSet.mem v1 bvs and c2 = VarSet.mem v2 bvs in
          if c1 && c2 then Same_quant
          else if c1 then Left_of
          else if c2 then Right_of
          else q.op.Defs.cmp_v v1 v2 in
        let q_op = {q.op with cmp_v} in
        (* FIXME: after splitting there are more bvs? *)
        Infer.separate_subst ~avoid:bvs ~bvs ~apply:false q_op ans_res in
      (* Do not substitute in postconditions -- they do not have free
                 variables! *)
      unfinished_postcond_flag := false;
      let unfinished_postcond = ref [] in
      let postcond_forcing = ref [] in
      let rol2 =
        if disj_step.(0) > iter_no then rol1
        else
          List.map
            (fun (i, (gvs, g_ans), g_brs) ->
               (* FIXME: code duplication with [lift_ex_types]? *)
               let tpar, g_ans = List.partition
                   (function
                     | Eqty (tv, tpar, _) when tv = tdelta' -> true
                     | _ -> false)
                   g_ans in
               (*[* Format.printf "solve-loop-9:@ g_ans=%a@\n%!"
                 pr_formula g_ans; *]*)
               let tpar =
                 match tpar with
                 | [Eqty (tv, tpar, _)] -> tpar
                 | [] -> assert false
                 | _::_ -> assert false in
               let source =
                 try
                   Some
                     (List.find
                        (function
                          | Eqty (tv, _, _) when tv = tdelta -> true
                          | Eqty (_, tv, _) when tv = tdelta -> true
                          | _ -> false)
                        g_ans)
                 with Not_found -> None in
               let source, source_vs =
                 match source with
                 | Some (Eqty (tv, source, lc)) when tv = tdelta ->
                   Some (lc, source), fvs_typ source
                 | Some (Eqty (source, tv, lc)) when tv = tdelta ->
                   Some (lc, source), fvs_typ source
                 | _ -> None, VarSet.empty in
               let bs =
                 if iter_no=0 && not !early_postcond_abd then []
                 else List.filter (not % q.positive_b) (q.find_b i) in
               let ds = List.map (fun b-> b, List.assoc b ans_sol) bs in
               let dvs, dans = fold_map
                   (fun dvs0 (b, (dvs, dans)) ->
                      (*[* Format.printf
                        "solve-loop-9: chi%d(%s)=@ %a@ +@ %a@\n%!"
                        i (var_str b) pr_ans (dvs,dans) pr_ans
                        (gvs,g_ans); *]*)
                      let target, dans = List.partition
                          (function
                            | Eqty (tv, _, _) when tv = TVar b -> true
                            | Eqty (_, tv, _) when tv = TVar b -> true
                            | _ -> false)
                          dans in
                      let target =
                        match target with
                        | [Eqty (tv, target, lc)] when tv = TVar b ->
                          Some (target, lc)
                        | [Eqty (target, tv, lc)] when tv = TVar b ->
                          Some (target, lc)
                        | [] -> None
                        | _::_ -> assert false in
                      (* No need to substitute, because variables will be
                         freshened when predicate variable is instantiated. *)
                      let sb =
                        (* FIXME: what does this b_renaming do? *)
                        List.map (fun (v,w) -> w,v)
                          (varmap_to_assoc (Hashtbl.find q.b_renaming b)) in
                      let sb = List.filter (fun (v, w) -> v <> w) sb in
                      let sb = renaming_assoc ((b, delta)::sb) in
                      let sb, dans =
                        match source, target with
                        | None, _ | _, None -> sb, dans
                        | Some (source_lc, source), Some (target, lc) ->
                          let target_cnj =
                            unify ~use_quants:false ~sb q.op
                              [Eqty (target, source, lc)] in
                          let sb, more_dans = Infer.separate_sep_subst
                              ~keep_uni:true ~apply:true q.op target_cnj in
                          let more_cnj =
                            assoc_to_formula
                              (List.filter
                                 (fun (v, _) -> VarSet.mem v source_vs)
                                 (varmap_to_assoc sb)) in
                          (*[* Format.printf
                            "solve-loop-9: target=%a@\ntarget_cnj=%a@\n%!"
                            pr_ty target pr_formula
                            (unsep_formulas target_cnj); *]*)
                          sb,
                          more_cnj @ unsep_formulas more_dans @ dans in
                      (*[* Format.printf
                        "solve-loop-9: renaming=@ %a@\ndans'=%a@\n%!"
                        pr_subst sb pr_formula (subst_formula sb dans); *]*)
                      let dvs = List.filter
                          (fun v -> not (VarMap.mem v sb)) dvs in
                      dvs @ dvs0, subst_formula sb dans)
                   [] ds in
               let dvs = gvs @ dvs in
               let dans = List.concat dans in
               if dans <> [] then (
                 unfinished_postcond_flag := true;
                 unfinished_postcond := dans @ !unfinished_postcond;
                 let dvs = vars_of_list dvs in
                 (* Some redone work because we want the answer prior
                    to variable renaming. *)
                 (*[* Format.printf
                   "postcond-forced: dvs=%a@ dans=@ %a@\n%!"
                   pr_vars dvs pr_formula dans; *]*)
                 let uvs = VarSet.diff dvs recbvs in
                 let q' = modify_q ~uni_vars:uvs q in
                 (*[* Format.printf
                   "postcond-forced: g_brs before filtering:@\n%a@\n%!"
                   (pr_line_list "| " pr_formula) g_brs; *]*)
                 let brs = List.map
                     (fun br ->
                        let br_vs = fvs_formula br in
                        let b_ans = List.filter
                            (fun c -> var_subset (fvs_atom c) br_vs)
                            dans in
                        false, [], br, b_ans) g_brs in
                 (*[* Format.printf
                   "Invariants: iter_no=%d postcond-forced \
                    abduction:@\n%!" iter_no; *]*)
                 let saved_postcond_flags = Defs.save_solver_flags () in
                 try
                   if iter_no >= disj_step.(3) then
                     let _, alien_eqs, (vs, dans_ans) =
                       Abduction.abd q'.op ~bvs:recbvs ~xbvs ~nonparam_vars
                         ~orig_ren ~b_of_v:q.find_b_of_v ~upward_of
                         ~allow_fractional
                         ~iter_no ~trace_site:"postcond" ~discard brs [] in
                     assert (VarMap.is_empty alien_eqs); assert (vs = []);
                     postcond_forcing := dans_ans @ !postcond_forcing
                 with
                 | (NoAnswer _ | Contradiction _) (*[* as e *]*) ->
                   (*[* Format.printf
                     "Postcond-abd-ans: failed iter_no=%d;@ error=@\n%a@\n%!"
                     iter_no pr_exception e; *]*)
                   Defs.restore_solver_flags saved_postcond_flags;
                   fallback_postcond := true;
                   ());
               let pvs = fvs_typ tpar in
               (* TODO: the precautionary step seems unnecessary:
                  localvs=dvs. *)
               let localvs = VarSet.diff (vars_of_list dvs) pvs in
               (*[* Format.printf
                 "solve-loop-9: localvs=%a;@ pvs=%a; iter_no=%d@\n%!"
                 pr_vars localvs pr_vars pvs iter_no; *]*)
               let vs = VarSet.elements localvs in
               let ans = dans @ g_ans in
               let pvs = VarSet.elements pvs in
               let vs = vs @ pvs in
               (* FIXME: are generalization variables impossible in tpar'? *)
               let targs =
                 List.map (fun v -> TVar v) pvs in
               let tpar' = TCons (tuple, targs) in
               let i_res = vs, Eqty (tdelta', tpar', dummy_loc) :: ans in
               (*[* Format.printf
                 "solve-loop: pvs=%a@ dvs=%a@ vs=%a dans=%a@ chi%d(.)=@ %a@\n%!"
                 pr_vars (vars_of_list pvs) pr_vars (vars_of_list dvs)
                 pr_vars (vars_of_list vs)
                 pr_formula dans i pr_ans i_res; *]*)
               i, i_res)
            g_rol_brs in
      (* 8-9 *)
      (*[* Format.printf "postcond-forced: split@\n%!"; *]*)
      let residual, _, ans_sol' =
        split false ~avs:[] !postcond_forcing negchi_locs
          ~bvs:recbvs ~cand_bvs:recbvs q in
      (* A supplier can ask for a relation between local result witnesses
         that Split cannot assign to any input predicate. Keep this choice
         only if the current residual already establishes that relation. *)
      let state = lazy (satisfiable q empty_state ans_res) in
      let unproved = List.filter (fun a ->
          not (List.exists (eq_atom a) ans_res) &&
          match a with
          | A _ -> not (implies q (Lazy.force state) [a])
          | _ -> true) residual in
      match unproved with
      | a :: _ ->
        let sort = atom_sort a in
        Aux.Left (sort, NoAnswer (sort, "unproved postcondition residual",
                                  None, formula_loc unproved))
      | [] ->
      (* 9 *)
      let sol2 = List.map
          (fun (i, (vs, ans)) ->
             (* This is supposed to substitute parent-context
                 answers. FIXME: verify formally. *)
             let ans = subst_formula ans_sb ans in
             let bs = List.filter (not % q.positive_b) (q.find_b i) in
             match bs with
             | [] -> VarMap.empty, (i, (vs, ans))
             | [b] ->
             let dvs, dans = List.assoc b ans_sol in
             let _, g_ans = List.assoc b ans_sol' in
             (*[* Format.printf
               "solve-loop-10: chi%d(%s)=@ %a@ +@ %a@\n%!"
               i (var_str b) pr_ans (dvs,dans) pr_ans (vs,ans); *]*)
             (* No need to substitute, because variables will be
                freshened when predicate variable is instantiated. *)
             let dans = subst_formula
                 (VarMap.singleton b (tdelta, dummy_loc)) dans in
             let vs' = dvs @ vs in
             (* FIXME: perhaps filter-out atoms contained upstream *)
             (* FIXME: after splitting there are more bvs? *)
             let sb, (_, ans') = simplify q.op ~bvs
                 (vs', g_ans @ dans @ ans) in
             (*[* Format.printf
               "solve-loop-10: vs=%a@ ans=%a@ chi%d(.)=@ %a@\n%!"
               pr_vars (vars_of_list vs) pr_formula ans i
               pr_ans (vs', ans'); *]*)
             sb, (i, (vs', ans'))
             | _ -> assert false)
          sol1 in
      let new_sbs, sol2 = List.split sol2 in
      (* FIXME: is it possible to have non-disjoint domains of [new_sbs]? *)
      let new_sb = varmap_concat new_sbs in
      (*[* Format.printf "Invariants.new_sb=%a@\n%!" pr_subst new_sb; *]*)
      let sol2 = List.map
          (fun (i, (vs, ans)) ->
             let ans = subst_formula new_sb ans in
             let ans_vs = fvs_formula ans in
             let vs = List.filter (fun v->VarSet.mem v ans_vs) vs in
             i, (vs, ans))
          sol2 in
      (* 10 *)
      if Trace.answers_enabled () then (
        List.iter (fun (i, ans) ->
            Trace.answer ~iter_no ~kind:Trace.Pre i (pr_to_str pr_ans ans))
          sol2;
        List.iter (fun (i, ans) ->
            Trace.answer ~iter_no ~kind:Trace.Post i (pr_to_str pr_ans ans))
          rol2);
      let finished1 =
        iter_no >= 1 && List.for_all2
          (fun (i,(_,ans2)) (j,(_,ans1)) -> assert (i=j);
            (*[* Format.printf
              "solve-finished: comparing X%d@\nans2=%a@\nans1=%a@\n\
               subformula=%b@\n%!"
              i pr_formula ans2 pr_formula ans1 (subformula ans2 ans1); *]*)
            subformula ans2 ans1)
          sol2 sol1 in
      let finished2 =
        List.for_all2
          (fun (i,(_,ans2)) (j,(_,ans1)) -> assert (i=j);
            (*[* Format.printf
              "solve-finished: comparing ex.2>1 X%d@\nans2=%a@\n\
               ans1=%a@\nsubformula=%b@\n%!"
              i pr_formula ans2 pr_formula ans1 (subformula ans2 ans1); *]*)
            subformula ans2 ans1)
          rol2 rol1 in
      let finished3 =
        List.for_all2
          (fun (i,(_,ans1)) (j,(_,ans2)) -> assert (i=j);
            (*[* Format.printf
              "solve-finished: comparing ex.1>2 X%d@\nans2=%a@\n\
               ans1=%a@\nsubformula=%b@\n%!"
              i pr_formula ans2 pr_formula ans1 (subformula ans1 ans2); *]*)
            subformula ans1 ans2)
          rol1 rol2 in
      let finished = not dissoc_abdsj && not !unfinished_postcond_flag &&
                     not !dropped_from_sol &&
                     finished1 && finished2 && finished3 in
      (*[* Format.printf "solve-loop: dissoc_abdsj=%b initstep=%b \
                           old_initstep=%b@ dropped=%b@ finished 1=%b, 2=%b, 3=%b, r=%b@\n%!"
        dissoc_abdsj !initstep old_initstep !dropped_from_sol
        finished1 finished2 finished3 finished; *]*)
      if not !initstep && finished
      then                              (* final solution *)
        Aux.Right (iter_no, ans_res, rol2, sol2)
        (* Do at least three iterations: 0, 1, 2, without letting an
           over-budget initialization retry advance past [!timeout_count]. *)
      else if iter_no <= 1 && finished && (!pass_count <= 2 || not (over_budget ()))
      then loop ~branches ?supplier_pass ~jump_at (iter_no+1)
          (if !use_prior_discards then discard else empty_dl)
          rol2 sol1 ans_res
      else (
        if iter_no = 1 && not finished1 && retry_proposal = None && discard = empty_dl then
          check_recursive_guards q chi_rec branches (List.map fst sol1);
        if (iter_no >= !timeout_count || over_budget ()) &&
           not (pure_lattice_progress ~seen:seen_lat_states ~dissoc_abdsj
                  ~dropped_from_sol:!dropped_from_sol
                  ~rol1 ~rol2 ~sol1 ~sol2 ~discard_lat:discard.at_lat)
        then
          let unfinished1 =
            concat_map2
              (fun (i,(_,ans2)) (j,(_,ans1)) ->
                 formula_diff ans2 ans1)
              sol2 sol1 in
          let unfinished2 =
            concat_map2
              (fun (i,(_,ans2)) (j,(_,ans1)) ->
                 formula_diff ans2 ans1)
              rol2 rol1 in
          let unfinished3 =
            concat_map2
              (fun (i,(_,ans1)) (j,(_,ans2)) ->
                 formula_diff ans1 ans2)
              rol1 rol2 in
          (*[* Format.printf
            "solve-loop: unfinished!@\nunf1=%a@\nunf2=%a@\nunf3=%a@\n%!"
            pr_formula unfinished1 pr_formula unfinished2
            pr_formula unfinished3; *]*)
          let loc = formula_loc
              (!unfinished_postcond @
                 unfinished1 @ unfinished2 @ unfinished3) in
          let loc = if loc = dummy_loc then formula_loc ans_res else loc in
          exhausted loc
        else
          (* Both predicates can repeat while widening renews a caller demand.
             Try its tighter supplier caps on the existing interface for one pass.
             Subsequent passes use the ordinary jump and stopping test. *)
          let supplier_pass =
            if supplier_pass = None && iter_no >= jump_at && not !initstep &&
               !unfinished_postcond_flag && finished1 && finished2 && finished3 &&
               not dissoc_abdsj && not !dropped_from_sol &&
               Strategy.is_enabled Strategy.supplier_pass
            then Some (iter_no+1) else supplier_pass in
          finish supplier_pass rol2 sol2)
    with Inconsistent_proposal (sort, exn) -> Aux.Left (sort, exn) in
  let start ?(call_inputs=[]) branches =
    Defs.clear_solver_flags ();
    initstep := true;
    fallback_postcond := false;
    seen_lat_states := [];
    pass_count := 0;
    loop ~branches ~call_inputs ~jump_at:disj_step.(5) 0 empty_dl rolT solT [] in
  let opens_result_at_caller (_, prem, _) =
    opens_result_at_caller ~is_rec_exchi prem in
  let search brs =
    match start brs with
    | Aux.Left (Type_sort, orig_e) as err when Strategy.is_enabled Strategy.call_inputs ->
      preserve_reachable_assert err (fun () ->
          let saved_err_flags = Defs.save_solver_flags () in
          let callers, producers = List.partition opens_result_at_caller brs in
          let propose call_inputs =
            ignore (Strategy.on Strategy.call_inputs);
            Trace.solve_retry "call_inputs";
            if callers = [] then start ~call_inputs brs, None else
            match fallback_keep_err ~orig_e ~saved_flags:saved_err_flags err
                    (fun () -> start ~call_inputs producers) with
            | Aux.Left _ as res -> res, None
            | Aux.Right (pass, _, rol, sol) ->
              if pass >= !timeout_count || over_budget () then
                exhausted (formula_loc (concat_map (fun (_, prem, _) -> prem) callers));
              loop ~branches:brs ~jump_at:disj_step.(5) (pass+1) empty_dl rol sol [], Some (rol, sol) in
          let previous = if callers = [] then err, None else propose [] in
          match previous with
          | Aux.Left (Type_sort, _), _ ->
            let sites = List.filter (fun (_, _, c) -> List.exists (function
                | PredVarU (i, TVar _, _) -> not (q.is_chiK i)
                | _ -> false) c) brs in
            let required = forced_call_guard q.op (List.map (fun (_, p, c) -> p, c) brs) in
            let known, deferred = List.partition (fun (_, p, _) -> required p) sites in
            let samples = call_input_samples q brs known in
            let rec retry samples deferred = function
              | (Aux.Left (Type_sort, _) as failure), Some (rol, sol) when deferred <> [] ->
                let expand ((_, p, _) as br) = if opens_result_at_caller br
                  then sb_formula_pred q false rol sol p else p in
                (* Use a rejected proposal only to suggest calls behind a
                   result opening. Give the next search the original arguments
                   and check its result against every original branch. *)
                let context = map_some (fun ((_, p, c) as br) ->
                    if List.exists (function PredVarU _ -> true | _ -> false) p then None
                    else Some (expand br, c @ concat_map (function
                        | PredVarU _ as pred -> sb_atom_pred q true rol sol pred
                        | _ -> []) c)) brs in
                let reachable = forced_call_guard q.op context in
                let new_sites, rest = List.partition (fun br -> reachable (expand br)) deferred in
                (match call_input_samples q brs new_sites with
                 | [] -> failure
                 | extra ->
                   let samples = samples @ extra in
                   retry samples rest (propose samples))
              | result, _ -> result in
            retry samples (List.filter opens_result_at_caller deferred)
              (if samples = [] then previous else propose samples)
          | result, _ -> result)
    | result -> result in
  (* A caller may be typeable even without its numeric guard. Try this
     stronger problem once. Keep the prefix, the constraints on guard
     evaluation, and the original negative checks. A solution of P => C
     uses the same witnesses to satisfy (P /\ G) => C. *)
  Trace.solve_begin ();
  let answer =
    try
      let result = match search brs with
        | Aux.Left (Type_sort, orig_e) as err
          when not !force_nodeadcode && Strategy.is_enabled Strategy.guardless_callers ->
          preserve_reachable_assert err (fun () ->
              match strengthen_guarded_callers ~is_chiK:q.is_chiK brs with
              | None -> err
              | Some strengthened ->
                ignore (Strategy.on Strategy.guardless_callers);
                let saved_err_flags = Defs.save_solver_flags () in
                Trace.solve_retry "guardless_callers";
                fallback_keep_err ~orig_e ~saved_flags:saved_err_flags err
                  (fun () -> search strengthened))
        | result -> result in
      match result with
      | Aux.Left (_, e) -> raise e
      | Aux.Right answer -> answer
    with exn ->
      let bt = Printexc.get_raw_backtrace () in
      Trace.solve_end (if !timeout_flag then "timeout" else "failed") !last_pass;
      Printexc.raise_with_backtrace exn bt in
  let check_arm residual_state rol sol (arm_prem, arm_guard, arm_loc) =
    let cnj =
      sb_formula_pred ~readonly:true q false rol sol arm_prem @
      sb_formula_pred ~readonly:true q true rol sol arm_guard in
    try
      ignore (satisfiable ~charge:(NumS.traced_row_charge "check_arm.satisfiable")
                q residual_state cnj);
      None
    with
    | Contradiction (sort, _, _, _) -> Some (sort, arm_loc)
    | NumS.Projection_limit _ -> None in
  try
    let rec settle ((pass, ans_res, rol, sol) as answer) =
      (* The fixpoint loop converged; post-convergence refusals (reachable
         asserts, unreachable arms, hidden extrema) must not inherit budget or
         dead-code flags left behind by earlier passes. *)
      Defs.clear_solver_flags ();
      (* An inconsistent residual would make every assert-false guard
         appear unreachable. *)
      let residual_state = satisfiable q empty_state ans_res in
      let can_export =
        check_only = [] && pass < !timeout_count && not (over_budget ()) in
      match check_hidden_extrema q ~can_export ~written ~brs rol sol ans_res with
      | Covered replacement ->
        let residual_state = match replacement with
          | None -> residual_state
          | Some num ->
            let ty_st, _, ord_st, lat_st = residual_state in
            ty_st, NumS.satisfiable_exn num, ord_st, lat_st in
        List.iter (fun (cnj, loc) ->
            let reachable =
              try
                let guard = sb_formula_pred q false rol sol cnj in
                ignore (satisfiable q residual_state guard);
                true
              with Contradiction _ -> false in
            if reachable then raise (Contradiction
                (Type_sort, reachable_assert_msg, None, loc)))
          neg_cns;
        (match on_unreachable_arm with
         | None when !nodeadcode ->
           List.iter (fun arm ->
               match check_arm residual_state rol sol arm with
               | None -> ()
               | Some (sort, arm_loc) ->
                 deadcode_flag := true;
                 raise (Contradiction (sort, unreachable_arm_msg, None, arm_loc)))
             arms
         | _ -> ());
        answer, residual_state
      | Export {owner; guard; instantiated; refusal} ->
        let saved_flags = Defs.save_solver_flags () in
        let fail () = Defs.restore_solver_flags saved_flags; raise refusal in
        let keeps_guard rol sol =
          let phi = sb_atom_pred q false rol sol (owner_predicate q owner) in
          let _, state, _, _ = satisfiable q empty_state phi in
          NumS.implies_cnj state instantiated in
        (try
           let id = q.find_chi owner in
           let sol = List.map (fun (i, (vs, phi)) ->
               if i <> id then i, (vs, phi)
               else i, (vs @ VarSet.elements (VarSet.diff (NumDefs.fvs_formula guard)
                                                 (vars_of_list vs)),
                        NumS.num_to_formula guard @ phi)) sol in
           if not (keeps_guard rol sol) then raise refusal;
           Trace.solve_retry "export_precondition";
           match loop ~branches:brs ~jump_at:disj_step.(5) (pass+1) empty_dl rol sol [] with
           | Aux.Left _ -> fail ()
           | Aux.Right replay ->
             let ((_, _, rol, sol), _) as replayed = settle replay in
             if keeps_guard rol sol then replayed else fail ()
         with NoAnswer _ | Contradiction _ -> fail ()
            (* Speculative replay can still hit int overflow when exporting a large intermediate term. *)
            | Failure msg when msg = "int_of_big_int" -> fail ()) in
    let (final_pass, ans_res, rol, sol), final_residual_state = settle answer in
    (match on_unreachable_arm with
     | Some report ->
       List.iter (fun arm ->
           match check_arm final_residual_state rol sol arm with
           | None -> ()
           | Some (sort, arm_loc) -> report sort arm_loc)
         arms
     | None -> ());
    let bvs = bparams !timeout_count in
    (* Push parameters to the right so that they are kept in answers. *)
    let q_op =
      let cmp_v v1 v2 =
        let c1 = VarSet.mem v1 bvs and c2 = VarSet.mem v2 bvs in
        if c1 && c2 then Same_quant
        else if c1 then Left_of
        else if c2 then Right_of
        else q.op.Defs.cmp_v v1 v2 in
      {q.op with cmp_v} in
    let ans_sb, _ =
      Infer.separate_subst ~bvs ~apply:false q_op ans_res in
    (*[* Format.printf "solve: final@\nans_res=%a@\nans_sb=%a@\n%!"
      pr_formula ans_res pr_subst ans_sb;
    *]*)
    (* Substitute the solutions for existential types. *)
    let etys_sb = List.map
        (fun (ex_i,_) ->
           let n = Extype ex_i in
           n, (function
               | [TCons (t, args)] when t=tuple -> TCons (n, args)
               | targs -> TCons (n, targs)))
        new_ex_types in
    let esb_formula = List.map
        (function
          | Eqty (t1, t2, lc) ->
            Eqty (n_subst_typ etys_sb t1, n_subst_typ etys_sb t2, lc)
          | a -> a) in
    let esb_ans (i, (vs, ans)) =
      i, (vs, esb_formula ans) in
    let ans_res = esb_formula ans_res in
    (*[* Format.printf "solve: final@\nans_res'=%a@\n%!"
      pr_formula ans_res; *]*)
    let sol = List.map esb_ans sol in
    let packages = List.map
      (fun (ex_i, loc) ->
         let _, exphi, ty, _, pvs = Hashtbl.find sigma (Extype ex_i) in
         let ty = match ty with [ty] -> ty | _ -> assert false in
         let chi_i, t1, t2 =
           match exphi with
           | PredVarB (chi_i,t1,t2,_) :: _ -> chi_i, t1, t2
           | _ -> assert false in
         assert (ty = t1 && t1 = tdelta);
         assert (t2 = tdelta' && pvs = [delta']);
         let chi_vs, phi =
           try List.assoc chi_i rol
           with Not_found ->
             (* FIXME *)
             (*[* Format.printf
               "solve-new_ex_types: chi_i=%d out of %s@\n%!"
               chi_i (String.concat ","
                        (List.map (string_of_int % fst) rol)); *]*)
             [], [] in
         let sb, rphi =
           Infer.separate_subst ~bvs:(vars_of_list (chi_vs @ pvs))
             ~apply:true q_op phi in
         let sb = update_sb ~more_sb:ans_sb sb in
         let sb = List.map
             (function
               | v, (TVar v2, lc) when v2=delta || v2=delta' ->
                 v2, (TVar v, lc)
               | sv -> sv)
             (varmap_to_assoc sb) in
         let sb = varmap_of_assoc sb in
         (* FIXME: shouln't we propagate [sb] to other answers? *)
         let rty = subst_typ sb ty
         and rphi = subst_formula sb rphi in
         (* FIXME: We ignore the "predicted" parameters and instead
            collect the free variables as actual parameters. *)
         let pvs =
           try
             match fst (VarMap.find delta' sb) with
             | TCons (t, args) when t=tuple ->
               concat_map
                 (fun a -> VarSet.elements (fvs_typ a)) args
             | t -> VarSet.elements (fvs_typ t)
           with Not_found -> [delta'] in
         (* Keep every package parameter quantified so [freshen_cns_scheme]
            finds it in [vs] even when the package had no solved branches. *)
         let allvs = add_vars pvs (VarSet.union (fvs_formula rphi) (fvs_typ rty)) in
         (*[* Format.printf
           "solve-ex_types: ex_i=%d@ t1=%a@ t2=%a@ ty=%a@ chi_vs=%a@ rty=%a@ allvs=%a@ pvs=%a@ rphi=%a@ @\nphi=%a@\n%!"
           ex_i pr_ty t1 pr_ty t2 pr_ty ty
           pr_vars (vars_of_list chi_vs) pr_ty rty
           pr_vars allvs pr_vars (vars_of_list pvs)
           pr_formula rphi pr_formula phi;
         *]*)
         let ety_n = Extype ex_i in
         ety_n, (VarSet.elements allvs, rphi, [rty], ety_n, pvs)) new_ex_types in
    List.iter (fun (name, scheme) -> Hashtbl.replace sigma name scheme) packages;
    (*[* Format.printf "solve: returning@\n%!"; *]*)
    Trace.solve_end "converged" final_pass;
    {q.op with b_renaming = (fun b ->
         try Hashtbl.find q.b_renaming b with Not_found -> VarMap.empty)},
    ans_res, sol
  with exn ->
    let bt = Printexc.get_raw_backtrace () in
    Trace.solve_end "failed-after-convergence" !last_pass;
    Printexc.raise_with_backtrace exn bt

let with_assertion_settings ~uses_pos_assertions run =
  if not uses_pos_assertions || !same_with_assertions then run () else
  let reward = !NumS.reward_constrn and prefer = !NumS.prefer_bound_to_local in
  let restore () =
    NumS.reward_constrn := reward;
    NumS.prefer_bound_to_local := prefer in
  NumS.reward_constrn := -1;
  NumS.prefer_bound_to_local := true;
  try let result = run () in restore (); result
  with err -> restore (); raise err

let solve ?(check_only=[]) ?(arms=[]) ?on_unreachable_arm ?written ~uses_pos_assertions q_ops new_ex_types exty_res_chi brs =
  timeout_flag := false;
  unfinished_postcond_flag := false;
  with_assertion_settings ~uses_pos_assertions (fun () ->
      solve_constraints check_only arms on_unreachable_arm written q_ops
        new_ex_types exty_res_chi brs)
