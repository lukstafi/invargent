(** Per-solve predicate-variable quantifier environment and substitution.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Defs
open Terms
open Aux
open Problem

type places = var_name VarMap.t

type t = {
  op : quant_ops;
  cmp_v : var_name -> var_name -> var_scope;
  uni_v : var_name -> bool;
  settle_types : bvs:VarSet.t -> subst -> subst;
  places : places ref;
  positive_b : var_name -> bool;
  is_chiK : int -> bool;
  add_b_vs_of : var_name -> hvsubst -> unit;
  b_vs : (var_name, VarSet.t) Hashtbl.t;
  b_qvs : (var_name, var_name list) Hashtbl.t;
  b_renaming : (var_name, hvsubst) Hashtbl.t;
  add_bchi : var_name -> int -> posi:bool -> chiK:bool -> unit;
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
  checkpoint : unit -> unit -> unit;
}

(* Prenexing puts an index that a match arm picks in a later block than the
   parameter of a local function outside the match. The type of the match's
   result comes before that parameter, and it determines the index. So the
   index takes the place of the type's variable: [∃a ∀u ∃v. a = t[v] ∧ φ]
   equals [∃a ∃v ∀u. a = t[v] ∧ φ] when [t] determines [v] (#1285).

   A type variable that an arm picks moves in the same way (#1324).

   The places outlast the pass, since the predicate answers of later passes
   mention the moved variables. *)
let settle_types (q_ops : quant_ops) =
  let places = ref VarMap.empty and names = Hashtbl.create 8 in
  let place v = try VarMap.find v !places with Not_found -> v in
  let cmp_v v1 v2 =
    let p1 = place v1 and p2 = place v2 in
    if v1 = v2 || p1 == v1 && p2 == v2 then q_ops.cmp_v v1 v2
    else match q_ops.cmp_v p1 p2 with
      | Same_params -> Same_quant
      | c -> c in
  let upward_of v1 v2 = q_ops.upward_of (place v1) (place v2) in
  (* The coefficient of the only variable. In [m - m] it is zero. *)
  let rec coefficient = function
    | NumDefs.Cst _ -> Some (Num.num_of_int 0)
    | NumDefs.Lin (i, j, _) -> Some Num.(num_of_int i // num_of_int j)
    | NumDefs.Add ts ->
      List.fold_left (fun sum t ->
          match sum, coefficient t with
          | Some a, Some b -> Some (Num.add_num a b)
          | _ -> None) (Some (Num.num_of_int 0)) ts
    | NumDefs.Mul _ -> None in
  let injective t = match coefficient t with
    | Some c -> Num.sign_num c <> 0
    | None -> false in
  let determined t =
    match t, VarSet.elements (fvs_typ t) with
    | (TVar _ | Alien (Order_term _ | Lattice_term (LatticeDefs.LVar _))), [v] -> Some v
    | Alien (Num_term n), [v] when injective n -> Some v
    | _ -> None in
  let settle ~bvs ans =
    let free v = not (q_ops.uni_v v || VarSet.mem v bvs) in
    let later a v = cmp_v a v = Left_of in
    let move a v =
      if free v && later a v then places := VarMap.add v (place a) !places in
    let rec index a t =
      if typ_is_type t then
        match t with
        | TCons (n, ts) -> TCons (n, List.map (index a) ts)
        | Fun (t1, t2) -> Fun (index a t1, index a t2)
        | TVar v -> move a v; t
        | Alien _ -> t
      else if not (VarSet.exists (later a) (fvs_typ t)) then t
      else match determined t with
        | Some v -> move a v; t
        | None ->
          (* The type determines the value of the term, and not its variables. *)
          let v =
            try Hashtbl.find names t
            with Not_found ->
              let v = fresh_var (typ_sort t) in
              Hashtbl.add names t v; v in
          move a v;
          TVar v in
    VarMap.mapi (fun a (t, lc) -> (if free a then index a t else t), lc) ans in
  { q_ops with cmp_v; upward_of }, places, names, settle

let create q_ops =
  let q_ops, places, names, settle_types = settle_types q_ops in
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
  let param_renaming v = Hashtbl.mem param_ren v in
  let find_b i = Hashtbl.find_all chi_b i in
  let find_b_of_v v = Hashtbl.find v_b v in
  (* A parameter is enclosed by what encloses its predicate variable. *)
  let owner v = try find_b_of_v v with Not_found -> v in
  let q_ops = { q_ops with
                upward_of = fun v1 v2 -> q_ops.upward_of (owner v1) (owner v2) } in
  let find_chi b = Hashtbl.find b_chi b in
  let rec add_bchi b i ~posi ~chiK =
    Hashtbl.replace v_b b b;
    if Hashtbl.mem b_chi b then
      assert (Hashtbl.find b_chi b = i)
    else (
      if posi then Hashtbl.add posi_b b ()
      else q.negbs <- b :: q.negbs;
      if chiK then Hashtbl.add chiK_i i ()
      else if not posi then recbvs := VarSet.add b !recbvs;
      q.allchi <- Ints.add i q.allchi;
      Hashtbl.add chi_b i b;
      Hashtbl.add b_chi b i;
      q.add_b_vs_of b (VarMap.singleton delta b))
  and add_b_vs_of b rvs =
    let b_is_chiK =
      try is_chiK (find_chi b)
      with Not_found -> Hashtbl.replace posi_b b (); true in
    let qvs = try Hashtbl.find b_qvs b with Not_found -> [] in
    let rvs = VarMap.filter (fun _ v -> not (List.mem v qvs)) rvs in
    let vs = varmap_codom rvs in
    let vss = vars_of_list vs in
    if not (positive_b b) && not b_is_chiK then
      recbvs := VarSet.union vss !recbvs;
    if not (positive_b b) && b_is_chiK then
      VarMap.iter (fun o v ->
          Hashtbl.add orig_ren v o;
          if VarSet.mem o !recbvs then Hashtbl.add param_ren v ())
        rvs;
    List.iter (fun v -> q_ops.same_as v b; Hashtbl.replace v_b v b) vs;
    q.allbvs <- VarSet.union q.allbvs vss;
    if Hashtbl.mem posi_b b then
      List.iter (fun v -> Hashtbl.add posi_b v ()) vs;
    try
      let ovs = Hashtbl.find b_vs b in
      Hashtbl.replace b_vs b (VarSet.union ovs vss);
      let orenaming = Hashtbl.find b_renaming b in
      Hashtbl.replace b_renaming b (varmap_merge rvs orenaming);
      Hashtbl.replace b_qvs b (vs @ qvs)
    with Not_found ->
      Hashtbl.add b_vs b (vars_of_list (b :: vs));
      Hashtbl.add b_renaming b rvs;
      Hashtbl.add b_qvs b vs
  and q = {
    op = q_ops;
    cmp_v = q_ops.cmp_v;
    uni_v = q_ops.uni_v;
    settle_types;
    places;
    add_b_vs_of;
    allchi = Ints.empty;
    chiK_anchor;
    b_vs;
    b_renaming;
    b_qvs;
    allbvs = VarSet.empty;
    add_bchi;
    find_b;
    find_b_of_v;
    find_chi;
    is_chiK;
    positive_b;
    negbs = [];
    get_recbvs;
    param_renaming;
    recover_escaping = Hashtbl.create 8;
    checkpoint = (fun () ->
        let { allbvs; allchi; negbs; _ } = q
        and old_places = !places and old_recbvs = !recbvs in
        let tables = [
          q_ops.checkpoint ();
          hashtbl_checkpoint names;
          hashtbl_checkpoint posi_b;
          hashtbl_checkpoint chiK_i;
          hashtbl_checkpoint chiK_anchor;
          hashtbl_checkpoint b_vs;
          hashtbl_checkpoint b_renaming;
          hashtbl_checkpoint b_qvs;
          hashtbl_checkpoint chi_b;
          hashtbl_checkpoint b_chi;
          hashtbl_checkpoint v_b;
          hashtbl_checkpoint param_ren;
          hashtbl_checkpoint orig_ren;
          hashtbl_checkpoint q.recover_escaping;
        ] in
        fun () ->
          List.iter (fun restore -> restore ()) tables;
          places := old_places;
          recbvs := old_recbvs;
          q.allbvs <- allbvs;
          q.allchi <- allchi;
          q.negbs <- negbs);
  } in
  q, orig_ren

let modify_uni ~uni_vars q =
  let q_uni = q.uni_v in
  let uni_v v = if VarSet.mem v uni_vars then true else q_uni v in
  let op = { q.op with uni_v } in
  { q with op; uni_v }

(* A pass can guess the type of an outer variable from one arm, and thereby
   move a type variable of that arm. Once a predicate answer takes the outer
   variable for its parameter, the premise of the arm can equate the arm's
   variable to a type that the arm opens. It then needs its own place back.
   In [non_pointwise_zip1], [fs : List t] has [t = c → a] in the arm of
   [Succ1]. A predicate answer that mentions the variable itself relies on
   the place that it moved to. *)
let forget_places q answers =
  let mentioned = List.fold_left (fun vs answer ->
      Pred.Map.fold (fun _ (_, phi) vs -> VarSet.union (fvs_formula phi) vs) answer vs)
      VarSet.empty answers in
  q.places := VarMap.filter (fun v _ ->
      var_sort v <> Type_sort || VarSet.mem v mentioned) !(q.places)

let upward_of q = q.op.upward_of

let pred_of_id q i =
  let kind = if q.is_chiK i then Pred.Postcondition else Pred.Invariant in
  Pred.make ~kind i

let renaming_sb = VarMap.map (fun w -> TVar w, dummy_loc)

let renaming_assoc sb =
  varmap_of_assoc (List.map (fun (v, w) -> v, (TVar w, dummy_loc)) sb)

let matchup_vars ?(readonly = false) ~self_owned q b vs =
  let orvs =
    if readonly then Hashtbl.find q.b_renaming b
    else try Hashtbl.find q.b_renaming b with Not_found -> assert false in
  let nvs = List.filter (fun v -> not (VarMap.mem v orvs)) vs in
  let nrvs =
    if self_owned then List.map (fun v -> v, v) nvs
    else List.map (fun v -> v, freshen_var v) nvs in
  let nrvs = varmap_of_assoc nrvs in
  if not readonly then q.add_b_vs_of b nrvs;
  varmap_merge nrvs orvs

let sb_atom_PredU q posi psb = function
  | PredVarU (i, (TVar b as t), loc) ->
    (match Pred.Map.find_opt (pred_of_id q i) psb with
     | Some (vs, phi) ->
       let renaming =
         renaming_sb (matchup_vars ~self_owned:(not posi) q b vs) in
       replace_loc loc (sb_phi_unary t (subst_formula renaming phi))
     | None -> [])
  | PredVarB _ -> []
  | a -> [a]

let sb_formula_PredU q posi psb phi =
  concat_map (sb_atom_PredU q posi psb) phi

let sb_brs_PredU q sol (brs : raw_branch list) : u_subst_branch list =
  List.map (fun ({ is_nonrec; prem; concl } : raw_branch) -> ({
      is_nonrec;
      chi_pos =
        map_some (function
            | PredVarU (i, t, _) -> Some ({ pred = pred_of_id q i; arg = t } : chi_use)
            | _ -> None) concl;
      chiK_neg =
        map_some (function
            | PredVarB (i, t1, t2, lc) ->
              Some ({ pred = pred_of_id q i; arg = t1; param = t2; loc = lc } : chiK_use)
            | _ -> None) prem;
      chiK_pos =
        map_some (function
            | PredVarB (i, t1, t2, lc) ->
              Some ({ pred = pred_of_id q i; arg = t1; param = t2; loc = lc } : chiK_use)
            | _ -> None) concl;
      prem = sb_formula_PredU q false sol prem;
      concl = sb_formula_PredU q true sol concl;
    } : u_subst_branch)) brs

let sb_PredB q posi psb { pred; arg; param; loc } =
  match arg with
  | TVar b ->
    (match Pred.Map.find_opt pred psb with
     | Some (vs, phi) ->
       let renaming =
         renaming_sb (matchup_vars ~self_owned:posi q b vs) in
       replace_loc loc (sb_phi_binary arg param (subst_formula renaming phi))
     | None -> [])
  | _ -> []

let sb_PredB_par psb ({ pred; arg } : chi_use) =
  match Pred.Map.find_opt pred psb with
  | Some (_, phi) -> sb_phi_binary arg arg phi
  | None -> []

let sb_brs_PredB q rol par (brs : u_subst_branch list) : subst_branch list =
  List.map (fun ({ is_nonrec; chi_pos; chiK_neg; chiK_pos; prem; concl } : u_subst_branch) -> ({
      is_nonrec;
      chi_pos;
      chiK_neg;
      chiK_pos;
      prem = concat_map (sb_PredB q false rol) chiK_neg @ prem;
      concl = concat_map (sb_PredB_par par) chi_pos @ concl;
    } : subst_branch)) brs

let sb_atom_pred ?(readonly = false) q posi rol sol = function
  | PredVarU (i, (TVar b as t), loc) as a ->
    if readonly && not (Hashtbl.mem q.b_renaming b) then [a]
    else
      (match Pred.Map.find_opt (pred_of_id q i) sol with
       | Some (vs, phi) ->
         let renaming =
           renaming_sb (matchup_vars ~readonly ~self_owned:(not posi) q b vs) in
         replace_loc loc (sb_phi_unary t (subst_formula renaming phi))
       | None -> [a])
  | PredVarB (i, (TVar b as t1), t2, loc) as a ->
    if readonly && not (Hashtbl.mem q.b_renaming b) then [a]
    else
      (match Pred.Map.find_opt (pred_of_id q i) rol with
       | Some (vs, phi) ->
         let renaming =
           renaming_sb (matchup_vars ~readonly ~self_owned:posi q b vs) in
         replace_loc loc (sb_phi_binary t1 t2 (subst_formula renaming phi))
       | None -> [a])
  | a -> [a]

let sb_formula_pred ?readonly q posi rol sol phi =
  concat_map (sb_atom_pred ?readonly q posi rol sol) phi

let bparams q =
  List.fold_left (fun bvs b -> VarSet.union bvs (Hashtbl.find q.b_vs b))
    VarSet.empty q.negbs
