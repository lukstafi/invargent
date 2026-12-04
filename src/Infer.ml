(** Inferring and normalizing formulas for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)

let annotating_fun = ref true
let annotating_letin = ref false
let inform_toplevel = ref false
let time_toplevel = ref false
let merge_rec_nonrec = ref (* false *)true

open Defs
open Terms
open Aux

type cnstrnt =
| A of formula
| And of cnstrnt list
| Impl of formula * cnstrnt
| Or of var_name *
          (VarSet.t * cnstrnt * formula * (unit -> unit)) list * cnstrnt
| All of VarSet.t * cnstrnt
| Ex of VarSet.t * cnstrnt

let rec atoms_of_cnstrnt k = function
| A cnj -> k cnj
| And [] -> k []
| And [cn] -> atoms_of_cnstrnt k cn
| And (cn::cns) ->
  atoms_of_cnstrnt
    (fun cnj0 -> atoms_of_cnstrnt
      (fun cnj1 -> k (cnj0 @ cnj1)) (And cns))
    cn
| Impl ([], cn) -> atoms_of_cnstrnt k cn
| All (vs, cn) ->
  if VarSet.is_empty vs then atoms_of_cnstrnt k cn
  else All (vs, atoms_of_cnstrnt k cn)
| Ex (vs, cn) ->
  if VarSet.is_empty vs then atoms_of_cnstrnt k cn
  else Ex (vs, atoms_of_cnstrnt k cn)
| _ -> assert false

open Format

let rec pr_cnstrnt ppf = function
  | A atoms -> pr_formula ppf atoms
  | And cns -> fprintf ppf "@[<0>";
    pr_sep_list " ∧" pr_cnstrnt ppf cns; fprintf ppf "@]"
  | Impl (prem,concl) -> fprintf ppf "@[<2>";
    pr_formula ppf prem; fprintf ppf "@ ⟹@ %a@]" pr_cnstrnt concl
  | Or (v, cns, phi) -> fprintf ppf "@[<0>[";
    pr_sep_list " ∨" (pr_disj_cnstrnt v) ppf cns;
    fprintf ppf "], Φ(%s)=@\n%a@]" (var_str v) pr_cnstrnt phi
  | All (vs, cn) ->
    fprintf ppf "@[<0>∀%a.@ %a@]"
      (pr_sep_list "," pr_tyvar) (VarSet.elements vs) pr_cnstrnt cn
  | Ex (vs, cn) ->
    fprintf ppf "@[<0>∃%a.@ %a@]"
      (pr_sep_list "," pr_tyvar) (VarSet.elements vs) pr_cnstrnt cn

and pr_disj_cnstrnt v ppf (vs, c, d, _) =
     fprintf ppf "@[<0>%a ∧@ (∀%a,%s.%a@ ⟹@ Φ)@]" pr_cnstrnt c
       pr_vars vs (var_str v) pr_formula d

let pr_brs_old ppf brs =
  pr_line_list "| " (fun ppf (prem,(sb, num, ord, so)) ->
    let concl = to_formula sb @ num @ ord @ so in
    fprintf ppf "@[<2>%a@ ⟹@ %a@]" pr_formula prem pr_formula concl) ppf brs

let pr_brs ppf brs =
  pr_line_list "| " (fun ppf (prem,concl) ->
    fprintf ppf "@[<2>%a@ ⟹@ %a@]" pr_formula prem pr_formula concl) ppf brs

let pr_rbrs ppf brs =
  pr_line_list "| " (fun ppf (prem,concl) ->
    fprintf ppf "@[<2>%a@ ⟹@ %a@]" pr_formula prem pr_formula concl) ppf brs

let pr_rbrs3 ppf brs =
  pr_line_list "| " (fun ppf (nonrecursive_branch, prem,concl) ->
    fprintf ppf "@[<2>nonrec=%b;@ %a@ ⟹@ %a@]"
      nonrecursive_branch pr_formula prem pr_formula concl) ppf brs

let pr_rbrs4 ppf brs =
  pr_line_list "| " (fun ppf (nonrecursive_branch, chiK_pos, prem,concl) ->
    fprintf ppf "@[<2>nonrec=%b; #chiK_pos=%d;@ %a@ ⟹@ %a@]"
      nonrecursive_branch (List.length chiK_pos) pr_formula prem pr_formula concl) ppf brs

let pr_rbrs5 ppf brs =
  (* TODO: print the chiK *)
  pr_line_list "| " (fun ppf (nonrecursive_branch, chi_pos, chiK_pos, prem, concl) ->
    fprintf ppf "@[<2>nonrec=%b;@ chiK_pos=%a;@ %a@ ⟹@ %a@]"
      nonrecursive_branch (pr_sep_list "," Format.pp_print_int)
      (List.map (fun (i,_,_,_) -> i) chiK_pos)
      pr_formula prem pr_formula concl) ppf brs


let separate_sep_subst ?(avoid=VarSet.empty) ?keep ?bvs
    ?(keep_uni=false) ~apply
    q {cnj_typ; cnj_num; cnj_ord; cnj_so} =
  let filter sb =
    if keep_uni && VarSet.is_empty avoid
    then sb
    else
      VarMap.filter
        (fun v _ -> not (VarSet.mem v avoid) &&
                    (keep_uni || not (q.uni_v v))) sb in
  let sb_ty = filter cnj_typ in
  let sb_num, _, cnj_num =
    NumS.separate_subst q ?keep ?bvs ~apply cnj_num in
  let sb_num = filter sb_num in
  let sb_ord, cnj_ord = OrderS.separate_subst q cnj_ord in
  let sb_ord = filter sb_ord in
  let more_sb = varmap_merge sb_num sb_ord in
  let sb = update_sb ~more_sb sb_ty in
  sb, {cnj_typ=VarMap.empty; cnj_num; cnj_ord;
       cnj_so=subst_formula more_sb cnj_so}

let separate_subst ?avoid ?keep ?bvs ?(keep_uni=false) ~apply q phi =
  let sb, {cnj_typ; cnj_num; cnj_ord; cnj_so} =
    separate_sep_subst ?avoid ?keep ?bvs ~keep_uni ~apply q
      (solve ~use_quants:false q phi) in
  assert (VarMap.is_empty cnj_typ);
  sb, NumS.formula_of_sort cnj_num @
        OrderS.formula_of_sort cnj_ord @ cnj_so

(** {2 Constraint inference} *)

let ex_intro_elim e =
  let rec aux = function
    | Var _ | Num _ | NumAdd _ | NumCoef _ | String _
    | Cons _ -> false
    | App (e1, _, _) -> aux e1
    | Lam _ -> false
    | ExLam _ -> true
    | Letrec (_, _, _, _, e2, _) -> aux e2
    | Letin (_, _, _, e2, _) -> true
    | AssertFalse _ -> true
    | RuntimeFailure _ -> true
    | AssertLeq (_, _, e, _)
    | AssertEqty (_, _, e, _) -> aux e in
  aux e

(* Global state for fresh variable guarantees: not re-entrant. *)
let fresh_chi_id = ref 0
let fresh_expr_var_id = ref 0

(* The package type and the opened value's type at each opening the search
   chose, keyed by the pattern of the [let ... in] (compared physically),
   as the opening decisions are. The parameters of the solved package type
   are exported as the checker's witnesses. *)
let package_openings : (pat * (int * typ * typ)) list ref = ref []

let pack_value k e =
  let lc = expr_loc e in
  Letin (None, PVar ("xcase", lc), e, Cons (Extype k, [Var ("xcase", lc)], lc), lc)

let normalize_with_target ?target e =
  (*[* Format.printf
    "normalize_expr: e=@\n%a@\n%!" pr_uexpr e; *]*)
  let new_ex_types = ref [] in
  let rec aux ?target k' e =
    match k', target, e with
    | Some k, _, e when not (ex_intro_elim e) ->
      pack_value k (aux None e)
    | _, _, ((Var _ | Num _ | String _) as x) -> x
    | _, _, Cons (k, es, lc) -> Cons (k, List.map (aux None) es, lc)
    | _, _, App (e1, e2, lc) ->
      let target = match target with
        | None -> None | Some (depth, id) -> Some (depth + 1, id) in
      App (aux ?target k' e1, aux None e2, lc)
    | _, _, NumAdd (e1, e2, lc) -> NumAdd (aux None e1, aux None e2, lc)
    | _, _, NumCoef (x, e, lc) -> NumCoef (x, aux None e, lc)
    | _, _, Lam ((), cls, lc) ->
      let target = match target with
        | Some (depth, id) when depth > 0 -> Some (depth - 1, id)
        | _ -> None in
      Lam ((), List.map (aux_cl ?target k') cls, lc)
    | None, Some (1, id), ExLam (_, cls, lc) ->
      (* Each branch must pack a witness of the written existential. *)
      Lam ((), List.map (aux_cl (Some id)) cls, lc)
    | None, _, ExLam (k, cls, lc) ->
      let chi_id = incr fresh_chi_id; !fresh_chi_id in
      let ety_cn = Extype k in
      let ex_sch =
        [delta; delta'],
        [PredVarB (chi_id, tdelta, tdelta', lc)],
        [tdelta], ety_cn, [delta'] in
      Hashtbl.add ex_type_chi k chi_id;
      Hashtbl.add sigma ety_cn ex_sch;
      (*[* Format.printf "normalize_expr: adding exty %d head pat=%a@\n%!"
        chi_id pr_pat (fst3 (List.hd cls)); *]*)
      new_ex_types := (k, lc) :: !new_ex_types;
      all_ex_types := (k, lc) :: !all_ex_types;
      ExLam (k, List.map (aux_cl (Some k)) cls, lc)
    | Some _, _, ExLam (_, cls, lc) ->
      Lam ((), List.map (aux_cl k') cls, lc)
    | _, _, Letrec (docu, ann, x, e1, e2, lc) ->
      Letrec (docu, ann, x, aux None e1, aux ?target k' e2, lc)
    | _, _, Letin (docu, p, e1, e2, lc) ->
      Letin (docu, p, aux None e1, aux ?target k' e2, lc)
    | _, _, (AssertFalse _ as e) -> e
    | _, _, RuntimeFailure (e, lc) -> RuntimeFailure (aux None e, lc)
    | _, _, AssertLeq (e1, e2, range, lc) ->
      AssertLeq (e1, e2, aux ?target k' range, lc)
    | _, _, AssertEqty (e1, e2, range, lc) ->
      AssertEqty (e1, e2, aux ?target k' range, lc)
  and aux_cl ?target k' (p, guards, e) =
    p, List.map (fun (e1,e2) -> aux None e1, aux None e2) guards,
    aux ?target k' e in
  let e = aux ?target None e in
  !new_ex_types, e

let normalize_expr e = normalize_with_target e

(* A consumed result is needed by a surrounding expression. Tail lets and
   assertions pass that demand through. A lambda starts a new result scope. *)
let rewrite_matches transform e tests =
  let rec visit consumed expr =
    let value e = visit true e and tail e = visit consumed e in
    let expr = match expr with
      | Letin (doc, p, (Lam _ as fn), b, loc) -> Letin (doc, p, visit false fn, tail b, loc)
      | Letin (doc, p, a, b, loc) -> Letin (doc, p, value a, tail b, loc)
      | Letrec (doc, (), x, a, b, loc) -> Letrec (doc, (), x, visit false a, tail b, loc)
      | Lam ((), arms, loc) -> Lam ((), List.map visit_arm arms, loc)
      | ExLam (k, arms, loc) -> ExLam (k, List.map visit_arm arms, loc)
      | App ((Lam _ as fn), arg, loc) -> App (visit false fn, value arg, loc)
      | App (a, b, loc) -> App (value a, value b, loc)
      | Cons (k, args, loc) -> Cons (k, List.map value args, loc)
      | NumAdd (a, b, loc) -> NumAdd (value a, value b, loc)
      | NumCoef (n, a, loc) -> NumCoef (n, value a, loc)
      | AssertLeq (a, b, body, loc) -> AssertLeq (value a, value b, tail body, loc)
      | AssertEqty (a, b, body, loc) -> AssertEqty (value a, value b, tail body, loc)
      | RuntimeFailure (msg, loc) -> RuntimeFailure (value msg, loc)
      | (Var _ | Num _ | String _ | AssertFalse _) as e -> e in
    transform consumed expr
  and visit_arm (p, gs, body) =
    p, List.map (fun (a, b) -> visit true a, visit true b) gs, visit false body in
  visit false e, List.map (visit false) tests

(* Move a generated package introduction into the selected match arm. The
   constructor is shared. Opening decisions are keyed by the fresh lets. *)
let branch_packages e tests =
  let changed = ref false in
  let rec pack k = function
    | App (Lam ((), arms, floc), arg, loc) ->
      changed := true;
      App (Lam ((), List.map (fun (p, gs, body) -> p, gs, pack k body) arms,
                floc), arg, loc)
    | Letin (doc, p, v, body, loc) -> Letin (doc, p, v, pack k body, loc)
    | Letrec (doc, (), x, v, body, loc) -> Letrec (doc, (), x, v, pack k body, loc)
    | AssertLeq (a, b, body, loc) -> AssertLeq (a, b, pack k body, loc)
    | AssertEqty (a, b, body, loc) -> AssertEqty (a, b, pack k body, loc)
    | (AssertFalse _ | RuntimeFailure _) as e -> e
    | value -> pack_value k value in
  let move _ = function
    | Letin (None, PVar ("xcase", _), (App (Lam _, _, _) as cases),
             Cons (Extype k, [Var ("xcase", _)], _), _) -> pack k cases
    | e -> e in
  let result = rewrite_matches move e tests in
  if !changed then Some result else None

let signature_target = function
  | None -> None
  | Some (_, _, ty) ->
    let rec result depth = function
      | Fun (_, t) -> result (depth + 1) t
      | TCons (Extype id, _) -> Some (depth, id)
      | _ -> None in
    result 0 ty

let phantom_enumeration = Hashtbl.create 5
(* Presence of a value [None] means that the datatype is excluded from
   being part of a phantom enumeration. *)
let phantom_enumeration_arg : (cns_name, cns_name list option array) Hashtbl.t
  = Hashtbl.create 15

exception Not_enum
(* The source guard is already a valid constructor presentation. A solved
   form can need a coefficient too large for one literal, even when the
   constructor will only be opened at zero. *)
let constructor_subst ~apply vs phi =
  try separate_subst ~bvs:(vars_of_list vs) ~apply empty_q phi
  with Failure msg when msg="int_of_big_int" -> VarMap.empty,phi

let extract_phantom_enumerations = function
  | TypConstr _ | PrimTyp _ | LetRecVal _ | LetVal _ -> ()
  | ValConstr (_, _, vs, phi, _, name, args, loc) ->
    let sb,_ = constructor_subst ~apply:false vs phi in
    let args =
      Array.map (fun v -> subst_typ sb (TVar v)) (Array.of_list args) in
    let enums =
      try Hashtbl.find phantom_enumeration_arg name
      with Not_found ->
        let enums = Array.make (Array.length args) (Some []) in
        Hashtbl.add phantom_enumeration_arg name enums;
        enums in
    Array.iteri
      (fun i ->
         function
         | None ->
           (match args.(i) with
            | TCons (c_name, []) ->
              (*[* Format.printf "not-enum: %a@\n" pr_cns c_name; *]*)
              (* Mark [c_name] as not an enum. *)
              (try
                 let bad_enum = Hashtbl.find phantom_enumeration c_name in
                 List.iter
                   (fun name -> Hashtbl.replace phantom_enumeration name [])
                   bad_enum;
                 Hashtbl.replace phantom_enumeration c_name []
               with Not_found -> Hashtbl.add phantom_enumeration c_name [])
            | _ -> ())
         | Some enum ->
           (match args.(i) with
            | TCons (c_name, []) ->
              (*[* Format.printf "is-enum: %a@\n" pr_cns c_name; *]*)
              (try
                 let old_enum =
                   try
                     let enum = Hashtbl.find phantom_enumeration c_name in
                     if enum = [] then (
                       (*[* Format.printf "but not enum %a@\n"
                         pr_cns c_name; *]*)
                       List.iter
                         (fun name ->
                            Hashtbl.replace phantom_enumeration name [])
                         enum;
                       enums.(i) <- None;
                       raise Not_enum)
                     else enum
                   with Not_found -> [] in
                 let new_enum =
                   list_remove c_name
                     (unique_sorted (List.sort compare (old_enum @ enum))) in
                 enums.(i) <- Some (c_name::new_enum);
                 if new_enum <> [] then
                   Hashtbl.replace phantom_enumeration c_name new_enum;
                 List.iter
                   (function
                     | d_name when d_name <> c_name ->
                       let d_enum =
                         try Hashtbl.find phantom_enumeration d_name
                         with Not_found -> [] in
                       Hashtbl.replace phantom_enumeration d_name
                         (list_remove d_name
                            (unique_sorted (List.sort compare 
                                              (c_name::new_enum @ d_enum))))
                     | _ -> ())
                   enum
               with Not_enum -> ())
            | t ->
              (* Mark position as not enumeration position. *)
              (*[* Format.printf "not-enum-2: %a; enum=%a@\n" pr_ty t
                (pr_sep_list "," pr_cns) enum; *]*)
              List.iter
                (fun name -> Hashtbl.replace phantom_enumeration name [])
                enum;
              enums.(i) <- None))
      enums

  | PrimVal (_, _, (_, _, ty), _, loc) ->
    match return_type ty with
    | TCons (c_name, []) ->
      (* Mark [c_name] as not an enum. *)
      (try
         let bad_enum = Hashtbl.find phantom_enumeration c_name in
         List.iter
           (fun name -> Hashtbl.replace phantom_enumeration name [])
           bad_enum;
         Hashtbl.replace phantom_enumeration c_name []
       with Not_found -> Hashtbl.add phantom_enumeration c_name [])
    | _ -> ()

let normalize_item = function
  | (TypConstr _ | PrimTyp _ | ValConstr _ | PrimVal _) as item ->
    extract_phantom_enumerations item;
    (*[* Format.printf "phantom %d enumerations after: %a@\n"
      (Hashtbl.length phantom_enumeration) pr_struct_item item;
    Hashtbl.iter
      (fun name enum -> Format.printf "phantom: name=%a enum=%a@\n"
        pr_cns name (pr_sep_list "," pr_cns) enum) phantom_enumeration; *]*)
    [], item
  | LetRecVal (docu, x, e, ty, tes, lc) ->
    let extys, e = normalize_with_target ?target:(signature_target ty) e in
    let extys, tes = fold_map
        (fun extys e ->
           let more_extys, e = normalize_expr e in
           more_extys @ extys, e)
        extys tes in
    extys, LetRecVal (docu, x, e, ty, tes, lc)
  | LetVal (docu, p, e, ty, lc) ->
    let target = match p with PVar _ -> signature_target ty | _ -> None in
    let extys, e = normalize_with_target ?target e in
    extys, LetVal (docu, p, e, ty, lc)

let normalize_program = List.map normalize_item

let rec flat_and = function
  | And cns -> concat_map flat_and cns
  | A cns -> List.map (fun cn -> A [cn]) cns
  | cn -> [cn]

let cn_and cn1 cn2 = And (flat_and cn1 @ flat_and cn2)


let freshen_cns_scheme (vs, phi, argtys, c_n, c_args) =
  let env = List.map (fun v->v, freshen_var v) vs in
  let env_sb = varmap_of_assoc env in
  let argtys = List.map (hvsubst_typ env_sb) argtys in
  let phi = hvsubst_formula env_sb phi in
  let vs = List.map snd env in
  let c_args = List.map (flip List.assoc env) c_args in
  vs, phi, argtys, c_n, c_args

let freshening vs =
  let env = List.map (fun v -> v, freshen_var v) vs in
  List.map snd env, varmap_of_assoc env

let freshen_val_scheme (vs, phi, res) =
  let vs, renaming = freshening vs in
  vs, hvsubst_formula renaming phi, hvsubst_typ renaming res

let constr_gen_pat p tau =
  let rec aux tau = function
    | Zero | One _ | PVar _ -> And []
    | PAnd (p1, p2, _) -> cn_and (aux tau p1) (aux tau p2)
    | PCons (CNam "Tuple", args, loc) ->
      let argvs = List.map (fun _ -> fresh_typ_var ()) args in
      let argtys = List.map (fun v -> TVar v) argvs in
      let cns = List.map2 aux argtys args in
      let tupt = TCons (tuple, argtys) in
      Ex (vars_of_list argvs, And (A [Eqty (tupt, tau, loc)]::cns))
    | PCons (k, args, loc) ->
      (*[* Format.printf "constructors: %!";
      Hashtbl.iter (fun k _ -> Format.printf "%s, " (cns_str k)) sigma;
      Format.printf "@\n%!";
      *]*)
      let scheme =
        try Hashtbl.find sigma k
        with Not_found -> raise
          (Report_toplevel ("Undefined constructor "^cns_str k, Some loc)) in
      let abvs, phi, argtys, c_n, c_args = freshen_cns_scheme scheme in
      if List.length args <> List.length argtys
      then raise
          (Report_toplevel
             (Format.sprintf
               "Pattern arity mismatch for %s (expected %d, found %d)"
                (cns_str k) (List.length argtys) (List.length args),
              Some loc));
      let avs = vars_of_list c_args in
      let res = TCons (c_n, List.map (fun v->TVar v) c_args) in
      let bvs = VarSet.diff (vars_of_list abvs) avs in
      let argphi =
        List.fold_left cn_and (And [])
          (List.map2 aux argtys args) in
      let cn =
        if phi=[] || argphi=And [] then argphi else Impl (phi, argphi) in
      let cn = if VarSet.is_empty bvs then cn else All (bvs, cn) in
      Ex (avs, And [A [Eqty (res, tau, loc)]; cn]) in
  aux tau p
  
type envfrag = VarSet.t * formula * (string * typ) list

let envfrag_x (vs1, phi1, env1) (vs2, phi2, env2) =
  VarSet.union vs1 vs2, phi1 @ phi2, env1 @ env2
let envfrag_empty = VarSet.empty, [], []
let typ_to_sch (x, ty) = x, ([], [], ty)

let rec envfrag_gen_pat count p t =
  let rec aux t = function
    | Zero | One _ -> envfrag_empty
    | PVar (x, _) -> VarSet.empty, [], [x, t]
    | PAnd (p1, p2, _) ->
      envfrag_x (aux t p1) (aux t p2)
    | PCons (CNam "Tuple", ps, loc) ->
      let argvs = List.map (fun _ -> fresh_typ_var ()) ps in
      let argtys = List.map (fun v -> TVar v) argvs in
      let res = TCons (tuple, argtys) in
      let ef0 = vars_of_list argvs, [Eqty (res, t, loc)], [] in
      (*[* Format.printf "envfrag_gen_pat: [%d]@ bs=%a@\n%!"
        count pr_vars (fst3 ef0); *]*)
      List.fold_left envfrag_x ef0 (List.map2 aux argtys ps)
    | PCons (k, ps, loc) ->
      let scheme =
        try Hashtbl.find sigma k
        with Not_found -> raise
          (Report_toplevel ("Undefined constructor "^cns_str k, Some loc)) in
      let vs, phi, args, c_n, c_args = freshen_cns_scheme scheme in
      if List.length args <> List.length ps
      then raise
          (Report_toplevel
             (Format.sprintf
               "Pattern arity mismatch for %s (expected %d, found %d)"
                (cns_str k) (List.length args) (List.length ps),
              Some loc));
      let res = TCons (c_n, List.map (fun v->TVar v) c_args) in
      let ef0 = vars_of_list vs, Eqty (res, t, loc)::phi, [] in
      (*[* Format.printf
        "envfrag_gen_pat: [%d]@ bs=%a@ phi=%a@ args=%a c_args=%a@\n%!"
        count pr_vars (fst3 ef0) pr_formula phi
        pr_ty (TCons (tuple, args)) pr_vars (vars_of_list c_args); *]*)
      List.fold_left envfrag_x ef0 (List.map2 aux args ps) in
  aux t p

let rec single_assert_false = function
    | AssertFalse _ -> true
    | Letin (_, _, AssertFalse _, _, _) -> true
    | Lam (_, [_, _, e], loc) -> single_assert_false e
    | _ -> false

let impl prem concl =
  if prem=[] || concl = A [] || concl = And []
  then concl else Impl (prem, concl)

let letin_count = ref 0

let uses_pos_assertions = ref false

(* Leading lambdas give a lower bound on the number of arguments needed
   before a package can be returned. An efunction contributes one arrow. *)
let rec lambda_depth = function
  | Lam (_, [_, [], body], _) -> 1 + lambda_depth body
  | Lam _ | ExLam _ -> 1
  | _ -> 0

(* Compare actual values from this pattern. An expression computed using
   native arithmetic, including a call to an inferred successor function,
   can overflow even when its inferred index is an affine term. *)
let guard_operand env = function
  | Var (x, _) -> (try Some (List.assoc x env) with Not_found -> None)
  | Num (n, _) -> Some (TCons (integertype, [num (NumDefs.Cst (n,1))]))
  | _ -> None

let guard_atom = function Eqty _ | Terms.A (Num_atom _) -> true | _ -> false

let rec refined_pattern = function
  | PCons (k, args, _) ->
    let constrains_index = match k with
      | Extype _ | CNam "Tuple" -> false
      | CNam _ ->
        (match Hashtbl.find_opt sigma k with
         | Some (_, phi, _, _, _) -> List.exists guard_atom phi
         | None -> false) in
    constrains_index || List.exists refined_pattern args
  | PAnd (a, b, _) -> refined_pattern a || refined_pattern b
  | Zero | One _ | PVar _ -> false

(* Give a consumed GADT match its own unary arrow predicate. The ordinary
   local-definition rule checks every admitted instance in the original
   lexical environment. The old use instantiates the inferred scheme. *)
let name_consumed_matches e tests =
  let used = ref Strings.empty and serial = ref 0 in
  let rec fresh () =
    incr serial;
    let name = "_match_result" ^ string_of_int !serial in
    if Strings.mem name !used then fresh () else name in
  let refined = function
    | Lam ((), arms, _) -> List.exists (fun (p, _, _) -> refined_pattern p) arms
    | _ -> false in
  let bind fn loc use =
    (* Descendants have already been visited, including references that will
       lie in the scope of the new binder. *)
    let x = fresh () in
    Letrec (None, (), x, fn, use (Var (x, expr_loc fn)), loc) in
  let name consumed = function
    | Var (x, _) as e -> used := Strings.add x !used; e
    | App (fn, arg, loc) when consumed && refined fn ->
      bind fn loc (fun f -> App (f, arg, loc))
    | Letin (doc, p, fn, body, loc) when refined fn ->
      (* Keep the original binding monomorphic even if its RHS can now be
         given a polymorphic contract. *)
      bind fn loc (fun f -> Letin (doc, p, f, body, loc))
    | fn when consumed && refined fn -> bind fn (expr_loc fn) (fun f -> f)
    | e -> e in
  let result = rewrite_matches name e tests in
  if !serial = 0 then None else Some result

(* A local recursive definition checks every member of its input predicate.
   Project its mandatory equations onto the arrow. A constructor-only premise
   may be used once the accumulated equations already entail it. The summary
   does not depend on any recursive predicate or guarded RHS. *)
let necessary_contract gamma anchor body =
  let captured = List.fold_left (fun free (_, (bound, phi, t)) ->
      let used = VarSet.union (fvs_typ t) (fvs_formula phi) in
      VarSet.union free (VarSet.diff used (vars_of_list bound))) VarSet.empty gamma in
  let rec collect (facts, pending as acc) = function
    | A atoms -> List.rev_append (List.filter guard_atom atoms) facts, pending
    | And parts -> List.fold_left collect acc parts
    | Ex (_, part) | Impl ([], part) -> collect acc part
    | Impl (prem, part) when List.for_all (function Eqty _ -> true | _ -> false) prem ->
      facts, (prem, part) :: pending
    | All _ | Or _ | Impl _ -> acc in
  let rec close (facts, pending) =
    let solved = unify ~use_quants:false empty_q facts in
    let apply = subst_typ solved.cnj_typ in
    let implied = function Eqty (a,b,_) -> apply a = apply b | _ -> false in
    let ready, rest = List.partition (fun (prem, _) -> List.for_all implied prem) pending in
    if ready <> [] then close (List.fold_left
        (fun acc (_, part) -> collect acc part) (facts, rest) ready) else
    let shared = VarMap.filter (fun v _ -> VarSet.mem v captured) solved.cnj_typ in
    let arrow = apply anchor and phi = to_formula shared @ NumS.formula_of_sort solved.cnj_num in
    let vs = VarSet.diff (VarSet.union (fvs_typ arrow) (fvs_formula phi)) captured in
    Some (VarSet.elements vs, phi, arrow) in
  try close (collect ([], []) body)
  with Contradiction _ -> None
     | Failure msg when msg = "int_of_big_int" -> None

type guard_observation =
  | Evaluated of cnstrnt
  | Entered_let of cnstrnt * typ * atom * (cns_name * formula) list

(* Keep necessary first-order observations. Existential names are fresh per
   occurrence. A plain let binds the RHS itself. A package supplies its local
   witness only after entry into that let's body. *)
let guard_context contracts observations =
  let boundaries = ref [] in
  let add_atom facts = function
    | PredVarU (i, t, loc) when Hashtbl.mem contracts i ->
      (match Lazy.force (Hashtbl.find contracts i) with
       | None -> facts
       | Some scheme ->
         let _, phi, arrow = freshen_val_scheme scheme in
         Eqty (t, arrow, loc) :: List.rev_append phi facts)
    | atom -> if guard_atom atom then atom :: facts else facts in
  let rec collect (facts, openings as acc) = function
    | A atoms -> List.fold_left add_atom facts atoms, openings
    | And parts -> List.fold_left collect acc parts
    | Ex (_, part) | Impl ([], part) -> collect acc part
    | Or (v, (_, A [NotEx (rhs, _)], [Eqty (TVar x, t, _) as link], _) :: _, sub)
      when x = v && t = rhs -> facts, (rhs, link, [], sub) :: openings
    | All _ | Or _ | Impl _ -> acc in
  let observe acc = function
    | Evaluated cn -> collect acc cn
    | Entered_let (cn, rhs, plain, packages) ->
      let facts, openings = collect acc cn in
      facts, (rhs, plain, packages, A []) :: openings in
  let rec close (facts, openings) =
    let solved = unify ~use_quants:false empty_q facts in
    let open_one ((added, waiting) as acc) ((rhs, plain, packages, sub) as opening) =
      match subst_typ solved.cnj_typ rhs with
      | TCons (CNam _, _) | Fun _ -> collect (plain :: added, waiting) sub
      | TCons ((Extype _ as tag), _) when List.mem_assoc tag packages ->
        let entered = List.assoc tag packages in
        List.iter (function
            | Terms.A (Num_atom (NumDefs.Leq (a, b, loc))) ->
              boundaries := NumDefs.Eq (a, b, loc) :: !boundaries
            | _ -> ()) entered;
        collect acc (A entered)
      | _ -> added, opening :: waiting in
    let added, waiting = List.fold_left open_one ([], []) openings in
    if added <> [] then close (List.rev_append added facts, waiting) else
    match NumS.satisfiable solved.cnj_num with
    | Left _ -> None
    | Right state -> Some (state, !boundaries) in
  try close (List.fold_left observe ([], []) observations)
  with Contradiction _ -> None
     | Failure msg when msg = "int_of_big_int" -> None

let excludes_comparisons state comparisons =
  try match NumS.satisfiable ~state comparisons with Left _ -> true | Right _ -> false
  with Failure msg when msg = "int_of_big_int" -> false

let integer_complement = function
  | Terms.A (Num_atom atom) -> NumDefs.int_complement atom
  | _ -> None

type band_endpoint = Literal of int | Bound_value of string * loc

type 'a guard_band = At_least of 'a | At_most of 'a | Between of 'a * 'a
type observed_bands = band_endpoint guard_band list ref

let map_band f = function
  | At_least x -> At_least (f x) | At_most x -> At_most (f x)
  | Between (a,b) -> Between (f a,f b)
type guard_bounds =
  | Observe_comparisons of bool ref
  | Prove_complements of bool ref * observed_bands
  | Probe_boundaries of observed_bands

(* A comparison forced on even one package boundary is a poor choice to
   falsify throughout an opening. Use the remaining position to propose a
   goal. Only the check on the full package can certify an erased arm. *)
let remaining_comparison mode context conditions =
  match conditions, context with
  | [_], _ -> Some 0
  | _, Some (state, boundaries) ->
    let candidates = mapi_some (fun i atom -> match integer_complement atom with
        | Some neg when not (excludes_comparisons state [neg]) -> Some (i, neg)
        | _ -> None) conditions in
    (match candidates, mode with
     | [(i, _)], _ -> Some i
     | _ :: _ :: _, Prove_complements (seen,_) ->
       if boundaries <> [] then seen := true;
       None
     | _ :: _ :: _, Probe_boundaries _ ->
       let probes = map_some (fun eq ->
           try match NumS.satisfiable ~state [eq] with
             | Left _ -> None | Right boundary -> Some boundary
           with Failure msg when msg = "int_of_big_int" -> None) boundaries in
       (match List.filter (fun (_, neg) ->
            not (List.exists (fun probe -> excludes_comparisons probe [neg]) probes)) candidates with
        | [(i, _)] -> Some i | _ -> None)
     | _ -> None)
  | _ -> None

type source_arm = (unit, unit) clause
type arm_check = Check_with_postconditions of int option | Keep_arm
type guard_erasure =
  | Keep_bodies
  | Collect_guards of (source_arm * (unit -> arm_check)) list ref * guard_bounds
  | Certified_guards of source_arm list * (source_arm * int) list

type numeric_band = NumDefs.term guard_band
(* A call policy types each recursive call at one instance of its scheme,
   whose key is fixed by the scheme's parameters and the call's arguments
   before the result is opened. Choosing the key after the opening needs a
   type of the form ∃l.∀k, which the system does not have (#38). *)
type call_policy = Restrict_calls of formula | Exclude_bands of numeric_band list
type admission = Admitted | Unavailable | Refuted

let unavailable_key_msg =
  "No admitted call key avoids every guarded band"

(* The bands an opening avoids, and the fresh instance it opens: a package
   type, its variables, and the premises tying it to the call's arguments. *)
type replay = Outside_bands of cns_name * numeric_band list * (typ * VarSet.t * formula)

(* At an integer opening, failure of lo <= r <= hi has unit slack on
   at least one side. Fresh names avoid negating an input coefficient. *)
let outside_bands loc value bands =
  let open NumDefs in
  let alias term =
    let x = fresh_var (term_sort term) in x, Lin (1,1,x), Eq (Lin (1,1,x),term,loc) in
  let x,r,link = alias value in
  let complement a b =
    match int_complement (Leq (a,b,loc)) with
    | Some atom -> atom
    | None -> raise (NoAnswer (Num_sort, "A guard band needs integer operands",None,loc)) in
  let side a b = match complement a b with
    | Leq (left,right,_) -> diff left right
    | _ -> assert false in
  let outside (vs,phi) = function
    | At_least lo -> vs,complement lo r::phi
    | At_most hi -> vs,complement r hi::phi
    | Between (lo,hi) ->
      let i,l,left = alias lo and j,h,right = alias hi in
      add_vars [i;j] vs, Subopti (side l r,side r h,loc)::left::right::phi in
  let vars,atoms = List.fold_left outside (VarSet.singleton x,[link]) bands in
  vars,NumS.formula_of_sort atoms

(* None denotes zero, Some i the numeric index at parameter position i.
   A bound enters a round only after every constructor justifies it from
   the preceding round's facts about immediate value fields. *)
let index_bound args loc (left,right) =
  let term = function
    | None -> NumDefs.Cst (0,1)
    | Some i -> NumS.num_of (List.nth args i) in
  NumDefs.Leq (term left,term right,loc)

let constructor_value_bounds prog =
  let families = map_some (function
      | _, TypConstr (_,(CNam _ as name),sorts,_) when List.exists is_numeric_sort sorts ->
        let rules = map_some (function
            | _, ValConstr (_,_,_,phi,fields,parent,params,loc) when parent=name ->
              Some ((sep_formulas phi).cnj_num, fields, List.map (fun v -> TVar v) params,loc)
            | _ -> None) prog in
        if rules=[] then None else
        let positions = None :: map_some (fun (i,s) ->
            if is_numeric_sort s then Some (Some i) else None) (List.mapi (fun i s -> i,s) sorts) in
        let pool = concat_map (fun i -> map_some (fun j ->
            if i=j then None else Some (i,j)) positions) positions in
        Some (name,sorts,rules,pool)
      | _ -> None) prog in
  let rec close previous =
    let child loc = function
      | TCons (name,args) when List.mem_assoc name previous ->
        List.map (index_bound args loc) (List.assoc name previous)
      | _ -> [] in
    let next = List.map (fun (name,_,rules,pool) ->
        let checks = List.map (fun (guard,fields,args,loc) ->
            let state = NumS.satisfiable (guard @ concat_map (child loc) fields) in
            fun bound -> match state with Left _ -> true | Right state ->
              NumS.implies_cnj state [index_bound args loc bound]) rules in
        let prior = List.assoc name previous in
        name, List.filter (fun bound -> List.mem bound prior ||
            List.for_all (fun check -> check bound) checks) pool)
        families in
    if next=previous then next else close next in
  let proved = close (List.map (fun (name,_,_,_) -> name,[]) families) in
  map_some (fun (name,sorts,_,_) -> match List.assoc name proved with
      | [] -> None | bounds -> Some (name,(sorts,bounds))) families

let value_patterns families relevant e arrow =
  let rec collect args e = match args,e with
    | TCons (name,params)::rest,Lam (_,arms,_) ->
      concat_map (fun (pat,_,body) ->
          let nested = collect rest body in
          match pat with
          | PVar (_,loc) when List.mem_assoc name families ->
            let sorts,bounds = List.assoc name families in
            if VarSet.is_empty (VarSet.inter relevant
                (NumDefs.fvs_formula (List.map (index_bound params loc) bounds)))
            then nested else (pat,(name,sorts,bounds))::nested
          | _ -> nested) arms
    | _::rest,Lam (_,arms,_) -> concat_map (fun (_,_,body) -> collect rest body) arms
    | _ -> [] in
  collect (arg_types arrow) e

let constr_gen_expr_with_arities ?paired ?paired_openings ?(value_patterns=[]) ~erase_bodies arities gamma e t =
  let contracts = Hashtbl.create 2 in
  let alias_arities = Hashtbl.create 2 in
  let rec known_arrows gamma = function
    | App (f, _, _) -> max 0 (known_arrows gamma f - 1)
    | Var (x, _) when List.mem_assoc x gamma ->
      let _, phi, typ = List.assoc x gamma in
      let depth = match typ with
        | TVar v when Hashtbl.mem alias_arities v -> Hashtbl.find alias_arities v
        | _ -> List.length (arg_types typ) in
      List.fold_left (fun n -> function
          | PredVarU (i, arg, _) when arg = typ && Hashtbl.mem arities i ->
            max n (Hashtbl.find arities i)
          | _ -> n) depth phi
    | e -> lambda_depth e in
  let elim_extype = ref [] and preserve = ref [] in
  let collecting = match erase_bodies with Collect_guards _ -> true | _ -> false in
  (* Only a saturated reference to this recursive binding gets a paired
     opening. A local binding with the same spelling has its own scheme. *)
  let rec paired_call gamma depth = function
    | App (fn,_,_) -> paired_call gamma (depth+1) fn
    | Var (name,_) ->
      (match paired with
       | Some (binding,(vs,phi,arrow),other) when depth = List.length (arg_types arrow) &&
           (try List.assoc name gamma == binding with Not_found -> false) ->
         let vs,renaming = freshening vs in
         Some (vs, hvsubst_formula renaming phi, hvsubst_typ renaming arrow,
               other renaming)
       | _ -> None)
    | _ -> None in
  let rec aux_in scope ?scrutinee ?operator ?call gamma t e : cnstrnt * iexpr =
    let aux = aux_in scope in
    (*[* Format.printf "constr_gen: t=%a e=@\n%a@\n%!"
      pr_ty t pr_uexpr e;
    *]*)
    match e with
    | Var (x, loc) when not (List.mem_assoc x gamma) ->
      raise (Report_toplevel ("Undefined variable "^x, Some loc))
    | Var (x, loc) as e ->
      let vs, phi, res = match operator with
        | None -> freshen_val_scheme (List.assoc x gamma)
        | Some (phi,res) -> [],phi,res in
      let phi = List.map (fun atom ->
          let origin = atom_loc atom in
          match call, atom with
          | Some call, (A _ | Eqty _) ->
            replace_loc_atom (at_guard_use call origin) atom
          | _ when origin.call_guards <> [] ->
            replace_loc_atom {origin with call_guards = []} atom
          | _ -> atom) phi in
      Ex (vars_of_list vs, cn_and (A [Eqty (res, t, loc)]) (A phi)),
      e
    | Num (i, loc) as e ->
      A [Eqty (TCons (integertype, [num (NumDefs.Cst (i,1))]), t, loc)],
      e
    | NumAdd (e1, e2, loc) ->
      let a1 = fresh_var Int_sort in
      let a2 = fresh_var Int_sort in
      let t1 = TCons (integertype, [TVar a1]) in
      let t2 = TCons (integertype, [TVar a2]) in
      (*[* Format.printf "constr_gen_expr: NumAdd=%a + %a@\n%!"
        pr_uexpr e1 pr_uexpr e2; *]*)
      let cn1, e1 = aux gamma t1 e1 in
      let cn2, e2 = aux gamma t2 e2 in
      let rt = TCons (integertype, [Alien (Num_term NumDefs.(
          Add [Lin (1,1,a1); Lin (1,1,a2)]))]) in
      Ex (vars_of_list [a1; a2],
          cn_and cn1 (cn_and cn2 (A [Eqty (t, rt, loc)]))),
      NumAdd (e1, e2, loc)
    | NumCoef (x, e, loc) ->
      let a1 = fresh_var Int_sort in
      let t1 = TCons (integertype, [TVar a1]) in
      (*[* Format.printf "constr_gen_expr: NumCoef=%d * %a@\n%!"
        x pr_uexpr e; *]*)
      let cn, e = aux gamma t1 e in
      let rt = TCons (integertype, [Alien (Num_term NumDefs.(
          Lin (x, 1, a1)))]) in
      Ex (VarSet.singleton a1,
          cn_and cn (A [Eqty (t, rt, loc)])),
      NumCoef (x, e, loc)
    | String (_, loc) as e ->
      A [Eqty (ty_string, t, loc)],
      e
    | Cons (CNam "Tuple", args, loc) ->
      let argvs =
        List.map (fun _ -> fresh_typ_var ()) args in
      let argtys = List.map (fun v -> TVar v) argvs in
      let cns, args = List.split
          (List.map2 (aux gamma) argtys args) in
      let tupt = TCons (tuple, argtys) in
      Ex (vars_of_list argvs, And (A [Eqty (t, tupt, loc)]::cns)),
      Cons (CNam "Tuple", args, loc)
    | Cons (k, args, loc) when not (Hashtbl.mem sigma k)->
      raise (Report_toplevel ("Undefined constructor "^cns_str k, Some loc))
    | Cons (k, args, loc) ->
      let vs, phi, argtys, c_n, c_args =
        freshen_cns_scheme (Hashtbl.find sigma k) in
      if List.length args <> List.length argtys
      then raise
          (Report_toplevel
             (Format.asprintf
                "Arity mismatch for %s (expected %d, found %d): (%a)"
                (cns_str k) (List.length argtys) (List.length args)
                (pr_sep_list " | " pr_uexpr) args,
              Some loc));
      let res = TCons (c_n, List.map (fun v->TVar v) c_args) in
      let cns, args = List.split
          (List.map2 (aux gamma) argtys args) in
      let cn = List.fold_left
          cn_and (A (Eqty (res, t, loc)::phi)) cns in
      (*[* Format.printf "constr_gen_expr: Cons=%a@\nphi=%a@\ncn=%a@\n%!"
        pr_uexpr e pr_formula phi pr_cnstrnt cn; *]*)
      Ex (vars_of_list vs, cn),
      Cons (k, args, loc)      
    | App (e1, e2, loc) (*[* as e *]*) ->
      let a = fresh_typ_var () in
      let ta = TVar a in
      (*[* Format.printf "constr_gen_expr: App=@\n%a@\n%!"
        pr_uexpr e; *]*)
      let (cn1, e1), (cn2, e2) = match e1 with
        | Lam _ when collecting ->
          (* A literal lambda enters its body after the argument returns.
             Generate the function first to retain the normal variable order. *)
          let argument = ref (And []) in
          let fn = aux_in scope ~scrutinee:(ta, lazy !argument)
              gamma (Fun (ta, t)) e1 in
          let value = aux gamma ta e2 in
          argument := fst value;
          fn, value
        | _ ->
          (* The head's precondition can depend on any curried argument. *)
          let call = match call with Some outer -> outer | None -> loc in
          let fn = aux_in scope ?operator ~call gamma (Fun (ta, t)) e1 in
          fn, aux gamma ta e2 in
      Ex (VarSet.singleton a,
          cn_and cn1 (cn_and cn2 (A [NotEx (ta, loc)]))),
      App (e1, e2, loc)
    | Lam ((), cls, loc) ->
      let a1 = fresh_typ_var () in
      let t1 = TVar a1 in
      let a2 = fresh_typ_var () in
      let t2 = TVar a2 in
      let scope = match scrutinee with
        | None -> scope
        | Some (actual, facts) -> lazy (Evaluated (And [A [Eqty (t1, actual, loc)]; Lazy.force facts])) :: scope in
      let _, checked = fold_map (fun shadowed cl ->
          let checked = aux_cl_in scope ~shadowed 0 gamma t1 t2 cl in
          shadowed || catches_all cl, checked) false cls in
      let cns, cls = List.split checked in
      let cn = List.fold_left cn_and
          (A [Eqty (Fun (t1, t2), t, loc)]) cns in
      if match cls with [_] -> !annotating_letin | _ -> !annotating_fun
      then preserve := a1::a2:: !preserve;
      Ex (vars_of_list [a1; a2], cn),
      Lam ([a1, a2], cls, loc)
    | AssertFalse loc as e -> A [CFalse loc], e
    | RuntimeFailure (e, loc) ->
      let cn, e = aux gamma ty_string e in
      cn, RuntimeFailure (e, loc)
    | Letin (_, _, AssertFalse _, _, loc) ->
      A [CFalse loc], AssertFalse loc
    | Letin (_, _, (RuntimeFailure _ as e1), _, _) ->
      aux gamma t e1
    | AssertLeq (e1, e2, e3, loc) ->
      uses_pos_assertions := true;
      let a1 = fresh_var Int_sort in
      let t1 = TVar a1 in
      let a2 = fresh_var Int_sort in
      let t2 = TVar a2 in
      let nt1 = TCons (integertype, [t1]) in
      let nt2 = TCons (integertype, [t2]) in
      let cn1, e1 = aux gamma nt1 e1 in
      let cn2, e2 = aux gamma nt2 e2 in
      let cn3, e3 = aux gamma t e3 in
      let cn =
        cn_and (A [Terms.A NumDefs.(Num_atom (
            Leq (Lin (1,1,a1), Lin (1,1,a2), loc)))])
          (cn_and cn1 (cn_and cn2 cn3)) in
      Ex (vars_of_list [a1; a2], cn),
      AssertLeq (e1, e2, e3, loc)
    | AssertEqty (e1, e2, e3, loc) ->
      uses_pos_assertions := true;
      let a1 = fresh_typ_var () in
      let t1 = TVar a1 in
      let a2 = fresh_typ_var () in
      let t2 = TVar a2 in
      let cn1, e1 = aux gamma t1 e1 in
      let cn2, e2 = aux gamma t2 e2 in
      let cn3, e3 = aux gamma t e3 in
      (*[* Format.printf
        "constr_gen-AssertEqty:@ %a == %a@\n%!" pr_ty t1 pr_ty t2; *]*)
      let cn =
        cn_and (A [Eqty (t1, t2, loc)])
          (cn_and cn1 (cn_and cn2 cn3)) in
      Ex (vars_of_list [a1; a2], cn),
      AssertEqty (e1, e2, e3, loc)
    | Letrec (docu, (), x, e1, e2, loc) ->
      let a = fresh_typ_var () in
      let b = fresh_typ_var () in
      let chi_id = incr fresh_chi_id; !fresh_chi_id in
      let tb = TVar b in
      let chi_b = PredVarU (chi_id, tb, expr_loc e1) in
      let chi_a = PredVarU (chi_id, TVar a, expr_loc e1) in
      Hashtbl.replace arities chi_id (lambda_depth e1);
      let gamma = (x, ([b], [chi_b], tb))::gamma in
      let cn1, e1 = aux gamma tb e1 in
      if collecting then Hashtbl.add contracts chi_id (lazy (necessary_contract gamma tb cn1));
      let cn2, e2 = aux_in scope ?call gamma t e2 in
      let def_cn = 
        All (vars_of_list [b],
             Impl ([chi_b], cn1)) in
      cn_and def_cn (cn_and (Ex (vars_of_list [a], A [chi_a])) cn2),
      Letrec (docu, [chi_id], x, e1, e2, loc)
    | Letin (docu, (PVar (name, _) as p), rhs, body, loc)
      when !all_ex_types <> [] && known_arrows gamma rhs > 0 ->
      let a = fresh_typ_var () in
      let ta = TVar a in
      Hashtbl.add alias_arities a (known_arrows gamma rhs);
      (* A variable pattern binds this ordinary value at the same monotype.
         Keep the binding in scope for every use of the alias. *)
      let value_cn, rhs = aux gamma ta rhs in
      let body_scope = if collecting then lazy (Evaluated value_cn) :: scope else scope in
      let body_cn, body = aux_in body_scope ?call ((name, ([], [], ta)) :: gamma) t body in
      elim_extype := (p, None) :: !elim_extype;
      Ex (VarSet.singleton a, cn_and value_cn body_cn),
      Letin (docu, p, rhs, body, loc)
    | Letin (docu, p, e1, e2, loc) (* as e *) ->
      let count = incr letin_count; !letin_count in
      (*[* Format.printf "constr_gen-Letin: [%d] starting...@\n%!" count; *]*)
      let a0 = fresh_typ_var () in
      let ta0 = TVar a0 in
      let extra_vars, other, (cn1,e1) = match paired with
        | None -> [],None,aux gamma ta0 e1
        | Some _ ->
          (match paired_call gamma 0 e1 with
           | None -> [],None,aux gamma ta0 e1
           | Some (vs,phi,arrow,other) ->
             vs,Some other,aux_in scope ~operator:(phi,arrow) gamma ta0 e1) in
      (*[* Format.printf
        "constr_gen-Letin: [%d] generated ta0=%a@ cn1=%a@\ne1=%a@\n%!"
        count pr_ty ta0 pr_cnstrnt cn1 pr_iexpr e1; *]*)
      let b0 = fresh_typ_var () in
      let tb0 = TVar b0 in
      let open_package tag package lc =
        let vs,phi,env = envfrag_gen_pat count (PCons (tag,[PVar ("x",lc)],lc)) package in
        match env with [_,value] -> vs,phi,value | _ -> assert false in
      (* A single target can also guide abduction from the initial opening.
         In a family, later admissions can require an earlier postcondition.
         The exported predicate must certify the whole family before use. *)
      let packages = ref [] in
      let plain = Eqty (tb0, ta0, loc) in
      let body_scope = if collecting then
          lazy (Entered_let (cn1, ta0, plain, !packages)) :: scope else scope in
      let cn2, (p, _, e2) = aux_cl_in body_scope ?call count gamma tb0 t (p, [], e2) in
      (*[* Format.printf
        "constr_gen-Letin: [%d] generated tb0=%a@ cn2=%a@\np2=%a@ e2=%a@\n%!"
        count pr_ty tb0 pr_cnstrnt cn2 pr_pat p pr_iexpr e2; *]*)
      (* Aiming at: Or of var_name *
          (VarSet.t * cnstrnt * formula * (unit -> unit)) list * cnstrnt *)
      let disjs = List.map
          (fun (i, loc) ->
             let k = Extype i in
             let bs,d_prem,value = open_package k ta0 loc in
             (* A paired opening uses a fresh instance. Its parameters
                need a certificate that applies to the call and the
                continuation together. *)
             let trigger () =
               elim_extype := (p, Some i) :: !elim_extype;
               match other, paired_openings with
               | None, _ -> package_openings := (p, (i, ta0, value)) :: !package_openings
               | Some (Outside_bands (tag,_,_)), Some sites when tag = k ->
                 sites := (p,i) :: !sites
               | _ -> () in
             let pcn = constr_gen_pat (PCons (k, [p], loc)) ta0 in
             let entered = Eqty (tb0,value,loc) :: d_prem in
             let bs,entered = match other with
               | Some (Outside_bands (tag,bands,(package,fresh,premises))) when tag=k ->
                 (* Every fact about the result must come from the one
                    typing whose key excludes the bands. The admission
                    proves such a key exists; this opening holds for every
                    admitted instance, so it holds at that key, and the
                    call's own instance stays unconstrained by it. *)
                 let witnesses,post,value = open_package k package loc in
                 (match value with
                  | TCons (n,[r]) when n=integertype ->
                    let vars,phi = outside_bands loc (NumS.num_of r) bands in
                    VarSet.union bs (VarSet.union fresh (VarSet.union witnesses vars)),
                    Eqty (tb0,value,loc) :: premises @ post @ phi
                  | _ -> bs,entered)
               | _ -> bs,entered in
             if collecting then packages := (k, entered) :: !packages;
             bs, pcn, entered, trigger)
          !all_ex_types in
      let altcn = A [NotEx (ta0, loc)] in
      let alttr () = elim_extype := (p, None) :: !elim_extype in
      let disjs =
        (VarSet.empty, altcn, [plain], alttr)::disjs in
      (* FIXME: explain in the doc. Change [iexpr] from [int expr]
         to [int list expr]. Exactly one [chi_id] in the list will be
         present in the solution. *)
      (*[* Format.printf
        "constr_gen-Letin: [%d] t=%a@\ndisjs=@ %a@\n%!%!"
        count pr_ty t (pr_sep_list " ∨" (pr_disj_cnstrnt b0)) disjs;
      *]*)
      Ex (vars_of_list (a0::extra_vars), cn_and cn1 (Or (b0, disjs, cn2))),
      Letin (docu, p, e1, e2, loc)
    | ExLam (ety_id, cls, loc) ->
      let a0 = fresh_typ_var () in
      let t0 = TVar a0 in
      let chi_id =
        try Hashtbl.find ex_type_chi ety_id
        with Not_found -> assert false in
      let cn, e = aux gamma t (Lam ((), cls, loc)) in
      let a1 = fresh_typ_var () in
      let t1 = TVar a1 in
      let cn_ex =
        Ex (vars_of_list [a1],
            (A [RetType (t, t0, loc);
                Eqty (t0, TCons (Extype ety_id, [t1]), loc);
                PredVarU (chi_id, t1, loc)])) in
      Ex (vars_of_list [a0], cn_and cn_ex cn),
      e

  and aux_cl_in scope ?(shadowed=false) ?call count gamma t1 t2 ((p, guards, e) as arm) =
    let is_neg = single_assert_false e in
    let t3 = if is_neg then TVar (fresh_typ_var ()) else t1 in
    let guarded_neg = is_neg && guards <> [] in
    let scrutinee = if guarded_neg then t1 else t3 in
    let returns_function = match e with Lam _ -> not shadowed | _ -> false in
    let pcns = constr_gen_pat p (if returns_function then t1 else scrutinee) in
    let bs, prem, env = envfrag_gen_pat count p scrutinee in
    let pcns,bs,prem = match (try Some (List.assq p value_patterns) with Not_found -> None) with
      | None -> pcns,bs,prem
      | Some (name,sorts,bounds) ->
        (* Enforce the datatype head in the ordinary pattern constraint.
           Its indices in the implication are universally quantified exactly
           as for a constructor pattern. The source binds the original value. *)
        let instance () =
          let vs = List.map fresh_var sorts in
          let args = List.map (fun v -> TVar v) vs in
          vars_of_list vs, args, Eqty (TCons (name,args),scrutinee,pat_loc p) in
        let shape,_,required = instance () and vars,args,matched = instance () in
        let facts = NumS.formula_of_sort (List.map (index_bound args (pat_loc p)) bounds) in
        cn_and pcns (Ex (shape,A [required])), VarSet.union bs vars, matched :: facts @ prem in
    (*[* Format.printf "constr_gen-aux_cl: [%d] t1=%a@ t2=%a@ t3=%a@ bs=%a@ prem=%a@\n%!"
      count pr_ty t1 pr_ty t2 pr_ty t3 pr_vars bs pr_formula prem; *]*)
    let gamma' = List.map typ_to_sch env @ gamma in
    let returned = ref (And [], []) in
    let pattern_scope = if collecting then lazy (Evaluated (A prem)) :: scope else scope in
    let body_scope = if not collecting || guards = [] then pattern_scope else
        lazy (let evaluation, tests = !returned in Evaluated (And [evaluation; A tests])) :: pattern_scope in
    (* An arm of real code is never erased: it must type-check (#6, #12).
       A path ending in [assert false] keeps its negative obligation, and
       a guarded one can use comparison goals to discharge it. *)
    let asserted_guard = match e with
      | AssertFalse _ -> guards <> []
      | _ -> false in
    let concl, e = aux_in body_scope ?call gamma' t2 e in
    let neg_prem =
      if is_neg && not guarded_neg
      then [Eqty (t1, t3, dummy_loc)]
      else [] in
    let (g_as, g_concl, g_cond), checked_guards = fold_map
        (fun (g_as, g_concl, g_cond) (e1,e2) ->
           let a1 = fresh_var Int_sort and a2 = fresh_var Int_sort in
           let cn1,e1 = aux_in pattern_scope gamma' (TCons (integertype, [TVar a1])) e1
           and cn2,e2 = aux_in pattern_scope gamma' (TCons (integertype, [TVar a2])) e2 in
           (add_vars [a1; a2] g_as,
            cn_and (cn_and cn1 cn2) g_concl,
            Terms.A (Num_atom (NumDefs.Leq
                                 (NumDefs.Lin (1,1,a1),
                                  NumDefs.Lin (1,1,a2),
                                  dummy_loc))) :: g_cond),
           (e1,e2))
        (VarSet.empty, And [], []) guards in
    returned := g_concl, g_cond;
    (match erase_bodies with
     | Collect_guards (pending, bounds) when asserted_guard ->
       let check () =
         let observations = Evaluated g_concl :: List.map Lazy.force pattern_scope in
         let context = lazy (guard_context contracts observations) in
         if List.exists (function Entered_let (_, _, _, _ :: _) -> true | _ -> false) observations
         then (match bounds with
           | Observe_comparisons seen | Prove_complements (seen,_) ->
             (* Leave source assertions in the ordinary searches. A later
                replay may use a check-only negative at their original site. *)
             seen := true; Keep_arm
           | Probe_boundaries _ ->
             Check_with_postconditions (remaining_comparison bounds (Lazy.force context) g_cond))
         else Keep_arm in
       pending := (arm, check) :: !pending
     | _ -> ());
    let checked = impl (neg_prem @ g_cond) concl in
    let checked = match erase_bodies with
      | Certified_guards (_, bounds) when List.mem_assq arm bounds ->
        (* Make the failed comparison a conclusion at this opening. All uses
           share its call instance. The original negative remains checked. *)
        (match integer_complement (List.nth g_cond (List.assq arm bounds)) with
         | Some neg -> cn_and (A [Terms.A (Num_atom neg)]) checked
         | None -> checked)
      | _ -> checked in
    let cn = impl prem (cn_and g_concl checked) in
    let cn = if VarSet.is_empty g_as then cn else Ex (g_as, cn) in
    let cn = if VarSet.is_empty bs then cn else All (bs, cn) in
    (*[* Format.printf "constr_gen-aux_cl: [%d]@\ncn=%a@\n%!"
      count pr_cnstrnt cn; *]*)
    let exvs = 
      if is_neg then fvs_typ t3 else VarSet.empty in
    let cn = cn_and pcns cn in
    (if VarSet.is_empty exvs then cn else Ex (exvs, cn)),
    (p, checked_guards, e) in

  let cn = aux_in [] gamma t e in
  cn, elim_extype, !preserve

(* Once a package introduction disappears, regenerate the item's let
   choices so that none can open a package declared only in erased code. *)
let rec with_live_packages mode generate =
  let saved = match mode with Collect_guards (pending, _) -> !pending | _ -> [] in
  let before = !all_ex_types in
  let result = generate () in
  if before == !all_ex_types then result else (
    (match mode with Collect_guards (pending, _) -> pending := saved | _ -> ());
    with_live_packages mode generate)

let live_packages packages = List.filter (fun (i, _) -> List.mem_assoc i !all_ex_types) packages

let gen_expr ~erase_bodies gamma e t =
  with_live_packages erase_bodies (fun () ->
      constr_gen_expr_with_arities ~erase_bodies (Hashtbl.create 2) gamma e t)

let constr_gen_expr gamma e t = gen_expr ~erase_bodies:Keep_bodies gamma e t

let constr_gen_tests ~erase_bodies ~arities gamma tests =
  let elim_cells = ref [] in
  let cns, tests, preserve = split3
      (List.map
         (fun e ->
            let (cn, e), elim_ex, preserve = constr_gen_expr_with_arities ~erase_bodies arities gamma e
                (TCons (booltype, [])) in
            elim_cells := elim_ex :: !elim_cells;
            cn, e, preserve)
         tests) in
  List.fold_left cn_and (And []) cns,
  tests, !elim_cells, List.concat preserve

(* A failed guard can suggest a forbidden interval for an opened result.
   The source operands only guide search. Every exclusion is checked again
   with the original operands and the complete package. *)
let guard_band = function
  | PVar (r,_), guards, _ ->
    let endpoint = function
      | Num (n,_) -> Literal n | Var (x,lc) when x<>r -> Bound_value (x,lc)
      | _ -> raise Not_found in
    let bound = function
      | Var (x,_),u when x=r -> At_most (endpoint u)
      | l,Var (x,_) when x=r -> At_least (endpoint l)
      | _ -> raise Not_found in
    (try match List.map bound guards with
       | [b] -> Some b
       | [At_least l;At_most u] | [At_most u;At_least l] ->
         (match l,u with Literal a,Literal b when a>b -> None | _ -> Some (Between (l,u)))
       | _ -> None
     with Not_found -> None)
  | _ -> None

(* Resolve a guard operand at its lexical occurrence. A numeric argument
   and a local alias of it carry the same observation. An unrelated binder
   hides the outer value, even when the source uses the same spelling. *)
let observed_bands arrow body bands =
  let bindings = Hashtbl.create 8 in
  let rec bind env p ty = match p with
    | PVar (x,_) ->
      let env = List.remove_assoc x env in
      (match ty with None -> env | Some t -> (x,t)::env)
    | PAnd (a,b,_) -> bind (bind env a ty) b ty
    | PCons (tag,ps,_) ->
      (match ty with
       | Some (TCons (n,ts)) when n=tuple && tag=tuple && List.length ps=List.length ts ->
         List.fold_left2 (fun env p t -> bind env p (Some t)) env ps ts
       | _ -> List.fold_left (fun env p -> bind env p None) env ps)
    | One _ | Zero -> env in
  let rec visit env args expr =
    let child = visit env [] in
    match expr with
    | Var (x,lc) -> (match guard_operand env expr with
        | Some (TCons (n,[t])) when n=integertype -> Hashtbl.replace bindings (x,lc) (NumS.num_of t)
        | _ -> ())
    | Lam (_,arms,_) | ExLam (_,arms,_) ->
      let input,tail = match args with a::rest -> a,rest | [] -> None,[] in
      List.iter (fun (p,guards,rhs) ->
          let env = bind env p input in
          List.iter (fun (a,b) -> visit env [] a; visit env [] b) guards;
          visit env tail rhs) arms
    | Letin (_,p,a,b,_) -> child a; visit (bind env p (guard_operand env a)) args b
    | Letrec (_,_,x,a,b,_) -> let env = List.remove_assoc x env in visit env [] a; visit env args b
    | App ((Lam _ as fn),a,_) -> visit env (guard_operand env a :: args) fn; child a
    | App (a,b,_) | NumAdd (a,b,_) -> child a; child b
    | NumCoef (_,a,_) | RuntimeFailure (a,_) -> child a
    | Cons (_,xs,_) -> List.iter child xs
    | AssertLeq (a,b,c,_) | AssertEqty (a,b,c,_) -> child a; child b; visit env args c
    | Num _ | String _ | AssertFalse _ -> () in
  if List.exists (function Between (Literal _,Literal _) | At_least (Literal _) | At_most (Literal _) -> false | _ -> true) bands then
    visit [] (List.map (fun t -> Some t) (arg_types arrow)) body;
  let resolve = function Literal n -> NumDefs.Cst (n,1)
    | Bound_value (x,lc) -> Hashtbl.find bindings (x,lc) in
  map_some (fun band -> try Some (map_band resolve band) with Not_found -> None) bands

let interval_call_key samples signature arrow body bands loc =
  let gate strategy generate () = if Strategy.on strategy then generate () else [] in
  let variable = function
    | TVar v | Alien (Num_term (NumDefs.Lin (1,1,v))) when is_numeric_sort (var_sort v) -> Some v
    | _ -> None in
  let numeric phi = (unify ~use_quants:false empty_q phi).cnj_num in
  match List.rev (collect_argtys arrow) with
  | TCons ((Extype _ as tag), actuals) :: args when bands <> [] ->
    let scheme = Hashtbl.find sigma tag in
    let indices = concat_map (function
        | TCons (name,args) -> map_some (fun arg -> match variable arg with
              | Some index -> Some (name,index) | None -> None) args
        | _ -> []) args in
    let inputs = vars_of_list (List.map snd indices) in
    let literals = map_some (function Between (Literal l,Literal u) -> Some (l,u) | _ -> None) bands in
    let before = match actuals, scheme with
      | [actual], (_,post,[TCons (n,[out])],_,[formal]) when n = integertype && literals <> [] ->
        (match variable actual, variable out with
         | Some key, Some result ->
           let package = formal,result,numeric post and pre = numeric signature in
           let sampled () = concat_map (fun (name,index) ->
               if index = key then [] else
               let states = unique_sorted (assoc_all name samples) in
               NumS.fit_interval_calls ~index ~key ~samples:states ~bands:literals ~package pre loc) indices in
           let symbolic () = NumS.symbolic_interval_calls ~inputs:(VarSet.remove key inputs)
               ~key ~bands:literals ~package pre loc in
           [gate Strategy.sampled_calls sampled; gate Strategy.symbolic_calls symbolic]
         | _ -> [])
      | _ -> [] in
    let observed = lazy (observed_bands arrow body bands) in
    let fixed = vars_of_map fvs_typ args in
    let keys = List.filter (fun k -> not (VarSet.mem k fixed))
        (unique_sorted (map_some variable actuals)) in
    let package = lazy (
      let _,post,returns,_,formals = freshen_cns_scheme scheme in
      match returns with
      | [TCons (n,[out])] when n=integertype && List.length formals=List.length actuals &&
          List.for_all (fun t -> is_numeric_sort (typ_sort t)) actuals ->
        (match variable out with
         | None -> None
         | Some result when not (List.mem result formals) ->
           let sb = varmap_of_assoc (List.map2 (fun v t -> v,(NumS.num_of t,loc)) formals actuals) in
           Some (result,NumS.subst_num_formula sb (numeric post))
         | Some _ -> None)
      | _ -> None) in
    let guarded band_sets () = match Lazy.force package with
      | None -> []
      | Some (result,post) ->
        let checks = map_some (function Between (lo,hi) -> Some (lo,hi) | _ -> None) (Lazy.force observed) in
        concat_map (fun key -> concat_map (fun bands ->
            NumS.guarded_interval_call ~inputs ~key ~result ~bands ~checks
              ~post (numeric signature) loc) (band_sets checks)) keys in
    let singles = function _::_::_ as bs -> List.map (fun b -> [b]) bs | _ -> [] in
    let conditional = lazy (NumS.has_conditional_key_bound ~keys (numeric signature)) in
    let on_guard early () = match scheme with
      | _,_,[TCons (n,[_])],_,_ when n=integertype &&
          List.for_all (fun t -> is_numeric_sort (typ_sort t)) actuals ->
        if early <> Lazy.force conditional then [] else
        (match unique_sorted (Lazy.force observed) with
         | [] -> [] | bs -> List.map (fun bands -> Exclude_bands bands) (bs :: singles bs))
      | _ -> [] in
    gate Strategy.exclude_bands (on_guard true) ::
    List.map (fun generate () -> List.map (fun phi -> Restrict_calls (NumS.formula_of_sort phi)) (generate ()))
      (before @ List.map (gate Strategy.guarded_calls) [guarded singles; guarded (fun bs -> [bs])]) @
    [gate Strategy.exclude_bands (on_guard false)]
  | _ -> []

let hidden_extremum_msg =
  "A min/max requirement constrains an index beyond its precondition or branch premise"

let gen_letrec ?paired_openings ?call_signature ~assume_precondition ~separate_precondition ~value_patterns ~call_constraints ~erase_bodies ~nonrecursive_branch gamma x e sig_cn tb tests =
  (* χ is a predicate on one type variable. A written scheme constrains
     the instances χ can admit, and each recursive use instantiates both. *)
  let anchor = match tb, sig_cn with
    | TVar _, [] -> tb
    | _ -> TVar (fresh_typ_var ()) in
  let signature_shape =
    if anchor = tb then [] else [Eqty (anchor, tb, expr_loc e)] in
  let a = fresh_typ_var () in
  let chi_id = incr fresh_chi_id; !fresh_chi_id in
  let chi_b = PredVarU (chi_id, anchor, expr_loc e) in
  let chi_a = PredVarU (chi_id, TVar a, expr_loc e) in
  let bvs = VarSet.union (fvs_typ tb) (fvs_formula sig_cn) in
  let anchor_vars = fvs_typ anchor in
  let call_signature = Option.value call_signature ~default:sig_cn in
  let def_typ =
    let vs = VarSet.union (fvs_typ tb) (fvs_formula call_signature) in
    VarSet.elements (VarSet.union vs anchor_vars),
    chi_b :: (signature_shape @ call_signature), tb in
  let gamma =
    if nonrecursive_branch then gamma else (x, def_typ)::gamma in
  let arities = Hashtbl.create 2 in
  Hashtbl.add arities chi_id (lambda_depth e);
  (* Each recursive occurrence freshens this restriction along with its own
     instance of the written scheme. The declaration and the clients keep
     the full parameter range. *)
  let body_gamma,paired = match call_constraints with
    | Restrict_calls [] -> gamma,None
    | Restrict_calls extra ->
      let vs, phi, t = def_typ in
      let local = VarSet.diff (fvs_formula extra) (vars_of_list vs) in
      (x, (VarSet.elements local @ vs, extra @ phi, t)) :: gamma,None
    | Exclude_bands bands ->
      let tag = match return_type tb with TCons (tag,_) -> tag | _ -> assert false in
      let vs,_,_ = def_typ and lc = expr_loc e in
      (* A fresh copy of the whole scheme with the call's argument values:
         the same coordinates vary here as in the admission check. *)
      let other sb =
        let fresh,copy = freshening vs in
        let arrow = hvsubst_typ sb tb and opened = hvsubst_typ copy tb in
        let same = List.map2 (fun a b -> Eqty (a,b,lc)) (arg_types opened) (arg_types arrow) in
        let admitted = List.filter (function Terms.A (Num_atom _) -> true | _ -> false)
            (hvsubst_formula copy call_signature) in
        Outside_bands (tag,List.map (map_band (NumDefs.hvsubst_term sb)) bands,
                       (return_type opened,vars_of_list fresh,same @ admitted)) in
      gamma,Some (def_typ,def_typ,other) in
  let (expr_cn, e), elim_cell, preserve =
    constr_gen_expr_with_arities ?paired ?paired_openings ~value_patterns ~erase_bodies arities body_gamma e anchor in
  let def_cn =
    let definition = if assume_precondition && sig_cn <> [] then
        (* Type equalities determine the shape exported to OCaml. *)
        let type_eqs, precondition = List.partition (function
            | Eqty (t, _, _) -> typ_sort t = Type_sort
            | _ -> false) sig_cn in
        let body facts =
          Impl ([chi_b], cn_and (A (signature_shape @ facts)) (impl precondition expr_cn)) in
        (* The definition and the premise it assumes share a witness for the
           full guard, including indices projected away at recursive calls. *)
        let clauses = if nonrecursive_branch then body type_eqs
          else if separate_precondition then
            cn_and (Impl ([chi_b], A (signature_shape @ sig_cn))) (body type_eqs)
          else body sig_cn in
        Ex (bvs, clauses)
      else
        let body = if signature_shape = [] && sig_cn = [] then expr_cn
          else cn_and (Ex (bvs, A (signature_shape @ sig_cn))) expr_cn in
        Impl ([chi_b], body) in
    All (anchor_vars, definition) in
  let test_cn, tests, elim_cells, more_preserve =
    constr_gen_tests ~erase_bodies ~arities gamma tests in
  chi_id, def_typ,
  cn_and def_cn (cn_and (Ex (vars_of_list [a], A [chi_a])) test_cn),
  e, tests, elim_cell::elim_cells, more_preserve @ preserve

let constr_gen_letrec ?paired_openings ?call_signature ?(assume_precondition=true) ?(separate_precondition=false) ?(value_patterns=[]) ?(call_constraints=Restrict_calls []) ~erase_bodies ?(nonrecursive_branch=false) gamma x e sig_cn tb tests =
  with_live_packages erase_bodies (fun () -> gen_letrec ?paired_openings ?call_signature ~assume_precondition ~separate_precondition ~value_patterns ~call_constraints ~erase_bodies ~nonrecursive_branch gamma x e sig_cn tb tests)

let constr_gen_let ~erase_bodies gamma p e ta =
  let pcns = constr_gen_pat p ta in
  let bs, exphi, env = envfrag_gen_pat 0 p ta in
  let (cn, e), elim_cell, preserve = gen_expr ~erase_bodies gamma e ta in
  bs, exphi, env, cn_and pcns cn,
  (p, e), elim_cell, preserve

type solution =
  quant_ops * Terms.formula *
    (int * (Defs.var_name list * Terms.formula)) list

type solver = ?written:(int * typ * formula) ->
  uses_pos_assertions:bool -> new_ex_types:(int * loc) list ->
  preserve:VarSet.t -> cnstrnt -> solution

type program = ((int * Defs.loc) list * Terms.struct_item) list

(* Native overflow can invalidate the index of a value before it reaches a
   constructor, including through a call in a later item. *)
let can_erase_guarded_bodies prog =
  let rec exact = function
    | NumAdd _ | NumCoef _ -> false
    | Var _ | Num _ | String _ | AssertFalse _ -> true
    | App (a,b,_) | Letrec (_,_,_,a,b,_) | Letin (_,_,a,b,_) -> exact a && exact b
    | Cons (_,args,_) -> List.for_all exact args
    | Lam (_,arms,_) | ExLam (_,arms,_) -> List.for_all (fun (_,guards,body) ->
        exact body && List.for_all exact_guard guards) arms
    | RuntimeFailure (e,_) -> exact e
    | AssertLeq (a,b,e,_) | AssertEqty (a,b,e,_) -> exact a && exact b && exact e
  and exact_guard = function
    (* The parser marks the implicit else complement with a generated
       literal. OCaml emits that branch as an else without the addition. *)
    | NumAdd (rhs, Num (1,lc), _), lhs when lc = dummy_loc -> exact lhs && exact rhs
    | a,b -> exact a && exact b in
  List.for_all (function
    | _, LetRecVal (_,_,body,_,tests,_) -> exact body && List.for_all exact tests
    | _, LetVal (_,_,body,_,_) -> exact body
    | _ -> true) prog

let infer_prog_mockup (prog : program) =
  let erase_bodies = Keep_bodies in
  let gamma = ref [] in
  let cns = List.map (function
    | _, TypConstr _ -> [], VarSet.empty, And []
    | _, PrimTyp _ -> [], VarSet.empty, And []
    | _, ValConstr _ ->
      [], VarSet.empty, And []
    | _, PrimVal (docu, x, tsch, ext_def, loc) ->
      gamma := (x, tsch) :: !gamma;
      [], VarSet.empty, And []
    | new_ex_types,
      (LetRecVal (docu, x, e, defsig, tests, loc) as it) ->
      let bvs, sig_cn, t = match defsig with
        | None ->
          let b = fresh_typ_var () in
          let tb = TVar b in
          [b], [], tb
        | Some (vs, phi, t) -> vs, phi, t in
      let preserve = VarSet.union (fvs_typ t) (fvs_formula sig_cn) in
      let nonrecursive_branch = match it with LetVal _ -> true | _ -> false in
      let chi_id, typ_sch, cn, e, tests, elim_cells, more_preserve =
        constr_gen_letrec ~erase_bodies ~nonrecursive_branch !gamma x e sig_cn t tests in
      gamma := (x, typ_sch) :: !gamma;
      new_ex_types, add_vars more_preserve preserve, cn
    | new_ex_types,
      (LetVal (docu, PVar (x, _), e, defsig, loc) as it) ->
      let bvs, sig_cn, t = match defsig with
        | None ->
          let b = fresh_typ_var () in
          let tb = TVar b in
          [b], [], tb
        | Some (vs, phi, t) -> vs, phi, t in
      let preserve = VarSet.union (fvs_typ t) (fvs_formula sig_cn) in
      let nonrecursive_branch = match it with LetVal _ -> true | _ -> false in
      let chi_id, typ_sch, cn, e, tests, elim_cells, more_preserve =
        constr_gen_letrec ~erase_bodies ~nonrecursive_branch !gamma x e sig_cn t [] in
      gamma := (x, typ_sch) :: !gamma;
      (*[* Format.printf "LetRecVal: mock x=%s@\ncn=%a@\n%!" x
        pr_cnstrnt cn; *]*)
      new_ex_types, add_vars more_preserve preserve, cn
    | new_ex_types, LetVal (docu, p, e, defsig, loc) ->
      let avs, sig_vs, sig_cn, t = match defsig with
        | None ->
          let a = fresh_typ_var () in
          let ta = TVar a in
          VarSet.singleton a, [], [], ta
        | Some (vs, phi, t) -> VarSet.empty, vs, phi, t in
      let bs, exphi, env, cn, cl, elim_cell, preserve =
        constr_gen_let ~erase_bodies !gamma p e t in
      let preserve = add_vars preserve
        (VarSet.union (fvs_typ t)
           (VarSet.union (fvs_formula sig_cn) (fvs_formula exphi))) in
      let cn = impl sig_cn cn in
      let cn =
        if sig_vs <> [] then All (vars_of_list sig_vs, cn) else cn in
      (*[* Format.printf "LetVal: mock p=%a@\ninit_cn=%a@\n%!" pr_pat p
        pr_cnstrnt cn; *]*)
      (* WARNING: dropping constraints on introduced variables *)
      (* FIXME: Why is everything a postcondition? *)
      let typ_sch_ex =
        if VarSet.is_empty bs && exphi = []
        then fun (x, res) -> x, ([], [], res)
        else fun (x, res) ->
          let vs = VarSet.union (fvs_formula exphi) (fvs_typ res) in
          let resvs = VarSet.elements (VarSet.diff vs bs) in
          let targs = List.map (fun v -> TVar v) resvs in
          let ety_id = incr extype_id; !extype_id in
          let ety_cn = Extype ety_id in
          let ety = TCons (ety_cn, targs) in
          let ex_sch = VarSet.elements vs, exphi, [res], ety_cn, resvs in
          Hashtbl.add sigma ety_cn ex_sch;
          all_ex_types := (ety_id, loc) :: !all_ex_types;
          (*[* Format.printf
            "infer_mockup-LetVal-ex_types: id=%d@ exphi=%a@ ty=%a@\n%!"
            ety_id pr_formula exphi pr_ty res;
          *]*)
          x, ([], [], ety) in
      gamma := map_append typ_sch_ex env !gamma;
      new_ex_types, preserve, cn
  ) prog in
  List.fold_right
    (fun (extys, pres, cn) (extys_acc, pres_acc, cn_acc) ->
      live_packages extys @ extys_acc, VarSet.union pres pres_acc, cn_and cn cn_acc)
    cns ([], VarSet.empty, And [])

(* An answer that leaves [delta] unsolved means the definition can have any
   result type, as [let v = any True] does for [any : ∀a. Bool → a]. The
   result is then a fresh variable, named apart from [used], and returned
   as the second component so that the caller can quantify it. *)
let result_type used sb =
  match VarMap.find_opt delta sb with
  | Some (res, _) -> res, []
  | None -> let a = next_var used Type_sort in TVar a, [a]

(* Per-opening scope recorded while annotating an expression: the naming
   substitutions, the annotation names currently in the checker's [st.ren]
   (split between bound scheme variables and free local-scheme variables),
   and the enclosing [Letin] patterns whose bodies contain this opening. *)
type witness_scope = {
  nice_sb : hvsubst;
  elim_sb : subst;
  bound_names : VarSet.t;
  free_names : VarSet.t;
  ren_names : VarSet.t;
  enclosing : pat list;
}

let annotate_expr_with_scopes q res_sb chi_sb nice_sb top_names (e : iexpr)
  : texpr * (pat * witness_scope) list =
  let scopes = ref [] in
  let typ_sch ren_names nice_sb ns =
    (* A local [let rec] whose branches were all dead or pruned never entered
       the solver's predicate map; its unconstrained answer is vacuous. *)
    let ans =
      match List.find_opt (fun (k,_) -> List.mem k ns) chi_sb with
      | Some (_, ans) -> ans
      | None -> [], [] in
    (*[* Format.printf
      "annotate_expr-typ_sch: ans=@ %a@\n%!" pr_ans ans; *]*)
    let nice_sb, (vs_nice, phi) = nice_ans ~fvs:ren_names ~sb:nice_sb ans in
    (*[* Format.printf
      "annotate_expr-typ_sch: phi=@ %a@\n%!" pr_formula phi; *]*)
    let sb, phi =
      separate_subst ~bvs:(vars_of_list vs_nice) ~apply:true q phi in
    (*[* Format.printf
      "annotate_expr-typ_sch: sb=@ %a@\n%!" pr_subst sb; *]*)
    (* A fresh result variable is quantified here, and must not shadow a
       name of the enclosing definition, which [nice_sb] and [ren_names]
       give out. *)
    let res, fresh =
      result_type
        (add_vars (vs_nice @ varmap_codom nice_sb)
           (VarSet.union ren_names (fvs_formula phi))) sb in
    let vs = VarSet.inter
        (VarSet.union (fvs_formula phi) (fvs_typ res))
        (vars_of_list (fresh @ vs_nice)) in
    vs_nice, sb, vs, nice_sb, (VarSet.elements vs, phi, res) in
  let rec aux ws : iexpr -> (VarSet.t * texpr) = function
    | (Var _ | Num _ | String _) as e -> VarSet.empty, e
    | Cons (n, args, lc) ->
      let evs, args = List.split (List.map (aux ws) args) in
      List.fold_left VarSet.union VarSet.empty evs,
      Cons (n, args, lc)
    | NumAdd (e1, e2, lc) ->
      let evs1, e1 = aux ws e1
      and evs2, e2 = aux ws e2 in
      VarSet.union evs1 evs2,
      NumAdd (e1, e2, lc)
    | NumCoef (x, e, lc) ->
      let evs, e = aux ws e in
      evs, NumCoef (x, e, lc)
    | App (e1, e2, lc) ->
      let evs1, e1 = aux ws e1
      and evs2, e2 = aux ws e2 in
      VarSet.union evs1 evs2,
      App (e1, e2, lc)
    | Lam (ann, cls, lc) ->
      let evs, cls = List.split (List.map (aux_cl ws) cls) in
      let evs = List.fold_left VarSet.union VarSet.empty evs in
      let ann =
        if match cls with
          | [p,_,e] -> !annotating_letin && not (single_assert_false e)
          | _ -> !annotating_fun
        then
          let a1, a2 = match ann with
            | [pair] -> pair
            | _ -> List.find
                (fun (a, b) -> VarMap.mem a res_sb && VarMap.mem b res_sb) ann in
          (* An unconstrained representative (e.g. the argument of a packed
             identity function) is absent from the solved substitution. *)
          let ann_type a = hvsubst_typ ws.nice_sb (subst_typ res_sb (TVar a)) in
          Some (ann_type a1, ann_type a2)
        else None in
      evs, Lam (ann, cls, lc)
    | ExLam (k, cls, lc) ->
      let evs, cls = List.split (List.map (aux_cl ws) cls) in
      List.fold_left VarSet.union VarSet.empty evs,
      ExLam (k, cls, lc)
    | Letrec (docu, ns, x, e1, e2, lc) ->
      let vs_nice, local_sb, vs, nice_sb, ((_, phi, res) as tysch) =
        typ_sch ws.ren_names ws.nice_sb ns in
      (* Mirror [Checker.gen] for a local [let rec]: free variables not
         already in scope enter [st.ren] for both [e1] and [e2], while the
         generalized variables [vs] enter [st.ren] only for [e1]. *)
      let free = VarSet.diff (VarSet.union (fvs_formula phi) (fvs_typ res)) vs in
      let outer = VarSet.filter (fun v -> not (VarSet.mem v ws.ren_names)) free in
      let eliminated =
        VarMap.filter (fun v _ ->
            v <> delta && List.mem v vs_nice && not (VarSet.mem v vs))
          local_sb
        |> VarMap.map (fun (t, lc) -> subst_typ ws.elim_sb t, lc) in
      let elim_sb_e1 =
        VarMap.union (fun _ a _ -> Some a) eliminated
          (VarMap.filter (fun v _ -> not (VarSet.mem v vs)) ws.elim_sb) in
      let ren_e2 = VarSet.union ws.ren_names outer in
      let ws_e1 = {
        ws with
        nice_sb;
        elim_sb = elim_sb_e1;
        bound_names = VarSet.union ws.bound_names vs;
        free_names = VarSet.diff (VarSet.union ws.free_names outer) vs;
        ren_names = VarSet.union ren_e2 vs;
      } in
      let ws_e2 = {
        ws with
        nice_sb;
        free_names = VarSet.union ws.free_names outer;
        ren_names = ren_e2;
      } in
      let evs1, e1 = aux ws_e1 e1
      and evs2, e2 = aux ws_e2 e2 in
      let evs = VarSet.union evs1 evs2 in
      VarSet.diff evs vs,
      Letrec (docu, (tysch, not (VarSet.is_empty evs)), x, e1, e2, lc)
    | Letin (docu, p, e1, e2, lc) ->
      scopes := (p, ws) :: !scopes;
      let evs1, e1 = aux ws e1
      and evs2, e2 = aux {ws with enclosing = p :: ws.enclosing} e2 in
      VarSet.union evs1 evs2,
      Letin (docu, p, e1, e2, lc)
    | AssertFalse lc -> VarSet.empty, AssertFalse lc
    | RuntimeFailure (e, lc) ->
      let evs, e = aux ws e in
      evs, RuntimeFailure (e, lc)
    | AssertLeq (e1, e2, e3, lc) ->
      let evs1, e1 = aux ws e1
      and evs2, e2 = aux ws e2
      and evs3, e3 = aux ws e3 in
      VarSet.union evs1 (VarSet.union evs2 evs3),
      AssertLeq (e1, e2, e3, lc)
    | AssertEqty (e1, e2, e3, lc) ->
      let evs1, e1 = aux ws e1
      and evs2, e2 = aux ws e2
      and evs3, e3 = aux ws e3 in
      VarSet.union evs1 (VarSet.union evs2 evs3),
      AssertEqty (e1, e2, e3, lc)
  and aux_cl ws (p, guards, e) =
    let evs, e = aux ws e in
    let evs, guards = fold_map
        (fun evs (e1,e2) ->
           let evs1, e1 = aux ws e1
           and evs2, e2 = aux ws e2 in
           VarSet.union evs (VarSet.union evs1 evs2),
           (e1, e2))
        evs guards in
    evs, (p, guards, e) in
  let ws0 = {
    nice_sb;
    elim_sb = VarMap.empty;
    bound_names = top_names;
    free_names = VarSet.empty;
    ren_names = top_names;
    enclosing = [];
  } in
  let _, e = aux ws0 e in
  e, !scopes

let annotate_expr q res_sb chi_sb nice_sb e : texpr =
  fst (annotate_expr_with_scopes q res_sb chi_sb nice_sb VarSet.empty e)

(* The path to [v] in [solved], restricted to steps that [Checker.var_at_path]
   can take through the opened pattern's type [opened]. *)
let rec path_to v opened solved =
  match opened, solved with
  | (TVar _ | Alien (Num_term (NumDefs.Lin (1, 1, _)))),
    (TVar w | Alien (Num_term (NumDefs.Lin (1, 1, w)))) when w = v -> Some []
  | TCons (c1, o_args), TCons (c2, s_args)
    when c1 = c2 && List.compare_lengths o_args s_args = 0 ->
    let rec find i = function
      | [], [] -> None
      | o :: os, s :: ss ->
        (match path_to v o s with
         | Some path -> Some (i :: path)
         | None -> find (i + 1) (os, ss))
      | _ -> None in
    find 0 (o_args, s_args)
  | Fun (oa, or_), Fun (sa, sr) ->
    (match path_to v oa sa with
     | Some path -> Some (0 :: path)
     | None -> Option.map (fun path -> 1 :: path) (path_to v or_ sr))
  | _ -> None

(* The parameters of each package the definition opens, as the search
   solved them: over the enclosing definitions' indices and the indices of
   the packages opened before. A site with any other variable exports nothing. *)
let package_witnesses q res_sb scopes elim =
  preserving_fresh_ids @@ fun () ->
  (* The opened value's type is the package's predicate variable; its
     solution gives the type, over the copies of the solution's variables
     made for this opening. *)
  let opened_type i value =
    match value with
    | TVar b ->
      (match Hashtbl.find_opt sigma (Extype i) with
       | Some (_, _, [ty], _, _) ->
         let renaming = q.b_renaming b in
         if VarMap.is_empty renaming then None
         else Some (hvsubst_typ renaming ty)
       | _ -> None)
    | t -> Some t in
  let selected = List.filter_map (function
      | p, Some i ->
        (match List.assq_opt p scopes, List.assq_opt p !package_openings with
         | Some ws, Some (j, package, value) when i = j ->
           let opened = match opened_type i value with Some t -> t | None -> value in
           Some (p, i, subst_typ res_sb package, opened, subst_typ res_sb opened, ws)
         | _ -> None)
      | _ -> None) elim in
  List.filter_map (fun (p, i, package_sb, _, _, ws) ->
      let solve t = subst_typ ws.elim_sb (hvsubst_typ ws.nice_sb t) in
      match solve package_sb with
      | TCons (Extype k, ts) when k = i ->
        (try
           let refs = ref [] and ph = ref VarMap.empty in
           let placeholder v =
             if not (VarMap.mem v !ph) then (
               let w = freshen_var v in
               ph := VarMap.add v w !ph;
               let r =
                 if VarSet.mem v ws.bound_names then WScope v
                 else match List.find_map (fun (q, _, _, opened, value_sb, _) ->
                     match q with
                     | PVar (x, _) when List.memq q ws.enclosing ->
                       Option.map (fun path -> WOpened (q, x, path))
                         (path_to v opened (solve value_sb))
                     | _ -> None) selected with
                 | Some r -> r
                 | None when VarSet.mem v ws.free_names -> WScope v
                 | None -> raise Not_found in
               refs := (w, r) :: !refs) in
           List.iter (fun t -> VarSet.iter placeholder (fvs_typ t)) ts;
           Some (p, (WParams (List.map (hvsubst_typ !ph) ts), !refs))
         with Not_found -> None)
      | _ -> None) selected
    
let prepare_scheme phi res =
  let rvs = fvs_typ res in
  let phi = List.filter
      (fun a -> not (VarSet.is_empty (VarSet.inter rvs (fvs_atom a))))
      phi in
  let vs = fvs_formula phi in
  VarSet.union vs rvs, phi

let recursive_answer ?(written=[]) ?(drop_implied_written=false) bvs loc chi_id (q,residual,predicates) =
  let answer = List.assoc chi_id predicates in
  let nice_sb,(vs,phi) = nice_ans answer in
  let bound = vars_of_list (vs @ bvs) in
  let sb_res, residual = separate_subst ~bvs:bound ~apply:true q residual in
  let written = subst_formula sb_res written in
  let shape, _ = result_type bound sb_res in
  let interface = VarSet.union (fvs_typ shape) (fvs_formula written) in
  (* An affine equation that could not substitute for an integer index
     still constrains the published interface when both sides are in it. *)
  let integer_equations = List.filter (function
      | (Terms.A (Num_atom (NumDefs.Eq (NumDefs.Lin (1, 1, v), t, _))) as atom) ->
        var_sort v = Int_sort && NumDefs.term_sort t = Num_sort &&
        VarSet.mem v (fvs_typ shape) && VarSet.subset (fvs_atom atom) interface
      | _ -> false) residual in
  let written = written @ formula_diff integer_equations written in
  (* The body used these atoms as premises. Solve them with the inferred
     constraints so the published type and its callers enforce both.
     Reserve only names that survive the residual substitution. *)
  let nice_sb,(vs,phi) =
    if written = [] then nice_sb,(vs,phi)
    else nice_ans ~fvs:(fvs_formula written) answer in
  let bound = vars_of_list (vs @ bvs) in
  let written = hvsubst_formula nice_sb written in
  let extra = formula_diff written phi in
  let numeric = map_some (function Terms.A (Num_atom a) -> Some a | _ -> None) in
  let extra =
    if not drop_implied_written || extra = [] then extra else
    (* Recursive inference already constrains the predicate by the written
       domain. Keep any bounds the answer did not retain. *)
    try
      let max_rows = 4096 in
      let state = NumS.satisfiable_exn ~max_rows (numeric phi) in
      List.filter (function
          | Terms.A (Num_atom a) -> not (NumS.implies_cnj ~max_rows state [a])
          | _ -> true) extra
    with Contradiction _ | NumS.Projection_limit -> extra
       | Failure msg when msg = "int_of_big_int" -> extra in
  let phi = phi @ extra in
  let more_sb,phi = separate_subst ~bvs:bound ~apply:true q phi in
  let phi =
    if written = [] then phi else (
      (* A satisfiable inferred guard can become empty when restricted
         by the written guard. Check their conjunction, including extrema. *)
      ignore (NumS.satisfiable_exn (numeric phi));
      List.filter (function
          | CFalse loc -> raise (Contradiction (Type_sort, "The written precondition is false", None, loc))
          | Terms.A (Num_atom a) -> not (VarSet.is_empty (NumDefs.fvs_atom a))
          | _ -> true) phi) in
  let sb = update_sb ~more_sb sb_res in
  let res, _ = result_type (add_vars vs (fvs_formula phi)) sb in
  let free = VarSet.elements (VarSet.union (fvs_formula phi) (fvs_typ res)) in
  let escaping,gvs = List.partition (fun v -> not (List.mem v vs) && q.uni_v v) free in
  if escaping <> [] then raise (Report_toplevel
      ("Escaping local variables "^String.concat ", " (List.map var_str escaping),Some loc));
  nice_sb,sb_res,sb,(gvs,phi,res)

let numeric_admission phi = List.map (function
    | Terms.A (Num_atom a) -> a
    | Eqty (a,b,lc) when is_numeric_sort (typ_sort a) && is_numeric_sort (typ_sort b) ->
      NumDefs.Eq (NumS.num_of a,NumS.num_of b,lc)
    | _ -> raise Not_found) phi

(* A direct recursive constructor allocates one node. Each recursive field
   opens that same node at its own indices. Hidden witnesses or other fields
   require a separate construction. *)
let direct_cycle self = function
  | Cons (tag,(_::_ as args),loc) when Hashtbl.mem sigma tag && List.for_all (function
        Var (x,_) -> x=self | _ -> false) args ->
    let _,phi,fields,name,params = freshen_cns_scheme (Hashtbl.find sigma tag) in
    let interface = vars_of_list params in
    if VarSet.cardinal interface<>List.length params || List.length fields<>List.length args ||
       not (List.for_all (fun v -> is_numeric_sort (var_sort v)) params) then None else
    (try
       let guard = numeric_admission phi in
       let fields = List.map (function
           | TCons (child,ts) when child=name && List.length ts=List.length params &&
               List.for_all (fun t -> is_numeric_sort (typ_sort t) && VarSet.subset (fvs_typ t) interface) ts ->
             List.map NumS.num_of ts
           | _ -> raise Not_found) fields in
       if VarSet.subset (NumDefs.fvs_formula guard) interface
       then Some (name,params,guard,fields) else None
     with Not_found -> None)
  | _ -> None

let written_cycle name params guard fields scheme loc =
  let _,phi,result = freshen_val_scheme scheme in
  match result with
  | TCons (head,args) when head=name && List.length args=List.length params ->
    (try
       let variables = List.map (function
           | TVar v | Alien (Num_term (NumDefs.Lin (1,1,v))) when is_numeric_sort (var_sort v) -> v
           | _ -> raise Not_found) args in
       if VarSet.cardinal (vars_of_list variables)<>List.length params then false else
       let rename = varmap_of_assoc (List.combine variables params) in
       NumS.replay_cycle ~params ~guard ~fields (numeric_admission (hvsubst_formula rename phi)) loc
     with Not_found -> false)
  | _ -> false

(* Written result types at later aliases give demands on this binding. Track
   ordinary aliases as long as they still refer to it, including shadowing
   in a nonrecursive right-hand side. These are synthesis hints; the normal
   type checker still checks each use against the single published scheme. *)
let cycle_callers self name params remaining =
  let rec remove names = function
    | PVar (v,_) -> Strings.remove v names
    | PAnd (a,b,_) -> remove (remove names a) b
    | PCons (_,ps,_) -> List.fold_left remove names ps
    | Zero | One _ -> names in
  let demand lc scheme =
    let _,phi,result = freshen_val_scheme scheme in
    match result with
    | TCons (head,ts) when head=name && List.length ts=List.length params &&
        List.for_all (fun t -> is_numeric_sort (typ_sort t)) ts ->
      (try Some (List.map2 (fun v t ->
           NumDefs.Eq (NumDefs.Lin (1,1,v),NumS.num_of t,lc)) params ts @ numeric_admission phi)
       with Not_found -> None)
    | _ -> None in
  let rec scan names acc rest = if Strings.is_empty names then acc else match rest with
    | [] -> acc
    | (_,LetVal (_,PVar (v,_),Var (src,_),written,lc))::rest when Strings.mem src names ->
      let acc = match written with None -> acc | Some s ->
          (match demand lc s with None -> acc | Some d -> d::acc) in
      scan (Strings.add v names) acc rest
    | (_,LetVal (_,pat,_,_,_))::rest -> scan (remove names pat) acc rest
    | (_,LetRecVal (_,v,_,_,_,_) | _,PrimVal (_,v,_,_,_))::rest ->
      scan (Strings.remove v names) acc rest
    | _::rest -> scan names acc rest in
  scan (Strings.singleton self) [] remaining

(* A plain alias can reuse a checked lift verbatim. Eliminating its local
   witnesses again may expand a linear chain into exponentially many rows. *)
let has_folded_domain (_,phi,result) loc =
  let public = fvs_typ result in
  not (VarSet.subset (fvs_formula phi) public) &&
  (try NumS.is_folded_domain ~params:(VarSet.elements public) (numeric_admission phi) loc
   with Not_found -> false)

(* Pack tight-opening definitions into witness terms and resolved references. *)
let export_defs ~resolve ~skip ~name defs =
  let refs = ref [] in
  let refer t =
    VarSet.iter (fun v ->
        if not (List.mem_assoc v !refs) then
          refs := (v,resolve v) :: !refs) (NumDefs.fvs_term t) in
  let ws = List.filter_map (fun (v,d) ->
      if skip v then None else
        let wdef = match d with
          | NumS.Opening_eq t -> refer t; WEq (num t)
          | NumS.Opening_abs t -> refer t; WAbs t in
        Some {wvar = name v; wdef}) defs in
  if ws=[] then None else Some (ws,!refs)

(* The witnesses for the hidden indices of [scheme] at an instance whose
   result indices are [args], under [premise]: the constraint of the
   enclosing scheme, whose variables [outer] the witnesses may mention.
   They are the search's tight opening, exported only when it satisfies
   the instance on the whole premise. *)
let opening_witnesses ~premise ~outer (vs,phi,ty) args loc =
  preserving_fresh_ids @@ fun () ->
  match ty with
  | TCons (_,ts) when List.length ts=List.length args &&
      List.for_all (fun t -> is_numeric_sort (typ_sort t)) (ts @ args) ->
    (try
       let fvs,ren = freshening vs in
       let phi' = hvsubst_formula ren phi and ts' = List.map (hvsubst_typ ren) ts in
       let eqs = List.map2 (fun t a -> NumDefs.Eq (NumS.num_of t,NumS.num_of a,loc)) ts' args in
       let original = varmap_of_assoc (List.map2 (fun v w -> w,v) vs fvs) in
       match NumS.instance_opening ~premise:(numeric_admission premise)
               ~hidden:(vars_of_list fvs) (eqs @ numeric_admission phi') loc with
       | None -> None
       | Some defs ->
         let params = fvs_typs ts' and outer = vars_of_list outer in
         let resolve v =
           if VarMap.mem v original then WScheme (VarMap.find v original)
           else if VarSet.mem v outer then WScope v
           else raise Not_found in
         export_defs ~resolve ~skip:(fun v -> VarSet.mem v params)
           ~name:(fun v -> VarMap.find v original) defs
     with Not_found -> None)
  | _ -> None

(* Witnesses for a cyclic scheme's hidden indices expressed directly in the
   scheme's own parameters and earlier hidden indices, when the cycle
   certificate already builds the tight opening. *)
let fold_witnesses (vs,phi,ty) ~params ~guard ~fields loc =
  preserving_fresh_ids @@ fun () ->
  match ty with
  | TCons (_,ts) when List.length ts=List.length params ->
    (try
       let sparams = List.map (function
           | TVar v | Alien (Num_term (NumDefs.Lin (1,1,v))) when is_numeric_sort (var_sort v) -> v
           | _ -> raise Not_found) ts in
       if VarSet.cardinal (vars_of_list sparams)<>List.length params then None else
       let ren = varmap_of_assoc (List.combine params sparams) in
       let guard = numeric_admission (hvsubst_formula ren guard) in
       let fields = List.map (function
           | TCons (_,us) -> List.map (fun u -> NumS.num_of (hvsubst_typ ren u)) us
           | _ -> raise Not_found) fields in
       match NumS.cycle_fold_opening ~params:sparams ~guard ~fields
               (numeric_admission phi) loc with
       | None -> None
       | Some defs ->
         let param_set = fvs_typ ty and bound = vars_of_list vs in
         let resolve v = if VarSet.mem v bound then WScheme v else raise Not_found in
         export_defs ~resolve
           ~skip:(fun v -> VarSet.mem v param_set || not (VarSet.mem v bound))
           ~name:(fun v -> v) defs
     with Not_found -> None)
  | _ -> None

(* The identity witness of a scheme's hidden variables at a use whose
   enclosing definition has the same scheme. *)
let identity_witnesses (vs,_,ty) =
  preserving_fresh_ids @@ fun () ->
  let hidden = List.filter (fun v -> not (VarSet.mem v (fvs_typ ty))) vs in
  if hidden=[] then None else
  let placeholders,_ = freshening hidden in
  Some (List.map2 (fun v p -> {wvar = v; wdef = WEq (TVar p)}) hidden placeholders,
        List.map2 (fun v p -> p,WScope v) hidden placeholders)

let covers_numeric_alias actual written loc =
  let vs,phi,result = freshen_val_scheme actual in
  let _,premise,expected = freshen_val_scheme written in
  match result,expected with
  | TCons (name,ts),TCons (head,us) when head=name && List.length ts=List.length us &&
      List.for_all (fun t -> is_numeric_sort (typ_sort t)) (ts @ us) &&
      not (VarSet.subset (fvs_formula phi) (fvs_typ result)) ->
    (try
       let eqs = List.map2 (fun t u -> NumDefs.Eq (NumS.num_of t,NumS.num_of u,loc)) ts us in
       NumS.cycle_alias ~premise:(numeric_admission premise) ~hidden:(vars_of_list vs)
         (eqs @ numeric_admission phi) loc
     with Not_found -> false)
  | _ -> false

let covers_cycle_callers name params demands scheme loc =
  let vs,phi,result = freshen_val_scheme scheme in
  match result with
  | TCons (head,ts) when head=name && List.length ts=List.length params &&
      List.for_all (fun t -> is_numeric_sort (typ_sort t)) ts ->
    (try
       let eqs = List.map2 (fun v t ->
           NumDefs.Eq (NumDefs.Lin (1,1,v),NumS.num_of t,loc)) params ts in
       let opening = eqs @ numeric_admission phi and hidden = vars_of_list vs in
       List.for_all (fun premise -> NumS.cycle_alias ~premise ~hidden opening loc) demands
     with Not_found -> false)
  | _ -> false

(* The returned value must be instantiable at every index of the proposed
   cycle domain. A fresh copy of the inferred variables supplies its witnesses. *)
let covers_cycle (guard,ty) inferred loc =
  let vs,actual,result = freshen_val_scheme inferred in
  match ty,result with
  | TCons (name,params), TCons (other,terms) when name=other &&
      List.length params=List.length terms && List.for_all (fun t -> is_numeric_sort (typ_sort t)) terms ->
    (try
       let equalities = List.map2 (fun p t -> NumDefs.Eq (NumS.num_of p,NumS.num_of t,loc))
           params terms in
       NumS.common_result_possible ~keys:(fvs_typ ty) ~witnesses:(vars_of_list vs)
         ~admissions:[numeric_admission guard] ~post:(equalities @ numeric_admission actual) []
     with Not_found | Contradiction _ -> false
        | Failure msg when msg = "int_of_big_int" -> false)
  | _ -> false

(* Express the earlier type at the same public tuple before taking the union.
   Each opening has its own witnesses for the earlier quantified variables. *)
let join_cycle_scheme ~name ~params ~fields ~guard ~bounds ~future earlier loc =
  let vs,phi,result = freshen_val_scheme earlier in
  match result with
  | TCons (head,args) when head=name && List.length args=List.length params &&
      List.for_all (fun t -> is_numeric_sort (typ_sort t)) args ->
    (try
       let opened = List.map2 (fun p t ->
           NumDefs.Eq (NumDefs.Lin (1,1,p),NumS.num_of t,loc)) params args in
       match NumS.project_exists ~vars:(vars_of_list vs) (opened @ numeric_admission phi) with
       | [old] when NumS.implies_cnj (NumS.satisfiable_exn old) guard ->
         NumS.join_cycle_guards ~params ~fields ~old ~guard ~bounds ~future loc
       | _ -> None
     with Not_found | Contradiction _ -> None
        | Failure msg when msg = "int_of_big_int" -> None)
  | _ -> None

let index_variable = function
  | TVar v | Alien (Num_term (NumDefs.Lin (1, 1, v))) -> Some v
  | _ -> None

(* A first-order input with constructor heads and bare index variables
   determines a ground substitution for every hole it exposes. Align those
   holes bijectively before comparing the two complete public contracts. *)
let strictly_broader_guard (vs,old_guard,old_ty) (ws,new_guard,new_ty) =
  let rec align (forward,backward as maps) a b =
    match index_variable a, index_variable b, a, b with
    | Some v, Some w, _, _ when var_sort v = var_sort w ->
      if (VarMap.mem w forward && VarMap.find w forward <> v) ||
         (VarMap.mem v backward && VarMap.find v backward <> w) then raise Not_found;
      VarMap.add w v forward, VarMap.add v w backward
    | _,_,TCons (CNam c,args),TCons (CNam d,other)
      when c=d && List.length args=List.length other ->
      List.fold_left2 align maps args other
    | _,_,Alien (Num_term (NumDefs.Cst _)),_ when a=b -> maps
    | _ -> raise Not_found in
  try
    let a = arg_types old_ty and b = arg_types new_ty in
    if a=[] || List.length a<>List.length b then false else
    let forward,backward = List.fold_left2 align (VarMap.empty,VarMap.empty) a b in
    VarSet.equal (vars_of_list vs) (varmap_domain backward) &&
    VarSet.equal (vars_of_list ws) (varmap_domain forward) &&
    VarSet.subset (fvs_formula old_guard) (vars_of_list vs) &&
    VarSet.subset (fvs_formula new_guard) (vars_of_list ws) &&
    hvsubst_typ forward (return_type new_ty) = return_type old_ty &&
    let old = numeric_admission old_guard
    and fresh = numeric_admission (hvsubst_formula forward new_guard) in
    match NumS.satisfiable old, NumS.satisfiable fresh with
    | Right old_state, Right new_state ->
      NumS.implies_cnj old_state fresh && not (NumS.implies_cnj new_state old)
    | _ -> false
  with Not_found | Contradiction _ -> false

(* True when every instance admitted by the written scheme is already an
   instance of the inferred scheme, so a value-pattern retry cannot broaden
   the published guard. Handles numeric guards whose inferred variables are
   determined by the type (up to a cap on written extremum atoms) and
   single-cell linear projection for rational existential variables. Fails
   closed on non-numeric constraints, type mismatches, integer existential
   variables, extremum constraints mentioning existential variables, excess
   written extrema, or projection limits. *)
let covers_written_domain (_, written_guard, written_ty) inferred loc =
  preserving_fresh_ids @@ fun () ->
  let gvs, guard, ty = freshen_val_scheme inferred in
  let gvs_set = vars_of_list gvs in
  let rec match_typ (num_sb, typ_sb, eqs as acc) a b =
    match a, b with
    | Fun (a1, b1), Fun (a2, b2) ->
      match_typ (match_typ acc a1 a2) b1 b2
    | TCons (c1, args1), TCons (c2, args2)
      when c1 = c2 && List.length args1 = List.length args2 ->
      List.fold_left2 match_typ acc args1 args2
    | _ when is_numeric_sort (typ_sort a) && is_numeric_sort (typ_sort b) ->
      (match index_variable a with
       | Some v when VarSet.mem v gvs_set && not (VarMap.mem v num_sb) &&
                     subsort (typ_sort b) (var_sort v) ->
         VarMap.add v (NumS.num_of b) num_sb, typ_sb, eqs
       | _ ->
         num_sb, typ_sb, NumDefs.Eq (NumS.num_of a, NumS.num_of b, loc) :: eqs)
    | _ when typ_sort a = typ_sort b ->
      (match a with
       | TVar v when VarSet.mem v gvs_set ->
         (match VarMap.find_opt v typ_sb with
          | Some prev when prev = b -> acc
          | Some _ -> raise Not_found
          | None -> num_sb, VarMap.add v b typ_sb, eqs)
       | _ when a = b -> acc
       | _ -> raise Not_found)
    | _ -> raise Not_found in
  let is_extremum = function
    | NumDefs.Opti _ | NumDefs.Subopti _ -> true
    | NumDefs.Eq _ | NumDefs.Leq _ -> false in
  try
    let num_sb, _, eqs = match_typ (VarMap.empty, VarMap.empty, []) ty written_ty in
    let written_num = numeric_admission written_guard
    and guard_num = numeric_admission guard in
    let max_rows = 4096 and max_extrema = 6 in
    if List.length (List.filter is_extremum written_num) > max_extrema then false else
    let goal = List.map (NumDefs.nsubst_atom num_sb) (eqs @ guard_num) in
    let rem = VarSet.inter (NumDefs.fvs_formula goal)
        (VarSet.filter (fun v ->
             is_numeric_sort (var_sort v) && not (VarMap.mem v num_sb)) gvs_set) in
    let mentions_rem_extremum = List.exists (fun atom ->
        is_extremum atom &&
        not (VarSet.is_empty (VarSet.inter rem (NumDefs.fvs_atom atom)))) goal in
    if not (VarSet.is_empty rem) &&
       (VarSet.exists (fun v -> var_sort v = Int_sort) rem || mentions_rem_extremum) then
      false
    else
    match NumS.satisfiable ~max_rows written_num with
    | Left _ -> false
    | Right state ->
      if VarSet.is_empty rem then
        NumS.implies_cnj ~max_rows state goal
      else
        match NumS.project_exists ~max_rows ~vars:rem goal with
        | [projected] -> NumS.implies_cnj ~max_rows state projected
        | _ -> false
  with Not_found | Contradiction _ | NumS.Projection_limit -> false
     | Failure msg when msg = "int_of_big_int" -> false

(* A recursive occurrence instantiates the quantified variables of the written
   scheme. When their projection fits in a scheme predicate, give that domain
   directly to the abducer. Replay still checks the original signature. *)
let project_call_signature bound signature arrow =
  let vars = VarSet.diff (VarSet.inter (vars_of_list bound) (fvs_formula signature))
      (fvs_typ arrow) in
  if VarSet.is_empty vars then signature else
  try match NumS.project_exists ~vars (numeric_admission signature) with
    | [phi] -> NumS.formula_of_sort phi
    | _ -> signature
  with Not_found -> signature
     | Failure msg when msg = "int_of_big_int" -> signature

let rec has_num_sort = function
  | t when is_numeric_sort (typ_sort t) -> true
  | Fun (a, b) -> has_num_sort a || has_num_sort b
  | TCons (_, ts) -> List.exists has_num_sort ts
  | _ -> false

let unwind_app expr =
  let rec aux args = function
    | App (f, a, _) -> aux (a :: args) f
    | head -> head, args in
  aux [] expr

let unindexed_constructor tag =
  match Hashtbl.find_opt sigma tag with
  | Some (_, [], _, _, pvs) -> List.for_all (fun v -> not (is_numeric_sort (var_sort v))) pvs
  | _ -> false

let rec const_int = function
  | Num (c, _) -> Some c
  | NumCoef (k, e, _) -> Option.map (fun c -> k * c) (const_int e)
  | _ -> None

(* Expressions whose continuation constraint generation discards. *)
let rec diverges = function
  | AssertFalse _ | RuntimeFailure _ -> true
  | Letin (_, _, a, b, _) -> diverges a || diverges b
  | AssertLeq (_, _, b, _) | AssertEqty (_, _, b, _) -> diverges b
  | _ -> false

(* Structural recognisers for exact plain-order key refutations.
   Recognised forms (fail-closed — every other shape stays [Unavailable]):
   - Outer parameters through an unguarded first variable/wildcard arm or
     distinct unguarded constructors of an unindexed datatype; never skips
     guarded arms or indexed constructors.
   - One recursive call binding [let x = f args in ...] with every
     numeric-bearing argument kept unchanged, followed by aliases and
     leading guarded [assert false] arms before any live arm, stopping at
     non-returning initializers. Band endpoints are literals or unchanged
     outer Integer arguments. Concrete tests can pin the latter.
   - Unconditional non-recursive base arms packing a constant integer or a
     direct call to a known [gamma] function (not shadowed by any parameter
     or constructor-pattern binding) returning [Num] on outer parameters or
     constants.
   - Direct, unconditionally evaluated calls to [f] in [tests] with
     concrete integer, tuple, or nullary indexed-constructor arguments,
     stopping before continuations of [AssertFalse] / [RuntimeFailure]. *)
let iter_unconditional_arms written body visit =
  let arg_tys = arg_types written in
  let rec walk params outer_bound constructors tys expr = match tys, expr with
    | [], e -> visit (List.rev params) outer_bound constructors e
    | ty :: rest_tys, (Lam (_, arms, _) | ExLam (_, arms, _)) ->
      let rec try_arms seen_tags = function
        | [] -> ()
        | (p, [], rhs) :: rest_arms ->
          let pnames = pat_vars [] p in
          let outer_bound' = pnames @ outer_bound in
          let mask_params = List.map (fun (t, opt) ->
              match opt with
              | Some v when List.mem v pnames -> t, None
              | _ -> t, opt) params in
          (match p with
           | PVar (v, _) when seen_tags = [] ->
             walk ((ty, Some v) :: mask_params) outer_bound' constructors rest_tys rhs
           | One _ when seen_tags = [] ->
             walk ((ty, None) :: mask_params) outer_bound' constructors rest_tys rhs
           | PCons (tag, ps, _)
             when unindexed_constructor tag && not (List.mem tag seen_tags)
                  && List.for_all (function PVar _ | One _ -> true | _ -> false) ps ->
             let matched = List.length params,ty,tag in
             walk ((ty, None) :: mask_params) outer_bound' (matched :: constructors) rest_tys rhs;
             try_arms (tag :: seen_tags) rest_arms
           | _ -> ())
        | _ :: _ -> () in
      try_arms [] arms
    | _ -> () in
  walk [] [] [] arg_tys body

(* Conditional keys are proposed for a direct paired opening in an
   unconditional arm, with unchanged numeric arguments. The package has one
   numeric parameter and a numeric payload. The continuation matches that
   payload with leading guarded assertions and one live affine return. *)
let conditional_package_witness ~gamma ~name ~scheme ~body ~opened paired =
  if paired=[] then [] else
  preserving_fresh_ids @@ fun () ->
  let open NumDefs in
  let num_index = function
    | TCons (n,[t]) when n=integertype -> NumS.num_of t
    | _ -> raise Not_found in
  let bare = function
    | Lin (1,1,v) when is_numeric_sort (var_sort v) -> v
    | _ -> raise Not_found in
  let substitution loc pairs =
    varmap_of_assoc (List.map (fun (v,t) -> v,(t,loc)) pairs) in
  let substitute loc pairs = NumS.subst_num_formula (substitution loc pairs) in
  let vs,admission,arrow = scheme in
  let scope = vars_of_list vs and found = ref [] in
  iter_unconditional_arms arrow body (fun params bound _ -> function
      | Letin (_, (PVar (prior,_) as p), rhs, continuation, loc)
        when List.mem_assq p paired && not (List.mem name bound) ->
        (try
           let i = List.assq p paired in
           if List.assq p opened <> Some i then raise Not_found;
           let tag = Extype i in
           let key = match return_type arrow with
             | TCons (t,[k]) when t=tag -> bare (NumS.num_of k)
             | _ -> raise Not_found in
           let _,phi,fields,_,formals = freshen_cns_scheme (Hashtbl.find sigma tag) in
           let result,formal = match fields,formals with
             | [t],[v] -> bare (num_index t),v
             | _ -> raise Not_found in
           if formal=result then raise Not_found;
           let result_term = Lin (1,1,result) in
           let post = substitute loc [formal,Lin (1,1,key)] (numeric_admission phi) in
           if not (VarSet.subset (fvs_formula post) (vars_of_list [key;result])) then
             raise Not_found;
           let unchanged (ty,param) arg =
             not (VarSet.mem key (fvs_typ ty)) &&
             (not (has_num_sort ty) || match param,arg with
              | Some a, Var (b,_) -> a=b
              | _ -> false) in
           (match unwind_app rhs with
            | Var (f,_),args when f=name && List.length args=List.length params &&
                                  List.for_all2 unchanged params args -> ()
            | _ -> raise Not_found);
           let outer v =
             if v=prior then raise Not_found;
             match List.find_map (fun (ty,param) ->
                 if param=Some v then Some (num_index ty) else None) params with
             | Some t -> t
             | None -> raise Not_found in
           let endpoint = function Literal n -> Cst (n,1) | Bound_value (v,_) -> outer v in
           let guard arm =
             match Option.map (map_band endpoint) (guard_band arm) with
             | Some (At_least l) -> [Leq (l,result_term,loc)]
             | Some (At_most u) -> [Leq (result_term,u,loc)]
             | Some (Between (l,u)) -> [Leq (l,result_term,loc); Leq (result_term,u,loc)]
             | None -> raise Not_found in
           let rec arms bands = function
             | (PVar _, _ :: _, AssertFalse _ as arm) :: rest -> arms (guard arm::bands) rest
             | [PVar (payload,_), [], live] when bands<>[] -> bands,payload,live
             | _ -> raise Not_found in
           let bands,payload,live = match continuation with
             | Letin (_,PVar (x,_),App (Lam (_,cls,_),Var (a,_),_),Cons (t,[Var (y,_)],_),_)
               when x=y && t=tag && a=prior -> arms [] cls
             | _ -> raise Not_found in
           let operand = function
             | Var (v,_) when v=payload -> result_term
             | Var (v,_) -> outer v
             | e -> (match const_int e with Some n -> Cst (n,1) | None -> raise Not_found) in
           let required,output = match unwind_app live with
             | Var (v,_),[] when v=payload -> [],result_term
             | Var (f,_),args when f<>name && f<>prior && f<>payload && not (List.mem f bound) ->
               let _,phi,ty = freshen_val_scheme (List.assoc f gamma) in
               let formals = List.map (fun t -> bare (num_index t)) (arg_types ty) in
               if List.length formals<>List.length args ||
                  VarSet.cardinal (vars_of_list formals)<>List.length formals then raise Not_found;
               let output = num_index (return_type ty) and pre = numeric_admission phi in
               if not (VarSet.subset (VarSet.union (fvs_term output) (fvs_formula pre))
                         (vars_of_list formals)) then raise Not_found;
               let sb = substitution loc (List.combine formals (List.map operand args)) in
               NumS.subst_num_formula sb pre, NumDefs.subst_term (fun _ _ t -> t) sb output
             | _ -> raise Not_found in
           let required = required @ substitute loc [result,output] post in
           let admission = numeric_admission admission in
           let indices = VarSet.add key (vars_of_map fvs_typ (arg_types arrow)) in
           if not (VarSet.subset (fvs_formula admission) (VarSet.inter scope indices)) then
             raise Not_found;
           match NumS.conditional_key ~scope ~key ~result ~admission ~post ~bands ~required loc with
           | None -> ()
           | Some witness ->
             let refs = VarSet.elements scope |> List.map (fun v -> v,WScope v) in
             found := (p,(witness,refs)) :: !found
         with Not_found | Contradiction _ -> ()
            | Failure msg when msg = "int_of_big_int" -> ())
      | _ -> ());
  !found

(* Tests can pick a fixed key for a concrete call when the opened value
   only reaches an unconstrained numeric observer. Each test is a chain of
   those opens and observations, with no payload used as a call argument. *)
let fixed_test_packages ~gamma ~name (_,admission,arrow) opened tests =
  preserving_fresh_ids @@ fun () ->
  let open NumDefs in
  let zero = Cst (0,1) in
  let rec data_literal = function
    | Cons (_,args,_) -> List.for_all data_literal args
    | _ -> false in
  let observed values = function
    | App (Var (f,_),Var (x,_),_) when f<>name && not (List.mem f values) &&
                                       List.mem x values ->
      (match List.assoc_opt f gamma with
       | Some ([i],[],Fun (TCons (n,[t]),TCons (b,[]))) when n=integertype && b=booltype ->
         (match NumS.num_of t with Lin (1,1,v) -> v=i | _ -> false)
       | _ -> false)
    | _ -> false in
  let rec scan i integer key admission values = function
    | Letin (_, (PVar (v,_) as p), rhs, rest, loc)
      when List.assq_opt p opened=Some (Some i) && v<>name ->
      (match unwind_app rhs with
       | Var (f,_),args when f=name && List.length args=List.length (arg_types arrow) ->
         let matches = List.concat (List.map2 (fun ty arg -> match ty,arg with
             | TCons (n,[t]),Num (k,_) when n=integertype -> [Eq (NumS.num_of t,Cst (k,1),loc)]
             | ty,arg when not (has_num_sort ty) && data_literal arg -> []
             | _ -> raise Not_found) (arg_types arrow) args) in
         let facts = matches @ admission in
         let sample facts = NumS.constant_witness ~max_rows:2000 ~integer key facts loc in
         let selected =
           let preferred = try sample (Eq (key,zero,loc) :: facts)
             with NumS.Projection_limit -> None in
           match preferred with
           | Some c -> c
           | None ->
             (match sample facts with
              | Some c -> c
              | None -> raise Not_found) in
         (p,(WParams [num selected],[])) :: scan i integer key admission (v::values) rest
       | _ -> raise Not_found)
    | Letin (_,One _,value,rest,_) when observed values value ->
      scan i integer key admission values rest
    | value when observed values value -> []
    | _ -> raise Not_found in
  match return_type arrow with
  | TCons (Extype i,[t]) when is_numeric_sort (typ_sort t) ->
    (try
       let admission = numeric_admission admission and key = NumS.num_of t in
       List.concat_map (fun e ->
           try scan i (typ_sort t = Int_sort) key admission [] e
           with Not_found | NumS.Projection_limit -> []) tests
     with Not_found | Contradiction _ -> []
        | Failure msg when msg = "int_of_big_int" -> [])
  | _ -> []

(* Necessary constraints projected onto [slot_vars] from unconditional
   non-recursive base arms that pack a constant or a direct [gamma] call. *)
let base_return_cells ~gamma ~name ~written ~body ~tag ~align ~eq ~same_inputs
    ~inhabits_arm ~value ~post ~slot_vars =
  let open NumDefs in
  let acc = ref [] in
  let pack_expr = function
    | Letin (_, PVar (x, _), rhs, Cons (t', [Var (y, _)], _), _)
      when t' = tag && x = y -> Some rhs
    | Cons (t', [rhs], _) when t' = tag -> Some rhs
    | _ -> None in
  let param_of_var params v =
    List.find_map (fun (ty, opt) ->
        match opt with Some p when p = v -> Some ty | _ -> None) params in
  iter_unconditional_arms written body (fun params outer_bound constructors e ->
      if List.for_all inhabits_arm constructors then
      match pack_expr e with
      | None -> ()
      | Some rhs ->
        let facts = match const_int rhs with
          | Some c -> Some (eq value (Cst (c, 1)) :: post)
          | None ->
            (match unwind_app rhs with
             | Var (f, _), args when f <> name && not (List.mem f outer_bound) ->
               (match List.assoc_opt f gamma with
                | None -> None
                | Some sch ->
                  let _, f_phi, f_ty = freshen_val_scheme sch in
                  let f_args = arg_types f_ty in
                  match return_type f_ty with
                  | TCons (n, [ret_t]) when n = integertype && List.length f_args = List.length args ->
                    (try
                       let arg_eqs = concat_map (fun (f_ty, arg) ->
                           match arg with
                           | Var (v, _) ->
                             (match param_of_var params v with
                              | Some p_ty ->
                                List.map (fun (a, b) -> eq a b) (align f_ty p_ty)
                              | None -> if has_num_sort f_ty then raise Not_found else [])
                           | _ ->
                             match f_ty, const_int arg with
                             | TCons (m, [t]), Some c when m = integertype ->
                               [eq (NumS.num_of t) (Cst (c, 1))]
                             | _ when not (has_num_sort f_ty) -> []
                             | _ -> raise Not_found)
                           (List.combine f_args args) in
                       let f_num = numeric_admission f_phi in
                       Some (f_num @ arg_eqs @ same_inputs @ (eq value (NumS.num_of ret_t) :: post))
                     with Not_found -> None)
                  | _ -> None)
             | _ -> None) in
        match facts with
        | None -> ()
        | Some facts ->
          let hidden = VarSet.diff (NumDefs.fvs_formula facts) slot_vars in
          acc := NumS.project_exists ~vars:hidden facts :: !acc);
  !acc

(* Collect guards from each recursive opening with unchanged numeric
   arguments. The concrete proof follows direct openings and aliases so
   its premises need no refinements from intervening bindings. *)
let unconditional_call_bands ?(direct=false) name written body =
  let open NumDefs in
  let band_of_arm params shadowed arm =
    let endpoint = function
      | Literal n -> Cst (n,1)
      | Bound_value (x,_) when not (List.mem x shadowed) ->
        (match List.find_opt (fun (_, p) -> p = Some x) params with
         | Some (TCons (n,[t]),_) when n = integertype -> NumS.num_of t
         | _ -> raise Not_found)
      | Bound_value _ -> raise Not_found in
    try Option.map (map_band endpoint) (guard_band arm) with Not_found -> None in
  let rec guarded_assert_bands params shadowed aliases = function
    | Letin (_, _, AssertFalse _, _, _) -> []
    | Letin (_, _, (RuntimeFailure _ as rhs), _, _) ->
      guarded_assert_bands params shadowed aliases rhs
    | Letin (_, PVar (a, _), Var (src, _), rest, _) when List.mem src aliases ->
      guarded_assert_bands params (a :: shadowed) (a :: aliases) rest
    | Letin (_, p, rhs, rest, _) ->
      let from_rhs = guarded_assert_bands params shadowed aliases rhs in
      if direct || diverges rhs then from_rhs else
        let bound = pat_vars [] p in
        let remaining = List.filter (fun v -> not (List.mem v bound)) aliases in
        from_rhs @ guarded_assert_bands params (bound @ shadowed) remaining rest
    | App (Lam (_, arms, _), Var (scrut, _), _) when List.mem scrut aliases ->
      let rec walk acc = function
        | [] -> acc
        | ((_, (_ :: _), AssertFalse _) as arm) :: rest ->
          let acc = match band_of_arm params shadowed arm with Some b -> b :: acc | None -> acc in
          walk acc rest
        | (One _, [], rhs) :: _ -> acc @ guarded_assert_bands params shadowed aliases rhs
        | (PVar (x, _), [], rhs) :: _ ->
          acc @ guarded_assert_bands params (x :: shadowed) (x :: aliases) rhs
        | _ -> acc in
      walk [] arms
    | _ -> [] in
  let rec scan_body params shadowed = function
    | Letin (_, _, AssertFalse _, _, _) | Letin (_, _, RuntimeFailure _, _, _) -> []
    | Letin (_, p, rhs, rest, _) ->
      if diverges rhs then [] else
        let found = match p with
          | PVar (res, _) ->
            (match unwind_app rhs with
             | Var (fn, _), args when fn = name && not (List.mem name shadowed)
                 && List.length args = List.length params ->
               let same_num = List.for_all2 (fun (ty, param_opt) arg ->
                   if not (has_num_sort ty) then true else
                     match param_opt, arg with
                     | Some v, Var (a, _) -> v = a && not (List.mem v shadowed)
                     | _ -> false) params args in
               if same_num then
                 (match guarded_assert_bands params (res :: shadowed) [res] rest with
                  | [] -> []
                  | bands -> [unique_sorted bands])
               else []
             | _ -> [])
          | _ -> [] in
        if direct then found else found @ scan_body params (pat_vars [] p @ shadowed) rest
    | (AssertLeq (_, _, rest, _) | AssertEqty (_, _, rest, _)) when not direct ->
      scan_body params shadowed rest
    | _ -> [] in
  let found = ref [] in
  iter_unconditional_arms written body (fun params outer_bound constructors e ->
      let shadowed = if List.mem name outer_bound then [name] else [] in
      found := List.map (fun bands -> constructors,bands) (scan_body params shadowed e) @ !found);
  !found

(* Collects concrete integer argument tuples from direct, unconditionally
   evaluated calls to [name] in [tests]. Discards continuations after
   [AssertFalse] and [RuntimeFailure] initializers to match constraint
   generation. *)
let concrete_test_calls name written tests =
  let open NumDefs in
  let arg_tys = arg_types written in
  let constructor_indices tag c ts =
    match Hashtbl.find_opt sigma c with
    | Some (vs, phi, [], c_n, pvs) when c_n = tag && List.length pvs = List.length ts ->
      let sb, rest = constructor_subst ~apply:true vs phi in
      if rest <> [] then None else
        let parts = List.map2 (fun t v ->
            if not (is_numeric_sort (typ_sort t)) then Some [] else
              match VarMap.find_opt v sb with
              | Some (Alien (Num_term (Cst (n, 1))), _) -> Some [Cst (n, 1)]
              | _ -> None) ts pvs in
        if List.exists ((=) None) parts then None
        else Some (concat_map (function Some xs -> xs | None -> []) parts)
    | _ -> None in
  let rec arg_constants ty expr = match ty, expr with
    | TCons (n, [t]), e when n = integertype && is_numeric_sort (typ_sort t) ->
      Option.map (fun c -> [Cst (c, 1)]) (const_int e)
    | TCons (n, ts), Cons (m, es, _)
      when n = tuple && m = tuple && List.length ts = List.length es ->
      let parts = List.map2 arg_constants ts es in
      if List.exists ((=) None) parts then None
      else Some (concat_map (function Some xs -> xs | None -> []) parts)
    | TCons (tag, ts), Cons (c, [], _) when has_num_sort ty ->
      constructor_indices tag c ts
    | t, _ when not (has_num_sort t) -> Some []
    | _ -> None in
  let extract_call args =
    if List.length args <> List.length arg_tys then None else
      let parts = List.map2 arg_constants arg_tys args in
      if List.exists ((=) None) parts then None
      else Some (concat_map (function Some xs -> xs | None -> []) parts) in
  let rec collect acc = function
    | Letin (_, _, AssertFalse _, _, _) -> acc
    | Letin (_, _, (RuntimeFailure _ as a), _, _) -> collect acc a
    | Letin (_, p, a, b, _) ->
      let acc = collect acc a in
      if diverges a || List.mem name (pat_vars [] p) then acc else collect acc b
    | App _ as expr ->
      let head, args = unwind_app expr in
      let acc = match head with
        | Var (fn, _) when fn = name ->
          (match extract_call args with Some csts -> (csts,args) :: acc | None -> acc)
        | Lam _ | ExLam _ -> acc
        | _ -> collect acc head in
      List.fold_left collect acc args
    | Cons (_, xs, _) -> List.fold_left collect acc xs
    | NumAdd (a, b, _) -> collect (collect acc a) b
    | NumCoef (_, a, _) | RuntimeFailure (a, _) -> collect acc a
    | AssertLeq (a, b, c, _) | AssertEqty (a, b, c, _) ->
      collect (collect (collect acc a) b) c
    | Var _ | Num _ | String _ | AssertFalse _ | Lam _ | ExLam _ | Letrec _ -> acc in
  List.fold_left collect [] tests

(* A fresh typing must match every numeric position of the arrow. Each scheme
   may choose its own quantified witnesses for that tuple. *)
let check_key_admission ~gamma ~name ~body ~tests bound signature written inferred loc =
  let open NumDefs in
  let eq a b = Eq (a,b,loc) and v x = Lin (1,1,x) in
  let rec align left right = match left,right with
    | _ when is_numeric_sort (typ_sort left) && is_numeric_sort (typ_sort right) ->
      [NumS.num_of left,NumS.num_of right]
    | Fun (a,b),Fun (c,d) -> align a c @ align b d
    | TCons (a,xs),TCons (b,ys) when a=b && List.length xs=List.length ys ->
      List.concat (List.map2 align xs ys)
    | TVar a,TVar b when var_sort a=var_sort b -> []
    | _ -> raise Not_found in
  let max_rows = 8192 in
  try
    let decl = numeric_admission signature in
    let inferred = Option.map (fun (bands,scheme) -> bands,freshen_val_scheme scheme) inferred in
    let arrow = match inferred with Some (_,(_,_,arrow)) -> arrow | None -> written in
    let args t = TCons (tuple,arg_types t) in
    let package = return_type written in
    let inputs = align (args arrow) (args written) and outputs = align (return_type arrow) package in
    let positions = inputs @ outputs in
    let tag = match package with
      | TCons ((Extype _ as tag),ts) when List.for_all (fun t -> is_numeric_sort (typ_sort t)) ts -> tag
      | _ -> raise Not_found in
    let vars,phi,fields,_,output_slots = freshen_cns_scheme (Hashtbl.find sigma tag) in
    if List.length output_slots <> List.length outputs then raise Not_found;
    let keys = vars_of_list output_slots in
    let witnesses = VarSet.diff (vars_of_list vars) keys in
    let value = match fields with
      | [TCons (n,[t])] when n = integertype -> NumS.num_of t
      | _ -> raise Not_found in
    let post = numeric_admission phi in
    let input_slots = List.map (fun (_,term) -> fresh_var (term_sort term)) inputs in
    let slots = input_slots @ output_slots in
    let domain ?max_rows bound terms phi =
      let bound = vars_of_list bound in
      let aliases = List.fold_left2 (fun sb term slot -> match term with
          | Lin (1,1,x) when var_sort x = var_sort slot &&
                             VarSet.mem x bound && not (VarMap.mem x sb) ->
            VarMap.add x slot sb
          | _ -> sb) VarMap.empty terms slots in
      let matches = List.fold_left2 (fun phi term slot ->
          let term = hvsubst_term aliases term in
          if term=v slot then phi else eq term (v slot) :: phi) [] terms slots in
      NumS.project_exists ?max_rows ~charge_cases:(Option.is_some max_rows)
        ~vars:(VarSet.diff bound (varmap_domain aliases))
        (matches @ List.map (hvsubst_atom aliases) phi) in
    let inferred_terms,written_terms = List.split positions in
    let same_inputs = List.map2 (fun slot (_,term) -> eq (v slot) term) input_slots inputs in
    let inside value = function
      | At_least lo -> [Leq (lo,value,loc)]
      | At_most hi -> [Leq (value,hi,loc)]
      | Between (lo,hi) -> [Leq (lo,value,loc); Leq (value,hi,loc)] in
    let point_integer_band = function
      | Between (Cst (lo, 1), Cst (hi, 1)) -> lo = hi
      | _ -> false in
    let test_premises csts =
      List.map2 (fun (_, term) c -> eq term c) inputs csts @ decl @ same_inputs in
    let zero = Cst (0,1) in
    (* The rational premise can have points even when its integer indices
       leave no admitted input. A sampling miss leaves the proof open. *)
    let admitted_input pre =
      try Option.is_some (NumS.constant_witness ~max_rows ~integer:true zero pre loc)
      with NumS.Projection_limit -> false in
    (* Both proofs need a constructor tree with closed, index-free types. *)
    let closed_constructor = function
      | [],[],fields,parent,[] -> Some (fields,parent)
      | _ -> None in
    let closed_fields c = Option.bind (Hashtbl.find_opt sigma c) closed_constructor in
    let rec constructor_value ty expr = match ty,expr with
      | TCons (tag,fields), Cons (c,args,_) when tag = tuple && c = tuple ->
        List.length fields = List.length args && List.for_all2 constructor_value fields args
      | TCons (tag,[]), Cons (c,args,_) ->
        (match closed_fields c with
         | Some (fields,parent) when parent = tag && List.length fields = List.length args ->
           List.for_all2 constructor_value fields args
         | _ -> false)
      | _ -> false in
    let matches_arm args (position,ty,tag) =
      match List.nth_opt args position with
      | Some (Cons (c,_,_) as arg) when c = tag -> constructor_value ty arg
      | _ -> false in
    let rec inhabited known = function
      | TCons (tag,fields) when tag = tuple -> List.for_all (inhabited known) fields
      | TCons (tag,[]) -> CNames.mem tag known
      | _ -> false in
    (* Start with the empty set so a cycle of constructors needs a finite
       base value before it counts as inhabited. *)
    let inhabited_types = lazy (
      let rec close known =
        let next = Hashtbl.fold (fun _ scheme types ->
            match closed_constructor scheme with
            | Some (fields,parent) when List.for_all (inhabited known) fields ->
              CNames.add parent types
            | _ -> types) sigma known in
        if CNames.equal known next then known else close next in
      close CNames.empty) in
    let inhabits_arm (_,ty,c) = match ty,closed_fields c with
      | TCons (tag,[]),Some (fields,parent) when tag = parent ->
        List.for_all (inhabited (Lazy.force inhabited_types)) fields
      | _ -> false in
    let calls = lazy (concrete_test_calls name written tests) in
    let witnesses_arm constructors (csts,args) =
      List.length csts = List.length inputs && List.for_all (matches_arm args) constructors in
    match inferred with
    | None ->
      let calls = Lazy.force calls in
      let band_sets = unconditional_call_bands ~direct:true name written body
          |> List.filter (fun (_,bands) -> not (List.for_all point_integer_band bands)) in
      if calls = [] || band_sets = [] || not (Strategy.on Strategy.exclude_bands) then Unavailable else
      (* Pin the payload before projecting private witnesses. *)
      let result = match value with
        | Lin (1,1,r) when var_sort r = Int_sort && VarSet.mem r witnesses -> r
        | _ -> raise Not_found in
      let witnesses = VarSet.inter (VarSet.remove result witnesses) (fvs_formula post) in
      if VarSet.exists (fun v -> var_sort v <> Num_sort) witnesses then Unavailable else
      let written_cells = domain ~max_rows bound written_terms decl in
      let impossible = [Leq (Cst (1,1),zero,loc)] in
      let refutes (constructors,bands) ((csts,_) as call) =
        witnesses_arm constructors call &&
        try
          let observed = List.map2 (fun (_,term) c -> term,c) inputs csts in
          let at_input = function Cst _ as t -> t | t -> List.assoc t observed in
          let alternatives = List.map (fun band -> inside value (map_band at_input band) @ post) bands in
          let pre = test_premises csts in
          admitted_input pre &&
          let admitted = concat_map (fun cell ->
              let facts = pre @ cell in
              let hidden = VarSet.diff (fvs_formula facts) keys in
              NumS.project_exists ~max_rows ~charge_cases:true ~vars:hidden facts) written_cells in
          let points = NumS.bounded_integer_points ~max_rows ~max_points:32 value
              (concat_map (fun facts -> List.map (fun alt -> facts @ alt) alternatives) admitted) loc in
          let guarded = concat_map (fun p ->
              let sb = VarMap.singleton result (p,loc) in
              concat_map (fun alt -> NumS.project_exists ~max_rows ~charge_cases:true ~vars:witnesses
                  (NumS.subst_num_formula sb alt)) alternatives) points in
          admitted <> [] && List.for_all (fun facts ->
              let openings = List.filter_map (fun cell ->
                  match NumS.satisfiable ~max_rows (facts @ cell) with
                  | Left _ -> None
                  | Right state -> Some (NumS.formula_of_state state,impossible)) guarded in
              not (NumS.conditional_satisfiable ~max_rows facts openings)) admitted
        with Not_found | NumS.Projection_limit -> false in
      if List.exists (fun bands -> List.exists (refutes bands) calls) band_sets
      then Refuted else Unavailable
    | Some (bands,(inferred_bound,actual,_)) ->
      let actual = numeric_admission actual in
      let written_cells = domain bound written_terms decl in
      let actual_cells = domain inferred_bound inferred_terms actual in
      let cells = concat_map (fun a -> List.map (fun b -> a @ b) written_cells) actual_cells in
      let original = List.map (fun (a,b) -> eq a b) positions @ actual @ decl in
      (* One typing of the call must exclude every band. For each admitted
         input there must be one key, of the inputs alone, at which no
         result the package admits lies in any band:
           ∀x. F(x) → ∃k. adm(x,k) ∧ ∀r,w. post(k,r,w) → r ∉ ∪B.
         The result is therefore a witness under the key, never an
         observation fixed before it (#38). *)
      ignore (NumS.satisfiable_exn original);
      let alternatives = List.map (fun band -> inside value band @ post) bands in
      if alternatives = [] then Unavailable else
      match NumS.common_result_check ~alternatives
          ~keys ~witnesses ~admissions:cells ~post:[] (original @ same_inputs) with
      | NumS.Covered -> Admitted
      | NumS.Uncovered _ ->
        (* A point pins the payload. Only sort-preserving definitions can
           eliminate further private integer witnesses for a refusal. *)
        let guarded = List.map (function
            | Between (Cst (lo,1), Cst (hi,1)) when lo = hi ->
              let facts = eq value (Cst (lo,1)) :: post in
              let keep = VarSet.diff (fvs_formula facts) witnesses in
              (try
                 let _,_,residual = NumS.separate_subst empty_q ~keep ~apply:true facts in
                 let remaining = VarSet.inter witnesses (fvs_formula residual) in
                 if VarSet.exists (fun v -> var_sort v = Int_sort) remaining then raise Not_found;
                 residual
               with Terms.Contradiction _ -> [Leq (Cst (1,1),zero,loc)])
            | _ -> raise Not_found) bands in
        (* A tentative typing cannot serve as a premise for a refusal. *)
        let slot_vars = vars_of_list slots in
        let domain_refuted constructors =
          if not (List.for_all inhabits_arm constructors) then false else
          let base_cells = base_return_cells ~gamma ~name ~written ~body ~tag
              ~align ~eq ~same_inputs ~inhabits_arm ~value ~post ~slot_vars in
          let necessary_cells = List.fold_left (fun cur base ->
              concat_map (fun a -> List.map (fun b -> a @ b) base) cur)
              written_cells base_cells in
          let saw_admitted = ref false in
          let all_refuted = List.for_all (fun cell ->
              let fresh_out = List.fold_left (fun sb slot ->
                  VarMap.add slot (freshen_var slot) sb) VarMap.empty output_slots in
              let outer_cell = List.map (hvsubst_atom fresh_out) cell in
              let outer_pre = outer_cell @ decl @ same_inputs in
              match NumS.satisfiable outer_pre with
              | Left _ -> true
              | Right _ ->
                if not !saw_admitted then saw_admitted := admitted_input outer_pre;
                match NumS.common_result_check ~alternatives:guarded
                    ~keys ~witnesses ~admissions:necessary_cells ~post:[] outer_pre with
                | NumS.Uncovered { exact = true; none_covered = true } -> true
                | _ -> false) necessary_cells in
          !saw_admitted && all_refuted in
        let test_refuted constructors =
          List.exists (fun ((csts,_) as call) ->
              witnesses_arm constructors call &&
              let test_pre = test_premises csts in
              admitted_input test_pre &&
              match NumS.common_result_check ~alternatives:guarded
                  ~keys ~witnesses ~admissions:written_cells ~post:[] test_pre with
              | NumS.Uncovered { exact = true; none_covered = true } -> true
              | _ -> false) (Lazy.force calls) in
        if List.exists (fun (constructors,found) ->
            List.for_all (fun band -> List.mem band found) bands &&
            (test_refuted constructors || domain_refuted constructors))
            (unconditional_call_bands name written body)
        then Refuted
        else Unavailable
  with Not_found | Terms.Contradiction _ | NumS.Projection_limit -> Unavailable
     | Failure msg when msg = "int_of_big_int" -> Unavailable

let infer_prog ?check_excluded solver prog =
  let value_families = lazy (try constructor_value_bounds prog with
      Failure msg when msg = "int_of_big_int" -> []) in
  let check_guards = not !force_nodeadcode && can_erase_guarded_bodies prog in
  let search_item ~guard_budget bounds packages generate =
    let run mode =
      uses_pos_assertions := false;
      let cn, preserve, written, data = generate mode in
      let packages = live_packages packages in
      let solver = match mode, check_excluded with
        | Certified_guards ((_ :: _ as checked), _), Some check ->
          check (List.map (fun (_, _, body) -> expr_loc body) checked)
        | _ -> solver in
      let solve () = solver ?written ~uses_pos_assertions:!uses_pos_assertions
          ~new_ex_types:packages ~preserve cn in
      let solution = match guard_budget, mode with
        | Some budget, Collect_guards (pending, _) when !pending <> [] ->
          NumS.with_guard_search_budget (Lazy.force budget) solve
        | Some budget, Certified_guards _ ->
          NumS.with_guard_search_budget (Lazy.force budget) solve
        | _ -> solve () in
      data, packages, solution in
    if not (check_guards && Strategy.on Strategy.guard_erasure) then run Keep_bodies else
    let pending = ref [] in
    try run (Collect_guards (pending, bounds)) with
    | (NoAnswer (_, msg, _, _) | Contradiction (_, msg, _, _)) as original
      when msg <> "Answers do not converge" ->
      let keep_original = NumS.keep_abd_failure original in
      let proposals = List.fold_right (fun (arm, check) rest ->
          match check () with
          | Check_with_postconditions i -> (arm, i) :: rest
          | Keep_arm -> rest) !pending [] in
      (* Check the package postcondition at each proposed exclusion, with
         the original guard operands and opening witnesses in scope. *)
      let unresolved = List.map fst proposals in
      (match bounds with
       | Prove_complements (_,bands) | Probe_boundaries bands -> bands := unique_sorted (map_some guard_band unresolved @ !bands)
       | _ -> ());
      let choices =
          (match unresolved with
           | [] -> []
           | [_] -> [unresolved]
           | _ -> unresolved :: List.map (fun guard -> [guard]) unresolved) in
      let rec retry = function
        | [] -> keep_original ()
        | checked :: rest ->
          let before = !all_ex_types in
          let comparisons = map_some (fun arm -> match List.assq arm proposals with
              | Some i -> Some (arm, i) | None -> None) checked in
          let repeated = match bounds with
            | Observe_comparisons _ -> false
            | Prove_complements _ -> comparisons = []
            | Probe_boundaries _ -> comparisons = [] &&
              not (List.exists (function _, _, AssertFalse _ -> true | _ -> false) checked) in
          if repeated then retry rest else
          try run (Certified_guards (checked, comparisons)) with exn ->
            all_ex_types := before;
            match exn with
            | NoAnswer (_, _, _, loc) | Contradiction (_, _, _, loc) ->
              (* When the solver identifies one of our negative goals, put
                 its original body back and keep checking the other goals. *)
              let keep = List.filter (fun (_, _, e) -> expr_loc e <> loc) checked in
              if List.length keep > 1 && List.length keep < List.length checked
              then retry (keep :: rest) else retry rest
            | _ -> raise exn in
      retry choices in
  let solve_item ?(propose_call=(fun _ -> [])) ?(refutes=(fun () -> false))
      ?(admitted=(fun _ _ -> Admitted)) ?guard_budget packages e tests generate =
    let initial_packages = !all_ex_types in
    let refutation = lazy (refutes ()) in
    let exception Key_refuted in
    let search ?(call_constraints=Restrict_calls []) bounds =
      let run (e, tests) =
        try search_item ~guard_budget bounds packages (generate e tests call_constraints)
        with Failure msg when msg="int_of_big_int" ->
          raise (NoAnswer (Num_sort,
              "Numeric inference exceeded the source coefficient range",None,expr_loc e)) in
      let initial = e, tests in
      NumS.with_affine_retry (fun () ->
        all_ex_types := initial_packages;
        try run initial with
        | (NoAnswer (_, msg, _, _) | Contradiction (_, msg, _, _)) as original ->
          let keep_original = NumS.keep_abd_failure original in
          let rec retry input = function
            | [] -> keep_original ()
            | rewrite :: rest ->
              match rewrite (fst input) (snd input) with
              | None -> retry input rest
              | Some candidate ->
                (* A failed search may have erased a local declaration. *)
                all_ex_types := initial_packages;
                try run candidate with exn ->
                  all_ex_types := initial_packages;
                  match exn with
                  | NoAnswer _ | Contradiction _ -> retry candidate rest
                  | _ -> raise exn in
          let placements = if msg = "Answers do not converge" then []
            else [Strategy.branch_packages, branch_packages] in
          let gated (s, rewrite) e tests = if Strategy.on s then rewrite e tests else None in
          retry initial (List.map gated
                           (placements @ [Strategy.name_consumed_matches, name_consumed_matches]))) in
    try
      NumS.with_joint_retry (fun () ->
        let seen = ref false in
        try search (Observe_comparisons seen) with
        | (NoAnswer _ | Contradiction _) as original ->
          if Lazy.force refutation then raise Key_refuted;
          if not !seen then raise original;
          let keep_original = NumS.keep_abd_failure original in
          let ambiguous = ref false and bands = ref [] in
          let try_proposals failed =
            let saved = List.map (fun (i,_) -> Extype i, Hashtbl.find sigma (Extype i)) packages in
            let rec try_keys candidates groups = match candidates, groups with
              | [], [] -> raise failed
              | [], next::rest -> try_keys (next ()) rest
              | call_constraints::rest, _ ->
                let candidate = try Some (search ~call_constraints (Observe_comparisons (ref false)))
                  with NoAnswer _ | Contradiction _ -> None in
                (match candidate with
                 | None -> try_keys rest groups
                 | Some answer ->
                   match admitted call_constraints answer with
                   | Admitted -> answer
                   | Unavailable ->
                     (* Restore the schemes installed for this tentative answer.
                        Every reduced family gets a new solve and admission check. *)
                     List.iter (fun (tag,scheme) -> Hashtbl.replace sigma tag scheme) saved;
                     all_ex_types := initial_packages;
                     try_keys rest groups
                   | Refuted ->
                     List.iter (fun (tag,scheme) -> Hashtbl.replace sigma tag scheme) saved;
                     all_ex_types := initial_packages;
                     raise Key_refuted) in
            try_keys [] (propose_call !bands) in
          (try
             try if Strategy.on Strategy.complement_proofs
               then search (Prove_complements (ambiguous,bands)) else raise original with
             | (NoAnswer _ | Contradiction _) as failed ->
               (* A failed one-sided comparison can also need a different call
                  typing. Boundary probes resolve ambiguity between comparisons. *)
               if not (!ambiguous && Strategy.on Strategy.boundary_probes)
               then try_proposals failed else
               (try search (Probe_boundaries bands) with
                | (NoAnswer _ | Contradiction _) as probed -> try_proposals probed)
           with exn ->
             all_ex_types := initial_packages;
             match exn with
             | NoAnswer _ | Contradiction _ -> keep_original ()
             | Failure msg when msg = "int_of_big_int" -> keep_original ()
             | _ -> raise exn))
    with
    | (Key_refuted | NumS.Guard_search_limit _) as exn ->
      all_ex_types := initial_packages;
      NumS.abd_timeout_flag := false;
      NumS.abd_candidates_flag := false;
      NumS.abd_fail_flag := false;
      (* The independent admission proof can still refute the written
         contract when abduction leaves it undecided. *)
      match exn with
      | NumS.Guard_search_limit _ when not (Lazy.force refutation) -> raise exn
      | _ -> raise (Contradiction (Num_sort, unavailable_key_msg, None, expr_loc e)) in
  let ntime = ref (Sys.time ()) in
  let start_time = !ntime in
  let gamma = ref builtin_gamma in
  (*[* Format.printf "infer_prog: start time=%.2f@\n%!" start_time; *]*)
  let update_new_ex_types q new_ex_types sb sb_chi =
    let more_items = ref [] in
    (* FIXME: possibly duplicate with code at the end of [solve].  Clean up
       handling of ex. type parameters. *)
    List.iter
      (fun (ety_id, loc) ->
         let vs, phi, ty, ety_n, pvs =
           Hashtbl.find sigma (Extype ety_id) in
         let nice_sb, (vs, phi) =
           nice_ans ~fvs:(add_vars pvs (fvs_typ (TCons (tuple,ty)))) (vs, phi) in
         let pvs = List.map
             (fun v -> try VarMap.find v nice_sb with Not_found -> v)
             pvs in
         let ty = List.map (hvsubst_typ nice_sb) ty in
         (*[* Format.printf
           "infer-update-ex_types: from id=%d@ phi=%a@ ty=%a@\n%!"
           ety_id pr_formula phi pr_ty (List.hd ty);
         *]*)
         let extydec =
           ITypConstr (None, ety_n, List.map var_sort pvs, loc) in
         let sb, phi =
           separate_subst ~bvs:(vars_of_list vs) ~apply:true q phi in
         let ty = List.map (subst_typ sb) ty in
         let pvs = List.map
             (fun v -> try fst (VarMap.find v sb) with Not_found -> TVar v)
             pvs in
         let vs = VarSet.inter
             (VarSet.union (fvs_formula phi) (fvs_typ (TCons (tuple, ty @ pvs))))
             (vars_of_list vs) in
         let extydef = IValConstr
             (None, ety_n, VarSet.elements vs, phi, ty, ety_n, pvs, Inferred, loc) in
         more_items := extydec :: extydef :: !more_items)
      new_ex_types;
    !more_items in
  let constructor_samples = ref [] in
  let report_value x scheme =
    if !inform_toplevel then Format.printf "@[<2>val@ %s :@ %a@]@\n%!" x pr_typscheme scheme;
    if !inform_toplevel && !time_toplevel then (
      let time = Sys.time () in
      Format.printf "(t=%.3fs)@\n" (time -. !ntime);
      ntime := time) in
  let infer_item ?(report=true) contract = function
        | _, TypConstr (docu, n, sorts, lc) ->
          [ITypConstr (docu, n, sorts, lc)]
        | _, PrimTyp (docu, n, sorts, expansion, lc) ->
          [IPrimTyp (docu, n, sorts, expansion, lc)]
        | _, ValConstr (docu, name, vs, phi, args, c_n, c_args, lc) ->
          let sb,phi = constructor_subst ~apply:true vs phi in
          (*[* Format.printf "ValConstr: n=%s@ sb=%a@ phi=%a@\n%!"
            (cns_str name) pr_subst sb pr_formula phi; *]*)
          let args = List.map (subst_typ sb) args in
          let c_args = List.map
            (fun v -> try fst (VarMap.find v sb) with Not_found -> TVar v)
            c_args in
          let vs = VarSet.inter (vars_of_list vs)
              (fvs_formula
                 (Eqty (TCons (tuple, args),
                        TCons (tuple, c_args), dummy_loc)::phi)) in
          (match c_args with
           | [Alien (Num_term (NumDefs.Cst (x,1)))] ->
             constructor_samples := (c_n,x) :: !constructor_samples
           | _ -> ());
          [IValConstr (docu, name, VarSet.elements vs, phi,
                       args, c_n, c_args, Written, lc)]
        | _, PrimVal (docu, x, tsch, ext_def, lc) ->
          gamma := (x, tsch) :: !gamma;
          [IPrimVal (docu, x, tsch, ext_def, lc)]
        | new_ex_types,
          (LetRecVal (docu, x, e, defsig, _, loc) as it)
        | new_ex_types,
          (LetVal (docu, PVar (x, _), e, defsig, loc) as it) ->
          let tests = match it with
            | LetRecVal (_, _, _, _, tests, _) -> tests
            | LetVal _ -> []
            | _ -> assert false in
          (* Refined patterns and guard policies spend the same pool. *)
          let guard_budget =
            if tests = [] then None else Some (lazy (NumS.make_guard_search_budget ())) in
          let bvs, sig_cn, t = match defsig with
            | None ->
              let b = fresh_typ_var () in
              let tb = TVar b in
              [b], [], tb
            | Some (vs, phi, t) -> vs, phi, t in
          let pat_loc = match it with
            | LetVal (_, PVar (_, lc), _, _, _) -> Some lc
            | _ -> None in
          let written = sig_cn in
          let answer = recursive_answer ~written ~drop_implied_written:(pat_loc=None) bvs loc in
          let (chi_id, e, tests, elim_cells, paired_openings), new_ex_types, (q, phi_res, sb_chi) = try
            let call_signature = lazy (project_call_signature bvs sig_cn t) in
            let propose_call bands = match pat_loc, defsig with
              | None, Some _ -> interval_call_key !constructor_samples (Lazy.force call_signature) t e bands loc
              | _ -> [] in
            let key_admission inferred =
              check_key_admission ~gamma:!gamma ~name:x ~body:e ~tests
                bvs sig_cn t inferred loc in
            let refutes () =
              pat_loc = None && defsig <> None && check_guards && tests <> [] &&
              Strategy.on Strategy.guard_erasure &&
              preserving_fresh_ids (fun () -> key_admission None = Refuted) in
            let admitted policy ((id,_,_,_,_),_,solution) = match policy with
              | Restrict_calls _ -> Admitted
              | Exclude_bands bands ->
                (try
                   let _,_,_,scheme = answer id solution in
                   key_admission (Some (bands,scheme))
                 with Report_toplevel _ | NoAnswer _ | Contradiction _ -> Unavailable) in
            let search ?(value_patterns=[]) ?(contract=(sig_cn,t)) () =
              let sig_cn,t = contract in
              (* A proposed cyclic domain must be proved by the definition.
                 Only a source annotation supplies a premise here. *)
              let assume_precondition = defsig <> None in
              let run separate_precondition =
                solve_item ~propose_call ~refutes ~admitted ?guard_budget new_ex_types e tests (fun e tests call_constraints erase_bodies ->
                  let call_signature = match call_constraints with
                    | Exclude_bands _ -> Some (Lazy.force call_signature) | Restrict_calls _ -> None in
                  let paired_openings = ref [] in
                  let chi_id, _, cn, e, tests, elim_cells, preserve =
                    constr_gen_letrec ~paired_openings ?call_signature
                      ~assume_precondition ~separate_precondition
                      ~value_patterns ~call_constraints
                      ~erase_bodies ~nonrecursive_branch:(pat_loc<>None)
                      !gamma x e sig_cn t tests in
                  let preserve = add_vars preserve
                      (VarSet.union (fvs_typ t) (fvs_formula sig_cn)) in
                  let written = if written <> [] then Some (chi_id, t, written) else None in
                  cn, preserve, written, (chi_id, e, tests, elim_cells, paired_openings)) in
              let saved = !all_ex_types in
              try run false with
              | Contradiction (Num_sort, msg, _, _)
                when pat_loc = None && written <> [] && msg = hidden_extremum_msg ->
                (* Normalization removes a premise already present as an
                   enclosing conclusion. Give each requirement its own clause
                   so the hidden-index check can see the written premise. *)
                all_ex_types := saved;
                run true in
            if new_ex_types<>[] || signature_target defsig<>None then search () else
            if lambda_depth e=0 then (
              match contract with
              | None -> search ()
              | Some contract ->
                let saved = !all_ex_types in
                let proposal =
                  try
                    let (id,_,_,_,_),packages,solution as answer = search ~contract () in
                    let _,_,_,scheme = recursive_answer bvs loc id solution in
                    if packages=[] && covers_cycle contract scheme loc then Some answer else None
                  with NoAnswer _ | Contradiction _ | Report_toplevel _ -> None
                     | Failure msg when msg = "int_of_big_int" -> None in
                match proposal with Some ans -> ans | None -> all_ex_types := saved; search ())
            else
            let initial = !all_ex_types in
            let hints vars ty = if not (Strategy.on Strategy.value_patterns) then [] else
                value_patterns (Lazy.force value_families) vars e ty in
            let original,seen =
              try
                if pat_loc=None || defsig<>None then search (),false
                else NumS.observe_guard_choices (fun () -> search ())
              with (NoAnswer _ | Contradiction _) as failed ->
                (match defsig with
                 | None -> raise failed
                 | Some (_,_,ty) ->
                   let patterns = hints (fvs_typ ty) ty in
                   if patterns=[] then raise failed;
                   let timed_out = !NumS.abd_timeout_flag
                   and exhausted = !NumS.abd_candidates_flag
                   and failed_flag = !NumS.abd_fail_flag in
                   all_ex_types := initial;
                   try search ~value_patterns:patterns (),false
                   with NoAnswer _ | Contradiction _ ->
                     (match failed with
                      | Contradiction (_, msg, _, _) when msg = unavailable_key_msg ->
                        NumS.abd_timeout_flag := false;
                        NumS.abd_candidates_flag := false;
                        NumS.abd_fail_flag := false
                      | _ ->
                        NumS.abd_timeout_flag := timed_out || !NumS.abd_timeout_flag;
                        NumS.abd_candidates_flag := exhausted || !NumS.abd_candidates_flag;
                        NumS.abd_fail_flag := failed_flag || !NumS.abd_fail_flag);
                     raise failed) in
            let scheme ((id,_,_,_,_),_,solution) =
              let _,_,_,sch = answer id solution in sch in
            let improve current old_scheme trial =
              let saved = !all_ex_types in
              let keep () = all_ex_types := saved; current in
              all_ex_types := initial;
              try
                let _,packages,_ as proposal = trial () in
                if packages=[] && strictly_broader_guard old_scheme (scheme proposal)
                then proposal else keep ()
              with
              | NoAnswer _ | Contradiction _ | Report_toplevel _ | NumS.Guard_search_limit _ -> keep ()
              | Failure msg when msg = "int_of_big_int" -> keep ()
              | exn -> all_ex_types := saved; raise exn in
            let _,packages,_ = original in
            if packages<>[] then original else
            let _,guard,_ as old_scheme = scheme original in
            if guard=[] then original else
            let best = if seen && Strategy.on Strategy.combined_guards then improve original old_scheme
                (fun () -> NumS.with_combined_guards (fun () -> search ())) else original in
            let _,guard,ty as best_scheme = if best==original then old_scheme else scheme best in
            if guard=[] then best else
            let covered = match defsig with
              | Some ((_, _ :: _, _) as written_scheme) ->
                covers_written_domain written_scheme best_scheme loc
              | _ -> false in
            if covered then best else
            let patterns = hints (fvs_formula guard) ty in
            if patterns=[] then best else
            let trial () = search ~value_patterns:patterns () in
            improve best best_scheme (if best==original then trial
                else fun () -> NumS.with_combined_guards trial)
          with NumS.Guard_search_limit msg ->
            raise (NoAnswer (Num_sort, msg, None, expr_loc e)) in
          let elim_extypes = concat_map (!) elim_cells in
          let nice_sb,sb_res,sb,((vs,phi,ty) as typ_sch) = answer chi_id (q,phi_res,sb_chi) in
          let top_names = add_vars vs (VarSet.union (fvs_formula phi) (fvs_typ ty)) in
          let paired_packages = conditional_package_witness ~gamma:!gamma ~name:x ~scheme:typ_sch
              ~body:e ~opened:elim_extypes !paired_openings in
          let test_packages = if paired_packages=[] then [] else
              fixed_test_packages ~gamma:!gamma ~name:x typ_sch elim_extypes tests in
          let e, scopes = annotate_expr_with_scopes q sb sb_chi nice_sb top_names e in
          let packages = package_witnesses q sb scopes elim_extypes in
          let packages = paired_packages @ packages @ test_packages in
          let tests = List.map (annotate_expr q sb sb_chi nice_sb) tests in
          gamma := (x, typ_sch) :: !gamma;
          let ex_items =
            update_new_ex_types q new_ex_types sb_res sb_chi in
          if report then report_value x typ_sch;
          let prov = if defsig <> None then Written else Inferred in
          (match pat_loc with
           | Some lc ->
             ex_items @
               [ILetVal (docu, PVar (x, lc), e, typ_sch, [x, typ_sch],
                         {no_choices with opened = elim_extypes; packages}, prov, loc)]
           | None ->
             ex_items @
               [ILetRecVal (docu, x, e, typ_sch,
                            tests, {no_choices with opened = elim_extypes; packages}, prov, loc)])
        | new_ex_types, LetVal (docu, p, e, defsig, loc) ->
          let avs, sig_vs, sig_cn, t = match defsig with
            | None ->
              let a = fresh_typ_var () in
              let ta = TVar a in
              VarSet.singleton a, [], [], ta
            | Some (vs, phi, t) -> VarSet.empty, vs, phi, t in
          let (bs, exphi, env, p, e, elim_cell, preserve), new_ex_types, (q, phi, sb_chi) =
            solve_item new_ex_types e [] (fun e _ _ erase_bodies ->
                let bs, exphi, env, cn, (p, e), elim_cell, preserve =
                  constr_gen_let ~erase_bodies !gamma p e t in
                let preserve = add_vars preserve
                    (VarSet.union (fvs_typ t)
                       (VarSet.union (fvs_formula sig_cn) (fvs_formula exphi))) in
                let cn = impl sig_cn cn in
                let cn = if sig_vs <> [] then All (vars_of_list sig_vs, cn) else cn in
                let cn = if VarSet.is_empty avs then cn else Ex (avs, cn) in
                cn, preserve, None, (bs, exphi, env, p, e, elim_cell, preserve)) in
          let elim_extypes = !elim_cell in
          (*[* Format.printf "Infer: solved.@\n%!"; *]*)
          (*[* Format.printf
            "Infer: [6] phi=%a@\n%!"
            pr_formula phi; *]*)
          let sb, phi =
            separate_subst ~bvs:preserve ~apply:true q phi in
          (*[* Format.printf
            "Infer: [7] sb=%a@\n%!" pr_subst sb; *]*)
          let res = subst_typ sb t in
          let gvs = VarSet.union (fvs_formula phi) (fvs_typ res) in
          (*[* Format.printf "LetVal: res=%a@ gvs=%a@ phi=%a@\n%!"
            pr_ty res pr_vars gvs pr_formula phi; *]*)
          let gvs = VarSet.elements gvs in
          let nice_sb, (gvs, phi) =
            nice_ans ~fvs:(fvs_typ res) (gvs, phi) in
          (*[* Format.printf
            "Infer: [8] nice_sb=%a@\n%!" pr_hvsubst nice_sb; *]*)
          let sb_raw = sb in
          let sb = hvsubst_sb nice_sb sb in
          let res = hvsubst_typ nice_sb res in
          (*[* Format.printf
            "LetVal: nice@ res=%a@ gvs=%a@\nphi=%a@\nsb=%a@\nexphi=%a@\n%!"
            pr_ty res pr_vars (vars_of_list gvs)
            pr_formula phi pr_subst sb pr_formula exphi; *]*)
          let top_sch = gvs, phi, res in
          let top_names = add_vars gvs (VarSet.union (fvs_formula phi) (fvs_typ res)) in
          let e, scopes = annotate_expr_with_scopes q sb sb_chi nice_sb top_names e in
          let exphi = subst_formula sb exphi in
          (*[* Format.printf
            "Infer: [9] exphi=%a@\n%!"
            pr_formula exphi; *]*)
          let exsb, exphi =
            separate_subst ~bvs:(add_vars gvs preserve) ~apply:true q exphi in
          (*[* Format.printf
            "Infer: [10] exsb=%a@\n%!" pr_subst sb; *]*)
          let exsb = update_sb ~more_sb:exsb sb in
          let ex_items =
            update_new_ex_types q new_ex_types sb sb_chi in
          let more_items = ref [] in
          (*[* Format.printf
            "LetVal: exphi=%a@\nexsb=%a@\n%!" pr_formula exphi
            pr_subst exsb; *]*)
          (* A bound variable holds only for some matches when its type
             names a variable the pattern opens, or the pattern's
             constraint speaks of its type: it is packed into an
             existential type. *)
          let hides (_, res) =
            let res = subst_typ exsb res in
            not (VarSet.is_empty (VarSet.inter bs (fvs_typ res)))
            || snd (prepare_scheme exphi res) <> [] in
          let packed_vars = List.map fst (List.filter hides env) in
          let plain (x, res) =
              let res' = subst_typ exsb res in
              let gvs, phi = prepare_scheme phi res' in
              (*[* Format.printf
                "LetVal: x=%s@ res=%a@ nice res=%a@ gvs=%a@ phi=%a@\n%!"
                x pr_ty res pr_ty res'
                pr_vars gvs pr_formula phi; *]*)
              let typ_sch = VarSet.elements gvs, phi, res' in
              if !inform_toplevel
              then Format.printf
                  "@[<2>val@ %s :@ %a@]@\n%!" x pr_typscheme typ_sch;
              if !inform_toplevel && !time_toplevel
              then (
                let time = Sys.time () in
                Format.printf "(t=%.3fs)@\n" (time -. !ntime);
                ntime := time);
              x, typ_sch in
          let pack (x, res) =
              let res = subst_typ exsb res in
              let item_phi = phi in
              let gvs, phi = prepare_scheme phi res in
              let exvs, exphi = prepare_scheme exphi res in
              (*[* Format.printf
                "Infer: [11] exphi=%a@\n%!"
                pr_formula exphi; *]*)
              let more_sb, exphi =
                separate_subst
                  ~bvs:(VarSet.union exvs gvs) ~apply:true q exphi in
              (*[* Format.printf
                "Infer: [12] more_sb=%a@\n%!" pr_subst sb; *]*)
              let sb = update_sb ~more_sb sb in
              let exvs = VarSet.diff exvs (vars_of_list [delta; delta']) in
              let gvs = VarSet.diff gvs (vars_of_list [delta; delta']) in
              let pvs = VarSet.diff exvs bs in
              let pvs = VarSet.filter (not % q.uni_v) pvs in
              let gvs = VarSet.elements
                  (VarSet.diff gvs (VarSet.diff exvs pvs)) in
              let exvs = VarSet.elements exvs in
              let pvs = VarSet.elements pvs in
              (* The hidden variables come from the pattern unnamed: name
                 them, as [update_new_ex_types] does, so the export can
                 print the existential type. *)
              let hidden = List.filter (fun v -> not (List.mem v pvs)) exvs in
              let nice_ex, (_, exphi) =
                nice_ans ~fvs:(add_vars pvs (fvs_typ res)) (hidden, exphi) in
              let res = hvsubst_typ nice_ex res in
              let exvs = List.map
                  (fun v -> try VarMap.find v nice_ex with Not_found -> v)
                  exvs in
              let ety_id = incr extype_id; !extype_id in
              let ety_n = Extype ety_id in
              let extydec =
                ITypConstr (None, ety_n, List.map var_sort pvs, loc) in
              let pts = List.map
                  (fun v ->
                     try fst (VarMap.find v sb) with Not_found -> TVar v)
                  pvs in
              let extydef = IValConstr
                  (None, ety_n, exvs, exphi, [res], ety_n, pts, Inferred, loc) in
              more_items := extydef :: extydec :: !more_items;
              let ex_sch = exvs, exphi, [res], ety_n, pvs in
              Hashtbl.add sigma (ety_n) ex_sch;
              all_ex_types := (ety_id, loc) :: !all_ex_types;
              (*[* Format.printf "infer-LetVal-ex_types: id=%d@ phi=%a@ ty=%a@\n%!"
                ety_id pr_formula exphi pr_ty res;
              *]*)
              (* Here in [ety] the variables are free, unlike the
                 occurrences in [exphi]. *)
              (* The parameters are the scheme's: generalize them under the
                 constraint the definition puts on them. *)
              let ety = TCons (ety_n, List.map (fun v->TVar v) pvs) in
              let pgvs, pphi = prepare_scheme item_phi ety in
              let gvs = VarSet.elements (add_vars gvs pgvs) in
              let phi = phi @ List.filter (fun a -> not (List.mem a phi)) pphi in
              let typ_sch = gvs, phi, ety in
              if !inform_toplevel
              then Format.printf
                  "@[<2>val@ %s :@ %a@]@\n%!" x pr_typscheme typ_sch;  
              if !inform_toplevel && !time_toplevel
              then (
                let time = Sys.time () in
                Format.printf "(t=%.3fs)@\n" (time -. !ntime);
                ntime := time);
              x, typ_sch in
          let typ_sch_ex xres = if hides xres then pack xres else plain xres in
          let typ_schs = List.map typ_sch_ex env in
          gamma := typ_schs @ !gamma;
          (* A packing binding becomes [let x1, ..., xn = match e with p ->
             Ex1 x1, ..., xn]: the definition itself packs each hidden
             variable into its existential type, so the export and the
             checker see the plain rule for a constructor. *)
          let p, e, top_sch =
            if packed_vars = [] then p, e, top_sch else
              let packed = List.map (fun (x, (_, _, ty)) ->
                  match ty with
                  | TCons ((Extype _ as k), _) when List.mem x packed_vars ->
                    Cons (k, [Var (x, loc)], loc)
                  | _ -> Var (x, loc)) typ_schs in
              let gvs, phi = List.fold_left (fun (gvs, phi) (_, (vs, psi, _)) ->
                  add_vars vs gvs,
                  phi @ List.filter (fun a -> not (List.mem a phi)) psi)
                  (VarSet.empty, []) typ_schs in
              let tys = List.map (fun (_, (_, _, ty)) -> ty) typ_schs in
              let vars = List.map (fun (x, _) -> PVar (x, loc)) typ_schs in
              let p', body, ty = match vars, packed, tys with
                | [v], [b], [ty] -> v, b, ty
                | _ -> PCons (tuple, vars, loc), Cons (tuple, packed, loc),
                       TCons (tuple, tys) in
              p', App (Lam (None, [p, [], body], loc), e, loc),
              (VarSet.elements gvs, phi, ty) in
          let packages =
            if packed_vars = [] then package_witnesses q sb_raw scopes elim_extypes
            else [] in
          let prov = if defsig <> None then Written else Inferred in
          ex_items @ List.rev !more_items
          @ [ILetVal (docu, p, e, top_sch, typ_schs,
                     {no_choices with opened = elim_extypes; packages}, prov, loc)]
  in
  (* A plain alias can reuse a checked greatest or folded cycle scheme, including
     through other aliases. Match the scheme itself to respect shadowing. *)
  let reusable_cycle_schemes = ref [] in
  let item_name_of_pat p =
    let rec collect acc = function
      | PVar (x, _) -> x :: acc
      | PAnd (p1, p2, _) -> collect (collect acc p2) p1
      | PCons (_, ps, _) -> List.fold_right (fun p acc -> collect acc p) ps acc
      | Zero | One _ -> acc in
    match collect [] p with [] -> "_" | xs -> String.concat "," xs in
  let infer source remaining =
    if Trace.enabled () then (match snd source with
      | LetRecVal (_, x, _, _, _, _) -> Trace.item x
      | LetVal (_, PVar (x, _), _, _, _) -> Trace.item x
      | LetVal (_, p, _, _, _) -> Trace.item (item_name_of_pat p)
      | TypConstr _ | PrimTyp _ | ValConstr _ | PrimVal _ -> ());
    match source with
    | [], LetRecVal (docu,x,(Cons (tag,args,lc) as e),written,tests,loc) when signature_target written=None ->
      let install env scheme =
        (* direct_cycle has checked that every child is this same binding. *)
        let body = Cons (tag,List.map (function Var (v,l) -> Var (v,l) | _ -> assert false) args,lc) in
        (* Each field opens the scheme at its own indices. *)
        let uses = match scheme with
          | vs,phi,TCons (_,ts) ->
            (try
               let _,cphi,fields,_,params = freshen_cns_scheme (Hashtbl.find sigma tag) in
               let to_scheme = List.fold_left2 (fun sb v t -> VarMap.add v (t,lc) sb)
                   VarMap.empty params ts in
               let fold_w = fold_witnesses scheme ~params ~guard:cphi ~fields lc in
               List.concat (List.map2 (fun arg field -> match arg,field with
                   | Var (v,l),TCons (_,us) ->
                     let w = match fold_w with
                       | Some _ as w -> w
                       | None ->
                         opening_witnesses ~premise:phi ~outer:vs scheme
                           (List.map (subst_typ to_scheme) us) l in
                     (match w with Some w -> [(v,l),w] | None -> [])
                   | _ -> []) args fields)
             with Not_found | Invalid_argument _ -> [])
          | _ -> [] in
        gamma := (x,scheme)::env;
        report_value x scheme;
        let prov = if written <> None then Written else Inferred in
        [ILetRecVal (docu,x,body,scheme,[],{no_choices with uses},prov,loc)] in
      (match direct_cycle x e,written with
       | None,_ -> infer_item None source
       | Some (name,params,guard,fields),Some scheme ->
         if tests=[] && written_cycle name params guard fields scheme loc then install !gamma scheme
         else infer_item None source
       | Some (name,params,guard,fields),None ->
         let ty = TCons (name,List.map (fun v -> TVar v) params) in
         let empty () = raise (NoAnswer (Num_sort,
             "No index satisfies every unfolding of this recursive constructor value",None,lc)) in
         let on = Strategy.on in
         match if on Strategy.cycle_affine then NumS.affine_cycle_guard ~params ~guard ~fields loc
           else NumS.Outside_directions with
         | NumS.Empty_cycle -> empty ()
         | NumS.Cycle_guard domain -> infer_item (Some (NumS.formula_of_sort domain,ty)) source
         | NumS.Outside_directions ->
         if tests<>[] then infer_item None source else
         let exact = match if on Strategy.cycle_planar
             then NumS.exact_planar_cycle_guard ~params ~guard ~fields loc else None with
           | Some domain -> NumS.Cycle_guard domain
           | None -> if on Strategy.cycle_word then NumS.word_cycle_guard ~params ~guard ~fields loc
             else NumS.Outside_directions in
         match exact with
         | NumS.Empty_cycle -> empty ()
         | NumS.Cycle_guard exact ->
           let phi = NumS.formula_of_sort exact in
           let vs = VarSet.elements (VarSet.union (fvs_typ ty) (fvs_formula phi)) in
           let sb,(vs,phi) = nice_ans ~fvs:(fvs_typ ty) (vs,phi) in
           let scheme = vs,phi,hvsubst_typ sb ty in
           reusable_cycle_schemes := scheme :: !reusable_cycle_schemes;
           install !gamma scheme
         | NumS.Outside_directions ->
         let spectral = if on Strategy.cycle_spectral
           then NumS.spectral_cycle_guard ~params ~guard ~fields loc else None in
         let demands = cycle_callers x name params remaining in
         if spectral=None && demands=[] then infer_item None source else
         let env = !gamma and packages = !all_ex_types in
         let previous =
           try Right (infer_item ~report:false None source)
           with (NoAnswer _ | Contradiction _) as error ->
             gamma := env; all_ex_types := packages; Left error in
         let publish scheme =
           let improve ((current,_) as result) = function
             | None -> result
             | Some (bounds,future) ->
               let domain = match current with
                 | None -> Some (guard @ bounds @ future)
                 | Some old -> join_cycle_scheme ~name ~params ~fields ~guard ~bounds ~future old loc in
               match domain with None -> result | Some domain ->
                 let phi = NumS.formula_of_sort domain in
                 let vs = VarSet.elements (VarSet.union (fvs_typ ty) (fvs_formula phi)) in
                 let sb,(vs,phi) = nice_ans ~fvs:(fvs_typ ty) (vs,phi) in
                 Some (vs,phi,hvsubst_typ sb ty),true in
           let current,changed = improve (scheme,false) spectral in
           let covered = demands=[] || match current with None -> false | Some sch ->
               covers_cycle_callers name params demands sch loc in
           let caller = if covered || not (on Strategy.cycle_caller) then None else
               match NumS.caller_cycle_guard ~params ~guard ~fields ~demands loc with
               | None -> None | Some extra -> Some ([],extra) in
           let current,changed = improve (current,changed) caller in
           let covered = covered || match caller,current with
             | Some _,Some sch -> covers_cycle_callers name params demands sch loc
             | _ -> false in
           let folded = if covered || not (on Strategy.cycle_folded) then None else
               NumS.folded_caller_guard ~params ~guard ~fields ~demands loc in
           let result = match folded with
             | None -> current,changed
             | Some domain ->
               let phi = NumS.formula_of_sort domain in
               let vs = VarSet.elements (VarSet.union (fvs_typ ty) (fvs_formula phi)) in
               let sb,(vs,phi) = nice_ans ~fvs:(fvs_typ ty) (vs,phi) in
               let proposed = vs,phi,hvsubst_typ sb ty in
               (match current with
                | Some earlier when not (covers_numeric_alias proposed earlier loc) -> current,changed
                | _ -> reusable_cycle_schemes := proposed :: !reusable_cycle_schemes; Some proposed,true) in
           match result,previous with
           | (Some s,true),_ -> install env s
           | _,Right items -> report_value x (List.assoc x !gamma); items
           | _,Left error -> raise error in
         (match previous with
          | Left _ -> publish None
          | Right [ILetRecVal (_,_,_,old,_,_,_,_)] -> publish (Some old)
          | Right items -> report_value x (List.assoc x !gamma); items))
    | [], LetVal (docu,(PVar (x,_) as pat),Var (y,lc),written,loc) ->
      let env = !gamma in
      let install ?witness scheme =
        gamma := (x,scheme)::env;
        report_value x scheme;
        let uses = match witness with None -> [] | Some w -> [(y,lc),w] in
        let prov = if written <> None then Written else Inferred in
        [ILetVal (docu,pat,Var (y,lc),scheme,[x,scheme],{no_choices with uses},prov,loc)] in
      (match (try Some (List.assoc y env) with Not_found -> None),written with
       | Some old,Some s when covers_numeric_alias old s loc ->
         let witness = match s,old with
           | (svs,sphi,TCons (_,us)),_ ->
             (try opening_witnesses ~premise:sphi ~outer:svs old us lc
              with Not_found -> None)
           | _ -> None in
         install ?witness s
       | Some old,None when (List.memq old !reusable_cycle_schemes || has_folded_domain old loc)
                            && Strategy.on Strategy.alias_reuse ->
         install ?witness:(identity_witnesses old) old
       | Some old,None ->
         let packages = !all_ex_types in
         let reuse () =
            (* The variable already has this scheme, even if re-eliminating
               its constraints did not produce a printable answer. *)
            all_ex_types := packages;
            install old in
         (try infer_item None source with
          | NoAnswer _ when Strategy.on Strategy.alias_reuse -> reuse ()
          | Failure msg when msg="int_of_big_int" && Strategy.on Strategy.alias_reuse -> reuse ())
       | _ -> infer_item None source)
    | _ -> infer_item None source in
  let rec infer_items acc = function
    | [] -> List.rev acc
    | source::rest ->
      let items =
        try infer source rest with Not_found ->
          let backtrace = Printexc.get_raw_backtrace () in
          let name, loc = match snd source with
            | LetRecVal (_, x, _, _, _, loc)
            | PrimVal (_, x, _, _, loc) -> x, loc
            | LetVal (_, p, _, _, loc) -> item_name_of_pat p, loc
            | TypConstr (_, tag, _, loc)
            | PrimTyp (_, tag, _, _, loc)
            | ValConstr (_, tag, _, _, _, _, _, loc) -> cns_str tag, loc in
          raise (Internal_inference_error (name, loc, backtrace)) in
      infer_items (List.rev_append items acc) rest in
  let items = infer_items [] prog in
  if !time_toplevel
  then Format.printf "@\nTotal time %.3fs@\n" (Sys.time () -. start_time);
  List.rev !gamma, items


(** {2 Normalization} *)

type branch = Terms.formula * Terms.formula

let rec remove_qns = function
  | All (_, cn) | Ex (_, cn) -> remove_qns cn
  | A _ as cn -> cn
  | And cns -> And (List.map remove_qns cns)
  | Or (b0, disjs, cn) ->
    Or (b0, List.map
          (fun (bs, c_cn, d, tr) -> bs, remove_qns c_cn, d, tr) disjs,
        remove_qns cn)
  | Impl (prem, concl) -> Impl (prem, remove_qns concl)

let prenexize cn =
  let quant = Hashtbl.create 64 in
  let upward = Hashtbl.create 64 in
  let univars = Hashtbl.create 32 in
  let allvars = Hashtbl.create 64 in
  let parent_param = Hashtbl.create 32 in
  let same_as v1 v2 =
    if Hashtbl.mem quant v1
    then (
      Hashtbl.replace parent_param v2 v1;
      let q_id = Hashtbl.find quant v1 in
      Hashtbl.replace quant v2 q_id;
      if Hashtbl.mem univars v1
      then Hashtbl.replace univars v2 (Hashtbl.find univars v1)
      else Hashtbl.remove univars v2)
    else if Hashtbl.mem quant v2
    then (
      Hashtbl.replace parent_param v1 v2;
      let q_id = Hashtbl.find quant v2 in
      Hashtbl.replace quant v1 q_id;
      if Hashtbl.mem univars v2
      then Hashtbl.replace univars v1 (Hashtbl.find univars v2)
      else Hashtbl.remove univars v1)
    else (
      (*[* Format.printf "same_as: unknown vars %s, %s@\n%!"
        (var_str v1) (var_str v2); *]*)
      assert false) in
  let cmp_v v1 v2 =
    let par1 = try Hashtbl.find parent_param v1 with Not_found -> v1
    and par2 = try Hashtbl.find parent_param v2 with Not_found -> v2 in
    if par1 = par2 then Same_params
    else
      try
        let id1 = Hashtbl.find quant v1
        and id2 = Hashtbl.find quant v2 in
        if id1 < id2 then Left_of
        else if id1 = id2 then Same_quant
        else Right_of
      with Not_found ->
        let c1 = not (Hashtbl.mem allvars v1)
        and c2 = not (Hashtbl.mem allvars v2) in
        if c1 && c2 then Same_quant
        else if c1 then Right_of
        else if c2 then Left_of
        else (
          (*[* Format.printf "cmp_v: unknown vars %s, %s@\n%!"
            (var_str v1) (var_str v2); *]*)
          assert false) in
  let uni_v v =
    try Hashtbl.find univars v with Not_found -> false in
  let upward_of v1 v2 =
    try Hashtbl.find upward (v1, v2) with Not_found -> false in
  let current_id = ref 0
  (*[* and current_vars = ref VarSet.empty *]*)
  and change = ref true and at_uni = ref true in
  let q_add_vars upvs vs =
    if !at_uni then VarSet.iter (fun v -> Hashtbl.add univars v true) vs;
    let v_id = !current_id in
    VarSet.iter (fun v ->
        Hashtbl.add quant v v_id; Hashtbl.add allvars v ();
        VarSet.iter (fun up -> Hashtbl.add upward (up, v) true)
          upvs)
      vs;
    (*[* current_vars := VarSet.union !current_vars vs; *]*)
    change := true in
  let alternate () =
    (*[* Format.printf "alternate: %s.%a@\n%!" (if !at_uni then "∀" else "∃")
      pr_vars !current_vars;
    current_vars := VarSet.empty;
    *]*)
    incr current_id;
    change := false; at_uni := not !at_uni in
  let rec aux upvs = function
    | (All (vs, cn) | Ex (vs, cn))
      when VarSet.is_empty vs ->
      aux upvs cn
    | (All (vs, cn) | Ex (vs, cn))
      when Hashtbl.mem allvars (VarSet.choose vs) ->
      aux (VarSet.union vs upvs) cn
    | All (vs, cn) when !at_uni ->
      q_add_vars upvs vs; aux upvs cn
    | Ex (vs, cn) when not !at_uni -> q_add_vars upvs vs; aux upvs cn
    | (All _ | Ex _ | A _) -> ()
    | And cns -> List.iter (aux upvs) cns
    | Or (v, disjs, subcn) ->
      let skip = Hashtbl.mem allvars v in
      if not skip && !at_uni then q_add_vars upvs (VarSet.singleton v);
      let upvs = List.fold_left
          (fun acc (bs, cn, prem, tr) ->
             aux upvs cn;
             if not skip && !at_uni then q_add_vars upvs bs;
          VarSet.union bs acc)
          (VarSet.add v upvs) disjs in
      if skip || !at_uni then aux upvs subcn
    | Impl (prem, concl) -> aux upvs concl in
  let rec loop () =
    alternate (); aux VarSet.empty cn; if !change then loop () in
  (* Start the prefix from existential quantifiers. *)
  loop ();
  (*[* Format.printf "prenexize: done@\n%!"; *]*)
  {cmp_v; uni_v; same_as; upward_of; b_renaming = (fun _ -> VarMap.empty)},
  remove_qns cn

type 'a guarded_br = {
  guard_cnj : formula;
  prem : formula;
  concl : 'a
}

(* FIXME: needs a rewrite or better description. *)
let normalize q cn =
  let unify ?sb cnj = solve ~use_quants:false ?sb q cnj in
  (* Predicate variables for invariants of recursive definitions (some
     positive occs of unary pred vars are for postconditions). *)
  let chi_rec = Hashtbl.create 2 in
  let collect_chi_rec prem = List.iter
      (function PredVarU (i, _, _) -> Hashtbl.replace chi_rec i ()
              | _ -> ()) prem in
  (* From unary predicate variable to the existential type of its
     result (if any). *)
  let chi_exty = Hashtbl.create 2 in
  (* Inverse of [chi_exty]. *)
  let exty_res_chi = Hashtbl.create 2 in
  (* Existential type compatible with the variable. *)
  let v_exty = Hashtbl.create 8 in
  (* A function returning a package can itself be passed to a function.
     NotEx tests the outer constructor of its argument. *)
  let head_exty = Hashtbl.create 8 in
  let record_package v i =
    Hashtbl.replace v_exty v i;
    Hashtbl.replace head_exty v i in
  let v_chi = Hashtbl.create 8 in
  (* Raises [Contradiction] *)
  let simplify_brs = List.map
      (fun {guard_cnj; prem; concl} ->
         (*[* Format.printf
           "simplify_brs:@\nguard_cnj=%a@\nprem=%a@\nconcl=%a@\n%!"
           pr_formula guard_cnj pr_formula prem pr_formula concl; *]*)
         if concl=[] ||
            List.exists (function CFalse _ -> true | _ -> false) concl
         then prem, concl
         else
           (* 1 *)
           let dead, sb =
             try false, (unify (guard_cnj @ prem @ concl)).cnj_typ
             with Contradiction _ as e ->
               if !nodeadcode then (deadcode_flag := true; raise e)
               else true, VarMap.empty in
           let {cnj_typ=concl_typ; cnj_num=concl_num; cnj_so=concl_so} =
             unify concl in
           (*[* Format.printf "simplify_brs: passed unify@\n%!"; *]*)
           (* FIXME: only filter out if known to hold *)
           let concl_so = List.filter
               (function NotEx _ -> false
                       | _ -> true) concl_so in
           (* 2 *)
           VarMap.iter (fun v (t, _) ->
               (match t with
                | TCons (Extype i, _) -> Hashtbl.replace head_exty v i
                | _ -> ());
               match return_type t with
               | TCons (Extype i, _) when not (Hashtbl.mem v_exty v) ->
                 (*[* Format.printf
                   "dsj-chi-exty: [2] v=%s i=%d@\n%!"
                   (var_str v) i; *]*)
                 Hashtbl.add v_exty v i
               | _ -> ())
             sb;
           (* 3 *)
           (* A contradictory branch under -allow_dead_code leaves [sb] empty;
              skip publishing its packages into the shared [v_exty] table so an
              unreachable arm cannot poison an enclosing live binding. *)
           if not dead then
             List.iter
               (function
                 | RetType (t, TVar a, _) ->
                   let i =
                     try Hashtbl.find v_exty a
                     with Not_found -> assert false in
                   (*[* Format.printf
                     "dsj-chi-exty: [3] t=%a a=%s i=%d@\n%!"
                     pr_ty t (var_str a) i; *]*)
                   (match return_type t with
                    | TVar v -> record_package v i
                    | _ -> assert false);
                   (match return_type (subst_typ sb t) with
                    | TVar v -> record_package v i
                    | _ -> assert false)
                 | _ -> ()) concl;
           (* 4 *)
           List.iter
             (function
               | PredVarU (i, TVar b, _)
                 when Hashtbl.mem chi_rec i && not (Hashtbl.mem v_chi b) ->
                 (*[* Format.printf
                   "dsj-chi-exty: [4] b=%s i=%d@\n%!"
                   (var_str b) i; *]*)
                 Hashtbl.add v_chi b i
               (* | NotEx _ -> assert false *)
               | _ -> ()) (prem @ concl);
           (* 5 *)
           VarMap.iter (fun v (t, _) ->
               match return_type t with
               | TVar w when Hashtbl.mem v_chi v &&
                             not (Hashtbl.mem v_chi w)->
                 (*[* Format.printf
                   "dsj-chi-exty: [5] v=%s w=%s i=%d@\n%!"
                   (var_str v) (var_str w) (Hashtbl.find v_chi v); *]*)
                 Hashtbl.add v_chi w (Hashtbl.find v_chi v)
               | _ -> ())
             sb;
           (* 6 *)
           Hashtbl.iter
             (fun b i ->
                if Hashtbl.mem v_exty b &&
                   not (Hashtbl.mem chi_exty i)
                then (
                  (*[* Format.printf
                    "dsj-chi-exty: [6] b=%s i=%d->j=%d@\n%!"
                    (var_str b) i (Hashtbl.find v_exty b); *]*)
                  let exty = Hashtbl.find v_exty b in
                  Hashtbl.add exty_res_chi exty i;
                  Hashtbl.add chi_exty i exty))
             v_chi;
           (* 7 *)
           Hashtbl.iter
             (fun b i ->
                if Hashtbl.mem chi_exty i &&
                   not (Hashtbl.mem v_exty b)
                then (
                  (*[* Format.printf
                    "dsj-chi-exty: [7] b=%s i=%d->j=%d@\n%!"
                    (var_str b) i (Hashtbl.find chi_exty i); *]*)
                  record_package b (Hashtbl.find chi_exty i)))
             v_chi;
           prem,
           (* TODO: keep [sep_formula] *)
           to_formula concl_typ @
             NumS.formula_of_sort concl_num @ concl_so) in
  (* Produces: a formula, formula-constraint pairs,
     disjuncts list list. *)
  let rec flat_and = function
    | A cns -> cns, [], []
    | And cns ->
      let cnj, impls, dsjs = split3 (List.map flat_and cns) in
      let cnj = List.concat cnj
      and impls = List.concat impls
      and dsjs = List.concat dsjs in
      cnj, impls, dsjs
    | Impl ([], concl) -> flat_and concl
    | Impl (prem, concl) ->
      collect_chi_rec prem; [], [prem, concl], []
    | Or (_, disjs, cn) ->
      [], [], [disjs, cn]      
    | All _ | Ex _ -> assert false in
  (* Produces: normal branches and disjunction branches.
     Normal branch: guard formula (conclusions sharing the premise),
     premise formula, local conclusion formula.
     Disjunction branch: premise formula, guard formula,
     constraint-trigger pairs. *)
  let rec flat_cn prem guard_cnj cn =
    let cnj, impls, dsjs = flat_and cn in
    let guard_cnj = cnj @ guard_cnj in
    let br0 = {guard_cnj; prem; concl=cnj} in
    let dsj_brs1 = List.map
        (fun dsjs ->
           {prem; guard_cnj; concl=dsjs}) dsjs in
    let brs, dsj_brs2 = List.split
        (List.map
           (fun (more_prem, concl) ->
              let more_prem = List.filter
                  (function
                    | Eqty (t1, t2, _) when t1=t2 -> false
                    | a -> not (List.exists (eq_atom a) cnj
                                || List.exists (eq_atom a) guard_cnj))
                  more_prem in
              flat_cn
                (more_prem @ prem) guard_cnj concl)
           impls) in
    br0 :: List.concat brs, List.concat (dsj_brs1 :: dsj_brs2) in
  (* Produces: guard formula, and a list of: a disjunct constraint,
     flat_cn result of the constraint (the [sol] part), a trigger. *)
  let flat_dsj {prem=more_prem; guard_cnj; concl=(disjs, e_dsj)} =
    let e_impls, e_disjs = flat_cn more_prem guard_cnj e_dsj in
    guard_cnj, List.map
      (fun (bs, cn, prem, trigger) ->
         let c_impls, c_disj = flat_cn more_prem guard_cnj cn in
         assert (c_disj = []);
         cn, c_impls, prem, trigger)
      disjs,
    e_impls, e_disjs in
  let check_chi_exty =
    VarMap.for_all
      (fun v -> function
        | (TCons (cn, _), _) when Hashtbl.mem v_exty v ->
          (*[* Format.printf "dsj-test: ex case =%s v=%s v_chi=%d@\n%!"
            (cns_str cn) (var_str v) (Hashtbl.find v_exty v); *]*)
          cn = Extype (Hashtbl.find v_exty v)
        | _ -> true) in
  (* Takes the result of [flat_dsj], returns the [sol] part of one
     of the disjuncts as Left (calls trigger first), or the filtered
     disjuncts as Right. *)
  let solve_dsj forced (guard_cnj, dsjs, e_impls, e_disjs) =
    let sb =
      (* TODO: optimize by precomputing unifiers for guard_cnj and
         e_cnj separately, before calling [solve_dsj]. *)
      try (unify guard_cnj).cnj_typ
      with Contradiction _ as e ->
        if !nodeadcode then (deadcode_flag := true; raise e)
        else VarMap.empty in
    (*[* Format.printf "dsj-checking: init #dsjs=%d@ sb=%a@\n%!"
      (List.length dsjs) pr_subst sb; *]*)
    let first_exn = ref None in
    let check_dsj (cn, c_impls, prem, trigger) =
      (*[* Format.printf "dsj-test: starting case.@\n%!"; *]*)
      try
        let sb = (unify ~sb prem).cnj_typ in
        List.for_all
          (fun {guard_cnj; prem; concl} ->
             List.exists (function CFalse _ -> true | _ -> false) concl
             || (
               (*[* Format.printf "dsj-test: br@ prem=%a@ concl=%a@\n%!"
                 pr_formula prem pr_formula concl; *]*)
               try
                 let {cnj_typ=sb'; cnj_so=so; _} =
                   unify ~sb (guard_cnj @ prem @ concl) in
                 (*[* Format.printf "dsj-test: br@ sb'=%a@\n%!"
                   pr_subst sb'; *]*)
                 List.iter
                   (function
                     | NotEx (TCons (Extype _, _) as t, loc) ->
                       raise (Contradiction
                                (Type_sort, "Should not be existential",
                                 Some (t, t), loc))        
                     | NotEx (TVar v as t, loc) when Hashtbl.mem head_exty v ->
                       let st =
                         TCons (Extype (Hashtbl.find head_exty v), []) in
                       raise (Contradiction
                                (Type_sort, "Should not be existential",
                                 Some (t, st), loc))
                     | _ -> ())
                   so;
                 (*[* let res = *]*) check_chi_exty sb' (*[* in
                  Format.printf
                   "tested disjunct! branch above, res=%b@\n%!"
                   res; res *]*)
               with Contradiction _ as e ->
                 (*[* Format.printf
                   "test rejected a disjunct! branch above@\nexn=%a@\n%!"
                   pr_exception e; *]*)
                 if !nodeadcode then (deadcode_flag := true; raise e)
                 else false)
          ) c_impls
      with Contradiction _ as e ->
        (*[* Format.printf "test rejected a disjunct!@\nr-cn=%a@\nexn=%a@\n%!"
          pr_cnstrnt cn pr_exception e; *]*)
        if !first_exn = None then first_exn := Some e;
        false in
    let dsjs = List.filter check_dsj dsjs in
    (*[* Format.printf "checking: result #dsjs=%d; #e_disjs=%d@\n%!"
      (List.length dsjs) (List.length e_disjs); *]*)
    match dsjs with
    | [] ->
      (*[* Format.printf "checking-Or: none passes@\n%!"; *]*)
      (match !first_exn with
       | Some e -> raise e
       | None ->
         raise
           (Report_toplevel
              ("No valid disjunct, check existential type use",
               Some (formula_loc guard_cnj))))
    | [cn, c_impls, prem, trigger] ->
      (*[* Format.printf "dsj-test: selected\n%a@\n%!"
        pr_cnstrnt cn; *]*)
      forced := false; trigger ();
      Left (guard_cnj, c_impls, prem, e_impls, e_disjs)
    | (cn, c_impls, prem, trigger)::_ when !forced ->
      (*[* Format.printf "dsj-test: forced selected\n%a@\n%!"
        pr_cnstrnt cn; *]*)
      forced := false; trigger ();
      Left (guard_cnj, c_impls, prem, e_impls, e_disjs)
    | _ ->
      Right (guard_cnj, dsjs, e_impls, e_disjs) in
  let concat_brs more_brs =
    List.fold_left
      (fun (brs, dsj_brs) (guard_cnj, c_impls, more_prem, e_impls, e_disjs) ->
         let more_brs =
           c_impls @ List.map
               (fun {guard_cnj; prem; concl} ->
                  {guard_cnj; prem = more_prem @ prem; concl}) e_impls in
         more_brs @ brs,
         List.map (fun ({prem; guard_cnj; concl}) ->
             {prem = more_prem @ prem; guard_cnj; concl})
           e_disjs @ dsj_brs)
      ([], []) more_brs in
  let prepare_brs (brs, dsjs) =
    let dsjs = List.map flat_dsj dsjs in
    let brs = simplify_brs brs in
    brs, dsjs in
  let rec loop (brs, dsj_brs) =
    (*[* Format.printf
      "normalize-loop: init #brs=%d #dsj_brs=%d@\n%!"
      (List.length brs) (List.length dsj_brs);
    *]*)
    let more_brs, dsj_brs = partition_map (solve_dsj (ref false)) dsj_brs in
    (*[* if more_brs = [] then Format.printf
      "normalize-loop: forcing #dsj_brs'=%d@\n%!" (List.length dsj_brs);
    *]*)
    let more_brs, dsj_brs =
      if more_brs = [] then partition_map (solve_dsj (ref true)) dsj_brs
      else more_brs, dsj_brs in
    let more_brs, more_dsj = prepare_brs (concat_brs more_brs) in
    let dsj_brs =
      more_dsj @ dsj_brs in
    (*[* Format.printf
      "normalize-loop: completed #brs=%d #dsj_brs=%d \
       brs=@\n%a@\nmore_brs=@\n%a@\n%!"
      (List.length brs) (List.length dsj_brs) pr_brs brs pr_brs more_brs;
    *]*)
    if more_brs = [] || dsj_brs = [] then more_brs @ brs, dsj_brs
    else loop (more_brs @ brs, dsj_brs) in
  let sol0 = flat_cn [] [] cn in
  let brs, dsj_brs = loop (prepare_brs sol0) in
  assert (dsj_brs = []);
  (*[* Format.printf "normalize: done@\n%!"; *]*)
  exty_res_chi, brs

let vs_hist_alien_term increase = function
  | Num_term t -> NumDefs.iter_term_vars increase t
  | Order_term t -> OrderDefs.iter_term_vars increase t

let vs_hist_typ increase =
  typ_fold {(typ_make_fold (fun _ _ -> ()) ())
            with fold_tvar = (fun v -> increase v);
                 fold_alien = vs_hist_alien_term increase}

let vs_hist_alien_atom increase = function
    | Num_atom a -> NumDefs.iter_terms
                      (NumDefs.iter_term_vars increase) a
    | Order_atom a -> OrderDefs.iter_terms
                      (OrderDefs.iter_term_vars increase) a

let vs_hist_atom increase = function
  | Eqty (t1, t2, _) ->
    vs_hist_typ increase t1; vs_hist_typ increase t2
  | CFalse _ -> ()
  | PredVarU (_, t, _) -> vs_hist_typ increase t
  | PredVarB (_, t1, t2, _) ->
    vs_hist_typ increase t1; vs_hist_typ increase t2
  | NotEx (t, _) -> vs_hist_typ increase t
  | RetType (t1, t2, _) ->
    vs_hist_typ increase t1; vs_hist_typ increase t2
  | Terms.A a -> vs_hist_alien_atom increase a

let vs_hist_sb increase sb =
  List.iter (fun (v,(t,_)) -> increase v; vs_hist_typ increase t) sb

let simplify preserve q brs =
  (* Prune "implies true" branches. *)
  let brs = List.filter
      (function _, [] -> false | _ -> true) brs in
  (* Predicate variables for invariants of recursive definitions (some
     positive occs of unary pred vars are for postconditions). *)
  let chi_rec = Hashtbl.create 2 in
  let collect_chi_rec (prem, _) = List.iter
      (function PredVarU (i, _, _) -> Hashtbl.replace chi_rec i ()
              | _ -> ()) prem in
  List.iter collect_chi_rec brs;
  (* Prune uninformative variables. *)
  let ht = Hashtbl.create 255 in
  let increase v =
    try
      let n = Hashtbl.find ht v in
      Hashtbl.replace ht v (n+1)
    with Not_found -> Hashtbl.add ht v 1 in
  let count v =
    try Hashtbl.find ht v with Not_found -> 0 in
  List.iter
    (fun (prem,concl) ->
       List.iter (vs_hist_atom increase) prem;
       List.iter (vs_hist_atom increase) concl)
    brs;
  let redundant_atom in_prem = function
    | Eqty (TVar v, _, _)
    | Eqty (_, TVar v, _) ->
      not (VarSet.mem v preserve) && count v = 1
      && (in_prem || not (q.uni_v v))       (* FIXME: use cmp_v? *)
    | _ -> false in                         (* FIXME: check other sorts? *)
  let nonred_pr_atom a = not (redundant_atom true a) in
  let nonred_atom a = not (redundant_atom false a) in
  (* FIXME: should we identify the same nonrecursive_branch branches as
     Invariants.solve? *)
  let is_nonrec prem concl =
    not (List.exists (function
        | PredVarU (i, _, _) -> Hashtbl.mem chi_rec i
        | _ -> false) concl) &&
    not (List.exists (function
        | PredVarB (i, _, _, _) -> true(* Hashtbl.mem chiK_res i *)
        | _ -> false) prem) in
  let brs = List.map
      (fun (prem,concl) ->
         List.filter nonred_pr_atom prem,
         List.filter nonred_atom concl)
      brs in
  (* Merge branches with the same premise. Optionally,
     do not merge branches when
     one is non-recursive and the other is recursive. *)
  (* Roughly like [map_reduce (@) [] brs] *)
  let equiv cnj1 cnj2 =
    try
      let {cnj_typ=c1_ty; cnj_num=c1_num; cnj_so=c1_so} =
        unify ~use_quants:false q cnj1 in
      let {cnj_typ=c2_ty; cnj_num=c2_num; cnj_so=c2_so} =
        unify ~use_quants:false q cnj2 in
      (* TODO: use [Terms.subformula], [NumS.equivalent] etc. instead? *)
      let c1_ty = List.map
          (fun (v,(t,_)) -> v,t) (varmap_to_assoc c1_ty)
      and c2_ty = List.map
          (fun (v,(t,_)) -> v,t) (varmap_to_assoc c2_ty)
      and c1_num = NumDefs.replace_loc dummy_loc c1_num
      and c2_num = NumDefs.replace_loc dummy_loc c2_num
      and c1_so = replace_loc dummy_loc c1_so
      and c2_so = replace_loc dummy_loc c2_so in
      let res =
        List.sort compare c1_ty = List.sort compare c2_ty &&
        (* NumS.equivalent q c1_num c2_num && *)
        List.sort compare c1_num = List.sort compare c2_num &&
        List.sort compare c1_so = List.sort compare c2_so in
      (*[* Format.printf
        "simplify: equiv? res=%b ty=%b num=%b so=%b@\nc1=%a@\nc2=%a@\n%!"
        res (List.sort compare c1_ty = List.sort compare c2_ty)
        (* (NumS.equivalent q c1_num c2_num)  *)
        (List.sort compare c1_num = List.sort compare c2_num)
        (List.sort compare c1_so = List.sort compare c2_so)
        pr_formula cnj1 pr_formula cnj2; *]*)
      res
    with Contradiction _ -> false in
  let rec meet nonrecursive_branch prem concl = function
    | [] -> raise Not_found
    | (prem2, concl2 as br) :: brs ->
      let nonrec2 = is_nonrec prem2 concl2 in
      if (nonrecursive_branch=nonrec2 || !merge_rec_nonrec) && equiv prem prem2
      then (prem, concl @ concl2) :: brs
      else br :: meet nonrecursive_branch prem concl brs in
  let rec merge acc = function
    | [] -> List.rev acc
    | (prem, concl as br) :: brs ->
      try merge acc (meet (is_nonrec prem concl) prem concl brs)
      with Not_found -> merge (br::acc) brs in
  let brs = merge [] brs in
  (*[* Format.printf
    "simplify: ended phase 1; start solving RetType. brs=@\n%a@\n%!"
    pr_brs brs; *]*)
  let retypes, brs = fold_map
      (fun retypes (prem, concl) ->
         let concl = solve ~use_quants:false q concl in
         let more, cnj_so = partition_map
           (function
             | RetType (TVar v1, t2, lc) -> Left (v1, t2, lc)
             | RetType _ -> assert false
             | a -> Right a)
           concl.cnj_so in
         more @ retypes, (prem, {concl with cnj_so}))
      [] brs in
  let brs = List.map
      (fun (prem, concl) ->
         let more = map_some
           (fun (v1, t2, lc2) ->
             try
               let t1, lc1 = VarMap.find v1 concl.cnj_typ in
               let t1 = return_type t1 in
               Some (Eqty (t1, t2, loc_union lc1 lc2))
             with Not_found -> None)
           retypes in
         prem, more @ unsep_formulas concl)
      brs in
  List.stable_sort
    (fun (prem1,_) (prem2,_) -> List.length prem1 - List.length prem2)
    brs

(** {2 Postprocessing and printing} *)

let reset_state () =
  Hashtbl.clear phantom_enumeration;
  Hashtbl.clear phantom_enumeration_arg;
  package_openings := [];
  fresh_expr_var_id := 0; fresh_chi_id := 0
