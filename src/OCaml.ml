(** Reading and generating OCaml code/interface for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)

let drop_assert_false = ref true

open Defs
open Terms
open Format
open Aux

let altsyn = ref false

(* Locally abstract types and concrete type constructors share OCaml's
   namespace. Map a, a', ... to the successive available names in that
   sequence so an escape cannot collide with another binder. *)
let concrete_names = ref Strings.empty

let local_type_name name =
  let rec available name =
    if Strings.mem name !concrete_names then available (name ^ "'") else name in
  let rec escape name =
    let n = String.length name in
    if n > 0 && name.[n-1] = '\'' then
      available (escape (String.sub name 0 (n-1)) ^ "'")
    else available name in
  escape name

(* A neat hack: the [VId] variables should only be those existential
   variables that have not been, and should not be, generalized. *)
let pr_tyvar ppf v =
  match v with
  | VNam _ ->
    if !altsyn then fprintf ppf "'%s" (var_str v)
    else if var_sort v = Type_sort then pp_print_string ppf (local_type_name (var_str v))
    else pp_print_string ppf (var_str v)
  | VId _ ->
    assert (not !altsyn);
    fprintf ppf "_"

let type_name c =
  let s = cns_str c in
  match String.rindex_opt s '.' with
  | None -> String.uncapitalize_ascii s
  | Some i ->
    String.sub s 0 (i + 1)
    ^ String.uncapitalize_ascii (String.sub s (i + 1) (String.length s - i - 1))

let pr_tycns ppf c = pp_print_string ppf (type_name c)

let rec pr_ty ppf = function
  | TVar v -> pr_tyvar ppf v
  | TCons (CNam "Tuple", []) -> fprintf ppf "unit"
  | TCons (c, []) -> pr_tycns ppf c
  | TCons (CNam "Tuple", exps) ->
    fprintf ppf "@[<2>(%a)@]" (pr_some_tys " *") exps
  | TCons (c, [ty]) when typ_is_type ty ->
    fprintf ppf "@[<2>%a@ %a@]" pr_one_ty ty pr_tycns c
  | TCons (c, [ty]) ->
    fprintf ppf "@[<2>(* %a *)@ %a@]" Terms.pr_ty ty pr_tycns c
  | TCons (c, exps)
    when List.exists typ_is_type exps ->
    fprintf ppf "@[<2>(%a)@ %a@]" (pr_some_tys ",") exps pr_tycns c
  | TCons (c, exps) ->
    fprintf ppf "@[<2>(* %a *)@ %a@]"
      (pr_sep_list "," Terms.pr_ty) exps pr_tycns c
  | Alien t ->
    fprintf ppf "@[<0>(* %a *)@]" pr_alien_ty t
    
  | Fun _ as ty ->
    let tys = collect_argtys ty in
    fprintf ppf "@[<2>(%a)@]"
      (pr_sep_list " ->" pr_fun_ty) tys    

and pr_some_tys sep ppf tys =
  let pr_one ty =
    if typ_is_type ty then pr_ty ppf ty
    else fprintf ppf "(* %a *)" Terms.pr_ty ty in
  let rec aux = function
  | [] -> ()
  | [ty] -> pr_one ty
  | ty::tys ->
    if typ_is_type ty
    then fprintf ppf "%a%s@ " pr_ty ty
        (if List.exists typ_is_type tys
         then sep else "")
    else fprintf ppf "(* %a%s*)@ " Terms.pr_ty ty sep;
    aux tys in
  aux tys
    
and pr_one_ty ppf ty = match ty with
  | TVar _ | Alien _
  | TCons (_, []) -> pr_ty ppf ty
  | _ -> fprintf ppf "(%a)" pr_ty ty

and pr_fun_ty ppf ty = match ty with
  | Fun _ ->
    fprintf ppf "(%a)" pr_ty ty
  | _ -> pr_ty ppf ty

let pr_typscheme ppf ((vs, phi, ty), nested_free_vars) =
  assert (not (!altsyn && nested_free_vars));
  let haspms = List.exists (fun v->var_sort v = Type_sort) vs in
  if (phi=[] && vs=[]) then pr_ty ppf ty
  else (
    if haspms && not !altsyn then fprintf ppf "@[<0>type "
    else if vs<>[] && not !altsyn then fprintf ppf "(*@[<0>type "
    else if haspms then fprintf ppf "@[<0>"
    else fprintf ppf "(*@[<0>";
    List.iter
      (fun v->
         if var_sort v=Type_sort || not haspms
         then fprintf ppf "%a " pr_tyvar v
         else fprintf ppf "(*%a*) " pr_tyvar v)
      vs;
    if phi<>[]
    then
      if haspms then fprintf ppf "(*%a*). " pr_formula phi
      else fprintf ppf "[%a].*) " pr_formula phi
    else
      if haspms then fprintf ppf ". "
      else fprintf ppf ".*) ";
    fprintf ppf "%a@]" pr_ty ty)

let pr_typsig ppf (vs, phi, ty) =
  fprintf ppf "@[<0>";
  if phi<>[] then fprintf ppf "(*%a*)@ " pr_formula phi;
  fprintf ppf "%a@]" pr_ty ty

(* A guard can run effects before it fails. A branch returning a lambda
   also succeeds at this point, before the lambda body is evaluated. *)
let emitted_clauses clauses =
  if not !drop_assert_false then clauses else
  let rec keep = function
    | [] -> []
    | (_, [], AssertFalse _) :: rest -> keep rest
    | cl :: rest -> cl :: (if catches_all cl then [] else keep rest) in
  let kept = keep clauses in
  if kept = [] then clauses else kept

(* Erased OCaml types: numeric and order indices disappear on export, while
   [Integer] aliases [int] and [Num] aliases [float]. *)
module IntMap = Map.Make (Int)

type oty =
  | OVar of int
  | OCons of cns_name * oty list
  | OFun of oty * oty

type oscheme = int list * oty

type constr_info = {
  c_vs : int list;
  c_args : oty list;
  c_res : oty;
}

type ocaml_ctx = {
  constrs : (cns_name, constr_info) Hashtbl.t;
  type_sorts : (cns_name, sort list) Hashtbl.t;
  declared_typs : CNames.t;
  extensible_typs : CNames.t;
  qualified_typs : CNames.t;
  qual_cns_mod : (cns_name, string) Hashtbl.t;
  qual_typ_mod : (cns_name, string) Hashtbl.t;
  pending_public_exports : (string * annot_item list) list ref;
  next_qual_id : int ref;
  dt_constr_names : (cns_name, CNames.t) Hashtbl.t;
  active_owner : (cns_name, cns_name) Hashtbl.t;
  oc_owner : (cns_name, cns_name) Hashtbl.t;
  mutable builtin_true : bool;
  mutable builtin_false : bool;
  datatype_constrs : (cns_name, constr_info list) Hashtbl.t;
  prim_typs : CNames.t;
  next_var : int ref;
}

type clash_kind = Head_clash | Occurs_clash

exception Ocaml_type_clash of clash_kind

let fresh_ovar ctx =
  incr ctx.next_var;
  !(ctx.next_var)

let norm_ocaml_cns = function
  | CNam "Integer" -> CNam "Int"
  | CNam "Num" -> CNam "Float"
  | c -> c

let rec typ_to_oty ctx scope_tvars local_tvars = function
  | TVar v ->
    (match VarMap.find_opt v scope_tvars with
     | Some id -> OVar id
     | None ->
       match Hashtbl.find_opt local_tvars v with
       | Some id -> OVar id
       | None ->
         let id = fresh_ovar ctx in
         Hashtbl.add local_tvars v id;
         OVar id)
  | TCons (c, exps) ->
    let args =
      List.filter_map (fun t ->
          if typ_is_type t
          then Some (typ_to_oty ctx scope_tvars local_tvars t)
          else None)
        exps in
    OCons (norm_ocaml_cns c, args)
  | Fun (t1, t2) ->
    OFun (typ_to_oty ctx scope_tvars local_tvars t1,
          typ_to_oty ctx scope_tvars local_tvars t2)
  | Alien _ -> OVar (fresh_ovar ctx)

let bind_scheme_vars ctx scope_tvars id_names vs =
  List.fold_left (fun (ids, st, names) v ->
      if var_sort v = Type_sort then
        let id = fresh_ovar ctx in
        id :: ids, VarMap.add v id st, IntMap.add id v names
      else ids, st, names)
    ([], scope_tvars, id_names) vs

let scheme_with_scope ctx scope_tvars id_names (vs, _, ty) =
  let vs_ids, scope_tvars, id_names =
    bind_scheme_vars ctx scope_tvars id_names vs in
  let local_tvars = Hashtbl.create 4 in
  let oty = typ_to_oty ctx scope_tvars local_tvars ty in
  let all_ids = Hashtbl.fold (fun _ id acc -> id :: acc) local_tvars vs_ids in
  all_ids, vs_ids, scope_tvars, id_names, oty

let scheme_to_oscheme ctx sch =
  let all_ids, _, _, _, oty =
    scheme_with_scope ctx VarMap.empty IntMap.empty sch in
  all_ids, oty

let rec subst_oty sb = function
  | OVar id as t -> Option.value (IntMap.find_opt id sb) ~default:t
  | OCons (c, args) -> OCons (c, List.map (subst_oty sb) args)
  | OFun (a, b) -> OFun (subst_oty sb a, subst_oty sb b)

let fresh_subst ctx vs =
  List.fold_left (fun sb id -> IntMap.add id (OVar (fresh_ovar ctx)) sb)
    IntMap.empty vs

let instantiate_oscheme ctx (vs, ty) =
  if vs = [] then ty
  else subst_oty (fresh_subst ctx vs) ty

let instantiate_constr ctx ci =
  let sb = fresh_subst ctx ci.c_vs in
  List.map (subst_oty sb) ci.c_args, subst_oty sb ci.c_res

let rec deref eqs = function
  | OVar id as t ->
    (match IntMap.find_opt id eqs with
     | Some t' -> deref eqs t'
     | None -> t)
  | t -> t

type occur_kind = No_occur | Under_prim | Direct

let join_occur a b =
  match a, b with
  | Direct, _ | _, Direct -> Direct
  | Under_prim, _ | _, Under_prim -> Under_prim
  | No_occur, No_occur -> No_occur

let rec occurs_kind ~prim_typs eqs id t =
  match deref eqs t with
  | OVar id' -> if id = id' then Direct else No_occur
  | OCons (c, args) ->
    let in_args =
      List.fold_left (fun acc a -> join_occur acc (occurs_kind ~prim_typs eqs id a))
        No_occur args in
    if CNames.mem c prim_typs then
      match in_args with No_occur -> No_occur | Under_prim | Direct -> Under_prim
    else in_args
  | OFun (a, b) ->
    join_occur (occurs_kind ~prim_typs eqs id a) (occurs_kind ~prim_typs eqs id b)

let rec unify_oty ~prim_typs eqs t1 t2 =
  match deref eqs t1, deref eqs t2 with
  | OVar id1, OVar id2 when id1 = id2 -> eqs
  | OVar id, t | t, OVar id ->
    (* Keep [eqs] acyclic: an occurrence only beneath an external alias stays
       opaque without recording a cyclic substitution. *)
    (match occurs_kind ~prim_typs eqs id t with
     | Direct -> raise (Ocaml_type_clash Occurs_clash)
     | Under_prim -> eqs
     | No_occur -> IntMap.add id t eqs)
  (* External type aliases may be non-injective or alias any OCaml type,
     so treat them as opaque before comparing constructor arguments. *)
  | OCons (c1, _), _ when CNames.mem c1 prim_typs -> eqs
  | _, OCons (c2, _) when CNames.mem c2 prim_typs -> eqs
  | OFun (a1, b1), OFun (a2, b2) ->
    let eqs = unify_oty ~prim_typs eqs a1 a2 in
    unify_oty ~prim_typs eqs b1 b2
  | OCons (c1, args1), OCons (c2, args2) when c1 = c2 ->
    if List.length args1 <> List.length args2 then
      raise (Ocaml_type_clash Head_clash)
    else List.fold_left2 (unify_oty ~prim_typs) eqs args1 args2
  | _ -> raise (Ocaml_type_clash Head_clash)

let rec check_pat ~anchored ctx eqs pat scrut_ty =
  match pat with
  | Zero | One _ -> eqs, []
  | PVar (x, _) -> eqs, [x, (([], scrut_ty), anchored)]
  | PAnd (p1, p2, _) ->
    let eqs, b1 = check_pat ~anchored ctx eqs p1 scrut_ty in
    let eqs, b2 = check_pat ~anchored ctx eqs p2 scrut_ty in
    eqs, b1 @ b2
  | PCons (CNam "Tuple", [], _) ->
    unify_oty ~prim_typs:ctx.prim_typs eqs scrut_ty (OCons (tuple, [])), []
  | PCons (CNam "Tuple", pats, _) ->
    let arg_tys = List.map (fun _ -> OVar (fresh_ovar ctx)) pats in
    let eqs =
      unify_oty ~prim_typs:ctx.prim_typs eqs scrut_ty (OCons (tuple, arg_tys)) in
    List.fold_left2 (fun (eqs, acc) p ty ->
        let eqs, b = check_pat ~anchored ctx eqs p ty in
        eqs, b @ acc)
      (eqs, []) pats arg_tys
  | PCons (k, pats, _) ->
    (match Hashtbl.find_opt ctx.constrs k with
     | None -> eqs, []
     | Some ci ->
       let arg_tys, res_ty = instantiate_constr ctx ci in
       let eqs = unify_oty ~prim_typs:ctx.prim_typs eqs scrut_ty res_ty in
       if List.length pats <> List.length arg_tys then eqs, []
       else
         List.fold_left2 (fun (eqs, acc) p ty ->
             let eqs, b = check_pat ~anchored ctx eqs p ty in
             eqs, b @ acc)
           (eqs, []) pats arg_tys)

let rec is_uninhabited ctx ~depth ~visited eqs ty =
  if depth <= 0 then false
  else
    match deref eqs ty with
    | OCons (CNam "Tuple", (_ :: _ as args)) ->
      List.exists (is_uninhabited ctx ~depth:(depth - 1) ~visited eqs) args
    | OCons (c_n, _) as t
      when not (CNames.mem c_n ctx.prim_typs)
           && not (CNames.mem c_n ctx.extensible_typs)
           && not (CNames.mem c_n visited) ->
      (match Hashtbl.find_opt ctx.datatype_constrs c_n with
       (* Empty datatypes export as [<Name>_phantom], which is inhabited. *)
       | None | Some [] -> false
       | Some [ci] ->
         let visited = CNames.add c_n visited in
         let c_args, c_res = instantiate_constr ctx ci in
         (* OCaml does not refute occurs-check cycles, so only a head clash
            proves a constructor impossible for [_ -> .]. *)
         (match unify_oty ~prim_typs:ctx.prim_typs eqs t c_res with
          | exception Ocaml_type_clash Head_clash -> true
          | exception Ocaml_type_clash Occurs_clash -> false
          | eqs' ->
            List.exists
              (is_uninhabited ctx ~depth:(depth - 1) ~visited eqs') c_args)
       | Some cns ->
         (* OCaml only expands a bare wildcard refutation through tuples and
            single-constructor datatypes; multi-constructor datatypes require
            zero unifying constructors for [_ -> .] to succeed. *)
         List.for_all (fun ci ->
             let _, c_res = instantiate_constr ctx ci in
             match unify_oty ~prim_typs:ctx.prim_typs eqs t c_res with
             | exception Ocaml_type_clash Head_clash -> true
             | exception Ocaml_type_clash Occurs_clash -> false
             | _ -> false)
           cns)
    | _ -> false

let oty_to_printable_typ id_names eqs ty =
  let rec go t =
    match deref eqs t with
    | OVar id ->
      (match IntMap.find_opt id id_names with
       | Some (VNam (Type_sort, _) as v) -> Some (TVar v)
       | _ -> None)
    | OCons (c, args) ->
      let rec go_list acc = function
        | [] -> Some (TCons (c, List.rev acc))
        | a :: rest ->
          match go a with
          | None -> None
          | Some t' -> go_list (t' :: acc) rest in
      go_list [] args
    | OFun (a, b) ->
      match go a, go b with
      | Some a', Some b' -> Some (Fun (a', b'))
      | _ -> None in
  go ty

let rec apply_eqs eqs t =
  match deref eqs t with
  | OVar _ as v -> v
  | OCons (c, xs) -> OCons (c, List.map (apply_eqs eqs) xs)
  | OFun (a, b) -> OFun (apply_eqs eqs a, apply_eqs eqs b)

let rec infer_oty ctx env eqs scope_tvars = function
  | Var (x, _) ->
    (match List.assoc_opt x env with
     | Some (sch, anchored) -> Some (instantiate_oscheme ctx sch, anchored)
     | None -> None)
  | Num _ | NumAdd _ | NumCoef _ -> Some (OCons (CNam "Int", []), true)
  | String _ -> Some (OCons (stringtype, []), true)
  | Cons (CNam "Tuple", args, _) ->
    let arg_tys, anchored =
      List.fold_right (fun a (tys, anch) ->
          match infer_oty ctx env eqs scope_tvars a with
          | Some (t, a_anch) -> t :: tys, anch && a_anch
          | None -> OVar (fresh_ovar ctx) :: tys, false)
        args ([], true) in
    Some (OCons (tuple, arg_tys), anchored)
  | Cons (k, args, _) ->
    (match Hashtbl.find_opt ctx.constrs k with
     | None -> None
     | Some ci ->
       let arg_tys, res_ty = instantiate_constr ctx ci in
       let eqs', anchored =
         if List.length args <> List.length arg_tys then eqs, false
         else
           List.fold_left2 (fun (eqs, anch) a ty ->
               match infer_oty ctx env eqs scope_tvars a with
               | None -> eqs, false
               | Some (aty, a_anch) ->
                 try unify_oty ~prim_typs:ctx.prim_typs eqs aty ty, anch && a_anch
                 with Ocaml_type_clash _ -> eqs, false)
             (eqs, true) args arg_tys in
       Some (apply_eqs eqs' res_ty, anchored))
  | App (f, arg, _) ->
    (match infer_oty ctx env eqs scope_tvars f with
     | Some (ft, f_anch) ->
       (match deref eqs ft with
        | OFun (a, r) ->
          let eqs', arg_anch =
            match infer_oty ctx env eqs scope_tvars arg with
            | None -> eqs, false
            | Some (aty, a_anch) ->
              try unify_oty ~prim_typs:ctx.prim_typs eqs aty a, a_anch
              with Ocaml_type_clash _ -> eqs, false in
          Some (apply_eqs eqs' r, f_anch && arg_anch)
        | _ -> None)
     | None -> None)
  | AssertLeq (_, _, e, _) | AssertEqty (_, _, e, _) ->
    infer_oty ctx env eqs scope_tvars e
  | Letrec (_, (sch, _, _), x, _, e2, _) ->
    let _, vs_ids, _, _, oty =
      scheme_with_scope ctx scope_tvars IntMap.empty sch in
    infer_oty ctx ((x, ((vs_ids, oty), true)) :: env) eqs scope_tvars e2
  | Letin (_, p, e1, e2, _) ->
    let e1_ty, e1_anch =
      match infer_oty ctx env eqs scope_tvars e1 with
      | Some (t, anch) -> t, anch
      | None -> OVar (fresh_ovar ctx), false in
    let eqs', env' =
      match check_pat ~anchored:e1_anch ctx eqs p e1_ty with
      | eqs', bindings -> eqs', bindings @ env
      | exception Ocaml_type_clash _ -> eqs, env in
    infer_oty ctx env' eqs' scope_tvars e2
  | Lam _ | ExLam _ | AssertFalse _ | RuntimeFailure _ | Hole _ -> None

let make_constr_info ctx c_n vs args c_args =
  let vs_ids, scope_tvars, _ =
    bind_scheme_vars ctx VarMap.empty IntMap.empty vs in
  let local_tvars = Hashtbl.create 4 in
  let c_args_oty = List.map (typ_to_oty ctx scope_tvars local_tvars) args in
  let c_res_oty =
    typ_to_oty ctx scope_tvars local_tvars (TCons (c_n, c_args)) in
  let c_vs =
    Hashtbl.fold (fun _ id acc -> id :: acc) local_tvars vs_ids in
  { c_vs; c_args = c_args_oty; c_res = c_res_oty }

let stdlib_constr_names =
  List.fold_left (fun acc s -> CNames.add (CNam s) acc) CNames.empty
    ["Some"; "None"; "Ok"; "Error"; "Exit"; "Not_found"; "Invalid_argument";
     "Failure"; "Match_failure"; "Assert_failure"; "Out_of_memory";
     "Stack_overflow"; "Sys_error"; "End_of_file"; "Division_by_zero";
     "Sys_blocked_io"; "Undefined_recursive_module"]

(* Keep every datatype with unique constructor names as a public closed variant
   whenever possible. Only datatypes that duplicate a constructor name within
   themselves — or that participate in an unexpressible bare-scope conflict at
   an embedded [external let] body — fall back to OCaml extensible variants. *)
let extensible_datatypes ?(seed=CNames.empty) declared_types dt_constr_names prog =
  let seen_per_dt = Hashtbl.create 32 in
  let ext = ref seed in
  List.iter (function
      | IValConstr (_, (CNam _ as name), _, _, _, c_n, _, _, _)
        when CNames.mem c_n declared_types ->
        let prev = Option.value ~default:CNames.empty (Hashtbl.find_opt seen_per_dt c_n) in
        if CNames.mem name prev then ext := CNames.add c_n !ext;
        Hashtbl.replace seen_per_dt c_n (CNames.add name prev)
      | _ -> ()) prog;
  let constrs_of_dt d =
    Option.value ~default:CNames.empty (Hashtbl.find_opt dt_constr_names d) in
  let rec fixpoint () =
    let before = !ext in
    let active_owner = Hashtbl.create 32 in
    let cns_epoch = Hashtbl.create 32 in
    let prim_epoch = ref 0 in
    let check_sync_point () =
      (* Generated [let] items use qualified module prefixes; only raw
         [external let] bodies (and [IPrimTyp] boundaries that flush scope)
         observe bare OCaml constructor scope. *)
      let active_closed =
        Hashtbl.fold (fun _ owner acc ->
            if CNames.mem owner declared_types && not (CNames.mem owner !ext)
            then CNames.add owner acc else acc)
          active_owner CNames.empty in
      let touched_since_prim d =
        !prim_epoch > 0 &&
        Hashtbl.fold (fun m owner acc ->
            acc || (owner = d && Hashtbl.find_opt cns_epoch m = Some !prim_epoch))
          active_owner false in
      CNames.iter (fun d ->
          if CNames.exists (fun m ->
                 match Hashtbl.find_opt active_owner m with
                 | Some e ->
                   (e <> d && (CNames.mem e !ext || not (CNames.mem e declared_types)))
                   || (touched_since_prim d
                       && Option.value ~default:(-1) (Hashtbl.find_opt cns_epoch m) < !prim_epoch)
                 | None ->
                   CNames.mem m stdlib_constr_names || touched_since_prim d)
               (constrs_of_dt d)
          then ext := CNames.add d !ext)
        active_closed;
      let nodes = CNames.diff active_closed !ext in
      let succs d1 =
        CNames.fold (fun m acc ->
            match Hashtbl.find_opt active_owner m with
            | Some d2 when d2 <> d1 && CNames.mem d2 nodes -> CNames.add d2 acc
            | _ -> acc)
          (constrs_of_dt d1) CNames.empty in
      let state = Hashtbl.create 16 in
      let rec dfs stack d =
        match Hashtbl.find_opt state d with
        | Some 2 -> ()
        | Some 1 ->
          let rec mark = function
            | [] -> ()
            | x :: xs ->
              ext := CNames.add x !ext;
              if x <> d then mark xs in
          mark stack
        | _ ->
          Hashtbl.replace state d 1;
          CNames.iter (dfs (d :: stack)) (succs d);
          Hashtbl.replace state d 2 in
      CNames.iter (fun d -> dfs [] d) nodes in
    List.iter (function
        | IPrimTyp _ ->
          check_sync_point ();
          incr prim_epoch
        | IValConstr (_, (CNam _ as name), _, _, _, c_n, _, _, _) ->
          Hashtbl.replace active_owner name c_n;
          Hashtbl.replace cns_epoch name !prim_epoch
        | IPrimVal (_, _, _, Right _, _) ->
          check_sync_point ()
        | _ -> ()) prog;
    if not (CNames.equal before !ext) then fixpoint () in
  fixpoint ();
  !ext

(* Closed datatypes that share a constructor name with another declaration — or
   that declare a Stdlib/external-type-shadowing constructor after an embedded
   [external let] — emit inside a qualified helper module so their constructors
   never leak into bare scope before their source [datacons], and re-export as
   public closed variants at the end of the module. *)
let qualified_datatypes declared_types extensible_typs prog =
  let counts = Hashtbl.create 32 in
  List.iter (function
      | IValConstr (_, (CNam _ as name), _, _, _, _, _, _, _) ->
        let n = Option.value ~default:0 (Hashtbl.find_opt counts name) in
        Hashtbl.replace counts name (n + 1)
      | _ -> ()) prog;
  let seen_prim_typ = ref false in
  let seen_ext_val = ref false in
  let seen_ext_val_after_prim = ref false in
  List.fold_left (fun acc -> function
      | IPrimTyp _ ->
        seen_prim_typ := true; acc
      | IPrimVal (_, _, _, Right _, _) ->
        seen_ext_val := true;
        if !seen_prim_typ then seen_ext_val_after_prim := true;
        acc
      | IValConstr (_, (CNam _ as name), _, _, _, c_n, _, _, _)
        when CNames.mem c_n declared_types && not (CNames.mem c_n extensible_typs) ->
        let shared = Option.value ~default:0 (Hashtbl.find_opt counts name) > 1 in
        let masks_earlier_ext =
          !seen_ext_val
          && (CNames.mem name stdlib_constr_names || !seen_ext_val_after_prim) in
        if shared || masks_earlier_ext then CNames.add c_n acc else acc
      | _ -> acc) CNames.empty prog

(* Extract every [ITypConstr] and [IPrimTyp] in [prog] up to and including the
   declaration of [c_n], preserving their source order so an [IPrimTyp] whose
   opaque OCaml expansion mentions an earlier type keeps that type ahead of it. *)
let extract_typ_decls_up_to c_n prog =
  let rec aux typs others = function
    | [] -> None
    | ((ITypConstr (_, n, _, _) | IPrimTyp (_, n, _, _, _)) as item) :: rest
      when n = c_n ->
      Some (List.rev (item :: typs), List.rev_append others rest)
    | ((ITypConstr _ | IPrimTyp _) as item) :: rest ->
      aux (item :: typs) others rest
    | item :: rest ->
      aux typs (item :: others) rest in
  aux [] [] prog

let cns_typ =
  typ_fold {(typ_make_fold CNames.union CNames.empty)
            with fold_tcons =
                   (fun n cns -> List.fold_left
                       CNames.union (CNames.singleton (CNam n)) cns)}

let collect_type_group constrs defined first_item rest =
  let rec step acc defined defining prog =
    match prog with
    | [] ->
      if not (CNames.is_empty defining) then
        raise (Report_toplevel ("Undefined type constructor(s) " ^
                                String.concat ","
                                  (List.map cns_str (CNames.elements defining)),
                                None));
      List.rev acc, defined, []
    | (ITypConstr (_, c_n, _, loc) as item) :: prog ->
      if not (CNames.is_empty defining || CNames.mem c_n defining) then
        raise (Report_toplevel ("Undefined type constructor(s) " ^
                                String.concat ","
                                  (List.map cns_str (CNames.elements defining)) ^
                                " near type constructor " ^ cns_str c_n,
                                Some loc));
      let cns = try List.assoc c_n constrs with Not_found -> [] in
      let more_defs = List.fold_left
          (fun cns ty -> CNames.union cns (cns_typ ty)) CNames.empty
          (concat_map
             (fun (_, _, _, _, args, c_args) ->
                let res = TCons (c_n, c_args) in res :: args) cns) in
      let defined' = CNames.add c_n defined in
      let defining' =
        CNames.diff
          (CNames.union (CNames.diff more_defs defined) defining)
          defined' in
      if CNames.is_empty defining' then
        List.rev (item :: acc), defined', prog
      else
        let mutual, prog' = List.partition
            (function
              | (ITypConstr (_, n, _, _) | IPrimTyp (_, n, _, _, _))
                when CNames.mem n defining' -> true
              | _ -> false)
            prog in
        step (item :: acc) defined' defining' (mutual @ prog')
    | (IPrimTyp (_, c_n, _, _, loc) as item) :: prog ->
      if not (CNames.is_empty defining || CNames.mem c_n defining) then
        raise (Report_toplevel ("Undefined type constructor(s) " ^
                                String.concat ","
                                  (List.map cns_str (CNames.elements defining)) ^
                                " near type constructor " ^ cns_str c_n,
                                Some loc));
      let defined' = CNames.add c_n defined in
      let defining' = CNames.diff (CNames.remove c_n defining) defined' in
      if CNames.is_empty defining' then
        List.rev (item :: acc), defined', prog
      else
        let mutual, prog' = List.partition
            (function
              | (ITypConstr (_, n, _, _) | IPrimTyp (_, n, _, _, _))
                when CNames.mem n defining' -> true
              | _ -> false)
            prog in
        step (item :: acc) defined' defining' (mutual @ prog')
    | item :: _ ->
      let loc = match item with
        | IOrderDecl (_, _, l) | ILatticeDecl (_, _, l)
        | ITypConstr (_, _, _, l) | IPrimTyp (_, _, _, _, l)
        | IValConstr (_, _, _, _, _, _, _, _, l) | IPrimVal (_, _, _, _, l)
        | ILetRecVal (_, _, _, _, _, _, _, l) | ILetVal (_, _, _, _, _, _, _, l) -> l in
      raise (Report_toplevel ("Undefined type constructor(s) " ^
                              String.concat ","
                                (List.map cns_str (CNames.elements defining)),
                              Some loc)) in
  step [] defined CNames.empty (first_item :: rest)

(* Any qualified datatype grouped mutually with an [IPrimTyp] would hide the
   external type's opaque constructors inside [Inv_t_k__]; promote such
   qualified members to extensible variants so the whole group emits at top
   level and preserves external constructor visibility. *)
let qualified_in_prim_groups constrs init_defined qualified_typs prog =
  let rec walk defined acc = function
    | [] -> acc
    | ((ITypConstr _ | IPrimTyp _) as first) :: rest ->
      let group, defined', rest' = collect_type_group constrs defined first rest in
      let has_prim = List.exists (function IPrimTyp _ -> true | _ -> false) group in
      let acc' =
        if not has_prim then acc
        else
          List.fold_left (fun s -> function
              | ITypConstr (_, c_n, _, _) when CNames.mem c_n qualified_typs ->
                CNames.add c_n s
              | _ -> s) acc group in
      walk defined' acc' rest'
    | (IValConstr (_, _, _, _, _, c_n, _, _, _) as item) :: rest
      when not (CNames.mem c_n defined) ->
      (match extract_typ_decls_up_to c_n rest with
       | Some (typ_items, rest') -> walk defined acc (typ_items @ item :: rest')
       | None -> walk defined acc rest)
    | _ :: rest -> walk defined acc rest in
  walk init_defined CNames.empty prog

let build_ocaml_ctx constrs prog =
  let prim_typs =
    List.fold_left (fun acc -> function
        | IPrimTyp (_, c_n, _, _, _) -> CNames.add c_n acc
        | _ -> acc)
      CNames.empty prog in
  let declared_typs =
    List.fold_left (fun acc -> function
        | ITypConstr (_, c_n, _, _) -> CNames.add c_n acc
        | _ -> acc)
      CNames.empty prog in
  let type_sorts = Hashtbl.create 32 in
  List.iter (function
      | ITypConstr (_, c_n, sorts, _) | IPrimTyp (_, c_n, sorts, _, _) ->
        Hashtbl.replace type_sorts c_n sorts
      | _ -> ()) prog;
  let dt_constr_names = Hashtbl.create 32 in
  List.iter (fun (c_n, cns) ->
      let names =
        List.fold_left (fun acc (_, name, _, _, _, _) ->
            match name with CNam _ -> CNames.add name acc | _ -> acc)
          CNames.empty cns in
      Hashtbl.replace dt_constr_names c_n names)
    constrs;
  let init_defined =
    CNames.diff init_types (CNames.union declared_typs prim_typs) in
  let rec resolve_typs seed =
    let ext = extensible_datatypes ~seed declared_typs dt_constr_names prog in
    let qual = qualified_datatypes declared_typs ext prog in
    let promoted = qualified_in_prim_groups constrs init_defined qual prog in
    if CNames.is_empty promoted then ext, qual
    else resolve_typs (CNames.union ext promoted) in
  let extensible_typs, qualified_typs = resolve_typs CNames.empty in
  let ctx = {
    constrs = Hashtbl.create 64;
    type_sorts;
    declared_typs;
    extensible_typs;
    qualified_typs;
    qual_cns_mod = Hashtbl.create 16;
    qual_typ_mod = Hashtbl.create 16;
    pending_public_exports = ref [];
    next_qual_id = ref 0;
    dt_constr_names;
    active_owner = Hashtbl.create 32;
    oc_owner = Hashtbl.create 32;
    builtin_true = true;
    builtin_false = true;
    datatype_constrs = Hashtbl.create 32;
    prim_typs;
    next_var = ref 0;
  } in
  let bool_ci = { c_vs = []; c_args = []; c_res = OCons (booltype, []) } in
  Hashtbl.replace ctx.constrs (CNam "True") bool_ci;
  Hashtbl.replace ctx.constrs (CNam "False") bool_ci;
  (* Whole-family entries in [datatype_constrs] drive [is_uninhabited];
     [ctx.constrs] and the built-in Boolean flags update at each [IValConstr]
     in program order. *)
  List.iter (fun (c_n, cns) ->
      let cis =
        List.map (fun (_, _, vs, _, args, c_args) ->
            make_constr_info ctx c_n vs args c_args)
          cns in
      Hashtbl.replace ctx.datatype_constrs c_n cis)
    constrs;
  ctx

let active_bools ctx =
  (if ctx.builtin_true then [true, "true"] else [])
  @ (if ctx.builtin_false then [false, "false"] else [])

let ann_to_otys ctx scope_tvars = function
  | None -> None
  | Some (arg_ty, ret_ty) ->
    let local_tvars = Hashtbl.create 4 in
    Some (typ_to_oty ctx scope_tvars local_tvars arg_ty,
          typ_to_oty ctx scope_tvars local_tvars ret_ty)

let lam_target_otys ctx ~anchored ~expected eqs scope_tvars ann =
  match Option.map (deref eqs) expected with
  | Some (OFun (a, r)) -> a, Some r, anchored
  | _ ->
    match ann_to_otys ctx scope_tvars ann with
    | Some (a, r) -> a, Some r, false
    | None -> OVar (fresh_ovar ctx), None, false

let postprocess ctx ~anchored ~expected env scope_tvars id_names elim_extypes e =
  let rec aux ~anchored ~expected env eqs scope_tvars id_names = function
    | (Var _ | Num _ | String _) as e -> e
    | Cons (k, args, loc) ->
      Cons (k,
            List.map (aux ~anchored:false ~expected:None env eqs scope_tvars id_names) args,
            loc)
    | NumAdd (e1, e2, loc) ->
      NumAdd (aux ~anchored:false ~expected:None env eqs scope_tvars id_names e1,
              aux ~anchored:false ~expected:None env eqs scope_tvars id_names e2, loc)
    | NumCoef (x, e, loc) ->
      NumCoef (x, aux ~anchored:false ~expected:None env eqs scope_tvars id_names e, loc)
    | App (Lam (ann, cls, lam_loc), scrut, loc) ->
      let scrut' = aux ~anchored:false ~expected:None env eqs scope_tvars id_names scrut in
      let ann_otys = ann_to_otys ctx scope_tvars ann in
      let inferred_scrut = infer_oty ctx env eqs scope_tvars scrut' in
      let scrut_oty, scrut_anchored =
        match inferred_scrut, ann_otys with
        | Some (st, st_anch), Some (at, _) ->
          (match unify_oty ~prim_typs:ctx.prim_typs eqs st at with
           | eqs' ->
             let refined = apply_eqs eqs' st in
             (* OCaml only knows the scrutinee's type without a pattern
                annotation if [st] was already anchored and did not rely on
                [ann] to establish uninhabitedness. *)
             let anchored =
               st_anch &&
               (not (is_uninhabited ctx ~depth:3 ~visited:CNames.empty eqs refined)
                || is_uninhabited ctx ~depth:3 ~visited:CNames.empty eqs st) in
             refined, anchored
           | exception Ocaml_type_clash _ -> st, st_anch)
        | Some (st, st_anch), None -> st, st_anch
        | None, Some (at, _) -> at, false
        | None, None -> OVar (fresh_ovar ctx), false in
      let body_expected, body_anchored =
        match expected, ann_otys with
        | Some _, _ -> expected, anchored
        | None, Some (_, rt) -> Some rt, false
        | None, None -> None, false in
      let lam' =
        postprocess_lam ~scrut_anchored ~body_anchored env eqs scope_tvars id_names
          ann cls lam_loc scrut_oty body_expected in
      App (lam', scrut', loc)
    | App (e1, e2, loc) ->
      let e1' = aux ~anchored:false ~expected:None env eqs scope_tvars id_names e1 in
      let arg_expected =
        match infer_oty ctx env eqs scope_tvars e1' with
        | Some (ft, _) ->
          (match deref eqs ft with
           | OFun (a, _) -> Some a
           | _ -> None)
        | None -> None in
      let e2' =
        aux ~anchored:false ~expected:arg_expected env eqs scope_tvars id_names e2 in
      App (e1', e2', loc)
    | Lam (ann, cls, loc) ->
      let scrut_oty, body_expected, is_anchored =
        lam_target_otys ctx ~anchored ~expected eqs scope_tvars ann in
      postprocess_lam ~scrut_anchored:is_anchored ~body_anchored:is_anchored
        env eqs scope_tvars id_names ann cls loc scrut_oty body_expected
    | (AssertFalse _ | Hole _) as e -> e
    | RuntimeFailure (e, loc) ->
      RuntimeFailure (aux ~anchored:false ~expected:None env eqs scope_tvars id_names e, loc)
    (* Assertions are statically guaranteed to hold. *)
    | AssertLeq (_, _, e, _) | AssertEqty (_, _, e, _) ->
      aux ~anchored ~expected env eqs scope_tvars id_names e
    | Letrec (docu, ((sch, _, _) as ann), x, e1, e2, loc) ->
      let _, vs_ids, scope1, names1, oty =
        scheme_with_scope ctx scope_tvars id_names sch in
      let env' = (x, ((vs_ids, oty), true)) :: env in
      let e1' = aux ~anchored:true ~expected:(Some oty) env' eqs scope1 names1 e1 in
      let e2' = aux ~anchored ~expected env' eqs scope_tvars id_names e2 in
      (* [e1] is a value (#261), so only the body can be dead. *)
      (match e2' with
       | AssertFalse loc2 -> AssertFalse loc2
       | _ -> Letrec (docu, ann, x, e1', e2', loc))
    | Letin (docu, p, e1, e2, loc) ->
      let p' =
        try match List.assq p elim_extypes with
          | None -> p
          | Some i -> PCons (Extype i, [p], loc)
        with Not_found -> assert false in
      let e1' = aux ~anchored:false ~expected:None env eqs scope_tvars id_names e1 in
      let e1_ty, e1_anch =
        match infer_oty ctx env eqs scope_tvars e1' with
        | Some (t, anch) -> t, anch
        | None -> OVar (fresh_ovar ctx), false in
      let eqs', env' =
        match check_pat ~anchored:e1_anch ctx eqs p' e1_ty with
        | eqs', bindings -> eqs', bindings @ env
        | exception Ocaml_type_clash _ -> eqs, env in
      let e2' = aux ~anchored ~expected env' eqs' scope_tvars id_names e2 in
      Letin (docu, p', e1', e2', loc)
    | ExLam (ety_id, cls, loc) ->
      let scrut_oty, body_expected, is_anchored =
        lam_target_otys ctx ~anchored ~expected eqs scope_tvars None in
      postprocess_clauses ~scrut_anchored:is_anchored ~body_anchored:is_anchored
        ~wrap:(fun cls' -> ExLam (ety_id, cls', loc))
        env eqs scope_tvars id_names None cls loc scrut_oty body_expected

  and postprocess_lam ~scrut_anchored ~body_anchored env eqs scope_tvars id_names
      ann cls lam_loc scrut_oty body_expected =
    postprocess_clauses ~scrut_anchored ~body_anchored
      ~wrap:(fun cls' -> Lam ((ann, None), cls', lam_loc))
      env eqs scope_tvars id_names ann cls lam_loc scrut_oty body_expected

  and postprocess_clauses ~scrut_anchored ~body_anchored ~wrap env eqs scope_tvars id_names
      ann cls lam_loc scrut_oty body_expected =
    (* Drop type-impossible patterns before traversing their guards or bodies. *)
    let live_with_env =
      List.filter_map (fun ((p, _, _) as cl) ->
          match check_pat ~anchored:scrut_anchored ctx eqs p scrut_oty with
          | exception Ocaml_type_clash _ -> None
          | eqs', bindings -> Some (cl, eqs', bindings))
        cls in
    if live_with_env = [] then
      if is_uninhabited ctx ~depth:3 ~visited:CNames.empty eqs scrut_oty then
        if scrut_anchored then
          Lam ((ann, Some None), [], lam_loc)
        else
          match oty_to_printable_typ id_names eqs scrut_oty with
          | Some ty -> Lam ((ann, Some (Some ty)), [], lam_loc)
          | None -> Lam ((ann, None), [One lam_loc, [], AssertFalse lam_loc], lam_loc)
      else
        Lam ((ann, None), [One lam_loc, [], AssertFalse lam_loc], lam_loc)
    else
      let processed =
        List.map (fun ((p, guards, body), eqs', bindings) ->
            let env' = bindings @ env in
            let guards' =
              List.map (fun (g1, g2) ->
                  aux ~anchored:false ~expected:None env' eqs' scope_tvars id_names g1,
                  aux ~anchored:false ~expected:None env' eqs' scope_tvars id_names g2)
                guards in
            let body' =
              aux ~anchored:body_anchored ~expected:body_expected env' eqs' scope_tvars id_names body in
            p, guards', body')
          live_with_env in
      wrap (emitted_clauses processed) in
  aux ~anchored ~expected env IntMap.empty scope_tvars id_names e

let pr_annot_rec ppf = function
  | LetRecNode (sch, b, _) ->
    fprintf ppf ":@ %a@ " pr_typscheme (sch, b)
  | _ -> ()

let has_anon_type_var t =
  VarSet.exists (function VId (Type_sort, _) -> true | _ -> false) (fvs_typ t)

let pr_annot_full lettys ppf = function
  | LetRecNode (sch, b, _) ->
    fprintf ppf ":@ %a@ " pr_typscheme (sch, b)
  | LamNode (Some (arg, ret), _)
    when not (has_anon_type_var arg || has_anon_type_var ret) ->
    fprintf ppf ":@ %a -> %a)" pr_ty arg pr_ty ret
  | MatchVal (Some (arg, ret), _) ->
    fprintf ppf ":@ %a)" pr_ty arg
  | MatchRes (Some (arg, ret), _) ->
    fprintf ppf ") :@ %a)" pr_ty ret
  | LamOpen (Some (arg, ret), _)
    when not (has_anon_type_var arg || has_anon_type_var ret) ->
    fprintf ppf "("
  | MatchValOpen (Some _, _) ->
    fprintf ppf "("
  | MatchResOpen (Some _, _)->
    fprintf ppf "(("
  | LetInOpen (Some _, _) -> if lettys then fprintf ppf "("
  | LetInNode (Some (arg, ret), _) ->
    if lettys then fprintf ppf ":@ %a)" pr_ty arg

  | LamNode _ | LamOpen _
  | MatchVal (None, _) | MatchRes (None, _)
  | MatchValOpen (None, _) | MatchResOpen (None, _)
  | LetInOpen (None, _) | LetInNode (None, _) -> ()


let pr_expr ~bools funtys lettys ppf =
  let export_if = "if", "then", "else" in
  let export_progseq = "", ";", "" in
  let export_runtime_failure = "failwith" in
  let pr_ann =
    if funtys || lettys
    then pr_annot_full lettys else pr_annot_rec in
  (* A wildcard covering a GADT index outside a match is shared by its
     branches. Inside each branch OCaml can refine the surrounding result type. *)
  let branch_result_type = function
    | Some (_, ret), _ when funtys || lettys ->
      VarSet.exists (function VId (Type_sort, _) -> true | _ -> false) (fvs_typ ret)
    | _ -> false in
  let export_refutation = function
    | _, None -> None
    | _, Some None -> Some (fun ppf -> pp_print_string ppf "_")
    | _, Some (Some ty) ->
      Some (fun ppf -> fprintf ppf "(_ : %a)" pr_ty ty) in
  pr_expr ~branch_result_type ~export_refutation ~export_if
    ~export_bool:bools ~export_progseq ~export_runtime_failure pr_ann ppf

let pr_rhs_docu ppf = function
  | None -> ()
  | Some doc -> fprintf ppf "@ (**%s*)" doc

let pr_constr c_n ppf = function
  | (docu, name, [], [], [], c_args) ->
    let res = TCons (c_n, c_args) in
    fprintf ppf "@[<2>| %s@ :@ %a%a@]" (cns_str name)
      pr_ty res pr_rhs_docu docu
  | (docu, name, [], [], args, c_args) ->
    let res = TCons (c_n, c_args) in
    fprintf ppf "@[<2>| %s@ :@ %a@ ->@ %a%a@]" (cns_str name)
      (pr_sep_list " *" pr_ty) args pr_ty res pr_rhs_docu docu
  | (docu, name, vs, [], [], c_args) ->
    let res = TCons (c_n, c_args) in
    fprintf ppf "@[<2>| %s@ :@ (*∀%a.*)@ %a%a@]" (cns_str name)
      (pr_sep_list "," pr_tyvar) vs
      pr_ty res pr_rhs_docu docu
  | (docu, name, vs, phi, [], c_args) ->
    let res = TCons (c_n, c_args) in
    fprintf ppf "@[<2>| %s@ :@ (*∀%a[%a].*)@ %a%a@]" (cns_str name)
      (pr_sep_list "," pr_tyvar) vs
      pr_formula phi pr_ty res pr_rhs_docu docu
  | (docu, name, vs, [], args, c_args) ->
    let res = TCons (c_n, c_args) in
    fprintf ppf "@[<2>| %s@ :@ (*∀%a.*)%a@ ->@ %a%a@]" (cns_str name)
      (pr_sep_list "," pr_tyvar) vs
      (pr_sep_list " *" pr_ty) args pr_ty res pr_rhs_docu docu
  | (docu, name, vs, phi, args, c_args) ->
    let res = TCons (c_n, c_args) in
    fprintf ppf "@[<2>| %s@ :@ (*∀%a[%a].*)%a@ ->@ %a%a@]" (cns_str name)
      (pr_sep_list "," pr_tyvar) vs
      pr_formula phi
      (pr_sep_list " *" pr_ty) args pr_ty res pr_rhs_docu docu

let pr_test_line ~bools funtys lettys ppf e =
  fprintf ppf "assert@ (%a);" (pr_expr ~bools funtys lettys) e

let pr_ty_wildcards ppf sorts =
  match List.filter ((=) Type_sort) sorts with
  | [] -> ()
  | [s] -> fprintf ppf "_ "
  | sorts ->
    fprintf ppf "(%a) "
      (pr_sep_list "," (fun ppf _ -> fprintf ppf "_")) sorts

let type_var_names = "abcdefghijklmnopqrstuvwxyz"

let pr_ty_vars ppf sorts =
  match List.filter ((=) Type_sort) sorts with
  | [] -> ()
  | [s] -> fprintf ppf "'a "
  | sorts ->
    fprintf ppf "(%a) "
      (pr_sep_list "," (fun ppf v -> fprintf ppf "'%c" v))
      (List.mapi (fun i _ -> String.get type_var_names i) sorts)

let pr_numbered_ty_vars ppf sorts =
  match List.filter ((=) Type_sort) sorts with
  | [] -> ()
  | [_] -> fprintf ppf "'t0 "
  | sorts ->
    fprintf ppf "(%a) "
      (pr_sep_list "," (fun ppf i -> fprintf ppf "'t%d" i))
      (List.mapi (fun i _ -> i) sorts)

let fresh_qual_id ctx =
  let id = !(ctx.next_qual_id) in
  incr ctx.next_qual_id;
  id

let qualify_cns ctx k =
  match k with
  | CNam n ->
    if (n = "True" && ctx.builtin_true) || (n = "False" && ctx.builtin_false) then k
    else
      (match Hashtbl.find_opt ctx.active_owner k with
       | Some owner ->
         (match Hashtbl.find_opt ctx.qual_cns_mod owner with
          | Some cns_mod -> CNam (cns_mod ^ "." ^ n)
          | None -> k)
       | None -> k)
  | Extype _ -> k

let rec qualify_pat ctx = function
  | (Zero | One _ | PVar _) as p -> p
  | PAnd (p1, p2, loc) -> PAnd (qualify_pat ctx p1, qualify_pat ctx p2, loc)
  | PCons (k, ps, loc) ->
    PCons (qualify_cns ctx k, List.map (qualify_pat ctx) ps, loc)

let rec qualify_expr ctx = function
  | (Var _ | Num _ | String _ | AssertFalse _ | Hole _) as e -> e
  | NumAdd (e1, e2, loc) -> NumAdd (qualify_expr ctx e1, qualify_expr ctx e2, loc)
  | NumCoef (q, e, loc) -> NumCoef (q, qualify_expr ctx e, loc)
  | Cons (k, args, loc) ->
    Cons (qualify_cns ctx k, List.map (qualify_expr ctx) args, loc)
  | App (e1, e2, loc) -> App (qualify_expr ctx e1, qualify_expr ctx e2, loc)
  | Lam (ann, cls, loc) -> Lam (ann, List.map (qualify_clause ctx) cls, loc)
  | ExLam (i, cls, loc) -> ExLam (i, List.map (qualify_clause ctx) cls, loc)
  | Letrec (docu, ann, x, e1, e2, loc) ->
    Letrec (docu, ann, x, qualify_expr ctx e1, qualify_expr ctx e2, loc)
  | Letin (docu, p, e1, e2, loc) ->
    Letin (docu, qualify_pat ctx p, qualify_expr ctx e1, qualify_expr ctx e2, loc)
  | RuntimeFailure (e, loc) -> RuntimeFailure (qualify_expr ctx e, loc)
  | AssertLeq (e1, e2, e3, loc) ->
    AssertLeq (qualify_expr ctx e1, qualify_expr ctx e2, qualify_expr ctx e3, loc)
  | AssertEqty (e1, e2, e3, loc) ->
    AssertEqty (qualify_expr ctx e1, qualify_expr ctx e2, qualify_expr ctx e3, loc)

and qualify_clause ctx (p, guards, body) =
  qualify_pat ctx p,
  List.map (fun (g1, g2) -> qualify_expr ctx g1, qualify_expr ctx g2) guards,
  qualify_expr ctx body

let open_qualified_cns ctx constrs ppf c_n =
  match Hashtbl.find_opt ctx.qual_cns_mod c_n, List.assoc_opt c_n constrs with
  | Some cns_mod, Some cns when cns <> [] ->
    fprintf ppf "open %s@\n" cns_mod;
    List.iter (fun (_, name, _, _, _, _) ->
        match name with
        | CNam _ -> Hashtbl.replace ctx.oc_owner name c_n
        | _ -> ()) cns
  | _ -> ()

let sync_closed_scope ctx constrs defined ppf =
  let is_qualified_closed d =
    CNames.mem d ctx.declared_typs
    && CNames.mem d defined
    && not (CNames.mem d ctx.extensible_typs)
    && Hashtbl.mem ctx.qual_cns_mod d in
  let initial =
    Hashtbl.fold (fun m owner acc ->
        if is_qualified_closed owner && Hashtbl.find_opt ctx.oc_owner m <> Some owner
        then CNames.add owner acc
        else acc)
      ctx.active_owner CNames.empty in
  if not (CNames.is_empty initial) then (
    let constrs_of_dt d =
      Option.value ~default:CNames.empty (Hashtbl.find_opt ctx.dt_constr_names d) in
    let clobbered_owners d =
      CNames.fold (fun m acc ->
          match Hashtbl.find_opt ctx.active_owner m with
          | Some d2 when d2 <> d && is_qualified_closed d2 -> CNames.add d2 acc
          | _ -> acc)
        (constrs_of_dt d) CNames.empty in
    let rec expand work acc =
      if CNames.is_empty work then acc
      else
        let next =
          CNames.fold (fun d nacc ->
              CNames.union nacc (CNames.diff (clobbered_owners d) acc))
            work CNames.empty in
        expand next (CNames.union acc next) in
    let need = expand initial initial in
    let visited = Hashtbl.create 16 in
    let order = ref [] in
    let rec visit d =
      if not (Hashtbl.mem visited d) then (
        Hashtbl.add visited d ();
        CNames.iter (fun d2 -> if CNames.mem d2 need then visit d2) (clobbered_owners d);
        order := d :: !order) in
    CNames.iter visit need;
    List.iter (open_qualified_cns ctx constrs ppf) !order)

let builtin_type = function
  | CNam "Array" -> true
  | CNam "Ref" -> true
  | _ -> false

let pr_typ_item ~kw ~record_oc ctx constrs ppf = function
  | ITypConstr (docu, c_n, sorts, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    let cns = try List.assoc c_n constrs with Not_found -> [] in
    if CNames.mem c_n ctx.extensible_typs
    then
      fprintf ppf "@[<2>%s %a%a =@ ..@]@\n"
        kw pr_ty_wildcards sorts pr_tycns c_n
    else if cns=[] && builtin_type c_n
    then
      fprintf ppf "@[<2>(** %s %a%a = built-in *)@]@\n"
        kw pr_ty_wildcards sorts pr_tycns c_n
    else if cns=[]
    then
      fprintf ppf "@[<2>%s %a%a =@ %s_phantom@]@\n"
        kw pr_ty_wildcards sorts pr_tycns c_n (cns_str c_n)
    else (
      fprintf ppf "@[<2>%s %a%a =@\n%a@]@\n"
        kw pr_ty_wildcards sorts pr_tycns c_n
        (pr_line_list "" (pr_constr c_n)) cns;
      if record_oc then
        List.iter (fun (_, name, _, _, _, _) ->
            match name with
            | CNam _ -> Hashtbl.replace ctx.oc_owner name c_n
            | _ -> ()) cns)
  | IPrimTyp (docu, c_n, sorts, expansion, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>%s %a%a@ =@ %s@]@\n"
      kw pr_ty_vars sorts pr_tycns c_n expansion
  | _ -> assert false

let emit_public_reexport ctx constrs ppf (mod_name, group) =
  let exportable =
    List.filter (function
        | ITypConstr (_, c_n, _, _) ->
          let cns = try List.assoc c_n constrs with Not_found -> [] in
          not (cns = [] && builtin_type c_n)
        | IPrimTyp _ -> true
        | _ -> false) group in
  altsyn := true;
  List.iteri (fun idx item ->
      let kw = if idx = 0 then "type" else "and" in
      match item with
      | ITypConstr (_, c_n, sorts, _) ->
        let qual_ty = CNam (mod_name ^ "." ^ cns_str c_n) in
        let cns = try List.assoc c_n constrs with Not_found -> [] in
        if CNames.mem c_n ctx.extensible_typs then
          fprintf ppf "@[<2>%s %a%a =@ %a%a =@ ..@]@\n"
            kw pr_numbered_ty_vars sorts pr_tycns c_n
            pr_numbered_ty_vars sorts pr_tycns qual_ty
        else if cns = [] then
          fprintf ppf "@[<2>%s %a%a =@ %a%a@]@\n"
            kw pr_numbered_ty_vars sorts pr_tycns c_n
            pr_numbered_ty_vars sorts pr_tycns qual_ty
        else
          fprintf ppf "@[<2>%s %a%a =@ %a%a =@\n%a@]@\n"
            kw pr_numbered_ty_vars sorts pr_tycns c_n
            pr_numbered_ty_vars sorts pr_tycns qual_ty
            (pr_line_list "" (pr_constr c_n)) cns
      | IPrimTyp (_, c_n, sorts, _, _) ->
        let qual_ty = CNam (mod_name ^ "." ^ cns_str c_n) in
        fprintf ppf "@[<2>%s %a%a =@ %a%a@]@\n"
          kw pr_numbered_ty_vars sorts pr_tycns c_n
          pr_numbered_ty_vars sorts pr_tycns qual_ty
      | _ -> assert false) exportable;
  altsyn := false

let rec pr_struct_items ~funtys ~lettys ctx constrs env ppf defined defining prog =
  (*[*
  if prog<>[] then
    Format.printf "OCaml-pr_struct_items:@ item=%a@ defining=%s@\n%!"
      pr_sig_item (List.hd prog)
      (String.concat "," (List.map cns_str (CNames.elements defining)));
  *]*)
  match prog with
  | IOrderDecl (docu, chains, _)::prog ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>(* order@ %a *)@]@\n" OrderDefs.pr_chains chains;
    pr_struct_items ~funtys ~lettys ctx constrs env ppf defined defining prog
  | ILatticeDecl (docu, chains, _)::prog ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>(* lattice@ %a *)@]@\n" LatticeDefs.pr_chains chains;
    pr_struct_items ~funtys ~lettys ctx constrs env ppf defined defining prog
  | ((ITypConstr _ | IPrimTyp _) as first_item)::prog ->
    assert (CNames.is_empty defining);
    let group, defined', rest = collect_type_group constrs defined first_item prog in
    let use_qualified =
      List.exists (function
          | ITypConstr (_, c_n, _, _) ->
            CNames.mem c_n ctx.qualified_typs
            && not (CNames.mem c_n ctx.extensible_typs)
          | _ -> false) group in
    (* Flush pending closed-variant opens before an [IPrimTyp] so any opaque
       constructors introduced by its OCaml expansion shadow earlier source
       declarations rather than getting overwritten at a later [external let]. *)
    if List.exists (function IPrimTyp _ -> true | _ -> false) group then
      sync_closed_scope ctx constrs defined ppf;
    altsyn := true;
    if not use_qualified then
      List.iteri (fun idx item ->
          pr_typ_item ~kw:(if idx = 0 then "type" else "and") ~record_oc:true
            ctx constrs ppf item) group
    else (
      let mod_name = Printf.sprintf "Inv_t_%d__" (fresh_qual_id ctx) in
      fprintf ppf "module %s = struct@\n" mod_name;
      List.iteri (fun idx item ->
          pr_typ_item ~kw:(if idx = 0 then "type" else "and") ~record_oc:false
            ctx constrs ppf item) group;
      fprintf ppf "end@\nopen struct@\n";
      let alias_items =
        List.filter (function
            | ITypConstr (_, c_n, _, _) ->
              let cns = try List.assoc c_n constrs with Not_found -> [] in
              not (cns = [] && builtin_type c_n)
            | IPrimTyp _ -> true
            | _ -> false) group in
      List.iteri (fun idx item ->
          let kw = if idx = 0 then "type" else "and" in
          match item with
          | ITypConstr (_, c_n, sorts, _) | IPrimTyp (_, c_n, sorts, _, _) ->
            let qual_ty = CNam (mod_name ^ "." ^ cns_str c_n) in
            fprintf ppf "@[<2>%s %a%a =@ %a%a@]@\n"
              kw pr_numbered_ty_vars sorts pr_tycns c_n
              pr_numbered_ty_vars sorts pr_tycns qual_ty
          | _ -> assert false) alias_items;
      List.iter (function
          | ITypConstr (_, c_n, sorts, _) ->
            Hashtbl.replace ctx.qual_typ_mod c_n mod_name;
            let cns = try List.assoc c_n constrs with Not_found -> [] in
            if cns <> [] && not (CNames.mem c_n ctx.extensible_typs) then (
              let cns_mod = Printf.sprintf "Inv_c_%d__" (fresh_qual_id ctx) in
              let qual_ty = CNam (mod_name ^ "." ^ cns_str c_n) in
              let scope_ty = CNam "__inv_scope" in
              Hashtbl.replace ctx.qual_cns_mod c_n cns_mod;
              fprintf ppf "@[<2>module %s = struct type %a__inv_scope = %a%a =@\n%a end@]@\n"
                cns_mod pr_numbered_ty_vars sorts pr_numbered_ty_vars sorts
                pr_tycns qual_ty (pr_line_list "" (pr_constr scope_ty)) cns)
          | _ -> ()) group;
      fprintf ppf "end@\n";
      ctx.pending_public_exports := (mod_name, group) :: !(ctx.pending_public_exports));
    altsyn := false;
    pr_struct_items ~funtys ~lettys ctx constrs env ppf defined' CNames.empty rest
  | IPrimVal (docu, name, tysch, Left ext_def, _)::prog ->
    altsyn := true;
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>external@ %s@ :@ %a = \"%s\"@]@\n"
      name pr_typsig tysch ext_def;
    assert (CNames.is_empty defining);
    altsyn := false;
    let env = (name, (scheme_to_oscheme ctx tysch, true)) :: env in
    pr_struct_items ~funtys ~lettys ctx constrs env ppf defined CNames.empty prog
  | IPrimVal (docu, name, (_,_,ty as tysch), Right ext_def, _)::prog ->
    assert (CNames.is_empty defining);
    sync_closed_scope ctx constrs defined ppf;
    altsyn := true;
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    (match return_type ty with
     | TCons (Extype i, _) ->
       let args =
         String.concat " "
           (List.mapi (fun i _ -> "a"^string_of_int i) (arg_types ty)) in
       fprintf ppf "@[<2>let@ %s@ :@ %a =@ %sEx%d (%s%s%s)@]@\n"
         name pr_typsig tysch
         (if args="" then "" else "fun "^args^" -> ")
         i (if args="" then "" else "(") ext_def
         (if args="" then "" else ") "^args)
     | _ ->
       fprintf ppf "@[<2>let@ %s@ :@ %a =@ %s@]@\n"
         name pr_typsig tysch ext_def);
    assert (CNames.is_empty defining);
    altsyn := false;
    let env = (name, (scheme_to_oscheme ctx tysch, true)) :: env in
    pr_struct_items ~funtys ~lettys ctx constrs env ppf defined CNames.empty prog
  | ILetRecVal (docu, name, expr, tysch, [], elim_extypes, _, _)::prog ->
    assert (CNames.is_empty defining);
    let bools = active_bools ctx in
    let _, vs_ids, scope_tvars, id_names, oty =
      scheme_with_scope ctx VarMap.empty IntMap.empty tysch in
    let env = (name, ((vs_ids, oty), true)) :: env in
    let expr =
      postprocess ctx ~anchored:true ~expected:(Some oty) env scope_tvars id_names
        elim_extypes.opened expr
      |> qualify_expr ctx in
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>let rec@ %s :@ %a =@ %a@]@\n"
      name pr_typscheme (tysch, false) (pr_expr ~bools funtys lettys) expr;
    assert (CNames.is_empty defining);
    pr_struct_items ~funtys ~lettys ctx constrs env ppf defined CNames.empty prog
  | ILetVal (docu, p, e, tysch, bound_schs, elim_extypes, _, _)::prog ->
    assert (CNames.is_empty defining);
    let bools = active_bools ctx in
    let vdef = match p with
      | One _ | PVar _ -> true
      | Zero | PAnd _ | PCons _ -> false in
    let _, vs_ids, scope_tvars, id_names, oty =
      scheme_with_scope ctx VarMap.empty IntMap.empty tysch in
    let e =
      postprocess ctx ~anchored:vdef ~expected:(Some oty) env scope_tvars id_names
        elim_extypes.opened e
      |> qualify_expr ctx in
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>let@ %a@ %s: %a%s =@ %a@]@\n"
      (pr_export_pat bools) (qualify_pat ctx p) (if vdef then "" else "(*")
      pr_typscheme (tysch, false) (if vdef then "" else "*)")
      (pr_expr ~bools funtys lettys) e;
    assert (CNames.is_empty defining);
    let bound_env =
      List.map (fun (x, s) -> x, (scheme_to_oscheme ctx s, vdef)) bound_schs in
    let env =
      match p with
      | PVar (x, _) when not (List.mem_assoc x bound_env) ->
        (x, ((vs_ids, oty), vdef)) :: bound_env @ env
      | _ ->
        if bound_env <> [] then bound_env @ env
        else
          match check_pat ~anchored:vdef ctx IntMap.empty p oty with
          | _, bindings -> bindings @ env
          | exception Ocaml_type_clash _ -> env in
    pr_struct_items ~funtys ~lettys ctx constrs env ppf defined CNames.empty prog
  | ILetRecVal (docu, name, expr, tysch, tests, elim_extypes, _, _)::prog ->
    assert (CNames.is_empty defining);
    let bools = active_bools ctx in
    let _, vs_ids, scope_tvars, id_names, oty =
      scheme_with_scope ctx VarMap.empty IntMap.empty tysch in
    let env = (name, ((vs_ids, oty), true)) :: env in
    let expr =
      postprocess ctx ~anchored:true ~expected:(Some oty) env scope_tvars id_names
        elim_extypes.opened expr
      |> qualify_expr ctx in
    let tests =
      List.map (fun t ->
          postprocess ctx ~anchored:false ~expected:None env VarMap.empty IntMap.empty
            elim_extypes.opened t
          |> qualify_expr ctx)
        tests in
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>let rec@ %s :@ %a =@ %a@]@\n@[<2>let () =@ %a@ ()@]@\n"
      name pr_typscheme (tysch, false) (pr_expr ~bools funtys lettys) expr
      (pr_line_list "" (pr_test_line ~bools funtys lettys)) tests;
    assert (CNames.is_empty defining);
    pr_struct_items ~funtys ~lettys ctx constrs env ppf defined CNames.empty prog
  | (IValConstr (docu, name, vs, phi, args, c_n, c_args, _, _) as item)::prog ->
    (* A source constructor can appear before its [datatype] or [external type]
       declaration (including one that reuses a built-in type name). Emit every
       preceding type declaration up to [c_n] in source order first so opaque
       [IPrimTyp] expansions and extensions see their types in scope. *)
    if not (CNames.mem c_n defined) then
      match extract_typ_decls_up_to c_n prog with
      | Some (typ_items, rest) ->
        assert (CNames.is_empty defining);
        pr_struct_items ~funtys ~lettys ctx constrs env ppf defined defining
          (typ_items @ item :: rest)
      | None ->
        Hashtbl.replace ctx.constrs name (make_constr_info ctx c_n vs args c_args);
        if name = CNam "True" then ctx.builtin_true <- false;
        if name = CNam "False" then ctx.builtin_false <- false;
        (match name with
         | CNam _ -> Hashtbl.replace ctx.active_owner name c_n
         | _ -> ());
        pr_struct_items ~funtys ~lettys ctx constrs env ppf defined defining prog
    else (
      Hashtbl.replace ctx.constrs name (make_constr_info ctx c_n vs args c_args);
      if name = CNam "True" then ctx.builtin_true <- false;
      if name = CNam "False" then ctx.builtin_false <- false;
      (match name with
       | CNam _ -> Hashtbl.replace ctx.active_owner name c_n
       | _ -> ());
      if CNames.mem c_n ctx.extensible_typs then (
        assert (CNames.is_empty defining);
        let sorts = Option.value ~default:[] (Hashtbl.find_opt ctx.type_sorts c_n) in
        let target_c_n =
          match Hashtbl.find_opt ctx.qual_typ_mod c_n with
          | Some mod_name -> CNam (mod_name ^ "." ^ cns_str c_n)
          | None -> c_n in
        (* Keep non-colliding constructors and the final declaration of a
           colliding name exported at top level; hide only earlier shadowed
           declarations inside [open struct ... end] so OCaml accepts them
           without duplicate-extension errors. *)
        let shadowed_later =
          List.exists
            (function IValConstr (_, n, _, _, _, _, _, _, _) -> n = name | _ -> false)
            prog in
        altsyn := true;
        if shadowed_later then
          fprintf ppf "@[<2>open struct type %a%a +=@ %a end@]@\n"
            pr_ty_wildcards sorts pr_tycns target_c_n
            (pr_constr target_c_n) (docu, name, vs, phi, args, c_args)
        else
          fprintf ppf "@[<2>type %a%a +=@ %a@]@\n"
            pr_ty_wildcards sorts pr_tycns target_c_n
            (pr_constr target_c_n) (docu, name, vs, phi, args, c_args);
        altsyn := false;
        (match name with
         | CNam _ -> Hashtbl.replace ctx.oc_owner name c_n
         | _ -> ()));
      pr_struct_items ~funtys ~lettys ctx constrs env ppf defined defining prog)
  | [] ->
    List.iter (emit_public_reexport ctx constrs ppf)
      (List.rev !(ctx.pending_public_exports))

let pr_ml ~funtys ~lettys ppf prog =
  (* An incomplete program has no OCaml export; refuse before printing
     anything (#432). *)
  (match List.concat_map annot_item_holes prog with
   | loc :: _ ->
     raise (Report_toplevel
              ("typed hole: no OCaml is written for an incomplete program", Some loc))
   | [] -> ());
  let types = List.fold_left (fun types -> function
      | ITypConstr (_, name, _, _) | IPrimTyp (_, name, _, _, _) -> CNames.add name types
      | _ -> types) init_types prog in
  concrete_names := CNames.fold (fun name -> Strings.add (type_name name))
      types (Strings.singleton "unit");
  let constrs = List.filter_map
      (function
        | IValConstr (docu, name, vs, phi, args, c_n, c_args, _, _) ->
          Some (c_n, (docu, name, vs, phi, args, c_args))
        | _ -> None)
      prog in
  let constrs = collect constrs in
  let ctx = build_ocaml_ctx constrs prog in
  (*[* Format.printf "pr_struct: cns key,count=@\n%a@\n%!"
    (pr_sep_list "|" (fun ppf (n,cs) -> fprintf ppf "%s(#=%d) "
                         (cns_str n) (List.length cs))) constrs; *]*)
  let init_defined =
    CNames.diff init_types (CNames.union ctx.declared_typs ctx.prim_typs) in
  fprintf ppf "type num = float@\ntype integer = int@\n";
  pr_struct_items ~funtys ~lettys ctx constrs [] ppf init_defined CNames.empty prog
