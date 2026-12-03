(** Reading and generating OCaml code/interface for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)

let num_is = ref "int"
let num_is_mod = ref false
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

let type_name c = String.uncapitalize_ascii (cns_str c)

let pr_tycns ppf c = pp_print_string ppf (type_name c)

let rec pr_ty ppf = function
  | TVar v -> pr_tyvar ppf v
  | TCons (CNam "Tuple", []) -> fprintf ppf "unit"
  | TCons (c, []) -> pr_tycns ppf c
  | TCons (CNam "Tuple", exps) ->
    fprintf ppf "@[<2>(%a)@]" (pr_some_tys " *") exps
  | TCons (c, [ty]) when typ_sort ty = Type_sort ->
    fprintf ppf "@[<2>%a@ %a@]" pr_one_ty ty pr_tycns c
  | TCons (c, [ty]) ->
    fprintf ppf "@[<2>(* %a *)@ %a@]" Terms.pr_ty ty pr_tycns c
  | TCons (c, exps)
    when List.exists (fun t->typ_sort t=Type_sort) exps ->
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
    if typ_sort ty = Type_sort then pr_ty ppf ty
    else fprintf ppf "(* %a *)" Terms.pr_ty ty in
  let rec aux = function
  | [] -> ()
  | [ty] -> pr_one ty
  | ty::tys ->
    if typ_sort ty = Type_sort
    then fprintf ppf "%a%s@ " pr_ty ty
        (if List.exists (fun t->typ_sort t = Type_sort) tys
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

let postprocess elim_extypes e =
  let named_arithmetic =
    not !num_is_mod && !num_is <> "int" && !num_is <> "float" in
  let binary name left right loc =
    App (App (Var (name ^ !num_is, loc), left, loc), right, loc) in
  let rec aux = function
    | (Num (_, loc) as n) when named_arithmetic ->
      App (Var (!num_is ^ "_of_int", loc), n, loc)
    | (Var _ | Num _ | String _) as e -> e
    | Cons (k, args, loc) ->
      Cons (k, List.map aux args, loc)
    | NumAdd (e1, e2, loc) ->
      if named_arithmetic then binary "add_" (aux e1) (aux e2) loc
      else NumAdd (aux e1, aux e2, loc)
    | NumCoef (x, e, loc) ->
      if named_arithmetic then binary "mult_" (aux (Num (x, loc))) (aux e) loc
      else NumCoef (x, aux e, loc)
    | App (e1, e2, loc) ->
      App (aux e1, aux e2, loc)
    | Lam (ann, cls, loc) ->
      let cls = emitted_clauses cls in
      Lam (ann,
           List.map
             (fun (p,guards,e)->
                p, List.map (fun (e1,e2) -> aux e1, aux e2) guards,
                aux e)
             cls, loc)
    | AssertFalse _ as e -> e
    | RuntimeFailure (e, loc) ->
      RuntimeFailure (aux e, loc)
    (* Assertions are statically guaranteed to hold. *)
    | AssertLeq (_, _, e, _) | AssertEqty (_, _, e, _) -> aux e
    | Letrec (docu, ann, x, e1, e2, loc) ->
      Letrec (docu, ann, x, aux e1, aux e2, loc)
    | Letin (docu, p, e1, e2, loc) ->
      (try match List.assq p elim_extypes with
         | None -> Letin (docu, p, aux e1, aux e2, loc)
         | Some i -> Letin (docu, PCons (Extype i, [p], loc),
                            aux e1, aux e2, loc)
       with Not_found -> assert false)
    | ExLam (ety_id, cls, loc) ->
      let cls = emitted_clauses cls in
      ExLam (ety_id,
           List.map
             (fun (p,guards,e)->
                p, List.map (fun (e1,e2) -> aux e1, aux e2) guards,
                aux e)
             cls, loc) in
  aux e

let pr_annot_rec ppf = function
  | LetRecNode tsch ->
    fprintf ppf ":@ %a@ " pr_typscheme tsch
  | _ -> ()

let pr_annot_full lettys ppf = function
  | LetRecNode tsch ->
    fprintf ppf ":@ %a@ " pr_typscheme tsch
  | LamNode (Some (arg, ret)) ->
    fprintf ppf ":@ %a -> %a)" pr_ty arg pr_ty ret    
  | MatchVal (Some (arg, ret)) ->
    fprintf ppf ":@ %a)" pr_ty arg
  | MatchRes (Some (arg, ret)) ->
    fprintf ppf ") :@ %a)" pr_ty ret
  | LamOpen (Some _)->
    fprintf ppf "("
  | MatchValOpen (Some _) ->
    fprintf ppf "("
  | MatchResOpen (Some _)->
    fprintf ppf "(("
  | LetInOpen (Some _) -> if lettys then fprintf ppf "("
  | LetInNode (Some (arg, ret)) ->
    if lettys then fprintf ppf ":@ %a)" pr_ty arg

  | LamNode None | MatchVal None | MatchRes None
  | LamOpen None | MatchValOpen None | MatchResOpen None
  | LetInOpen None | LetInNode None -> ()


let ocaml_bools = [true, "true"; false, "false"]

let pr_expr funtys lettys ppf =
  let export_if = "if", "then", "else" in
  let export_progseq = "", ";", "" in
  let export_num =
    if !num_is = "int" then None
    else if !num_is = "float" then Some ("float_of_int", "", "+.", "*.", "")
    else if !num_is_mod
    then
      let num_is = String.capitalize_ascii !num_is in
      Some (num_is ^ ".of_int", num_is ^ ".(", "+", "*", ")")
    else None in
  let export_runtime_failure = "failwith" in
  let pr_ann =
    if funtys || lettys
    then pr_annot_full lettys else pr_annot_rec in
  (* A wildcard covering a GADT index outside a match is shared by its
     branches. Inside each branch OCaml can refine the surrounding result type. *)
  let branch_result_type = function
    | Some (_, ret) when funtys || lettys ->
      VarSet.exists (function VId (Type_sort, _) -> true | _ -> false) (fvs_typ ret)
    | _ -> false in
  pr_expr ~branch_result_type ?export_num ~export_if ~export_bool:ocaml_bools ~export_progseq
    ~export_runtime_failure pr_ann ppf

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

let pr_test_line funtys lettys ppf e =
  fprintf ppf "assert@ (%a);" (pr_expr funtys lettys) e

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
      (pr_sep_list "," (fun ppf v -> fprintf ppf "%c" v))
      (List.mapi (fun i _ -> String.get type_var_names i) sorts)

let cns_typ =
  typ_fold {(typ_make_fold CNames.union CNames.empty)
            with fold_tcons =
                   (fun n cns -> List.fold_left
                       CNames.union (CNames.singleton (CNam n)) cns)}

let builtin_type = function
  | CNam "Array" -> true
  | CNam "Ref" -> true
  | _ -> false

let rec pr_struct_items ~funtys ~lettys constrs ppf defined defining prog =
  (*[*
  if prog<>[] then
    Format.printf "OCaml-pr_struct_items:@ item=%a@ defining=%s@\n%!"
      pr_sig_item (List.hd prog)
      (String.concat "," (List.map cns_str (CNames.elements defining)));
  *]*)
  match prog with
  | ITypConstr (docu, c_n, sorts, loc)::prog ->
    if not (CNames.is_empty defining || CNames.mem c_n defining)
    then raise (Report_toplevel ("Undefined type constructor(s) "^
                                   String.concat ","
                                     (List.map cns_str
                                        (CNames.elements defining)) ^
                                   " near type constructor "^cns_str c_n,
                                 Some loc));
    altsyn := true;
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    let cns = try List.assoc c_n constrs with Not_found -> [] in
    if cns=[] && builtin_type c_n
    then
      fprintf ppf "@[<2>(** %s %a%a = built-in *)@]@\n"
        (if CNames.is_empty defining then "type" else "and")
        pr_ty_wildcards sorts pr_tycns c_n
    else if cns=[]
    then
      fprintf ppf "@[<2>%s %a%a =@ %s_phantom@]@\n"
        (if CNames.is_empty defining then "type" else "and")
        pr_ty_wildcards sorts pr_tycns c_n
        (cns_str c_n)
    else
      fprintf ppf "@[<2>%s %a%a =@\n%a@]@\n"
        (if CNames.is_empty defining then "type" else "and")
        pr_ty_wildcards sorts pr_tycns c_n
        (pr_line_list "" (pr_constr c_n)) cns;
    let more_defs = List.fold_left
        (fun cns ty -> CNames.union cns (cns_typ ty)) CNames.empty
        (concat_map
           (fun (docu, name, vs, phi, args, c_args) ->
              let res = TCons (c_n, c_args) in res::args) cns) in
    let defining =
      CNames.union (CNames.diff more_defs defined) defining in
    let defining = CNames.diff (CNames.remove c_n defining) defined in
    (*[*
    Format.printf "OCaml-pr_struct_items:@ more_defs=%s@ defining'=%s@\n%!"
      (String.concat "," (List.map cns_str (CNames.elements more_defs)))
      (String.concat "," (List.map cns_str (CNames.elements defining)));
    *]*)
    let mutual, prog = List.partition
        (function
          | (ITypConstr (_, c_n, _, _)
            | IPrimTyp (_, c_n, _, _, _)) when CNames.mem c_n defining -> true
          | _ -> false)
        prog in
    altsyn := false;
    pr_struct_items ~funtys ~lettys constrs ppf
      (CNames.add c_n defined) defining
      (mutual @ prog)
  | IPrimTyp (docu, c_n, sorts, expansion, loc)::prog ->
    if not (CNames.is_empty defining || CNames.mem c_n defining)
    then raise (Report_toplevel ("Undefined type constructor(s) "^
                                   String.concat ","
                                     (List.map cns_str
                                        (CNames.elements defining)) ^
                                   " near type constructor "^cns_str c_n,
                                 Some loc));
    altsyn := true;
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
      fprintf ppf "@[<2>%s %a%a@ =@ %s@]@\n"
        (if CNames.is_empty defining then "type" else "and")
        pr_ty_vars sorts pr_tycns c_n expansion;
    let defining = CNames.diff (CNames.remove c_n defining) defined in
    (*[*
    Format.printf "OCaml-pr_struct_items:@ defining'=%s@\n%!"
      (String.concat "," (List.map cns_str (CNames.elements defining)));
    *]*)
    let mutual, prog = List.partition
        (function
          | (ITypConstr (_, c_n, _, _)
            | IPrimTyp (_, c_n, _, _, _)) when CNames.mem c_n defining -> true
          | _ -> false)
        prog in
    altsyn := false;
    pr_struct_items ~funtys ~lettys constrs ppf
      (CNames.add c_n defined) defining
      (mutual @ prog)
  | IPrimVal (docu, name, tysch, Left ext_def, _)::prog ->
    altsyn := true;
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>external@ %s@ :@ %a = \"%s\"@]@\n"
      name pr_typsig tysch ext_def;
    assert (CNames.is_empty defining);
    altsyn := false;
    pr_struct_items ~funtys ~lettys constrs ppf defined CNames.empty prog
  | IPrimVal (docu, name, (_,_,ty as tysch), Right ext_def, _)::prog ->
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
    pr_struct_items ~funtys ~lettys constrs ppf defined CNames.empty prog
  | ILetRecVal (docu, name, expr, tysch, [], elim_extypes, _, _)::prog ->
    let expr = postprocess elim_extypes.opened expr in
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>let rec@ %s :@ %a =@ %a@]@\n"
      name pr_typscheme (tysch, false) (pr_expr funtys lettys) expr;
    assert (CNames.is_empty defining);
    pr_struct_items ~funtys ~lettys constrs ppf defined CNames.empty prog
  | ILetVal (docu, p, e, tysch, _, elim_extypes, _, _)::prog ->
    let vdef = match p with
      | One _ | PVar _ -> true
      | Zero | PAnd _ | PCons _ -> false in
    let e = postprocess elim_extypes.opened e in
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>let@ %a@ %s: %a%s =@ %a@]@\n"
      (pr_export_pat ocaml_bools) p (if vdef then "" else "(*")
      pr_typscheme (tysch, false) (if vdef then "" else "*)")
      (pr_expr funtys lettys) e;
    assert (CNames.is_empty defining);
    pr_struct_items ~funtys ~lettys constrs ppf defined CNames.empty prog
  | ILetRecVal (docu, name, expr, tysch, tests, elim_extypes, _, _)::prog ->
    let expr = postprocess elim_extypes.opened expr in
    let tests = List.map (postprocess elim_extypes.opened) tests in
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>let rec@ %s :@ %a =@ %a@]@\n@[<2>let () =@ %a@ ()@]@\n"
      name pr_typscheme (tysch, false) (pr_expr funtys lettys) expr
      (pr_line_list "" (pr_test_line funtys lettys)) tests;
    assert (CNames.is_empty defining);
    pr_struct_items ~funtys ~lettys constrs ppf defined CNames.empty prog
  | IValConstr _::_ -> assert false
  | [] -> ()

let pr_ml ~funtys ~lettys ppf prog =
  let types = List.fold_left (fun types -> function
      | ITypConstr (_, name, _, _) | IPrimTyp (_, name, _, _, _) -> CNames.add name types
      | _ -> types) init_types prog in
  concrete_names := CNames.fold (fun name -> Strings.add (type_name name))
      types (Strings.singleton "unit");
  let constrs, prog = partition_map
      (function
        | IValConstr (docu, name, vs, phi, args, c_n, c_args, _, _) ->
          Left (c_n, (docu, name, vs, phi, args, c_args))
        | i -> Right i)
      prog in
  let constrs = collect constrs in
  (*[* Format.printf "pr_struct: cns key,count=@\n%a@\n%!"
    (pr_sep_list "|" (fun ppf (n,cs) -> fprintf ppf "%s(#=%d) "
                         (cns_str n) (List.length cs))) constrs; *]*)
  fprintf ppf "type num = %s@\n" !num_is;
  pr_struct_items ~funtys ~lettys constrs ppf init_types CNames.empty prog
