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

module CNameMap = Map.Make (struct type t = cns_name let compare = compare end)

(* The OCaml name of each concrete type constructor of the program. *)
let type_names = ref CNameMap.empty

let rec available_name taken name =
  if taken name then available_name taken (name ^ "'") else name

(* OCaml 5.5 reserves word operators as well as keywords. *)
let reserved_word = function
  | "and" | "as" | "assert" | "asr" | "begin" | "class" | "constraint"
    | "do" | "done" | "downto" | "effect" | "else" | "end" | "exception"
    | "external" | "false" | "for" | "fun" | "function" | "functor" | "if"
    | "in" | "include" | "inherit" | "initializer" | "land" | "lazy" | "let"
    | "lor" | "lsl" | "lsr" | "lxor" | "match" | "method" | "mod" | "module"
    | "mutable" | "new" | "nonrec" | "object" | "of" | "open" | "or"
    | "private" | "rec" | "sig" | "struct" | "then" | "to" | "true" | "try"
    | "type" | "val" | "virtual" | "when" | "while" | "with" -> true
  | _ -> false

(* No written type variable starts with [v], so the prefix cannot meet
   another variable. OCaml rejects a leading [_] in [type _begin .]. *)
let unreserved_variable name =
  if reserved_word name then "var_" ^ name else name

(* Locally abstract types and concrete type constructors share OCaml's
   namespace. Map a, a', ... to the successive available names in that
   sequence so an escape cannot collide with another binder. A reserved word
   takes a prefix instead, so that the legal begin' keeps its name beside it. *)
let local_type_name name =
  let available = available_name (fun n ->
      n = "unit" || CNameMap.exists (fun _ concrete -> n = concrete) !type_names) in
  let rec escape name =
    let n = String.length name in
    if n > 0 && name.[n-1] = '\'' then
      available (escape (String.sub name 0 (n-1)) ^ "'")
    else available name in
  if reserved_word name then available (unreserved_variable name) else escape name

(* Quoted variables have a namespace of their own, so a declared type takes no
   name from them. OCaml reads ['a'] as a character, and itself writes the
   variable [a'] as [' a']. *)
let quoted_type_name name =
  let name = unreserved_variable name in
  if String.length name > 1 && name.[1] = '\'' then "' " ^ name else "'" ^ name

(* Mark the names of locally abstract types in the printed code. Formatters
   ignore tags unless told to print them, as [free_type_variables] does. *)
type stag += Local_type of var_name | Local_type_binder of var_name

(* A neat hack: the [VId] variables should only be those existential
   variables that have not been, and should not be, generalized. *)
let pr_tyvar ppf v =
  match v with
  | VNam _ ->
    if var_sort v <> Type_sort then
      fprintf ppf "%s%s" (if !altsyn then "'" else "") (var_str v)
    else if !altsyn then pp_print_string ppf (quoted_type_name (var_str v))
    else (
      pp_open_stag ppf (Local_type v);
      pp_print_string ppf (local_type_name (var_str v));
      pp_close_stag ppf ())
  | VId _ ->
    assert (not !altsyn);
    fprintf ppf "_"

(* The type variables that the printed code names and does not bind. The
   printer decides which annotations appear, so ask it instead of repeating
   its choices. Annotation gives a local scheme names that its surroundings
   do not use, so a name is either bound or free in the whole code. *)
let free_type_variables print =
  let named = ref VarSet.empty and bound = ref VarSet.empty in
  let ppf = make_formatter (fun _ _ _ -> ()) ignore in
  pp_set_print_tags ppf true;
  pp_set_formatter_stag_functions ppf
    { (pp_get_formatter_stag_functions ppf ()) with
      print_open_stag = (function
          | Local_type v -> named := VarSet.add v !named
          | Local_type_binder v -> bound := VarSet.add v !bound
          | _ -> ()) };
  print ppf;
  VarSet.diff !named !bound

(* Ordinary datatype names and locally abstract types start with a letter,
   so a leading [_] keeps Match distinct from Match_ and Match'. *)
let default_type_name c =
  let name = String.uncapitalize_ascii (cns_str c) in
  if reserved_word name then "_" ^ name else name

(* A package type gives way to a declared type: Ex1 is a legal datatype
   name, and embedded OCaml calls that datatype ex1. Renamed packages stay
   distinct from each other, since their names differ before the primes. *)
let choose_type_names types =
  let packages, declared =
    CNames.partition (function Extype _ -> true | CNam _ | Record _ -> false) types in
  let add name c = CNameMap.add c (name c) in
  let names = CNames.fold (add default_type_name) declared CNameMap.empty in
  let taken n = CNameMap.exists (fun _ declared -> n = declared) names in
  CNames.fold (add (fun c -> available_name taken (default_type_name c)))
    packages names

let type_name c =
  match CNameMap.find_opt c !type_names with
  | Some name -> name
  | None -> default_type_name c

(* OCaml's raw identifier [\#val] denotes [val] itself, leaving [val_],
   [val'] and even [_val] in embedded OCaml free to denote other values. *)
let value_name name =
  if reserved_word name then "\\#" ^ name else name

let pr_tycns ppf c = pp_print_string ppf (type_name c)

let pr_ty_wildcards_count ppf = function
  | 0 -> ()
  | 1 -> fprintf ppf "_ "
  | n ->
    fprintf ppf "(%a) "
      (pr_sep_list "," (fun ppf _ -> fprintf ppf "_"))
      (List.init n (fun _ -> ()))

let pr_ty_wildcards ppf sorts =
  pr_ty_wildcards_count ppf (List.length (List.filter ((=) Type_sort) sorts))

(* A program cannot declare a module, so no type of it captures a name in
   [Stdlib]. *)
let full_unit_name = "Stdlib.Unit.t"

(* [Unit] is not a built-in type of InvarGenT, so a program can declare it.
   It cannot declare the other types of OCaml that the export names. *)
let unit_name () =
  if CNameMap.mem (CNam "Unit") !type_names then full_unit_name else "unit"

let pr_constr_owner ppf (c_n, arity) =
  if c_n = tuple then pp_print_string ppf full_unit_name
  else if c_n = booltype then pp_print_string ppf "Stdlib.Bool.t"
  else fprintf ppf "%a%a" pr_ty_wildcards_count arity pr_tycns c_n

let rec pr_ty ppf = function
  | TVar v -> pr_tyvar ppf v
  | TCons (CNam "Tuple", []) -> pp_print_string ppf (unit_name ())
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

let has_type_params (vs, _, _) =
  List.exists (fun v -> var_sort v = Type_sort) vs

(* The variables that OCaml binds, with the rest of the quantifier in comments. *)
let pr_type_params ppf (vs, phi) =
  let pr_param ppf v =
    if var_sort v = Type_sort then (
      pp_open_stag ppf (Local_type_binder v);
      pr_tyvar ppf v;
      pp_close_stag ppf ())
    else fprintf ppf "(*%a*)" pr_tyvar v in
  pp_print_list ~pp_sep:(fun ppf () -> pp_print_char ppf ' ') pr_param ppf vs;
  if phi<>[] then fprintf ppf " (*%a*)" pr_formula phi

let pr_typscheme ppf ((vs, phi, ty as tysch), nested_free_vars) =
  assert (not (!altsyn && nested_free_vars));
  let haspms = has_type_params tysch in
  if (phi=[] && vs=[]) then pr_ty ppf ty
  else (
    if haspms && not !altsyn then fprintf ppf "@[<0>type "
    else if vs<>[] && not !altsyn then fprintf ppf "(*@[<0>type "
    else if haspms then fprintf ppf "@[<0>"
    else fprintf ppf "(*@[<0>";
    if haspms then
      fprintf ppf "%a%s. " pr_type_params (vs, phi) (if phi=[] then " " else "")
    else (
      List.iter (fprintf ppf "%a " pr_tyvar) vs;
      if phi<>[] then fprintf ppf "[%a].*) " pr_formula phi
      else fprintf ppf ".*) ");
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
module IntSet = Set.Make (Int)

type oty =
  | OVar of int
  | OCons of cns_name * oty list
  | OFun of oty * oty

type oscheme = int list * oty

type constr_info = {
  c_vs : int list;
  c_args : oty list;
  c_res : oty;
  c_decl : typ list * typ list;
}

(* What decides if OCaml accepts the clause of an or-pattern's alternative
   together with those of the others. OCaml types their action once, without the
   type equations that the constructors of one alternative bring. *)
type alternative_clause = {
  own_refines : bool;
  (** Some constructor of the pattern fixes or repeats a type argument. *)
  own_scrutinee : oty;
  own_binders : (string * oty) list;  (** Sorted by name. *)
  own_refined : VarSet.t;
  (** The type names in scope that the pattern specializes. *)
}

type record_info = {
  written_as_record : bool;
  (** An OCaml record has no hidden type, and its parameters are distinct
      variables. Any other record of the program is a constructor in OCaml. *)
  constructor : string;  (** Its name there. *)
  owner : cns_name * int;
  shares_field : bool;
  (** OCaml can take a field for that of another type, so its uses need the type. *)
}

type ocaml_ctx = {
  revealed_names : string CNameMap.t;
  (** [type_names] without the modules that hide some types for a while. *)
  constrs : (cns_name, constr_info) Hashtbl.t;
  datatype_constrs : (cns_name, constr_info list) Hashtbl.t;
  prim_typs : CNames.t;
  declared_constructors : Strings.t;
  (** Those of the program, of external types and of the records written as constructors. *)
  type_expansions : string list;
  runtime_failure : string;
  (** OCaml's [failwith], by a name that no value of the program takes. *)
  next_var : int ref;
  bind_types : bool;
  (* Prints all that inference knows of the types of local functions, and names
     the types that patterns hide. It implies [bind_types]. *)
  name_hidden : bool;
  joinable : (pat * alternative_clause) list ref option;
  (** By the clause's pattern, compared physically. [None] writes every
      alternative as a clause. *)
  compared : int -> typ_scheme option;
  (** The type in the signature that follows a value, by its place in
      [compared_values]. *)
  next_compared : int ref;
  records : (cns_name * record_info) list;  (** By the constructor. *)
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

let rec check_pat ?(strict_prim = false) ~anchored ctx eqs pat scrut_ty =
  match pat with
  | Zero _ | One _ -> eqs, []
  | PVar (x, _) -> eqs, [x, (([], scrut_ty), anchored)]
  | PAnd (p1, p2, _) ->
    let eqs, b1 = check_pat ~strict_prim ~anchored ctx eqs p1 scrut_ty in
    let eqs, b2 = check_pat ~strict_prim ~anchored ctx eqs p2 scrut_ty in
    eqs, b1 @ b2
  | PCons (CNam "Tuple", [], _) ->
    unify_oty ~prim_typs:ctx.prim_typs eqs scrut_ty (OCons (tuple, [])), []
  | PCons (CNam "Tuple", pats, _) ->
    let arg_tys = List.map (fun _ -> OVar (fresh_ovar ctx)) pats in
    let eqs =
      unify_oty ~prim_typs:ctx.prim_typs eqs scrut_ty (OCons (tuple, arg_tys)) in
    List.fold_left2 (fun (eqs, acc) p ty ->
        let eqs, b = check_pat ~strict_prim ~anchored ctx eqs p ty in
        eqs, b @ acc)
      (eqs, []) pats arg_tys
  | PCons (k, pats, _) ->
    (match Hashtbl.find_opt ctx.constrs k with
     | None -> eqs, []
     | Some ci ->
       let arg_tys, res_ty = instantiate_constr ctx ci in
       let eqs = unify_oty ~prim_typs:ctx.prim_typs eqs scrut_ty res_ty in
       let owner_is_prim =
         match res_ty with
         | OCons (c_n, _) -> CNames.mem c_n ctx.prim_typs
         | _ -> false in
       (* An external constructor's declared payload can be narrower than
          OCaml's. Keep its type for typed refutations, but never use it to
          justify a bare one. Owner selection ignores it altogether. *)
       if strict_prim && owner_is_prim then
         List.fold_left (fun (eqs, acc) p ->
             let eqs, b =
               check_pat ~strict_prim ~anchored:false ctx eqs p
                 (OVar (fresh_ovar ctx)) in
             eqs, b @ acc)
           (eqs, []) pats
       else if List.length pats <> List.length arg_tys then eqs, []
       else
         let anchored = anchored && not owner_is_prim in
         List.fold_left2 (fun (eqs, acc) p ty ->
             let eqs, b = check_pat ~strict_prim ~anchored ctx eqs p ty in
             eqs, b @ acc)
           (eqs, []) pats arg_tys)

(* OCaml can refute [_ -> .] only through head clashes, tuples and
   single-constructor payloads. An occurs check or an empty payload in
   every alternative can still rule out all inputs. *)
let rec is_uninhabited ctx ~for_refutation ~depth ~visited eqs ty =
  if depth <= 0 then false
  else
    match deref eqs ty with
    | OCons (CNam "Tuple", (_ :: _ as args)) ->
      List.exists (is_uninhabited ctx ~for_refutation ~depth:(depth - 1) ~visited eqs) args
    | OCons (c_n, _) as t
      when not (CNames.mem c_n ctx.prim_typs)
           && not (CNames.mem c_n visited) ->
      (match Hashtbl.find_opt ctx.datatype_constrs c_n with
       (* Empty datatypes export as [<Name>_phantom], which is inhabited. *)
       | None | Some [] -> false
       | Some cns ->
         let visited = CNames.add c_n visited in
         let expand = not for_refutation || List.compare_length_with cns 1 = 0 in
         List.for_all (fun ci ->
             let c_args, c_res = instantiate_constr ctx ci in
             match unify_oty ~prim_typs:ctx.prim_typs eqs t c_res with
             | exception Ocaml_type_clash Head_clash -> true
             | exception Ocaml_type_clash Occurs_clash -> not for_refutation
             | eqs' ->
               expand && List.exists
                 (is_uninhabited ctx ~for_refutation ~depth:(depth - 1) ~visited eqs') c_args)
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

let rec free_ovars_oty eqs acc t =
  match deref eqs t with
  | OVar id -> IntSet.add id acc
  | OCons (_, args) -> List.fold_left (free_ovars_oty eqs) acc args
  | OFun (a, b) -> free_ovars_oty eqs (free_ovars_oty eqs acc a) b

(* A free variable is merely renamed if its image is a variable that
   occurs in no other image. Identifying two indices affects both. *)
let specialized_ovars eqs eqs' ty =
  let vars = free_ovars_oty eqs IntSet.empty ty in
  let _, shared =
    IntSet.fold (fun id (seen, shared) ->
        let image = free_ovars_oty eqs' IntSet.empty (OVar id) in
        IntSet.union seen image, IntSet.union shared (IntSet.inter seen image))
      vars (IntSet.empty, IntSet.empty) in
  IntSet.filter (fun id ->
      match deref eqs' (OVar id) with
      | OVar v -> IntSet.mem v shared
      | OCons _ | OFun _ -> true) vars

let anchor visible = if visible then `Anchored else `Unanchored

let check_match_pat ctx eqs pat scrut_ty = function
  | `Anchored -> check_pat ~anchored:true ctx eqs pat scrut_ty
  | `Unanchored -> check_pat ~anchored:false ctx eqs pat scrut_ty
  | `Specialized visible ->
    (* The pattern itself can refine indices. Compare its bindings before
       and after adding the unprinted match annotation. Keep the extra
       equations local to the bindings that need them. *)
    let eqs, bindings = check_pat ~anchored:true ctx eqs pat visible in
    let refined = unify_oty ~prim_typs:ctx.prim_typs eqs visible scrut_ty in
    let changed = specialized_ovars eqs refined visible in
    eqs, List.map (fun ((x, ((vs, ty), _)) as binding) ->
        if IntSet.disjoint changed (free_ovars_oty eqs IntSet.empty ty)
        then binding
        else x, ((vs, apply_eqs refined ty), false)) bindings

let free_ovars_env eqs scope_tvars env =
  let acc =
    VarMap.fold (fun _ id acc -> IntSet.add id acc) scope_tvars IntSet.empty in
  List.fold_left (fun acc (_, ((vs, ty), _)) ->
      let fv = free_ovars_oty eqs IntSet.empty ty in
      let bound = List.fold_left (fun s id -> IntSet.add id s) IntSet.empty vs in
      IntSet.union acc (IntSet.diff fv bound))
    acc env

(* A local alias can instantiate the free variables of its RHS independently
   at each use. Existentials introduced by the pattern must stay shared
   across its bindings, even when absent from the enclosing environment. *)
let generalize_bindings ~scrut_tys eqs scope_tvars env bindings =
  let rhs = List.fold_left (free_ovars_oty eqs) IntSet.empty scrut_tys in
  let eligible = IntSet.diff rhs (free_ovars_env eqs scope_tvars env) in
  List.map (fun (x, ((vs, ty), anch)) ->
      let ty = apply_eqs eqs ty in
      let fvs = free_ovars_oty eqs IntSet.empty ty in
      let existing = List.fold_left (fun s id -> IntSet.add id s) IntSet.empty vs in
      let gen = IntSet.elements (IntSet.diff (IntSet.inter fvs eligible) existing) in
      x, ((gen @ vs, ty), anch))
    bindings

let shadow_pat_vars ctx env pat =
  List.fold_left (fun acc x -> (x, (([], OVar (fresh_ovar ctx)), false)) :: acc)
    env (pat_vars [] pat)

let rec infer_oty ?(owner_mode = false) ctx env eqs scope_tvars = function
  | Var (x, _) ->
    (match List.assoc_opt x env with
     | Some (sch, anchored) -> Some (instantiate_oscheme ctx sch, anchored)
     | None -> None)
  | Arith _ -> Some (OCons (CNam "Int", []), true)
  | String _ -> Some (OCons (stringtype, []), true)
  | Cons (CNam "Tuple", args, _) ->
    let arg_tys, anchored =
      List.fold_right (fun a (tys, anch) ->
          match infer_oty ~owner_mode ctx env eqs scope_tvars a with
          | Some (t, a_anch) -> t :: tys, anch && a_anch
          | None -> OVar (fresh_ovar ctx) :: tys, false)
        args ([], true) in
    Some (OCons (tuple, arg_tys), anchored)
  | Cons (k, args, _) ->
    (match Hashtbl.find_opt ctx.constrs k with
     | None -> None
     | Some ci ->
       let arg_tys, res_ty = instantiate_constr ctx ci in
       (match res_ty with
        | OCons (c_n, c_res_args) when owner_mode && CNames.mem c_n ctx.prim_typs ->
          (* Preserve the external owner head without trusting narrower
             [datacons] type arguments that OCaml may not infer. *)
          Some (OCons (c_n, List.map (fun _ -> OVar (fresh_ovar ctx)) c_res_args), true)
        | _ ->
          let eqs', anchored =
            if List.length args <> List.length arg_tys then eqs, false
            else
              List.fold_left2 (fun (eqs, anch) a ty ->
                  match infer_oty ~owner_mode ctx env eqs scope_tvars a with
                  | None -> eqs, false
                  | Some (aty, a_anch) ->
                    try unify_oty ~prim_typs:ctx.prim_typs eqs aty ty, anch && a_anch
                    with Ocaml_type_clash _ -> eqs, false)
                (eqs, true) args arg_tys in
          Some (apply_eqs eqs' res_ty, anchored)))
  | App (f, arg, _) ->
    (match infer_oty ~owner_mode ctx env eqs scope_tvars f with
     | Some (ft, f_anch) ->
       (match deref eqs ft with
        | OFun (a, r) ->
          let eqs', arg_anch =
            match infer_oty ~owner_mode ctx env eqs scope_tvars arg with
            | None -> eqs, false
            | Some (aty, a_anch) ->
              try unify_oty ~prim_typs:ctx.prim_typs eqs aty a, a_anch
              with Ocaml_type_clash _ -> eqs, false in
          Some (apply_eqs eqs' r, f_anch && arg_anch)
        | _ -> None)
     | None -> None)
  | AssertLeq (_, _, e, _) | AssertEqty (_, _, e, _) ->
    infer_oty ~owner_mode ctx env eqs scope_tvars e
  | Letrec (_, (sch, _, _), x, _, e2, _) ->
    let _, vs_ids, _, _, oty =
      scheme_with_scope ctx scope_tvars IntMap.empty sch in
    infer_oty ~owner_mode ctx ((x, ((vs_ids, oty), true)) :: env) eqs scope_tvars e2
  | Letin (_, p, e1, e2, _) ->
    let e1_ty, e1_anch =
      match infer_oty ~owner_mode ctx env eqs scope_tvars e1 with
      | Some (t, anch) -> t, anch
      | None -> OVar (fresh_ovar ctx), false in
    let eqs', env' =
      match check_pat ~strict_prim:owner_mode ~anchored:e1_anch ctx eqs p e1_ty with
      | eqs', bindings ->
        eqs', generalize_bindings ~scrut_tys:[e1_ty] eqs' scope_tvars env bindings @ env
      | exception Ocaml_type_clash _ ->
        eqs, (if owner_mode then shadow_pat_vars ctx env p else env) in
    infer_oty ~owner_mode ctx env' eqs' scope_tvars e2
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
  { c_vs; c_args = c_args_oty; c_res = c_res_oty; c_decl = args, c_args }

(* Extract every [ITypConstr] and [IPrimTyp] in [prog] up to and including the
   declaration of [c_n], preserving their source order so an [IPrimTyp] whose
   opaque OCaml expansion mentions an earlier type keeps that type ahead of it. *)
let extract_typ_decls_up_to c_n prog =
  let rec aux typs others = function
    | [] -> None
    | ((ITypConstr (_, n, _, _, _) | IPrimTyp (_, n, _, _, _)) as item) :: rest
      when n = c_n ->
      Some (List.rev (item :: typs), List.rev_append others rest)
    | ((ITypConstr _ | IPrimTyp _) as item) :: rest ->
      aux (item :: typs) others rest
    | item :: rest ->
      aux typs (item :: others) rest in
  aux [] [] prog

(* A constructor's package field needs the package's own type declared with
   the datatype: the parser places that declaration just before the
   constructor, so usually after the datatype (#1041). *)
let cns_typ =
  let add c cns = List.fold_left CNames.union (CNames.singleton c) cns in
  typ_fold {(typ_make_fold CNames.union CNames.empty)
            with fold_tcons = (fun n cns -> add (CNam n) cns);
                 fold_exty = (fun i cns -> add (Extype i) cns)}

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
    | (ITypConstr (_, c_n, _, _, loc) as item) :: prog ->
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
              | (ITypConstr (_, n, _, _, _) | IPrimTyp (_, n, _, _, _))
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
              | (ITypConstr (_, n, _, _, _) | IPrimTyp (_, n, _, _, _))
                when CNames.mem n defining' -> true
              | _ -> false)
            prog in
        step (item :: acc) defined' defining' (mutual @ prog')
    | item :: _ ->
      let loc = match item with
        | IOrderDecl (_, _, l) | ILatticeDecl (_, _, l)
        | ITypConstr (_, _, _, _, l) | IPrimTyp (_, _, _, _, l)
        | IValConstr (_, _, _, _, _, _, _, _, l) | IPrimVal (_, _, _, _, l)
        | ILetRecVal (_, _, _, _, _, _, _, l) | ILetVal (_, _, _, _, _, _, _, l) -> l in
      raise (Report_toplevel ("Undefined type constructor(s) " ^
                              String.concat ","
                                (List.map cns_str (CNames.elements defining)),
                              Some loc)) in
  step [] defined CNames.empty (first_item :: rest)

type printed_item =
  | Item of string list * annot_item
  (** With the modules that the OCaml text of the item opens. *)
  | Types of annot_item list
  | Hidden_types of string * string list * annot_item list
  (** A group in a module of that name. The module first opens those listed,
      for the text of an external type. *)
  | Reveal of string * annot_item list
  (** The group's own place, where the program includes that module. *)

(* The types are in groups, as OCaml declares them, and each group comes before
   the constructors of its types. *)
let group_types constrs defined prog =
  let rec aux acc defined = function
    | [] -> List.rev acc
    | ((ITypConstr _ | IPrimTyp _) as first_item) :: prog ->
      let group, defined, rest = collect_type_group constrs defined first_item prog in
      aux (Types group :: acc) defined rest
    | (IValConstr (_, _, _, _, _, c_n, _, _, _) as item) :: prog ->
      (* A constructor may precede its type. An external type expansion can
         refer to any earlier type, so bring those declarations along too. *)
      let forward =
        if CNames.mem c_n defined then None else extract_typ_decls_up_to c_n prog in
      (match forward with
       | Some (typ_items, rest) -> aux acc defined (typ_items @ item :: rest)
       | None -> aux (Item ([], item) :: acc) defined prog)
    | item :: prog -> aux (Item ([], item) :: acc) defined prog in
  aux [] defined prog

(* A datatype of this name without constructors stands for OCaml's own type. *)
let stands_for_builtin constrs = function
  | ITypConstr (_, (CNam ("Array" | "Ref") as c_n), _, _, _) ->
    not (List.mem_assoc c_n constrs)
  | _ -> false

let declared_types constrs group =
  List.filter_map (function
      | item when stands_for_builtin constrs item -> None
      | ITypConstr (_, c_n, _, _, _) | IPrimTyp (_, c_n, _, _, _) -> Some c_n
      | _ -> None) group

(* The source cannot declare a type twice, so this is a package that
   inference has declared once more. *)
let declared_twice c_n group =
  let name = cns_str c_n in
  let loc = List.assoc_opt name (List.map annot_item_name_loc group) in
  raise (Report_toplevel ("The OCaml export got two declarations of the type " ^ name, loc))

let has_external_type = List.exists (function IPrimTyp _ -> true | _ -> false)

(* The types that the printed item can name, apart from those that an earlier
   item gives it. The rest stand in schemes. An equation counts, since
   [promised_type] puts its type in the signature. *)
let types_of_value item =
  let types = ref CNames.empty in
  let add ty = types := CNames.union (cns_typ ty) !types in
  let add_scheme (_, phi, ty) =
    List.iter (function Eqty (a, b, _) -> add a; add b | _ -> ()) phi;
    add ty in
  let rec add_expr e =
    (match e with Letrec (_, (sch, _, _), _, _, _, _) -> add_scheme sch | _ -> ());
    ignore (map_subexprs (fun e -> add_expr e; e) e) in
  (match item with
   | IPrimVal (_, _, sch, _, _) -> add_scheme sch
   | ILetRecVal (_, _, e, sch, tests, _, _, _) ->
     add_scheme sch; List.iter add_expr (e :: tests)
   | ILetVal (_, _, e, sch, _, _, _, _) -> add_scheme sch; add_expr e
   | IOrderDecl _ | ILatticeDecl _ | ITypConstr _ | IPrimTyp _ | IValConstr _ -> ());
  !types

type place =
  | Declares of int  (** The number of a group of types, in the order of [prog]. *)
  | Needs_up_to of int  (** A value, with the last group that its types name, or -1. *)
  | Indifferent

(* A declaration may follow its use, but not in OCaml (#1530). Move the groups
   that a value needs ahead of it, with those before them, so that types keep
   their order. A moved group is declared in a module, which the program
   includes at the group's own place. Until then the group captures no name,
   neither in the code that the exporter writes, as [unit] or [true], nor in
   embedded OCaml text, which the exporter does not read (#1113). Only the text
   of a value that needs such a type opens the modules, and so sees what it would
   see if the last type that it needs came just before it. A type never depends
   on a value, so this order always exists. *)
let declare_before_use constrs prog =
  let texts = List.filter_map (function
      | Item (_, IPrimVal (_, _, _, Right text, _)) -> Some [text]
      | Types group -> Some (List.filter_map (function
          | IPrimTyp (_, _, _, text, _) -> Some text
          | _ -> None) group)
      | _ -> None) prog |> List.concat in
  let module_name place =
    available_name (fun name -> List.exists (fun text -> contains text name) texts)
      (Printf.sprintf "Later_types_%d" place) in
  let _, places = List.fold_left (fun (next, places as acc) -> function
      | Types group when declared_types constrs group <> [] ->
        next + 1,
        List.fold_left (fun places c_n ->
            if CNameMap.mem c_n places then declared_twice c_n group;
            CNameMap.add c_n next places) places
          (declared_types constrs group)
      | _ -> acc) (0, CNameMap.empty) prog in
  let place_of c_n = Option.value ~default:(-1) (CNameMap.find_opt c_n places) in
  let place = function
    | Types group ->
      (match declared_types constrs group with
       | [] -> Indifferent
       | c_n :: _ -> Declares (place_of c_n))
    | Item (_, (IPrimVal _ | ILetRecVal _ | ILetVal _ as item)) ->
      Needs_up_to
        (CNames.fold (fun c_n last -> max (place_of c_n) last) (types_of_value item) (-1))
    | Item _ | Hidden_types _ | Reveal _ -> Indifferent in
  (* Groups below number [printed] are printed, and [hidden] are those of them
     that are still in a module, with its name. A group stands in [prog] once, so
     a printed one that comes next is in [hidden]. *)
  let rec aux ~printed hidden = function
    | [] -> []
    | (Declares n, Types group) :: rest when n < printed ->
      Reveal (List.assoc n hidden, group)
      :: aux ~printed (List.remove_assoc n hidden) rest
    | (Declares n, group) :: rest -> group :: aux ~printed:(n + 1) hidden rest
    | (Needs_up_to last, Item (_, item)) :: rest ->
      let hidden, moved =
        List.fold_left_map (fun hidden -> function
            | Declares n, Types group when printed <= n && n <= last ->
              let name = module_name n in
              (* Only an external type has text that can name earlier types. *)
              let opened = if has_external_type group then List.map snd hidden else [] in
              hidden @ [n, name], Some (Hidden_types (name, opened, group))
            | _ -> hidden, None) hidden rest in
      let opened =
        List.filter_map (fun (n, name) -> if n <= last then Some name else None) hidden in
      List.filter_map Fun.id moved
      @ Item (opened, item) :: aux ~printed:(max printed (last + 1)) hidden rest
    | (_, item) :: rest -> item :: aux ~printed hidden rest in
  aux ~printed:0 [] (List.map (fun item -> place item, item) prog)

let binds_value name item =
  let bound = ref false in
  let bind x = if x = name then bound := true in
  let bind_pat p = List.iter bind (pat_vars [] p) in
  let rec visit e =
    (match e with
     | Lam (_, cls, _) | ExLam (_, cls, _) -> List.iter (fun (p, _, _) -> bind_pat p) cls
     | Letrec (_, _, x, _, _, _) -> bind x
     | Letin (_, p, _, _, _) -> bind_pat p
     | _ -> ());
    ignore (map_subexprs (fun e -> visit e; e) e) in
  (match item with
   | IPrimVal (_, x, _, _, _) -> bind x
   | ILetRecVal (_, x, e, _, tests, _, _, _) -> bind x; List.iter visit (e :: tests)
   | ILetVal (_, p, e, _, _, _, _, _) -> bind_pat p; visit e
   | IOrderDecl _ | ILatticeDecl _ | ITypConstr _ | IPrimTyp _ | IValConstr _ -> ());
  !bound

let has_word text word =
  let is_part = function
    | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> true
    | _ -> false in
  List.mem word (String.split_on_char ' ' (String.map (fun c -> if is_part c then c else ' ') text))

(* Ex<n> and <Name>_phantom never end in a prime, so their sequences of
   fresh names are disjoint. Keep the original spelling unless a declared
   constructor takes it, since embedded OCaml may use it. For replacements
   keep skipping even substrings, including in expansions outside the
   variant syntax read by Lexer.add_external_constructors. *)
let free_constructor declared type_expansions stem =
  let taken name =
    Strings.mem name declared ||
    (name <> stem && List.exists (fun text -> contains text name) type_expansions) in
  available_name taken stem

(* A record that becomes a constructor takes its name before the packages and the
   phantom types do. The result has these names among the [declared] ones. *)
let record_infos declared type_expansions prog =
  let records = List.filter_map (function
      | IValConstr (_, (Record (name, fields) as k), _, _, args, c_n, c_args, _, _) ->
        Some (k, name, fields, args, c_n, c_args)
      | _ -> None) prog in
  List.fold_left_map (fun declared (k, name, fields, args, c_n, c_args) ->
      let is_type v = var_sort v = Type_sort in
      let params = List.filter typ_is_type c_args in
      let names = VarSet.filter is_type (fvs_typs params) in
      let shares_field = List.exists (fun f ->
          List.exists (fun (k', _, fields', _, _, _) -> k' <> k && List.mem f fields') records
          || List.exists (fun text -> has_word text f) type_expansions) fields in
      let written_as_record =
        List.for_all (function TVar _ -> true | _ -> false) params
        && List.compare_length_with params (VarSet.cardinal names) = 0
        && VarSet.subset (VarSet.filter is_type (fvs_typs args)) names in
      let constructor = free_constructor declared type_expansions name in
      (if written_as_record then declared else Strings.add constructor declared),
      (k, { written_as_record; constructor; owner = c_n, List.length params; shares_field }))
    declared records

let build_ocaml_ctx ~compared ~bind_types ~name_hidden ~or_patterns constrs prog =
  let prim_typs, type_expansions, user_constructors =
    List.fold_left (fun ((types, expansions, names) as acc) -> function
        | IPrimTyp (_, c_n, _, text, _) ->
          CNames.add c_n types, text :: expansions, Lexer.add_external_constructors text names
        | IValConstr (_, CNam name, _, _, _, _, _, _, _) ->
          types, expansions, Strings.add name names
        | _ -> acc)
      (CNames.empty, [], Strings.empty) prog in
  let declared_constructors, records = record_infos user_constructors type_expansions prog in
  let ctx = {
    revealed_names = !type_names;
    declared_constructors;
    type_expansions;
    runtime_failure =
      if List.exists (binds_value "failwith") prog then "Stdlib.failwith" else "failwith";
    constrs = Hashtbl.create 64;
    datatype_constrs = Hashtbl.create 32;
    prim_typs;
    next_var = ref 0;
    bind_types;
    name_hidden;
    joinable = if or_patterns then Some (ref []) else None;
    compared;
    next_compared = ref 0;
    records;
  } in
  let bool_ci = { c_vs = []; c_args = []; c_res = OCons (booltype, []); c_decl = [], [] } in
  Hashtbl.replace ctx.constrs (CNam "True") bool_ci;
  Hashtbl.replace ctx.constrs (CNam "False") bool_ci;
  (* Refutation uses the whole family. Expression typing sees each
     constructor only after its declaration. *)
  List.iter (fun (c_n, cns) ->
      let cis =
        List.map (fun (_, _, vs, _, args, c_args) ->
            make_constr_info ctx c_n vs args c_args)
          cns in
      Hashtbl.replace ctx.datatype_constrs c_n cis)
    constrs;
  ctx

let synthesized_name ctx stem = free_constructor ctx.declared_constructors ctx.type_expansions stem

let constructor_name ctx = function
  | CNam name -> name
  | Extype _ as k -> synthesized_name ctx (cns_str k)
  | Record (name, _) as k ->
    (match List.assoc_opt k ctx.records with
     | Some { constructor; _ } -> constructor
     | None -> name)

let written_as_record ctx k =
  match List.assoc_opt k ctx.records with
  | Some { written_as_record; _ } -> written_as_record
  | None -> false

let record_owner ctx k =
  match List.assoc_opt k ctx.records with
  | Some { written_as_record = true; shares_field = true; owner } ->
    Some (fun ppf -> pr_constr_owner ppf owner)
  | _ -> None

(* The type of a record whose fields do not tell it, or else the type that
   [annotated] gives the node. *)
let with_record_owner ctx constructor annotated node =
  match annotated node with
  | None -> Option.bind (constructor node) (record_owner ctx)
  | annotation -> annotation

let pattern_constructor = function PCons (k, _, _) -> Some k | _ -> None
let expr_constructor = function Cons (k, _, _) -> Some k | _ -> None

let bools = [true, "true"; false, "false"]

(* Inference can leave the result of a curried function unnamed, while it
   names the types of the function inside. *)
let rec all_lam_types ctx cls {lam_arg; lam_ret; recovered; _} =
  let lam_arg, lam_ret = match recovered with
    | Some types when ctx.name_hidden -> types
    | _ -> lam_arg, lam_ret in
  match lam_ret, cls with
  | TVar (VId _), [_, [], Lam (Some inner, cls, _)] ->
    let arg, ret = all_lam_types ctx cls inner in
    lam_arg, Fun (arg, ret)
  | _ -> lam_arg, lam_ret

(* The types that the export can use, apart from those of an [anchored]
   function of one clause, which prints them only if OCaml lacks them. *)
let fun_types ctx ~anchored cls ann =
  match ann, cls with
  | Some _, [_, [], _] when ctx.bind_types && anchored -> None
  | Some t, _ when ctx.bind_types -> Some (all_lam_types ctx cls t)
  | Some {lam_arg; lam_ret; spare = false; _}, _ -> Some (lam_arg, lam_ret)
  | _ -> None

(* What the type of a tuple says of each of its [components]. *)
let component_types eqs ty components =
  match Option.map (deref eqs) ty with
  | Some (OCons (CNam "Tuple", tys)) when List.length tys = List.length components ->
    List.map Option.some tys
  | _ -> List.map (fun _ -> None) components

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

(* Whether no value matches both patterns. *)
let rec disjoint_pats p q = match p, q with
  | PAnd (p1, p2, _), q | q, PAnd (p1, p2, _) ->
    disjoint_pats p1 q || disjoint_pats p2 q
  | PCons (k, ps, _), PCons (l, qs, _) ->
    k <> l || List.compare_lengths ps qs = 0 && List.exists2 disjoint_pats ps qs
  | (Zero _ | One _ | PVar _), _ | _, (Zero _ | One _ | PVar _) -> false

(* The constructors of a pattern as OCaml sees them, or [None] if the type of
   one comes from outside: its declaration here can differ from OCaml's. *)
let rec pat_constrs ctx = function
  | Zero _ | One _ | PVar _ -> Some []
  | PAnd (p, q, _) -> pats_constrs ctx [p; q]
  | PCons (CNam ("Tuple" | "True" | "False"), pats, _) -> pats_constrs ctx pats
  | PCons (k, pats, _) ->
    match Hashtbl.find_opt ctx.constrs k, pats_constrs ctx pats with
    | Some ({c_res = OCons (owner, _); _} as constr), Some constrs
      when not (CNames.mem owner ctx.prim_typs)
        && List.compare_lengths pats constr.c_args = 0 -> Some (constr :: constrs)
    | _ -> None

and pats_constrs ctx pats =
  List.fold_right (fun p all -> match pat_constrs ctx p, all with
      | Some constrs, Some all -> Some (constrs @ all)
      | _ -> None) pats (Some [])

let constr_refines constr = match constr.c_res with
  | OCons (_, args) ->
    List.exists (function OVar _ -> false | _ -> true) args
    || List.length (List.sort_uniq compare args) < List.length args
  | OVar _ | OFun _ -> true

(* An alternative's clause as OCaml types it, if it can stand beside others.
   [eqs] and [eqs'] are the type equations outside the clause and in it. *)
let alternative_clause ctx ~scrut_anchor ~body_expected env scope_tvars id_names eqs
    ((pat, guards, body), eqs', bindings) scrut_ty =
  match pat_constrs ctx pat with
  | None -> None
  | Some constrs ->
    let binders = List.sort compare
        (List.map (fun (x, ((_, ty), _)) -> x, apply_eqs eqs' ty) bindings) in
    let scrutinee = apply_eqs eqs' scrut_ty in
    let vars ty = free_ovars_oty eqs' IntSet.empty ty in
    let refines = List.exists constr_refines constrs in
    let in_action x =
      List.exists (expr_uses_var x) (guard_operands guards)
      || expr_uses_var x body in
    let outer = Option.to_list body_expected
                @ List.filter_map (fun (x, ((_, ty), _)) ->
                    if in_action x then Some ty else None) env in
    (* A type that the alternative specializes means another one outside it. *)
    let specialized =
      let scope = VarMap.fold (fun _ id tys -> OVar id :: tys) scope_tvars [] in
      specialized_ovars eqs eqs' (OCons (tuple, scrut_ty :: scope @ outer)) in
    let unrefined ty =
      IntSet.disjoint specialized (free_ovars_oty eqs IntSet.empty ty) in
    let refined = VarMap.fold (fun _ id refined ->
        match IntMap.find_opt id id_names with
        | Some v when not (unrefined (OVar id)) -> VarSet.add v refined
        | _ -> refined) scope_tvars VarSet.empty in
    let fits =
      if refines then
        scrut_anchor <> `Unanchored
        && body_expected <> None
        && List.for_all unrefined outer
      else
        List.for_all (fun (_, ty) -> IntSet.subset (vars ty) (vars scrutinee)) binders in
    if fits then Some {own_refines = refines; own_scrutinee = scrutinee;
                       own_binders = binders; own_refined = refined}
    else None

(* The types up to the names of their variables. *)
let same_types tys1 tys2 =
  let numbered tys =
    let numbers = Hashtbl.create 4 in
    let rec number = function
      | OVar id ->
        if not (Hashtbl.mem numbers id) then
          Hashtbl.add numbers id (Hashtbl.length numbers);
        OVar (Hashtbl.find numbers id)
      | OCons (c, args) -> OCons (c, List.map number args)
      | OFun (a, b) -> let a = number a in OFun (a, number b) in
    List.map number tys in
  numbered tys1 = numbered tys2

let refuse_pat p =
  Option.iter (fun (what, loc) ->
      raise (Report_toplevel
               ("An OCaml pattern cannot " ^ what ^ ", so this program has no export. \
                 To infer its types alone, use -no_ml", Some loc)))
    (unwritable_pat p)

(* Only after [postprocess]: a clause that it drops can have any pattern. *)
let rec refuse_unwritable e =
  (match e with
   | Lam (_, cls, _) | ExLam (_, cls, _) -> List.iter (fun (p, _, _) -> refuse_pat p) cls
   | Letin (_, p, _, _, _) -> refuse_pat p
   | _ -> ());
  ignore (map_subexprs (fun e -> refuse_unwritable e; e) e)

(* The parser turns [e1; e2] into a call of [builtin_progseq]. Inference takes
   the program's own function of that name where there is one in scope, and so
   does the export. The [let] evaluates [e1] first, as a sequence does, and no
   name of the program starts with [_]. Any other call is a sequence. *)
let rec separate_sequences ~bound e =
  let go = separate_sequences ~bound in
  let under names = separate_sequences ~bound:(bound || List.mem builtin_progseq names) in
  let clauses = List.map (fun (p, guards, body) ->
      let under = under (pat_vars [] p) in
      p, List.map (map_guard under) guards, under body) in
  match e with
  | App (App (Var (f, loc), e1, loc1), e2, loc2) when f = builtin_progseq ->
    if bound then
      Letin (None, PVar (sequence_operand, loc), go e1,
             App (App (Var (f, loc), Var (sequence_operand, loc), loc1), go e2, loc2), loc2)
    else App (App (Var (sequence_operator, loc), go e1, loc1), go e2, loc2)
  | Lam (ann, cls, loc) -> Lam (ann, clauses cls, loc)
  | ExLam (k, cls, loc) -> ExLam (k, clauses cls, loc)
  | Letrec (docu, ann, x, e1, e2, loc) ->
    Letrec (docu, ann, x, under [x] e1, under [x] e2, loc)
  | Letin (docu, p, e1, e2, loc) ->
    Letin (docu, p, go e1, under (pat_vars [] p) e2, loc)
  | e -> map_subexprs go e

let postprocess ctx ~anchored ~expected env scope_tvars id_names elim_extypes e =
  let rec aux ?(applied=false) ~anchored ~expected env eqs scope_tvars id_names = function
    | (Var _ | String _) as e -> e
    | Cons (k, args, loc) ->
      let arg_tys = match k with
        | CNam "Tuple" when ctx.bind_types && anchored ->
          component_types eqs expected args
        | _ -> List.map (fun _ -> None) args in
      Cons (k,
            List.map2 (fun ty ->
                aux ~anchored:(ty <> None) ~expected:ty env eqs scope_tvars id_names)
              arg_tys args,
            loc)
    | Arith (op, loc) ->
      Arith (map_arith (aux ~anchored:false ~expected:None env eqs scope_tvars id_names) op,
             loc)
    (* [collect_apps] prints a curried head as a lambda. OCaml checks
       its patterns before it sees any of the arguments. *)
    | App (Lam (ann, cls, lam_loc), scrut, loc) when not applied ->
      (* OCaml sees the scrutinee first, and needs no spare type for it. *)
      let ann = match ann with
        | Some {lam_arg; lam_ret; spare = false; _} -> Some (lam_arg, lam_ret)
        | _ -> None in
      let scrut' = aux ~anchored:false ~expected:None env eqs scope_tvars id_names scrut in
      let ann_otys = ann_to_otys ctx scope_tvars ann in
      let inferred_scrut = infer_oty ctx env eqs scope_tvars scrut' in
      let scrut_oty, scrut_anchor =
        match inferred_scrut, ann_otys with
        | Some (st, st_anch), Some (at, _) ->
          (match unify_oty ~prim_typs:ctx.prim_typs eqs st at with
           | eqs' ->
             if st_anch && IntSet.is_empty (specialized_ovars eqs eqs' st)
             then st, `Anchored
             else apply_eqs eqs' st, (if st_anch then `Specialized st else `Unanchored)
           | exception Ocaml_type_clash _ -> st, anchor st_anch)
        | Some (st, st_anch), None -> st, anchor st_anch
        | None, Some (at, _) -> at, `Unanchored
        | None, None -> OVar (fresh_ovar ctx), `Unanchored in
      let body_expected, body_anchored =
        match expected, ann_otys with
        | Some _, _ -> expected, anchored
        | None, Some (_, rt) -> Some rt, false
        | None, None -> None, false in
      let lam' =
        postprocess_lam ~is_match:true ~scrut_anchor ~body_anchored env eqs scope_tvars id_names
          ann cls lam_loc scrut_oty body_expected in
      App (lam', scrut', loc)
    | App (e1, e2, loc) ->
      let e1' = aux ~applied:true ~anchored:false ~expected:None env eqs scope_tvars id_names e1 in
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
      let ann = fun_types ctx ~anchored cls ann in
      let scrut_oty, body_expected, is_anchored =
        lam_target_otys ctx ~anchored ~expected eqs scope_tvars ann in
      postprocess_lam ~scrut_anchor:(anchor is_anchored) ~body_anchored:is_anchored
        env eqs scope_tvars id_names ann cls loc scrut_oty body_expected
    | (AssertFalse _ | Hole _) as e -> e
    | RuntimeFailure (e, loc) ->
      RuntimeFailure (aux ~anchored:false ~expected:None env eqs scope_tvars id_names e, loc)
    (* Assertions are statically guaranteed to hold. *)
    | AssertLeq (_, _, e, _) | AssertEqty (_, _, e, _) ->
      aux ~applied ~anchored ~expected env eqs scope_tvars id_names e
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
        | eqs', bindings ->
          eqs', generalize_bindings ~scrut_tys:[e1_ty] eqs' scope_tvars env bindings @ env
        | exception Ocaml_type_clash _ -> eqs, env in
      let e2' = aux ~anchored ~expected env' eqs' scope_tvars id_names e2 in
      Letin (docu, p', e1', e2', loc)
    | ExLam (ety_id, cls, loc) ->
      let scrut_oty, body_expected, is_anchored =
        lam_target_otys ctx ~anchored ~expected eqs scope_tvars None in
      postprocess_clauses ~scrut_anchor:(anchor is_anchored) ~body_anchored:is_anchored
        ~wrap:(fun cls' -> ExLam (ety_id, cls', loc))
        env eqs scope_tvars id_names None cls loc scrut_oty body_expected

  and postprocess_lam ?(is_match=false) ~scrut_anchor ~body_anchored env eqs scope_tvars id_names
      ann cls lam_loc scrut_oty body_expected =
    postprocess_clauses ~is_match ~scrut_anchor ~body_anchored
      ~wrap:(fun cls' -> Lam ((ann, None), cls', lam_loc))
      env eqs scope_tvars id_names ann cls lam_loc scrut_oty body_expected

  and postprocess_clauses ?(is_match=false) ~scrut_anchor ~body_anchored ~wrap env eqs scope_tvars id_names
      ann cls lam_loc scrut_oty body_expected =
    (* Drop type-impossible patterns before traversing their guards or bodies. *)
    let live_with_env =
      List.filter_map (fun ((p, _, _) as cl) ->
          match check_match_pat ctx eqs p scrut_oty scrut_anchor with
          | exception Ocaml_type_clash _ -> None
          | eqs', bindings -> Some (cl, eqs', bindings))
        cls in
    if live_with_env = [] then
      let empty_ty ~for_refutation ty =
        is_uninhabited ctx ~for_refutation ~depth:3 ~visited:CNames.empty eqs ty in
      let empty ~for_refutation = empty_ty ~for_refutation scrut_oty in
      let fallback body = Lam ((ann, None), [One lam_loc, [], body], lam_loc) in
      let bare = Lam ((ann, Some None), [], lam_loc) in
      (* OCaml checks a bare refutation against the type it sees. When that
         type is already empty, the specialized one need not be printable. *)
      let visible_empty =
        match scrut_anchor with
        | `Specialized visible -> empty_ty ~for_refutation:true visible
        | `Anchored | `Unanchored -> false in
      if visible_empty then bare
      else if empty ~for_refutation:true then
        if scrut_anchor = `Anchored then bare
        else
          match oty_to_printable_typ id_names eqs scrut_oty with
          | Some ty -> Lam ((ann, Some (Some ty)), [], lam_loc)
          | None -> fallback (AssertFalse lam_loc)
      else if empty ~for_refutation:false then fallback (AssertFalse lam_loc)
      else
        (* The patterns clash, but a value can still reach the end of
           the match. Qualify the names against source bindings. *)
        let var name = Var ("Stdlib." ^ name, lam_loc) in
        let exn = Cons (CNam "Stdlib.Match_failure",
                        [var "__FILE__"; var "__LINE__"; Arith (Num 0, lam_loc)], lam_loc) in
        fallback (App (var "raise", exn, lam_loc))
    else
      (* Multiple uses of a polymorphic scrutinee can have distinct
         instances even when [pr_expr] retains several match arms. *)
      let scrut_tys = match scrut_anchor with
        | `Specialized visible -> [visible; scrut_oty]
        | _ -> [scrut_oty] in
      let processed =
        List.map (fun ((p, guards, body), eqs', bindings) ->
            let bindings =
              if is_match then generalize_bindings ~scrut_tys eqs' scope_tvars env bindings
              else bindings in
            let env' = bindings @ env in
            let guards' =
              List.map (map_guard
                          (aux ~anchored:false ~expected:None env' eqs' scope_tvars id_names))
                guards in
            let body' =
              aux ~anchored:body_anchored ~expected:body_expected env' eqs' scope_tvars id_names body in
            let clause = p, guards', body' in
            (match ctx.joinable with
             | Some joinable when from_or_pattern lam_loc clause ->
               Option.iter (fun own -> joinable := (p, own) :: !joinable)
                 (alternative_clause ctx ~scrut_anchor ~body_expected env scope_tvars
                    id_names eqs (clause, eqs', bindings) scrut_oty)
             | _ -> ());
            clause)
          live_with_env in
      wrap (emitted_clauses processed) in
  let e = aux ~anchored ~expected env IntMap.empty scope_tvars id_names e in
  let e = separate_sequences ~bound:(List.mem_assoc builtin_progseq env) e in
  refuse_unwritable e;
  e

let rec map_types f e =
  let e = match e with
    | Lam ((ann, refuted), cls, loc) ->
      let ann = Option.map (fun (arg, ret) -> f arg, f ret) ann in
      Lam ((ann, Option.map (Option.map f) refuted), cls, loc)
    | Letrec (docu, ((vs, phi, ty), nested, prov), x, e1, e2, loc) ->
      Letrec (docu, ((vs, phi, f ty), nested, prov), x, e1, e2, loc)
    | e -> e in
  map_subexprs (map_types f) e

(* The type variables of a constructor that a pattern can bind for OCaml. If it
   binds any, it has to bind the [hidden] ones, which the constructor's result
   type does not mention. It can also bind those [nested] in a parameter of that
   type, which are hidden where the parameter is unknown. The names stand in the
   types of the arguments, so one has to mention the variable.
   OCaml takes no names for a constructor that mentions a hidden type only as
   the parameter of an [external type] that drops it. The expansion is OCaml
   text, so any external type may be such a one. *)
let bindable_type_vars ctx {c_decl = args, c_args; c_res; _} =
  let rec exposed vs = function
    | TCons (c, _) when CNames.mem c ctx.prim_typs -> vs
    | TCons (_, tys) -> List.fold_left exposed vs tys
    | Fun (a, b) -> exposed (exposed vs a) b
    | (TVar _ | Alien _) as ty -> VarSet.union vs (fvs_typ ty) in
  let types tys = VarSet.filter (fun v -> var_sort v = Type_sort) (fvs_typs tys) in
  let hidden = VarSet.diff (types args) (types c_args) in
  let owner_is_prim = match c_res with
    | OCons (c, _) -> CNames.mem c ctx.prim_typs
    | _ -> true in
  let exposed = List.fold_left exposed VarSet.empty args in
  if owner_is_prim || not (VarSet.subset hidden exposed) then None
  else
    let nested = types (List.filter (function TVar _ -> false | _ -> true) c_args)
    and parameters = types (List.filter (function TVar _ -> true | _ -> false) c_args) in
    Some (hidden, VarSet.inter exposed (VarSet.diff nested parameters))

(* Name the types that the patterns of [e] hide and its annotations mention.
   Returns the names that each pattern binds with the types of its arguments,
   where [_] stands for a type that the pattern does not bind. *)
let name_hidden_types ctx copies (vs, _, _) e =
  if not ctx.name_hidden then e, [] else
  let mentioned = ref (vars_of_list vs) in
  ignore (map_types (fun ty -> mentioned := VarSet.union !mentioned (fvs_typ ty); ty) e);
  let name_pattern (used, names, binders as acc) (p, k, copies) =
    match Option.bind (Hashtbl.find_opt ctx.constrs k) (fun ci ->
        Option.map (fun vars -> fst ci.c_decl, vars) (bindable_type_vars ctx ci)) with
    | None -> acc
    | Some (args, (hidden, nested)) ->
      let copies = List.filter (fun (v, w) ->
          VarSet.mem w !mentioned && (VarSet.mem v hidden || VarSet.mem v nested)) copies in
      if copies = [] then acc else
      let used, bound = VarSet.fold (fun v (used, bound) ->
          let name = next_var used Type_sort in
          VarSet.add name used, VarMap.add v name bound)
          (add_vars (List.map fst copies) hidden) (used, VarMap.empty) in
      let names = List.fold_left (fun names (v, w) ->
          VarMap.add w (VarMap.find v bound) names) names copies in
      let shown = VarSet.fold (fun v shown ->
          if var_sort v <> Type_sort || VarMap.mem v shown then shown
          else VarMap.add v (VId (Type_sort, 0)) shown) (fvs_typs args) bound in
      used, names,
      (p, (k, varmap_codom bound, List.map (hvsubst_typ shown) args)) :: binders in
  let _, names, binders =
    List.fold_left name_pattern (!mentioned, VarMap.empty, []) (List.rev copies) in
  (if VarMap.is_empty names then e else map_types (hvsubst_typ names) e), binders

(* A package is opened by a pattern around the source pattern. *)
let pr_hidden_types binders = function
  | PCons (k, ps, _) as p ->
    let key = match k, ps with
      | Extype _, [p] -> p
      | _ -> p in
    List.find_map (fun (q, (k', vs, args)) ->
        if q == key && k' = k then
          Some ((fun ppf -> pr_type_params ppf (vs, [])),
                (fun ppf -> pr_sep_list " *" pr_ty ppf args))
        else None) binders
  | _ -> None

(* No external type declares a constructor that the exporter names itself. *)
let is_source_constr = function
  | Extype _ -> false
  | CNam _ | Record _ -> true

(* The built-in types that lose a constructor to an external type of [group]. *)
let captured_builtins group =
  let constructors = List.fold_left (fun names -> function
      | IPrimTyp (_, _, _, text, _) -> Lexer.add_external_constructors text names
      | _ -> names) Strings.empty group in
  let captured names = List.exists (fun name -> Strings.mem name constructors) names in
  CNames.union
    (if captured ["true"; "false"] then CNames.singleton booltype else CNames.empty)
    (if captured ["()"] then CNames.singleton tuple else CNames.empty)

let expected_fixes_owner eqs expected c_n =
  match Option.map (deref eqs) expected with
  | Some (OCons (c, _)) -> c = c_n
  | _ -> false

let unit_owner ~shadowable eqs expected =
  if CNames.mem tuple shadowable && not (expected_fixes_owner eqs expected tuple)
  then Some (tuple, 0) else None

(* Collect per-occurrence owner annotations for constructor patterns whose
   owner may be shadowed by an [external type] and is not fixed by OCaml's
   known expected type [known_ty]. *)
let collect_pat_annots ctx ~shadowable ~pat_annots eqs known_ty pat =
  let rec go eqs known_ty = function
    | Zero _ | One _ | PVar _ -> ()
    | PAnd (p1, p2, _) ->
      go eqs known_ty p1;
      go eqs known_ty p2
    | PCons (CNam "Tuple", [], _) as p ->
      Option.iter (fun owner -> pat_annots := (p, owner) :: !pat_annots)
        (unit_owner ~shadowable eqs known_ty)
    | PCons (CNam "Tuple", pats, _) ->
      List.iter2 (go eqs) (component_types eqs known_ty pats) pats
    | PCons (k, pats, _) as p ->
      (match Hashtbl.find_opt ctx.constrs k with
       | None ->
         List.iter (go eqs None) pats
       | Some ci ->
         let arg_tys, res_ty = instantiate_constr ctx ci in
         let owner_is_prim =
           match res_ty with
           | OCons (c_n, c_res_args) ->
             if is_source_constr k
                && CNames.mem c_n shadowable
                && not (expected_fixes_owner eqs known_ty c_n) then
               pat_annots := (p, (c_n, List.length c_res_args)) :: !pat_annots;
             CNames.mem c_n ctx.prim_typs
           | _ -> false in
         (* An external type's InvarGenT constructor signature can be more
            specific than the underlying OCaml constructor, so do not trust
            its payload types to disambiguate sub-patterns. *)
         if not owner_is_prim && List.length pats = List.length arg_tys then
           let eqs' =
             match known_ty with
             | Some kt ->
               (try unify_oty ~prim_typs:ctx.prim_typs eqs kt res_ty
                with Ocaml_type_clash _ -> eqs)
             | None -> eqs in
           List.iter2 (fun sub_p aty ->
               go eqs' (Some (apply_eqs eqs' aty)) sub_p)
             pats arg_tys
         else
           List.iter (go eqs None) pats) in
  if not (CNames.is_empty shadowable) then go eqs known_ty pat

(* Read-only pass over postprocessed expressions tracking only types OCaml
   sees without [-full_annot], ignoring unprinted [ann] annotations. *)
let owner_annots ctx ~shadowable ~expected env scope_tvars e =
  if CNames.is_empty shadowable then [], []
  else
    let cons_annots = ref [] in
    let pat_annots = ref [] in
    let rec go ~expected env eqs scope_tvars = function
      | Var _ | String _ | AssertFalse _ | Hole _ -> ()
      | Arith (op, _) ->
        List.iter (go ~expected:None env eqs scope_tvars) (arith_operands op)
      | RuntimeFailure (e1, _) ->
        go ~expected:None env eqs scope_tvars e1
      | AssertLeq (_, _, e1, _) | AssertEqty (_, _, e1, _) ->
        go ~expected env eqs scope_tvars e1
      | Cons (CNam "Tuple", [], _) as e ->
        Option.iter (fun owner -> cons_annots := (e, owner) :: !cons_annots)
          (unit_owner ~shadowable eqs expected)
      | Cons (CNam "Tuple", args, _) ->
        List.iter2 (fun exp a -> go ~expected:exp env eqs scope_tvars a)
          (component_types eqs expected args) args
      | Cons (k, args, _) as e ->
        (match Hashtbl.find_opt ctx.constrs k with
         | None ->
           List.iter (go ~expected:None env eqs scope_tvars) args
         | Some ci ->
           let arg_tys, res_ty = instantiate_constr ctx ci in
           let owner_is_prim =
             match res_ty with
             | OCons (c_n, c_res_args) ->
               if is_source_constr k
                  && CNames.mem c_n shadowable
                  && not (expected_fixes_owner eqs expected c_n) then
                 cons_annots := (e, (c_n, List.length c_res_args)) :: !cons_annots;
               CNames.mem c_n ctx.prim_typs
             | _ -> false in
           (* Do not trust specialized payload types on external-type
              constructors: OCaml sees the opaque external constructor's own
              polymorphic signature, not the narrower [datacons] declaration. *)
           if not owner_is_prim && List.length args = List.length arg_tys then
             let eqs_args =
               match expected with
               | Some exp_ty ->
                 (try unify_oty ~prim_typs:ctx.prim_typs eqs res_ty exp_ty
                  with Ocaml_type_clash _ -> eqs)
               | None -> eqs in
             List.iter2 (fun a aty ->
                 go ~expected:(Some (apply_eqs eqs_args aty))
                   env eqs scope_tvars a)
               args arg_tys
           else
             List.iter (go ~expected:None env eqs scope_tvars) args)
      | App (Lam (_, cls, _), scrut, _) ->
        (* Single-argument [App (Lam _, scrut)] prints as [if], local [let]
           (for a single guard-free clause), or [match], where OCaml types
           [scrut] before [cls]. *)
        go ~expected:None env eqs scope_tvars scrut;
        let known_scrut =
          match infer_oty ~owner_mode:true ctx env eqs scope_tvars scrut with
          | Some (st, true) -> Some st
          | _ -> None in
        let generalize = match cls with [_, [], _] -> true | _ -> false in
        go_clauses ~generalize ~known_scrut ~body_expected:expected
          env eqs scope_tvars cls
      | App (App (Var (f, _), e1, _), e2, _) when f = sequence_operator ->
        go ~expected:None env eqs scope_tvars e1;
        go ~expected:None env eqs scope_tvars e2
      | App _ as exp ->
        (* Multi-argument applications flatten via [collect_apps] in
           [Terms.pr_expr], so a [Lam] at the head prints as a function
           expression typed before its arguments. *)
        (match collect_apps exp with
         | [] -> ()
         | head :: args ->
           go ~expected:None env eqs scope_tvars head;
           let rec go_args cur_fn = function
             | [] -> ()
             | arg :: rest ->
               let arg_expected =
                 match infer_oty ~owner_mode:true ctx env eqs scope_tvars cur_fn with
                 | Some (ft, true) ->
                   (match deref eqs ft with
                    | OFun (a, _) -> Some a
                    | _ -> None)
                 | _ -> None in
               go ~expected:arg_expected env eqs scope_tvars arg;
               go_args (App (cur_fn, arg, dummy_loc)) rest in
           go_args head args)
      | Lam (_, cls, _) | ExLam (_, cls, _) ->
        let known_scrut, body_expected =
          match Option.map (deref eqs) expected with
          | Some (OFun (a, r)) -> Some a, Some r
          | _ -> None, None in
        go_clauses ~generalize:false ~known_scrut ~body_expected
          env eqs scope_tvars cls
      | Letrec (_, (sch, _, _), x, e1, e2, _) ->
        let _, vs_ids, scope1, _, oty =
          scheme_with_scope ctx scope_tvars IntMap.empty sch in
        let env' = (x, ((vs_ids, oty), true)) :: env in
        go ~expected:(Some oty) env' eqs scope1 e1;
        go ~expected env' eqs scope_tvars e2
      | Letin (_, p, e1, e2, _) ->
        go ~expected:None env eqs scope_tvars e1;
        let e1_ty, e1_anch =
          match infer_oty ~owner_mode:true ctx env eqs scope_tvars e1 with
          | Some (t, true) -> t, true
          | _ -> OVar (fresh_ovar ctx), false in
        let known_ty = if e1_anch then Some e1_ty else None in
        collect_pat_annots ctx ~shadowable ~pat_annots eqs known_ty p;
        let eqs', env' =
          match check_pat ~strict_prim:true ~anchored:e1_anch ctx eqs p e1_ty with
          | eqs', bindings ->
            let bindings = generalize_bindings ~scrut_tys:[e1_ty] eqs' scope_tvars env bindings in
            eqs', bindings @ env
          | exception Ocaml_type_clash _ -> eqs, shadow_pat_vars ctx env p in
        go ~expected env' eqs' scope_tvars e2

    and go_clauses ~generalize ~known_scrut ~body_expected env eqs scope_tvars cls =
      List.iter (fun (p, guards, body) ->
          collect_pat_annots ctx ~shadowable ~pat_annots eqs known_scrut p;
          let scrut_ty, scrut_anch =
            match known_scrut with
            | Some st -> st, true
            | None -> OVar (fresh_ovar ctx), false in
          let eqs', env' =
            match check_pat ~strict_prim:true ~anchored:scrut_anch ctx eqs p scrut_ty with
            | eqs', bindings ->
              let bindings =
                if generalize then
                  generalize_bindings ~scrut_tys:[scrut_ty] eqs' scope_tvars env bindings
                else bindings in
              eqs', bindings @ env
            | exception Ocaml_type_clash _ -> eqs, shadow_pat_vars ctx env p in
          List.iter (go ~expected:None env' eqs' scope_tvars) (guard_operands guards);
          go ~expected:body_expected env' eqs' scope_tvars body)
        cls in
    go ~expected env IntMap.empty scope_tvars e;
    !cons_annots, !pat_annots

let lookup_owner annots node =
  if annots = [] then None
  else
    match List.assq_opt node annots with
    | Some owner -> Some (fun ppf -> pr_constr_owner ppf owner)
    | None -> None

let pr_annot_rec ppf = function
  | LetRecNode (sch, b, _) ->
    fprintf ppf ":@ %a@ " pr_typscheme (sch, b)
  | _ -> ()

let has_anon_type_var t =
  VarSet.exists (function VId (Type_sort, _) -> true | _ -> false) (fvs_typ t)

let pr_annot_full ctx lettys ppf =
  (* An unknown parameter prints as [_], as when the function ignores it.
     Under a GADT pattern, OCaml can refuse a [_] for the result, unless the
     types that the pattern hides have names. The types beside it can bring
     OCaml an equation. *)
  let prints_fun_types ret =
    ctx.name_hidden
    || ctx.bind_types && not (has_anon_type_var (return_type ret)) in
  let prints_types arg ret =
    ctx.name_hidden || not (has_anon_type_var arg || has_anon_type_var ret) in
  function
  | LetRecNode (sch, b, _) ->
    fprintf ppf ":@ %a@ " pr_typscheme (sch, b)
  | LamNode (Some (arg, ret), _) when prints_types arg ret ->
    fprintf ppf ":@ %a -> %a)" pr_ty arg pr_ty ret
  | MatchVal (Some (arg, ret), _) ->
    fprintf ppf ":@ %a)" pr_ty arg
  | MatchRes (Some (arg, ret), _) ->
    fprintf ppf ") :@ %a)" pr_ty ret
  | LamOpen (Some (arg, ret), _) when prints_types arg ret ->
    fprintf ppf "("
  | FunOpen (Some (_, ret), _) when prints_fun_types ret ->
    fprintf ppf "("
  | FunNode (Some (arg, ret), _) when prints_fun_types ret ->
    fprintf ppf ":@ %a -> %a)" pr_ty arg pr_ty ret
  | MatchValOpen (Some _, _) ->
    fprintf ppf "("
  | MatchResOpen (Some _, _)->
    fprintf ppf "(("
  | LetInOpen (Some _, _) -> if lettys then fprintf ppf "("
  | LetInNode (Some (arg, ret), _) ->
    if lettys then fprintf ppf ":@ %a)" pr_ty arg

  | LamNode _ | LamOpen _ | FunNode _ | FunOpen _
  | MatchVal (None, _) | MatchRes (None, _)
  | MatchValOpen (None, _) | MatchResOpen (None, _)
  | LetInOpen (None, _) | LetInNode (None, _) -> ()


let rec pr_expr ctx ?(cons_annots = []) ?(pat_annots = []) ~hidden_types funtys lettys ppf =
  let export_if = "if", "then", "else" in
  let export_progseq = "", ";", "" in
  let export_runtime_failure = ctx.runtime_failure in
  let pr_ann =
    if funtys || lettys
    then pr_annot_full ctx lettys else pr_annot_rec in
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
  let export_cons_type e =
    with_record_owner ctx expr_constructor (lookup_owner cons_annots) e in
  let export_pat_type p =
    with_record_owner ctx pattern_constructor (lookup_owner pat_annots) p in
  let export_pat_vars = pr_hidden_types hidden_types in
  (* OCaml tries the guard with the first alternative that matches, where a
     clause of its own would let the next alternative try. *)
  let joins_alternatives (p1, guards, body1) (p2, _, body2) =
    let own p = Option.bind ctx.joinable (fun joinable -> List.assq_opt p !joinable) in
    match own p1, own p2 with
    | Some own1, Some own2 ->
      let names_refined own body =
        not (VarSet.is_empty own.own_refined)
        && not (VarSet.disjoint own.own_refined (free_type_variables (fun ppf ->
            pr_expr ctx ~cons_annots ~pat_annots ~hidden_types funtys lettys ppf body))) in
      (guards = [] || disjoint_pats p1 p2)
      && List.map fst own1.own_binders = List.map fst own2.own_binders
      && (let types own = List.map snd own.own_binders in
          if own1.own_refines || own2.own_refines then
            types own1 = types own2
            && List.for_all (fun ty ->
                IntSet.is_empty (free_ovars_oty IntMap.empty IntSet.empty ty)) (types own1)
          else same_types (own1.own_scrutinee :: types own1)
              (own2.own_scrutinee :: types own2))
      && not (names_refined own1 body1) && not (names_refined own2 body2)
    | _ -> false in
  Terms.pr_expr ~export_var:value_name ~branch_result_type ~export_refutation
    ~export_cons_type ~export_pat_type ~export_pat_vars ~joins_alternatives ~export_if
    ~export_record:(written_as_record ctx) ~export_record_type:(record_owner ctx)
    ~export_bool:bools ~export_cons_name:(constructor_name ctx)
    ~export_progseq ~export_runtime_failure pr_ann ppf

let pr_rhs_docu ppf = function
  | None -> ()
  | Some doc -> fprintf ppf "@ (**%s*)" doc

let pr_constr ctx c_n ppf (docu, k, vs, phi, args, c_args) =
  let name = constructor_name ctx k in
  let res = TCons (c_n, c_args) in
  match vs, phi, args with
  | [], [], [] ->
    fprintf ppf "@[<2>| %s@ :@ %a%a@]" name
      pr_ty res pr_rhs_docu docu
  | [], [], args ->
    fprintf ppf "@[<2>| %s@ :@ %a@ ->@ %a%a@]" name
      (pr_sep_list " *" pr_ty) args pr_ty res pr_rhs_docu docu
  | vs, [], [] ->
    fprintf ppf "@[<2>| %s@ :@ (*∀%a.*)@ %a%a@]" name
      (pr_sep_list "," pr_tyvar) vs
      pr_ty res pr_rhs_docu docu
  | vs, phi, [] ->
    fprintf ppf "@[<2>| %s@ :@ (*∀%a[%a].*)@ %a%a@]" name
      (pr_sep_list "," pr_tyvar) vs
      pr_formula phi pr_ty res pr_rhs_docu docu
  | vs, [], args ->
    fprintf ppf "@[<2>| %s@ :@ (*∀%a.*)%a@ ->@ %a%a@]" name
      (pr_sep_list "," pr_tyvar) vs
      (pr_sep_list " *" pr_ty) args pr_ty res pr_rhs_docu docu
  | vs, phi, args ->
    fprintf ppf "@[<2>| %s@ :@ (*∀%a[%a].*)%a@ ->@ %a%a@]" name
      (pr_sep_list "," pr_tyvar) vs
      pr_formula phi
      (pr_sep_list " *" pr_ty) args pr_ty res pr_rhs_docu docu

let pr_test_line ctx funtys lettys ppf (e, hidden_types, cons_annots, pat_annots) =
  fprintf ppf "assert@ (%a);"
    (pr_expr ctx ~cons_annots ~pat_annots ~hidden_types funtys lettys) e

(* External type expansions refer to type parameters by fixed OCaml names:
   'a..'z, then 'a1..'z1, 'a2..'z2, matching OCaml's Printtyp. *)
let external_type_var_names = "abcdefghijklmnopqrstuvwxyz"

let external_type_var i =
  let count = String.length external_type_var_names in
  let letter = external_type_var_names.[i mod count] in
  let suffix = i / count in
  if suffix = 0 then Printf.sprintf "'%c" letter
  else Printf.sprintf "'%c%d" letter suffix

let pr_ty_vars ppf sorts =
  match List.filter ((=) Type_sort) sorts with
  | [] -> ()
  | [_] -> fprintf ppf "%s " (external_type_var 0)
  | sorts ->
    fprintf ppf "(%a) "
      (pr_sep_list "," pp_print_string)
      (List.mapi (fun i _ -> external_type_var i) sorts)

let pr_typ_item ctx ~kw constrs ppf = function
  | ITypConstr (docu, c_n, sorts, _, _) as item ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    let cns = try List.assoc c_n constrs with Not_found -> [] in
    if stands_for_builtin constrs item
    then
      fprintf ppf "@[<2>(** %s %a%a = built-in *)@]@\n"
        kw pr_ty_wildcards sorts pr_tycns c_n
    else (match cns with
    | [docu, (Record (_, fields) as k), vs, phi, args, c_args] when written_as_record ctx k ->
      Option.iter (fprintf ppf "(**%s*)@\n") docu;
      let pr_params ppf = match List.filter typ_is_type c_args with
        | [] -> ()
        | [ty] -> fprintf ppf "%a " pr_ty ty
        | tys -> fprintf ppf "(%a) " (pr_sep_list "," pr_ty) tys in
      let pr_scheme ppf = match vs, phi with
        | [], [] -> ()
        | vs, [] -> fprintf ppf "@ (*∀%a.*)" (pr_sep_list "," pr_tyvar) vs
        | vs, phi ->
          fprintf ppf "@ (*∀%a[%a].*)" (pr_sep_list "," pr_tyvar) vs pr_formula phi in
      fprintf ppf "@[<2>%s %t%a =%t@ @[<1>{%a}@]@]@\n" kw pr_params pr_tycns c_n pr_scheme
        (pr_sep_list ";" (fun ppf (f, ty) ->
             fprintf ppf "@[<2>%s@ :@ %a@]" (value_name f) pr_ty ty)) (List.combine fields args)
    | [] ->
      fprintf ppf "@[<2>%s %a%a =@ %s@]@\n"
        kw pr_ty_wildcards sorts pr_tycns c_n
        (synthesized_name ctx (cns_str c_n ^ "_phantom"))
    | cns ->
      fprintf ppf "@[<2>%s %a%a =@\n%a@]@\n"
        kw pr_ty_wildcards sorts pr_tycns c_n
        (pr_line_list "" (pr_constr ctx c_n)) cns)
  | IPrimTyp (docu, c_n, sorts, expansion, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>%s %a%a@ =@ %s@]@\n"
      kw pr_ty_vars sorts pr_tycns c_n expansion
  | _ -> assert false

type compared_value = {
  value : string;
  scheme : typ_scheme;
  written_in_ocaml : bool;
}

let binds_variable = function
  | One _ | PVar _ -> true
  | Zero _ | PAnd _ | PCons _ -> false

(* Each equation can double the type that the next one gets, so the size of a
   solved type is exponential in that of its scheme. Below this limit it stays
   under a million. *)
let max_equated_size = 64

(* OCaml has no equations in a type scheme, so give it the instance that they
   select. It would read the variables of ['a -> 'b] as unrelated. *)
let promised_type (vs, phi, ty as sch) =
  let equations, phi = List.partition (function
      | Eqty (ty, _, _) -> typ_is_type ty
      | _ -> false) phi in
  if equations = [] then Ok sch
  else if List.fold_left (fun n eqn -> n + atom_size eqn) (typ_size ty) equations
          > max_equated_size then
    Error "The equations in its type are too long."
  else match (unify ~use_quants:false empty_q equations).cnj_typ with
    | sb -> Ok (List.filter (fun v -> not (VarMap.mem v sb)) vs, phi, subst_typ sb ty)
    | exception Contradiction _ -> Error "The equations in its type contradict each other."

(* OCaml checks the type that the export states for any other value. The type of
   an [external let] has variables that OCaml may instantiate, and a declaration
   need not quantify them. A type without variables has no instance. *)
let compared_values_of_item item =
  let compared ~written_in_ocaml (value, (_, _, ty as scheme)) =
    if VarSet.exists (fun v -> var_sort v = Type_sort) (fvs_typ ty)
    then Some {value; scheme; written_in_ocaml} else None in
  match item with
  | IPrimVal (_, name, sch, Right _, _) ->
    List.filter_map (compared ~written_in_ocaml:true) [name, sch]
  | ILetVal (_, p, _, _, bound_schs, _, _, _) when not (binds_variable p) ->
    List.filter_map (compared ~written_in_ocaml:false) bound_schs
  | _ -> []

let compared_values prog = List.concat_map compared_values_of_item prog

let comparison_file part index =
  Printf.sprintf "%s %d"
    (match part with `Value -> "compared value" | `Signature -> "promised type") index

(* The signature follows the value, because a later definition can take its name.
   The line directives make [ocamlc] tell a mismatch from an error of the
   signature itself, and both from an error of the text after them. A file name
   identifies the value, since a long signature takes several lines. *)
let pr_comparisons ctx ppf item =
  List.iter (fun {value; _} ->
      let index = !(ctx.next_compared) in
      incr ctx.next_compared;
      Option.iter (fun promised ->
          let name = value_name value in
          altsyn := true;
          fprintf ppf "# 1 %S@\nmodule _ : sig val %s : %a end =@\n"
            (comparison_file `Signature index) name pr_typsig promised;
          altsyn := false;
          fprintf ppf "# 1 %S@\nstruct let %s = %s end@\n# 1 \"export\"@\n"
            (comparison_file `Value index) name name)
        (ctx.compared index))
    (compared_values_of_item item)

let rec pr_struct_items ~funtys ~lettys ctx constrs env ppf defined shadowable prog =
  (*[*
  (match prog with
   | Item (_, item) :: _ ->
     Format.printf "OCaml-pr_struct_items:@ item=%a@\n%!" pr_sig_item item
   | _ -> ());
  *]*)
  match prog with
  | Item (_, IOrderDecl (docu, chains, _))::prog ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>(* order@ %a *)@]@\n" OrderDefs.pr_chains chains;
    pr_struct_items ~funtys ~lettys ctx constrs env ppf defined shadowable prog
  | Item (_, ILatticeDecl (docu, chains, _))::prog ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>(* lattice@ %a *)@]@\n" LatticeDefs.pr_chains chains;
    pr_struct_items ~funtys ~lettys ctx constrs env ppf defined shadowable prog
  | (Types group | Hidden_types (_, _, group) | Reveal (_, group) as item)::prog ->
    let types = declared_types constrs group in
    let pr_group ppf =
      altsyn := true;
      List.iteri (fun idx item ->
          pr_typ_item ctx ~kw:(if idx = 0 then "type" else "and") constrs ppf item) group;
      altsyn := false in
    let rename name =
      List.iter (fun c_n ->
          let revealed = CNameMap.find c_n ctx.revealed_names in
          type_names := CNameMap.add c_n (name revealed) !type_names) types in
    (match item with
     | Hidden_types (name, opened, _) ->
       fprintf ppf "module %s = struct@\n" name;
       List.iter (fprintf ppf "open! %s@\n") opened;
       pr_group ppf;
       fprintf ppf "end@\n";
       rename (fun revealed -> name ^ "." ^ revealed)
     | Reveal (name, _) -> fprintf ppf "include %s@\n" name; rename Fun.id
     | _ -> pr_group ppf);
    let defined = List.fold_right CNames.add types defined in
    (* An [IPrimTyp] can shadow every earlier type, every sibling in the same
       mutual [type ... and ...] group, and itself (when it aliases a type
       whose constructors come from an earlier scope). It shadows a built-in
       type only if it declares a constructor of that type. In a module, it
       shadows none yet. *)
    let shadowable = match item with
      | Hidden_types _ -> shadowable
      | _ when has_external_type group ->
        CNames.union (CNames.diff defined init_types)
          (CNames.union shadowable (captured_builtins group))
      | _ -> shadowable in
    pr_struct_items ~funtys ~lettys ctx constrs env ppf defined shadowable prog
  | Item (_, IPrimVal (docu, name, tysch, Left ext_def, _))::prog ->
    altsyn := true;
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>external@ %s@ :@ %a = \"%s\"@]@\n"
      (value_name name) pr_typsig tysch ext_def;
    altsyn := false;
    let env = (name, (scheme_to_oscheme ctx tysch, true)) :: env in
    pr_struct_items ~funtys ~lettys ctx constrs env ppf defined shadowable prog
  | Item (opened, (IPrimVal (docu, name, (_,_,ty as tysch), Right ext_def, _) as item))::prog ->
    let ext_def =
      String.concat "" (List.map (Printf.sprintf "let open! %s in ") opened) ^ ext_def in
    altsyn := true;
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    (match return_type ty with
     | TCons ((Extype _ as k), _) ->
       (* The author's text is in the scope of these parameters. *)
       let args =
         String.concat " "
           (List.mapi (fun i _ ->
                available_name (contains ext_def) ("a"^string_of_int i)) (arg_types ty)) in
       fprintf ppf "@[<2>let@ %s@ :@ %a =@ %s%s (%s%s%s)@]@\n"
         (value_name name) pr_typsig tysch
         (if args="" then "" else "fun "^args^" -> ")
         (constructor_name ctx k) (if args="" then "" else "(") ext_def
         (if args="" then "" else ") "^args)
     | _ ->
       fprintf ppf "@[<2>let@ %s@ :@ %a =@ %s@]@\n"
         (value_name name) pr_typsig tysch ext_def);
    altsyn := false;
    pr_comparisons ctx ppf item;
    let env = (name, (scheme_to_oscheme ctx tysch, true)) :: env in
    pr_struct_items ~funtys ~lettys ctx constrs env ppf defined shadowable prog
  | Item (_, ILetRecVal (docu, name, expr, tysch, [], elim_extypes, _, _))::prog ->
    let _, vs_ids, scope_tvars, id_names, oty =
      scheme_with_scope ctx VarMap.empty IntMap.empty tysch in
    let env = (name, ((vs_ids, oty), true)) :: env in
    let expr =
      postprocess ctx ~anchored:true ~expected:(Some oty) env scope_tvars id_names
        elim_extypes.opened expr in
    let expr, hidden_types = name_hidden_types ctx elim_extypes.copies tysch expr in
    let cons_annots, pat_annots =
      owner_annots ctx ~shadowable ~expected:(Some oty) env scope_tvars expr in
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>let rec@ %s :@ %a =@ %a@]@\n"
      (value_name name) pr_typscheme (tysch, false)
      (pr_expr ctx ~cons_annots ~pat_annots ~hidden_types funtys lettys) expr;
    pr_struct_items ~funtys ~lettys ctx constrs env ppf defined shadowable prog
  | Item (_, (ILetVal (docu, p, e, tysch, bound_schs, elim_extypes, _, _) as item))::prog ->
    refuse_pat p;
    let vdef = binds_variable p in
    let _, vs_ids, scope_tvars, id_names, oty =
      scheme_with_scope ctx VarMap.empty IntMap.empty tysch in
    let anchored = vdef || (ctx.bind_types && has_type_params tysch) in
    let e =
      postprocess ctx ~anchored ~expected:(Some oty) env scope_tvars id_names
        elim_extypes.opened e in
    let e, hidden_types = name_hidden_types ctx elim_extypes.copies tysch e in
    let cons_annots, pat_annots =
      owner_annots ctx ~shadowable
        ~expected:(if vdef then Some oty else None) env scope_tvars e in
    (* OCaml types a top-level [let pat = rhs] pattern before [rhs], so its
       shadowable constructors need annotations without relying on [e]. *)
    let top_pat_annots = ref [] in
    if not vdef then
      collect_pat_annots ctx ~shadowable ~pat_annots:top_pat_annots
        IntMap.empty None p;
    let export_pat_type p =
      with_record_owner ctx pattern_constructor (lookup_owner !top_pat_annots) p in
    let pr_body ppf = pr_expr ctx ~cons_annots ~pat_annots ~hidden_types funtys lettys ppf e in
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    let pr_pat =
      pr_export_pat ~export_var:value_name ~export_pat_type
        ~export_record:(written_as_record ctx)
        ~export_cons_name:(constructor_name ctx) bools in
    let vs, phi, ty = tysch in
    let in_scheme, hidden =
      VarSet.partition (fun v -> List.mem v vs) (free_type_variables pr_body) in
    (* A binding that packs a hidden type publishes the types of its variables
       alone. The body can still name a type of a component that it drops. *)
    let pr_body ppf =
      if VarSet.is_empty hidden then pr_body ppf
      else fprintf ppf "fun (type %a) ->@ (%t)"
          pr_type_params (VarSet.elements hidden, []) pr_body in
    (* OCaml allows [type a .] only on a variable. The body of another pattern
       still needs the names: its annotations can use them, and a GADT match
       refines them. A body under a compound pattern that names none of them
       keeps its type in a comment. The driver looks for a component to which
       OCaml then gives a less general type than the interface does. *)
    let binds_types = has_type_params tysch && match p with
      | PVar _ -> false
      | One _ -> true
      | Zero _ | PAnd _ | PCons _ ->
        ctx.bind_types || not (VarSet.is_empty in_scheme) in
    if binds_types then
      fprintf ppf "@[<2>let %a =@ fun (type %a) ->@ (%t :@ %a)@]@\n"
        pr_pat p pr_type_params (vs, phi) pr_body pr_ty ty
    else
      fprintf ppf "@[<2>let@ %a@ %s: %a%s =@ %t@]@\n"
        pr_pat p
        (if vdef then "" else "(*")
        pr_typscheme (tysch, false) (if vdef then "" else "*)")
        pr_body;
    pr_comparisons ctx ppf item;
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
    pr_struct_items ~funtys ~lettys ctx constrs env ppf defined shadowable prog
  | Item (_, ILetRecVal (docu, name, expr, tysch, tests, elim_extypes, _, _))::prog ->
    let _, vs_ids, scope_tvars, id_names, oty =
      scheme_with_scope ctx VarMap.empty IntMap.empty tysch in
    let env = (name, ((vs_ids, oty), true)) :: env in
    let expr =
      postprocess ctx ~anchored:true ~expected:(Some oty) env scope_tvars id_names
        elim_extypes.opened expr in
    let expr, hidden_types = name_hidden_types ctx elim_extypes.copies tysch expr in
    let cons_annots, pat_annots =
      owner_annots ctx ~shadowable ~expected:(Some oty) env scope_tvars expr in
    let tests =
      List.map (fun t ->
          let t' =
            postprocess ctx ~anchored:false ~expected:None env VarMap.empty IntMap.empty
              elim_extypes.opened t in
          let t', hidden_types =
            name_hidden_types ctx elim_extypes.copies ([], [], ty_unit) t' in
          let tc, tp =
            owner_annots ctx ~shadowable ~expected:None env VarMap.empty t' in
          t', hidden_types, tc, tp)
        tests in
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>let rec@ %s :@ %a =@ %a@]@\n@[<2>let %s =@ %a@ ()@]@\n"
      (value_name name) pr_typscheme (tysch, false)
      (pr_expr ctx ~cons_annots ~pat_annots ~hidden_types funtys lettys) expr
      (if CNames.mem tuple shadowable then sprintf "(() : %s)" full_unit_name else "()")
      (pr_line_list "" (pr_test_line ctx funtys lettys)) tests;
    pr_struct_items ~funtys ~lettys ctx constrs env ppf defined shadowable prog
  | Item (_, IValConstr (_, name, vs, _, args, c_n, c_args, _, _))::prog ->
    Hashtbl.replace ctx.constrs name (make_constr_info ctx c_n vs args c_args);
    pr_struct_items ~funtys ~lettys ctx constrs env ppf defined shadowable prog
  | Item (_, (ITypConstr _ | IPrimTyp _))::_ -> assert false
  | [] -> ()

let pr_program ~compared ~or_patterns ~bind_types ~name_hidden ~funtys ~lettys ppf prog =
  (* An incomplete program has no OCaml export; refuse before printing
     anything (#432). *)
  (match List.concat_map annot_item_holes prog with
   | loc :: _ ->
     raise (Report_toplevel
              ("typed hole: no OCaml is written for an incomplete program", Some loc))
   | [] -> ());
  let declared = List.fold_left (fun types -> function
      | ITypConstr (_, name, _, _, _) | IPrimTyp (_, name, _, _, _) -> CNames.add name types
      | _ -> types) CNames.empty prog in
  type_names := choose_type_names (CNames.union init_types declared);
  let constrs = List.filter_map
      (function
        | IValConstr (docu, name, vs, phi, args, c_n, c_args, _, _) ->
          Some (c_n, (docu, name, vs, phi, args, c_args))
        | _ -> None)
      prog in
  let constrs = collect constrs in
  let ctx = build_ocaml_ctx ~compared ~bind_types ~name_hidden ~or_patterns constrs prog in
  (*[* Format.printf "pr_struct: cns key,count=@\n%a@\n%!"
    (pr_sep_list "|" (fun ppf (n,cs) -> fprintf ppf "%s(#=%d) "
                         (cns_str n) (List.length cs))) constrs; *]*)
  let init_defined = CNames.diff init_types declared in
  fprintf ppf "type num = float@\ntype integer = int@\n";
  pr_struct_items ~funtys ~lettys ctx constrs [] ppf init_defined CNames.empty
    (declare_before_use constrs (group_types constrs init_defined prog))

let pr_ml_comparing = pr_program
let pr_ml_without_or_patterns = pr_program ~compared:(fun _ -> None) ~or_patterns:false
let pr_ml_with_or_patterns = pr_program ~compared:(fun _ -> None) ~or_patterns:true
let pr_ml = pr_ml_with_or_patterns ~bind_types:false ~name_hidden:false
let pr_ml_binding_types = pr_ml_with_or_patterns ~bind_types:true ~name_hidden:false
let pr_ml_naming_types = pr_ml_with_or_patterns ~bind_types:true ~name_hidden:true
