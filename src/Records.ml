open Defs
open Terms

type label = string * loc

let error loc fmt =
  Printf.ksprintf (fun msg -> raise (Report_toplevel (msg, Some loc))) fmt

let refuse_repeated labels =
  ignore (List.fold_left (fun seen (f, loc) ->
      if List.mem f seen then error loc "The field %s is given twice" f;
      f :: seen) [] labels)

let check_declaration name vs (result, result_loc) phi fields =
  refuse_repeated (List.map fst fields);
  let unlisted free = VarSet.choose_opt (VarSet.diff free (vars_of_list vs)) in
  Option.iter (fun v ->
      error result_loc "The declaration of record %s does not list %s" name (var_str v))
    (unlisted (fvs_typ result));
  List.iter (fun ((f, loc), ty) ->
      Option.iter (fun v ->
          error loc "The field %s uses %s, which the declaration of record %s does not list"
            f (var_str v) name) (unlisted (fvs_typ ty))) fields;
  List.iter (fun atom ->
      Option.iter (fun v ->
          error (atom_loc atom)
            "The constraint uses %s, which the declaration of record %s does not list"
            (var_str v) name) (unlisted (fvs_atom atom))) phi

(* No type has an empty name or a keyword for its name. The arguments of an
   unresolved node alternate between the place of a label and its value. *)
let unresolved labels = Record ("", List.map fst labels)
let updated = Record ("with", [])

let construction fields loc =
  let labels = List.map fst fields in
  refuse_repeated labels;
  Cons (unresolved labels,
        List.concat_map (fun ((_, at), e) -> [Cons (tuple, [], at); e]) fields, loc)

let pattern fields loc =
  let labels = List.map fst fields in
  refuse_repeated labels;
  PCons (unresolved labels, List.concat_map (fun ((_, at), p) -> [One at; p]) fields, loc)

let update record fields loc =
  Letin (None, PCons (updated, [], loc), record, construction fields loc, loc)

let access record (f, at) loc =
  Letin (None, pattern [(f, at), PVar (f, loc)] loc, record, Var (f, loc), loc)

let rec labelled place labels args = match labels, args with
  | f :: labels, at :: arg :: args -> ((f, place at), arg) :: labelled place labels args
  | _ -> []

(* {2 Known types}

   One unification finds the types that follow from written types and
   declarations. It never fails: inference reports a mismatch.

   A variable that starts with [?] stands for a type that is not known yet, as a
   variable does in the inference of OCaml. One that starts with [!] is a variable of a
   written type, or a type that a constructor or a package hides. *)

let counted mark =
  let count = ref 0 in
  fun () -> incr count; TVar (VNam (Type_sort, mark ^ string_of_int !count))
let unknown = counted "?"
let fixed = counted "!"

(* [typ_sort] would multiply out the numbers of an index, which can be too many. *)
let is_type = function
  | TVar v -> var_sort v = Type_sort
  | TCons _ | Fun _ -> true
  | Alien _ -> false

let is_unknown = function
  | TVar (VNam (_, name)) -> name.[0] = '?'
  | _ -> false

(* What the variables stand for. Only a pattern or a written constraint says it of a
   variable with [!]. *)
let facts : subst ref = ref VarMap.empty

(* With [~written:false] the variables of written types stay, whatever an arm says of
   them. *)
let rec solved ~written ty = match ty with
  | TVar v when written || is_unknown ty ->
    (match VarMap.find_opt v !facts with
     | Some (ty, _) -> solved ~written ty
     | None -> ty)
  | _ -> ty

let rec full ~written ty = match solved ~written ty with
  | TCons (c, args) -> TCons (c, List.map (full ~written) args)
  | Fun (a, b) -> Fun (full ~written a, full ~written b)
  | ty -> ty

let learn v ty =
  if not (VarSet.mem v (fvs_typ (full ~written:true ty))) then
    facts := VarMap.add v (ty, dummy_loc) !facts

(* New types in the place of [vs]. *)
let renewed fresh vs =
  List.fold_left (fun sb v ->
      if var_sort v = Type_sort then VarMap.add v (fresh v, dummy_loc) sb else sb)
    VarMap.empty vs

let equations = List.filter (function Eqty _ -> true | _ -> false)

(* With [~fact] the two types are equal because a pattern or a constraint says so. *)
let rec unify ~fact ty1 ty2 =
  let variable = function
    | TVar v as ty when fact || is_unknown ty -> Some v
    | _ -> None in
  let bind ty1 ty2 otherwise = match variable ty1, variable ty2 with
    | _ when ty1 = ty2 -> ()
    | Some v, _ when is_unknown ty1 -> learn v ty2
    | _, Some v when is_unknown ty2 -> learn v ty1
    | _ -> otherwise () in
  if is_type ty1 && is_type ty2 then
    let ty1 = solved ~written:false ty1 and ty2 = solved ~written:false ty2 in
    (* An unknown type becomes the variable, and not what this arm says of it. *)
    bind ty1 ty2 (fun () ->
        let ty1 = solved ~written:true ty1 and ty2 = solved ~written:true ty2 in
        bind ty1 ty2 (fun () -> match variable ty1, variable ty2 with
            | Some v, _ -> learn v ty2
            | _, Some v -> learn v ty1
            | None, None -> unify_parts ~fact ty1 ty2))

and unify_parts ~fact ty1 ty2 = match ty1, ty2 with
  | TCons (c, args), TCons (c', args') when c = c' && List.compare_lengths args args' = 0 ->
    List.iter2 (unify ~fact) args args'
  | Fun (a, b), Fun (a', b') -> unify ~fact a a'; unify ~fact b b'
  | (TCons (Extype _, _) as package), ty | ty, (TCons (Extype _, _) as package) ->
    (match opened ~fact package with
     | content when content = package -> ()
     | content -> unify ~fact content ty)
  | _ -> ()

and assume ~fact sb phi =
  List.iter (function
      | Eqty (ty1, ty2, _) -> unify ~fact (subst_typ sb ty1) (subst_typ sb ty2)
      | _ -> ()) phi

(* Each opening has its own hidden types. With [~fact] the package is a value. Without
   it a value has to fit the package, which can hide any type. Any other type stays as it
   is, also a variable that an arm says something of. *)
and opened ~fact ty = match solved ~written:true ty with
  | TCons (Extype _ as k, args) ->
    (match Hashtbl.find_opt sigma k with
     | Some (vs, phi, [content], _, params) when List.compare_lengths params args = 0 ->
       let hidden = List.filter (fun v -> not (List.mem v params)) vs in
       let sb = List.fold_left2 (fun sb v ty -> VarMap.add v (ty, dummy_loc) sb)
           (renewed (fun _ -> if fact then fixed () else unknown ()) hidden) params args in
       assume ~fact sb phi;
       opened ~fact (subst_typ sb content)
     | _ -> ty)
  | _ -> ty

(* The type of one use of a scheme. *)
let instance (vs, phi, ty) =
  let sb = renewed (fun _ -> unknown ()) vs in
  assume ~fact:false sb phi;
  subst_typ sb ty

(* A toplevel scheme also binds the variables that it does not list. *)
let closed (vs, phi, ty) =
  VarSet.elements (VarSet.union (vars_of_list vs) (fvs_typ ty)), equations phi, ty

(* Two arms can give one result different types, so only what all arms agree on
   is known of it. *)
let rec common ty1 ty2 = match ty1, ty2 with
  | _ when ty1 = ty2 || is_unknown ty2 -> ty1
  | _ when is_unknown ty1 -> ty2
  | TCons (c, args), TCons (c', args') when c = c' && List.compare_lengths args args' = 0 ->
    TCons (c, List.map2 (fun a b -> if is_type a then common a b else a) args args')
  | Fun (a, b), Fun (a', b') -> Fun (common a a', common b b')
  | _ -> unknown ()

(* Leaves a pattern and what is under it. A variable of a written type keeps nothing of
   what the pattern said. If the pattern is one of several, unknown types keep nothing
   either, since another arm can give them another type. *)
let leave ~alone before =
  facts := if alone then
      VarMap.filter (fun v _ -> is_unknown (TVar v) || VarMap.mem v before) !facts
    else before

(* {2 The record of a field name} *)

module Names = Map.Make (String)

type scope = {
  values : typ_scheme Names.t;
  constructors : (cns_name * (var_name list * formula * typ list * typ)) list;
  records : (string * string list) list;  (** The last one declared comes first. *)
  written : subst;
  (** The variables of the written types around, under names that no other type has. *)
  around : typ list;  (** The types of the parameters around. *)
}

let bind_all vars scope =
  { scope with values = List.fold_left (fun values (x, scheme) -> Names.add x scheme values)
                   scope.values vars }

(* Each use of a local definition has its own types too, as in OCaml. The definition
   shares the unknown types of the parameters around it. *)
let generalized scope ty =
  let unknowns ty = VarSet.filter (fun v -> is_unknown (TVar v)) (fvs_typ (full ~written:false ty)) in
  let own = unknowns ty in
  let own = if VarSet.is_empty own then own else
      List.fold_left (fun own ty -> VarSet.diff own (unknowns ty)) own scope.around in
  VarSet.elements own, [], full ~written:false ty

let quoted_list fs = String.concat ", " fs

let missing (name, fields) labels loc =
  match List.filter (fun f -> not (List.mem_assoc f labels)) fields with
  | [] -> ()
  | [f] -> error loc "This record of type %s lacks the field %s" name f
  | fs -> error loc "This record of type %s lacks the fields %s" name (quoted_list fs)

let record_of_type scope ty labels =
  let f, at = List.hd labels in
  match solved ~written:true (opened ~fact:false ty) with
  | TCons (CNam name, _) when List.mem_assoc name scope.records ->
    let fields = List.assoc name scope.records in
    List.iter (fun (f, at) ->
        if not (List.mem f fields) then
          error at "The record type %s has no field %s. Its fields are %s"
            name f (quoted_list fields)) labels;
    Some (name, fields)
  | TCons (c, _) when c = tuple -> error at "A tuple has no field %s" f
  | TCons (c, _) -> error at "The type %s is not a record type, so it has no field %s" (cns_str c) f
  | Fun _ -> error at "A function has no field %s" f
  | TVar _ | Alien _ -> None

let record_of_labels ~whole scope labels loc =
  let declared fields = List.for_all (fun (f, _) -> List.mem f fields) labels in
  let has_all = List.filter (fun (_, fields) -> declared fields) scope.records in
  let exact (_, fields) = not whole || List.compare_lengths fields labels = 0 in
  match List.find_opt exact has_all, has_all with
  | Some record, _ | None, record :: _ -> record
  | None, [] ->
    List.iter (fun (f, at) ->
        if not (List.exists (fun (_, fields) -> List.mem f fields) scope.records) then
          error at "No record type declared before has a field %s" f) labels;
    error loc "No record type declared before has all of the fields %s"
      (quoted_list (List.map fst labels))

let choose ?(whole = false) scope ty labels loc =
  let record = match record_of_type scope ty labels with
    | Some record -> record
    | None -> record_of_labels ~whole scope labels loc in
  if whole then missing record labels loc;
  record

let pattern_labels labels args = labelled pat_loc labels args
let expr_labels labels args = labelled expr_loc labels args
let value f fields = List.find_map (fun ((f', _), v) -> if f = f' then Some v else None) fields

(* {2 What the last program says of its fields}

   Each list is of the program that [resolve] read last. *)

(* The value of each field, or its pattern. A place in [within] is one where a
   mismatch is about the type of the field. *)
type field_use = {
  field : string;
  record : string;
  declared : typ;
  is_value : bool;
  at : loc;
  within : loc list;
}
let uses : field_use list ref = ref []

(* Each update, with the kept fields whose types depend on what the new fields
   change. *)
let updates : (loc * string list) list ref = ref []

(* Each place where a split can put a record pattern, with the record that the
   pattern would be of. *)
let splits : (loc * ((string * loc) list -> string option)) list ref = ref []

let note_split scope ty loc =
  let ty = full ~written:true ty in
  if scope.records <> [] then
    splits := (loc, fun labels ->
        match choose scope ty labels loc with
        | name, _ -> Some name
        | exception Report_toplevel _ -> None) :: !splits

let misread loc name fields =
  match List.assoc_opt loc !splits with
  | None -> None
  | Some read ->
    match read (List.map (fun f -> f, loc) fields) with
    | Some name' when name = name' -> None
    | other ->
      Some (Printf.sprintf "the source does not say that this is a %s, so the pattern {%s} would %s; \
                            write the type first" name (String.concat "; " fields)
              (match other with
               | Some other -> "be read as a " ^ other
               | None -> "be refused"))

(* The places that give the value of [e] its type. *)
let rec value_places e =
  expr_loc e :: match e with
  | Letin (_, _, _, e, _) | Letrec (_, _, _, _, e, _)
  | AssertLeq (_, _, e, _) | AssertEqty (_, _, e, _) -> value_places e
  | App ((Lam _ | ExLam _) as cases, _, _) -> value_places cases
  | Lam (_, clauses, _) | ExLam (_, clauses, _) ->
    List.concat_map (fun (_, _, body) -> value_places body) clauses
  | Cons (_, args, _) -> List.concat_map value_places args
  | _ -> []

let rec pattern_places p =
  pat_loc p :: match p with
  | PAnd (p1, p2, _) -> pattern_places p1 @ pattern_places p2
  | PCons (_, args, _) -> List.concat_map pattern_places args
  | Zero _ | One _ | PVar _ -> []

(* [places] gives no place for a field that the source does not write. *)
let note_fields ~is_value scope k places args =
  match k, List.assoc_opt k scope.constructors with
  | Record (record, fields), Some (_, _, tys, _) ->
    List.iter2 (fun (field, declared) arg -> match places arg with
        | [] -> ()
        | at :: _ as within ->
          uses := { field; record; declared; is_value; at; within } :: !uses)
      (List.combine fields tys) args
  | _ -> ()

let note_update scope k given loc =
  match List.assoc_opt k scope.constructors, k with
  | Some (_, phi, tys, _), Record (_, fields) ->
    let replaced, kept =
      List.partition (fun (f, _) -> value f given <> None) (List.combine fields tys) in
    let changed = fvs_typs (List.map snd replaced) in
    let changed = VarSet.union changed (fvs_formula (connected_by fvs_atom changed phi)) in
    (match List.filter (fun (_, ty) -> not (VarSet.disjoint (fvs_typ ty) changed)) kept with
     | [] -> ()
     | bound -> updates := (loc, List.map fst bound) :: !updates)
  | _ -> ()

let pr_notes ppf place =
  let first loc = loc.beg_pos.Lexing.pos_cnum and last loc = loc.end_pos.Lexing.pos_cnum in
  let smallest at notes =
    List.nth_opt (List.sort (fun a b ->
        compare (last (at a) - first (at a)) (last (at b) - first (at b))) notes) 0 in
  let is_place loc = first loc = first place && last loc = last place in
  Option.iter (fun { field; record; declared; is_value; at; _ } ->
      let declared = String.concat " " (List.filter (( <> ) "")
          (String.split_on_char ' ' (String.map (function '\n' -> ' ' | c -> c)
                                       (pr_to_str pr_ty declared)))) in
      Format.fprintf ppf "%a@\nNote: This is %sthe field %s of %s, declared as %s.@\n"
        pr_loc_long at (if is_value then "the value of " else "") field record declared)
    (smallest (fun use -> use.at)
       (List.filter (fun use -> List.exists is_place use.within) !uses));
  Option.iter (fun (loc, kept) ->
      let fields, types, them = match kept with
        | [_] -> "field", "its type", "it"
        | _ -> "fields", "their types", "them" in
      Format.fprintf ppf "%a@\nNote: This update keeps the %s %s with %s. \
                          If that is the cause, replace %s too.@\n"
        pr_loc_long loc fields (quoted_list kept) types them)
    (smallest fst (List.filter (fun (loc, _) ->
         first loc <= first place && last place <= last loc) !updates))

(* {2 The pass over the terms} *)

(* The types of the arguments and of the result of a constructor. In a pattern it hides
   the types that its result does not depend on. *)
let constructor ~pattern scope k arity =
  match List.assoc_opt k scope.constructors with
  | Some (vs, phi, args, result) when List.compare_length_with args arity = 0 ->
    let phi = equations phi in
    let shown = fvs_typ result in
    let shown = VarSet.union shown (fvs_formula (connected_by fvs_atom shown phi)) in
    let sb = renewed (fun v ->
        if pattern && not (VarSet.mem v shown) then fixed () else unknown ()) vs in
    List.map (subst_typ sb) args, subst_typ sb result, (fun () -> assume ~fact:pattern sb phi)
  | _ ->
    let args = List.init arity (fun _ -> unknown ()) in
    args, (if k = tuple then TCons (tuple, args) else unknown ()), ignore

(* Adds the variables of the pattern, which matches a value of the type [ty], to [bound]. *)
let rec resolve_pattern scope bound ty pattern = match pattern with
  | Zero _ | One _ -> pattern
  | PVar (x, loc) ->
    bound := (x, ty) :: !bound;
    note_split scope ty loc;
    pattern
  | PAnd (p1, p2, loc) ->
    let ty = opened ~fact:true ty in
    let p1 = resolve_pattern scope bound ty p1 in
    PAnd (p1, resolve_pattern scope bound ty p2, loc)
  | PCons (Record ("", labels), args, loc) ->
    let given = pattern_labels labels args in
    let name, fields = choose scope ty (List.map fst given) loc in
    let args = List.map (fun f -> Option.value ~default:(One dummy_loc) (value f given)) fields in
    resolve_pattern scope bound ty (PCons (Record (name, fields), args, loc))
  | PCons (k, args, loc) ->
    let tys, result, assume = constructor ~pattern:true scope k (List.length args) in
    (* The equations of the constructor say what the parameters of the type are. *)
    unify ~fact:false result (opened ~fact:true ty);
    assume ();
    note_fields ~is_value:false scope k (function
        | One lc when lc = dummy_loc -> []
        | PVar (x, _) when is_kept_field x -> []
        (* The source of [r.x] has no pattern. *)
        | p when pat_loc p = loc -> []
        | p -> pattern_places p) args;
    PCons (k, List.map2 (resolve_pattern scope bound) tys args, loc)

let monomorphic (x, ty) = x, ([], [], ty)

(* Gives [e] the type [expected], which can be unknown. The facts tell its type then. *)
let rec resolve_expr scope expected (e : uexpr) : uexpr =
  let has ty = unify ~fact:false expected (opened ~fact:true ty) in
  let operand e = resolve_expr scope (unknown ()) e in
  match e with
  | Var (x, _) ->
    Option.iter (fun scheme -> has (instance scheme)) (Names.find_opt x scope.values);
    e
  | String _ -> has ty_string; e
  | AssertFalse _ | Hole _ -> e
  | Arith (op, loc) ->
    has (TCons (integertype, [TVar (VNam (Num_sort, "?"))]));
    Arith (map_arith operand op, loc)
  | RuntimeFailure (a, loc) -> RuntimeFailure (operand a, loc)
  | AssertLeq (a, b, c, loc) ->
    let a = operand a in
    let b = operand b in
    AssertLeq (a, b, resolve_expr scope expected c, loc)
  | AssertEqty (a, b, c, loc) ->
    let a = operand a in
    let b = operand b in
    AssertEqty (a, b, resolve_expr scope expected c, loc)
  | Cons (Record ("", labels), args, loc) ->
    let given = expr_labels labels args in
    let name, fields = choose ~whole:true scope expected (List.map fst given) loc in
    resolve_expr scope expected
      (Cons (Record (name, fields), List.map (fun f -> Option.get (value f given)) fields, loc))
  | Cons (k, args, loc) ->
    let tys, result, assume = constructor ~pattern:false scope k (List.length args) in
    has result;
    assume ();
    note_fields ~is_value:true scope k (function
        | Var (x, _) when is_kept_field x -> []
        | e -> value_places e) args;
    Cons (k, List.map2 (resolve_expr scope) tys args, loc)
  | App ((Lam _ | ExLam _) as cases, a, loc) ->
    let ty = unknown () in
    let a = resolve_expr scope ty a in
    App (resolve_function ~is_match:true scope ty expected cases, a, loc)
  | App (f, a, loc) ->
    let arg = unknown () and result = unknown () in
    let f = resolve_expr scope (Fun (arg, result)) f in
    let a = resolve_expr scope arg a in
    (* As in OCaml, the arguments do not learn from what is expected of the call. *)
    has result;
    App (f, a, loc)
  | Lam _ | ExLam _ ->
    (* The type of a function without a written one stays unknown. *)
    let arg, result = match solved ~written:true expected with
      | Fun (arg, result) -> arg, result
      | _ -> unknown (), unknown () in
    resolve_function ~is_match:false scope arg result e
  | Letrec (docu, scheme, x, a, b, loc) ->
    let a, scheme_of_x = resolve_recursive scope scheme x a in
    Letrec (docu, scheme, x, a, resolve_expr (bind_all [x, scheme_of_x] scope) expected b, loc)
  | Letin (docu, PCons (Record ("with", _), _, _), record,
           Cons (Record (_, labels), args, _), loc) ->
    let ty = unknown () in
    let record = resolve_expr scope ty record in
    let given = expr_labels labels args in
    let of_result = match solved ~written:true expected with TVar _ -> false | _ -> true in
    let name, fields = choose scope (if of_result then expected else ty) (List.map fst given) loc in
    let k = Record (name, fields) in
    let parts = List.map (fun f -> match value f given with
        | Some e -> One dummy_loc, e
        | None -> PVar (kept_field f, loc), Var (kept_field f, loc)) fields in
    note_update scope k given loc;
    resolve_let scope expected docu (PCons (k, List.map fst parts, loc)) ty record
      (Cons (k, List.map snd parts, loc)) loc
  | Letin (docu, p, a, b, loc) ->
    let ty = unknown () in
    let a = resolve_expr scope ty a in
    resolve_let scope expected docu p ty a b loc

(* [a] is resolved, and has the type [ty]. *)
and resolve_let scope expected docu p ty a b loc =
  let before = !facts and bound = ref [] in
  let p = resolve_pattern scope bound ty p in
  let b = resolve_expr
      (bind_all (List.map (fun (x, ty) -> x, generalized scope ty) !bound) scope) expected b in
  leave ~alone:true before;
  Letin (docu, p, a, b, loc)

and resolve_function ~is_match scope arg result = function
  | Lam (ann, clauses, loc) -> Lam (ann, resolve_clauses ~is_match scope arg result clauses, loc)
  | ExLam (k, clauses, loc) -> ExLam (k, resolve_clauses ~is_match scope arg result clauses, loc)
  | _ -> assert false

and resolve_clauses ~is_match scope arg result clauses =
  let alone = List.compare_length_with clauses 1 = 0 in
  let clauses, tys = List.split (List.map (fun (p, guards, body) ->
      let before = !facts and bound = ref [] in
      (match body with
       | Hole (Cases _, loc) -> note_split scope arg loc
       | _ -> ());
      let p = resolve_pattern scope bound arg p in
      let scope = if is_match
        then bind_all (List.map (fun (x, ty) -> x, generalized scope ty) !bound) scope
        else { (bind_all (List.map monomorphic !bound) scope) with
               around = List.map snd !bound @ scope.around } in
      let guards = List.map (map_guard (resolve_expr scope (unknown ()))) guards in
      let body = resolve_expr scope result body in
      let ty = full ~written:false result in
      leave ~alone before;
      (p, guards, body), ty) clauses) in
  (match tys with
   | [] -> ()
   | ty :: tys -> unify ~fact:false result (List.fold_left common ty tys));
  clauses

(* A definition can use its own name at its written type only. *)
and resolve_recursive scope scheme x e = match scheme with
  | Some { scheme = vs, phi, ty; _ } ->
    (* A variable that a local scheme does not list is one of a definition around it. *)
    let outer = List.fold_left (fun sb v -> VarMap.remove v sb) scope.written vs in
    let scheme = vs, List.map (subst_atom outer) (equations phi), subst_typ outer ty in
    resolve_written (bind_all [x, scheme] scope) scheme e, scheme
  | None ->
    let ty = unknown () in
    let e = resolve_expr (bind_all [x, generalized scope (unknown ())] scope) ty e in
    e, generalized scope ty

and resolve_written scope (vs, phi, ty) e =
  let names = renewed (fun _ -> fixed ()) vs and before = !facts in
  assume ~fact:true names phi;
  let scope = { scope with written = VarMap.union (fun _ inner _ -> Some inner) names scope.written } in
  let e = resolve_expr scope (subst_typ names ty) e in
  leave ~alone:true before;
  e

let resolve items =
  uses := [];
  updates := [];
  splits := [];
  let resolve_item scope item =
    facts := VarMap.empty;
    match item with
    | OrderDecl _ | LatticeDecl _ | TypConstr _ | PrimTyp _ -> scope, item
    | ValConstr (_, k, vs, phi, args, c_n, c_args, _) ->
      let result = TCons (c_n, List.map (fun v -> TVar v) c_args) in
      let constructors = (k, (vs, phi, args, result)) :: scope.constructors in
      (match k with
       | Record (name, fields) ->
         { scope with constructors; records = (name, fields) :: scope.records }
       | CNam _ | Extype _ -> { scope with constructors }), item
    | PrimVal (_, x, scheme, _, _) -> bind_all [x, closed scheme] scope, item
    | LetRecVal (docu, x, e, scheme, tests, loc) ->
      let written = Option.map (fun s -> { s with scheme = closed s.scheme }) scheme in
      let e, scheme_of_x = resolve_recursive scope written x e in
      let scope = bind_all [x, scheme_of_x] scope in
      let tests = List.map (resolve_expr scope (TCons (booltype, []))) tests in
      scope, LetRecVal (docu, x, e, scheme, tests, loc)
    | LetVal (docu, p, e, scheme, loc) ->
      let bound = ref [] in
      let e, ty = match scheme with
        | Some { scheme; _ } ->
          let scheme = closed scheme in
          let e = resolve_written scope scheme e in
          e, instance scheme
        | None ->
          let ty = unknown () in
          let e = resolve_expr scope ty e in
          e, ty in
      let p = resolve_pattern scope bound ty p in
      bind_all (List.map (fun (x, ty) -> x, generalized scope ty) !bound) scope,
      LetVal (docu, p, e, scheme, loc) in
  let values = List.fold_left (fun values (x, scheme) -> Names.add x scheme values)
      Names.empty builtin_gamma in
  let constructors = List.map (fun c -> CNam c, ([], [], [], TCons (booltype, []))) ["True"; "False"] in
  let scope = { values; constructors; records = []; written = VarMap.empty; around = [] } in
  let items = snd (List.fold_left_map resolve_item scope items) in
  (* [misread] asks later, and must not know more than the pass did. *)
  facts := VarMap.empty;
  items
