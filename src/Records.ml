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

   A variable of [unknown] stands for a type that is not known. Each use of a
   scheme gets variables of its own, and [learn] finds what they stand for. *)

let unknown =
  let count = ref 0 in
  fun () -> incr count; TVar (VNam (Type_sort, "?" ^ string_of_int !count))

let is_unknown = function
  | TVar (VNam (_, name)) -> name.[0] = '?'
  | _ -> false

let substitution = List.fold_left2 (fun sb v t -> VarMap.add v (t, dummy_loc) sb) VarMap.empty

(* A constructor of a GADT gives an index its type by an equation. *)
let solution phi =
  match List.filter (function Eqty _ -> true | _ -> false) phi with
  | [] -> VarMap.empty
  | equations ->
    try (unify ~use_quants:false empty_q equations).cnj_typ
    with Contradiction _ -> VarMap.empty

let instance vs phi tys =
  let solved = solution phi in
  let vs = List.filter (fun v -> var_sort v = Type_sort) vs in
  let fresh = substitution vs (List.map (fun _ -> unknown ()) vs) in
  List.map (fun ty -> subst_typ fresh (subst_typ solved ty)) tys

(* A toplevel scheme also binds the variables that it does not list. *)
let closed (vs, phi, ty) = VarSet.elements (VarSet.union (vars_of_list vs) (fvs_typ ty)), phi, ty

let rec opened = function
  | TCons (Extype _ as k, args) as ty ->
    (match Hashtbl.find_opt sigma k with
     | Some (_, phi, [content], _, params) when List.compare_lengths params args = 0 ->
       opened (subst_typ (substitution params args) (subst_typ (solution phi) content))
     | _ -> ty)
  | ty -> ty

let rec learn sb ty known =
  match opened ty, opened known with
  | TVar v, known when is_unknown (TVar v) && not (is_unknown known) ->
    if VarMap.mem v sb then sb else VarMap.add v (known, dummy_loc) sb
  | TCons (c, args), TCons (c', args') when c = c' && List.compare_lengths args args' = 0 ->
    List.fold_left2 learn sb args args'
  | Fun (a, b), Fun (a', b') -> learn (learn sb a a') b b'
  | _ -> sb

(* Two arms can refine one type to different ones, so only what all arms agree
   on is known of a [match]. *)
let rec common ty1 ty2 =
  match opened ty1, opened ty2 with
  | TCons (c, args), TCons (c', args') when c = c' && List.compare_lengths args args' = 0 ->
    TCons (c, List.map2 (fun a b -> if typ_sort a = Type_sort then common a b else a) args args')
  | Fun (a, b), Fun (a', b') -> Fun (common a a', common b b')
  | TVar v as ty, TVar v' when v = v' -> ty
  | _ -> unknown ()

(* {2 The record of a field name} *)

module Names = Map.Make (String)

type scope = {
  values : typ_scheme Names.t;
  constructors : (cns_name * (var_name list * formula * typ list * typ)) list;
  records : (string * string list) list;  (** The last one declared comes first. *)
  written : subst;
  (** The variables of the written types around, under names that no other type has. *)
  refined : subst;  (** What the patterns around say of these, and of types not known. *)
}

let bind_all vars scope =
  { scope with values = List.fold_left (fun values (x, scheme) -> Names.add x scheme values)
                   scope.values vars }

let quoted_list fs = String.concat ", " fs

let missing (name, fields) labels loc =
  match List.filter (fun f -> not (List.mem_assoc f labels)) fields with
  | [] -> ()
  | [f] -> error loc "This record of type %s lacks the field %s" name f
  | fs -> error loc "This record of type %s lacks the fields %s" name (quoted_list fs)

let record_of_type scope ty labels =
  let f, at = List.hd labels in
  match opened ty with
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

(* {2 Written types} *)

let fixed =
  let count = ref 0 in
  fun _ -> incr count; TVar (VNam (Type_sort, "!" ^ string_of_int !count))

(* A variable that a local scheme does not list is one of a definition around it. *)
let local_scheme scope (vs, phi, ty) =
  let outer = List.fold_left (fun sb v -> VarMap.remove v sb) scope.written vs in
  vs, [], subst_typ outer (subst_typ (solution phi) ty)

(* Enters a definition that has a written type, and gives the type of its value. *)
let enter scope scheme =
  let vs, _, ty = local_scheme scope scheme in
  let vs = List.filter (fun v -> var_sort v = Type_sort) vs in
  let names = substitution vs (List.map fixed vs) in
  { scope with written = VarMap.union (fun _ inner _ -> Some inner) names scope.written },
  subst_typ names ty

(* What a pattern says of the types around it, if its value has the type [known]
   and its constructor builds a [built]. A type that is not known can be that of
   several variables, so it counts too. *)
let rec refine refined known built =
  let stands_for ty' = function
    | TVar v when var_sort v = Type_sort && not (is_unknown ty')
                  && not (VarSet.mem v (fvs_typ ty')) -> Some (v, ty')
    | _ -> None in
  let known = opened (subst_typ refined known) and built = opened (subst_typ refined built) in
  match stands_for built known, stands_for known built with
  | Some (v, ty), _ | None, Some (v, ty) ->
    let found = VarMap.singleton v (ty, dummy_loc) in
    VarMap.union (fun _ ty _ -> Some ty) found
      (VarMap.map (fun (ty, loc) -> subst_typ found ty, loc) refined)
  | None, None ->
    match known, built with
    | TCons (c, args), TCons (c', args') when c = c' && List.compare_lengths args args' = 0 ->
      List.fold_left2 refine refined args args'
    | Fun (a, b), Fun (a', b') -> refine (refine refined a a') b b'
    | _ -> refined

(* {2 The pass over the terms} *)

(* The types of the arguments and of the result of a constructor. *)
let constructor scope k arity =
  match List.assoc_opt k scope.constructors with
  | Some (vs, phi, args, result) when List.compare_length_with args arity = 0 ->
    (match instance vs phi (result :: args) with
     | result :: args -> args, result
     | [] -> assert false)
  | _ ->
    let args = List.init arity (fun _ -> unknown ()) in
    args, if k = tuple then TCons (tuple, args) else unknown ()

(* Visits the arguments in order, each with what is known so far. *)
let arguments visit tys known_result result args =
  let sb = learn VarMap.empty result known_result in
  let sb, args = List.fold_left2 (fun (sb, visited) ty arg ->
      let ty = subst_typ sb ty in
      let arg, found = visit ty arg in
      learn sb ty found, arg :: visited) (sb, []) tys args in
  List.rev args, subst_typ sb result

(* What a pattern has bound and refined so far. *)
type bound = { mutable vars : (string * typ) list; mutable facts : subst }

let rec resolve_pattern scope ty bound pattern =
  let ty = subst_typ bound.facts ty in
  match pattern with
  | Zero _ | One _ -> pattern, ty
  | PVar (x, loc) ->
    bound.vars <- (x, ty) :: bound.vars;
    note_split scope ty loc;
    pattern, ty
  | PAnd (p1, p2, loc) ->
    let p1, ty = resolve_pattern scope ty bound p1 in
    let p2, ty = resolve_pattern scope ty bound p2 in
    PAnd (p1, p2, loc), ty
  | PCons (Record ("", labels), args, loc) ->
    let given = pattern_labels labels args in
    let name, fields = choose scope ty (List.map fst given) loc in
    let args = List.map (fun f -> Option.value ~default:(One dummy_loc) (value f given)) fields in
    resolve_pattern scope ty bound (PCons (Record (name, fields), args, loc))
  | PCons (k, args, loc) ->
    let tys, result = constructor scope k (List.length args) in
    bound.facts <- refine bound.facts ty (subst_typ (learn VarMap.empty result ty) result);
    note_fields ~is_value:false scope k (function
        | One lc when lc = dummy_loc -> []
        | PVar (x, _) when is_kept_field x -> []
        | p -> pattern_places p) args;
    let args, result =
      arguments (fun ty p -> resolve_pattern scope ty bound p) tys ty result args in
    PCons (k, args, loc), result

let monomorphic (x, ty) = x, ([], [], ty)

(* The uses of a toplevel value can have different types. *)
let generalized (vs, phi, ty) =
  vs @ VarSet.elements (VarSet.filter (fun v -> is_unknown (TVar v)) (fvs_typ ty)), phi, ty

(* The type of a record with the constructor of [ty]. An update can change the
   parameters. *)
let same_record ty = match opened ty with
  | TCons (CNam _ as c, args) ->
    TCons (c, List.map (fun ty -> if typ_sort ty = Type_sort then unknown () else ty) args)
  | _ -> unknown ()

(* The function and the arguments of a call. A [match] is a call of its arms. *)
let rec unwind args = function
  | App ((Lam _ | ExLam _), _, _) as head when args <> [] -> head, args
  | App (f, a, loc) -> unwind ((a, loc) :: args) f
  | head -> head, args

let rec resolve_expr scope expected (e : uexpr) : uexpr * typ =
  let expected = subst_typ scope.refined expected in
  let e, ty = visit scope expected e in
  e, if is_unknown ty && not (is_unknown expected) then expected else ty

and visit scope expected e =
  let operand e = fst (resolve_expr scope (unknown ()) e) in
  match e with
  | Var (x, _) ->
    e, (match Names.find_opt x scope.values with
        | Some (vs, phi, ty) -> subst_typ scope.refined (List.hd (instance vs phi [ty]))
        | None -> unknown ())
  | String _ -> e, ty_string
  | AssertFalse _ | Hole _ -> e, unknown ()
  | Arith (op, loc) ->
    Arith (map_arith operand op, loc),
    TCons (integertype, [TVar (VNam (Num_sort, "?"))])
  | RuntimeFailure (a, loc) -> RuntimeFailure (operand a, loc), unknown ()
  | AssertLeq (a, b, c, loc) ->
    let c, ty = resolve_expr scope expected c in
    AssertLeq (operand a, operand b, c, loc), ty
  | AssertEqty (a, b, c, loc) ->
    let c, ty = resolve_expr scope expected c in
    AssertEqty (operand a, operand b, c, loc), ty
  | Cons (Record ("", labels), args, loc) ->
    let given = expr_labels labels args in
    let name, fields = choose ~whole:true scope expected (List.map fst given) loc in
    visit scope expected
      (Cons (Record (name, fields), List.map (fun f -> Option.get (value f given)) fields, loc))
  | Cons (k, args, loc) ->
    let tys, result = constructor scope k (List.length args) in
    note_fields ~is_value:true scope k (function
        | Var (x, _) when is_kept_field x -> []
        | e -> value_places e) args;
    let args, result = arguments (resolve_expr scope) tys expected result args in
    Cons (k, args, loc), result
  | App ((Lam _ | ExLam _) as f, a, loc) ->
    let a, arg = resolve_expr scope (unknown ()) a in
    let f, result = resolve_function scope arg expected f in
    App (f, a, loc), result
  | App _ ->
    let f, args = unwind [] e in
    let f, ty = resolve_expr scope (unknown ()) f in
    resolve_call scope expected f ty args
  | Lam _ | ExLam _ ->
    let arg, result = match opened expected with
      | Fun (arg, result) -> arg, result
      | _ -> unknown (), unknown () in
    fst (resolve_function scope arg result e), unknown ()
  | Letrec (docu, scheme, x, a, b, loc) ->
    let a, scheme_of_x = resolve_recursive scope scheme x a in
    let b, ty = resolve_expr (bind_all [x, scheme_of_x] scope) expected b in
    Letrec (docu, scheme, x, a, b, loc), ty
  | Letin (docu, PCons (Record ("with", _), _, _), record,
           Cons (Record (_, labels), args, _), loc) ->
    let record, ty = resolve_expr scope (same_record expected) record in
    let given = expr_labels labels args in
    let labels = List.map fst given in
    let name, fields = choose scope ty labels loc in
    let k = Record (name, fields) in
    let parts = List.map (fun f -> match value f given with
        | Some e -> One dummy_loc, e
        | None -> PVar (kept_field f, loc), Var (kept_field f, loc)) fields in
    note_update scope k given loc;
    let p, scope = resolve_binder scope ty (PCons (k, List.map fst parts, loc)) in
    let b, ty = resolve_expr scope expected (Cons (k, List.map snd parts, loc)) in
    Letin (docu, p, record, b, loc), ty
  | Letin (docu, p, a, b, loc) ->
    let a, ty = resolve_expr scope (unknown ()) a in
    let p, scope = resolve_binder scope ty p in
    let b, ty = resolve_expr scope expected b in
    Letin (docu, p, a, b, loc), ty

(* The type that is [expected] of the whole call can tell the types of its
   arguments. *)
and resolve_call scope expected f ty args =
  let rec split tys given ty args = match opened ty, args with
    | Fun (arg, result), a :: args -> split (arg :: tys) (a :: given) result args
    | _ -> List.rev tys, List.rev given, ty, args in
  let apply f args = List.fold_left (fun f (a, loc) -> App (f, a, loc)) f args in
  match split [] [] ty args with
  | [], _, ty, [] -> f, ty
  | [], _, _, args ->
    apply f (List.map (fun (a, loc) -> fst (resolve_expr scope (unknown ()) a), loc) args),
    unknown ()
  | tys, given, result, rest ->
    let given, result =
      let args, locs = List.split given in
      let args, result = arguments (resolve_expr scope) tys
          (if rest = [] then expected else unknown ()) result args in
      List.combine args locs, result in
    resolve_call scope expected (apply f given) result rest

and resolve_binder scope ty p =
  let bound = { vars = []; facts = scope.refined } in
  let p, _ = resolve_pattern scope ty bound p in
  p, bind_all (List.map monomorphic bound.vars) { scope with refined = bound.facts }

(* The type is that of the result. *)
and resolve_function scope arg result = function
  | Lam (ann, clauses, loc) ->
    let clauses, ty = resolve_clauses scope arg result clauses in
    Lam (ann, clauses, loc), ty
  | ExLam (k, clauses, loc) ->
    let clauses, ty = resolve_clauses scope arg result clauses in
    ExLam (k, clauses, loc), ty
  | _ -> assert false

and resolve_clauses scope arg result clauses =
  let clauses, tys = List.split (List.map (fun (p, guards, body) ->
      (match body with
       | Hole (Cases _, loc) -> note_split scope arg loc
       | _ -> ());
      let p, scope = resolve_binder scope arg p in
      let guards = List.map (map_guard (fun e -> fst (resolve_expr scope (unknown ()) e))) guards in
      let body, ty = resolve_expr scope result body in
      (p, guards, body), ty) clauses) in
  clauses, match tys with
  | [] -> result
  | ty :: tys -> List.fold_left common ty tys

(* A definition can use its own name at its written type only. *)
and resolve_recursive scope scheme x e =
  match scheme with
  | Some { scheme; _ } ->
    let of_x = local_scheme scope scheme in
    let scope, ty = enter scope scheme in
    fst (resolve_expr (bind_all [x, of_x] scope) ty e), of_x
  | None ->
    let e, ty = resolve_expr (bind_all [monomorphic (x, unknown ())] scope) (unknown ()) e in
    e, ([], [], ty)

let resolve items =
  uses := [];
  updates := [];
  splits := [];
  let resolve_item scope item = match item with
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
      let scope = bind_all [x, generalized scheme_of_x] scope in
      let tests = List.map (fun e -> fst (resolve_expr scope (TCons (booltype, [])) e)) tests in
      scope, LetRecVal (docu, x, e, scheme, tests, loc)
    | LetVal (docu, p, e, scheme, loc) ->
      let bound = { vars = []; facts = VarMap.empty } in
      let vs, e, p = match scheme with
        | Some { scheme; _ } ->
          let scheme = closed scheme in
          let inner, expected = enter scope scheme in
          let e, _ = resolve_expr inner expected e in
          let vs, _, ty = local_scheme scope scheme in
          vs, e, fst (resolve_pattern scope ty bound p)
        | None ->
          let e, ty = resolve_expr scope (unknown ()) e in
          [], e, fst (resolve_pattern scope ty bound p) in
      bind_all (List.map (fun (x, ty) -> x, generalized (vs, [], ty)) bound.vars) scope,
      LetVal (docu, p, e, scheme, loc) in
  let values = List.fold_left (fun values (x, scheme) -> Names.add x scheme values)
      Names.empty builtin_gamma in
  let constructors = List.map (fun c -> CNam c, ([], [], [], TCons (booltype, []))) ["True"; "False"] in
  let scope = { values; constructors; records = []; written = VarMap.empty; refined = VarMap.empty } in
  snd (List.fold_left_map resolve_item scope items)
