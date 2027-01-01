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

type scope = {
  values : typ_scheme Map.Make(String).t;
  constructors : (cns_name * (var_name list * formula * typ list * typ)) list;
  records : (string * string list) list;  (** The last one declared comes first. *)
}

module Names = Map.Make (String)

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

(* {2 The pass over the terms} *)

let pattern_labels labels args = labelled pat_loc labels args
let expr_labels labels args = labelled expr_loc labels args
let value f fields = List.find_map (fun ((f', _), v) -> if f = f' then Some v else None) fields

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

let rec resolve_pattern scope ty bound = function
  | (Zero _ | One _) as p -> p, ty
  | PVar (x, _) as p -> bound := (x, ty) :: !bound; p, ty
  | PAnd (p1, p2, loc) ->
    let p1, ty = resolve_pattern scope ty bound p1 in
    let p2, ty = resolve_pattern scope ty bound p2 in
    PAnd (p1, p2, loc), ty
  | PCons (Record ("", labels), args, loc) ->
    let given = pattern_labels labels args in
    let name, fields = choose scope ty (List.map fst given) loc in
    let args = List.map (fun f -> Option.value ~default:(One loc) (value f given)) fields in
    resolve_pattern scope ty bound (PCons (Record (name, fields), args, loc))
  | PCons (k, args, loc) ->
    let tys, result = constructor scope k (List.length args) in
    let args, result =
      arguments (fun ty p -> resolve_pattern scope ty bound p) tys ty result args in
    PCons (k, args, loc), result

(* {2 The note on an update} *)

(* Each update of the last program, with the kept fields whose types depend on
   what the new fields change. *)
let updates : (loc * string list) list ref = ref []

let note_update scope k given loc =
  match List.assoc_opt k scope.constructors, k with
  | Some (_, phi, tys, _), Record (_, fields) ->
    let replaced, kept =
      List.partition (fun (f, _) -> value f given <> None) (List.combine fields tys) in
    let changed = fvs_typs (List.map snd replaced) in
    let changed = List.fold_left (fun changed atom ->
        let vars = fvs_atom atom in
        if VarSet.disjoint vars changed then changed else VarSet.union vars changed)
        changed phi in
    (match List.filter (fun (_, ty) -> not (VarSet.disjoint (fvs_typ ty) changed)) kept with
     | [] -> ()
     | bound -> updates := (loc, List.map fst bound) :: !updates)
  | _ -> ()

let pr_update_note ppf place =
  let first loc = loc.beg_pos.Lexing.pos_cnum and last loc = loc.end_pos.Lexing.pos_cnum in
  let around = List.filter (fun (loc, _) ->
      first loc <= first place && last place <= last loc) !updates in
  match List.sort (fun (a, _) (b, _) -> compare (last a - first a) (last b - first b)) around with
  | [] -> ()
  | (loc, kept) :: _ ->
    let fields, types, them = match kept with
      | [_] -> "field", "its type", "it"
      | _ -> "fields", "their types", "them" in
    Format.fprintf ppf "%a@\nNote: This update keeps the %s %s with %s. \
                        If that is the cause, replace %s too.@\n"
      pr_loc_long loc fields (quoted_list kept) types them

let monomorphic (x, ty) = x, ([], [], ty)

let rec resolve_expr scope expected (e : uexpr) : uexpr * typ =
  let e, ty = visit scope expected e in
  e, if is_unknown ty then expected else ty

and visit scope expected e =
  let operand e = fst (resolve_expr scope (unknown ()) e) in
  match e with
  | Var (x, _) ->
    e, (match Names.find_opt x scope.values with
        | Some (vs, phi, ty) -> List.hd (instance vs phi [ty])
        | None -> unknown ())
  | String _ -> e, ty_string
  | AssertFalse _ | Hole _ -> e, unknown ()
  | Arith (op, loc) -> Arith (map_arith operand op, loc), unknown ()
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
    let args, result = arguments (resolve_expr scope) tys expected result args in
    Cons (k, args, loc), result
  | App ((Lam _ | ExLam _) as f, a, loc) ->
    let a, arg = resolve_expr scope (unknown ()) a in
    let f, result = resolve_function scope arg expected f in
    App (f, a, loc), result
  | App (f, a, loc) ->
    let f, ty = resolve_expr scope (unknown ()) f in
    (match opened ty with
     | Fun (arg, result) ->
       let args, result = arguments (resolve_expr scope) [arg] expected result [a] in
       App (f, List.hd args, loc), result
     | _ -> App (f, operand a, loc), unknown ())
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
    let record, ty = resolve_expr scope (unknown ()) record in
    let given = expr_labels labels args in
    let labels = List.map fst given in
    let name, fields = choose scope (if is_unknown ty then expected else ty) labels loc in
    let k = Record (name, fields) in
    let parts = List.map (fun f -> match value f given with
        | Some e -> One loc, e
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

and resolve_binder scope ty p =
  let bound = ref [] in
  let p, _ = resolve_pattern scope ty bound p in
  p, bind_all (List.map monomorphic !bound) scope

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
  | Some { scheme = (_, phi, ty) as scheme; _ } ->
    let scope = bind_all [x, scheme] scope in
    fst (resolve_expr scope (subst_typ (solution phi) ty) e), scheme
  | None ->
    let e, ty = resolve_expr (bind_all [monomorphic (x, unknown ())] scope) (unknown ()) e in
    e, ([], [], ty)

let resolve items =
  updates := [];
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
      let scope = bind_all [x, scheme_of_x] scope in
      let tests = List.map (fun e -> fst (resolve_expr scope (TCons (booltype, [])) e)) tests in
      scope, LetRecVal (docu, x, e, scheme, tests, loc)
    | LetVal (docu, p, e, scheme, loc) ->
      let vs, expected = match scheme with
        | Some { scheme; _ } ->
          let vs, phi, ty = closed scheme in
          vs, subst_typ (solution phi) ty
        | None -> [], unknown () in
      let e, ty = resolve_expr scope expected e in
      let bound = ref [] in
      let p, _ = resolve_pattern scope (if scheme = None then ty else expected) bound p in
      bind_all (List.map (fun (x, ty) -> x, (vs, [], ty)) !bound) scope,
      LetVal (docu, p, e, scheme, loc) in
  let values = List.fold_left (fun values (x, scheme) -> Names.add x scheme values)
      Names.empty builtin_gamma in
  let constructors = List.map (fun c -> CNam c, ([], [], [], TCons (booltype, []))) ["True"; "False"] in
  snd (List.fold_left_map resolve_item { values; constructors; records = [] } items)
