open Defs
open Terms
module Strings = Aux.Strings

exception Differs of string * loc

let changed_clause = "a clause is missing, repeated or out of place here"
let changed_guard = "the guard of this clause is not the one in the source"
let changed_expr = "this expression is not the one in the source"
let changed_tests = "its test clauses are not those in the source"
let changed_definition = "it is missing, or another definition is in its place"
let changed_declaration = "its declaration is not the one in the source"
let changed_type = "its type is not the one in the source"
let added_definition = "the source does not have it here"

type value =
  | Name of string
  | Applied of string * string

(* Whether [e] is [value] again, possibly inside packages. Then a [let] that
   binds the value and goes on with [e] changes nothing. These are the shapes of
   [Infer.pack_value] and [Infer.forward_value]. A function is one step longer:
   [fun y -> f y] stands for [f]. An application has no such step, since it
   would run later than in the source. *)
let rec rebuilds count value (e : texpr) =
  incr count;
  match value, e with
  | Name x, Var (y, _) -> x = y
  | Applied (f, x), App (Var (g, _), Var (y, _), _) -> f = g && x = y
  | _, Cons (Extype _, [e], _) -> rebuilds count value e
  | _, Letin (_, p, bound, e, _) -> rebuilds count value bound && rebinds count p e
  | Name f, Lam (_, [PVar (x, _), [], e], _) -> f <> x && rebuilds count (Applied (f, x)) e
  | _ -> false

(* Whether [e] is the variable [p], or the tuple of the variables in the tuple
   [p]. *)
and returns count p e = match p, e with
  | PVar (x, _), _ -> rebuilds count (Name x) e
  | PCons (CNam "Tuple", ps, _), Cons (CNam "Tuple", es, _) ->
    incr count;
    List.compare_lengths ps es = 0
    && List.for_all2 (fun p e -> match p with
        | PVar (x, _) -> rebuilds count (Name x) e
        | _ -> false) ps es
  | _ -> false

(* Whether [e] is the value that the pattern [p] of inference has taken apart. A
   name that [p] binds twice would stand for two parts of the value. *)
and rebinds count p e =
  returns count p e
  && let names = pat_vars [] p in
  List.length (List.sort_uniq compare names) = List.length names

(* [e] with the function [f] in the place of its name [x], where
   [Infer.name_consumed_matches] took it out. *)
let with_function x f : texpr -> texpr option = function
  | Var (y, _) when x = y -> Some f
  | App (Var (y, _), arg, loc) when x = y -> Some (App (f, arg, loc))
  | Letin (docu, p, Var (y, _), e, loc) when x = y -> Some (Letin (docu, p, f, e, loc))
  | _ -> None

(* [added] has the names that inference gave to functions in scope. The source
   cannot mean them, so no variable matches one, and each is used only where
   [with_function] puts the function back.

   Every expression is compared with its location. So a copy of another
   expression or clause differs even if its text is the same. The location of a
   pattern also tells the user's [let] from one that inference put around it. *)
let rec same_expr count added (s : uexpr) (a : texpr) =
  let same = same_expr count added in
  let differs () = raise (Differs (changed_expr, expr_loc s)) in
  incr count;
  match s, a with
  (* What follows either of these is never run, and inference leaves it out. *)
  | Letin (_, _, AssertFalse _, _, loc), AssertFalse loc' when loc = loc' -> ()
  | Letin (_, _, (RuntimeFailure _ as s), _, _), RuntimeFailure _ -> same s a
  | Letin (_, p, s1, s2, loc), Letin (_, p', a1, a2, loc') when p = p' && loc = loc' ->
    same s1 a1; same s2 a2
  | _, Letin (_, p, a, e, _) when rebinds count p e -> same s a
  | Letrec (_, _, x, s1, s2, loc), Letrec (_, _, y, a1, a2, loc') when x = y && loc = loc' ->
    same s1 a1; same s2 a2
  | _, Letrec (_, _, x, (Lam _ as f), e, _) ->
    (match with_function x f e with
     | Some a -> same_expr count (Strings.add x added) s a
     | None -> differs ())
  | _ when expr_loc s <> expr_loc a -> differs ()
  | Var (x, _), Var (y, _) when x = y && not (Strings.mem x added) -> ()
  | Arith (Num i, _), Arith (Num j, _) when i = j -> ()
  | String (s, _), String (t, _) when s = t -> ()
  | AssertFalse _, AssertFalse _ -> ()
  | Hole (request, _), Hole (request', _) when request = request' -> ()
  | Cons (k, ss, _), Cons (k', es, _) when k = k' && List.compare_lengths ss es = 0 ->
    List.iter2 same ss es
  | Arith (NumAdd (s1, s2), _), Arith (NumAdd (a1, a2), _) | App (s1, s2, _), App (a1, a2, _) ->
    same s1 a1; same s2 a2
  | Arith (NumCoef (i, s), _), Arith (NumCoef (j, a), _) when i = j -> same s a
  | RuntimeFailure (s, _), RuntimeFailure (a, _) -> same s a
  | AssertLeq (s1, s2, s3, _), AssertLeq (a1, a2, a3, _)
  | AssertEqty (s1, s2, s3, _), AssertEqty (a1, a2, a3, _) ->
    same s1 a1; same s2 a2; same s3 a3
  | (Lam (_, ss, loc) | ExLam (_, ss, loc)), Lam (_, cls, _) ->
    same_clauses count added loc ss cls
  | _ -> differs ()

and same_clauses count added loc ss cls = match ss, cls with
  | [], [] -> ()
  | (p, guards, s) :: ss, (p', guards', a) :: cls when p = p' ->
    let changed_guard () = raise (Differs (changed_guard, clause_loc (p, guards, s))) in
    if List.compare_lengths guards guards' <> 0 then changed_guard ();
    let same = same_expr count added in
    List.iter2 (fun g g' -> match g, g' with
        | Guard_leq (s1, s2), Guard_leq (a1, a2) -> same s1 a1; same s2 a2
        | Guard_bool s, Guard_bool a -> same s a
        | (Guard_leq _ | Guard_bool _), _ -> changed_guard ())
      guards guards';
    same s a;
    same_clauses count added loc ss cls
  | cl :: _, _ -> raise (Differs (changed_clause, clause_loc cl))
  | [], _ :: _ -> raise (Differs (changed_clause, loc))

(* Whether [goal] holds wherever [known] does, for all values of the variables.
   @raise NumLogic.Nonlinear_elimination when [goal] is not shown and either of
   them has a product of variables, about which the solver does not know all. *)
let implied ~order ~lattice known goal =
  match unify empty_q known with
  | exception Contradiction _ -> true
  | known ->
  match unify empty_q (subst_formula known.cnj_typ goal) with
  | exception Contradiction _ -> false
  | goal ->
    let max_rows = 1024 in
    let solved = lazy (NumLogic.satisfiable ~max_rows known.cnj_num) in
    let numeric atom =
      List.exists (NumDefs.eq_atom atom) known.cnj_num
      || (match Lazy.force solved with
          | Aux.Left _ -> true
          | Aux.Right state -> NumLogic.implies_cnj ~max_rows state [atom])
      || (List.exists NumDefs.is_nonlinear_atom (atom :: known.cnj_num)
          && raise NumLogic.Nonlinear_elimination) in
    (* An equation between types that [known] does not have is left over here. *)
    VarMap.is_empty goal.cnj_typ
    && subformula goal.cnj_so known.cnj_so
    && List.for_all numeric goal.cnj_num
    && (match OrderLogic.satisfiable order known.cnj_ord with
        | Aux.Left _ -> true
        | Aux.Right state -> OrderLogic.implies_cnj order state goal.cnj_ord)
    && (match LatticeLogic.satisfiable lattice known.cnj_lat with
        | Aux.Left _ -> true
        | Aux.Right state -> LatticeLogic.implies_cnj lattice state goal.cnj_lat)

(* The equations of a constructor's constraint, solved as [Infer.constructor_subst]
   solves them, and the rest of the constraint. *)
let solution ~order ~lattice vs phi =
  let bvs = vars_of_list vs in
  try
    let {cnj_typ; cnj_num; cnj_ord; cnj_lat; cnj_so} = solve empty_q phi in
    let num, _, cnj_num = NumLogic.separate_subst empty_q ~bvs ~apply:true cnj_num in
    let ord, _, cnj_ord = OrderLogic.separate_subst order empty_q ~bvs ~apply:true cnj_ord in
    let lat, _, cnj_lat = LatticeLogic.separate_subst lattice empty_q ~bvs ~apply:true cnj_lat in
    let more_sb = varmap_merge num (varmap_merge ord lat) in
    update_sb ~more_sb cnj_typ,
    unsep_formulas {cnj_typ = VarMap.empty; cnj_num; cnj_ord; cnj_lat;
                    cnj_so = subst_formula more_sb cnj_so}
  with NumDefs.Coefficient_overflow _ -> VarMap.empty, phi

(* Inference solves the equations in the constraint [phi] of a constructor, and
   puts the values of variables in its type. So [phi'], [args'] and [params']
   can look different, and the constructor is the same if each form has all
   instances of the other. The source has those of the annotated form if [phi']
   implies [phi] for some values of the variables that are gone. [solution] only
   proposes these values: [implied] tests every constraint of the source, also
   one that solving has lost. Where it cannot tell, the solution itself has to be
   the annotated form. *)
let same_constructor ~order ~lattice (vs, phi, args, params) (phi', args', params') =
  let params = List.map (fun v -> TVar v) params in
  List.compare_lengths params params' = 0 && List.compare_lengths args args' = 0 &&
  let tys = params @ args and tys' = params' @ args' in
  let equal = List.map2 (fun t t' -> Eqty (t, t', dummy_loc)) tys tys' in
  let solved, rest = solution ~order ~lattice vs phi in
  let kept = VarSet.union (fvs_formula phi') (fvs_typs tys') in
  let values = VarMap.filter (fun v _ -> not (VarSet.mem v kept)) solved in
  try
    VarMap.for_all (fun v (t, _) -> typ_fits_sort t (var_sort v)) values
    && implied ~order ~lattice phi' (subst_formula values (equal @ phi))
    && implied ~order ~lattice phi (equal @ phi')
  with NumLogic.Nonlinear_elimination | NumLogic.Projection_limit _
     | NumDefs.Coefficient_overflow _ ->
    subformula rest phi' && subformula phi' rest
    && List.map (subst_typ solved) tys = tys'

(* The declarations that the checker gets before any definition leave out values
   and lattices. With [declared_first] the source is read without them too. *)
let compare_programs ~declared_first source annotated =
  let count = ref 0 in
  let order = order_of_struct_items source and lattice = ref LatticeDefs.empty_poset in
  let packages = List.filter_map (function
      | TypConstr (_, (Extype _ as k), _, _, _) -> Some k
      | _ -> None) source in
  let extend_lattice chains =
    lattice := Result.get_ok (LatticeDefs.extend_poset !lattice chains) in
  let same = same_expr count Strings.empty in
  let names p = List.sort compare (pat_vars [] p) in
  let changed name (what, loc) = raise (Changed_program (name, what, loc)) in
  let definition item annot = match item, annot with
    | OrderDecl (_, chains, loc), IOrderDecl (_, chains', loc') when loc = loc' ->
      chains = chains' || raise (Differs (changed_declaration, loc))
    | LatticeDecl (_, chains, loc), ILatticeDecl (_, chains', loc') when loc = loc' ->
      if chains <> chains' then raise (Differs (changed_declaration, loc));
      extend_lattice chains;
      true
    | TypConstr (_, k, sorts, invariant, loc), ITypConstr (_, k', sorts', invariant', loc')
      when k = k' && loc = loc' ->
      (sorts, invariant) = (sorts', invariant') || raise (Differs (changed_declaration, loc))
    | PrimTyp (_, k, sorts, code, loc), IPrimTyp (_, k', sorts', code', loc')
      when k = k' && loc = loc' ->
      (sorts, code) = (sorts', code') || raise (Differs (changed_declaration, loc))
    | ValConstr (_, k, vs, phi, args, c, params, loc),
      IValConstr (_, k', _, phi', args', c', params', _, loc') when k = k' && loc = loc' ->
      c = c' && same_constructor ~order ~lattice:!lattice (vs, phi, args, params) (phi', args', params')
      || raise (Differs (changed_type, loc))
    | PrimVal (_, x, sch, code, loc), IPrimVal (_, y, sch', code', loc')
      when x = y && code = code' && loc = loc' ->
      sch = sch' || raise (Differs (changed_type, loc))
    | LetRecVal (_, x, s, _, tests, loc), ILetRecVal (_, y, a, _, tests', _, _, _) when x = y ->
      same s a;
      if List.compare_lengths tests tests' <> 0 then raise (Differs (changed_tests, loc));
      List.iter2 same tests tests';
      true
    (* A variable of [p] with a hidden type gets a package: the definition
       becomes [let (x, y) = match a with p -> (Ex x, y)]. *)
    | LetVal (_, p, s, _, _),
      ILetVal (_, p', App (Lam (_, [p'', [], e], _), a, _), _, _, _, _, _)
      when p = p'' && returns count p' e && names p = names p' -> same s a; true
    | LetVal (_, p, s, _, _), ILetVal (_, p', a, _, _, _, _, _) -> p = p' && (same s a; true)
    | _ -> false in
  let rec definitions source annotated = match source, annotated with
    | LatticeDecl (_, chains, _) :: source, _ when declared_first ->
      extend_lattice chains;
      definitions source annotated
    | (PrimVal _ | LetRecVal _ | LetVal _) :: source, _ when declared_first ->
      definitions source annotated
    | _, ITypConstr (_, (Extype _ as k), _, _, _) :: annotated when not (List.mem k packages) ->
      definitions source annotated
    | _, IValConstr (_, (Extype _ as k), _, _, _, c, _, _, _) :: annotated
      when k = c && not (List.mem k packages) ->
      definitions source annotated
    | [], [] -> ()
    | item :: source, annot :: annotated
      when (try definition item annot with Differs (what, loc) ->
          changed (fst (struct_item_name_loc item)) (what, loc)) ->
      definitions source annotated
    | item :: _, _ ->
      let name, loc = struct_item_name_loc item in
      changed name (changed_definition, loc)
    | [], annot :: _ ->
      let name, loc = annot_item_name_loc annot in
      changed name (added_definition, loc) in
  definitions source annotated;
  !count

let check = compare_programs ~declared_first:false

let check_declarations source declarations =
  ignore (compare_programs ~declared_first:true source declarations)
