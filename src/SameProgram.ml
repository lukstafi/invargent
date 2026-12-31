open Defs
open Terms
module Strings = Aux.Strings

exception Differs of string * loc

let changed_clause = "a clause is missing, repeated or out of place here"
let changed_guard = "the guard of this clause is not the one in the source"
let changed_expr = "this expression is not the one in the source"
let changed_tests = "its test clauses are not those in the source"
let changed_definition = "it is missing, or another definition is in its place"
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
  | Num (i, _), Num (j, _) when i = j -> ()
  | String (s, _), String (t, _) when s = t -> ()
  | AssertFalse _, AssertFalse _ -> ()
  | Hole (request, _), Hole (request', _) when request = request' -> ()
  | Cons (k, ss, _), Cons (k', es, _) when k = k' && List.compare_lengths ss es = 0 ->
    List.iter2 same ss es
  | NumAdd (s1, s2, _), NumAdd (a1, a2, _) | App (s1, s2, _), App (a1, a2, _) ->
    same s1 a1; same s2 a2
  | NumCoef (i, s, _), NumCoef (j, a, _) when i = j -> same s a
  | RuntimeFailure (s, _), RuntimeFailure (a, _) -> same s a
  | AssertLeq (s1, s2, s3, _), AssertLeq (a1, a2, a3, _)
  | AssertEqty (s1, s2, s3, _), AssertEqty (a1, a2, a3, _) ->
    same s1 a1; same s2 a2; same s3 a3
  | (Lam (_, ss, loc) | ExLam (_, ss, loc)), Lam (_, cls, _) ->
    same_clauses count added loc ss cls
  | _ -> differs ()

(* The pattern [!] has no location, so a copy of its clause shows in the
   location of the body. *)
and same_clauses count added loc ss cls = match ss, cls with
  | [], [] -> ()
  | (p, guards, s) :: ss, (p', guards', a) :: cls when p = p' ->
    if List.compare_lengths guards guards' <> 0 then
      raise (Differs (changed_guard, clause_loc (p, guards, s)));
    let same = same_expr count added in
    List.iter2 (fun (s1, s2) (a1, a2) -> same s1 a1; same s2 a2) guards guards';
    same s a;
    same_clauses count added loc ss cls
  | cl :: _, _ -> raise (Differs (changed_clause, clause_loc cl))
  | [], _ :: _ -> raise (Differs (changed_clause, loc))

let check source annotated =
  let count = ref 0 in
  let same = same_expr count Strings.empty in
  let names p = List.sort compare (pat_vars [] p) in
  let changed name (what, loc) = raise (Changed_program (name, what, loc)) in
  let definition item annot = match item, annot with
    | PrimVal (_, x, _, code, loc), IPrimVal (_, y, _, code', loc') ->
      x = y && code = code' && loc = loc'
    | LetRecVal (_, x, s, _, tests, loc), ILetRecVal (_, y, a, _, tests', _, _, _) when x = y ->
      same s a;
      if List.compare_lengths tests tests' <> 0 then raise (Differs (changed_tests, loc));
      List.iter2 same tests tests';
      true
    (* A variable of [p] with a hidden type gets a package: the definition
       becomes [let (x, y) = match a with p -> (Ex x, y)]. The source may bind a
       name twice in [p], and then [p'] has it twice too. *)
    | LetVal (_, p, s, _, _),
      ILetVal (_, p', App (Lam (_, [p'', [], e], _), a, _), _, _, _, _, _)
      when p = p'' && returns count p' e && names p = names p' -> same s a; true
    | LetVal (_, p, s, _, _), ILetVal (_, p', a, _, _, _, _, _) -> p = p' && (same s a; true)
    | _ -> false in
  let rec definitions source annotated = match source, annotated with
    | (OrderDecl _ | LatticeDecl _ | TypConstr _ | PrimTyp _ | ValConstr _) :: source, _ ->
      definitions source annotated
    | _, (IOrderDecl _ | ILatticeDecl _ | ITypConstr _ | IPrimTyp _ | IValConstr _) :: annotated ->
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
