(** Data structures and printing for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)
let show_extypes = ref false

(** {2 Definitions} *)

let debug = ref false

open Aux
open Defs

type cns_name =
| CNam of string
| Extype of int
| Record of string * string list

let tuple = CNam "Tuple"

(* Each traversal owns its declarations. The parser also needs arities and
   the checker needs schemes, so keep the first span beside that information. *)
let check_constructor_name declared name loc =
  let refuse msg = raise (Report_toplevel (msg, Some loc)) in
  match name with
  (* A record type is declared once, so its constructor is too. *)
  | Extype _ | Record _ -> ()
  | CNam "Tuple" ->
    refuse "Cannot declare constructor Tuple: Tuple is the built-in tuple constructor"
  | CNam (("True" | "False") as n) ->
    refuse (Printf.sprintf "Cannot declare constructor %s: %s is a constructor of the built-in Bool" n n)
  | CNam n ->
    match Hashtbl.find_opt declared name with
    | None -> ()
    | Some (first, _) ->
      let where = if first = dummy_loc then "" else Format.asprintf " at %a" pr_loc_span first in
      refuse (Printf.sprintf "Cannot declare constructor %s: %s is already declared%s" n n where)

let declare_constructor declared name loc data =
  check_constructor_name declared name loc;
  Hashtbl.replace declared name (loc, data)

let numtype = CNam "Num"
let integertype = CNam "Integer"
let booltype = CNam "Bool"
let stringtype = CNam "String"
let builtin_progseq = "builtin_progseq"
let sequence_operator = ";"
let sequence_operand = "_first"

module CNames =
    Set.Make (struct type t = cns_name let compare = Stdlib.compare end)
let cnames_of_list l =
  List.fold_right CNames.add l CNames.empty
let add_cnames l vs =
  List.fold_right CNames.add l vs

let init_types = cnames_of_list
    [tuple; numtype; integertype; CNam "Int"; CNam "Float"; CNam "Bytes"; CNam "Char";
     booltype; stringtype; CNam "Array"]

(* Array has no fixed index signature in source programs (both [Array : type]
   and [Array : type * int] are used, and the OCaml export omits a constructorless
   [datatype Array]), so allow one [datatype]/[type = ..] declaration for it while
   still refusing [external type Array] and any second declaration. *)
let check_type_name ?(prim=false) declared name loc =
  let refuse msg = raise (Report_toplevel (msg, Some loc)) in
  match name with
  | Extype _ | Record _ -> ()
  | CNam n ->
    match Hashtbl.find_opt declared name with
    | Some (first, _) ->
      let where = if first = dummy_loc then "" else Format.asprintf " at %a" pr_loc_span first in
      refuse (Printf.sprintf "Cannot declare type %s: %s is already declared%s" n n where)
    | None ->
      if CNames.mem name init_types && (prim || name <> CNam "Array") then
        refuse (Printf.sprintf "Cannot declare type %s: %s is a built-in type" n n)

let declare_type ?(prim=false) declared name loc data =
  check_type_name ~prim declared name loc;
  Hashtbl.replace declared name (loc, data)

type lc = loc

type pat =
| Zero of loc
| One of loc
| PVar of string * loc
| PAnd of pat * pat * loc
| PCons of cns_name * pat list * loc

let pat_loc = function
  | Zero loc | One loc -> loc
  | PVar (_, loc) -> loc
  | PAnd (_, _, loc) -> loc
  | PCons (_, _, loc) -> loc

let rec pat_vars acc = function
  | Zero _ | One _ -> acc
  | PVar (x, _) -> x :: acc
  | PAnd (p1, p2, _) -> pat_vars (pat_vars acc p1) p2
  | PCons (_, args, _) -> List.fold_left pat_vars acc args

let only_name_after_as = "have a pattern other than a name after as"

let rec unwritable_pat = function
  | Zero loc -> Some ("contain the pattern !", loc)
  | One _ | PVar _ -> None
  | PAnd (p1, PVar _, _) -> unwritable_pat p1
  | PAnd (p1, p2, _) ->
    (match unwritable_pat p1 with
     | None -> Some (only_name_after_as, pat_loc p2)
     | refused -> refused)
  | PCons (_, args, _) -> List.find_map unwritable_pat args

let resolve_field_split_var name pat =
  let hits = ref [] in
  let rec walk ~in_cns ~in_as_rhs = function
    | Zero _ | One _ -> ()
    | PVar (x, loc) ->
      if x = name then hits := (loc, in_cns, in_as_rhs) :: !hits
    | PAnd (p1, p2, _) ->
      walk ~in_cns ~in_as_rhs p1;
      walk ~in_cns ~in_as_rhs:true p2
    | PCons (_, args, _) ->
      List.iter (walk ~in_cns:true ~in_as_rhs) args in
  walk ~in_cns:false ~in_as_rhs:false pat;
  match !hits with
  | [] ->
    Error ("cannot split field " ^ name ^ ": binder is not bound by this arm's pattern")
  | (loc, in_cns, in_as_rhs) :: _ ->
    if in_as_rhs then
      Error ("cannot split field " ^ name ^ ": binder is on the right-hand side of an as-pattern")
    else if not in_cns then
      Error ("cannot split field " ^ name
             ^ ": binder is at the root of the pattern; use match ... with ? or function ? to split the whole scrutinee")
    else Ok loc

let rec replace_pat_var target_loc replacement = function
  | PVar (_, loc) when loc = target_loc -> replacement
  | (Zero _ | One _ | PVar _) as p -> p
  | PAnd (p1, p2, loc) ->
    PAnd (replace_pat_var target_loc replacement p1,
          replace_pat_var target_loc replacement p2, loc)
  | PCons (k, args, loc) ->
    PCons (k, List.map (replace_pat_var target_loc replacement) args, loc)

let prune_pat_to_var target_loc pat =
  let rec contains = function
    | PVar (_, loc) -> loc = target_loc
    | Zero _ | One _ -> false
    | PAnd (p1, p2, _) -> contains p1 || contains p2
    | PCons (_, args, _) -> List.exists contains args in
  let rec prune = function
    | PVar (_, loc) as p when loc = target_loc -> p
    | Zero _ | One _ | PVar _ -> One dummy_loc
    | PAnd (p1, p2, loc) ->
      let c1 = contains p1 and c2 = contains p2 in
      if c1 && c2 then PAnd (prune p1, prune p2, loc)
      else if c1 then prune p1
      else if c2 then prune p2
      else One dummy_loc
    | PCons (k, args, loc) ->
      if List.exists contains args then
        PCons (k, List.map (fun a -> if contains a then prune a else One dummy_loc) args, loc)
      else One dummy_loc in
  prune pat

type guard_hole_kind =
| Guard_if
| Guard_eif
| Guard_when

type hole_request =
| Fill
| Cases of lc
| Field_split of string * lc * lc * lc option
| Guard of guard_hole_kind

(* Integer arithmetic over operands of type ['e]. *)
type 'e arith =
| Num of int
| NumAdd of 'e * 'e
| NumCoef of int * 'e

(* One conjunct of a [when] clause. *)
type 'e guard =
| Guard_leq of 'e * 'e
| Guard_bool of 'e

(* Inference draws fresh variables while it maps, so both keep the order in
   which OCaml evaluates the arguments of a constructor. *)
let map_arith f = function
  | Num _ as n -> n
  | NumAdd (a, b) -> NumAdd (f a, f b)
  | NumCoef (k, a) -> NumCoef (k, f a)

let map_guard f = function
  | Guard_leq (a, b) -> Guard_leq (f a, f b)
  | Guard_bool a -> Guard_bool (f a)

let arith_operands = function
  | Num _ -> []
  | NumAdd (a, b) -> [a; b]
  | NumCoef (_, a) -> [a]

let guard_operands guards =
  List.concat_map (function
      | Guard_leq (a, b) -> [a; b]
      | Guard_bool a -> [a]) guards

type ('a, 'b) expr =
| Var of string * loc
| Arith of ('a, 'b) expr arith * loc
| String of string * loc
| Cons of cns_name * ('a, 'b) expr list * loc
| App of ('a, 'b) expr * ('a, 'b) expr * loc
| Lam of 'b * ('a, 'b) clause list * loc
| ExLam of int * ('a, 'b) clause list * loc
| Letrec of string option * 'a * string * ('a, 'b) expr * ('a, 'b) expr * loc
| Letin of string option * pat * ('a, 'b) expr * ('a, 'b) expr * loc
| AssertFalse of loc
| Hole of hole_request * loc
| RuntimeFailure of ('a, 'b) expr * loc
| AssertLeq of ('a, 'b) expr * ('a, 'b) expr * ('a, 'b) expr * loc
| AssertEqty of ('a, 'b) expr * ('a, 'b) expr * ('a, 'b) expr * loc

and ('a, 'b) clause =
  pat * ('a, 'b) expr guard list * ('a, 'b) expr

let expr_loc = function
  | Var (_, loc)
  | Arith (_, loc)
  | String (_, loc)
  | Cons (_, _, loc)
  | App (_, _, loc)
  | Lam (_, _, loc)
  | ExLam (_, _, loc)
  | Letrec (_, _, _, _, _, loc)
  | Letin (_, _, _, _, loc)
  | AssertFalse loc
  | Hole (_, loc)
  | RuntimeFailure (_, loc)
  | AssertLeq (_, _, _, loc)
  | AssertEqty (_, _, _, loc)
    -> loc

let clause_loc (pat, _, exp) =
  loc_union (pat_loc pat) (expr_loc exp)

module NameMap = Map.Make (String)

(* How evaluating a value uses a variable whose own value may not exist yet,
   from the least demanding use to the most. *)
type use =
| Stored    (* put in a constructor or given another name *)
| Returned  (* the result is the variable itself *)
| Inspected (* the evaluation reads what the variable holds *)

let join_uses = NameMap.union (fun _ a b -> Some (max a b))

let rec inspects_scrutinee = function
  | One _ | PVar _ -> false
  | PAnd (p, q, _) -> inspects_scrutinee p || inspects_scrutinee q
  | Zero _ | PCons _ -> true

(* The use of every variable that evaluating the expression reaches, when
   the expression's own result is used as [demand] says. A function's body is
   not evaluated, so its variables have none. The demand on a bound expression
   is the use of its pattern's variables in the scope: this finds a variable
   behind any chain of local names, and leaves out what the result does not
   depend on. [opens p] tells that the [let] of [p] also opens an existential
   package. *)
let rec evaluation_uses ~opens demand e =
  let uses = evaluation_uses ~opens in
  let all_uses demand es =
    List.fold_left (fun acc e -> join_uses acc (uses demand e))
      NameMap.empty es in
  (* [scopes] pairs each pattern [e] is matched against with the uses in the
     code under it. *)
  let binding_uses ?(opened = false) e scopes =
    let demand, acc = List.fold_left (fun (demand, acc) (p, scope) ->
        let vars = pat_vars [] p in
        let own = if opened || inspects_scrutinee p then Inspected else Stored in
        List.fold_left (fun u x ->
            Option.fold ~none:u ~some:(max u) (NameMap.find_opt x scope))
          (max demand own) vars,
        join_uses acc (NameMap.filter (fun x _ -> not (List.mem x vars)) scope))
        (Stored, NameMap.empty) scopes in
    join_uses (uses demand e) acc in
  match e with
  | String _ | Lam _ | ExLam _ | Hole _ | AssertFalse _ ->
    NameMap.empty
  | Var (x, _) -> NameMap.singleton x demand
  (* A match can take a stored part out, so inspecting the whole counts as
     inspecting the parts. *)
  | Cons (_, args, _) ->
    all_uses (if demand = Inspected then Inspected else Stored) args
  | Arith (op, _) -> all_uses Inspected (arith_operands op)
  | RuntimeFailure (a, _) -> uses Inspected a
  | AssertLeq (a, b, e, _) | AssertEqty (a, b, e, _) ->
    join_uses (all_uses Inspected [a; b]) (uses demand e)
  | Letin (_, p, e1, e2, _) ->
    binding_uses ~opened:(opens p) e1 [p, uses demand e2]
  | Letrec (_, _, x, e1, e2, loc) ->
    NameMap.remove x (binding_uses e1 [PVar (x, loc), uses demand e2])
  | App (Lam (_, cls, _), arg, _) ->
    binding_uses arg (List.map (fun (p, guards, body) ->
        p, join_uses (all_uses Inspected (guard_operands guards)) (uses demand body)) cls)
  | App (a, b, _) -> all_uses Inspected [a; b]

(* The values of the thesis's calculus, [v ::= K v̄ | λ(c̄)], with variables
   and literals, with arithmetic on values, and with a [let] or a [match] of
   values around values: a [match] is the application of a [function] to its
   scrutinee. Evaluating one calls no function, so it allocates no state
   that two instances of its type could share. Arithmetic counts because
   the parser puts a sum in the guard it writes for the else arm of a
   numeric [if]. A hole counts as a value: the program that holds it is
   never accepted, and its fill is judged when it is written (#432). *)
let rec is_value = function
  | Var _ | String _ | Lam _ | ExLam _ | Hole _ -> true
  | Arith (op, _) -> List.for_all is_value (arith_operands op)
  | Cons (_, args, _) -> List.for_all is_value args
  | Letin (_, _, e1, e2, _) -> is_value e1 && is_value e2
  | Letrec (_, _, x, e1, e2, _) -> rec_value_error x e1 = None && is_value e2
  | App (Lam (_, cls, _), arg, _) ->
    is_value arg && List.for_all (fun (_, guards, body) ->
        List.for_all is_value (guard_operands guards) &&
        is_value body) cls
  | App _ | AssertFalse _ | RuntimeFailure _ | AssertLeq _ | AssertEqty _ ->
    false

(* What [let rec x] may bind, the [v] of [μx.v]: a function, or a
   constructor applied to values, or another variable, which is an alias of
   a value. Its evaluation may store [x], as cyclic values do. If it
   returned [x], the definition would say [x = x], which holds at every
   type, an empty one included. If it inspected [x], the types of the parts
   of [x] would rest on [x] having its type already (#1082). *)
and rec_value_error ?(opens = fun _ -> false) x e =
  let error reason =
    Some ("The right-hand side of let rec " ^ x ^ " is not a value: " ^ reason) in
  if not (is_rec_form e) then
    error "a function, a constructor applied to values, or another variable"
  else match NameMap.find_opt x (evaluation_uses ~opens Returned e) with
    | Some (Returned | Inspected) ->
      error ("evaluating it needs " ^ x ^ " before " ^ x ^ " is defined")
    | Some Stored | None -> None

and is_rec_form = function
  | Lam _ | ExLam _ | Hole _ | Var _ -> true
  | Cons (_, args, _) -> List.for_all is_value args
  | Letin (_, _, e1, e2, _) -> is_value e1 && is_rec_form e2
  | Letrec (_, _, y, e1, e2, _) -> rec_value_error y e1 = None && is_rec_form e2
  | Arith _ | String _ | App _ | AssertFalse _ | RuntimeFailure _
  | AssertLeq _ | AssertEqty _ -> false

let rec non_value_letrec ?opens e =
  let first = List.find_map (non_value_letrec ?opens) in
  match e with
  | Var _ | String _ | AssertFalse _ | Hole _ -> None
  | Arith (op, _) -> first (arith_operands op)
  | RuntimeFailure (a, _) -> first [a]
  | App (a, b, _) | Letin (_, _, a, b, _) -> first [a; b]
  | Cons (_, args, _) -> first args
  | AssertLeq (a, b, c, _) | AssertEqty (a, b, c, _) -> first [a; b; c]
  | Letrec (_, _, x, e1, e2, loc) ->
    (match let_rec_error ?opens x e1 loc with
     | Some _ as error -> error
     | None -> first [e2])
  | Lam (_, cls, _) | ExLam (_, cls, _) ->
    first (List.concat_map (fun (_, guards, body) -> guard_operands guards @ [body]) cls)

(* A refused definition inside [e] also makes [e] no value. It comes first,
   as the one to repair. *)
and let_rec_error ?opens x e loc =
  match non_value_letrec ?opens e with
  | Some _ as error -> error
  | None -> Option.map (fun msg -> msg, loc) (rec_value_error ?opens x e)

let non_value_generalized_msg x vs =
  "The definition of " ^ x ^ " is not a value, so its type cannot be \
   generalized over " ^ String.concat ", " (List.map Defs.var_str vs)

let rec expr_uses_var name = function
  | Var (x, _) -> x = name
  | String _ | AssertFalse _ | Hole _ -> false
  | Arith (op, _) -> List.exists (expr_uses_var name) (arith_operands op)
  | RuntimeFailure (a, _) -> expr_uses_var name a
  | App (a, b, _) -> expr_uses_var name a || expr_uses_var name b
  | Cons (_, args, _) -> List.exists (expr_uses_var name) args
  | AssertLeq (a, b, c, _) | AssertEqty (a, b, c, _) ->
    expr_uses_var name a || expr_uses_var name b || expr_uses_var name c
  | Letin (_, p, e1, e2, _) ->
    expr_uses_var name e1 ||
    (not (List.mem name (pat_vars [] p)) && expr_uses_var name e2)
  | Letrec (_, _, x, e1, e2, _) ->
    x <> name && (expr_uses_var name e1 || expr_uses_var name e2)
  | Lam (_, cls, _) | ExLam (_, cls, _) ->
    List.exists (fun (p, guards, body) ->
        not (List.mem name (pat_vars [] p)) &&
        (List.exists (expr_uses_var name) (guard_operands guards)
         || expr_uses_var name body)) cls

(* The holes of an expression, in source order, including those in clause
   guards and in code that typing skips, such as the continuation of a
   [let] over [assert false] (#432). *)
let expr_holes ?(filter = fun _ -> true) e =
  let rec aux acc = function
    | Hole (req, loc) -> if filter req then loc :: acc else acc
    | App ((Lam (_, [One _, [], Hole (Cases whole as req, q)], _)
           | ExLam (_, [One _, [], Hole (Cases whole as req, q)], _)), scrut, loc)
      when whole = loc ->
      (* Visit the scrutinee before an explicit match split's [?] to keep
         source order; an applied [(function ?) arg] has [whole <> loc] and
         falls through to [App], visiting [?] before [arg]. *)
      let acc = aux acc scrut in
      if filter req then q :: acc else acc
    | Var _ | String _ | AssertFalse _ -> acc
    | Arith (op, _) -> List.fold_left aux acc (arith_operands op)
    | RuntimeFailure (a, _) -> aux acc a
    | App (a, b, _) | Letin (_, _, a, b, _)
    | Letrec (_, _, _, a, b, _) -> aux (aux acc a) b
    | Cons (Record _, args, _) ->
      (* The fields stand in the order of the declaration. *)
      let place loc = loc.beg_pos.Lexing.pos_cnum in
      List.rev_append
        (List.stable_sort (fun a b -> compare (place a) (place b))
           (List.concat_map (fun arg -> List.rev (aux [] arg)) args)) acc
    | Cons (_, args, _) -> List.fold_left aux acc args
    | AssertLeq (a, b, c, _) | AssertEqty (a, b, c, _) ->
      aux (aux (aux acc a) b) c
    | Lam (_, cls, _) | ExLam (_, cls, _) ->
      List.fold_left (fun acc (_, guards, body) ->
          aux (List.fold_left aux acc (guard_operands guards)) body) acc cls in
  List.rev (aux [] e)

let guard_hole_of_guards = function
  | [Guard_bool (Hole (Guard kind, q_loc))] -> Some (kind, q_loc)
  | _ -> None

let guard_if_arms = function
  | [One _, [Guard_bool (Hole (Guard ((Guard_if | Guard_eif) as kind), q_loc))], e1;
     One _, [], e2] ->
    Some (kind, q_loc, e1, e2)
  | _ -> None

let comparison_arms ineqs e1 e2 loc1 loc2 = match ineqs with
  (* Numeric guards have Integer operands. The generated literal marks
     the implicit else complement for the overflow scan and the export. *)
  | [Guard_leq (lhs, rhs)] ->
    let above = Arith (NumAdd (rhs, Arith (Num 1, dummy_loc)), loc2) in
    [One loc1, ineqs, e1;
     One loc2, [Guard_leq (above, lhs)], e2]
  | _ -> [One loc1, ineqs, e1; One loc2, [], e2]

let share_condition = function
  | [p1, ([Guard_leq (lhs, rhs)] as guards), e1;
     p2, [Guard_leq (Arith (NumAdd (_, (Arith (Num 1, lc) as one)), loc), _)], e2]
    when lc = dummy_loc ->
    [p1, guards, e1; p2, [Guard_leq (Arith (NumAdd (rhs, one), loc), lhs)], e2]
  | cls -> cls

let guarded_conditional = function
  | App (Lam (_, [One _, (_ :: _ as guards), e1; One _, complement, e2], _),
         Cons (CNam "Tuple", [], _), _) ->
    (match guards, complement with
     | _, [] -> Some (guards, e1, e2)
     (* Only the mark of [comparison_arms] tells an [if] from two clauses of the
        source, whose guards are both evaluated. The operands do not: inference
        can name a function differently in each copy of a condition. *)
     | [Guard_leq _], [Guard_leq (Arith (NumAdd (_, Arith (Num 1, lc)), _), _)]
       when lc = dummy_loc -> Some (guards, e1, e2)
     | _ -> None)
  | _ -> None

let cns_str = function
  | CNam c -> c
  | Extype i -> "Ex"^string_of_int i
  | Record (name, _) -> "record "^name

let connected_by vars seed items =
  let rec loop vs =
    let vs' = List.fold_left (fun acc a ->
        let avs = vars a in
        if VarSet.is_empty (VarSet.inter acc avs) then acc
        else VarSet.union acc avs) vs items in
    if VarSet.cardinal vs' = VarSet.cardinal vs then vs else loop vs' in
  let reach = loop seed in
  List.filter (fun a -> not (VarSet.is_empty (VarSet.inter reach (vars a)))) items

let kept_field f = "_" ^ f
let is_kept_field x = x <> "" && x.[0] = '_'

(* The wildcards that [Records] adds have [dummy_loc]. The field of one in the
   source can tell the record, so a pattern with one is no access and no update. *)
let record_access = function
  | Letin (None, PCons (Record (_, fields) as k, ps, _), record, Var (x, _), _)
    when List.mem x fields
      && List.for_all2 (fun f p -> match p with
          | One lc -> f <> x && lc = dummy_loc
          | PVar (y, _) -> f = x && y = x
          | _ -> false) fields ps -> Some (k, record, x)
  | _ -> None

let record_update = function
  | Letin (None, PCons (Record (_, fields) as k, ps, _), record, Cons (k', es, _), _)
    when k = k' ->
    let parts = List.combine fields (List.combine ps es) in
    let kept, replaced = List.partition (function
        | f, (PVar (x, _), Var (y, _)) -> x = y && x = kept_field f
        | _ -> false) parts in
    if List.for_all (function _, (One lc, _) -> lc = dummy_loc | _ -> false) replaced && replaced <> []
    then Some (k, record, List.map fst kept, List.map (fun (f, (_, e)) -> f, e) replaced)
    else None
  | _ -> None

(* Declaring Array's index sorts does not give it a new representation. *)
let check_constructor_result name parent loc =
  if CNames.mem parent init_types then
    raise (Report_toplevel
             (Printf.sprintf "Cannot declare constructor %s: %s is a built-in type"
                (cns_str name) (cns_str parent), Some loc))

type alien_subterm =
  | Num_term of NumDefs.term
  | Order_term of OrderDefs.term
  | Lattice_term of LatticeDefs.term

type typ =
  | TVar of var_name
  | TCons of cns_name * typ list
  | Fun of typ * typ
  | Alien of alien_subterm

let tdelta = TVar delta
let tdelta' = TVar delta'

let num x = Alien (Num_term x)

let rec return_type = function
  | Fun (_, r) -> return_type r
  | t -> t

let rec arg_types = function
  | Fun (a, r) -> a::arg_types r
  | t -> []

(** {3 Mapping and folding} *)

type typ_map = {
  map_tvar : var_name -> typ;
  map_tcons : string -> typ list -> typ;
  map_exty : int -> typ list -> typ;
  map_fun : typ -> typ -> typ;
  map_alien : alien_subterm -> typ
}

type 'a typ_fold = {
  fold_tvar : var_name -> 'a;
  fold_tcons : string -> 'a list -> 'a;
  fold_exty : int -> 'a list -> 'a;
  fold_fun : 'a -> 'a -> 'a;
  fold_alien : alien_subterm -> 'a
}

let typ_id_map = {
  map_tvar = (fun v -> TVar v);
  map_tcons = (fun n tys -> TCons (CNam n, tys));
  map_exty = (fun i tys -> TCons (Extype i, tys));
  map_fun = (fun t1 t2 -> Fun (t1, t2));
  map_alien = (fun a -> Alien a)
}

let typ_make_fold op base = {
  fold_tvar = (fun _ -> base);
  fold_tcons = (fun _ tys -> List.fold_left op base tys);
  fold_exty = (fun _ tys -> List.fold_left op base tys);
  fold_fun = (fun t1 t2 -> op t1 t2);
  fold_alien = (fun _ -> base)
}

let typ_map tmap t =
  (* Delay copying the prefix until a child changes. Wide tuples need
     the same stack bound as List.map, and callbacks may have effects. *)
  let[@tail_mod_cons] rec prefix n xs tail =
    match xs with
    | x::xs when n > 0 -> x :: prefix (n-1) xs tail
    | _ -> tail in
  let rec aux = function
    | TVar v as t ->
      (match tmap.map_tvar v with TVar w when w == v -> t | r -> r)
    | TCons (CNam n, tys) as t ->
      let args = map_args tys 0 tys in
      if args == tys && tmap.map_tcons == typ_id_map.map_tcons then t
      else tmap.map_tcons n args
    | TCons (Record _, _) -> assert false
    | TCons (Extype i, tys) as t ->
      let args = map_args tys 0 tys in
      if args == tys && tmap.map_exty == typ_id_map.map_exty then t
      else tmap.map_exty i args
    | Fun (a, b) as t ->
      let b' = aux b in
      let a' = aux a in
      if a' == a && b' == b && tmap.map_fun == typ_id_map.map_fun then t
      else tmap.map_fun a' b'
    | Alien a as t ->
      (match tmap.map_alien a with Alien b when b == a -> t | r -> r)
  and map_args original n = function
    | [] -> original
    | x::xs ->
      let y = aux x in
      if x == y then map_args original (n+1) xs
      else prefix n original (y :: List.map aux xs) in
  aux t

let typ_fold tfold t =
  let rec aux = function
    | TVar v -> tfold.fold_tvar v
    | TCons (CNam n, tys) -> tfold.fold_tcons n (List.map aux tys)
    | TCons (Extype i, tys) -> tfold.fold_exty i (List.map aux tys)
    | TCons (Record _, _) -> assert false
    | Fun (t1, t2) -> tfold.fold_fun (aux t1) (aux t2)
    | Alien a -> tfold.fold_alien a in
  aux t


let sb_typ_unary arg =
  typ_map {typ_id_map with map_tvar = fun v ->
    if v = delta then arg else TVar v}  

let sb_typ_binary arg1 arg2 =
  typ_map {typ_id_map with map_tvar = fun v ->
    if v = delta then arg1 else if v = delta' then arg2 else TVar v}  


(** {3 Zipper} *)
type typ_dir =
| TCons_dir of cns_name * typ list * typ list
| Fun_left of typ
| Fun_right of typ
type typ_loc = {typ_sub : typ; typ_ctx : typ_dir list}

let typ_up t =
  match t.typ_sub with
  | TVar v -> None
  | TCons (_, []) -> None
  | TCons (n, t1::ts) ->
    Some {typ_sub = t1; typ_ctx = TCons_dir (n, [], ts) :: t.typ_ctx}
  | Fun (t1, t2) ->
    Some {typ_sub = t1; typ_ctx = Fun_left t2 :: t.typ_ctx}
  | Alien _ -> None

let typ_down t =
  match t.typ_ctx with
  | [] -> None
  | TCons_dir (n, ts_l, ts_r)::ctx ->
    Some {typ_sub=TCons (n, ts_l@[t.typ_sub]@ts_r); typ_ctx=ctx}
  | Fun_left t2::ctx ->
    Some {typ_sub=Fun (t.typ_sub, t2); typ_ctx=ctx}
  | Fun_right t1::ctx ->
    Some {typ_sub=Fun (t1, t.typ_sub); typ_ctx=ctx}

let rec typ_next ?(same_level=false) t =
  match t.typ_ctx with
  | [] -> None
  | (TCons_dir (n, ts_l, []))::_ when not same_level ->
    bind_opt (typ_down t) (typ_next ~same_level)
  | (TCons_dir (n, ts_l, []))::_ (* when same_level *) -> None
  | (TCons_dir (n, ts_l, t_r::ts_r))::ctx ->
    Some {typ_sub=t_r; typ_ctx=TCons_dir (n, ts_l@[t.typ_sub], ts_r)::ctx}
  | Fun_left t2::ctx ->
    Some {typ_sub = t2; typ_ctx = Fun_right t.typ_sub::ctx}
  | Fun_right _ :: _ when not same_level ->
    bind_opt (typ_down t) (typ_next ~same_level)
  | Fun_right _ :: _ (* when same_level *) -> None

let rec typ_out t =
  if t.typ_ctx = [] then t.typ_sub
  else match typ_down t with Some t -> typ_out t | None -> assert false

(** {3 Substitutions} *)

let alien_term_size = function
  | Num_term t -> NumDefs.term_size t
  | Order_term t -> OrderDefs.term_size t
  | Lattice_term t -> LatticeDefs.term_size t

let typ_size = typ_fold
    {(typ_make_fold (fun i j -> i+j+1) 1)
     with fold_alien = alien_term_size}

let fvs_alien_term = function
  | Num_term t -> NumDefs.fvs_term t
  | Order_term t -> OrderDefs.fvs_term t
  | Lattice_term t -> LatticeDefs.fvs_term t

let has_var_alien_term v = function
  | Num_term t -> NumDefs.has_var_term v t
  | Order_term t -> OrderDefs.has_var_term v t
  | Lattice_term t -> LatticeDefs.has_var_term v t

let fvs_typ = typ_fold
    {(typ_make_fold VarSet.union VarSet.empty)
     with fold_tvar = (fun v -> VarSet.singleton v);
          fold_alien = fvs_alien_term}

let has_var_typ v =
  let rec occurs = function
    | TVar w -> v = w
    | TCons (_, args) -> List.exists occurs args
    | Fun (a, b) -> occurs a || occurs b
    | Alien t -> has_var_alien_term v t in
  occurs

type subst = (typ * loc) VarMap.t
type hvsubst = var_name VarMap.t

exception Contradiction of sort * string * (typ * typ) option * loc
let unreachable_arm_msg = "Unreachable match arm"
let recursive_package_msg =
  "Occurs check fail, the existential type inferred here contains itself"

(* Every [Alien (Num_term _)] has numeric sort ([Int_sort] or [Num_sort]) and
   [TVar v] has sort [var_sort v], so matching here decides numeric sort
   without invoking [NumDefs.term_sort] and its polynomial expansion limit.
   Wherever [typ_sort t] terminates, [num_term_of t <> None] agrees with
   [is_numeric_sort (typ_sort t)]. It agrees with [typ_is_numeric t]
   everywhere, since [typ_sort_class] reads the same two cases without
   expansion. *)
let num_term_of = function
  | Alien (Num_term t) -> Some t
  | TVar v when is_numeric_sort (var_sort v) -> Some (NumDefs.Lin (1, 1, v))
  | _ -> None

let num_unbox ~t2 lc t =
  match num_term_of t with
  | Some n -> n
  | None ->
    raise (Contradiction (Num_sort, "sort mismatch",
                          Some (t2, t), lc))

let order_unbox ~t2 lc = function
  | Alien (Order_term t) -> t
  | TVar v when var_sort v = Order_sort -> OrderDefs.OVar v
  | t ->
    raise (Contradiction (Order_sort, "sort mismatch",
                          Some (t2, t), lc))

let lattice_unbox ~t2 lc = function
  | Alien (Lattice_term t) -> t
  | TVar v when var_sort v = Lattice_sort -> LatticeDefs.LVar v
  | t ->
    raise (Contradiction (Lattice_sort, "sort mismatch",
                          Some (t2, t), lc))

let num_v_unbox v2 lc t =
  match num_term_of t with
  | Some n -> n
  | None ->
    raise (Contradiction (Num_sort, "sort mismatch",
                          Some (TVar v2, t), lc))

let order_v_unbox v2 lc = function
  | Alien (Order_term t) -> t
  | TVar v when var_sort v = Order_sort -> OrderDefs.OVar v
  | t ->
    raise (Contradiction (Order_sort, "sort mismatch",
                          Some (TVar v2, t), lc))

let lattice_v_unbox v2 lc = function
  | Alien (Lattice_term t) -> t
  | TVar v when var_sort v = Lattice_sort -> LatticeDefs.LVar v
  | t ->
    raise (Contradiction (Lattice_sort, "sort mismatch",
                          Some (TVar v2, t), lc))

let subst_alien_term ?scale_num sb = function
  | Num_term t ->
    Num_term (NumDefs.subst_term ?scale:scale_num num_v_unbox sb t)
  | Order_term t ->
    Order_term (OrderDefs.subst_term order_v_unbox sb t)
  | Lattice_term t ->
    Lattice_term (LatticeDefs.subst_term lattice_v_unbox sb t)

let subst_typ ?scale_num sb t =
  if VarMap.is_empty sb then t
  else typ_map
      {typ_id_map with
       map_tvar = (fun v -> try fst (VarMap.find v sb)
                    with Not_found -> TVar v);
       map_alien = fun t -> Alien (subst_alien_term ?scale_num sb t)} t

let hvsubst_alien_term sb = function
  | Num_term t -> Num_term (NumDefs.hvsubst_term sb t)
  | Order_term t -> Order_term (OrderDefs.hvsubst_term sb t)
  | Lattice_term t -> Lattice_term (LatticeDefs.hvsubst_term sb t)

let hvsubst_typ sb =
  typ_map {typ_id_map with
           map_tvar = (fun v ->
               TVar (try VarMap.find v sb with Not_found -> v));
           map_alien = fun t -> Alien (hvsubst_alien_term sb t)}

let subst_one v s t =
  let modif = ref false in
  let res = typ_map
    {typ_id_map with map_tvar =
        fun w -> if v = w then (modif:=true; s) else TVar w} t in
  !modif, res

let subst_sb ~sb =
  VarMap.map (fun (t, loc) -> subst_typ sb t, loc)

let hvsubst_sb sb =
  VarMap.map (fun (t, loc) -> hvsubst_typ sb t, loc)

let update_sb ~more_sb sb =
  add_to_varmap (varmap_to_assoc more_sb)
    (VarMap.map (fun (t, loc) -> subst_typ more_sb t, loc) sb)

let update_one_sb x sx sb =
  let more_sb = VarMap.singleton x sx in
  VarMap.add x sx
    (VarMap.map (fun (t, loc as st) ->
         if has_var_typ x t
         then subst_typ more_sb t, loc
         else st) sb)

let revert_renaming sb =
  varmap_of_assoc
    (List.map
       (function
         | v1, (TVar v2, lc) when subsort (var_sort v1) (var_sort v2) ->
           v2, (TVar v1, lc)
         | v1, (Alien (Num_term (NumDefs.Lin (j,k,v2))), lc)
           when j <> 0 && subsort (NumDefs.term_sort (NumDefs.Lin (k, j, v1))) (var_sort v2) ->
           v2, (Alien (Num_term (NumDefs.Lin (k,j,v1))), lc)
         | _ -> assert false)
       (varmap_to_assoc sb))

let c_subst_typ sb t =
  let rec aux t =
    try fst (List.assoc t sb)
    with Not_found ->
      match t with
      | TVar _ -> t
      | TCons (n, args) -> TCons (n, List.map aux args)
      | Fun (t1, t2) -> Fun (aux t1, aux t2)
      | Alien _ -> t in
  aux t

let map_in_subst f =
  VarMap.map (fun (t, lc) -> f t, lc)


(** {3 Formulas} *)
type alien_atom =
  | Num_atom of NumDefs.atom
  | Order_atom of OrderDefs.atom
  | Lattice_atom of LatticeDefs.atom

type atom =
  | Eqty of typ * typ * loc
  | CFalse of loc
  | PredVarU of int * typ * loc
  | PredVarB of int * typ * typ * loc
  | NotEx of typ * loc
  | RetType of typ * typ * loc
  | A of alien_atom

let a_num a = A (Num_atom a)

type numeric_guard_atom =
  | Guard_num of NumDefs.atom
  | Guard_false of loc

let numeric_guard_atom = function
  | A (Num_atom a) -> Some (Guard_num a)
  | Eqty (t1, t2, lc) ->
    (match num_term_of t1, num_term_of t2 with
     | Some n1, Some n2 -> Some (Guard_num (NumDefs.Eq (n1, n2, lc)))
     | _ -> None)
  | CFalse lc -> Some (Guard_false lc)
  | _ -> None

let fvs_alien_atom = function
  | Num_atom a -> NumDefs.fvs_atom a
  | Order_atom a -> OrderDefs.fvs_atom a
  | Lattice_atom a -> LatticeDefs.fvs_atom a

let fvs_atom = function
  | Eqty (t1, t2, _) ->
    VarSet.union (fvs_typ t1) (fvs_typ t2)
  | CFalse _ -> VarSet.empty
  | PredVarU (_, t, _) -> fvs_typ t
  | PredVarB (_, t1, t2, _) ->
    VarSet.union (fvs_typ t1) (fvs_typ t2)
  | NotEx (t, _) -> fvs_typ t
  | RetType (t1, t2, _) ->
    VarSet.union (fvs_typ t1) (fvs_typ t2)
  | A a -> fvs_alien_atom a

let prim_constr_var = function
  | Eqty (TVar v, _, _) -> Some v
  | RetType (TVar v, _, _) -> Some v
  | A (Num_atom a) -> NumDefs.prim_constr_var a
  | A (Order_atom a) -> OrderDefs.prim_constr_var a
  | A (Lattice_atom a) -> LatticeDefs.prim_constr_var a
  | _ -> None

let alien_atom_loc = function
  | Num_atom a -> NumDefs.atom_loc a
  | Order_atom a -> OrderDefs.atom_loc a
  | Lattice_atom a -> LatticeDefs.atom_loc a

let atom_loc = function
  | Eqty (_, _, loc) | CFalse loc
  | PredVarU (_, _, loc) | PredVarB (_, _, _, loc) | NotEx (_, loc)
  | RetType (_, _, loc)
    -> loc
  | A a -> alien_atom_loc a

let replace_loc_alien_atom loc = function
  | Num_atom a -> Num_atom (NumDefs.replace_loc_atom loc a)
  | Order_atom a -> Order_atom (OrderDefs.replace_loc_atom loc a)
  | Lattice_atom a -> Lattice_atom (LatticeDefs.replace_loc_atom loc a)

let replace_loc_atom loc = function
  | Eqty (t1, t2, _) -> Eqty (t1, t2, loc)
  | CFalse _ -> CFalse loc
  | PredVarU (n, t, _) -> PredVarU (n, t, loc)
  | PredVarB (n, t1, t2, _) -> PredVarB (n, t1, t2, loc)
  | NotEx (t, _) -> NotEx (t, loc)
  | RetType (t1, t2, _) -> RetType (t1, t2, loc)
  | A a -> A (replace_loc_alien_atom loc a)

let eq_alien_atom = function
  | Num_atom a1, Num_atom a2 -> NumDefs.eq_atom a1 a2
  | Order_atom a1, Order_atom a2 -> OrderDefs.eq_atom a1 a2
  | Lattice_atom a1, Lattice_atom a2 -> LatticeDefs.eq_atom a1 a2
  | _ -> false

let eq_atom a1 a2 =
  a1 == a2 ||
  match a1, a2 with
  | Eqty (t1, t2, _), Eqty (t3, t4, _)
    when t1=t3 && t2=t4 || t1=t4 && t2=t3 -> true
  | CFalse _, CFalse _ -> true
  | PredVarU (n1, t1, _), PredVarU (n2, t2, _)
    when n1=n2 && t1=t2 -> true
  | PredVarB (n1, t1, t2, _), PredVarB (n2, t3, t4, _)
    when n1=n2 && t1=t3 && t2=t4 -> true
  | A a1, A a2 -> eq_alien_atom (a1, a2)
  | _ -> false

(* TODO: optimize *)
let subformula phi1 phi2 =
  List.for_all (fun a1 -> List.exists (eq_atom a1) phi2) phi1

(* Atoms equal by [eq_atom] have equal keys. The converse fails for [NotEx]
   and [RetType], which [eq_atom] equates only when they are the same block. *)
let atom_key a =
  match replace_loc_atom dummy_loc a with
  | Eqty (t1, t2, lc) when compare t1 t2 > 0 -> Eqty (t2, t1, lc)
  | A (Num_atom a) -> A (Num_atom NumDefs.(match a with
      | Eq (t1, t2, lc) when compare t1 t2 > 0 -> Eq (t2, t1, lc)
      | Opti (t1, t2, lc) when compare t1 t2 > 0 -> Opti (t2, t1, lc)
      | Subopti (t1, t2, lc) when compare t1 t2 > 0 -> Subopti (t2, t1, lc)
      | a -> a))
  | A (Order_atom (OrderDefs.Eq (t1, t2, lc))) when compare t1 t2 > 0 ->
    A (Order_atom (OrderDefs.Eq (t2, t1, lc)))
  | A (Lattice_atom (LatticeDefs.Eq (t1, t2, lc))) when compare t1 t2 > 0 ->
    A (Lattice_atom (LatticeDefs.Eq (t2, t1, lc)))
  | a -> a

module AtomMap =
  Map.Make (struct type t = atom let compare = Stdlib.compare end)

(* A node stands for the set of atom numbers on the path to it. *)
type formula_trie = {
  mutable rows : int list;
  mutable children : (int * formula_trie) list;
}

let subformulas_among ?(on_visit=ignore) rows =
  let numbers = ref AtomMap.empty and next = ref 0 in
  let same_key key =
    on_visit ();
    Option.value ~default:[] (AtomMap.find_opt key !numbers) in
  let find a bucket =
    Option.map snd (List.find_opt (fun (b, _) -> on_visit (); eq_atom a b) bucket) in
  let number a =
    let key = atom_key a in
    let bucket = same_key key in
    match find a bucket with
    | Some n -> n
    | None ->
      let n = !next in
      incr next;
      numbers := AtomMap.add key ((a, n) :: bucket) !numbers;
      n in
  let root = {rows = []; children = []} in
  let rec insert row node = function
    | [] -> node.rows <- row :: node.rows
    | n :: path ->
      let child =
        match List.assoc_opt n node.children with
        | Some child -> child
        | None ->
          let child = {rows = []; children = []} in
          node.children <- (n, child) :: node.children;
          child in
      insert row child path in
  List.iteri (fun i (phi, _) ->
      insert i root (List.sort_uniq compare (List.map number phi))) rows;
  let results = List.map snd rows in
  (* The last query that has each atom, and the last one that finds each row,
     so that a query need not clear the marks of the earlier ones. *)
  let present = Array.make !next 0 and found = Array.make (List.length rows) 0 in
  let query = ref 0 in
  fun phi ->
    incr query;
    List.iter (fun a ->
        Option.iter (fun n -> present.(n) <- !query)
          (find a (same_key (atom_key a)))) phi;
    let rec mark node =
      List.iter (fun i -> found.(i) <- !query) node.rows;
      List.iter (fun (n, child) ->
          on_visit ();
          if present.(n) = !query then mark child) node.children in
    mark root;
    List.filteri (fun i _ -> found.(i) = !query) results

let formula_inter cnj1 cnj2 =
    List.filter (fun a -> List.exists (eq_atom a) cnj2) cnj1
let formula_diff cnj1 cnj2 =
    List.filter (fun a -> not (List.exists (eq_atom a) cnj2)) cnj1

let subst_alien_atom ?scale_num sb = function
  | Num_atom a -> Num_atom (NumDefs.subst_atom ?scale:scale_num num_v_unbox sb a)
  | Order_atom a -> Order_atom (OrderDefs.subst_atom order_v_unbox sb a)
  | Lattice_atom a -> Lattice_atom (LatticeDefs.subst_atom lattice_v_unbox sb a)

let subst_atom ?scale_num sb =
  let subst = subst_typ ?scale_num sb in
  function
  | Eqty (t1, t2, loc) -> Eqty (subst t1, subst t2, loc)
  | CFalse _ as a -> a
  | PredVarU (n, t, lc) -> PredVarU (n, subst t, lc)
  | PredVarB (n, t1, t2, lc) ->
    PredVarB (n, subst t1, subst t2, lc)
  | NotEx (t, lc) -> NotEx (subst t, lc)
  | RetType (t1, t2, lc) ->
    RetType (subst t1, subst t2, lc)
  | A a -> A (subst_alien_atom ?scale_num sb a)

let hvsubst_alien_atom sb = function
  | Num_atom a ->
    Num_atom (NumDefs.hvsubst_atom sb a)
  | Order_atom a ->
    Order_atom (OrderDefs.hvsubst_atom sb a)
  | Lattice_atom a ->
    Lattice_atom (LatticeDefs.hvsubst_atom sb a)

let hvsubst_atom sb = function
  | Eqty (t1, t2, loc) -> Eqty (hvsubst_typ sb t1, hvsubst_typ sb t2, loc)
  | CFalse _ as a -> a
  | PredVarU (n, t, lc) -> PredVarU (n, hvsubst_typ sb t, lc)
  | PredVarB (n, t1, t2, lc) ->
    PredVarB (n, hvsubst_typ sb t1, hvsubst_typ sb t2, lc)
  | NotEx (t, lc) -> NotEx (hvsubst_typ sb t, lc)
  | RetType (t1, t2, lc) ->
    RetType (hvsubst_typ sb t1, hvsubst_typ sb t2, lc)
  | A a -> A (hvsubst_alien_atom sb a)

let sb_atom_unary arg = function
  | Eqty (t1, t2, lc) ->
    Eqty (sb_typ_unary arg t1, sb_typ_unary arg t2, lc)
  | CFalse _ as a -> a
  | PredVarU (_, t, _) -> assert false
  | PredVarB (_, t1, t2, _) -> assert false
  | NotEx _ -> assert false
  | RetType (t1, t2, lc) -> assert false
  | A _ as a -> a

let sb_atom_binary arg1 arg2 = function
  | Eqty (t1, t2, lc) ->
    Eqty (sb_typ_binary arg1 arg2 t1, sb_typ_binary arg1 arg2 t2, lc)
  | CFalse _ as a -> a
  | PredVarU (_, t, _) -> assert false
  | PredVarB (_, t1, t2, _) -> assert false
  | NotEx _ -> assert false
  | RetType _ -> assert false
  | A _ as a -> a

let subst_fo_atom sb = function
  | Eqty (t1, t2, loc) -> Eqty (subst_typ sb t1, subst_typ sb t2, loc)
  | RetType (t1, t2, loc) -> RetType (subst_typ sb t1, subst_typ sb t2, loc)
  | CFalse _ as a -> a
  | (PredVarU _ | PredVarB _ | NotEx _) as a -> a
  | A a -> A (subst_alien_atom sb a)

let alien_atom_size = function
  | Num_atom a -> NumDefs.atom_size a
  | Order_atom a -> OrderDefs.atom_size a
  | Lattice_atom a -> LatticeDefs.atom_size a

let atom_size = function
  | Eqty (t1, t2, _) -> typ_size t1 + typ_size t2 + 1
  | RetType (t1, t2, _) -> typ_size t1 + typ_size t2 + 1
  | CFalse _ -> 1
  | PredVarU (_, t, _) -> typ_size t + 1
  | PredVarB (_, t1, t2, _) -> typ_size t1 + typ_size t2 + 1
  | NotEx (t, _) -> typ_size t + 1
  | A a -> alien_atom_size a

type formula = atom list

type sep_formula = {
  cnj_typ : subst;
  cnj_num : NumDefs.formula;
  cnj_ord : OrderDefs.formula;
  cnj_lat : LatticeDefs.formula;
  cnj_so : formula
}

type ('a, 'b, 'c, 'd, 'e) sep_sorts = {
  at_typ : 'a;
  at_num : 'b;
  at_ord : 'c;
  at_lat : 'd;
  at_so : 'e
}

let fvs_formula phi =
  List.fold_left VarSet.union VarSet.empty (List.map fvs_atom phi)

let fvs_typs phi =
  List.fold_left VarSet.union VarSet.empty (List.map fvs_typ phi)

let fvs_sb sb =
  VarMap.fold
    (fun v (t, _) acc -> VarSet.add v (VarSet.union (fvs_typ t) acc))
    sb VarSet.empty

let subst_formula ?scale_num sb phi =
  if VarMap.is_empty sb then phi else List.map (subst_atom ?scale_num sb) phi

let hvsubst_formula sb phi =
  List.map (hvsubst_atom sb) phi

let update_sep ?(typ_updated=false) ~more phi =
  (* [@] copies its left argument even when the right one is empty. A caller
     that keeps many extensions of a long premise needs them to share it. *)
  let append left right = if right = [] then left else left @ right in
  {cnj_typ =
     if typ_updated then more.cnj_typ
     else update_sb ~more_sb:more.cnj_typ phi.cnj_typ;
   cnj_num = append more.cnj_num phi.cnj_num;
   cnj_ord = append more.cnj_ord phi.cnj_ord;
   cnj_lat = append more.cnj_lat phi.cnj_lat;
   cnj_so = append more.cnj_so phi.cnj_so}

let typ_sort = function
  | TCons _ | Fun _ -> Type_sort
  | TVar (VNam (s, _) | VId (s, _)) -> s
  | Alien (Num_term t) -> NumDefs.term_sort t
  | Alien (Order_term _) -> Order_sort
  | Alien (Lattice_term _) -> Lattice_sort

let typ_sort_class = function
  | TCons _ | Fun _ -> Type_sort
  | TVar v -> (match var_sort v with Int_sort -> Num_sort | s -> s)
  | Alien (Num_term _) -> Num_sort
  | Alien (Order_term _) -> Order_sort
  | Alien (Lattice_term _) -> Lattice_sort

let typ_is_type t = typ_sort_class t = Type_sort
let typ_is_numeric t = typ_sort_class t = Num_sort
let typ_is_order t = typ_sort_class t = Order_sort
let typ_is_lattice t = typ_sort_class t = Lattice_sort

let typ_fits_sort t = function
  | Int_sort -> typ_sort t = Int_sort
  | expected -> typ_sort_class t = expected

let sep_formulas cnj =
  let cnj_typ, cnj_num, cnj_ord, cnj_lat, cnj_so = List.fold_left
    (fun (cnj_typ, cnj_num, cnj_ord, cnj_lat, cnj_so) ->
      function
      | Eqty (TVar v, t, lc) when var_sort v = Type_sort ->
        VarMap.add v (t,lc) cnj_typ, cnj_num, cnj_ord, cnj_lat, cnj_so
      | Eqty (((Fun _ | TCons _ | Alien _) as t), TVar v, lc)
        when var_sort v = Type_sort ->
        VarMap.add v (t,lc) cnj_typ, cnj_num, cnj_ord, cnj_lat, cnj_so
      | Eqty (t1, t2, lc) when typ_is_numeric t1 ->
        cnj_typ,
        NumDefs.Eq (num_unbox ~t2 lc t1, num_unbox ~t2:t1 lc t2, lc)
        ::cnj_num, cnj_ord, cnj_lat, cnj_so
      | Eqty (t1, t2, lc) when typ_is_order t1 ->
        cnj_typ, cnj_num,
        OrderDefs.Eq (order_unbox ~t2 lc t1, order_unbox ~t2:t1 lc t2, lc)
        ::cnj_ord, cnj_lat, cnj_so
      | Eqty (t1, t2, lc) when typ_is_lattice t1 ->
        cnj_typ, cnj_num, cnj_ord,
        LatticeDefs.Eq (lattice_unbox ~t2 lc t1, lattice_unbox ~t2:t1 lc t2, lc)
        ::cnj_lat, cnj_so
      | Eqty _ -> assert false
      | A (Num_atom a) -> cnj_typ, a::cnj_num, cnj_ord, cnj_lat, cnj_so
      | A (Order_atom a) -> cnj_typ, cnj_num, a::cnj_ord, cnj_lat, cnj_so
      | A (Lattice_atom a) -> cnj_typ, cnj_num, cnj_ord, a::cnj_lat, cnj_so
      | (PredVarU _ | PredVarB _ | NotEx _ | CFalse _ | RetType _) as a ->
        cnj_typ, cnj_num, cnj_ord, cnj_lat, a::cnj_so)
    (VarMap.empty, [], [], [], []) cnj in
  {cnj_typ; cnj_num; cnj_ord; cnj_lat; cnj_so}

let sep_unsolved cnj =
  let new_notex = ref false in
  let at_typ, at_num, at_ord, at_lat, at_so = List.fold_left
    (fun (cnj_typ, cnj_num, cnj_ord, cnj_lat, cnj_so) ->
      function
      | Eqty (t1, t2, loc) when typ_is_type t1 ->
        (t1, t2, loc, -1)::cnj_typ, cnj_num, cnj_ord, cnj_lat, cnj_so
      | Eqty (t1, t2, lc) when typ_is_numeric t1 ->
        cnj_typ,
        NumDefs.Eq (num_unbox ~t2 lc t1, num_unbox ~t2:t1 lc t2, lc)
        ::cnj_num, cnj_ord, cnj_lat, cnj_so
      | Eqty (t1, t2, lc) when typ_is_order t1 ->
        cnj_typ, cnj_num,
        OrderDefs.Eq (order_unbox ~t2 lc t1, order_unbox ~t2:t1 lc t2, lc)
        ::cnj_ord, cnj_lat, cnj_so
      | Eqty (t1, t2, lc) when typ_is_lattice t1 ->
        cnj_typ, cnj_num, cnj_ord,
        LatticeDefs.Eq (lattice_unbox ~t2 lc t1, lattice_unbox ~t2:t1 lc t2, lc)
        ::cnj_lat, cnj_so
      | Eqty _ -> assert false
      | A (Num_atom a) -> cnj_typ, a::cnj_num, cnj_ord, cnj_lat, cnj_so
      | A (Order_atom a) -> cnj_typ, cnj_num, a::cnj_ord, cnj_lat, cnj_so
      | A (Lattice_atom a) -> cnj_typ, cnj_num, cnj_ord, a::cnj_lat, cnj_so
      | NotEx _ as a ->
        new_notex := true; cnj_typ, cnj_num, cnj_ord, cnj_lat, a::cnj_so
      | (PredVarU _ | PredVarB _ | CFalse _ | RetType _) as a ->
        cnj_typ, cnj_num, cnj_ord, cnj_lat, a::cnj_so)
    ([], [], [], [], []) cnj in
  !new_notex, {at_typ; at_num; at_ord; at_lat; at_so}

let assoc_to_formula sb =
  List.fold_left (fun acc (v, (t,loc)) -> Eqty (TVar v, t, loc)::acc) [] sb
let to_formula sb =
  VarMap.fold (fun v (t,loc) acc -> Eqty (TVar v, t, loc)::acc) sb []

let unsep_formulas {cnj_typ; cnj_so; cnj_num; cnj_ord; cnj_lat} =
  cnj_so @ to_formula cnj_typ
  @ List.map (fun a -> A (Num_atom a)) cnj_num
  @ List.map (fun a -> A (Order_atom a)) cnj_ord
  @ List.map (fun a -> A (Lattice_atom a)) cnj_lat

let replace_loc loc phi =
  List.map (replace_loc_atom loc) phi

let formula_loc phi =
  List.fold_left loc_union dummy_loc
    (List.map atom_loc phi)

let subst_fo_formula sb phi =
  if VarMap.is_empty sb then phi else List.map (subst_fo_atom sb) phi

let sb_phi_unary arg = List.map (sb_atom_unary arg)

let sb_phi_binary arg1 arg2 = List.map (sb_atom_binary arg1 arg2)

type typ_scheme = var_name list * formula * typ

type written_scheme = {
  scheme : typ_scheme;
  flexible : bool;
}

(** Whether a scheme or constructor in an annotated program came from the
    source or was produced by inference. *)
type provenance =
  | Written
  | Inferred

type local_scheme_ref =
  | Local_chi of int * provenance
  | Local_rigid of typ_scheme

type iexpr = (local_scheme_ref, (var_name * var_name)) expr

type uexpr = (written_scheme option, unit) expr

let map_subexprs f e =
  let clause (p, guards, body) =
    p, List.map (map_guard f) guards, f body in
  match e with
  | Var _ | String _ | AssertFalse _ | Hole _ -> e
  | Arith (op, lc) -> Arith (map_arith f op, lc)
  | Cons (k, args, lc) -> Cons (k, List.map f args, lc)
  | App (a, b, lc) -> App (f a, f b, lc)
  | Lam (ann, cls, lc) -> Lam (ann, List.map clause cls, lc)
  | ExLam (k, cls, lc) -> ExLam (k, List.map clause cls, lc)
  | Letrec (docu, w, x, a, b, lc) -> Letrec (docu, w, x, f a, f b, lc)
  | Letin (docu, p, a, b, lc) -> Letin (docu, p, f a, f b, lc)
  | RuntimeFailure (a, lc) -> RuntimeFailure (f a, lc)
  | AssertLeq (a, b, c, lc) -> AssertLeq (f a, f b, f c, lc)
  | AssertEqty (a, b, c, lc) -> AssertEqty (f a, f b, f c, lc)

let rec map_written_schemes f bound (e : uexpr) : uexpr =
  let aux = map_written_schemes f bound in
  match e with
  | Letrec (docu, Some w, x, a, b, lc) ->
    let (vs, _, _) as scheme = f bound x lc w.scheme in
    let inner = map_written_schemes f (add_vars vs bound) in
    Letrec (docu, Some { w with scheme }, x, inner a, aux b, lc)
  | e -> map_subexprs aux e

type answer = var_name list * formula
(** The argument and the return type of a [Lam]. Spare types are for an OCaml
    export that does not compile without them. [recovered] has the two types
    where simplification left one unknown and the constraint tells more. *)
type lam_types =
  { lam_arg : typ; lam_ret : typ; spare : bool; recovered : (typ * typ) option }

(** The annotation, besides providing the type scheme, tells whether
    nested type schemes have free variables in scope of the
    scheme, and whether the scheme was written. *)
type texpr = (typ_scheme * bool * provenance, lam_types option) expr

let extype_id = ref 0
let predvar_id = ref 0

type sig_val_kind =
  | Sig_external
  | Sig_external_val
  | Sig_val

type datatype_invariant = var_name list * formula

type struct_item =
| OrderDecl of string option * string list list * loc
| LatticeDecl of string option * string list list * loc
| TypConstr of string option * cns_name * sort list * datatype_invariant option * loc
| PrimTyp of string option * cns_name * sort list * string * loc
| ValConstr of
    string option * cns_name * var_name list * formula * typ list
    * cns_name * var_name list * loc
| PrimVal of
    string option * string * typ_scheme * (string, string) choice * loc
| LetRecVal of
    string option * string * uexpr * written_scheme option * uexpr list * loc
| LetVal of
    string option * pat * uexpr * written_scheme option * loc

let struct_item_holes ?filter = function
  | LetRecVal (_, _, e, _, tests, _) ->
    List.concat_map (expr_holes ?filter) (e :: tests)
  | LetVal (_, _, e, _, _) -> expr_holes ?filter e
  | OrderDecl _ | LatticeDecl _ | TypConstr _ | PrimTyp _ | ValConstr _
  | PrimVal _ -> []

let check_unattached_field_splits items =
  let first_name = ref None in
  let filter = function
    | Field_split (name, _, arm_loc, _) when arm_loc = dummy_loc ->
      if !first_name = None then first_name := Some name;
      true
    | _ -> false in
  List.iter (fun item ->
      match struct_item_holes ~filter item with
      | [] -> ()
      | q_loc :: _ ->
        let name = Option.value ~default:"" !first_name in
        raise (Report_toplevel
                 ("field split ?[" ^ name
                  ^ "] must be the entire body of a match, ematch, function, or efunction arm",
                  Some q_loc)))
    items

(** {2 Witnesses}

    A witness is the search's choice for a variable that the plain typing
    rules leave existential. The checker builds its definition and checks
    the obligation with it, so a wrong witness fails like any other
    conclusion. *)

(** What a placeholder variable of a witness stands for. *)
type wref =
  | WScheme of var_name
  (** A variable of the scheme instantiated at the use. *)
  | WScope of var_name
  (** A variable of an enclosing definition's scheme, by its name in the
      annotated program. In a witness for the type of a toplevel pattern's
      variable, a variable of the scheme published for it. *)
  | WOpened of pat * string * int list
  (** The variable at the path in the type of a program variable bound by
      the pattern (compared physically) of a package's opening or of an
      enclosing match arm. *)

(** The definition of a hidden variable of an instantiated scheme. *)
type wdef =
  | WEq of typ
  (** The variable equals the term. *)
  | WAbs of NumDefs.term
  (** The variable equals the absolute value of the term. *)

type witness = { wvar : var_name; wdef : wdef }

(** The placeholders of a group of witness terms. *)
type wrefs = (var_name * wref) list

(** The package type at an opening. A conditional chooses its sole numeric
    parameter with a strict guard on indices available before the opening. *)
type package_witness =
  | WParams of typ list
  | WIfLt of NumDefs.term * NumDefs.term * NumDefs.term * NumDefs.term

(** A published binding can use the same package at several arguments.
    Each replacement pairs the instance with its simplified existential body. *)
type package_views = (string * (typ * typ_scheme) list) list

(** The choices of the search in one toplevel definition: which package
    each [let ... in] opens, the parameters of an opened package, the copy
    of each variable of the constructor that a pattern (compared physically) or
    an opening introduces, the witnesses at uses of variables or constructors
    keyed by name and location, and the witnesses for order or lattice variables
    that a definition leaves open, keyed by bound name and definition location:
    the free variables of a local [let rec]'s scheme, and the instance of a
    toplevel pattern's scheme that gives one of its variables its type. *)
type choices = {
  views : package_views;
  opened : (pat * int option) list;
  packages : (pat * (package_witness * wrefs)) list;
  copies : (pat * cns_name * (var_name * var_name) list) list;
  uses : ((string * loc) * (witness list * wrefs)) list;
  definitions : ((string * loc) * (witness list * wrefs)) list;
}

let no_choices = { views = []; opened = []; packages = []; copies = []; uses = []; definitions = [] }

let var_of_typ = function
  | TVar v
  | Alien (Num_term (NumDefs.Lin (1, 1, v)))
  | Alien (Order_term (OrderDefs.OVar v))
  | Alien (Lattice_term (LatticeDefs.LVar v)) -> Some v
  | _ -> None

let rec var_at_path t path =
  match t, path with
  | _, [] -> var_of_typ t
  | TCons (_, args), i :: rest when i >= 0 && i < List.length args ->
    var_at_path (List.nth args i) rest
  | Fun (a, _), 0 :: rest -> var_at_path a rest
  | Fun (_, r), 1 :: rest -> var_at_path r rest
  | Alien (Lattice_term (LatticeDefs.(Join (a, _) | Meet (a, _)))), 0 :: rest ->
    var_at_path (Alien (Lattice_term a)) rest
  | Alien (Lattice_term (LatticeDefs.(Join (_, b) | Meet (_, b)))), 1 :: rest ->
    var_at_path (Alien (Lattice_term b)) rest
  | _ -> None

let letrec_scope ~in_scope (vs, phi, ty) =
  let vs_set = vars_of_list vs in
  let free = VarSet.diff (VarSet.union (fvs_formula phi) (fvs_typ ty)) vs_set in
  let outer = VarSet.filter (fun v -> not (in_scope v)) free in
  outer, vs_set

type letrec_binding = {
  lr_witnesses : var_name list;
  lr_witness_sb : hvsubst;
  lr_ren_e2 : hvsubst;
  lr_ren_def : hvsubst;
  lr_sch : typ_scheme;
  lr_ws : var_name list;
  lr_phi_def : formula;
  lr_ty_def : typ;
}

let letrec_bind ~renaming ren ((vs, phi, ty) as sch) =
  let outer, vs_set = letrec_scope ~in_scope:(fun v -> VarMap.mem v ren) sch in
  let lr_witnesses, lr_witness_sb = renaming (VarSet.elements outer) in
  let lr_ren_e2 = VarMap.union (fun _ v _ -> Some v) lr_witness_sb ren in
  let ren_free = VarMap.filter (fun v _ -> not (VarSet.mem v vs_set)) lr_ren_e2 in
  let lr_sch = vs, hvsubst_formula ren_free phi, hvsubst_typ ren_free ty in
  let lr_ws, own = renaming vs in
  let lr_ren_def = VarMap.union (fun _ v _ -> Some v) own lr_ren_e2 in
  let lr_phi_def = hvsubst_formula lr_ren_def phi in
  let lr_ty_def = hvsubst_typ lr_ren_def ty in
  { lr_witnesses; lr_witness_sb; lr_ren_e2; lr_ren_def; lr_sch; lr_ws; lr_phi_def; lr_ty_def }

type annot_item =
| IOrderDecl of string option * string list list * loc
| ILatticeDecl of string option * string list list * loc
| ITypConstr of string option * cns_name * sort list * datatype_invariant option * loc
| IPrimTyp of string option * cns_name * sort list * string * loc
| IValConstr of
    string option * cns_name * var_name list * formula * typ list
    * cns_name * typ list * provenance * loc
| IPrimVal of
    string option * string * typ_scheme * (string, string) choice * loc
| ILetRecVal of
    string option * string * texpr * typ_scheme *
      texpr list * choices * provenance * loc
| ILetVal of
    string option * pat * texpr * typ_scheme * (string * typ_scheme) list *
      choices * provenance * loc

let annot_item_holes = function
  | ILetRecVal (_, _, e, _, tests, _, _, _) ->
    List.concat_map (fun e -> expr_holes e) (e :: tests)
  | ILetVal (_, _, e, _, _, _, _, _) -> expr_holes e
  | IOrderDecl _ | ILatticeDecl _ | ITypConstr _ | IPrimTyp _ | IValConstr _
  | IPrimVal _ -> []

let nonidentity_bound_schemes p sch schs =
  match p with
  | PVar (y, _) -> List.filter (fun (x, s) -> x <> y || s <> sch) schs
  | _ -> schs

let rec enc_funtype res = function
  | [] -> res
  | arg::args -> Fun (arg, enc_funtype res args)

exception NoAnswer of sort * string * (typ * typ) option * loc
exception Suspect of formula * loc

let convert = function
  | NoAnswer (sort, msg, tys, lc) ->
    Contradiction (sort, msg, tys, lc)
  | Contradiction (sort, msg, tys, lc) ->
    NoAnswer (sort, msg, tys, lc)
  | e -> e

let alien_atom_sort = function
  | Num_atom _ -> Num_sort
  | Order_atom _ -> Order_sort
  | Lattice_atom _ -> Lattice_sort

let atom_sort = function
  | Eqty (t1, t2, lc) ->
    let s1 = typ_sort_class t1 and s2 = typ_sort_class t2 in
    if s1 = s2 then s1
    else raise
        (Contradiction (s1, "Sort mismatch", Some (t1, t2), lc))
  | RetType _ -> Type_sort
  | CFalse _ -> Type_sort
  | PredVarU _ -> Type_sort
  | PredVarB _ -> Type_sort
  | NotEx _ -> Type_sort
  | A a -> alien_atom_sort a

let closed_vars vs phi tys =
  VarSet.elements
    (add_vars vs (VarSet.union (fvs_formula phi) (fvs_typs tys)))

let listed_first vs phi tys =
  let listed = vars_of_list vs in
  vs @ List.filter (fun v -> not (VarSet.mem v listed)) (closed_vars vs phi tys)

(* A toplevel written scheme binds every variable it names, listed after ∀ or
   not. The unlisted ones follow the listed ones, in the order of their names. *)
let closed_scheme (vs, phi, ty) = listed_first vs phi [ty], phi, ty

(* So does a constructor's declaration. [freshen_cns_scheme] renames only the
   bound variables, so an unbound one would be shared by all uses. *)
let closed_cns_scheme (vs, phi, args, c_n, c_args) =
  listed_first vs phi (args @ List.map (fun v -> TVar v) c_args),
  phi, args, c_n, c_args

(** {2 Global tables} *)

type sigma =
  (cns_name, var_name list * formula * typ list * cns_name * var_name list)
    Hashtbl.t

let sigma : sigma = Hashtbl.create 128
let ex_type_chi = Hashtbl.create 128
let all_ex_types = ref []

(** {2 Printing} *)

open Format

let catches_all = function
  | (PVar _ | One _), [], _ -> true
  | _ -> false

(* Patterns that the parser made from one source pattern, as that pattern was
   written: a node that they share, with the alternatives of each of its parts,
   or a choice. *)
type pat_view =
  | Node of pat * pat list list
  | Choice of pat list list

let pat_parts = function
  | Zero _ | One _ | PVar _ -> []
  | PAnd (p1, p2, _) -> [p1; p2]
  | PCons (_, args, _) -> args

let same_node p q =
  written_loc (pat_loc p) = written_loc (pat_loc q)
  && match p, q with
  | Zero _, Zero _ | One _, One _ | PAnd _, PAnd _ -> true
  | PVar (x, _), PVar (y, _) -> x = y
  | PCons (k, ps, _), PCons (l, qs, _) -> k = l && List.compare_lengths ps qs = 0
  | _ -> false

let rec same_written p q =
  same_node p q && List.for_all2 same_written (pat_parts p) (pat_parts q)

(* The alternatives of each part, if the rows are all their combinations in the
   parser's order. An alternative that the export has dropped leaves a gap, and
   a constructor takes its arguments from alternatives that are tuples. *)
let combined_parts rows =
  let rec columns = function
    | [] :: _ | [] -> []
    | rows -> List.map List.hd rows :: columns (List.map List.tl rows) in
  let distinct column =
    List.rev (List.fold_left (fun seen p ->
        if List.exists (same_written p) seen then seen else p :: seen) [] column) in
  let parts = List.map distinct (columns rows) in
  let size = List.fold_left (fun n part -> n * List.length part) 1 parts in
  if size <> List.length rows then None else
    let all = List.fold_right (fun part rows ->
        List.concat_map (fun p -> List.map (fun row -> p :: row) rows) part)
        parts [[]] in
    if List.for_all2 (List.for_all2 same_written) all rows then Some parts else None

let view_pats = function
  | [] -> assert false
  | [p] -> Node (p, List.map (fun q -> [q]) (pat_parts p))
  | p :: rest as pats when List.for_all (same_node p) rest ->
    (match combined_parts (List.map pat_parts pats) with
     | Some parts -> Node (p, parts)
     | None -> Choice (List.map (fun p -> [p]) pats))
  | pats ->
    Choice (List.fold_right (fun p groups -> match groups with
        | (q :: _ as group) :: groups when same_node p q -> (p :: group) :: groups
        | _ -> [p] :: groups) pats [])

(* Each printer takes the alternatives that one source pattern stands for.
   [export_pat_vars] gives the type variables that a constructor pattern binds
   for OCaml, with the type of the arguments that says what they stand for. *)
let pattern_printers ?(export_var=Fun.id) ?(export_pat_type = fun _ -> None)
    ?(export_pat_vars = fun _ -> None) ?(export_record = fun _ -> true) name =
  let rec pr_pat ppf pats = match view_pats pats with
    | Choice alternatives ->
      fprintf ppf "@[<0>%a@]" (pr_sep_list " |" pr_more_pat) alternatives
    | Node (Zero _, _) -> fprintf ppf "%s" "!"
    | Node (One _, _) -> fprintf ppf "%s" "_"
    | Node (PVar (x, _), _) -> fprintf ppf "%s" (export_var x)
    | Node (PAnd _, parts) ->
      fprintf ppf "@[<2>%a@]" (pr_sep_list " as" pr_more_pat) parts
    | Node (PCons (CNam "Tuple", _ :: _, _), pats) ->
      fprintf ppf "@[<2>(%a)@]"
        (pr_sep_list "," ~pr_hd:pr_more_pat pr_more_pat) pats
    | Node (PCons (x, _, _) as p, pats) ->
      let pr_args = pr_sep_list "," ~pr_hd:pr_more_pat pr_more_pat in
      let pr_bare ppf = match x with
        | Record (_, fields) when export_record x ->
          pr_fields ppf (List.combine fields pats)
        | _ ->
        match export_pat_vars p, pats with
        | _, [] when x = tuple -> fprintf ppf "@[<2>()@]"
        | _, [] -> fprintf ppf "%s" (name x)
        | Some (pr_vars, pr_ty), _ ->
          let pr_args ppf = match pats with
            | [pat] -> pr_more_pat ppf pat
            | pats -> fprintf ppf "(%a)" pr_args pats in
          fprintf ppf "@[<2>%s@ (type %t)@ @[<2>(%t :@ %t)@]@]" (name x)
            pr_vars pr_args pr_ty
        | None, [pat] -> fprintf ppf "@[<2>%s@ %a@]" (name x) pr_one_pat pat
        | None, pats -> fprintf ppf "@[<2>%s@ (%a)@]" (name x) pr_args pats in
      (match export_pat_type p with
       | Some pr_ty -> fprintf ppf "@[<2>(%t :@ %t)@]" pr_bare pr_ty
       | None -> pr_bare ppf)

  (* A wildcard of the source stays, since its field can tell the record. *)
  and pr_fields ppf fields =
    let shown, left_out = match List.partition (function
        | _, [One lc] -> lc <> dummy_loc
        | _ -> true) fields with
    | [], first :: rest -> [first], rest
    | parts -> parts in
    fprintf ppf "@[<2>{%a%s}@]"
      (pr_sep_list ";" (fun ppf -> function
           | f, [PVar (x, _)] when x = f -> fprintf ppf "%s" (export_var f)
           | f, pats -> fprintf ppf "@[<2>%s@ =@ %a@]" (export_var f) pr_more_pat pats)) shown
      (if left_out = [] then "" else "; _")

  and pr_more_pat ppf pats = match view_pats pats with
    | Choice _ | Node (PAnd _, _) ->
        fprintf ppf "(%a)" (pr_pat) pats
    | Node _ -> pr_pat ppf pats

  and pr_one_pat ppf pats = match view_pats pats with
    | Node ((Zero _ | One _ | PVar _ | PCons (CNam "Tuple", _, _) | PCons (_, [], _)), _) ->
      pr_pat ppf pats
    | Node (PCons _ as p, _) when export_pat_type p <> None -> pr_pat ppf pats
    | Node (PCons (Record _ as k, _, _), _) when export_record k -> pr_pat ppf pats
    | Choice _ | Node _ -> fprintf ppf "(%a)" pr_pat pats in
  pr_pat, pr_more_pat, pr_one_pat

let pr_pat, pr_more_pat, pr_one_pat =
  let pr_pat, pr_more_pat, pr_one_pat = pattern_printers cns_str in
  let one pr ppf p = pr ppf [p] in
  one pr_pat, one pr_more_pat, one pr_one_pat

let export_cns name bools = function
  | CNam "True" -> (try List.assoc true bools with Not_found -> "True")
  | CNam "False" -> (try List.assoc false bools with Not_found -> "False")
  | k -> name k

let pr_export_pat ?(export_cons_name=cns_str) ?export_var ?export_pat_type ?export_record bools =
  let print, _, _ =
    pattern_printers ?export_var ?export_pat_type ?export_record (export_cns export_cons_name bools) in
  fun ppf p -> print ppf [p]

let is_field_split_hole = function
  | Hole (Field_split _, _) -> true
  | _ -> false

let collect_lambdas e =
  let rec aux pats = function
    | Lam (_, [One _, [], Hole (Cases _, _)], _) as expr -> List.rev pats, expr
    | Lam (_, [_, [], body], _) as expr when is_field_split_hole body -> List.rev pats, expr
    | Lam (_, [pat, [], exp], _) -> aux (pat::pats) exp
    | expr -> List.rev pats, expr in
  aux [] e

let collect_apps e =
  let rec aux args = function
    | App ((Lam (_, [One _, [], Hole (Cases whole, _)], _)
           | ExLam (_, [One _, [], Hole (Cases whole, _)], _)), _, loc) as expr
      when whole = loc -> expr :: args
    | App (App (Var (f, _), _, _), _, _) as expr when f = sequence_operator -> expr :: args
    (* As a function of two clauses, an [if] would evaluate its comparison twice. *)
    | expr when guarded_conditional expr <> None -> expr :: args
    | App (f, arg, _) -> aux (arg::args) f
    | expr -> expr::args in
  aux [] e

type ('a, 'b) pr_expr_annot =
  | LetRecNode of 'a
  | LamNode of 'b
  | FunNode of 'b
  | MatchVal of 'b
  | MatchRes of 'b
  | LamOpen of 'b
  | FunOpen of 'b
  | MatchValOpen of 'b
  | MatchResOpen of 'b
  | LetInOpen of 'b
  | LetInNode of 'b

let from_or_pattern lam_loc cl =
  own_alternative ~within:lam_loc (clause_loc cl) <> None

let pr_expr ?export_num ?export_if ?export_bool ?(export_cons_name=cns_str)
    ?(export_var=Fun.id) ?export_progseq
    ?export_runtime_failure ?(branch_result_type=(fun _ -> false))
    ?(export_refutation=(fun _ -> None))
    ?(export_cons_type=(fun _ -> None))
    ?(export_pat_type=(fun _ -> None)) ?export_pat_vars
    ?(export_record=(fun _ -> true)) ?(export_record_type=(fun _ -> None))
    ?(joins_alternatives=(fun _ _ -> false)) pr_ann ppf exp =
  let int_argument ppf i =
    if i < 0 then fprintf ppf "(%d)" i else fprintf ppf "%d" i in
  let cns_name_of = match export_bool with
    | Some bools -> export_cns export_cons_name bools
    | None -> export_cons_name in
  let pr_pats, pr_more_pats, pr_one_pats =
    pattern_printers ~export_var ~export_pat_type ?export_pat_vars ~export_record cns_name_of in
  let pr_pat ppf p = pr_pats ppf [p] and pr_more_pat ppf p = pr_more_pats ppf [p]
  and pr_one_pat ppf p = pr_one_pats ppf [p] in
  let bools_active = match export_bool with
    | None -> true
    | Some bools -> List.mem_assoc true bools && List.mem_assoc false bools in
  let as_record = function
    | Some (k, _, _) as access when export_record k -> access
    | _ -> None in
  let access e = as_record (record_access e) in
  (* OCaml warns about an update that keeps no field. *)
  let update e = match record_update e with
    | Some (k, record, kept, fields) when kept <> [] || export_if = None ->
      as_record (Some (k, record, fields))
    | _ -> None in
  let rec aux ppf = function
    | Var (s, _) -> fprintf ppf "%s" (export_var s)
    | String (s, _) -> fprintf ppf "\"%s\"" s
    | Arith (Num i, _) ->
      (match export_num with
       | None -> fprintf ppf "%d" i
       | Some (fname, _, _, _, _) -> fprintf ppf "(%s %a)" fname int_argument i)
    | Arith (NumAdd (a, b), _) ->
      (match export_num with
       | None -> fprintf ppf "@[<2>%a@ +@ %a@]" summand a summand b
       | Some (_, lbr, op, _, rbr) ->
         fprintf ppf "@[<2>%s%a@ %s@ %a%s@]" lbr aux a op aux b rbr)
    | Arith (NumCoef (x, a), _) ->
      (match export_num with
       | None -> fprintf ppf "@[<2>%d@ *@ %a@]" x factor a
       | Some (fname, lbr, _, op, rbr) ->
         fprintf ppf "@[<2>%s%s %a@ %s@ %a%s@]" lbr fname int_argument x op factor a rbr)
    | Cons (CNam "Tuple", (_ :: _ as exps), _) ->
      fprintf ppf "@[<2>(%a)@]"
        (pr_sep_list "," before_separator) exps
    (* In an export, [OCaml.separate_sequences] has told the two apart. *)
    | App (App (Var (f, _), e1, _), e2, _)
      when f = (if export_progseq = None then builtin_progseq else sequence_operator) ->
      let kwd_beg, kwd_mid, kwd_end =
        try unsome export_progseq
        with Not_found -> "(", ";", ")" in
      fprintf ppf "@[<0>(%s%a@ %s@ %a%s)@]"
        kwd_beg before_separator e1 kwd_mid aux e2 kwd_end
    (* Keep these single-argument lambda forms in sync with
       [OCaml.owner_annots]. For [if], [let] and [match], OCaml types
       the argument before the clause bodies. *)
    | App (Lam (_, [(PCons (CNam "True", [], _), [], e1 as cl);
                    PCons (CNam "False", [], _), [], e2], lam_loc),
           cond, _) when export_if <> None && bools_active
                          && not (from_or_pattern lam_loc cl) ->
      let kwd_if, kwd_then, kwd_else =
        try unsome export_if
        with Not_found -> "if", "then", "else" in
      fprintf ppf "@[<0>(%s@ %a@ %s@ %a@ %s@ %a)@]" kwd_if aux cond
        kwd_then aux e1 kwd_else aux e2
    | App (Lam (_, [(PCons (CNam "False", [], _), [], e1 as cl);
                    PCons (CNam "True", [], _), [], e2], lam_loc),
           cond, _) when export_if <> None && bools_active
                          && not (from_or_pattern lam_loc cl) ->
      let kwd_if, kwd_then, kwd_else =
        try unsome export_if
        with Not_found -> "if", "then", "else" in
      fprintf ppf "@[<0>(%s@ %a@ %s@ %a@ %s@ %a)@]" kwd_if aux cond
        kwd_then aux e2 kwd_else aux e1
    | App (Lam (_, [One _, [Guard_bool (Hole (Guard Guard_if, _))], e1;
                    One _, [], e2], _),
           Cons (CNam "Tuple", [], _), _) ->
      fprintf ppf "@[<0>(if@ ?@ then@ %a@ else@ %a)@]" aux e1 aux e2
    | App (Lam (_, [One _, [Guard_bool (Hole (Guard Guard_eif, _))], e1;
                    One _, [], e2], _),
           Cons (CNam "Tuple", [], _), _)
    | App (ExLam (_, [One _, [Guard_bool (Hole (Guard Guard_eif, _))], e1;
                      One _, [], e2], _),
           Cons (CNam "Tuple", [], _), _) ->
      fprintf ppf "@[<0>(eif@ ?@ then@ %a@ else@ %a)@]" aux e1 aux e2
    | App _ as e when export_if <> None && guarded_conditional e <> None ->
      let guards, e1, e2 = unsome (guarded_conditional e) in
      let kwd_if, kwd_then, kwd_else = unsome export_if in
      fprintf ppf "@[<0>(%s@ %a@ %s@ %a@ %s@ %a)@]" kwd_if
        (pr_sep_list "&&" pr_guard) guards
        kwd_then aux e1 kwd_else aux e2
    | Cons (x, exps, _) as e ->
      let pr_bare ppf = match x, exps with
        | Record (_, fields), _ when export_record x ->
          fprintf ppf "@[<2>{%a}@]" pr_fields (List.combine fields exps)
        | _ -> match exps with
        | [] when x = tuple -> fprintf ppf "@[<2>()@]"
        | [] -> fprintf ppf "%s" (cns_name_of x)
        | [exp] -> fprintf ppf "@[<2>%s@ %a@]" (cns_name_of x) (pr_one_expr pr_ann) exp
        | exps ->
          fprintf ppf "@[<2>%s@ (%a)@]" (cns_name_of x)
            (pr_sep_list "," before_separator) exps in
      (match export_cons_type e with
       | Some pr_ty -> fprintf ppf "@[<2>(%t :@ %t)@]" pr_bare pr_ty
       | None -> pr_bare ppf)
    | Lam (_, [One _, [], Hole (Cases _, _)], _) ->
      fprintf ppf "@[<2>(function@ ?)@]"
    | Lam (ann, ([_, [], body] as cs), loc) when is_field_split_hole body ->
      fprintf ppf "@[<2>%a(function@ %a)%a@]"
        pr_ann (LamOpen ann)
        (pr_pre_sep_list "| " (pr_clause aux)) (join aux loc cs)
        pr_ann (LamNode ann)
    | Lam (ann, [_, [], _], _) as exp ->
      let pats, expr = collect_lambdas exp in
      fprintf ppf "@[<2>%a(fun@ %a@ ->@ %a)%a@]"
        pr_ann (FunOpen ann)
        (pr_sep_list "" pr_one_pat) pats
        aux expr
        pr_ann (FunNode ann)
    | Lam (ann, [], _) when export_refutation ann <> None ->
      let pr_refut_pat = unsome (export_refutation ann) in
      fprintf ppf "@[<2>%a(function@ %t@ ->@ .)%a@]"
        pr_ann (LamOpen ann)
        pr_refut_pat
        pr_ann (LamNode ann)
    | Lam (ann, cs, loc) ->
      fprintf ppf "@[<2>%a(function@ %a)%a@]"
        pr_ann (LamOpen ann)
        (pr_pre_sep_list "| " (pr_clause aux)) (join aux loc cs)
        pr_ann (LamNode ann)
    | ExLam (_, [One _, [], Hole (Cases _, _)], _) ->
      fprintf ppf "@[<2>(efunction@ ?)@]"
    | ExLam (_, cs, loc) ->
      fprintf ppf "@[<0>(efunction@ %a)@]"
        (pr_pre_sep_list "| " (pr_clause aux)) (join aux loc cs)
    | App (Lam (_, [One _, [], Hole (Cases whole, _)], _), e, loc)
      when whole = loc ->
      fprintf ppf "@[<2>(match@ %a@ with@ ?)@]" aux e
    | App (ExLam (_, [One _, [], Hole (Cases whole, _)], _), e, loc)
      when whole = loc ->
      fprintf ppf "@[<2>(ematch@ %a@ with@ ?)@]" aux e
    | App ((Lam (_, [One _, [], Hole (Cases _, _)], _)
           | ExLam (_, [One _, [], Hole (Cases _, _)], _)), _, _) as exp ->
      (* Keep applied [(function ?) arg] and [(efunction ?) arg] distinct
         from explicit [match]/[ematch] splits and [let] shorthands. *)
      let fargs = collect_apps exp in
      fprintf ppf "@[<2>%a@]"
        (pr_sep_list "" (pr_one_expr pr_ann)) fargs
    | App (Lam (ann, [(v,[],body)], _), def, _) when not (is_field_split_hole body) ->
      fprintf ppf "@[<0>let@ @[<4>%a%a%a@] =@ @[<2>%a@]@ in@ @[<0>%a@]@]"
        pr_ann (LetInOpen ann)
        pr_more_pat v pr_ann (LetInNode ann)
        aux def
        aux body
    | App (Lam (ann, [], _), def, _) when export_refutation ann <> None ->
      let pr_refut_pat = unsome (export_refutation ann) in
      let per_branch = branch_result_type ann in
      let outer ppf node = if not per_branch then pr_ann ppf node in
      fprintf ppf "@[<0>%a(match@ @[<4>%a%a%a@] with@ %t@ ->@ .)%a@]"
        outer (MatchResOpen ann)
        pr_ann (MatchValOpen ann)
        aux def
        pr_ann (MatchVal ann)
        pr_refut_pat
        outer (MatchRes ann)
    | App (Lam (ann, cls, lam_loc), def, _) ->
      let per_branch = branch_result_type ann in
      let outer ppf node = if not per_branch then pr_ann ppf node in
      let body ppf e =
        if per_branch then
          fprintf ppf "%a%a%a" pr_ann (MatchResOpen ann) aux e pr_ann (MatchRes ann)
        else aux ppf e in
      fprintf ppf "@[<0>%a(match@ @[<4>%a%a%a@] with@ @[<2>%a@])%a@]"
        outer (MatchResOpen ann)
        pr_ann (MatchValOpen ann)
        aux def
        pr_ann (MatchVal ann)
        (pr_pre_sep_list "| " (pr_clause body)) (join body lam_loc cls)
        outer (MatchRes ann)
    | App _ as exp ->
      (* Flattening a curried application prints a lambda head as a
         function. [OCaml.owner_annots] must then visit it first. *)
      let fargs = collect_apps exp in
      fprintf ppf "@[<2>%a@]"
        (pr_sep_list "" (pr_one_expr pr_ann)) fargs
    | Letrec (docu, ann, x, exp, range, _) ->
      (match docu with
       | None -> ()
       | Some doc -> fprintf ppf "(**%s*)@\n" doc);
      fprintf ppf "@[<0>let rec %s@ %a=@ @[<2>%a@] in@ @[<0>%a@]@]"
        (export_var x) pr_ann (LetRecNode ann)
        aux exp aux range
    | Letin _ as e when access e <> None ->
      let k, record, field = unsome (access e) in
      fprintf ppf "%a.%s" (pr_record k) record (export_var field)
    | Letin _ as e when update e <> None ->
      let k, record, fields = unsome (update e) in
      fprintf ppf "@[<2>{%a@ with@ %a}@]" (pr_record k) record pr_fields fields
    | Letin (docu, pat, exp, range, _) ->
      (match docu with
       | None -> ()
       | Some doc -> fprintf ppf "(**%s*)@\n" doc);
      (* This one stands for a sequence, whose place may need its parentheses. *)
      let opening, closing = match pat with
        | PVar (x, _) when x = sequence_operand -> "(", ")"
        | _ -> "", "" in
      fprintf ppf "@[<0>%slet %a =@ @[<2>%a@] in@ @[<0>%a@]%s@]" opening
        pr_pat pat aux exp
        aux range closing
    | AssertFalse _ -> fprintf ppf "assert false"
    | Hole (Field_split (name, _, _, _), _) -> fprintf ppf "?[%s]" name
    | Hole _ -> fprintf ppf "?"
    | RuntimeFailure (s, _) ->
      (match export_runtime_failure with
       | None -> fprintf ppf "@[<2>(runtime_failure@ %a)@]" aux s
       | Some fname ->
         fprintf ppf "@[<2>(%s@ %a)@]" fname
           (match s with String _ -> aux | _ -> pr_one_expr pr_ann) s)
    | AssertLeq (e1, e2, range, _) ->
      fprintf ppf "@[<0>assert num@[<2>@ %a@ ≤@ %a@];@ %a@]"
        aux e1 before_separator e2
        aux range
    | AssertEqty (e1, e2, range, _) ->
      fprintf ppf "@[<0>assert type@[<2>@ %a@ =@ %a@];@ %a@]"
        aux e1 before_separator e2
        aux range

  and pr_fields ppf =
    pr_sep_list ";" (fun ppf -> function
        | f, Var (x, _) when x = f -> fprintf ppf "%s" (export_var f)
        | f, e -> fprintf ppf "@[<2>%s@ =@ %a@]" (export_var f) before_separator e) ppf

  (* The value before [.] or [with]. *)
  and pr_record k ppf e = match export_record_type k, e with
    | Some pr_ty, _ -> fprintf ppf "(%a@ : %t)" before_separator e pr_ty
    | None, (Var _ | Cons (Record _, _, _)) -> pr_one_expr pr_ann ppf e
    | None, _ when access e <> None -> aux ppf e
    | None, _ -> fprintf ppf "(%a)" aux e

  and pr_guard ppf = function
    | Guard_leq (e1, e2) ->
      fprintf ppf "@[<2>%a@ <=@ %a@]" before_separator e1 before_separator e2
    (* A bare [when ?] asks for a guard. *)
    | Guard_bool (Hole _ as e) -> fprintf ppf "(%a)" aux e
    | Guard_bool e -> before_separator ppf e

  and pr_clause body ppf (pats, guards, exp) =
    fprintf ppf "@[<2>%a@ %a@]" pr_pats pats (pr_action body) (guards, exp)

  and pr_action body ppf (guards, exp) =
    if guards = []
    then fprintf ppf "->@ %a" body exp
    else match guard_hole_of_guards guards with
      | Some _ ->
        fprintf ppf "when@ ?@ ->@ %a" body exp
      | None ->
        fprintf ppf "when@ %a@ ->@ %a"
          (pr_sep_list "&&" pr_guard) guards body exp

  (* The clauses of one source clause, printed as one, with the or-pattern. The
     types of the copies can differ, so their actions are compared as they
     print, with the annotations. *)
  and join body lam_loc cls =
    let action (_, guards, exp) =
      let buf = Buffer.create 64 in
      let ppf = formatter_of_buffer buf in
      pp_set_geometry ppf ~margin:(pp_infinity - 1) ~max_indent:(pp_infinity - 2);
      fprintf ppf "%a%!" (pr_action body) (guards, exp);
      Buffer.contents buf in
    let source cl = Option.map (fun a -> a.clause)
        (own_alternative ~within:lam_loc (clause_loc cl)) in
    let groups = List.fold_left (fun groups cl ->
        match groups with
        | (first :: _ as group) :: rest
          when source cl <> None && source cl = source first
               && List.for_all (fun other -> joins_alternatives other cl) group
               && action first = action cl ->
          (group @ [cl]) :: rest
        | _ -> [cl] :: groups) [] cls in
    List.rev_map (function
        | (_, guards, exp) :: _ as group -> List.map fst3 group, guards, exp
        | [] -> assert false) groups

  (* An operand that prints as [let], [match], [if] or [fun] would
     capture the rest of the arithmetic expression. *)
  and tight = function
    | Var _ | Arith (Num _, _) | String _ | Cons _ -> true
    | App ((Lam _ | ExLam _), _, _) -> false
    | App (f, _, _) -> tight f
    | Letin _ as e -> access e <> None || update e <> None
    | _ -> false

  and summand ppf = function
    | Arith ((NumAdd _ | NumCoef _), _) as e -> aux ppf e
    | e when tight e -> aux ppf e
    | e -> fprintf ppf "(%a)" aux e

  and factor ppf = function
    | e when tight e -> aux ppf e
    | e -> fprintf ppf "(%a)" aux e

  (* Without parentheses, a [let] binding or an assertion would extend
     past the comma, the semicolon or the [&&]. *)
  and before_separator ppf = function
    | Letin _ as e when access e <> None || update e <> None -> aux ppf e
    | (Letin _ | Letrec _ | AssertLeq _ | AssertEqty _) as e ->
      fprintf ppf "(%a)" aux e
    | App (Lam (_, [(_, [], body)], _), _, _) as e when not (is_field_split_hole body) ->
      fprintf ppf "(%a)" aux e
    | e -> aux ppf e

  and pr_one_expr pr_ann ppf exp = match exp with
    | Arith (Num i, _) when export_num = None -> int_argument ppf i
    | Var _
    | Arith (Num _, _)
    | Cons (_, [], _) -> aux ppf exp
    | Cons _ when export_cons_type exp <> None -> aux ppf exp
    | Cons (Record _ as k, _, _) when export_record k -> aux ppf exp
    | Letin _ when access exp <> None || update exp <> None -> aux ppf exp
    | _ ->
      fprintf ppf "(%a)" aux exp in

  aux ppf exp

let pr_iexpr ppf = pr_expr (fun ppf _ -> fprintf ppf "") ppf

let collect_argtys ty =
  let rec aux args = function
    | Fun (arg, res) -> aux (arg::args) res
    | res -> res::args in
  List.rev (aux [] ty)

let pr_exty = ref (fun pr_conj ppf (i, rty) -> failwith "not implemented")

let pr_conjuncts pr_atom = pr_sep_list " ∧" pr_atom

let pr_unique_conjuncts () =
  (* A guard can be visited again while comparing or printing an enclosing
     atom. Reuse the filtered list so nested renderings need no lasting keys. *)
  let filtered = Hashtbl.create 16 in
  fun pr_atom ppf atoms ->
    let atoms = match atoms with
      | [] | [_] -> atoms
      | _ ->
        match Hashtbl.find_opt filtered atoms with
        | Some unique -> unique
        | None ->
          (* Substitution and numeric presentation can give distinct atoms
             the same spelling. Compare before the surrounding type wraps. *)
          let seen = Hashtbl.create (List.length atoms) in
          let unique = List.filter (fun atom ->
              let buf = Buffer.create 64 in
              let ppf = formatter_of_buffer buf in
              pp_set_geometry ppf
                ~margin:(pp_infinity - 1) ~max_indent:(pp_infinity - 2);
              fprintf ppf "%a%!" pr_atom atom;
              let text = Buffer.contents buf in
              if Hashtbl.mem seen text then false
              else (Hashtbl.add seen text (); true)) atoms in
          Hashtbl.add filtered atoms unique;
          unique in
    pr_conjuncts pr_atom ppf atoms

let pr_alien_atom ppf = function
  | Num_atom a -> NumDefs.pr_atom ppf a
  | Order_atom a -> OrderDefs.pr_atom ppf a
  | Lattice_atom a -> LatticeDefs.pr_atom ppf a

let pr_alien_ty ppf = function
  | Num_term t -> NumDefs.pr_term ppf t
  | Order_term t -> OrderDefs.pr_term ppf t
  | Lattice_term t -> LatticeDefs.pr_term ppf t

let alien_no_parens = function
  | Num_term t -> NumDefs.term_no_parens t
  | Order_term t -> OrderDefs.term_no_parens t
  | Lattice_term t -> LatticeDefs.term_no_parens t

(* Using "X" because "script chi" is not available on all systems. *)
let rec pr_atom_with pr_conj ppf = function
  | Eqty (t1, t2, _) ->
    fprintf ppf "@[<2>%a@ =@ %a@]"
      (pr_one_ty pr_conj) t1 (pr_one_ty pr_conj) t2
  | RetType (t1, t2, _) ->
    fprintf ppf "@[<2>RetType@ (%a,@ %a)@]"
      (pr_one_ty pr_conj) t1 (pr_one_ty pr_conj) t2
  | CFalse _ -> pp_print_string ppf "FALSE"
  | PredVarU (i,ty,lc) -> fprintf ppf "@[<2>X%d(%a)@]" i (pr_ty_with pr_conj) ty
  | PredVarB (i,t1,t2,lc) ->
    let pr_ty = pr_ty_with pr_conj in
    fprintf ppf "@[<2>X%d(%a,@ %a)@]" i pr_ty t1 pr_ty t2
  | NotEx (t,lc) ->
    fprintf ppf "@[<2>NotEx(%a)@]" (pr_ty_with pr_conj) t
  | A a -> pr_alien_atom ppf a

and pr_formula_with pr_conj ppf atoms =
  (fst pr_conj) (pr_atom_with pr_conj) ppf atoms

and pr_ty_with pr_conj ppf = function
  | TVar v -> fprintf ppf "%s" (var_str v)
  | TCons (CNam "Tuple", []) -> fprintf ppf "()"
  | TCons (CNam c, []) -> fprintf ppf "%s" c
  | TCons (CNam "Tuple", (_ :: _ :: _ as exps)) ->
    (* COMMA binds more tightly than ARROW in the source grammar. *)
    fprintf ppf "@[<2>(%a)@]" (pr_sep_list "," (pr_fun_ty pr_conj)) exps
  | TCons (CNam c, [(TVar _ | TCons (CNam _, [])) as ty]) ->
    fprintf ppf "@[<2>%s@ %a@]" c (pr_one_ty pr_conj) ty
  | TCons (CNam c, [Alien t as ty]) when alien_no_parens t ->
    fprintf ppf "@[<2>%s@ %a@]" c (pr_one_ty pr_conj) ty
  | TCons (CNam c, [ty]) ->
    fprintf ppf "@[<2>%s@ (%a)@]" c (pr_ty_with pr_conj) ty
  | TCons (CNam c, exps) ->
    (* COMMA binds more tightly than ARROW in the source grammar. *)
    fprintf ppf "@[<2>%s@ (%a)@]" c (pr_sep_list "," (pr_fun_ty pr_conj)) exps
  | TCons (Extype i, args) -> !pr_exty pr_conj ppf (i, args)
  | TCons (Record _, _) -> assert false
  | Fun _ as ty ->
    let tys = collect_argtys ty in
    fprintf ppf "@[<2>%a@]"
      (pr_sep_list " →" (pr_fun_ty pr_conj)) tys
  | Alien t -> pr_alien_ty ppf t    
    
and pr_one_ty pr_conj ppf ty = match ty with
  | TVar _ | Alien _
  | TCons (_, []) -> pr_ty_with pr_conj ppf ty
  | _ ->
    fprintf ppf "(%a)" (pr_ty_with pr_conj) ty

and pr_fun_ty pr_conj ppf ty = match ty with
  | Fun _ ->
    fprintf ppf "(%a)" (pr_ty_with pr_conj) ty
  | _ -> pr_ty_with pr_conj ppf ty

let plain = pr_conjuncts, []
let pr_atom = pr_atom_with plain
let pr_formula = pr_formula_with plain
let pr_ty = pr_ty_with plain

let pr_sort ppf sort = fprintf ppf "%s" (sort_str sort)

let pr_cns ppf name = fprintf ppf "%s" (cns_str name)

let pr_typscheme_with pr_conj ppf scheme =
  let pr_ty = pr_ty_with pr_conj in
  match scheme with
  | [], [], ty -> pr_ty ppf ty
  | vs, [], ty ->
    fprintf ppf "@[<0>∀%a.@ %a@]"
      (pr_sep_list "," pr_tyvar) vs pr_ty ty
  | vs, phi, ty ->
    fprintf ppf "@[<0>∀%a[%a].@ %a@]"
      (pr_sep_list "," pr_tyvar) vs
      (pr_formula_with (fst pr_conj, [])) phi pr_ty ty

let pr_typscheme = pr_typscheme_with plain

let binding_style (print, _) views name =
  print, Option.value ~default:[] (List.assoc_opt name views)

let pr_typscheme_unique_conjuncts ppf scheme =
  pr_typscheme_with (pr_unique_conjuncts (), []) ppf scheme

let pr_binding views name =
  pr_typscheme_with (binding_style (pr_unique_conjuncts (), []) views name)

let pr_ans ppf = function
  | [], ans -> pr_formula ppf ans
  | vs, ans ->
    fprintf ppf "@[<2>∃%a.@ %a@]"
      (pr_sep_list "," pr_tyvar) vs pr_formula ans

  
let pr_subst ppf sb =
  pr_sep_list ";" (fun ppf (v,(t,_)) ->
    fprintf ppf "%s:=%a" (var_str v) pr_ty t) ppf
    (varmap_to_assoc sb)
  
let pr_hvsubst ppf sb =
  pr_sep_list ";" (fun ppf (v,t) ->
    fprintf ppf "%s:=%s" (var_str v) (var_str t)) ppf
    (varmap_to_assoc sb)

  

let pr_typ_dir ppf = function
  | TCons_dir (n, ts_l, []) ->
    fprintf ppf "@[<2>%s@ (%a,@ ^)@]" (cns_str n)
      (pr_sep_list "," pr_ty) ts_l
  | TCons_dir (n, ts_l, ts_r) ->
    fprintf ppf "@[<2>%s@ (%a,@ ^,@ %a)@]" (cns_str n)
      (pr_sep_list "," pr_ty) ts_l
      (pr_sep_list "," pr_ty) ts_r
  | Fun_left t2 ->
    fprintf ppf "@[<2>^ →@ %a@]" pr_ty t2
  | Fun_right t1 ->
    fprintf ppf "@[<2>%a →@ ^@]" pr_ty t1

let pr_typ_loc ppf t =
  fprintf ppf "@[<2>%a@ <-@ [%a]@]" pr_ty t.typ_sub
    (pr_sep_list ";" pr_typ_dir) t.typ_ctx

let pr_written_scheme ppf { scheme; flexible } =
  if not flexible then pr_typscheme ppf scheme
  else match scheme with
    | [], [], ty ->
      fprintf ppf "@[<0>∀[_].@ %a@]" pr_ty ty
    | [], phi, ty ->
      fprintf ppf "@[<0>∀[%a@ ∧ _].@ %a@]" pr_formula phi pr_ty ty
    | vs, [], ty ->
      fprintf ppf "@[<0>∀%a[_].@ %a@]"
        (pr_sep_list "," pr_tyvar) vs pr_ty ty
    | vs, phi, ty ->
      fprintf ppf "@[<0>∀%a[%a@ ∧ _].@ %a@]"
        (pr_sep_list "," pr_tyvar) vs pr_formula phi pr_ty ty

let pr_opt_sig_tysch ppf = function
  | None -> ()
  | Some w -> fprintf ppf "@ :@ %a" pr_written_scheme w

let pr_opt_tests pr_ann ppf = function
  | [] -> ()
  | tests ->
    fprintf ppf "@\n@[<2>test@ %a@]"
      (pr_sep_list ";" (pr_expr pr_ann)) tests

(* A source expression prints the written scheme of each local [let rec]. *)
let pr_local_written_scheme ppf = function
  | LetRecNode (Some w) -> fprintf ppf ":@ %a@ " pr_written_scheme w
  | _ -> ()

let pr_uexpr ppf = pr_expr pr_local_written_scheme ppf

let pr_opt_utests = pr_opt_tests pr_local_written_scheme

let next_var fvs sort =
  let letters = var_letters sort in
  let count = String.length letters in
  let rec aux i =
    let ch, n = i mod count, i / count in
    let v s = VNam (s, Char.escaped letters.[ch] ^
                         (if n>0 then string_of_int n else "")) in
    if List.exists (fun s -> VarSet.mem (v s) fvs) all_sorts
    then aux (i+1) else v sort in
  aux 0

(* Array is absent: it has no fixed signature (see [check_type_name]). *)
let builtin_index_sorts =
  [numtype, [Num_sort]; integertype, [Int_sort]; CNam "Int", [];
   booltype, []; stringtype, []; CNam "Float", []; CNam "Bytes", []; CNam "Char", []]

let index_sorts declarations =
  let table = Hashtbl.create 32 in
  List.iter (fun (name, sorts) -> Hashtbl.replace table name sorts) declarations;
  List.iter (fun (name, sorts) -> Hashtbl.replace table name sorts) builtin_index_sorts;
  Hashtbl.find_opt table

(* The number of a package comes from the parser, so it is never misspelled. *)
let undeclared_type lookup = function
  | CNam _ as name -> lookup name = None && not (CNames.mem name init_types)
  | Extype _ | Record _ -> false

let check_sort ?(where = "") loc expected t =
  if not (typ_fits_sort t expected) then
    (* Only a variable is named: a term can be too long to print. *)
    let found = match var_of_typ t with
      | Some v -> Printf.sprintf "the %s variable %s" (sort_str (var_sort v)) (var_str v)
      | None -> sort_str (typ_sort_class t) in
    raise (Report_toplevel
             (Printf.sprintf "Sort mismatch%s: expected %s, found %s"
                where (sort_str expected) found, Some loc))

(* An index is accepted at the top, since an equation can relate two of them.
   A position that holds the type of a value goes through [check_value_type].
   [whole] says that [lookup] knows every declaration of the program. Only then
   is a type that it lacks undeclared, and an Array that it lacks the built-in
   one: a declaration may follow a use. *)
let rec check_type_sorts ?(whole = false) lookup loc = function
  | Fun (a, b) ->
    check_value_type ~whole lookup loc a; check_value_type ~whole lookup loc b
  | TVar _ | Alien _ -> ()
  | TCons (name, args) when name = tuple ->
    List.iter (check_value_type ~whole lookup loc) args
  | TCons (name, args) ->
    let check_arg = check_sort ~where:(" for " ^ cns_str name) loc in
    (match lookup name, args with
     | Some sorts, _ ->
       if List.length sorts <> List.length args then
         raise (Report_toplevel ("Type arity mismatch for " ^ cns_str name, Some loc));
       List.iter2 check_arg sorts args
     (* The built-in Array takes indices in any place beside its element type. *)
     | None, arg :: _ when whole && name = CNam "Array"
                           && not (List.exists typ_is_type args) ->
       check_arg Type_sort arg
     | None, _ ->
       if whole && undeclared_type lookup name then
         raise (Report_toplevel
                  ("Undeclared type constructor " ^ cns_str name
                   ^ ". To use a type of OCaml, declare it with external type",
                   Some loc)));
    List.iter (check_type_sorts ~whole lookup loc) args

and check_value_type ~whole lookup loc t =
  check_sort loc Type_sort t;
  check_type_sorts ~whole lookup loc t

let check_scheme_sorts ?(whole = false) lookup loc (_, phi, t) =
  let check_type_sorts = check_type_sorts ~whole in
  check_value_type ~whole lookup loc t;
  List.iter (function
      | Eqty (a, b, lc) ->
        check_type_sorts lookup loc a; check_type_sorts lookup loc b;
        let sa = typ_sort_class a and sb = typ_sort_class b in
        if sa <> sb then
          raise (Report_toplevel
                   (Printf.sprintf "Sort mismatch in equality: %s vs %s"
                      (sort_str sa) (sort_str sb), Some lc))
      | PredVarB (_, a, b, _) | RetType (a, b, _) ->
        check_type_sorts lookup loc a; check_type_sorts lookup loc b
      (* A predicate's tuple is a list of arguments, which can be indices. *)
      | PredVarU (_, TCons (name, args), _) when name = tuple ->
        List.iter (check_type_sorts lookup loc) args
      | PredVarU (_, t, _) | NotEx (t, _) -> check_type_sorts lookup loc t
      | A _ | CFalse _ -> ()) phi

let check_order_term poset loc = function
  | OrderDefs.Const name when not (OrderDefs.poset_mem poset name) ->
    raise (Report_toplevel ("Undeclared order element " ^ name, Some loc))
  | _ -> ()

let rec check_lattice_term ?(order = OrderDefs.empty_poset) ?future_lattice poset loc = function
  | LatticeDefs.Bot | LatticeDefs.Top | LatticeDefs.LVar _ -> ()
  | LatticeDefs.Const name ->
    if OrderDefs.poset_mem order name then
      raise (Report_toplevel ("Order element " ^ name ^ " cannot be used in a lattice term", Some loc))
    else if not (LatticeDefs.poset_mem poset name) then
      (match future_lattice with
       | Some fl when LatticeDefs.poset_mem fl name ->
         raise (Report_toplevel ("Lattice constant " ^ name ^ " used before its lattice declaration", Some loc))
       | _ ->
         raise (Report_toplevel ("Undeclared lattice constant " ^ name, Some loc)))
  | LatticeDefs.Join (a, b) | LatticeDefs.Meet (a, b) ->
    check_lattice_term ~order ?future_lattice poset loc a;
    check_lattice_term ~order ?future_lattice poset loc b

let rec check_order_consts_typ poset loc = function
  | TVar _ -> ()
  | Fun (a, b) -> check_order_consts_typ poset loc a; check_order_consts_typ poset loc b
  | TCons (_, args) -> List.iter (check_order_consts_typ poset loc) args
  | Alien (Num_term _ | Lattice_term _) -> ()
  | Alien (Order_term t) -> check_order_term poset loc t

let check_order_consts_atom poset loc = function
  | Eqty (a, b, lc) | PredVarB (_, a, b, lc) | RetType (a, b, lc) ->
    let lc = if lc = dummy_loc then loc else lc in
    check_order_consts_typ poset lc a; check_order_consts_typ poset lc b
  | PredVarU (_, t, lc) | NotEx (t, lc) ->
    check_order_consts_typ poset (if lc = dummy_loc then loc else lc) t
  | A (Order_atom (OrderDefs.Eq (a, b, lc) | OrderDefs.Leq (a, b, lc))) ->
    let lc = if lc = dummy_loc then loc else lc in
    check_order_term poset lc a; check_order_term poset lc b
  | A (Num_atom _ | Lattice_atom _) | CFalse _ -> ()

let check_order_consts_scheme poset loc (_, phi, t) =
  check_order_consts_typ poset loc t;
  List.iter (check_order_consts_atom poset loc) phi

let rec check_lattice_consts_typ poset loc = function
  | TVar _ -> ()
  | Fun (a, b) -> check_lattice_consts_typ poset loc a; check_lattice_consts_typ poset loc b
  | TCons (_, args) -> List.iter (check_lattice_consts_typ poset loc) args
  | Alien (Num_term _ | Order_term _) -> ()
  | Alien (Lattice_term t) -> check_lattice_term poset loc t

let check_lattice_consts_atom poset loc = function
  | Eqty (a, b, lc) | PredVarB (_, a, b, lc) | RetType (a, b, lc) ->
    let lc = if lc = dummy_loc then loc else lc in
    check_lattice_consts_typ poset lc a; check_lattice_consts_typ poset lc b
  | PredVarU (_, t, lc) | NotEx (t, lc) ->
    check_lattice_consts_typ poset (if lc = dummy_loc then loc else lc) t
  | A (Lattice_atom (LatticeDefs.Eq (a, b, lc) | LatticeDefs.Leq (a, b, lc))) ->
    let lc = if lc = dummy_loc then loc else lc in
    check_lattice_term poset lc a; check_lattice_term poset lc b
  | A (Num_atom _ | Order_atom _) | CFalse _ -> ()

let check_lattice_consts_scheme poset loc (_, phi, t) =
  check_lattice_consts_typ poset loc t;
  List.iter (check_lattice_consts_atom poset loc) phi

let rec typ_uses_order = function
  | TVar v -> var_sort v = Order_sort
  | Fun (a, b) -> typ_uses_order a || typ_uses_order b
  | TCons (_, args) -> List.exists typ_uses_order args
  | Alien (Order_term _) -> true
  | Alien (Num_term _ | Lattice_term _) -> false

let atom_uses_order = function
  | Eqty (a, b, _) | PredVarB (_, a, b, _) | RetType (a, b, _) ->
    typ_uses_order a || typ_uses_order b
  | PredVarU (_, t, _) | NotEx (t, _) -> typ_uses_order t
  | A (Order_atom _) -> true
  | A (Num_atom _ | Lattice_atom _) | CFalse _ -> false

let formula_uses_order phi = List.exists atom_uses_order phi

let rec typ_uses_lattice = function
  | TVar v -> var_sort v = Lattice_sort
  | Fun (a, b) -> typ_uses_lattice a || typ_uses_lattice b
  | TCons (_, args) -> List.exists typ_uses_lattice args
  | Alien (Lattice_term _) -> true
  | Alien (Num_term _ | Order_term _) -> false

let atom_uses_lattice = function
  | Eqty (a, b, _) | PredVarB (_, a, b, _) | RetType (a, b, _) ->
    typ_uses_lattice a || typ_uses_lattice b
  | PredVarU (_, t, _) | NotEx (t, _) -> typ_uses_lattice t
  | A (Lattice_atom _) -> true
  | A (Num_atom _ | Order_atom _) | CFalse _ -> false

let formula_uses_lattice phi = List.exists atom_uses_lattice phi

let coerce_bare_extremum_to_lattice = function
  | Alien (Order_term OrderDefs.Bot) -> Alien (Lattice_term LatticeDefs.Bot)
  | Alien (Order_term OrderDefs.Top) -> Alien (Lattice_term LatticeDefs.Top)
  | t -> t

let rec resolve_index_typ ?(lookup = fun _ -> None) ?future_lattice ~order ~lattice loc = function
  | TCons (CNam name, []) when OrderDefs.poset_mem order name ->
    Alien (Order_term (OrderDefs.Const name))
  | TCons (CNam name, _ :: _) when OrderDefs.poset_mem order name ->
    raise (Report_toplevel ("Order element " ^ name ^ " takes no type arguments", Some loc))
  | TCons (CNam name, []) when LatticeDefs.poset_mem lattice name ->
    Alien (Lattice_term (LatticeDefs.Const name))
  | TCons (CNam name, _ :: _) when LatticeDefs.poset_mem lattice name ->
    raise (Report_toplevel ("Lattice constant " ^ name ^ " takes no type arguments", Some loc))
  | TCons (CNam name, _)
    when (match future_lattice with Some fl -> LatticeDefs.poset_mem fl name | None -> false) ->
    raise (Report_toplevel ("Lattice constant " ^ name ^ " used before its lattice declaration", Some loc))
  | TCons (c, args) ->
    let args = match lookup c, args with
      (* The parser takes a tuple for one argument when the context of an
         interface declares [c] so. A later declaration of its own prevails. *)
      | Some sorts, [TCons (name, args)] when name = tuple && List.length sorts <> 1 -> args
      | _ -> args in
    let args = List.map (resolve_index_typ ~lookup ?future_lattice ~order ~lattice loc) args in
    let args = match lookup c with
      | Some sorts when List.length sorts = List.length args ->
        List.map2 (fun expected arg ->
            if expected = Lattice_sort then coerce_bare_extremum_to_lattice arg
            else arg) sorts args
      | _ -> args in
    TCons (c, args)
  | Fun (a, b) ->
    Fun (resolve_index_typ ~lookup ?future_lattice ~order ~lattice loc a,
         resolve_index_typ ~lookup ?future_lattice ~order ~lattice loc b)
  | Alien (Order_term (OrderDefs.Const name))
    when LatticeDefs.poset_mem lattice name ->
    Alien (Lattice_term (LatticeDefs.Const name))
  | Alien (Order_term (OrderDefs.Const name))
    when (match future_lattice with Some fl -> LatticeDefs.poset_mem fl name | None -> false) ->
    raise (Report_toplevel ("Lattice constant " ^ name ^ " used before its lattice declaration", Some loc))
  | Alien (Order_term t) as ty ->
    check_order_term order loc t;
    ty
  | Alien (Lattice_term t) as ty ->
    check_lattice_term ~order ?future_lattice lattice loc t;
    ty
  | (TVar _ | Alien (Num_term _)) as ty -> ty

let order_term_to_lattice_opt ~order ?future_lattice ~lattice loc = function
  | OrderDefs.Bot -> Some LatticeDefs.Bot
  | OrderDefs.Top -> Some LatticeDefs.Top
  | OrderDefs.Const name ->
    if OrderDefs.poset_mem order name then
      raise (Report_toplevel ("Cannot compare order and lattice terms", Some loc))
    else (
      check_lattice_term ~order ?future_lattice lattice loc (LatticeDefs.Const name);
      Some (LatticeDefs.Const name))
  | OrderDefs.OVar _ ->
    raise (Report_toplevel ("Cannot compare order and lattice terms", Some loc))

let is_lattice_const_in ?future_lattice lattice = function
  | OrderDefs.Const name ->
    LatticeDefs.poset_mem lattice name ||
    (match future_lattice with Some fl -> LatticeDefs.poset_mem fl name | None -> false)
  | _ -> false

let resolve_index_atom ?(lookup = fun _ -> None) ?future_lattice ~order ~lattice loc = function
  | Eqty (a, b, lc) ->
    let use_lc = if lc = dummy_loc then loc else lc in
    let a = resolve_index_typ ~lookup ?future_lattice ~order ~lattice use_lc a
    and b = resolve_index_typ ~lookup ?future_lattice ~order ~lattice use_lc b in
    let a, b =
      if typ_is_lattice a then a, coerce_bare_extremum_to_lattice b
      else if typ_is_lattice b then coerce_bare_extremum_to_lattice a, b
      else a, b in
    if typ_is_order a && typ_is_order b then
      A (Order_atom (OrderDefs.Eq (order_unbox ~t2:b lc a, order_unbox ~t2:a lc b, lc)))
    else if typ_is_lattice a && typ_is_lattice b then
      A (Lattice_atom (LatticeDefs.Eq (lattice_unbox ~t2:b lc a, lattice_unbox ~t2:a lc b, lc)))
    else Eqty (a, b, lc)
  | PredVarB (i, a, b, lc) ->
    PredVarB (i,
              resolve_index_typ ~lookup ?future_lattice ~order ~lattice loc a,
              resolve_index_typ ~lookup ?future_lattice ~order ~lattice loc b, lc)
  | RetType (a, b, lc) ->
    RetType (resolve_index_typ ~lookup ?future_lattice ~order ~lattice loc a,
             resolve_index_typ ~lookup ?future_lattice ~order ~lattice loc b, lc)
  | PredVarU (i, t, lc) ->
    PredVarU (i, resolve_index_typ ~lookup ?future_lattice ~order ~lattice loc t, lc)
  | NotEx (t, lc) ->
    NotEx (resolve_index_typ ~lookup ?future_lattice ~order ~lattice loc t, lc)
  | A (Order_atom (OrderDefs.Eq (a, b, lc) as oa))
  | A (Order_atom (OrderDefs.Leq (a, b, lc) as oa)) as atom ->
    let use_lc = if lc = dummy_loc then loc else lc in
    if is_lattice_const_in ?future_lattice lattice a
       || is_lattice_const_in ?future_lattice lattice b then
      match order_term_to_lattice_opt ~order ?future_lattice ~lattice use_lc a,
            order_term_to_lattice_opt ~order ?future_lattice ~lattice use_lc b with
      | Some la, Some lb ->
        (match oa with
         | OrderDefs.Eq _ -> A (Lattice_atom (LatticeDefs.Eq (la, lb, lc)))
         | OrderDefs.Leq _ -> A (Lattice_atom (LatticeDefs.Leq (la, lb, lc))))
      | _ -> assert false
    else (
      check_order_term order use_lc a; check_order_term order use_lc b;
      atom)
  | A (Lattice_atom (LatticeDefs.Eq (a, b, lc) | LatticeDefs.Leq (a, b, lc))) as atom ->
    let use_lc = if lc = dummy_loc then loc else lc in
    check_lattice_term ~order ?future_lattice lattice use_lc a;
    check_lattice_term ~order ?future_lattice lattice use_lc b;
    atom
  | (A (Num_atom _) | CFalse _) as atom -> atom

let resolve_index_formula ?lookup ?future_lattice ~order ~lattice loc phi =
  List.map (resolve_index_atom ?lookup ?future_lattice ~order ~lattice loc) phi

let resolve_order_typ poset loc ty =
  resolve_index_typ ~order:poset ~lattice:LatticeDefs.empty_poset loc ty

let resolve_order_formula poset loc phi =
  resolve_index_formula ~order:poset ~lattice:LatticeDefs.empty_poset loc phi

let order_of_chains decls =
  match decls with
  | [] -> OrderDefs.empty_poset
  | [chains, loc] ->
    (match OrderDefs.build_poset chains with
     | Ok p -> p
     | Error msg -> raise (Report_toplevel (msg, Some loc)))
  | _ :: (_, loc) :: _ ->
    raise (Report_toplevel ("Duplicate order declaration", Some loc))

let order_of_struct_items items =
  order_of_chains (List.filter_map (function
      | OrderDecl (_, chains, loc) -> Some (chains, loc)
      | _ -> None) items)

let order_of_annot_items items =
  order_of_chains (List.filter_map (function
      | IOrderDecl (_, chains, loc) -> Some (chains, loc)
      | _ -> None) items)

let lattice_of_chains decls =
  List.fold_left (fun acc (chains, loc) ->
      match LatticeDefs.extend_poset acc chains with
      | Ok p -> p
      | Error msg -> raise (Report_toplevel (msg, Some loc)))
    LatticeDefs.empty_poset decls

let lattice_of_struct_items items =
  lattice_of_chains (List.filter_map (function
      | LatticeDecl (_, chains, loc) -> Some (chains, loc)
      | _ -> None) items)

let lattice_of_annot_items items =
  lattice_of_chains (List.filter_map (function
      | ILatticeDecl (_, chains, loc) -> Some (chains, loc)
      | _ -> None) items)

let constructor_parameters lookup fresh name params loc =
  let sorts = match lookup name with
    | Some sorts when List.length sorts = List.length params -> sorts
    | _ -> List.map typ_sort params in
  let loc = {loc with generated = true} in
  let _, (args, eqs) = List.fold_left2 (fun (seen, (args, eqs)) expected t ->
      match t with
      | TVar v when var_sort v = expected && not (VarSet.mem v seen) ->
        VarSet.add v seen, (v :: args, eqs)
      | _ ->
        let v = fresh expected in
        VarSet.add v seen, (v :: args, Eqty (TVar v, t, loc) :: eqs))
      (VarSet.empty, ([], [])) sorts params in
  List.rev args, List.rev eqs

let item_name_of_pat p =
  let rec collect acc = function
    | PVar (x, _) -> x :: acc
    | PAnd (p1, p2, _) -> collect (collect acc p2) p1
    | PCons (_, ps, _) -> List.fold_right (fun p acc -> collect acc p) ps acc
    | Zero _ | One _ -> acc in
  match collect [] p with [] -> "_" | xs -> String.concat "," xs

let struct_item_name_loc = function
  | LetRecVal (_, x, _, _, _, loc)
  | PrimVal (_, x, _, _, loc) -> x, loc
  | LetVal (_, p, _, _, loc) -> item_name_of_pat p, loc
  | OrderDecl (_, _, loc) -> "order", loc
  | LatticeDecl (_, _, loc) -> "lattice", loc
  | TypConstr (_, tag, _, _, loc)
  | PrimTyp (_, tag, _, _, loc)
  | ValConstr (_, tag, _, _, _, _, _, loc) -> cns_str tag, loc

let annot_item_name_loc = function
  | ILetRecVal (_, x, _, _, _, _, _, loc)
  | IPrimVal (_, x, _, _, loc) -> x, loc
  | ILetVal (_, p, _, _, _, _, _, loc) -> item_name_of_pat p, loc
  | IOrderDecl (_, _, loc) -> "order", loc
  | ILatticeDecl (_, _, loc) -> "lattice", loc
  | ITypConstr (_, tag, _, _, loc)
  | IPrimTyp (_, tag, _, _, loc)
  | IValConstr (_, tag, _, _, _, _, _, _, loc) -> cns_str tag, loc

let check_source_sorts ?(whole = true) ?(context = []) items =
  let declared_types = Hashtbl.create 32 in
  let declared = Hashtbl.create 32 in
  let sorts = List.filter_map (function
      | TypConstr (_, name, sorts, _, _) | PrimTyp (_, name, sorts, _, _) -> Some (name, sorts)
      | _ -> None) in
  List.iter (function
      | TypConstr (_, name, _, _, loc) -> declare_type ~prim:false declared_types name loc ()
      | PrimTyp (_, name, _, _, loc) -> declare_type ~prim:true declared_types name loc ()
      | _ -> ()) items;
  let lookup = index_sorts (sorts items)
  and lookup_in_context = index_sorts (sorts (context @ items)) in
  let records = List.filter_map (function
      | ValConstr (_, Record _, _, _, _, cn, _, _) -> Some cn
      | _ -> None) items in
  List.map (fun item ->
      let name, loc = struct_item_name_loc item in
      NumDefs.locate_size_limit name loc @@ fun () ->
      match item with
      | ValConstr (doc, name, vs, phi, args, cn, ps, loc) ->
        declare_constructor declared name loc ();
        check_constructor_result name cn loc;
        (match name with
         | CNam k when List.mem cn records ->
           raise (Report_toplevel
                    (Printf.sprintf "Cannot declare constructor %s: %s is a record type, \
                                     so it has no other constructor" k (cns_str cn),
                     Some loc))
         | _ -> ());
        let result = TCons (cn, List.map (fun v -> TVar v) ps) in
        check_scheme_sorts ~whole lookup loc (vs, phi, TCons (tuple, result :: args));
        let used = ref (VarSet.union (vars_of_list vs)
                          (VarSet.union (fvs_formula phi) (fvs_typs (result :: args)))) in
        let fresh sort =
          let v = next_var !used sort in
          used := VarSet.add v !used;
          v in
        (* A datatype of the context gives the parameters their sorts too. *)
        let params, eqs = constructor_parameters lookup_in_context fresh cn
            (List.map (fun v -> TVar v) ps) loc in
        let vs = if eqs = [] then vs else VarSet.elements (add_vars params (vars_of_list vs)) in
        let phi = eqs @ phi in
        (* Only existential packages stay in [sigma] after parsing so [pr_exty]
           can print parsed schemes; named constructors install per declaration
           during inference. *)
        (match name with
         | Extype _ -> Hashtbl.replace sigma name (vs, phi, args, cn, params)
         | CNam _ | Record _ -> ());
        ValConstr (doc, name, vs, phi, args, cn, params, loc)
      | PrimVal (_, _, sch, _, loc) as item ->
        check_scheme_sorts ~whole lookup loc sch;
        item
      | (LetVal (_, _, e, sch, loc) | LetRecVal (_, _, e, sch, _, loc)) as item ->
        Option.iter (fun w -> check_scheme_sorts ~whole lookup loc w.scheme) sch;
        let tests = match item with LetRecVal (_, _, _, _, tests, _) -> tests | _ -> [] in
        List.iter (fun e -> ignore (map_written_schemes (fun _ _ lc sch ->
            check_scheme_sorts ~whole lookup lc sch; sch) VarSet.empty e)) (e :: tests);
        item
      | TypConstr (_, name, _, Some (params, phi), loc) as item ->
        check_scheme_sorts ~whole lookup loc
          (params, phi, TCons (name, List.map (fun v -> TVar v) params));
        item
      | item -> item) items

let pr_sig_item_with pr_conj ppf item =
  let pr_ty = pr_ty_with pr_conj in
  let pr_formula = pr_formula_with pr_conj in
  let pr_typscheme = pr_typscheme_with pr_conj in
  match item with
  | IOrderDecl (docu, chains, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>order@ %a@]" OrderDefs.pr_chains chains
  | ILatticeDecl (docu, chains, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>lattice@ %a@]" LatticeDefs.pr_chains chains
  | ITypConstr (_, Extype _, _, _, _) when not !show_extypes -> ()
  | ITypConstr (docu, name, _, Some (params, phi), _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>datatype@ %s@ :@ %a@]" (cns_str name) pr_typscheme
      (params, phi, TCons (name, List.map (fun v -> TVar v) params))
  | ITypConstr (docu, name, [], None, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>datatype@ %s@]" (cns_str name)
  | IPrimTyp (docu, name, [], _, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>external type@ %s@]" (cns_str name)
  | ITypConstr (docu, name, sorts, None, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>datatype@ %s@ :@ %a@]" (cns_str name)
      (pr_sep_list " *" pr_sort) sorts
  | IPrimTyp (docu, name, sorts, _, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>external type@ %s@ :@ %a@]" (cns_str name)
      (pr_sep_list " *" pr_sort) sorts
  | IValConstr (_, Extype _, _, _, _, Extype _, _, _, _)
    when not !show_extypes -> ()
  | IValConstr (docu, Record (name, fields), vs, phi, args, c_n, c_args, _, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    let pr_header ppf = if (vs, phi, c_args) <> ([], [], []) then
        fprintf ppf "@ :@ %a" pr_typscheme (vs, phi, TCons (c_n, c_args)) in
    fprintf ppf "@[<2>datatype@ %s%t@ =@ @[<1>{%a}@]@]" name pr_header
      (pr_sep_list ";" (fun ppf (f, ty) -> fprintf ppf "@[<2>%s@ :@ %a@]" f pr_ty ty))
      (List.combine fields args)
  | IValConstr (docu, name, [], [], [], c_n, c_args, _, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    let res = TCons (c_n, c_args) in
    fprintf ppf "@[<2>datacons@ %s@ :@ %a@]" (cns_str name)
      pr_ty res
  | IValConstr (docu, name, [], [], args, c_n, c_args, _, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    let res = TCons (c_n, c_args) in
    fprintf ppf "@[<2>datacons@ %s@ :@ %a@ ⟶@ %a@]" (cns_str name)
      (pr_sep_list " *" pr_ty) args pr_ty res
  | IValConstr (docu, name, vs, [], [], c_n, c_args, _, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    let res = TCons (c_n, c_args) in
    fprintf ppf "@[<2>datacons@ %s@ :@ ∀%a.@ %a@]" (cns_str name)
      (pr_sep_list "," pr_tyvar) vs
      pr_ty res
  | IValConstr (docu, name, vs, phi, [], c_n, c_args, _, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    let res = TCons (c_n, c_args) in
    fprintf ppf "@[<2>datacons@ %s@ :@ ∀%a[%a].@ %a@]" (cns_str name)
      (pr_sep_list "," pr_tyvar) vs
      pr_formula phi pr_ty res
  | IValConstr (docu, name, vs, [], args, c_n, c_args, _, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    let res = TCons (c_n, c_args) in
    fprintf ppf "@[<2>datacons@ %s@ :@ ∀%a.%a@ ⟶@ %a@]" (cns_str name)
      (pr_sep_list "," pr_tyvar) vs
      (pr_sep_list " *" pr_ty) args pr_ty res
  | IValConstr (docu, name, vs, phi, args, c_n, c_args, _, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    let res = TCons (c_n, c_args) in
    fprintf ppf "@[<2>datacons@ %s@ :@ ∀%a[%a].%a@ ⟶@ %a@]" (cns_str name)
      (pr_sep_list "," pr_tyvar) vs
      pr_formula phi
      (pr_sep_list " *" pr_ty) args pr_ty res
  | IPrimVal (docu, name, tysch, Left _, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>external@ %s@ :@ %a@]" name pr_typscheme tysch
  | IPrimVal (docu, name, tysch, Right _, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>external val@ %s@ :@ %a@]" name pr_typscheme tysch
  | ILetRecVal (docu, name, expr, tysch, tests, choices, _, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>val@ %s :@ %a@]" name
      (pr_typscheme_with (binding_style pr_conj choices.views name)) tysch
  | ILetVal (_, _, _, _, [], _, _, _) -> ()
  | ILetVal (docu, _, _, _, tyschs, choices, _, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    pr_line_list "\n" 
      (fun ppf (name,tysch) ->
         fprintf ppf "@[<2>val@ %s :@ %a@]" name
           (pr_typscheme_with (binding_style pr_conj choices.views name)) tysch)
      ppf tyschs

let pr_sig_item = pr_sig_item_with plain

let constructor_presentation = function
  | IValConstr (docu, name, vs, phi, args, c_n, c_args, prov, lc) as item ->
    let zero t = match NumDefs.strip_zero_addends t with
      | NumDefs.Cst (0, _) -> true
      | _ -> false in
    let phi' = List.filter (function
        | A (Num_atom (NumDefs.Opti (left, right, _))) ->
          not (zero left && zero right)
        | _ -> true) phi in
    if List.length phi' = List.length phi then item else
    (* Solving the guard can merge two result indices and leave a true
       extremum. Give each repeated index a name so the equality is visible. *)
    let used = VarSet.union (vars_of_list vs)
        (VarSet.union (fvs_formula phi') (fvs_typs (args @ c_args))) in
    let ((_, _, rev_vs, rev_eqs), c_args) = fold_map
        (fun (used, seen, vs, eqs) t ->
           if not (typ_is_numeric t) then (used, seen, vs, eqs), t else
           let index = num_unbox ~t2:t lc t in
           if List.mem index seen then
             let w = next_var used (typ_sort t) in
             (VarSet.add w used, seen, w :: vs, Eqty (t, TVar w, lc) :: eqs),
             TVar w
           else (used, index :: seen, vs, eqs), t)
        (used, [], [], []) c_args in
    IValConstr (docu, name, vs @ List.rev rev_vs,
                List.rev_append rev_eqs phi', args, c_n, c_args, prov, lc)
  | item -> item

(* The header of a record gives its type the sorts of the parameters, so each
   stays a variable of its sort, also where solving put a term there. *)
let record_presentation sorts = function
  | IValConstr (docu, (Record _ as name), vs, phi, args, c_n, c_args, prov, lc) ->
    let used = ref (VarSet.union (vars_of_list vs)
                      (VarSet.union (fvs_formula phi) (fvs_typs (args @ c_args)))) in
    let fresh sort =
      let v = next_var !used sort in
      used := VarSet.add v !used;
      v in
    let c_args = List.map (fun t ->
        Option.fold ~none:t ~some:(fun v -> TVar v) (var_of_typ t)) c_args in
    let params, eqs = constructor_parameters (fun _ -> Some sorts) fresh c_n c_args lc in
    let old = List.filter (fun v -> not (List.mem v params)) vs in
    IValConstr (docu, name, params @ old, eqs @ phi, args, c_n,
                List.map (fun v -> TVar v) params, prov, lc)
  | item -> item

let pr_signature ppf p =
  let records = List.filter_map (function
      | IValConstr (_, Record _, _, _, _, c_n, _, _, _) -> Some c_n
      | _ -> None) p in
  let record_sorts = List.filter_map (function
      | ITypConstr (_, c_n, sorts, _, _) when List.mem c_n records -> Some (c_n, sorts)
      | _ -> None) p in
  let p = List.filter (function
      | ILetVal (_, _, _, _, [], _, _, _) -> false
      | ITypConstr (_, c_n, _, _, _) when List.mem c_n records -> false
      | ITypConstr (_, Extype _, _, _, _)
      | IValConstr (_, Extype _, _, _, _, Extype _, _, _, _)
        when not !show_extypes -> false
      | _ -> true) p in
  let pr_item = pr_sig_item_with (pr_unique_conjuncts (), []) in
  let presentation item = match constructor_presentation item with
    | IValConstr (_, Record _, _, _, _, c_n, _, _, _) as item
      when List.mem_assoc c_n record_sorts ->
      record_presentation (List.assoc c_n record_sorts) item
    | item -> item in
  pr_line_list "\n" (fun ppf item -> pr_item ppf (presentation item)) ppf p

let pr_struct_item ppf = function
  | OrderDecl (docu, chains, lc) ->
    pr_sig_item ppf (IOrderDecl (docu, chains, lc))
  | LatticeDecl (docu, chains, lc) ->
    pr_sig_item ppf (ILatticeDecl (docu, chains, lc))
  | TypConstr (docu, name, sorts, inv, lc) ->
    pr_sig_item ppf (ITypConstr (docu, name, sorts, inv, lc))
  | PrimTyp (docu, name, sorts, expansion, lc) ->
    fprintf ppf "@[<2>%a@ =@ \"%s\"@]"
    pr_sig_item (IPrimTyp (docu, name, sorts, expansion, lc)) expansion
  | ValConstr (docu, name, vs, phi, args, c_n, c_args, lc) ->
    let c_args = List.map (fun v -> TVar v) c_args in
    pr_sig_item ppf (IValConstr (docu, name, vs, phi, args, c_n, c_args, Written, lc))
  | PrimVal (docu, name, tysch, Left ext_def, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>external@ %s@ :@ %a@ =@ \"%s\"@]"
      name pr_typscheme tysch ext_def
  | PrimVal (docu, name, tysch, Right ext_def, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>external let@ %s@ :@ %a@ =@ \"%s\"@]"
      name pr_typscheme tysch ext_def
  | LetRecVal (docu, name, expr, tysch, tests, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>let rec@ %s%a@ =@ %a@]%a" name
      pr_opt_sig_tysch tysch pr_uexpr expr pr_opt_utests tests
  | LetVal (docu, pat, expr, tysch, _) ->
    (match docu with
     | None -> ()
     | Some doc -> fprintf ppf "(**%s*)@\n" doc);
    fprintf ppf "@[<2>let@ %a@ %a@ =@ %a@]" pr_pat pat
      pr_opt_sig_tysch tysch pr_uexpr expr

let pr_program ppf p =
  let records = List.filter_map (function
      | ValConstr (_, Record _, _, _, _, c_n, _, _) -> Some c_n
      | _ -> None) p in
  let p = List.filter (function
      | TypConstr (_, c_n, _, _, _) -> not (List.mem c_n records)
      | _ -> true) p in
  let p =
    if !show_extypes then p
    else List.filter (function
        | TypConstr (_, Extype _, _, _, _)
        | ValConstr (_, Extype _, _, _, _, Extype _, _, _) -> false
        | _ -> true) p in
  pr_line_list "\n" pr_struct_item ppf p

let pr_exception_text ppf = function
  | Report_toplevel (what, None) ->
    Format.fprintf ppf "%!\n%s\n%!" what
  | Report_toplevel (what, Some where) ->
    pr_loc_long ppf where;
    Format.fprintf ppf "%!\n%s\n%!" what
  | NumDefs.Projection_limit cause ->
    Format.fprintf ppf "%!\n%s\n%!" (NumDefs.solver_size_limit_msg cause)
  | NumDefs.Coefficient_overflow source ->
    Format.fprintf ppf "%!\n%s\n%!"
      (NumDefs.located_range_error_msg source)
  | Internal_inference_error (name, where, backtrace) ->
    Format.fprintf ppf "%a\nInternal error while inferring %s (unexpected Not_found)\n%s%!"
      pr_loc_long where name (Printexc.raw_backtrace_to_string backtrace)
  | Changed_program (name, what, where) ->
    Format.fprintf ppf
      "%a\nInternal error: inference changed the definition of %s: %s.\n\
       This is a fault of InvarGenT, not of your program. Please report it.\n%!"
      pr_loc_long where name what
  | Contradiction (sort, what, None, where) ->
    Format.fprintf ppf "%a\nContradiction in %s: %s\n%a%!"
      (pr_error_loc sort) where (sort_str sort) what (pr_guard_notes sort) where
  | Contradiction (sort, what, Some (ty1, ty2), where) ->
    Format.fprintf ppf
      "%a\nContradiction in %s: %s\ntypes involved:\n%a\n%a\n%a%!"
      (pr_error_loc sort) where (sort_str sort) what pr_ty ty1 pr_ty ty2 (pr_guard_notes sort) where
  | NoAnswer (sort, what, None, where) ->
    Format.fprintf ppf "%a\nNo answer in %s: %s\n%a%!"
      (pr_error_loc sort) where (sort_str sort) what (pr_guard_notes sort) where
  | NoAnswer (sort, what, Some (ty1, ty2), where) ->
    Format.fprintf ppf
      "%a\nNo answer in %s: %s\ntypes involved:\n%a\n%a\n%a%!"
      (pr_error_loc sort) where (sort_str sort) what pr_ty ty1 pr_ty ty2 (pr_guard_notes sort) where
  | exn -> raise exn

let pr_exception ppf exn =
  pr_exception_text ppf exn;
  match exn with
  | Report_toplevel (_, Some where)
  | Contradiction (_, _, _, where) | NoAnswer (_, _, _, where)
  | Changed_program (_, _, where) ->
    pr_alternative_note ppf where
  | _ -> ()

let pr_to_str pr_f e =
  ignore (Format.flush_str_formatter ());
  pr_f Format.str_formatter e;
  Format.flush_str_formatter ()

(** {2 Unification} *)

let connected ?(validate=fun _ -> ()) target (vs, phi) =
  let phi = List.sort (fun a b -> atom_size a - atom_size b) phi in
  (*[* Format.printf "connected: target=%a@ vs=%a@\nphi=%a@\n%!"
    pr_vars (vars_of_list target) pr_vars (vars_of_list vs)
    pr_formula phi; *]*)
  let nodes = List.map
      (function
        | Eqty (TVar _, TVar _, _) as c ->
          let cvs = fvs_atom c in c, cvs, cvs
        | (Eqty (TVar v, t, _) | Eqty (t, TVar v, _)) as c
          when typ_is_type t ->
          c, VarSet.singleton v, fvs_typ t
        | c -> let cvs = fvs_atom c in c, cvs, cvs)
      phi in
  let rec loop acc vs nvs rem =
    let more, rem = List.partition
      (fun (c, ivs, ovs) -> List.exists (flip VarSet.mem ivs) nvs) rem in
    let mvs = List.fold_left VarSet.union VarSet.empty
      (List.map thr3 more) in
    let nvs = VarSet.elements
        (VarSet.diff mvs (VarSet.union vs (vars_of_list nvs))) in
    let acc = List.fold_left
        (fun acc (c,_,_) ->
           let acc' = c::acc in
           try validate acc'; acc'
           with Contradiction _ ->
             (*[* Format.printf "connected-loop: %a incomp. acc=%a@\n%!"
               pr_atom c pr_formula acc; *]*)
             acc)
        acc more in
    (*[* Format.printf "connected-loop: nvs=%a@\nacc=%a@\n%!"
      pr_vars (vars_of_list nvs) pr_formula acc; *]*)
    if nvs = [] then acc
    else loop acc (VarSet.union mvs vs) nvs rem in
  let ans = loop [] VarSet.empty target nodes in
  (*[* Format.printf "connected: target=%a@ vs=%a@ phi=%a@ ans=%a@\n%!"
    pr_vars (vars_of_list target) pr_vars (vars_of_list vs) pr_formula phi
    pr_formula ans; *]*)
  VarSet.elements (VarSet.inter (fvs_formula ans) (vars_of_list vs)),
  ans

(* If [v] is not a [bvs] parameter, the LHS variable has to be
   existential and not upstream (i.e. left of) of any RHS universal
   variable.

   If [v] is a [bvs] parameter, the RHS must not contain a universal
   non-[bvs] variable to the right of all [bvs] variables. Existential
   variables are not constrained: do not need to be same as or to the
   left of [v]. *)
(* FIXME: fail on out-of-scope parameters. *)
let quant_viol q bvs v t =
  let uv = q.uni_v v and bv = VarSet.mem v bvs in
  let npvs = List.filter (fun v-> not (VarSet.mem v bvs))
    (VarSet.elements (fvs_typ t)) in
  let uni_vs =
    List.filter q.uni_v (if bv then npvs else v::npvs) in
  let res =
    (not bv && uv) ||
    List.exists (fun v2 -> q.cmp_v v v2 = Left_of) uni_vs in
  (*[* if res then Format.printf
      "quant_viol: v=%s bv=%b uv=%b v2=%s@\n%!" (var_str v)
      bv uv (if List.exists (fun v2 -> q.cmp_v v v2 = Left_of) uni_vs
             then var_str
                 (List.find (fun v2 -> q.cmp_v v v2 = Left_of) uni_vs)
             else "none"); *]*)
  res  

let registered_notex_vars = Hashtbl.create 32
let register_notex v = Hashtbl.add registered_notex_vars v ()
let is_old_notex v = Hashtbl.mem registered_notex_vars v

(** Separate type sort and number sort constraints,  *)
let unify ?use_quants ?bvs ?(sb=VarMap.empty) ?(on_visit=ignore) q cnj =
  let use_quants, bvs =
    match use_quants, bvs with
    | None, None -> (* assert false *)false, VarSet.empty
    | Some false, None -> false, VarSet.empty
    | Some true, None -> true, VarSet.empty
    | (None | Some true), Some bvs -> true, bvs
    | _ -> assert false in
  (*[* Format.printf "unify: bvs=%a@ cnj=@ %a@\n%!"
    pr_vars bvs pr_formula cnj; *]*)
  let check_quant_viol w t' loc =
         if quant_viol q bvs w t'
         then raise
             (Contradiction (Type_sort, "Quantifier violation",
                             Some (TVar w, t'), loc)) in
  let generation = ref 0 in
  (* Binding [v] rewrites the bindings that mention [v]. The first new
     binding inspects all of [sb] for them. The later ones look them up in an
     index from a variable to the bindings that mention it, for otherwise a
     long conjunction would take quadratic time. The bindings that stay are
     shared with [sb], since a caller may keep many extensions of it. *)
  let users = ref None in
  let add_users w t index =
    VarSet.fold (fun v index ->
        VarMap.update v (function
            | None -> Some (VarSet.singleton w)
            | Some ws -> Some (VarSet.add w ws)) index)
      (fvs_typ t) index in
  let bind sb v t loc =
    if use_quants then check_quant_viol v t loc;
    incr generation;
    let more_sb = VarMap.singleton v (t, loc) in
    let occurs = has_var_typ v in
    let mentions w t = on_visit w; occurs t in
    let rewrite w sb =
      let old, old_loc = VarMap.find w sb in
      let t = subst_typ more_sb old in
      if use_quants then check_quant_viol w t old_loc;
      VarMap.add w (t, old_loc) sb in
    let sb' =
      if !generation = 1 then
        VarMap.fold (fun w (old, _) sb' ->
            if mentions w old then rewrite w sb' else sb') sb sb
      else begin
        let index = match !users with
          | Some index -> index
          | None ->
            VarMap.fold (fun w (t, _) -> on_visit w; add_users w t) sb VarMap.empty in
        let listed =
          Option.value ~default:VarSet.empty (VarMap.find_opt v index) in
        (* A listed binding may have been replaced since by one without [v]. *)
        let rewritten = VarSet.filter (fun w ->
            mentions w (fst (VarMap.find w sb))) listed in
        let sb' = VarSet.fold rewrite rewritten sb in
        users := Some (
            VarSet.fold (fun w -> add_users w (fst (VarMap.find w sb'))) rewritten
              (VarMap.remove v index)
            |> add_users v t);
        sb'
      end in
    VarMap.add v (t, loc) sb' in
  let new_notex, cnj = sep_unsolved cnj in
  let rec aux sb num_cn ord_cn lat_cn = function
    | [] -> sb, num_cn, ord_cn, lat_cn
    | (t1, t2, _, _)::cnj when t1 = t2 ->
      aux sb num_cn ord_cn lat_cn cnj
    | (left, right, loc, fixed)::cnj ->
      (* A caller's substitution need not be idempotent. Only propagate
         a fixed point when both sides were unchanged, and only until
         another child adds a binding. *)
      let t2 = if fixed = !generation then right else subst_typ sb right in
      let t1 = if fixed = !generation then left else subst_typ sb left in
      let fixed = if t1 == left && t2 == right then !generation else -1 in
      match t1, t2 with
      | t1, t2 when t1 = t2 -> aux sb num_cn ord_cn lat_cn cnj
      | Alien (Num_term t1), Alien (Num_term t2) ->
        aux sb (NumDefs.Eq (t1, t2, loc)::num_cn) ord_cn lat_cn cnj
      | (TVar v, Alien (Num_term t)
        | Alien (Num_term t), TVar v) when is_numeric_sort (var_sort v) ->
        aux sb NumDefs.(Eq (Lin (1,1,v), t, loc)::num_cn) ord_cn lat_cn cnj
      | TVar v1, TVar v2
        when is_numeric_sort (var_sort v1) && is_numeric_sort (var_sort v2) ->
        aux sb NumDefs.(Eq (Lin (1,1,v1), Lin (1,1,v2), loc)::num_cn)
          ord_cn lat_cn cnj
      | Alien (Order_term t1), Alien (Order_term t2) ->
        aux sb num_cn (OrderDefs.Eq (t1, t2, loc)::ord_cn) lat_cn cnj
      | (TVar v, Alien (Order_term t)
        | Alien (Order_term t), TVar v) when var_sort v = Order_sort ->
        aux sb num_cn OrderDefs.(Eq (OVar v, t, loc)::ord_cn) lat_cn cnj
      | TVar v1, TVar v2
        when var_sort v1 = Order_sort && var_sort v2 = Order_sort ->
        aux sb num_cn OrderDefs.(Eq (OVar v1, OVar v2, loc)::ord_cn) lat_cn cnj
      | Alien (Lattice_term t1), Alien (Lattice_term t2) ->
        aux sb num_cn ord_cn (LatticeDefs.Eq (t1, t2, loc)::lat_cn) cnj
      | (TVar v, Alien (Lattice_term t)
        | Alien (Lattice_term t), TVar v) when var_sort v = Lattice_sort ->
        aux sb num_cn ord_cn LatticeDefs.(Eq (LVar v, t, loc)::lat_cn) cnj
      | TVar v1, TVar v2
        when var_sort v1 = Lattice_sort && var_sort v2 = Lattice_sort ->
        aux sb num_cn ord_cn LatticeDefs.(Eq (LVar v1, LVar v2, loc)::lat_cn) cnj
      | (Alien _ as t1, t2 | t1, (Alien _ as t2)) ->
        raise
          (Contradiction (Type_sort, "Type sort mismatch",
                          Some (t1, t2), loc))
      | (TVar v1 as t1, (TVar v2 as t2))
        when var_sort v1 <> var_sort v2 ->
        raise
          (Contradiction (Type_sort, "Type sort mismatch",
                          Some (t1, t2), loc))
      | (TVar v as t1), t2 when var_sort v <> Type_sort ->
        raise
          (Contradiction (Type_sort, "Type sort mismatch",
                          Some (t1, t2), loc))
      | ((Fun _ | TCons _) as t2), (TVar v as t1)
        when var_sort v <> Type_sort ->
        raise
          (Contradiction (Type_sort, "Type sort mismatch",
                          Some (t1, t2), loc))
      | (TVar v as tv, (TCons (Extype _, _) as t)
                 | (TCons (Extype _, _) as t), (TVar v as tv))
        when is_old_notex v ->
        raise (Contradiction (Type_sort, "Should not be existential",
                              Some (tv, t), loc))        
      | (TVar v as tv), t when VarSet.mem v (fvs_typ t) ->
        raise (Contradiction (Type_sort, "Occurs check fail",
                              Some (tv, t), loc))
      | ((Fun _ | TCons _) as t), (TVar v as tv)
        when VarSet.mem v (fvs_typ t) ->
        raise (Contradiction (Type_sort, "Occurs check fail",
                              Some (tv, t), loc))
      | (TVar v1, TVar v2) ->
        let v, w = if q.cmp_v v1 v2 = Left_of then v2, v1 else v1, v2 in
        (* A rigid variable can be the representative of an equality. *)
        let v, w =
          if use_quants && quant_viol q bvs v (TVar w) then w, v else v, w in
        aux (bind sb v (TVar w) loc) num_cn ord_cn lat_cn cnj
      | (TVar v, t | t, TVar v) -> aux (bind sb v t loc) num_cn ord_cn lat_cn cnj
      | (TCons (f, f_args) as t1,
                              (TCons (g, g_args) as t2)) when f=g ->
        let more_cnj =
          try List.combine f_args g_args
          with Invalid_argument _ ->
            raise
              (Contradiction (Type_sort, "Type arity mismatch",
                              Some (t1, t2), loc)) in
        aux sb num_cn ord_cn lat_cn
          (List.map (fun (t1,t2) -> t1,t2,loc,fixed) more_cnj @ cnj)
      | Fun (f1, a1), Fun (f2, a2) ->
        let more_cnj = [f1, f2, loc, fixed; a1, a2, loc, fixed] in
        aux sb num_cn ord_cn lat_cn (more_cnj @ cnj)
      | (TCons (f, _) as t1,
                         (TCons (g, _) as t2)) ->
        (*[* Format.printf "unify: mismatch f=%s g=%s@ t1=%a@ t2=%a@\n%!"
          (cns_str f) (cns_str g) pr_ty t1 pr_ty t2; *]*)
        raise
          (Contradiction (Type_sort, "Type mismatch",
                          Some (t1, t2), loc))
      | t1, t2 ->
        (*[* Format.printf "unify: mismatch@ t1=%a@ t2=%a@\n%!"
          pr_ty t1 pr_ty t2; *]*)
        raise
          (Contradiction (Type_sort, "Type mismatch",
                          Some (t1, t2), loc)) in
  let cnj_typ, cnj_num, cnj_ord, cnj_lat =
    aux sb cnj.at_num cnj.at_ord cnj.at_lat cnj.at_typ in
  if new_notex then List.iter
      (function
        | NotEx (t, loc) ->
          (match subst_typ cnj_typ t with
           | TCons (Extype _, _) as st ->
             raise (Contradiction (Type_sort, "Should not be existential",
                                   Some (t, st), loc))        
           | _ -> ())
        | _ -> ()) cnj.at_so;
  {cnj_typ; cnj_num; cnj_ord; cnj_lat; cnj_so=cnj.at_so}

(* The places that disagree in the first type mismatch of [cnj]. [unify] keeps
   for a variable only the place of the equation that binds it. This keeps a
   place for each part of a type. The equations go in the order in which [unify]
   takes them, so the first mismatch is the same. *)
let clashing_places cnj =
  let exception Clash of loc option * loc option in
  let rec resolve sb (t, _ as placed) = match t with
    | TVar v ->
      (match VarMap.find_opt v sb with Some bound -> resolve sb bound | None -> placed)
    | _ -> placed in
  let rec equate sb left right =
    let (t1, loc1 as left) = resolve sb left and (t2, loc2 as right) = resolve sb right in
    match t1, t2 with
    | t1, t2 when t1 = t2 -> sb
    | TVar v, _ when var_sort v = Type_sort -> VarMap.add v right sb
    | _, TVar v when var_sort v = Type_sort -> VarMap.add v left sb
    | (TVar _ | Alien _), _ | _, (TVar _ | Alien _) -> sb
    | TCons (f, ts1), TCons (g, ts2) when f = g && List.length ts1 = List.length ts2 ->
      List.fold_left2 (fun sb t1 t2 -> equate sb (t1, loc1) (t2, loc2)) sb ts1 ts2
    | Fun (a1, r1), Fun (a2, r2) ->
      equate (equate sb (a1, loc1) (a2, loc2)) (r1, loc1) (r2, loc2)
    | _ -> raise (Clash (loc1, loc2)) in
  let place loc = match loc.stated_by with
    | Some use -> use
    | None -> error_span Type_sort loc in
  match List.fold_right (fun atom sb -> match atom with
      | Eqty (t1, t2, loc) ->
        let given sides = if List.mem loc.gives sides then Some loc else None in
        equate sb (t1, given [First; Both]) (t2, given [Second; Both])
      | _ -> sb) cnj VarMap.empty with
  | exception Clash (Some loc1, Some loc2) -> Some (place loc1, place loc2)
  | _ | exception Clash _ -> None

let name_both_places cnj = function
  | Contradiction (Type_sort, ("Type mismatch" as msg), (Some (t1, t2) as types), loc) as exn ->
    let within inner outer =
      outer.beg_pos.pos_cnum <= inner.beg_pos.pos_cnum
      && inner.end_pos.pos_cnum <= outer.end_pos.pos_cnum in
    (match clashing_places cnj with
     | Some (place1, place2)
       when place1 <> dummy_loc && place2 <> dummy_loc
         (* A place around the other one only hands on what is written
            elsewhere, as a function does with the type of its result. *)
         && not (within place1 place2) && not (within place2 place1) ->
       let reason place t =
         let t = Format.asprintf "%a" pr_ty t |> String.split_on_char '\n'
                 |> List.map String.trim |> List.filter ((<>) "") |> String.concat " " in
         (place.beg_pos, place.end_pos),
         "The type has to be " ^ t ^ " because of this." in
       let both = loc_union place1 place2 in
       let today = error_span Type_sort loc in
       let size {beg_pos; end_pos; _} = end_pos.pos_cnum - beg_pos.pos_cnum in
       let {beg_pos; end_pos; _} =
         if size both < size today
         || not (interloc place1 today || interloc place2 today) then both else today in
       let reasons = List.sort compare [reason place1 t1; reason place2 t2] in
       Contradiction (Type_sort, msg, types,
                      {loc with shown = Some {(Option.value loc.shown ~default:loc) with
                                          beg_pos; end_pos; reasons}})
     | _ -> exn)
  | exn -> exn

let solve_retypes ?use_quants ?bvs ~sb q cnj =
  let rec aux sb num_cn ord_cn lat_cn so_cn = function  
    | RetType (TCons _ as t1, t2, loc)::cnj ->
      let res =
        unify ?use_quants ?bvs ~sb q [Eqty (t1, t2, loc)] in
      aux res.cnj_typ (res.cnj_num @ num_cn) (res.cnj_ord @ ord_cn)
        (res.cnj_lat @ lat_cn) (res.cnj_so @ so_cn) cnj
    | RetType (Fun (_, t1), t2, loc)::cnj ->
      aux sb num_cn ord_cn lat_cn so_cn (RetType (t1, t2, loc)::cnj)
    | RetType (TVar _ as t1, t2, loc)::cnj ->
      (match subst_typ sb t1, subst_typ sb t2 with
       | TCons _ as t1, t2 ->
         let res =
           unify ?use_quants ?bvs ~sb q [Eqty (t1, t2, loc)] in
         aux res.cnj_typ (res.cnj_num @ num_cn) (res.cnj_ord @ ord_cn)
           (res.cnj_lat @ lat_cn) (res.cnj_so @ so_cn) cnj
       | Fun (_, t1), t2 ->
         aux sb num_cn ord_cn lat_cn so_cn (RetType (t1, t2, loc)::cnj)
       | TVar _ as t1, t2 ->
         aux sb num_cn ord_cn lat_cn (RetType (t1, t2, loc)::so_cn) cnj
       | t1, t2 ->
         raise (Contradiction
                  (Type_sort, "Return type should be existential",
                   Some (t1, t2), loc)))
    | RetType (t1, t2, loc)::cnj ->
      raise (Contradiction
               (Type_sort, "Return type should be existential",
                Some (t1, t2), loc))
    | a::cnj -> aux sb num_cn ord_cn lat_cn (a::so_cn) cnj
    | [] ->
      {cnj_typ = sb; cnj_num = num_cn; cnj_ord = ord_cn; cnj_lat = lat_cn; cnj_so = so_cn} in
  aux sb [] [] [] [] cnj

let solve ?use_quants ?bvs ?sb q cnj =
  let res = unify ?use_quants ?bvs ?sb q cnj in
  let res' =
    solve_retypes ?use_quants ?bvs ~sb:res.cnj_typ q res.cnj_so in
  {res' with cnj_num = res'.cnj_num @ res.cnj_num;
             cnj_ord = res'.cnj_ord @ res.cnj_ord;
             cnj_lat = res'.cnj_lat @ res.cnj_lat}

let subst_of_cnj ?(elim_uni=false) q cnj =
  let sb, cnj =
    partition_map
      (function
        | Eqty (TVar v, t, lc)
          when (elim_uni || not (q.uni_v v))
            && typ_fits_sort t (var_sort v)
            && VarSet.for_all (fun v2 -> q.cmp_v v v2 <> Left_of)
                 (fvs_typ t) ->
          Left (v,(t,lc))
        | Eqty (t, TVar v, lc)
          when (elim_uni || not (q.uni_v v))
            && typ_fits_sort t (var_sort v)
            && VarSet.for_all (fun v2 -> q.cmp_v v v2 <> Left_of)
                 (fvs_typ t) ->
          Left (v,(t,lc))
        | c -> Right c)
      cnj in
  varmap_of_assoc sb, cnj

let combine_sbs ?use_quants ?bvs q ?(more_phi=[]) sbs =
  unify ?use_quants ?bvs q
      (more_phi @ concat_map to_formula sbs)

let subst_solved ?use_quants ?bvs q sb ~cnj =
  let cnj = List.map
    (fun (v,(t,lc)) -> Eqty (subst_typ sb (TVar v), subst_typ sb t, lc))
    (varmap_to_assoc cnj) in
  unify ?use_quants ?bvs q cnj

let cleanup q vs ans =
  let cmp_v v1 v2 =
    let c1 = List.mem v1 vs and c2 = List.mem v2 vs in
    if c1 && c2 then Same_quant
    else if c1 then Right_of
    else if c2 then Left_of
    else q.cmp_v v1 v2 in
  (* TODO: could use [unify] by treating [vs] as [Downstream] in [q.cmp_v] *)
  let {cnj_typ=clean; cnj_num; cnj_ord; cnj_lat; cnj_so} =
    unify ~use_quants:false {q with cmp_v} (to_formula ans) in
  let sb, ans = VarMap.partition
    (fun x _ -> List.mem x vs) clean in
  assert (cnj_num = []);
  assert (cnj_ord = []);
  assert (cnj_lat = []);
  assert (cnj_so = []);
  let ansvs = fvs_sb ans in
  List.filter (flip VarSet.mem ansvs) vs, ans
  

(** {2 Nice variables} *)

let nice_ans ?sb ?(fvs=VarSet.empty) (vs, phi) =
  let named_vs, vs =
    List.partition (function VNam _ -> true | _ -> false) vs in
  let fvs = VarSet.union fvs (fvs_formula phi) in
  let fvs, sb =
    match sb with
    | None -> fvs, VarMap.empty
    | Some sb -> add_vars (varmap_codom sb) fvs, sb in
  let vs = List.filter
      (fun v -> VarSet.mem v fvs || VarMap.mem v sb) vs in
  let allvs, rn = fold_map
      (fun fvs v ->
         let w = next_var fvs (var_sort v) in
         VarSet.add w fvs, (v, w))
      fvs vs in
  let rvs = List.map snd rn in
  let sb = add_to_varmap rn sb in
  sb, (named_vs @ rvs, hvsubst_formula sb phi)

let package_instances ty =
  let rec collect acc = function
    | TCons (Extype _, _) as t -> if List.mem t acc then acc else t :: acc
    | TCons (_, ts) -> List.fold_left collect acc ts
    | Fun (a, b) -> collect (collect acc a) b
    | TVar _ | Alien _ -> acc in
  collect [] ty

let mentioned_packages (_, phi, ty) =
  let of_typ = typ_fold { (typ_make_fold (@) []) with
                          fold_exty = fun i args -> i :: List.concat args } in
  of_typ ty @ concat_map (function
      | Eqty (t1, t2, _) | RetType (t1, t2, _) | PredVarB (_, t1, t2, _) ->
        of_typ t1 @ of_typ t2
      | PredVarU (_, t, _) | NotEx (t, _) -> of_typ t
      | CFalse _ | A _ -> []) phi

let packages_in_content i =
  match Hashtbl.find_opt sigma (Extype i) with
  | Some (vs, phi, tys, _, _) -> mentioned_packages (vs, phi, TCons (tuple, tys))
  | None -> []

let contains_itself i =
  let rec reach seen j =
    if Ints.mem j seen then seen
    else List.fold_left reach (Ints.add j seen) (packages_in_content j) in
  Ints.mem i (List.fold_left reach Ints.empty (packages_in_content i))

let recursive_package sch =
  let exception Cycle of int in
  (* A package shared by two others is completed, not active, at its second
     mention. *)
  let rec visit active completed i =
    if Ints.mem i active then raise (Cycle i)
    else if Ints.mem i completed then completed
    else
      Ints.add i (List.fold_left (visit (Ints.add i active)) completed
                    (packages_in_content i)) in
  match List.fold_left (visit Ints.empty) Ints.empty (mentioned_packages sch) with
  | _ -> None
  | exception Cycle i -> Some i

(* A published instance uses canonical names fresh for the entire scheme.
   Plain printing keeps the constructor's names unless they capture an argument. *)
let open_package ?avoid args (vs, phi, ty, pvs) =
    let sb =
      if List.length pvs = List.length args then
        varmap_of_assoc (List.map2 (fun v t -> v, (t, dummy_loc)) pvs args)
      else VarMap.empty in
    let evs = VarSet.elements
        (VarSet.diff (vars_of_list vs) (vars_of_list pvs)) in
    (* Substitution into the body of ∃ must keep its binders distinct from
       the free names in the supplied parameters, also in the printed text. *)
    let names vs = VarSet.fold (fun v acc ->
        VarSet.add (VNam (Num_sort, var_str v)) acc) vs VarSet.empty in
    let free = names (fvs_typs args) in
    let reserved = match avoid with
      | None -> VarSet.union free (names (vars_of_list vs))
      | Some scope -> VarSet.union free (names scope) in
    let (_, sb), evs = fold_map (fun (used, sb) v ->
        if Option.is_some avoid || VarSet.mem (VNam (Num_sort, var_str v)) free then
          let name = var_str (next_var used (var_sort v)) in
          let w = VNam (var_sort v, name) in
          (VarSet.add (VNam (Num_sort, name)) used,
           VarMap.add v (TVar w, dummy_loc) sb), w
        else (used, sb), v) (reserved, sb) evs in
    let phi, ty = subst_formula sb phi, subst_typ sb ty in
    let phi = Eqty (ty, ty, dummy_loc)::phi in
    let _, (evs, phi) = nice_ans ?fvs:avoid (evs, phi) in
    let ty, phi = match phi with
      | Eqty (ty, tv, _)::phi -> ty, phi
      | _ -> assert false in
    evs, phi, ty

let package_body (vs, pre, ty) args (ws, guard, fields, _, params) =
  let pvs = List.filter_map (function TVar v -> Some v | _ -> None) params in
  match fields with
  | [payload] when List.length pvs = List.length params &&
                   List.length args = List.length params &&
                   VarSet.cardinal (vars_of_list pvs) = List.length pvs ->
    let avoid = add_vars vs (VarSet.union (fvs_formula pre) (fvs_typ ty)) in
    Some (open_package ~avoid args (ws, guard, payload, pvs))
  | _ -> None

let () = pr_exty :=
  fun (print, views) ppf (i, args) ->
  if contains_itself i then
    (* Only diagnostics show such a package. Its content has no end, so they
       name it. *)
    fprintf ppf "%s%a" (cns_str (Extype i))
      (fun ppf -> function
         | [] | [TCons (CNam "Tuple", [])] -> ()
         | args -> fprintf ppf " (%a)" (pr_sep_list "," (pr_ty_with (print, []))) args) args
  else
    let evs, phi, ty =
      match List.assoc_opt (TCons (Extype i, args)) views with
      | Some body -> body
      | None ->
        let vs, phi, ty, _, pvs = Hashtbl.find sigma (Extype i) in
        let ty = match ty with [ty] -> ty | _ -> assert false in
        open_package args (vs, phi, ty, pvs) in
    (* A package body introduces a new scope. *)
    let pr_conj = print, [] in
    if !show_extypes then fprintf ppf "∃%d:" i else fprintf ppf "∃";
    (* DOT binds more tightly than ARROW in the source grammar. *)
    if phi = [] then
      fprintf ppf "%a.%a"
        (pr_sep_list "," pr_tyvar) evs (pr_fun_ty pr_conj) ty
    else
      fprintf ppf "%a[%a].%a"
        (pr_sep_list "," pr_tyvar) evs
        (pr_formula_with pr_conj) phi (pr_fun_ty pr_conj) ty

(** {2 Globals} *)

let fresh_var_id = ref 0

let fresh_typ_var () =
  incr fresh_var_id; VId (Type_sort, !fresh_var_id)  

let fresh_num_var () =
  incr fresh_var_id; VId (Num_sort, !fresh_var_id)  

let fresh_var s =
  incr fresh_var_id; VId (s, !fresh_var_id)  

let freshen_var v =
  incr fresh_var_id; VId (var_sort v, !fresh_var_id)  

let preserving_fresh_ids f =
  let saved = !fresh_var_id in
  Fun.protect ~finally:(fun () -> fresh_var_id := saved) f

let save_fresh_names () =
  let fresh_var = !fresh_var_id and predvar = !predvar_id in
  let restore_chi = Aux.save_hashtbl ex_type_chi
  and restore_notex = Aux.save_hashtbl registered_notex_vars in
  fun () ->
    fresh_var_id := fresh_var;
    predvar_id := predvar;
    restore_chi ();
    restore_notex ()

let parser_more_items = ref []
let parser_typ_constrs = Hashtbl.create 15
let parser_val_constrs = Hashtbl.create 31
let parser_context : struct_item list ref = ref []
let parser_last_typ = ref 0
let parser_last_num = ref 0

let declare_package (vs, phi, ty, params) loc =
  let id = incr extype_id; !extype_id in
  assert (not (List.mem_assoc id !all_ex_types));
  let name = Extype id in
  let declaration = TypConstr (None, name, List.map var_sort params, None, loc) in
  let constructor = ValConstr (None, name, vs, phi, [ty], name, params, loc) in
  parser_more_items := constructor :: declaration :: !parser_more_items;
  all_ex_types := (id, loc) :: !all_ex_types;
  Hashtbl.add sigma name (vs, phi, [ty], name, params);
  id

let rec copy_packages copies loc ty =
  let copy id = match Hashtbl.find_opt copies id with
    | Some id -> id
    | None ->
      let vs, phi, args, _, params = Hashtbl.find sigma (Extype id) in
      let of_type = copy_packages copies loc in
      let arg = match args with [ty] -> of_type ty | _ -> assert false in
      let phi = List.map (function
          | Eqty (t1, t2, lc) -> Eqty (of_type t1, of_type t2, lc)
          | atom -> atom) phi in
      let fresh = declare_package (vs, phi, arg, params) loc in
      Hashtbl.add copies id fresh;
      fresh in
  typ_map {typ_id_map with map_exty = fun id args -> TCons (Extype (copy id), args)} ty

let ty_unit = TCons (tuple, [])
let ty_string = TCons (stringtype, [])

let builtin_gamma = [
  (let a = VNam (Type_sort, "a") in let va = TVar a in
   builtin_progseq, ([a], [], Fun (ty_unit, Fun (va, va))));
]

let reset_user_constructors () =
  let named =
    Hashtbl.fold (fun k _ acc -> match k with
        | CNam _ | Record _ -> k :: acc
        | Extype _ -> acc)
      sigma [] in
  List.iter (Aux.hashtbl_remove_all sigma) named;
  Hashtbl.replace sigma (CNam "True") ([], [], [], booltype, []);
  Hashtbl.replace sigma (CNam "False") ([], [], [], booltype, [])

let setup_builtins () =
  reset_user_constructors ()

let () = setup_builtins ()

let reset_state () =
  extype_id := 0; all_ex_types := [];
  predvar_id := 0; Hashtbl.clear sigma; Hashtbl.clear ex_type_chi;
  fresh_var_id := 0;
  parser_more_items := [];
  Hashtbl.clear parser_typ_constrs;
  Hashtbl.clear parser_val_constrs;
  parser_context := [];
  Hashtbl.clear registered_notex_vars;
  parser_last_typ := 0;
  parser_last_num := 0;
  OrderDefs.reset_order ();
  LatticeDefs.reset_lattice ();
  setup_builtins ()
