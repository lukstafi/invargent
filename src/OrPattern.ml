open Defs
open Terms

(* [refused] says why OCaml cannot write a pattern, where [pat] no longer shows it. *)
type alternative_pat = {
  pat : pat;
  chosen : span list;
  refused : (string * loc) option;
}
type t = alternative_pat list

let max_clauses = 256

let too_many loc =
  raise (Report_toplevel
           (Printf.sprintf
              "This or-pattern makes its clause stand for more than %d clauses. \
               Write some of its alternatives as clauses of their own, or use _"
              max_clauses, Some loc))

let plain pat = [{ pat; chosen = []; refused = None }]
let has_choice = function [_] -> false | _ -> true

(* The alternatives of one side bind the same variables already. *)
let bound = function
  | { pat; _ } :: _ -> Aux.Strings.of_list (pat_vars [] pat)
  | [] -> assert false

let choice (side1, loc1) (side2, loc2) =
  let vars1 = bound side1 and vars2 = bound side2 in
  let refuse vars verb =
    raise (Report_toplevel
             (Printf.sprintf
                "The alternatives of an or-pattern must bind the same variables. \
                 This one %s %s" verb (String.concat ", " (Aux.Strings.elements vars)),
              Some loc2)) in
  let missing = Aux.Strings.diff vars1 vars2 and extra = Aux.Strings.diff vars2 vars1 in
  if not (Aux.Strings.is_empty missing) then refuse missing "does not bind";
  if not (Aux.Strings.is_empty extra) then refuse extra "also binds";
  if List.length side1 + List.length side2 > max_clauses then
    too_many (loc_union loc1 loc2);
  (* A side that holds a choice of its own is told apart by that one. *)
  let choose loc = List.map (fun alt ->
      if alt.chosen = [] then { alt with chosen = [loc.beg_pos, loc.end_pos] } else alt) in
  choose loc1 side1 @ choose loc2 side2

(* The first argument varies slowest, as in OCaml. *)
let product args loc =
  ignore (List.fold_left (fun n arg ->
      let n = n * List.length arg in
      if n > max_clauses then too_many loc else n) 1 args);
  List.fold_right (fun arg rows ->
      List.concat_map (fun alt -> List.map (fun row -> alt :: row) rows) arg)
    args [[]]

let combine make args loc =
  List.map (fun row -> {
        pat = make (List.map (fun alt -> alt.pat) row);
        chosen = List.concat_map (fun alt -> alt.chosen) row;
        refused = List.find_map (fun alt -> alt.refused) row;
      }) (product args loc)

let tuple args loc = combine (fun pats -> PCons (tuple, pats, loc)) args loc

let record fields loc =
  combine (fun pats -> Records.pattern (List.map2 (fun (label, _) p -> label, p) fields pats) loc)
    (List.map snd fields) loc

let alias p1 (p2, loc2) loc =
  let p2 = match p2 with
    | [_] -> p2
    | _ ->
      let refused = Some (only_name_after_as, loc2) in
      List.map (fun alt -> { alt with refused }) p2 in
  combine (function [p1; p2] -> PAnd (p1, p2, loc) | _ -> assert false) [p1; p2] loc

let constructor ~unary name arg loc =
  List.map (fun alt ->
      match alt.pat with
      | PCons (CNam "Tuple", args, _) when not unary ->
        (* No argument is left to show which side was taken. *)
        let chosen = if args = [] && alt.chosen <> []
          then [loc.beg_pos, loc.end_pos] else alt.chosen in
        { alt with pat = PCons (CNam name, args, loc); chosen }
      | pat -> { alt with pat = PCons (CNam name, [pat], loc) }) arg

(* The leftmost binder that repeats an earlier one. *)
let rebinder { pat; _ } =
  let exception Rebound of string * loc in
  let rec bind seen = function
    | Zero _ | One _ -> seen
    | PVar (x, loc) ->
      if Aux.Strings.mem x seen then raise (Rebound (x, loc));
      Aux.Strings.add x seen
    | PAnd (p1, p2, _) -> bind (bind seen p1) p2
    | PCons (_, args, _) -> List.fold_left bind seen args in
  match bind Aux.Strings.empty pat with
  | _ -> None
  | exception Rebound (x, loc) -> Some (x, loc)

(* Only for a whole pattern: a part cannot tell that its first binder of a
   variable is the second one of the pattern. The alternatives can repeat a
   variable at different places, and the first place in the source is named. *)
let refuse_rebinding p =
  let place (_, loc) = loc.beg_pos.Lexing.pos_cnum in
  match List.sort (fun a b -> compare (place a) (place b)) (List.filter_map rebinder p) with
  | [] -> ()
  | (x, loc) :: _ ->
    raise (Report_toplevel
             (Printf.sprintf
                "This pattern binds %s twice. A pattern can bind a variable only once"
                x, Some loc))

let single p loc = match p with
  | [{ pat; _ }] -> refuse_rebinding p; pat
  | _ ->
    raise (Report_toplevel
             ("Syntax error: an or-pattern is allowed only in the clauses of match, \
               ematch, function and efunction", Some loc))

(* A clause without an or-pattern is left to [OCaml.refuse_unwritable], since the
   export can drop it. *)
let refuse_unwritable { pat; refused; _ } =
  let refused = if refused = None then unwritable_pat pat else refused in
  Option.iter (fun (what, loc) ->
      raise (Report_toplevel
               ("Syntax error: a clause with an or-pattern cannot " ^ what, Some loc)))
    refused

let rec clause_count e =
  let count = ref (match e with
      | Lam (_, cls, _) | ExLam (_, cls, _) -> List.length cls
      | _ -> 0) in
  ignore (map_subexprs (fun e -> count := !count + clause_count e; e) e);
  !count

(* [fresh] tells to give each inner [efunction] and each written existential a
   package type of its own. The patterns are rebuilt in any case: package
   openings are keyed by them. *)
let copy_clause ~fresh alternative (pat, guards, body) =
  let at = in_alternative alternative in
  let packages = Hashtbl.create 4 in
  let written (w : written_scheme) loc =
    if not fresh then w else
      let copy = copy_packages packages (at loc) in
      let vs, phi, ty = w.scheme in
      let phi = List.map (function
          | Eqty (t1, t2, loc) -> Eqty (copy t1, copy t2, loc)
          | atom -> atom) phi in
      { w with scheme = vs, phi, copy ty } in
  let rec pattern = function
    | Zero loc -> Zero (at loc)
    | One loc -> One (at loc)
    | PVar (x, loc) -> PVar (x, at loc)
    | PAnd (p1, p2, loc) -> PAnd (pattern p1, pattern p2, at loc)
    | PCons (k, args, loc) -> PCons (k, List.map pattern args, at loc) in
  let request = function
    | (Fill | Guard _) as req -> req
    | Cases whole -> Cases (at whole)
    | Field_split (x, binder, arm, guard) ->
      Field_split (x, at binder, at arm, Option.map at guard) in
  let rec clause (p, guards, body) =
    pattern p, List.map (map_guard expr) guards, expr body
  and expr : uexpr -> uexpr = function
    | Var (x, loc) -> Var (x, at loc)
    | Arith (op, loc) -> Arith (map_arith expr op, at loc)
    | String (s, loc) -> String (s, at loc)
    | Cons (k, args, loc) -> Cons (k, List.map expr args, at loc)
    | App (a, b, loc) -> App (expr a, expr b, at loc)
    | Lam (ann, cls, loc) -> Lam (ann, List.map clause cls, at loc)
    | ExLam (k, cls, loc) ->
      let k = if fresh then (incr extype_id; !extype_id) else k in
      ExLam (k, List.map clause cls, at loc)
    | Letrec (docu, scheme, x, a, b, loc) ->
      let scheme = Option.map (fun w -> written w loc) scheme in
      Letrec (docu, scheme, x, expr a, expr b, at loc)
    | Letin (docu, p, a, b, loc) -> Letin (docu, pattern p, expr a, expr b, at loc)
    | AssertFalse loc -> AssertFalse (at loc)
    | Hole (req, loc) -> Hole (request req, at loc)
    | RuntimeFailure (a, loc) -> RuntimeFailure (expr a, at loc)
    | AssertLeq (a, b, c, loc) -> AssertLeq (expr a, expr b, expr c, at loc)
    | AssertEqty (a, b, c, loc) -> AssertEqty (expr a, expr b, expr c, at loc) in
  clause (pat, guards, body)

let clauses p guards body loc =
  refuse_rebinding p;
  match p with
  | [{ pat; _ }] -> [pat, guards, body]
  | _ ->
    List.iter refuse_unwritable p;
    let count = List.length p in
    let inner = List.fold_left (fun n e -> n + clause_count e)
        (clause_count body) (guard_operands guards) in
    if count * (1 + inner) > max_clauses then too_many loc;
    List.mapi (fun i { pat; chosen; _ } ->
        copy_clause ~fresh:(i > 0)
          { clause = loc.beg_pos, loc.end_pos; index = i + 1; chosen }
          (pat, guards, body)) p
