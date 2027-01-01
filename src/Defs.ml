(** Definitions indispensable in every sort for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)
let nodeadcode = ref true
let force_nodeadcode = ref false
let deadcode_flag = ref false
let term_abd_timeout_flag = ref false
let term_abd_fail_flag = ref false
let num_abd_timeout_flag = ref false
let num_abd_candidates_flag = ref false
let num_abd_fail_flag = ref false
let order_abd_timeout_flag = ref false
let order_abd_fail_flag = ref false
let iter_timeout_flag = ref false
let unfinished_postcond_flag = ref false
let unmet_postcond_flag = ref []

type solver_flags = {
  deadcode : bool;
  term_timeout : bool;
  term_fail : bool;
  num_timeout : bool;
  num_candidates : bool;
  num_fail : bool;
  order_timeout : bool;
  order_fail : bool;
  iter_timeout : bool;
  unfinished_postcond : bool;
  unmet_postcond : string list;
}

let empty_solver_flags = {
  deadcode = false;
  term_timeout = false;
  term_fail = false;
  num_timeout = false;
  num_candidates = false;
  num_fail = false;
  order_timeout = false;
  order_fail = false;
  iter_timeout = false;
  unfinished_postcond = false;
  unmet_postcond = [];
}

let save_solver_flags () = {
  deadcode = !deadcode_flag;
  term_timeout = !term_abd_timeout_flag;
  term_fail = !term_abd_fail_flag;
  num_timeout = !num_abd_timeout_flag;
  num_candidates = !num_abd_candidates_flag;
  num_fail = !num_abd_fail_flag;
  order_timeout = !order_abd_timeout_flag;
  order_fail = !order_abd_fail_flag;
  iter_timeout = !iter_timeout_flag;
  unfinished_postcond = !unfinished_postcond_flag;
  unmet_postcond = !unmet_postcond_flag;
}

let restore_solver_flags f =
  deadcode_flag := f.deadcode;
  term_abd_timeout_flag := f.term_timeout;
  term_abd_fail_flag := f.term_fail;
  num_abd_timeout_flag := f.num_timeout;
  num_abd_candidates_flag := f.num_candidates;
  num_abd_fail_flag := f.num_fail;
  order_abd_timeout_flag := f.order_timeout;
  order_abd_fail_flag := f.order_fail;
  iter_timeout_flag := f.iter_timeout;
  unfinished_postcond_flag := f.unfinished_postcond;
  unmet_postcond_flag := f.unmet_postcond

let clear_solver_flags () = restore_solver_flags empty_solver_flags

let clear_abduction_flags () =
  restore_solver_flags
    { empty_solver_flags with
      iter_timeout = !iter_timeout_flag;
      unfinished_postcond = !unfinished_postcond_flag;
      unmet_postcond = !unmet_postcond_flag }

let clear_num_abd_flags () =
  num_abd_timeout_flag := false;
  num_abd_candidates_flag := false;
  num_abd_fail_flag := false

let guess_from_postcond = ref true

open Lexing
open Aux

type span = position * position
type guard_kind =
  | Callee_guard | Constructor_constraint | Record_constraint | Existential_constraint
  | Datatype_invariant
type alternative = {
  clause : span;
  index : int;
  chosen : span list;
}
type given = First | Second | Both | Neither
type clash = {
  needed : span list;
  bound : span list;
}
type loc = {
  beg_pos : position;
  end_pos : position;
  call_guards : (span * span option * guard_kind) list;
  shown : loc option;
  stated_by : loc option;
  generated : bool;
  invariant_of : (string * span) option;
  gives : given;
  alternatives : alternative list;
  reasons : (span * string) list;
  clash : clash option;
}

let make_loc beg_pos end_pos =
  {beg_pos; end_pos; call_guards = []; shown = None; stated_by = None;
   generated = false; invariant_of = None; gives = First; alternatives = [];
   reasons = []; clash = None}
let dummy_loc = make_loc dummy_pos dummy_pos
let same_loc loc1 loc2 =
  let compared loc =
    {loc with shown = None; stated_by = None; generated = false; invariant_of = None;
     gives = First; reasons = []; clash = None} in
  compared loc1 = compared loc2

let written_loc loc =
  match loc.alternatives with [] -> loc | _ -> {loc with alternatives = []}

let in_alternative alternative loc =
  if loc = dummy_loc then loc
  else {loc with alternatives = alternative :: loc.alternatives}

let own_alternative ~within loc =
  let rec last outer path = match outer, path with
    | [], [alternative] -> Some alternative
    | a :: outer, b :: path when a = b -> last outer path
    | _ -> None in
  last within.alternatives loc.alternatives

(* A constraint of one copy often meets one from outside the or-pattern. The
   conflict still belongs to the copy. One of two copies belongs to neither. *)
let rec join_alternatives path1 path2 = match path1, path2 with
  | [], path | path, [] -> path
  | a :: path1, b :: path2 when a = b -> a :: join_alternatives path1 path2
  | _ -> []

let at_guard_use ?(kind = Callee_guard) call guard =
  let use = call.beg_pos, call.end_pos in
  let origin = if guard = dummy_loc then None else Some (guard.beg_pos, guard.end_pos) in
  let loc = if origin = None then call else guard in
  {loc with call_guards = [use, origin, kind]; gives = Both; alternatives = call.alternatives}

exception Report_toplevel of string * loc option
exception Internal_inference_error of string * loc * Printexc.raw_backtrace
exception Changed_program of string * string * loc
exception Attempt_timeout

let min_pos p1 p2 =
  if p1.pos_cnum <> -1 && p1.pos_cnum < p2.pos_cnum then p1 else p2
let max_pos p1 p2 =
  if p2.pos_cnum < p1.pos_cnum then p1 else p2
let loc_union ?loc loc1 loc2 =
  match loc with
    | Some loc -> loc
    | None ->
      if loc1 = dummy_loc then loc2
      else if loc2 = dummy_loc then loc1
      else
        (* Span tests in the solver still see all contributing source. *)
	{beg_pos = min_pos loc1.beg_pos loc2.beg_pos;
	 end_pos = max_pos loc1.end_pos loc2.end_pos;
         call_guards = union_merge compare (fun guard _ -> guard)
             loc1.call_guards loc2.call_guards;
         shown = None; stated_by = None; generated = false;
         invariant_of = (match loc1.invariant_of, loc2.invariant_of with
             | Some (a, (beg_a, end_a)), Some (b, (beg_b, end_b)) when a = b ->
               Some (a, (min beg_a beg_b, max end_a end_b))
             (* The invariant does not give the whole of this constraint. *)
             | _ -> None);
         alternatives = join_alternatives loc1.alternatives loc2.alternatives;
         gives = First; reasons = []; clash = None}
let loc_tighter loc1 loc2 =
  if loc1.end_pos.pos_cnum - loc1.beg_pos.pos_cnum <
    loc2.end_pos.pos_cnum - loc2.beg_pos.pos_cnum &&
    loc1.beg_pos.pos_cnum <> -1
  then loc1 else loc2
let interloc loc1 loc2 =
  not (loc1.end_pos.pos_cnum < loc2.beg_pos.pos_cnum ||
         loc1.beg_pos.pos_cnum > loc2.end_pos.pos_cnum)

type sort = Int_sort | Num_sort | Type_sort | Order_sort | Lattice_sort

let sort_str = function
  | Int_sort -> "int"
  | Num_sort -> "num"
  | Type_sort -> "type"
  | Order_sort -> "order"
  | Lattice_sort -> "lattice"


let is_numeric_sort = function
  | Int_sort | Num_sort -> true
  | Type_sort | Order_sort | Lattice_sort -> false

let subsort actual expected =
  actual = expected || (actual = Int_sort && expected = Num_sort)

let all_sorts = [Type_sort; Int_sort; Num_sort; Order_sort; Lattice_sort]

let var_letters = function
  | Type_sort -> "abcrst"
  | Int_sort -> "nkijml"
  | Num_sort -> "xyzw"
  | Order_sort -> "opq"
  | Lattice_sort -> "efgh"

(** Type variables remember the sort selected by their first letter. *)
type var_name =
| VNam of sort * string
| VId of sort * int

let delta = VId (Type_sort, -1)
let delta' = VId (Type_sort, -2)

let var_sort = function VNam (s,_) -> s | VId (s,_) -> s
let var_str = function
  | VNam (_,v) -> v
  | VId _ as d when d = delta -> "δ"
  | VId _ as d when d = delta' -> "δ'"
  | VId (s, i) ->
    let letter = match s with
      | Int_sort -> 'n'
      | Num_sort -> 'x'
      | Type_sort -> 't'
      | Order_sort -> 'o'
      | Lattice_sort -> 'e' in
    Char.escaped letter ^ string_of_int i

module VarSet =
    Set.Make (struct type t = var_name let compare = Stdlib.compare end)
let vars_of_list l =
  List.fold_right VarSet.add l VarSet.empty
let add_vars l vs =
  List.fold_right VarSet.add l vs
let no_vs = VarSet.empty
let vars_of_map f l =
  List.fold_left (fun acc x -> VarSet.union acc (f x)) VarSet.empty l
let var_subset vs1 vs2 =
  VarSet.for_all (fun v -> VarSet.mem v vs2) vs1

module VarMap =
  Map.Make (struct type t = var_name let compare = Stdlib.compare end)
let varmap_of_assoc l =
  List.fold_right (uncurry VarMap.add) l VarMap.empty
let varmap_to_assoc l =
  VarMap.fold (fun v e acc -> (v, e)::acc) l []
let add_to_varmap l vs =
  List.fold_right (uncurry VarMap.add) l vs
let add_map_to_varmap f l vs =
  List.fold_right (uncurry VarMap.add % f) l vs
let empty_vmap = VarMap.empty
let concat_varmap f vmap =
  VarMap.fold
    (fun v x acc -> List.rev_append (f v x) acc) vmap []
let varmap_merge sb1 sb2 =
  VarMap.merge
    (fun _ -> function Some _ as sv1 -> fun _ -> sv1
                     | None -> fun sv2 -> sv2)
    sb1 sb2
let varmap_concat sbs =
  List.fold_left varmap_merge VarMap.empty sbs
let varmap_domain sb =
  VarMap.fold (fun v _ vs -> VarSet.add v vs) sb VarSet.empty
let varmap_codom sb =
  VarMap.fold (fun _ e acc -> e::acc) sb []

(** {2 Quantification} *)

type var_scope =
| Left_of | Same_params | Same_quant | Right_of

type quant_ops = {
  cmp_v : var_name -> var_name -> var_scope;
  uni_v : var_name -> bool;
  same_as : var_name -> var_name -> unit;
  checkpoint : unit -> unit -> unit;
  upward_of : var_name -> var_name -> bool;
  b_renaming : var_name -> var_name VarMap.t;
}

let empty_q = {
  cmp_v = (fun _ _ -> Same_quant);
  uni_v = (fun _ -> false);
  same_as = (fun _ _ -> ());
  checkpoint = (fun () () -> ());
  upward_of = (fun _ _ -> false);
  b_renaming = (fun _ -> VarMap.empty);
}
  

let var_scope_str = function
| Left_of -> "left_of"
| Same_quant -> "same_quant"
| Same_params -> "same_params"
| Right_of -> "right_of"


exception Omit
(* Linearization of quantifiers is a problem here because we want "<>
   Incomparable" (before prenexization) rather than "<> Same_quant". *)
let crosses_xparams ~cmp_v ~bvs cvs =
  try
    let pvs = List.filter
        (fun v -> VarSet.mem v bvs) (VarSet.elements cvs) in
    triangle_iter
      (* Same_params is OK. *)
      (fun v1 v2 -> if cmp_v v1 v2 = Same_quant then raise Omit)
      pvs;
    false
  with Omit -> true


(** {2 Printing} *)
let current_file_name = ref ""

open Format

let pr_loc_span ppf loc =
  let clbeg = loc.beg_pos.pos_cnum - loc.beg_pos.pos_bol in
  if loc.end_pos.pos_lnum > loc.beg_pos.pos_lnum then
    fprintf ppf "lines %d-%d, characters %d-%d"
      loc.beg_pos.pos_lnum loc.end_pos.pos_lnum clbeg
      (loc.end_pos.pos_cnum - loc.end_pos.pos_bol)
  else
    fprintf ppf "line %d, characters %d-%d"
      loc.beg_pos.pos_lnum clbeg
      (clbeg + (loc.end_pos.pos_cnum - loc.beg_pos.pos_cnum))

let pr_loc_long ppf loc =
  (* Keep the location on one unbreakable line so editors and compile modes
     parse it even when the file path exceeds the formatter margin (#478). *)
  if loc = dummy_loc then fprintf ppf "{no loc}" else
    let fname =
      if loc.beg_pos.pos_fname <> "" then loc.beg_pos.pos_fname
      else !current_file_name in
    fprintf ppf "File \"%s\", %a:" fname pr_loc_span loc

let guard_calls loc =
  List.sort_uniq compare (List.map (fun (call, _, _) -> call) loc.call_guards)

(* Nested calls with the same guard, as in a list written with constructors,
   say the same thing, so only the outermost of them counts. *)
let outermost_calls loc =
  let within (beg_pos, end_pos as inner) (beg_pos', end_pos' as outer) =
    inner <> outer && beg_pos'.pos_cnum <= beg_pos.pos_cnum
    && end_pos.pos_cnum <= end_pos'.pos_cnum in
  List.sort_uniq compare (List.filter_map (fun (call, origin, kind) ->
      if origin <> None && List.exists (fun (call', origin', _) ->
          origin' = origin && within call call') loc.call_guards
      then None else Some (call, kind)) loc.call_guards)

let displayed loc = Option.value loc.shown ~default:loc

let error_span sort loc =
  let loc = displayed loc in
  match guard_calls loc with
  | [] -> loc
  | _ when loc.reasons <> [] -> loc
  | [beg_pos, end_pos] -> make_loc beg_pos end_pos
  (* The search for types also stops without an answer. The calls in what is
     left then say nothing about the cause. *)
  | _ when sort = Type_sort -> loc
  | _ ->
    match List.sort_uniq compare (List.map fst (outermost_calls loc)) with
    | [beg_pos, end_pos] -> make_loc beg_pos end_pos
    | calls ->
      (* The guard of a call is located at the callee's declaration, so an end of
         [loc] that comes from there says nothing about the calls. The union has
         then lost where a constraint of the definition's own starts, and the
         span covers the calls alone on that side. *)
      let origins = List.filter_map (fun (_, origin, _) -> origin) loc.call_guards in
      let own pos place =
        not (List.exists (fun origin -> place origin = pos) origins) in
      let {beg_pos; end_pos; _} =
        List.fold_left (fun where (beg_pos, end_pos) ->
            loc_union where (make_loc beg_pos end_pos)) dummy_loc calls in
      make_loc
        (if own loc.beg_pos fst then min_pos loc.beg_pos beg_pos else beg_pos)
        (if own loc.end_pos snd then max_pos loc.end_pos end_pos else end_pos)

let pr_error_loc sort ppf loc = pr_loc_long ppf (error_span sort loc)

let use_note = function
  | Callee_guard -> "A guard is required at this call."
  | Constructor_constraint -> "This constructor's constraint applies here."
  | Record_constraint -> "This record's constraint applies here."
  | Existential_constraint -> "This existential type's constraint applies here."
  | Datatype_invariant -> "This datatype's invariant applies here."

let origin_note = function
  | Callee_guard -> "Callee guard originates here."
  | Constructor_constraint -> "The constructor declares this constraint here."
  | Record_constraint -> "The record declares this constraint here."
  | Existential_constraint -> "The existential type declares this constraint here."
  | Datatype_invariant -> "The datatype declares this invariant here."

let pr_guard_notes sort ppf loc =
  let where = error_span sort loc in
  let loc = displayed loc in
  let print note ((beg_pos, end_pos), kind) =
    fprintf ppf "%a@\nNote: %s@\n"
      pr_loc_long (make_loc beg_pos end_pos) (note kind) in
  let calls = List.filter (fun (call, _) -> not (List.mem_assoc call loc.reasons))
      (outermost_calls loc) in
  (* A branch can include guards from calls that would succeed alone. *)
  if List.exists (fun ((beg_pos, end_pos), _) -> make_loc beg_pos end_pos <> where) calls
  then List.iter (print use_note) calls;
  List.iter (print origin_note)
    (List.sort_uniq compare (List.filter_map (fun (_, origin, kind) ->
         Option.map (fun origin -> origin, kind) origin) loc.call_guards));
  List.iter (fun ((beg_pos, end_pos), note) ->
      fprintf ppf "%a@\nNote: %s@\n" pr_loc_long (make_loc beg_pos end_pos) note)
    loc.reasons

let pr_loc ppf loc = pr_loc_long ppf loc

let pr_alternatives pr_place ppf loc =
  let spans = List.concat_map (fun a -> a.chosen) loc.alternatives in
  pp_print_string ppf
    (if List.compare_length_with spans 1 = 0 then "alternative at " else "alternatives at ");
  pp_print_list ~pp_sep:(fun ppf () -> pp_print_string ppf ", ") (fun ppf (beg_pos, end_pos) ->
      pr_place ppf (make_loc beg_pos end_pos)) ppf spans

let merge_copies ~loc ~key results =
  (* For each copied place, its keys, each with the copies that have it. *)
  let places = Hashtbl.create 8 in
  let merged = List.filter_map (fun x ->
      let x_loc = loc x in
      if x_loc.alternatives = [] then Some (x, None)
      else
        let place = written_loc x_loc in
        let keys = match Hashtbl.find_opt places place with
          | Some keys -> keys
          | None -> let keys = ref [] in Hashtbl.add places place keys; keys in
        let x_key = key x in
        match List.assoc_opt x_key !keys with
        | Some copies -> copies := x_loc :: !copies; None
        | None ->
          let copies = ref [x_loc] in
          keys := (x_key, copies) :: !keys;
          Some (x, Some (keys, copies))) results in
  List.map (function
      | x, Some ({contents = _ :: _ :: _}, copies) -> x, List.rev !copies
      | x, _ -> x, []) merged

let pr_alternative_note ppf loc =
  if loc.alternatives <> [] then
    fprintf ppf "Note: this is for the or-pattern's %a.@\n" (pr_alternatives pr_loc_span) loc

let pr_tyvar ppf v = pp_print_string ppf (var_str v)

let pr_vars ppf vs =
  pr_sep_list "," pr_tyvar ppf (VarSet.elements vs)
