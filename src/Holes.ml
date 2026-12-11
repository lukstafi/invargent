(** Reports for typed holes (#432).

    A hole [?] is typed as [assert false] is, without its contradiction.
    Inference records what it saw at each hole and resolves it with the
    committed answer; this module only holds the result and prints it, as
    text for a person and as JSON keyed by source range for an editor or a
    model. The checker never refers to it: a program with a hole is
    refused there, and it is never exported to OCaml. *)

open Defs
open Terms

type status =
  | Goal
    (** Inference reached the hole and the committed answer typed it. *)
  | Unreached
    (** Typing skipped the code that holds the hole, such as the
        continuation of a [let] over [assert false]. *)
  | Unsolved
    (** Inference did not finish the definition that holds the hole: it
        failed there, or stopped at an earlier definition. *)
  | Unavailable of string
    (** Reaching the hole succeeded, but resolving its report failed. *)

type binding = {
  name : string;
  scheme : typ_scheme;
  local : bool;
  (** Bound inside the definition that holds the hole, rather than by an
      earlier definition or declaration. *)
}

type replacement = {
  rep_start : Lexing.position;
  rep_end : Lexing.position;
  rep_text : string;
}

type split_arm =
  | Impossible
    (** The constructor's premises contradict the context, so the arm is
        [assert false]. *)
  | Open of report
    (** The arm is reachable and holds a hole report for its body. *)

and split = {
  scrutinee : typ;
  whole : loc;
  arms : (pat * split_arm) list;
  reason : string option;
  (** Present when [arms] is empty, explaining why the scrutinee was not
      split. *)
}

and report = {
  loc : loc;
  item : string;
  item_scheme : typ_scheme option;
  status : status;
  goal : typ option;
  any_type : bool;
  (** Nothing constrains the goal: it is a variable that no written scheme
      quantifies and that no premise, requirement or local binding
      mentions. *)
  given : formula;
  (** What holds on entry to the hole: the written precondition, the facts
      of the enclosing patterns, the comparisons of the guards that passed,
      and what the enclosing [let]s bound. *)
  requires : formula;
  (** What the constructor applications and calls whose arguments hold the
      hole assert about its value. *)
  bindings : binding list;
  split : split option;
  (** Present for [match e with ?] and [ematch e with ?]. *)
}

(** One source range, one report, in source order. *)
let compare_reports r1 r2 =
  compare (r1.loc.beg_pos.Lexing.pos_cnum, r1.loc.end_pos.Lexing.pos_cnum)
    (r2.loc.beg_pos.Lexing.pos_cnum, r2.loc.end_pos.Lexing.pos_cnum)

let one_line pr x =
  let buf = Buffer.create 80 in
  let ppf = Format.formatter_of_buffer buf in
  (* [Format] ignores a margin past its own infinity. *)
  Format.pp_set_margin ppf 1_000_000;
  Format.pp_set_max_indent ppf 999_999;
  pr ppf x;
  Format.pp_print_flush ppf ();
  (* Some printers force a break; a report keeps one value per line. *)
  String.concat " " (List.filter (( <> ) "")
                       (List.map String.trim
                          (String.split_on_char '\n' (Buffer.contents buf))))

let atoms_str phi = List.map (one_line pr_atom) phi

let goal_str r = match r.status, r.goal with
  | Unreached, _ -> "unreached: typing skipped this code"
  | Unsolved, _ -> "unsolved: inference did not finish this definition"
  | Unavailable msg, _ -> "unavailable: " ^ msg
  | Goal, _ when r.any_type -> "any type"
  | Goal, Some ty -> one_line pr_ty ty
  | Goal, None -> "unknown"

let arm_line (pat, arm) =
  let rhs = match arm with Impossible -> "assert false" | Open _ -> "?" in
  "| " ^ one_line pr_pat pat ^ " -> " ^ rhs

let ends_with_space s =
  let n = String.length s in
  n > 0 && match s.[n - 1] with ' ' | '\t' | '\n' | '\r' -> true | _ -> false

let split_replacement_checked ?source r =
  match r.split, source with
  | Some { whole; arms = (_ :: _ as arms); reason = None; _ }, Some src ->
    let beg = whole.beg_pos.Lexing.pos_cnum in
    let q_beg = r.loc.beg_pos.Lexing.pos_cnum in
    if 0 <= beg && beg <= q_beg && q_beg <= String.length src then
      let prefix = String.sub src beg (q_beg - beg) in
      if not (String.is_valid_utf_8 prefix) then
        Error "the split source span contains non-UTF-8 bytes and cannot be embedded in JSON"
      else
        let sep = if ends_with_space prefix then "" else " " in
        let arms_text = String.concat "\n" (List.map arm_line arms) in
        Ok (Some {
          rep_start = whole.beg_pos;
          rep_end = whole.end_pos;
          rep_text = "(" ^ prefix ^ sep ^ arms_text ^ ")";
        })
    else Ok None
  | _ -> Ok None

let split_replacement ?source r =
  match split_replacement_checked ?source r with
  | Ok rep -> rep
  | Error _ -> None

let pr_outer_bindings ppf bindings =
  let open Format in
  match List.filter (fun b -> not b.local) bindings with
  | [] -> ()
  | outer ->
    fprintf ppf "  in scope:@\n";
    List.iter (fun b ->
        fprintf ppf "    %s : %s@\n" b.name (one_line pr_typscheme b.scheme)) outer

let pr_body ~indent ppf r =
  let open Format in
  fprintf ppf "%sgoal: %s@\n" indent (goal_str r);
  if r.given <> [] then
    fprintf ppf "%sgiven: %s@\n" indent (String.concat " ∧ " (atoms_str r.given));
  if r.requires <> [] then
    fprintf ppf "%srequires: %s@\n" indent (String.concat " ∧ " (atoms_str r.requires));
  List.iter (fun b ->
      if b.local then fprintf ppf "%s%s : %s@\n" indent b.name (one_line pr_typscheme b.scheme))
    r.bindings

let pr_split ppf s =
  let open Format in
  let scrut = one_line pr_ty s.scrutinee in
  match s.arms, s.reason with
  | [], Some msg ->
    fprintf ppf "  split on %s: %s@\n" scrut msg
  | [], None ->
    fprintf ppf "  split on %s: no constructors@\n" scrut
  | arms, reason ->
    (match reason with
     | None -> fprintf ppf "  split on %s:@\n" scrut
     | Some msg -> fprintf ppf "  split on %s (replacement withheld: %s):@\n" scrut msg);
    List.iter (fun (pat, arm) ->
        fprintf ppf "    %s@\n" (arm_line (pat, arm));
        match arm with
        | Impossible -> ()
        | Open arm_r -> pr_body ~indent:"      " ppf arm_r)
      arms

let pr_report ppf r =
  let open Format in
  fprintf ppf "%s@\n" (one_line pr_loc_long r.loc);
  (match r.item_scheme with
   | Some sch -> fprintf ppf "Hole in %s : %s@\n" r.item (one_line pr_typscheme sch)
   | None -> fprintf ppf "Hole in %s@\n" r.item);
  pr_body ~indent:"  " ppf r;
  Option.iter (pr_split ppf) r.split;
  pr_outer_bindings ppf r.bindings

let pr_text ppf reports =
  List.iter (pr_report ppf) (List.stable_sort compare_reports reports)

(** {2 JSON} *)

let json_string s =
  let buf = Buffer.create (String.length s + 2) in
  Buffer.add_char buf '"';
  String.iter (fun c ->
      match c with
      | '"' -> Buffer.add_string buf "\\\""
      | '\\' -> Buffer.add_string buf "\\\\"
      | '\n' -> Buffer.add_string buf "\\n"
      | '\r' -> Buffer.add_string buf "\\r"
      | '\t' -> Buffer.add_string buf "\\t"
      | c when Char.code c < 0x20 ->
        Buffer.add_string buf (Printf.sprintf "\\u%04x" (Char.code c))
      | c -> Buffer.add_char buf c) s;
  Buffer.add_char buf '"';
  Buffer.contents buf

let json_list items = "[" ^ String.concat ", " items ^ "]"

let json_object fields =
  "{" ^ String.concat ", "
    (List.map (fun (k, v) -> json_string k ^ ": " ^ v) fields) ^ "}"

let json_pos (p : Lexing.position) =
  json_object [
    "line", string_of_int p.pos_lnum;
    "col", string_of_int (p.pos_cnum - p.pos_bol);
    "offset", string_of_int p.pos_cnum;
  ]

let json_status = function
  | Goal -> "goal"
  | Unreached -> "unreached"
  | Unsolved -> "unsolved"
  | Unavailable _ -> "unavailable"

let json_bindings ~show_outer bindings =
  let bs = if show_outer then bindings else List.filter (fun b -> b.local) bindings in
  json_list (List.map (fun b ->
      json_object [
        "name", json_string b.name;
        "type", json_string (one_line pr_typscheme b.scheme);
        "local", string_of_bool b.local;
      ]) bs)

let json_body_fields ~show_outer r = [
  "status", json_string (json_status r.status);
  "goal", (match r.status, r.goal with
      | Goal, Some ty -> json_string (one_line pr_ty ty)
      | Unavailable msg, _ -> json_string msg
      | _ -> "null");
  "any_type", string_of_bool r.any_type;
  "given", json_list (List.map json_string (atoms_str r.given));
  "requires", json_list (List.map json_string (atoms_str r.requires));
  "variables", json_bindings ~show_outer r.bindings;
]

let json_arm (pat, arm) =
  let base = ["pattern", json_string (one_line pr_pat pat)] in
  match arm with
  | Impossible -> json_object (base @ ["assert_false", "true"])
  | Open arm_r ->
    json_object (base @ ["assert_false", "false"] @ json_body_fields ~show_outer:false arm_r)

let json_replacement = function
  | None -> "null"
  | Some rep ->
    json_object [
      "start", json_pos rep.rep_start;
      "end", json_pos rep.rep_end;
      "text", json_string rep.rep_text;
    ]

let json_split ?source r s =
  let rep, reason =
    match split_replacement_checked ?source r with
    | Ok rep -> rep, s.reason
    | Error msg -> None, Some msg in
  json_object [
    "scrutinee", json_string (one_line pr_ty s.scrutinee);
    "reason", (match reason with None -> "null" | Some msg -> json_string msg);
    "arms", json_list (List.map json_arm s.arms);
    "replacement", json_replacement rep;
  ]

let json_report ?source r =
  let fields = [
    "start", json_pos r.loc.beg_pos;
    "end", json_pos r.loc.end_pos;
    "item", json_string r.item;
    "scheme", (match r.item_scheme with
        | Some sch -> json_string (one_line pr_typscheme sch)
        | None -> "null");
  ] @ json_body_fields ~show_outer:true r
    @ (match r.split with
       | None -> []
       | Some s -> ["split", json_split ?source r s]) in
  json_object fields

let to_json ?source ~file reports =
  json_object [
    "file", json_string file;
    "holes", json_list
      (List.map (json_report ?source) (List.stable_sort compare_reports reports));
  ]
