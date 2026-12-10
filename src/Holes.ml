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

type report = {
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

let pr_report ppf r =
  let open Format in
  fprintf ppf "%s@\n" (one_line pr_loc_long r.loc);
  (match r.item_scheme with
   | Some sch -> fprintf ppf "Hole in %s : %s@\n" r.item (one_line pr_typscheme sch)
   | None -> fprintf ppf "Hole in %s@\n" r.item);
  fprintf ppf "  goal: %s@\n" (goal_str r);
  if r.given <> [] then
    fprintf ppf "  given: %s@\n" (String.concat " ∧ " (atoms_str r.given));
  if r.requires <> [] then
    fprintf ppf "  requires: %s@\n" (String.concat " ∧ " (atoms_str r.requires));
  List.iter (fun b ->
      if b.local then fprintf ppf "  %s : %s@\n" b.name (one_line pr_typscheme b.scheme))
    r.bindings;
  match List.filter (fun b -> not b.local) r.bindings with
  | [] -> ()
  | outer ->
    fprintf ppf "  in scope:@\n";
    List.iter (fun b ->
        fprintf ppf "    %s : %s@\n" b.name (one_line pr_typscheme b.scheme)) outer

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

let json_report r =
  json_object [
    "start", json_pos r.loc.beg_pos;
    "end", json_pos r.loc.end_pos;
    "item", json_string r.item;
    "scheme", (match r.item_scheme with
        | Some sch -> json_string (one_line pr_typscheme sch)
        | None -> "null");
    "status", json_string (json_status r.status);
    "goal", (match r.status, r.goal with
        | Goal, Some ty -> json_string (one_line pr_ty ty)
        | Unavailable msg, _ -> json_string msg
        | _ -> "null");
    "any_type", string_of_bool r.any_type;
    "given", json_list (List.map json_string (atoms_str r.given));
    "requires", json_list (List.map json_string (atoms_str r.requires));
    "variables", json_list (List.map (fun b ->
        json_object [
          "name", json_string b.name;
          "type", json_string (one_line pr_typscheme b.scheme);
          "local", string_of_bool b.local;
        ]) r.bindings);
  ]

let to_json ~file reports =
  json_object [
    "file", json_string file;
    "holes", json_list
      (List.map json_report (List.stable_sort compare_reports reports));
  ]
