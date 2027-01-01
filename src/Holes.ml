(** Reports for typed holes (#432).

    A hole [?] is typed as [assert false] is, without its contradiction.
    Inference records what it saw at each hole and resolves it with the
    committed answer; this module only holds the result and prints it, as
    text for a person and as JSON keyed by source range for an editor or a
    model. The checker never refers to it: a program with a hole is
    refused there, and it is never exported to OCaml. *)

open Defs
open Terms

type implication = {
  premise : formula;
  conclusion : formula;
}

type status =
  | Goal
    (** Inference reached the hole and the committed answer typed it. *)
  | Unreached
    (** Typing skipped the code that holds the hole, such as the
        continuation of a [let] over [assert false]. *)
  | Unsolved
    (** Inference failed in this definition, stopped earlier, or skipped
        the definition because it depends on an unavailable binding. *)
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

type guard_carrier = {
  carrier_var : var_name;
  carrier_bindings : (string * typ) list;
}

type guard_else =
  | Else_checks
  | Else_fails of string option
  | Else_undecided of string
  | Else_unreachable

type guard_outcome =
  | Guard_abduced
  | Guard_not_needed
  | Guard_failed
  | Guard_undecided

type guard = {
  guard_kind : guard_hole_kind;
  guard_outcome : guard_outcome;
  comparisons : NumDefs.atom list;
  carriers : guard_carrier list;
  else_status : guard_else option;
  guard_edit : string option;
  guard_reason : string option;
  item_type : typ;
  (** The type of the definition, with what the report finds out about its
      variables at the hole and in the names of [bindings]. *)
  scheme_without_guard : string option;
  (** The type of the definition with a guard that says nothing, where that
      type may take fewer arguments than the definition takes with the hole
      open (#1307). It is text because the packages it names exist only in the
      inference that found it. *)
}

and split_arm =
  | Impossible
    (** The constructor's premises contradict the context, so the arm is
        [assert false]. *)
  | Open of report
    (** The arm is reachable and holds a hole report for its body. *)

and split_site =
  | Whole of loc
    (** Whole-scrutinee split at [match e with ?], [ematch e with ?],
        [function ?], or [efunction ?]. *)
  | Field of {
      binder : string;
      var_loc : loc;
      arm : loc;
      pat : pat;
      guards : uexpr Terms.guard list;
      when_loc : loc option;
    }
    (** Nested field split at [?[binder]] inside a match arm (#679). *)

and split = {
  scrutinee : typ;
  site : split_site;
  arms : (pat * split_arm) list;
  reason : string option;
  (** Present when [arms] is empty or when the replacement edit is withheld,
      explaining why. *)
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
      mentions. The types of the variables in scope fit it, up to their
      indices (#1152). *)
  given : formula;
  (** What holds on entry to the hole: the written precondition, the facts
      of the enclosing patterns, the comparisons of the guards that passed,
      and what the enclosing [let]s bound. A hole in a Boolean guard has no
      comparisons of the guards before it, which that guard may not use. *)
  requires : formula;
  (** What the constructor applications and calls whose arguments hold the
      hole, and the rest of the item, assert about its value on every
      path. *)
  conditional : implication list;
  (** What the arms of a choice assert about the value when their premises
      hold (#1101), and what the body of a [let] asserts where the package that
      it opens has a value (#1337). Some of it can name only the caller's
      indices (#1364). A conclusion can also equate two types that are
      different elsewhere (#1524). A reader that takes [requires] for facts
      must not add these conclusions to them. *)
  incomplete : string option;
  (** Why a filling can meet the goal, [requires] and [conditional] and
      inference still refuse it: it can make an arm unreachable (#1242), or
      break what the item asks of its inputs and the report cannot state
      (#1419), or give two types different constructors though an arm equates
      them (#1524). A reader must not take the requirements of such a report for
      all of them. *)
  bindings : binding list;
  split : split option;
  (** Present for [match e with ?], [ematch e with ?], [function ?], and
      [efunction ?]. *)
  guard : guard option;
  (** Present for [if ?], [eif ?], and [when ?]. *)
  proposals : report list Lazy.t;
  (** What to report instead of a guard without an edit, best first, each with
      an edit that inference has yet to confirm (#1201). *)
}

(** The report without its claim that no guard is needed (#1200). *)
let withdraw_not_needed reason r =
  { r with guard = Option.map (fun g ->
        { g with guard_outcome = Guard_undecided; else_status = None;
                 guard_reason = Some reason }) r.guard }

(** The report with the claim that no guard is needed (#1155). If it offers an
    edit, it keeps it (#1308). *)
let claim_not_needed r =
  { r with guard = Option.map (fun g ->
        { g with guard_outcome = Guard_not_needed; guard_reason = None;
                 else_status = (match g.guard_kind with
                     | Guard_if | Guard_eif -> Some Else_unreachable
                     | Guard_when -> None) }) r.guard }

(** The report with its comparison, but without an edit to apply. *)
let withhold_edit reason r =
  { r with guard = Option.map (fun g ->
        { g with guard_edit = None; guard_reason = Some reason }) r.guard }

(** The report and those of its open arms, with the reason why the
    requirements they state are not all of them. It follows a reason that the
    report has already. One without a goal states none. *)
let rec mark_incomplete reason r = match r.status with
  | Unreached | Unsolved | Unavailable _ -> r
  | Goal ->
    let arm = function
      | pat, Open report -> pat, Open (mark_incomplete reason report)
      | _, Impossible as arm -> arm in
    let reasons = match r.incomplete with
      | Some first when Aux.contains first reason -> first
      | Some first -> first ^ "; " ^ reason
      | None -> reason in
    { r with incomplete = Some reasons;
             split = Option.map (fun s -> { s with arms = List.map arm s.arms }) r.split }

let with_scheme_without_guard scheme r =
  { r with guard = Option.map (fun g ->
        { g with scheme_without_guard = Some scheme }) r.guard }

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

let implication_str {premise; conclusion} =
  let side phi = String.concat " ∧ " (atoms_str phi) in
  side premise ^ " ⟹ " ^ side conclusion

let goal_str r = match r.status, r.goal with
  | Unreached, _ -> "unreached: typing skipped this code"
  | Unsolved, _ -> "unsolved: inference did not finish this definition"
  | Unavailable msg, _ -> "unavailable: " ^ msg
  | Goal, _ when r.any_type -> "any type"
  | Goal, Some ty -> one_line pr_ty ty
  | Goal, None -> "unknown"

let arm_display_pat site inner_pat =
  match site with
  | Whole _ -> inner_pat
  | Field { binder; var_loc; pat; _ } ->
    replace_pat_var var_loc (PAnd (inner_pat, PVar (binder, var_loc), var_loc)) pat

let guard_source ?source = function
  | Whole _ | Field { guards = []; _ } -> Ok ""
  | Field { when_loc = Some wl; _ } ->
    (match source with
     | Some src ->
       let beg = wl.beg_pos.Lexing.pos_cnum in
       let end_ = wl.end_pos.Lexing.pos_cnum in
       if 0 <= beg && beg <= end_ && end_ <= String.length src then
         let slice = String.sub src beg (end_ - beg) in
         if String.is_valid_utf_8 slice then Ok (" " ^ slice)
         else Error "guard source contains non-UTF-8 bytes"
       else Error "guard source unavailable"
     | None -> Error "guard source unavailable")
  | Field { when_loc = None; _ } -> Error "guard source unavailable"

let arm_line ?(site = Whole dummy_loc) ?(guard_suffix = "") (inner_pat, arm) =
  let pat = arm_display_pat site inner_pat in
  let rhs = match arm with Impossible -> "assert false" | Open _ -> "?" in
  "| " ^ one_line pr_pat pat ^ guard_suffix ^ " -> " ^ rhs

let ends_with_space s =
  let n = String.length s in
  n > 0 && match s.[n - 1] with ' ' | '\t' | '\n' | '\r' -> true | _ -> false

let is_ident_char = function
  | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> true
  | _ -> false

let is_valid_stem s =
  let n = String.length s in
  n > 0
  && (match s.[0] with 'a' .. 'z' -> true | _ -> false)
  && (let rec loop i =
        i >= n || (is_ident_char s.[i] && loop (i + 1)) in
      loop 1)

(** Derive a lowercase binder stem from a field's resolved outer type (#680).
    Polymorphic payloads, existential packages, and invalid names fall back to
    ["x"]. *)
let binder_stem_of_typ = function
  | TCons (CNam "Tuple", []) -> "unit"
  | TCons (CNam name, _) ->
    let stem = String.lowercase_ascii name in
    if is_valid_stem stem then stem else "x"
  | Fun (_, _) -> "fn"
  | TVar _ | TCons ((Extype _ | Record _), _) | Alien _ -> "x"

(** Choose fresh deterministic binder names for an open split arm (#680).
    Appending [_1], [_2], ... per stem avoids both InvarGenT/OCaml keywords and
    the underscore-free index spellings generated by [Terms.next_var]. *)
let fresh_split_binders ~used field_tys =
  let taken = ref used in
  let next_ord = Hashtbl.create 8 in
  let alloc ty =
    let stem = binder_stem_of_typ ty in
    let rec pick k =
      let cand = stem ^ "_" ^ string_of_int k in
      if Aux.Strings.mem cand !taken then pick (k + 1)
      else (
        taken := Aux.Strings.add cand !taken;
        Hashtbl.replace next_ord stem (k + 1);
        cand) in
    let start = Option.value ~default:1 (Hashtbl.find_opt next_ord stem) in
    pick start in
  List.map alloc field_tys

(** The binders of a record pattern are its fields, [{x; y}]. A field that the
    hole's scope has as a name already gets a fresh binder, [{x = int_1; y}]. *)
let record_split_binders ~used fields field_tys =
  let taken = Aux.Strings.union used (Aux.Strings.of_list fields) in
  List.map2 (fun field fresh -> if Aux.Strings.mem field used then fresh else field)
    fields (fresh_split_binders ~used:taken field_tys)

(* Whether the variable after [before], the start of an arm, is a field named
   alone: [{x; _}]. The pattern does not tell it from [{x = x; _}]. *)
let is_field_alone before =
  let lexbuf = Lexing.from_string before in
  let rec last previous = match Lexer.token lexbuf with
    | Parser.EOF -> previous
    | token -> last (Some token) in
  match last None with
  | Some Parser.(LBRACE | SEMICOLON) -> true
  | _ -> false
  | exception Report_toplevel _ -> false

let split_replacement_checked ?source r =
  match r.split, source with
  | Some { site = Whole whole; arms = (_ :: _ as arms); reason = None; _ }, Some src ->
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
  | Some { site = Field { binder; var_loc; arm; _ }; arms = (_ :: _ as arms); reason = None; _ },
    Some src ->
    let arm_beg = arm.beg_pos.Lexing.pos_cnum in
    let arm_end = arm.end_pos.Lexing.pos_cnum in
    let var_beg = var_loc.beg_pos.Lexing.pos_cnum in
    let var_end = var_loc.end_pos.Lexing.pos_cnum in
    let q_beg = r.loc.beg_pos.Lexing.pos_cnum in
    let q_end = r.loc.end_pos.Lexing.pos_cnum in
    if 0 <= arm_beg && arm_beg <= var_beg && var_beg <= var_end
       && var_end <= q_beg && q_beg <= q_end && q_end = arm_end
       && arm_end <= String.length src
       && String.sub src var_beg (var_end - var_beg) = binder then
      let full_arm = String.sub src arm_beg (arm_end - arm_beg) in
      if not (String.is_valid_utf_8 full_arm) then
        Error "the split source span contains non-UTF-8 bytes and cannot be embedded in JSON"
      else
        let prefix = String.sub src arm_beg (var_beg - arm_beg) in
        let field_alone = is_field_alone prefix in
        let middle = String.sub src var_end (q_beg - var_end) in
        let pad_right =
          if arm_end < String.length src && is_ident_char src.[arm_end] then " " else "" in
        let render_arm (inner_pat, arm_kind) =
          let alias = "(" ^ one_line pr_pat inner_pat ^ " as " ^ binder ^ ")" in
          let alias = if field_alone then binder ^ " = " ^ alias else alias in
          let rhs = match arm_kind with Impossible -> "assert false" | Open _ -> "?" in
          prefix ^ alias ^ middle ^ rhs in
        let rep_text = String.concat "\n| " (List.map render_arm arms) ^ pad_right in
        Ok (Some {
          rep_start = arm.beg_pos;
          rep_end = arm.end_pos;
          rep_text;
        })
    else Ok None
  | _ -> Ok None

let split_replacement ?source r =
  match split_replacement_checked ?source r with
  | Ok rep -> rep
  | Error _ -> None

let guard_replacement_checked ?source r =
  match r.guard with
  | Some { guard_edit = Some edit; _ } ->
    let beg = r.loc.beg_pos.Lexing.pos_cnum in
    let end_ = r.loc.end_pos.Lexing.pos_cnum in
    let pad_left, pad_right = match source with
      | Some src when 0 <= beg && beg <= end_ && end_ <= String.length src ->
        (if beg > 0 && is_ident_char src.[beg - 1] then " " else ""),
        (if end_ < String.length src && is_ident_char src.[end_] then " " else "")
      | _ -> "", "" in
    Ok (Some {
      rep_start = r.loc.beg_pos;
      rep_end = r.loc.end_pos;
      rep_text = pad_left ^ edit ^ pad_right;
    })
  | _ -> Ok None

let guard_replacement ?source r =
  match guard_replacement_checked ?source r with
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
  List.iter (fun c ->
      fprintf ppf "%sconditionally requires: %s@\n" indent (implication_str c)) r.conditional;
  Option.iter (fprintf ppf "%snote: %s@\n" indent) r.incomplete;
  List.iter (fun b ->
      if b.local then fprintf ppf "%s%s : %s@\n" indent b.name (one_line pr_typscheme b.scheme))
    r.bindings

let pr_split ?source ppf s =
  let open Format in
  let scrut = one_line pr_ty s.scrutinee in
  match s.arms, s.reason with
  | [], Some msg ->
    fprintf ppf "  split on %s: %s@\n" scrut msg
  | [], None ->
    fprintf ppf "  split on %s: no constructors@\n" scrut
  | arms, reason ->
    let guard_res = guard_source ?source s.site in
    let notes =
      (match reason with None -> [] | Some msg -> ["replacement withheld: " ^ msg])
      @ (match guard_res with Ok _ -> [] | Error msg -> ["guard preview unavailable: " ^ msg]) in
    (match notes with
     | [] -> fprintf ppf "  split on %s:@\n" scrut
     | _ -> fprintf ppf "  split on %s (%s):@\n" scrut (String.concat "; " notes));
    List.iter (fun (pat, arm) ->
        (match guard_res with
         | Ok guard_suffix ->
           fprintf ppf "    %s@\n" (arm_line ~site:s.site ~guard_suffix (pat, arm))
         | Error _ ->
           let pat_str = one_line pr_pat (arm_display_pat s.site pat) in
           match arm with
           | Impossible -> fprintf ppf "    pattern: %s (impossible)@\n" pat_str
           | Open _ -> fprintf ppf "    pattern: %s@\n" pat_str);
        match arm with
        | Impossible -> ()
        | Open arm_r -> pr_body ~indent:"      " ppf arm_r)
      arms

let guard_kind_str = function
  | Guard_if -> "if"
  | Guard_eif -> "eif"
  | Guard_when -> "when"

let pr_guard_else ppf =
  let open Format in
  function
  | None -> fprintf ppf "    else branch: none (when clause)@\n"
  | Some Else_checks -> fprintf ppf "    else branch: checks under negation@\n"
  | Some (Else_fails None) -> fprintf ppf "    else branch: does not check under negation@\n"
  | Some (Else_fails (Some msg)) ->
    fprintf ppf "    else branch: does not check under negation (%s)@\n" msg
  | Some (Else_undecided msg) ->
    fprintf ppf "    else branch: undecided under negation (%s)@\n" msg
  | Some Else_unreachable ->
    fprintf ppf "    else branch: unreachable under negation@\n"

let pr_guard ppf g =
  let open Format in
  let kind = guard_kind_str g.guard_kind in
  let conditions () =
    String.concat " ∧ " (List.map (one_line NumDefs.pr_atom) g.comparisons) in
  let pr_carriers () =
    if g.carriers <> [] then (
      let fmt_carrier c =
        let bs = List.map (fun (n, ty) -> n ^ " : " ^ one_line pr_ty ty) c.carrier_bindings in
        var_str c.carrier_var ^ " in " ^ String.concat ", " bs in
      fprintf ppf "    carried by: %s@\n"
        (String.concat "; " (List.map fmt_carrier g.carriers))) in
  match g.guard_outcome with
  | Guard_failed ->
    (match g.guard_reason with
     | Some msg -> fprintf ppf "  guard (%s): no guard found (%s)@\n" kind msg
     | None -> fprintf ppf "  guard (%s): no guard found@\n" kind)
  | Guard_undecided ->
    (match g.guard_reason with
     | Some msg -> fprintf ppf "  guard (%s): undecided (%s)@\n" kind msg
     | None -> fprintf ppf "  guard (%s): undecided@\n" kind)
  | Guard_not_needed ->
    fprintf ppf "  guard (%s): true (no guard needed)@\n" kind;
    pr_guard_else ppf g.else_status;
    Option.iter (fun edit ->
        fprintf ppf "    a branch still proposes: %s@\n" (conditions ());
        pr_carriers ();
        fprintf ppf "    suggest: %s@\n" edit) g.guard_edit
  | Guard_abduced ->
    fprintf ppf "  guard (%s): %s@\n" kind (conditions ());
    pr_carriers ();
    pr_guard_else ppf g.else_status;
    (match g.guard_edit, g.guard_reason with
     | Some edit, _ -> fprintf ppf "    suggest: %s@\n" edit
     | None, Some msg -> fprintf ppf "    edit withheld: %s@\n" msg
     | None, None -> ())

let pr_copies_report ~copies ?source ppf r =
  let open Format in
  fprintf ppf "%s@\n" (one_line pr_loc_long r.loc);
  List.iter (pr_alternative_note ppf) copies;
  (match r.item_scheme with
   | Some sch -> fprintf ppf "Hole in %s : %s@\n" r.item (one_line pr_typscheme sch)
   | None -> fprintf ppf "Hole in %s@\n" r.item);
  pr_body ~indent:"  " ppf r;
  Option.iter (pr_split ?source ppf) r.split;
  Option.iter (fun g ->
      pr_guard ppf g;
      match r.item_scheme, g.scheme_without_guard with
      | Some opened, Some filled ->
        fprintf ppf "    with the hole open: %s@\n" (one_line pr_typscheme opened);
        fprintf ppf "    without a guard: %s@\n" filled
      | _ -> ()) r.guard;
  pr_outer_bindings ppf r.bindings

let pr_report ?source ppf r = pr_copies_report ~copies:[] ?source ppf r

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

let json_atoms phi = json_list (List.map json_string (atoms_str phi))

let json_body_fields ~show_outer r = [
  "status", json_string (json_status r.status);
  "goal", (match r.status, r.goal with
      | Goal, Some ty -> json_string (one_line pr_ty ty)
      | Unavailable msg, _ -> json_string msg
      | _ -> "null");
  "any_type", string_of_bool r.any_type;
  "given", json_atoms r.given;
  "requires", json_atoms r.requires;
] @ (if r.conditional = [] then [] else [
    "conditional_requires", json_list (List.map (fun c ->
        json_object ["premise", json_atoms c.premise;
                     "conclusion", json_atoms c.conclusion]) r.conditional)])
  @ Option.to_list (Option.map (fun msg -> "incomplete", json_string msg) r.incomplete)
  @ ["variables", json_bindings ~show_outer r.bindings]

let json_arm site (inner_pat, arm) =
  let pat = arm_display_pat site inner_pat in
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
    "arms", json_list (List.map (json_arm s.site) s.arms);
    "replacement", json_replacement rep;
  ]

let json_guard_outcome = function
  | Guard_abduced -> "ok"
  | Guard_not_needed -> "no_guard_needed"
  | Guard_failed -> "failed"
  | Guard_undecided -> "undecided"

let json_guard_carrier c =
  json_object [
    "var", json_string (var_str c.carrier_var);
    "bindings", json_list (List.map (fun (n, ty) ->
        json_object [
          "name", json_string n;
          "type", json_string (one_line pr_ty ty);
        ]) c.carrier_bindings);
  ]

let json_guard ?source r g =
  let rep = guard_replacement ?source r in
  let else_status, else_checks, else_reason = match g.else_status with
    | None -> "null", "null", "null"
    | Some Else_checks -> json_string "checks", "true", "null"
    | Some (Else_fails None) -> json_string "fails", "false", "null"
    | Some (Else_fails (Some msg)) -> json_string "fails", "false", json_string msg
    | Some (Else_undecided msg) -> json_string "undecided", "null", json_string msg
    | Some Else_unreachable -> json_string "unreachable", "null", "null" in
  json_object ([
    "kind", json_string (guard_kind_str g.guard_kind);
    "status", json_string (json_guard_outcome g.guard_outcome);
    "condition", json_list (List.map (fun a -> json_string (one_line NumDefs.pr_atom a)) g.comparisons);
    "carriers", json_list (List.map json_guard_carrier g.carriers);
    "else_status", else_status;
    "else_checks", else_checks;
    "else_reason", else_reason;
    "reason", (match g.guard_reason with None -> "null" | Some msg -> json_string msg);
  ] @ Option.to_list (Option.map (fun sch ->
      "scheme_without_guard", json_string sch) g.scheme_without_guard)
    @ ["replacement", json_replacement rep])

let json_report ?(copies = []) ?source r =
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
       | Some s -> ["split", json_split ?source r s])
    @ (match r.guard with
       | None -> []
       | Some g -> ["guard", json_guard ?source r g])
    @ (if copies = [] then [] else
         let json_span (beg_pos, end_pos) =
           json_object ["start", json_pos beg_pos; "end", json_pos end_pos] in
         ["alternatives", json_list (List.map (fun loc ->
              json_list (List.concat_map (fun a -> List.map json_span a.chosen)
                           loc.alternatives)) copies)]) in
  json_object fields

(** {2 The copies of a hole}

    A hole under an or-pattern has a report for each alternative, but one place
    in the source. *)

(* An edit changes the clause for all its alternatives, so it is offered only if
   they all call for it. *)
let agree_on_edits ?source reports =
  let reason = "the alternatives of the or-pattern call for different edits" in
  (* The edits of each copied place, and which of them all its copies share. *)
  let places = Hashtbl.create 8 in
  List.iter (fun r ->
      if r.loc.alternatives <> [] then
        let place = written_loc r.loc in
        let split = split_replacement ?source r and guard = guard_replacement ?source r in
        Hashtbl.replace places place
          (match Hashtbl.find_opt places place with
           | None -> (split, true), (guard, true)
           | Some ((split1, splits), (guard1, guards)) ->
             (split1, splits && split = split1), (guard1, guards && guard = guard1)))
    reports;
  List.map (fun r -> match Hashtbl.find_opt places (written_loc r.loc) with
      | Some ((_, same_split), (_, same_guard)) when r.loc.alternatives <> [] ->
        let r = if same_split then r else
            { r with split = Option.map (fun s -> match s.reason with
                  | None -> { s with reason = Some reason }
                  | Some _ -> s) r.split } in
        if same_guard || guard_replacement ?source r = None then r
        else withhold_edit reason r
      | _ -> r) reports

(* The reports in source order, with the copies that each is for if the others
   say something else. *)
let source_reports ?source reports =
  let alternatives r = List.map (fun a -> a.index) r.loc.alternatives in
  let compare_copies r r' = match compare_reports r r' with
    | 0 -> compare (alternatives r) (alternatives r')
    | order -> order in
  merge_copies ~loc:(fun r -> r.loc)
    ~key:(fun r ->
        let r = { r with loc = written_loc r.loc } in
        Format.asprintf "%a" (pr_report ?source) r, json_report ?source r)
    (List.stable_sort compare_copies (agree_on_edits ?source reports))

let pr_text ?source ppf reports =
  List.iter (fun (r, copies) -> pr_copies_report ~copies ?source ppf r)
    (source_reports ?source reports)

let to_json ?source ~file reports =
  json_object [
    "file", json_string file;
    "holes", json_list (List.map (fun (r, copies) -> json_report ~copies ?source r)
                          (source_reports ?source reports));
  ]
