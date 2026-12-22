(* Compare fixture flags with [bench/programs.tsv]. Read only the literal
   [fixtures] list in [FixtureRegistry.ml]. Each entry must directly apply
   [fixture] to one literal program name and the labelled options below.
   [~case_name] distinguishes cases that share a program, and [~todo_reason]
   marks a case as todo. Both take string literals. Computed entries and
   unknown options fail closed.

   Recognised manifest columns (5, tab-separated): name, tier, flags, tags,
   note. Recognised tags: "cyclic". Extra or missing columns and unknown,
   empty, repeated or non-literal tag spellings fail closed. The comparison
   reads neither the contents of fixture programs nor suite code, tiers,
   and notes.

   A row with the flag "-auto" is compared through [auto_settings.tsv] beside
   the manifest (3 columns, tab-separated: program, attempt, settings). The
   fixture must list the row's other flags and these settings. The attempt
   must be at least 2: a program that succeeds at attempt 1 needs no "-auto".
   Every "-auto" row must have one entry, and every entry such a row. The file
   may be absent when no row says "-auto".

   Division controls stay outside the manifest. [<base>_exact] declares
   exact division, and [<base>_existential_floor] declares floor division
   with an existential result. Each control must pair with an existing
   [<base>] row and use its compiler flags, or the settings that win for it.

   [--list] also reads the literal [expected_rejections] and [must_decide]
   lists in the registry. An expected rejection must name a nonempty issue
   because the listing reserves the empty field for fixtures with no expected
   rejection. It prints the union of fixture and manifest names
   with their suite status, manifest membership, flags, expected-rejection
   issue, and required-verdict bit. The flags are those of one search: the
   settings that win stand in for "-auto". *)
open Asttypes
open Parsetree

let refuse {Location.loc_start = pos; _} message =
  failwith (Printf.sprintf "%s:%d: %s" pos.pos_fname pos.pos_lnum message)

let bool expr =
  match expr.pexp_desc with
  | Pexp_construct ({txt = Lident "true"; _}, None) -> true
  | Pexp_construct ({txt = Lident "false"; _}, None) -> false
  | _ -> refuse expr.pexp_loc "expected a boolean fixture option"

let switch name enabled expr =
  if bool expr = enabled then [name, None] else []

let number name expr =
  match expr.pexp_desc with
  | Pexp_constant {pconst_desc = Pconst_integer (value, None); _} ->
    [name, Some (string_of_int (int_of_string value))]
  | _ -> refuse expr.pexp_loc "expected an integer fixture option"

let string_literal expr =
  match expr.pexp_desc with
  | Pexp_constant {pconst_desc = Pconst_string (s, _, _); _} -> s
  | _ -> refuse expr.pexp_loc "expected a string literal"

let read_list_expr read_elem expr =
  let rec loop acc e =
    match e.pexp_desc with
    | Pexp_construct ({txt = Lident "[]"; _}, None) -> List.rev acc
    | Pexp_construct ({txt = Lident "::"; _},
                      Some {pexp_desc = Pexp_tuple [None, hd; None, tl]; _}) ->
      loop (read_elem hd :: acc) tl
    | _ -> refuse e.pexp_loc "expected a literal list" in
  loop [] expr

let read_string_pair expr =
  match expr.pexp_desc with
  | Pexp_tuple [None, a; None, b] -> string_literal a, string_literal b
  | _ -> refuse expr.pexp_loc "expected a (string, string) pair literal"

let binding_name pat =
  let rec unwrap p =
    match p.ppat_desc with
    | Ppat_constraint (inner, _) -> unwrap inner
    | Ppat_var {txt; _} -> Some txt
    | _ -> None in
  unwrap pat

let fixture loc args =
  let positional = List.filter_map (function
      | Nolabel, expr -> Some expr
      | _ -> None) args in
  let name =
    match positional with
    | [expr] -> string_literal expr
    | _ -> refuse loc "expected one literal fixture name" in
  let labels = List.filter_map (function Labelled label, _ -> Some label | _ -> None) args in
  if List.length labels <> List.length (List.sort_uniq String.compare labels) then
    refuse loc "duplicate labelled fixture option";
  let case_name =
    match List.assoc_opt (Labelled "case_name") args with
    | Some expr -> string_literal expr
    | None -> name in
  let is_todo =
    match List.assoc_opt (Labelled "todo_reason") args with
    | Some expr -> ignore (string_literal expr); true
    | None -> false in
  let annotation label default =
    match List.assoc_opt (Labelled label) args with
    | Some expr -> bool expr
    | None -> default in
  let annotated = annotation "full_annot" (annotation "test_annot" false) in
  let flags = List.concat_map (function
      | Labelled ("full_annot" | "test_annot" | "case_name" | "todo_reason"), _
      | Nolabel, _ -> []
      | Labelled "drop_assert_false", e -> switch "-keep_assert_false" false e
      | Labelled "richer_answers", e -> switch "-richer_answers" true e
      | Labelled "more_general_num", e -> switch "-more_general_num" true e
      | Labelled "prefer_guess", e -> switch "-prefer_guess" true e
      | Labelled "ty_abd_timeout", e -> number "-term_abduction_timeout" e
      | Labelled "prefer_bound_to_local", e -> switch "-prefer_bound_to_local" true e
      | Labelled "prefer_bound_to_outer", e -> switch "-prefer_bound_to_outer" true e
      | Labelled "only_off_by_1", e -> switch "-only_off_by_1" true e
      | Labelled "same_with_assertions", e -> switch "-same_with_assertions" true e
      | Labelled "reward_constrn", e -> number "-reward_constrn" e
      | Labelled "abd_rotations", e -> number "-num_abduction_rotations" e
      | Labelled "num_abd_timeout", e -> number "-num_abduction_timeout" e
      | Labelled "num_abd_fail_timeout", e -> number "-num_abduction_fail" e
      | Labelled "nodeadcode", e -> switch "-allow_dead_code" false e
      | Labelled "iterations_timeout", e -> number "-iterations_timeout" e
      | (Labelled label | Optional label), e ->
        refuse e.pexp_loc ("unsupported fixture option " ^ label))
      args in
  case_name, name, (annotated, is_todo, List.sort compare flags)

let parse_source path =
  In_channel.with_open_text path (fun input ->
      let lexbuf = Lexing.from_channel input in
      Location.init lexbuf path;
      Parse.implementation lexbuf)

let find_binding path ast name =
  let bindings =
    List.concat_map (fun item ->
        match item.pstr_desc with
        | Pstr_value (_, bindings) -> bindings
        | _ -> []) ast in
  match List.filter (fun b -> binding_name b.pvb_pat = Some name) bindings with
  | [binding] -> binding.pvb_expr
  | [] -> failwith ("missing " ^ name ^ " binding in " ^ path)
  | _ :: duplicate :: _ -> refuse duplicate.pvb_loc ("duplicate " ^ name ^ " binding")

let read_fixtures path ast =
  let read_entry expr =
    match expr.pexp_desc with
    | Pexp_apply ({pexp_desc = Pexp_ident {txt = Lident "fixture"; _}; _}, args) ->
      fixture expr.pexp_loc args
    | _ -> refuse expr.pexp_loc "expected a direct fixture application" in
  let fixtures = Hashtbl.create 256 in
  let cases = Hashtbl.create 256 in
  find_binding path ast "fixtures" |> read_list_expr read_entry
  |> List.iter (fun (case_name, name, config) ->
      if Hashtbl.mem cases case_name then failwith ("duplicate fixture case: " ^ case_name);
      Hashtbl.add cases case_name ();
      Hashtbl.add fixtures name config);
  if Hashtbl.length fixtures = 0 then failwith ("no fixture calls in " ^ path);
  fixtures

let read_suite_lists path ast fixtures =
  let er_list = find_binding path ast "expected_rejections" |> read_list_expr read_string_pair in
  let md_list = find_binding path ast "must_decide" |> read_list_expr string_literal in
  let er_tbl = Hashtbl.create 32 in
  List.iter (fun (name, issue) ->
      if Hashtbl.mem er_tbl name then
        failwith ("duplicate expected_rejections entry " ^ name);
      if not (Hashtbl.mem fixtures name) then
        failwith ("expected_rejections entry not in fixtures: " ^ name);
      if issue = "" then
        failwith ("empty expected_rejections issue for " ^ name);
      Hashtbl.replace er_tbl name issue) er_list;
  let md_tbl = Hashtbl.create 32 in
  List.iter (fun name ->
      if Hashtbl.mem md_tbl name then
        failwith ("duplicate must_decide entry " ^ name);
      if not (Hashtbl.mem fixtures name) then
        failwith ("must_decide entry not in fixtures: " ^ name);
      Hashtbl.replace md_tbl name ()) md_list;
  er_tbl, md_tbl

let expected_flags name configs =
  (* An annotated export case can share a fixture with its baseline. Both
     must use the same search flags, and the table follows the baseline. *)
  match List.sort_uniq compare (List.map (fun (_, _, flags) -> flags) configs) with
  | [] -> []
  | [flags] ->
    if List.for_all (fun (annotated, _, _) -> annotated) configs then
      List.sort compare (("-full_annot", None) :: flags)
    else flags
  | _ -> failwith ("fixture cases disagree on search flags for " ^ name)

let flags_match expected words =
  let rec read acc = function
    | [] -> List.sort compare acc = expected
    | flag :: rest ->
      match List.assoc_opt flag expected, rest with
      | Some None, _ -> read ((flag, None) :: acc) rest
      | Some (Some _), value :: tail -> read ((flag, Some value) :: acc) tail
      | _ -> false in
  read [] words

(* The attempt is only checked for form here. The suite compares it with the
   one [-auto] reports. *)
let read_auto_settings ~report path =
  let entries = Hashtbl.create 16 in
  if Sys.file_exists path then
    In_channel.with_open_text path In_channel.input_lines
    |> List.iteri (fun i line ->
        if String.trim line <> "" && not (String.starts_with ~prefix:"#" line) then
          match String.split_on_char '\t' line with
          | [name; attempt; settings]
            when name <> "" && String.trim settings <> ""
                 && (match int_of_string_opt attempt with
                     | Some n -> n >= 2 && string_of_int n = attempt
                     | None -> false) ->
            if Hashtbl.mem entries name then
              report (Printf.sprintf "duplicate settings for %s in %s" name path);
            Hashtbl.replace entries name
              (String.split_on_char ' ' settings |> List.filter ((<>) ""))
          | _ -> report (Printf.sprintf "%s line %d: expected program, attempt (at least 2) and settings"
                           path (i + 1)));
  entries

let show_flags flags =
  flags
  |> List.concat_map (function flag, None -> [flag] | flag, Some value -> [flag; value])
  |> String.concat " "

let check_no_tsv_control field value =
  if String.contains value '\t' || String.contains value '\n' || String.contains value '\r' then
    failwith (Printf.sprintf "forbidden control character in %s: %S" field value)

let () =
  let list_mode, source, table =
    match Sys.argv with
    | [| _; source; table |] when source <> "--list" -> false, source, table
    | [| _; "--list"; source; table |] -> true, source, table
    | _ ->
      Printf.eprintf "Usage: %s [--list] <FixtureRegistry.ml> <programs.tsv>\n" Sys.argv.(0);
      exit 2 in
  let ast = parse_source source in
  let fixtures = read_fixtures source ast in
  let rows = Hashtbl.create 256 in
  let failures = ref 0 in
  let report format = Printf.ksprintf (fun message ->
      incr failures;
      Printf.eprintf "%s: %s\n" table message) format in
  (* A control's kind, as the messages name it, and the row it pairs with. *)
  let control name =
    List.find_map (fun (suffix, kind) ->
        if String.ends_with ~suffix name then
          Some (kind, String.sub name 0 (String.length name - String.length suffix))
        else None)
      ["_exact", "exact"; "_existential_floor", "existential-floor"] in
  let auto_settings = read_auto_settings ~report:(report "%s")
      (Filename.concat (Filename.dirname table) "auto_settings.tsv") in
  let auto_rows = Hashtbl.create 16 in
  ProgramManifest.iter_rows ~report:(report "%s") table (fun name flags tags ->
      (match control name with
       | Some (kind, _) ->
         report "%s: %s control must stay outside the manifest" name kind
       | None -> ());
      if Hashtbl.mem rows name then report "duplicate row for %s" name;
      ignore (ProgramManifest.validate_tags (report "%s") name tags);
      let expected = expected_flags name (Hashtbl.find_all fixtures name) in
      let actual = String.split_on_char ' ' (String.trim flags)
                   |> List.filter ((<>) "") in
      let actual =
        match List.partition ((=) "-auto") actual with
        | [], _ -> actual
        | _ :: extra, others ->
          Hashtbl.replace auto_rows name ();
          if extra <> [] then report "%s: repeated -auto" name;
          (match Hashtbl.find_opt auto_settings name with
           | Some settings -> others @ settings
           | None -> report "%s: -auto without an entry in auto_settings.tsv" name; others) in
      Hashtbl.replace rows name actual;
      if not (flags_match expected actual) then
        report "%s: expected \"%s\", found \"%s\"" name
          (show_flags expected) (String.concat " " actual));
  Hashtbl.iter (fun name _ ->
      if not (Hashtbl.mem auto_rows name) then
        report "%s: auto_settings.tsv has an entry, but the row lacks -auto" name)
    auto_settings;
  Hashtbl.to_seq_keys fixtures |> List.of_seq |> List.sort_uniq String.compare
  |> List.iter (fun name ->
      if not (Hashtbl.mem rows name) then
        let expected = expected_flags name (Hashtbl.find_all fixtures name) in
        match control name with
        | Some (kind, base) ->
          (match Hashtbl.find_opt rows base with
           | None ->
             report "%s: %s control has no matching row %s" name kind base
           | Some base_actual ->
             if not (flags_match expected base_actual) then
               report "%s: %s control flags \"%s\" disagree with \"%s\" in row %s"
                 name kind (show_flags expected) (String.concat " " base_actual) base)
        | None ->
          match expected with
          | [] -> ()
          | flags -> report "%s: missing row for flags \"%s\"" name (show_flags flags));
  if !failures <> 0 then exit 1;
  if list_mode then (
    let er_tbl, md_tbl = read_suite_lists source ast fixtures in
    let all_names =
      (Hashtbl.to_seq_keys fixtures |> List.of_seq)
      @ (Hashtbl.to_seq_keys rows |> List.of_seq)
      |> List.sort_uniq String.compare in
    Printf.printf "program\tin_suite\tin_manifest\tflags\texpected_rejection\tmust_decide\n";
    List.iter (fun name ->
        let configs = Hashtbl.find_all fixtures name in
        let in_suite =
          match configs with
          | [] -> "none"
          | _ ->
            if List.for_all (fun (_, under_todo, _) -> under_todo) configs then "todo"
            else "active" in
        let in_manifest, flags_str =
          match Hashtbl.find_opt rows name with
          | Some actual -> "1", String.concat " " actual
          | None -> "0", show_flags (expected_flags name configs) in
        let er = Option.value ~default:"" (Hashtbl.find_opt er_tbl name) in
        let md = if Hashtbl.mem md_tbl name then "1" else "0" in
        check_no_tsv_control "program" name;
        check_no_tsv_control "flags" flags_str;
        check_no_tsv_control "expected_rejection" er;
        Printf.printf "%s\t%s\t%s\t%s\t%s\t%s\n" name in_suite in_manifest flags_str er md)
      all_names)
