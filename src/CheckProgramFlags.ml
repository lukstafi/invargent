(* Compare the flags column with direct [test_case] and [run_example]
   applications in the [tests] binding of InvarGenTTest.ml, and validate the
   tags column of bench/programs.tsv against a closed allowlist.
   Recognised manifest columns (5, tab-separated): name, tier, flags, tags,
   note. Recognised tags (comma-separated, no whitespace or duplicates):
   "cyclic". Any other column count, empty tag segment, duplicate tag, or
   unknown tag fails closed.
   Division controls stay outside the manifest: [<base>_exact] declares
   exact division and [<base>_existential_floor] declares floor division
   with an existential result. A row named like a control is rejected. Each
   control must pair with an existing [<base>] row in bench/programs.tsv and
   use the same compiler flags as that row (an unpaired control or a flag
   mismatch fails closed).
   Fixture names and compiler options must be literals. Pass a fixture's
   compiler options as arguments because the check cannot see settings
   changed around a call. This includes calls under [todo].
   Signature comparators, callbacks, and OCaml output selection belong to
   the suite. Inline programs, calls in other bindings, and the table's
   notes and tiers are outside the comparison. *)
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

let fixture loc args =
  let positional = List.filter_map (function
      | Nolabel, expr -> Some expr
      | _ -> None) args in
  let name =
    match positional with
    | {pexp_desc = Pexp_constant {pconst_desc = Pconst_string (name, _, _); _}; _}
      :: _ -> name
    | _ -> refuse loc "expected a literal fixture name" in
  let annotation label default =
    match List.assoc_opt (Labelled label) args with
    | Some expr -> bool expr
    | None -> default in
  let annotated = annotation "full_annot" (annotation "test_annot" false) in
  let flags = List.concat_map (function
      | Labelled ("full_annot" | "test_annot" | "cmp_sig" | "do_ml" | "after"), _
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
  name, (annotated, List.sort compare flags)

let read_fixtures path =
  let ast = In_channel.with_open_text path (fun input ->
      let lexbuf = Lexing.from_channel input in
      Location.init lexbuf path;
      Parse.implementation lexbuf) in
  let fixtures = Hashtbl.create 256 in
  let iterator = {Ast_iterator.default_iterator with expr = (fun self expr ->
      match expr.pexp_desc with
      | Pexp_apply ({pexp_desc = Pexp_ident {txt = Lident ("test_case" | "run_example"); _};
                     _}, args) ->
        let name, config = fixture expr.pexp_loc args in
        Hashtbl.add fixtures name config;
        List.iter (fun (_, arg) -> self.expr self arg) args
      | Pexp_ident {txt = Lident ("test_case" | "run_example"); _} ->
        refuse expr.pexp_loc "apply the fixture helper directly"
      | _ -> Ast_iterator.default_iterator.expr self expr)} in
  List.iter (fun item ->
      match item.pstr_desc with
      | Pstr_value (_, bindings) ->
        List.iter (fun binding ->
            match binding.pvb_pat.ppat_desc with
            | Ppat_var {txt = "tests"; _} -> iterator.expr iterator binding.pvb_expr
            | _ -> ()) bindings
      | _ -> ()) ast;
  if Hashtbl.length fixtures = 0 then failwith ("no fixture calls in " ^ path);
  fixtures

let expected_flags name configs =
  (* An annotated export case can share a fixture with its baseline. Both
     must use the same search flags, and the table follows the baseline. *)
  match List.sort_uniq compare (List.map snd configs) with
  | [] -> []
  | [flags] ->
    if List.for_all fst configs then List.sort compare (("-full_annot", None) :: flags)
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

let show_flags flags =
  flags
  |> List.concat_map (function flag, None -> [flag] | flag, Some value -> [flag; value])
  |> String.concat " "

let known_tags = ["cyclic"]

let validate_tags report name raw =
  if raw <> "" then
    let seen = Hashtbl.create 4 in
    List.iter (fun tag ->
        if tag = "" || tag <> String.trim tag then
          report (Printf.sprintf "%s: malformed tag list \"%s\"" name raw)
        else if not (List.mem tag known_tags) then
          report (Printf.sprintf "%s: unknown tag \"%s\"" name tag)
        else if Hashtbl.mem seen tag then
          report (Printf.sprintf "%s: duplicate tag \"%s\"" name tag)
        else
          Hashtbl.replace seen tag ())
      (String.split_on_char ',' raw)

let () =
  let source = Sys.argv.(1) and table = Sys.argv.(2) in
  let fixtures = read_fixtures source in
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
  In_channel.with_open_text table (fun input ->
      In_channel.input_lines input |> List.iteri (fun i line ->
          if String.trim line <> "" && not (String.starts_with ~prefix:"#" line) then
            match String.split_on_char '\t' line with
            | [name; _; flags; tags; _] when name <> "" ->
              (match control name with
               | Some (kind, _) ->
                 report "%s: %s control must stay outside the manifest" name kind
               | None -> ());
              if Hashtbl.mem rows name then report "duplicate row for %s" name;
              validate_tags (report "%s") name tags;
              let expected = expected_flags name (Hashtbl.find_all fixtures name) in
              let actual = String.split_on_char ' ' (String.trim flags)
                           |> List.filter ((<>) "") in
              Hashtbl.replace rows name actual;
              if not (flags_match expected actual) then
                report "%s: expected \"%s\", found \"%s\"" name
                  (show_flags expected) (String.concat " " actual)
            | _ -> report "line %d must have five tab-separated columns" (i + 1)));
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
  if !failures <> 0 then exit 1
