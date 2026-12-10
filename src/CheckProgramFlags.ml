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
   Signature comparators, callbacks, OCaml output selection, and the
   expected runtime exception ([expect_exn]) belong to the suite. Inline
   programs, calls in other bindings, and the table's notes and tiers are
   outside the comparison.
   With [--list <source> <table>], runs the same check, also reads literal
   [expected_rejections] and [must_decide] bindings from [<source>], and
   prints a tab-separated listing of every fixture in [<source>] or [<table>]
   (program, in_suite, in_manifest, flags, expected_rejection, must_decide).
   In [--list] mode, [todo] is recognised only as the direct head of a
   sequence ([todo ...; ...]) or [let] binding inside [tests] (bare [todo]
   values are refused; conditional or indirect [todo] calls are outside the
   scan). Plain check mode leaves [todo] expressions untouched. *)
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
      | Labelled "expect_exn", _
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

let is_todo_call expr =
  match expr.pexp_desc with
  | Pexp_apply ({pexp_desc = Pexp_ident {txt = Lident "todo"; _}; _}, _) -> true
  | _ -> false

let parse_source path =
  In_channel.with_open_text path (fun input ->
      let lexbuf = Lexing.from_channel input in
      Location.init lexbuf path;
      Parse.implementation lexbuf)

let read_fixtures ~check_todo path ast =
  let fixtures = Hashtbl.create 256 in
  let make_iterator under_todo on_todo =
    {Ast_iterator.default_iterator with expr = (fun self expr ->
         match expr.pexp_desc with
         | Pexp_sequence (e1, e2) ->
           self.expr self e1;
           let next = if under_todo || is_todo_call e1 then on_todo () else self in
           next.expr next e2
         | Pexp_let (_, bindings, body) ->
           List.iter (fun b -> self.expr self b.pvb_expr) bindings;
           let next =
             if under_todo || List.exists (fun b -> is_todo_call b.pvb_expr) bindings
             then on_todo () else self in
           next.expr next body
         | Pexp_apply ({pexp_desc = Pexp_ident {txt = Lident ("test_case" | "run_example"); _};
                        _}, args) ->
           let name, (annotated, flags) = fixture expr.pexp_loc args in
           Hashtbl.add fixtures name (annotated, under_todo, flags);
           List.iter (fun (_, arg) -> self.expr self arg) args
         | Pexp_ident {txt = Lident ("test_case" | "run_example"); _} ->
           refuse expr.pexp_loc "apply the fixture helper directly"
         | Pexp_apply ({pexp_desc = Pexp_ident {txt = Lident "todo"; _}; _}, args)
           when check_todo ->
           List.iter (fun (_, arg) -> self.expr self arg) args
         | Pexp_ident {txt = Lident "todo"; _} when check_todo ->
           refuse expr.pexp_loc "apply todo directly before a fixture call"
         | _ -> Ast_iterator.default_iterator.expr self expr)} in
  let rec iter_todo =
    lazy (make_iterator true (fun () -> Lazy.force iter_todo)) in
  let iter_active = make_iterator false (fun () -> Lazy.force iter_todo) in
  List.iter (fun item ->
      match item.pstr_desc with
      | Pstr_value (_, bindings) ->
        List.iter (fun binding ->
            match binding_name binding.pvb_pat with
            | Some "tests" -> iter_active.expr iter_active binding.pvb_expr
            | _ -> ()) bindings
      | _ -> ()) ast;
  if Hashtbl.length fixtures = 0 then failwith ("no fixture calls in " ^ path);
  fixtures

let read_suite_lists path ast fixtures =
  let expected_rejections = ref None in
  let must_decide = ref None in
  List.iter (fun item ->
      match item.pstr_desc with
      | Pstr_value (_, bindings) ->
        List.iter (fun binding ->
            match binding_name binding.pvb_pat with
            | Some "expected_rejections" ->
              if Option.is_some !expected_rejections then
                refuse binding.pvb_loc "duplicate expected_rejections binding";
              expected_rejections :=
                Some (read_list_expr read_string_pair binding.pvb_expr)
            | Some "must_decide" ->
              if Option.is_some !must_decide then
                refuse binding.pvb_loc "duplicate must_decide binding";
              must_decide :=
                Some (read_list_expr string_literal binding.pvb_expr)
            | _ -> ()) bindings
      | _ -> ()) ast;
  let er_list =
    match !expected_rejections with
    | Some xs -> xs
    | None -> failwith ("missing expected_rejections binding in " ^ path) in
  let md_list =
    match !must_decide with
    | Some xs -> xs
    | None -> failwith ("missing must_decide binding in " ^ path) in
  let er_tbl = Hashtbl.create 32 in
  List.iter (fun (name, issue) ->
      if Hashtbl.mem er_tbl name then
        failwith ("duplicate expected_rejections entry " ^ name);
      if not (Hashtbl.mem fixtures name) then
        failwith ("expected_rejections entry not in tests: " ^ name);
      Hashtbl.replace er_tbl name issue) er_list;
  let md_tbl = Hashtbl.create 32 in
  List.iter (fun name ->
      if Hashtbl.mem md_tbl name then
        failwith ("duplicate must_decide entry " ^ name);
      if not (Hashtbl.mem fixtures name) then
        failwith ("must_decide entry not in tests: " ^ name);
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

let check_no_tsv_control field value =
  if String.contains value '\t' || String.contains value '\n' || String.contains value '\r' then
    failwith (Printf.sprintf "forbidden control character in %s: %S" field value)

let () =
  let list_mode, source, table =
    match Sys.argv with
    | [| _; source; table |] when source <> "--list" -> false, source, table
    | [| _; "--list"; source; table |] -> true, source, table
    | _ ->
      Printf.eprintf "Usage: %s [--list] <InvarGenTTest.ml> <programs.tsv>\n" Sys.argv.(0);
      exit 2 in
  let ast = parse_source source in
  let fixtures = read_fixtures ~check_todo:list_mode source ast in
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
