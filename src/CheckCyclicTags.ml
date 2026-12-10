(* Check that the "cyclic" tag in bench/programs.tsv matches each fixture's
   parsed program.
   Recognised manifest columns (5, tab-separated): name, tier, flags, tags,
   note. Recognised tags (comma-separated, no whitespace or duplicates):
   "cyclic". Any other column count, empty program name, duplicate row,
   empty tag segment, duplicate tag, or unknown tag fails closed.
   For each manifest row, parses [<examples-dir>/<name>.gadt] with
   [InvarGenT.parse], normalizes it with [Infer.normalize_program], and
   checks [Cycles.program_has_direct_cycle] against the "cyclic" tag: a
   missing or unparseable fixture, an untagged direct constructor cycle
   (written or inferred), or a "cyclic" tag on a fixture without a direct
   constructor cycle fails closed. The single known untranslated OCaml
   fixture ("liquid_quicksort") is allowed to fail with "Syntax error" when
   untagged (matching [InvarGenTTest]); if it parses, it is checked like any
   other row.
   Non-recursive aliases to external folded domains and the table's tiers,
   flags, and notes are outside this check (those aliases reach [alias_reuse]
   dynamically, and [CheckProgramFlags] validates flags and controls). *)

let check_fixture report examples_dir name tags =
  let path = Filename.concat examples_dir (name ^ ".gadt") in
  if not (Sys.file_exists path) then
    report (Printf.sprintf "%s: missing fixture %s" name path)
  else
    let tagged_cyclic = List.mem "cyclic" tags in
    Terms.reset_state ();
    Infer.reset_state ();
    Defs.current_file_name := path;
    match
      In_channel.with_open_text path (fun ch ->
          let lexbuf = Lexing.from_channel ch in
          Lexing.set_filename lexbuf path;
          let parsed = InvarGenT.parse lexbuf in
          Cycles.program_has_direct_cycle (Infer.normalize_program parsed))
    with
    | true when not tagged_cyclic ->
      report (Printf.sprintf
                "%s: direct constructor cycle is missing the \"cyclic\" tag" name)
    | false when tagged_cyclic ->
      report (Printf.sprintf
                "%s: tagged \"cyclic\" but has no direct constructor cycle" name)
    | _ -> ()
    | exception Defs.Report_toplevel ("Syntax error", _)
      when ProgramManifest.is_untranslated name && not tagged_cyclic -> ()
    | exception Defs.Report_toplevel (msg, _) ->
      report (Printf.sprintf "%s: failed to parse fixture %s: %s" name path msg)
    | exception exn ->
      report (Printf.sprintf "%s: failed to inspect fixture %s: %s"
                name path (Printexc.to_string exn))

let () =
  let table, examples_dir =
    match Sys.argv with
    | [| _; table; examples_dir |] -> table, examples_dir
    | _ ->
      Printf.eprintf "usage: %s <programs.tsv> <examples-dir>\n" Sys.argv.(0);
      exit 2 in
  let seen = Hashtbl.create 256 in
  let failures = ref 0 in
  let report message =
    incr failures;
    Printf.eprintf "%s: %s\n" table message in
  ProgramManifest.iter_rows ~report table (fun name _ tags ->
      if Hashtbl.mem seen name then
        report (Printf.sprintf "duplicate row for %s" name)
      else
        Hashtbl.replace seen name ();
      match ProgramManifest.validate_tags report name tags with
      | Ok parsed_tags -> check_fixture report examples_dir name parsed_tags
      | Error () -> ());
  if Hashtbl.length seen = 0 then
    report "manifest has no program rows";
  if !failures <> 0 then exit 1
