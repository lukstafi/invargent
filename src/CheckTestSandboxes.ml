(* Check that everything `dune test` runs has [(sandbox always
   preserve_file_kind)] among its [deps]. In such a sandbox a test fails when it
   reads a file that its rule does not declare.

   Usage: CheckTestSandboxes.exe READ... -- FOUND...
   READ are the dune files to check, as src/dune lists them, and FOUND those
   that Dune finds in the tree. The two must agree, so a dune file that is
   added or removed fails the check until the list follows.

   [TestStanzas] finds what runs, and refuses what could hide a test. Dune gives
   a [cram] test a sandbox of its own, so its stanza may leave the field out but
   may not ask for another.

   The check does not look at what an action runs, so an OCaml test needs the
   sandbox as much as a Python one. It does not check the rules that build what a
   test uses. *)
open TestStanzas

let sandboxed {kind; deps; _} =
  let fields = List.filter_map (function
      | List (_, Atom "sandbox" :: modes) -> Some modes
      | _ -> None) deps in
  match kind, fields with
  | (`Alias | `Library | `Program), _ | `Cram, [] -> true
  | _, [modes] -> modes = [Atom "always"; Atom "preserve_file_kind"]
  | _ -> false

let () =
  let rec split read = function
    | "--" :: found -> List.rev read, found
    | file :: rest -> split (file :: read) rest
    | [] -> prerr_endline "usage: CheckTestSandboxes.exe READ... -- FOUND..."; exit 2 in
  let read, found = split [] (List.tl (Array.to_list Sys.argv)) in
  let problems = ref 0 in
  let report fmt = Printf.ksprintf (fun s -> incr problems; print_endline s) fmt in
  let missing_from other = List.filter (fun file -> not (List.mem file other)) in
  List.iter (report "%s: missing from the tree") (missing_from found read);
  List.iter (report "%s: not checked. Add it to the rule of CheckTestSandboxes in src/dune")
    (missing_from read found);
  (try
     let runs =
       List.filter (fun file -> List.mem file found) read
       |> List.concat_map read_stanzas |> running in
     if not (List.exists (fun s -> s.kind <> `Alias) runs) then report "no test found";
     List.iter (fun s ->
         if not (sandboxed s) then
           report "%s:%d: this has no (sandbox always preserve_file_kind) in its deps. Only \
                   the aliases in by_hand, in src/TestStanzas.ml, may do without."
             s.file s.line)
       runs
   with Failure message -> report "%s" message);
  if !problems > 0 then exit 1
