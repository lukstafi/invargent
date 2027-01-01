(* Check that everything `dune test` runs has an [(env_var NAME)] among its
   [deps] for each environment variable that its sources read. Dune keeps the
   result of a test, so without the declaration a change of the variable does not
   run the test again.

   Usage: CheckTestVariables.exe DUNE... -- SOURCE...
   DUNE are the dune files of the tree, and SOURCE its Python scripts and cram
   tests, and all OCaml files of each directory that has any. A source that a test
   needs and that is not among them fails the check.

   [TestStanzas] finds what runs, and [VariableReads] lists the forms in which a
   source names a variable. The sources of a test are
   - the modules of its stanza;
   - the [.py] and [.ml] files that its [deps] and its action name. If one is a
     script, also the [.py] files that a [glob_files], [glob_files_rec] or
     [source_tree] takes in. The sandbox makes a script declare what it imports;
   - the cram test that the stanza applies to. One without a stanza has no
     declarations;
   - the words of its action, since a command may stand in the dune file;
   - for each of this project's programs that it runs, the modules of that program,
     and for each program and test the modules of the libraries it is built from.

   An action may also set a variable itself, with a [setenv] around all of it.
   The [deps] may name other files with the extensions in [data] only, and
   [modules] may list names only, each spelled as its file is. What else could
   hide a source is refused.

   The check does not read libraries from elsewhere (OUnit has variables of its
   own) or programs from elsewhere such as z3. The OCaml files that a test takes
   by a glob are data for it, and so are the scripts where it names none, as here.
   A Python script that looks for a program with shutil.which or starts one
   by its bare name reads PATH unseen.
   The check does not find a declaration that nothing needs. *)
open TestStanzas

(* What may stay undeclared, and in which source if not in all. Dune sets the
   first for each action, to the root of the workspace. The test of the second
   source sets the variable for each run of it. In the third, the variable only
   says where temporary files go. *)
let exempt =
  ["DUNE_SOURCEROOT", None;
   "GITHUB_ACTIONS", Some "doc/icfp27/paper_digest.py";
   "RUNNER_TEMP", Some "doc/icfp27/test_gen_numbers.py"]

(* The rule that names the first counts the lines of the others and runs neither. *)
let line_counter, counted =
  "doc/icfp27/test_gen_numbers.py", ["src/Checker.ml"; "src/Smt.ml"]

let is_exempt name file =
  List.exists (fun (n, source) -> n = name && (source = None || source = Some file)) exempt

(* The names and extensions of files that are no program. *)
let data =
  [".tsv"; ".csv"; ".gadt"; ".json"; ".txt"; ".md"; ".tex"; ".toml"; ".yml"; ".lean";
   ".sexp"; ".mly"; "lean-toolchain"; "dune"]

(* [path] as seen from the root, where [dir] is the directory of its dune file. *)
let resolve dir path =
  let rec walk dir = function
    | [] -> dir
    | ("." | "") :: rest -> walk dir rest
    | ".." :: rest -> walk (match dir with [] -> [] | _ :: up -> up) rest
    | ("%{project_root}" | "%{workspace_root}") :: rest -> walk [] rest
    | part :: rest -> walk (part :: dir) rest in
  walk [] (String.split_on_char '/' dir @ String.split_on_char '/' path)
  |> List.rev |> String.concat "/"

(* Each KIND and NAME of a %{KIND:NAME} in a word. *)
let pforms word =
  String.split_on_char '%' word
  |> List.filter_map (fun part ->
      match String.index_opt part ':', String.index_opt part '}' with
      | Some colon, Some stop when part.[0] = '{' && colon < stop ->
        Some (String.sub part 1 (colon - 1), String.sub part (colon + 1) (stop - colon - 1))
      | _ -> None)

let directory s = Filename.dirname s.file

let atoms s name = List.map (function
    | Atom a -> a
    | List _ -> fail s.file s.line "expected a list of names in %s" name) (field name s.fields)

let names s = atoms s "name" @ atoms s "names"

let module_files sources s =
  let dir = directory s in
  match atoms s "modules" with
  | [] ->
    (match List.filter (fun file ->
         Filename.extension file = ".ml"
         && resolve "" (Filename.dirname file) = resolve "" dir) sources with
     | [] -> fail s.file s.line "the stanza lists no modules, and no OCaml file of its \
                                 directory is among the sources"
     | found -> found)
  | modules ->
    List.map (fun m ->
        if not (String.for_all (function
            | 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' | '\'' -> true | _ -> false) m) then
          fail s.file s.line "cannot tell which modules %s are" m;
        resolve dir (m ^ ".ml")) modules

(* The modules of a stanza and of this project's libraries below it. *)
let linked_files stanzas sources s =
  let rec walk seen = function
    | [] -> seen
    | s :: rest when List.memq s seen -> walk seen rest
    | s :: rest ->
      let below = atoms s "libraries" in
      let is_below l = l.kind = `Library && List.exists (fun n -> List.mem n below) (names l) in
      walk (s :: seen) (List.filter is_below stanzas @ rest) in
  List.concat_map (module_files sources) (walk [] [s])

(* The variables that [deps] declares, and those that the action sets. *)
let declared {deps; fields; _} =
  let rec set = function
    | [List (_, Atom "setenv" :: Atom name :: _ :: action)] -> name :: set action
    | [List (_, Atom "chdir" :: _ :: action)] -> set action
    | _ -> [] in
  List.concat_map lists deps
  |> List.concat_map (function
      | List (_, [Atom "env_var"; Atom name]) -> [name]
      | _ -> [])
  |> List.append (set (field "action" fields))

let is_script file = Filename.extension file = ".py"

let rec words = function
  | Atom a -> [a]
  | List (_, elements) -> List.concat_map words elements

let cram_test s = match field "applies_to" s.fields with
  | [Atom test] when test <> ":whole_subtree" -> resolve (directory s) (test ^ ".t")
  | _ -> fail s.file s.line "a cram stanza has to apply to one test"

(* The sources of a stanza that runs. *)
let source_files stanzas sources ({file; line; kind; fields; deps; _} as s) =
  let dir = directory s in
  let counts_lines =
    List.exists (fun w -> resolve dir w = line_counter) (List.concat_map words deps) in
  let named path =
    let path = resolve dir path in
    match Filename.extension path with
    | ".py" -> [path]
    | ".ml" -> if counts_lines && List.mem path counted then [] else [path]
    | ".exe" ->
      (match List.filter (fun p ->
           List.mem p.kind [`Program; `Test]
           && List.exists (fun n -> resolve (directory p) (n ^ ".exe") = path) (names p))
           stanzas with
       | [] -> fail file line "no stanza builds %s" path
       | found -> List.concat_map (linked_files stanzas sources) found)
    | extension ->
      if not (List.mem extension data || List.mem (Filename.basename path) data) then
        fail file line "cannot tell whether %s is a program: say in \
                        src/CheckTestVariables.ml" path;
      [] in
  let rec dep = function
    | Atom a ->
      (match pforms a with
       | ["dep", path] | ["exe", path] -> named path
       | _ -> named a)
    | List (_, Atom ("sandbox" | "env_var" | "alias" | "alias_rec") :: _) -> []
    | List (_, [Atom ("glob_files" | "glob_files_rec" | "source_tree"); Atom _]) -> []
    | List (_, Atom head :: deps) when head = "file" || String.starts_with ~prefix:":" head ->
      List.concat_map dep deps
    | List (line, _) -> fail file line "unknown kind of dependency" in
  (* Counts a pattern such as *.{py,txt} in, whatever stands in the braces. *)
  let may_match_script pattern =
    let extension = Filename.extension pattern in
    List.mem extension [""; ".py"]
    || String.exists (fun c -> String.contains "*?[]{}" c) extension in
  (* The scripts that a dependency takes in without their names. *)
  let taken_in = function
    | List (_, [Atom ("glob_files" | "glob_files_rec" | "source_tree" as head); Atom path]) ->
      let path = resolve dir path in
      let tree = head = "source_tree" in
      let top = if tree then path else resolve "" (Filename.dirname path) in
      List.filter (fun s ->
          is_script s && (tree || may_match_script path)
          && (if head = "glob_files" then resolve "" (Filename.dirname s) = top
              else top = "" || String.starts_with ~prefix:(top ^ "/") s)) sources
    | _ -> [] in
  (* [cwd] is the directory in which that part of the action runs. *)
  let rec in_action cwd = function
    | List (_, Atom "chdir" :: Atom cwd' :: action) ->
      List.concat_map (in_action (resolve cwd cwd')) action
    | List (_, elements) -> List.concat_map (in_action cwd) elements
    | Atom a ->
      match pforms a with
      | [] when List.mem (Filename.extension a) [".py"; ".ml"; ".exe"] ->
        named ("%{workspace_root}/" ^ resolve cwd a)
      | found ->
        List.concat_map (function
            | ("dep" | "exe"), path -> named path
            | "bin", name ->
              List.filter (fun p -> List.mem name (atoms p "public_name" @ atoms p "public_names"))
                stanzas
              |> List.concat_map (linked_files stanzas sources)
            | _ -> []) found in
  let own = match kind with
    | `Test -> linked_files stanzas sources s
    | `Cram -> [cram_test s]
    | _ -> [] in
  let files =
    own @ List.concat_map dep deps
    @ List.concat_map (in_action dir) (field "action" fields) in
  (if List.exists is_script files then
     List.concat_map taken_in (List.concat_map lists deps) @ files
   else files)
  |> List.sort_uniq compare

(* What a text names, with the line. *)
let reads scan text =
  let found = ref [] in
  let line offset =
    String.fold_left (fun n c -> if c = '\n' then n + 1 else n) 1 (String.sub text 0 offset) in
  scan (fun offset form -> found := (line offset, form) :: !found)
    (Lexing.from_string text);
  List.rev !found

let () =
  let rec split files = function
    | "--" :: sources -> List.rev files, sources
    | file :: rest -> split (file :: files) rest
    | [] -> prerr_endline "usage: CheckTestVariables.exe DUNE... -- SOURCE..."; exit 2 in
  let dune_files, sources = split [] (List.tl (Array.to_list Sys.argv)) in
  let problems = ref 0 in
  let report fmt = Printf.ksprintf (fun s -> incr problems; print_endline s) fmt in
  let read file = In_channel.with_open_bin file In_channel.input_all in
  let reads_of = Hashtbl.create 97 in
  let file_reads stanza file =
    if not (List.mem file sources) then
      fail stanza.file stanza.line "%s is not among the sources. Add it to the rule of \
                                    CheckTestVariables in src/dune" file;
    match Hashtbl.find_opt reads_of file with
    | Some found -> found
    | None ->
      let scan =
        if Filename.extension file = ".t" then VariableReads.scan_shell
        else VariableReads.scan in
      let found = reads scan (read file) in
      Hashtbl.add reads_of file found;
      found in
  (try
     let stanzas = List.concat_map read_stanzas dune_files in
     let runs = running stanzas in
     let applied =
       List.filter_map (fun s -> if s.kind = `Cram then Some (cram_test s) else None) runs in
     let bare =
       List.filter (fun file -> Filename.extension file = ".t" && not (List.mem file applied))
         sources
       |> List.map (fun file ->
           let test = Filename.remove_extension (Filename.basename file) in
           {file; line = 1; kind = `Cram; aliases = []; deps = [];
            fields = [List (1, [Atom "applies_to"; Atom test])]}) in
     if not (List.exists (fun s -> s.kind <> `Alias) runs) then report "no test found";
     List.iter (fun s ->
         let declared = declared s in
         let check file (line, form) =
           match form with
           | VariableReads.Unknown form ->
             report "%s:%d: cannot tell which variable this names: %s" file line form;
             []
           | Variable name ->
             if List.mem name declared || is_exempt name file then []
             else [name, Printf.sprintf "%s:%d" file line] in
         let missing =
           List.concat_map (fun file -> List.concat_map (check file) (file_reads s file))
             (source_files stanzas sources s)
           @ List.concat_map (fun (_, form) -> check s.file (s.line, form))
             (List.concat_map words (field "action" s.fields)
              |> String.concat "\n" |> reads VariableReads.scan) in
         List.sort_uniq (fun (a, _) (b, _) -> compare a b) missing
         |> List.iter (fun (name, place) ->
             report "%s:%d: this has no (env_var %s) in its deps, but %s names the variable"
               s.file s.line name place))
       (runs @ bare)
   with Failure message -> report "%s" message);
  if !problems > 0 then exit 1
