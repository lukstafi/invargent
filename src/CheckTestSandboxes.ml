(* Check that everything `dune test` runs has [(sandbox always
   preserve_file_kind)] among its [deps]. In such a sandbox a test fails when it
   reads a file that its rule does not declare.

   Usage: CheckTestSandboxes.exe READ... -- FOUND...
   READ are the dune files to check, as src/dune lists them, and FOUND those
   that Dune finds in the tree. The two must agree, so a dune file that is
   added or removed fails the check until the list follows.

   The check reads the S-expressions and decides on the heads of lists:
   - [test] and [tests] stanzas always run. So does a [rule] with an alias,
     unless [by_hand] lists all its aliases: Dune also makes aliases of its own
     for tests, such as runtest-NAME, and runs the rules attached to those.
   - A rule in [by_hand] runs when the [deps] of something that runs name its
     alias. An alias counts under its last path component, whatever its
     directory.
   - Dune gives a [cram] test a sandbox of its own, so its stanza may leave the
     field out but may not ask for another.
   - Libraries, executables and the other heads in [runs_nothing] run no test.
   Any other head, [inline_tests], an [include] among the [deps] of something
   that runs, an alias whose name has a variable or ends in a dot component, a
   block string, and an escape in a string other than those for a quote, a
   backslash and a newline are refused, because they could hide a test from the
   check.

   It does not look at what an action runs, so an OCaml test needs the sandbox
   as much as a Python one. It does not check the rules that build what a test
   uses. *)

type sexp = Atom of string | List of int * sexp list  (* with its line *)

let fail file line fmt =
  Printf.ksprintf (fun s -> failwith (Printf.sprintf "%s:%d: %s" file line s)) fmt

(* Dune's syntax without block strings and with three escapes. *)
let parse file text =
  let n = String.length text in
  let line = ref 1 in
  let rec skip_comment i = if i < n && text.[i] <> '\n' then skip_comment (i + 1) else i in
  (* The contents of the string from [i] on, and where it ends. *)
  let rec string buf i =
    if i >= n then fail file !line "unterminated string"
    else match text.[i] with
      | '"' -> Buffer.contents buf, i + 1
      | '\\' ->
        (match if i + 1 < n then text.[i + 1] else ' ' with
         | '"' | '\\' as c -> Buffer.add_char buf c
         | 'n' -> Buffer.add_char buf '\n'
         | _ -> fail file !line "unsupported escape in a string");
        string buf (i + 2)
      | c ->
        if c = '\n' then incr line;
        Buffer.add_char buf c;
        string buf (i + 1) in
  let rec atom_end i =
    if i < n && not (String.contains " \t\r\n\012();\"" text.[i]) then atom_end (i + 1)
    else i in
  (* The elements up to the closing parenthesis of the list opened at [opened],
     or up to the end of the file when there is none. *)
  let rec items opened acc i =
    if i >= n then
      match opened with
      | None -> List.rev acc, i
      | Some l -> fail file l "unclosed parenthesis"
    else match text.[i] with
      | '\n' -> incr line; items opened acc (i + 1)
      | ' ' | '\t' | '\r' | '\012' -> items opened acc (i + 1)
      | ';' -> items opened acc (skip_comment i)
      | '(' ->
        let l = !line in
        let elements, i = items (Some l) [] (i + 1) in
        items opened (List (l, elements) :: acc) i
      | ')' ->
        if opened = None then fail file !line "unopened parenthesis";
        List.rev acc, i + 1
      | '"' ->
        if i + 2 < n && text.[i + 1] = '\\' && String.contains "|>" text.[i + 2] then
          fail file !line "block strings are not supported";
        let contents, stop = string (Buffer.create 16) (i + 1) in
        items opened (Atom contents :: acc) stop
      | _ ->
        let stop = atom_end i in
        items opened (Atom (String.sub text i (stop - i)) :: acc) stop in
  fst (items None [] 0)

let runs_nothing =
  ["library"; "executable"; "executables"; "ocamllex"; "ocamlyacc"; "documentation";
   "env"; "dirs"; "data_only_dirs"]

(* The aliases that `dune test` does not build. *)
let by_hand =
  ["default"; "doc"; "doc-private"; "api-index-check"; "manual-check"; "pdf";
   "paper"; "paper-check"; "paper-lag"]

(* The contents of every field [name] of a stanza. *)
let field name fields =
  List.filter_map (function
      | List (_, Atom head :: contents) when head = name -> Some contents
      | _ -> None) fields
  |> List.concat

let rec lists = function
  | Atom _ -> []
  | List (_, elements) as l -> l :: List.concat_map lists elements

let alias_name file line name =
  let last = Filename.basename name in
  if String.contains name '%' || last = "." || last = ".." then
    fail file line "cannot tell which alias %s is" name;
  last

let alias_names file line =
  List.map (function
      | Atom name -> alias_name file line name
      | List _ -> fail file line "expected the name of an alias")

type stanza = {
  file : string;
  line : int;
  kind : [`Test | `Cram | `Rule | `Alias];
  aliases : string list;  (* that run it *)
  deps : sexp list;
}

let stanza file = function
  | Atom a -> fail file 1 "expected a stanza, not %s" a
  | List (line, Atom head :: fields) ->
    let make kind aliases = Some {file; line; kind; aliases; deps = field "deps" fields} in
    (match head with
     | "test" | "tests" -> make `Test ["runtest"]
     | "cram" -> make `Cram ["runtest"]
     | "rule" ->
       make `Rule (alias_names file line (field "alias" fields @ field "aliases" fields))
     | "alias" -> make `Alias (alias_names file line (field "name" fields))
     | _ when List.mem head runs_nothing ->
       if List.exists (function
           | List (_, Atom "inline_tests" :: _) | Atom "inline_tests" -> true
           | _ -> false) fields then
         fail file line "inline_tests are not supported";
       None
     | _ -> fail file line "unknown stanza %s: say in src/CheckTestSandboxes.ml whether \
                            it can run a test" head)
  | List (line, _) -> fail file line "expected a stanza"

(* The aliases that the dependencies of a stanza name. *)
let needed {file; deps; _} =
  List.concat_map lists deps
  |> List.concat_map (function
      | List (line, Atom ("alias" | "alias_rec") :: names) -> alias_names file line names
      | List (line, Atom "include" :: _) ->
        fail file line "the deps of a test may not come from another file"
      | _ -> [])

(* The stanzas that run, given those that do not run on their own account. *)
let rec reached runs others =
  let aliases = List.concat_map needed runs in
  let more, others =
    List.partition (fun s -> List.exists (fun a -> List.mem a aliases) s.aliases) others in
  if more = [] then runs else runs @ reached more others

let sandboxed {kind; deps; _} =
  let fields = List.filter_map (function
      | List (_, Atom "sandbox" :: modes) -> Some modes
      | _ -> None) deps in
  match kind, fields with
  | `Alias, _ | `Cram, [] -> true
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
     let stanzas = List.concat_map (fun file ->
         In_channel.with_open_bin file In_channel.input_all
         |> parse file |> List.filter_map (stanza file))
         (List.filter (fun file -> List.mem file found) read) in
     let runs, others =
       List.partition (fun s -> List.exists (fun a -> not (List.mem a by_hand)) s.aliases)
         stanzas in
     let runs = reached runs others in
     if not (List.exists (fun s -> s.kind <> `Alias) runs) then report "no test found";
     List.iter (fun s ->
         if not (sandboxed s) then
           report "%s:%d: this has no (sandbox always preserve_file_kind) in its deps. Only \
                   the aliases in by_hand, in src/CheckTestSandboxes.ml, may do without."
             s.file s.line)
       runs
   with Failure message -> report "%s" message);
  if !problems > 0 then exit 1
