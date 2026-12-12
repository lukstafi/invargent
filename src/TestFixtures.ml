let fixture_dir dir probe =
  let local = Filename.concat "." dir in
  if Sys.file_exists (Filename.concat local probe) then local
  else Filename.concat ".." dir

let fixture_path ?(check_file=false) dir name =
  let probe = if check_file then name ^ ".gadt" else "" in
  Filename.concat (fixture_dir dir probe) name

let example_path = fixture_path ~check_file:true "examples"

(** Replaces every occurrence of [sub] in [text], failing if there is none.
    Use this for fixture edits so a stale fragment does not pass silently. *)
let replace_all text ~sub ~by =
  let n = String.length text and m = String.length sub in
  if m = 0 then invalid_arg "TestFixtures.replace_all: empty pattern";
  let buf = Buffer.create n in
  let rec go i found =
    if i + m > n then (
      Buffer.add_string buf (String.sub text i (n - i));
      if not found then failwith ("no " ^ sub))
    else if String.sub text i m = sub then (Buffer.add_string buf by; go (i + m) true)
    else (Buffer.add_char buf text.[i]; go (i + 1) found) in
  go 0 false;
  Buffer.contents buf

(** Replaces every occurrence of [sub] in [s], allowing [sub] to be absent.
    Use this for normalizing output; fixture edits must use {!replace_all}. *)
let substitute_all ~sub ~by s =
  let n = String.length sub in
  let buf = Buffer.create (String.length s) in
  let rec go i =
    if i > String.length s - n then Buffer.add_string buf (String.sub s i (String.length s - i))
    else if String.sub s i n = sub then (Buffer.add_string buf by; go (i + n))
    else (Buffer.add_char buf s.[i]; go (i + 1)) in
  if n = 0 then s else (go 0; Buffer.contents buf)

(** Runs [f ()] under [Strategy.without []] (clearing and restoring the
    reached-strategy log while preserving any enclosing disabled set) and
    returns its result together with the strategies reached during [f ()]. *)
let reached_during f =
  Strategy.without [] (fun () ->
      let res = f () in
      res, Strategy.reached ())

let constructor_loc line =
  let pos col = {Lexing.dummy_pos with pos_lnum = line; pos_bol = 0; pos_cnum = col} in
  Defs.make_loc (pos 9) (pos 10)

let duplicate_k =
  "Cannot declare constructor K: K is already declared at line 2, characters 9-10"

let duplicate_program =
  let open Terms in
  let k line = ValConstr (None, CNam "K", [], [], [], CNam "T", [], constructor_loc line) in
  [TypConstr (None, CNam "T", [], Defs.dummy_loc); k 2; k 4]

let assert_duplicate_program run =
  match run () with
  | _ -> OUnit.assert_failure "accepted the second declaration of K"
  | exception Defs.Report_toplevel (msg, Some loc) ->
    OUnit.assert_equal ~printer:Fun.id duplicate_k msg;
    OUnit.assert_equal (constructor_loc 4) loc

let assert_constructor_refused ?(parse=Parser.program) ?(column=9) ?(first_column=9)
    ?first ~line name source =
  Terms.reset_state ();
  let detail = match first with
    | None -> "is a constructor of the built-in Bool"
    | Some n ->
      Printf.sprintf "is already declared at line %d, characters %d-%d"
        n first_column (first_column + String.length name) in
  let expected = Printf.sprintf "Cannot declare constructor %s: %s %s" name name detail in
  match parse Lexer.token (Lexing.from_string source) with
  | _ -> OUnit.assert_failure ("accepted declaration of " ^ name ^ " in " ^ source)
  | exception Defs.Report_toplevel (msg, Some loc) ->
    OUnit.assert_equal ~msg:source ~printer:Fun.id expected msg;
    let check p col =
      OUnit.assert_equal ~msg:source ~printer:string_of_int line p.Lexing.pos_lnum;
      OUnit.assert_equal ~msg:source ~printer:string_of_int col (p.pos_cnum - p.pos_bol) in
    check loc.beg_pos column;
    check loc.end_pos (column + String.length name)
