(* Usage: ocaml hole_programs.ml FILE...
          ocaml hole_programs.ml -first NAME FILE
   Read OCaml sources with the compiler's own lexer. For each string that holds
   a "?", print the string's length in bytes, a newline and the string. A string
   is a literal, or literals joined by [^]. In such a chain, a name stands for the last string that an
   earlier [let name = ...] gave it. Any other operand ends the chain, and
   what stands on either side of it is read on its own. Scopes, applications
   and format directives are not read. A lexical error stops the script.
   With [-first], print in the same way the literal of the first [let NAME = ...]
   in the file, and stop when there is none or when [^] follows the literal. *)
#directory "+compiler-libs";;
#load "ocamlcommon.cma";;

let tokens path =
  let source = In_channel.with_open_bin path In_channel.input_all in
  let lexbuf = Lexing.from_string source in
  Location.init lexbuf path;
  Lexer.init ();
  let rec read acc = match Lexer.token lexbuf with
    | Parser.EOF -> List.rev acc
    | token -> read (token :: acc) in
  read []

let print text = Printf.printf "%d\n%s" (String.length text) text

let programs path =
  let named = Hashtbl.create 64 in
  let operand = function
    | Parser.STRING (text, _, _) -> Some text
    | Parser.LIDENT name -> Hashtbl.find_opt named name
    | _ -> None in
  let rec chain text = function
    | Parser.INFIXOP1 "^" :: token :: rest as all ->
      (match operand token with
       | Some more -> chain (text ^ more) rest
       | None -> text, all)
    | rest -> text, rest in
  let emit text = if String.contains text '?' then print text in
  let rec scan = function
    | Parser.LET :: LIDENT name :: EQUAL :: token :: rest when operand token <> None ->
      let text, rest = chain (Option.get (operand token)) rest in
      emit text;
      Hashtbl.replace named name text;
      scan rest
    | token :: rest ->
      (match token, operand token, rest with
       | Parser.LIDENT _, Some _, Parser.INFIXOP1 "^" :: _ | Parser.STRING _, Some _, _ ->
         let text, rest = chain (Option.get (operand token)) rest in
         emit text;
         scan rest
       | _ -> scan rest)
    | [] -> () in
  scan (tokens path)

let first name path =
  let rec find = function
    | Parser.LET :: LIDENT bound :: EQUAL :: STRING (text, _, _) :: rest
      when bound = name && not (List.mem (Parser.INFIXOP1 "^") (List.take 1 rest)) ->
      print text
    | Parser.LET :: LIDENT bound :: EQUAL :: _ when bound = name ->
      failwith (path ^ ": the first " ^ name ^ " is not one string literal")
    | _ :: rest -> find rest
    | [] -> failwith (path ^ " binds no " ^ name) in
  find (tokens path)

let () =
  set_binary_mode_out stdout true;
  match List.tl (Array.to_list Sys.argv) with
  | ["-first"; name; path] -> first name path
  | paths -> List.iter programs paths
