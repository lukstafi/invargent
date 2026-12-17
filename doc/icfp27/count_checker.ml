(* Usage: ocaml count_checker.ml ROOT
   Read only src/Checker.ml and src/Smt.ml under ROOT, in full. Count each
   nonblank physical line after removing OCaml comments, including docstrings.
   Keep literals and code beside comments. Do not follow module dependencies
   or select functions by name. A lexical error stops generation. The only
   output is a TeX macro on stdout. *)
#directory "+compiler-libs";;
#load "ocamlcommon.cma";;

let code_lines path =
  let source = In_channel.with_open_bin path In_channel.input_all in
  let lexbuf = Lexing.from_string source in
  Location.init lexbuf path;
  Lexer.init ();
  while Lexer.token lexbuf <> Parser.EOF do () done;
  (* The SMT printer uses "(*" for multiplication. Mask the compiler's
     comment spans so literals survive and lines on either side stay apart. *)
  let code = Bytes.of_string source in
  List.iter (fun (_, (loc : Location.t)) ->
      for i = loc.loc_start.pos_cnum to loc.loc_end.pos_cnum - 1 do
        if Bytes.get code i <> '\n' then Bytes.set code i ' '
      done)
    (Lexer.comments ());
  Bytes.to_string code |> String.split_on_char '\n'
  |> List.filter (fun line -> String.trim line <> "")
  |> List.length

let () =
  let count name = code_lines (Filename.concat Sys.argv.(1) name) in
  Printf.printf "\\newcommand{\\NCheckerLines}{%d}\n"
    (count "src/Checker.ml" + count "src/Smt.ml")
