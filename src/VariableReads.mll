(* Finds the environment variables that an OCaml or Python source, or a cram test,
   names, for [CheckTestVariables].

   Recognised forms (closed). NAME is in capitals, and a quote is single or double.
   - A word with the prefix of this project's variables, in code, a string or a
     comment. Whether the source reads the variable there does not matter.
   - getenv "NAME", and the same with getenv_opt and unsafe_getenv, also with a
     parenthesis before the quote.
   - getenv VALUE, where the name of the OCaml value or field ends in "variable".
     The string that it holds counts where the source has variable = "NAME" or
     variable:"NAME", also with a longer name that ends so.
   - os.environ["NAME"], os.environ.get("NAME" and "NAME" [not] in os.environ.
   - dict(os.environ, **os.environ, os.environ.items(), os.environ.copy() and
     Unix.environment, which copy the environment and name no variable.
   Any other use of these words is refused, in a comment too. So is a word that
   has the prefix but is no complete name, and a NAME that +, ^ or % extends.
   Of these forms, only a word with the prefix counts in a cram test.

   It does not see a name without the prefix that is taken from such a copy, or
   one whose string is cut before or inside the prefix. *)
{
type found =
  | Variable of string
  | Unknown of string  (* A form that could hide a variable. *)

(* In two parts, because the check reads this module too. *)
let prefix = "INVARGENT" ^ "_"

let prefixed word =
  let n = String.length word and p = String.length prefix in
  let rec find i =
    if i + p > n then None
    else if String.sub word i p = prefix then Some (String.sub word i (n - i))
    else find (i + 1) in
  let complete name =
    String.length name > p && name.[String.length name - 1] <> '_'
    && String.for_all (function 'A'..'Z' | '0'..'9' | '_' -> true | _ -> false) name in
  Option.map (fun name -> if complete name then Variable name else Unknown name) (find 0)
}

let blank = [' ' '\t' '\r' '\n']
let quote = ['"' '\'']
let word = ['a'-'z' 'A'-'Z' '0'-'9' '_']+
let name = ['A'-'Z'] ['A'-'Z' '0'-'9' '_']*
let value = (word '.')* ['a'-'z' '_'] ['a'-'z' 'A'-'Z' '0'-'9' '_' '\'']*
let getenv = "getenv" | "getenv_opt" | "unsafe_getenv"
let before_name =
  getenv blank* '('? blank* | "environ" blank* (".get" blank* '(' | '[') blank*
  | word? "variable" blank* ['=' ':'] blank*

(* Calls [found] with the offset of each form and what it names. *)
rule scan found = parse
  | before_name quote name quote blank* ['+' '^' '%']
    { found (Lexing.lexeme_start lexbuf) (Unknown (Lexing.lexeme lexbuf)); scan found lexbuf }
  | before_name quote (name as n) quote
  | quote (name as n) quote blank+ ("not" blank+)? "in" blank+ "os.environ"
    { found (Lexing.lexeme_start lexbuf) (Variable n); scan found lexbuf }
  | getenv blank+ (value as v)
    { if not (String.ends_with ~suffix:"variable" v) then
        found (Lexing.lexeme_start lexbuf) (Unknown (Lexing.lexeme lexbuf));
      scan found lexbuf }
  | "dict(" blank* "os.environ" | "**os.environ"
  | "environ" blank* '.' ("items" | "copy") blank* "()"
    { scan found lexbuf }
  | getenv | "getenvb" | "environ" | "environb"
  | word? "variable" blank* '=' blank* '"'
    { found (Lexing.lexeme_start lexbuf) (Unknown (Lexing.lexeme lexbuf)); scan found lexbuf }
  | word as w
    { Option.iter (found (Lexing.lexeme_start lexbuf)) (prefixed w); scan found lexbuf }
  | eof { () }
  | _ { scan found lexbuf }

(* The same for a shell text, where only the words with the prefix count. *)
and scan_shell found = parse
  | word as w
    { Option.iter (found (Lexing.lexeme_start lexbuf)) (prefixed w); scan_shell found lexbuf }
  | eof { () }
  | _ { scan_shell found lexbuf }
