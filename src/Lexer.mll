{
  open Parser
  open Defs
  open Terms
  open Lexing
  (* [after] counts the bytes of the lexeme that follow its newline. *)
  let incr_lineno ?(after = 0) lexbuf =
    let pos = lexbuf.lex_curr_p in
    lexbuf.lex_curr_p <- { pos with
      pos_lnum = pos.pos_lnum + 1;
      pos_bol = pos.pos_cnum - after;
    }
  let string_buff = Buffer.create 256
  let string_start_loc = ref dummy_loc
  let comment_start_loc = ref []
  let in_comment () = !comment_start_loc <> []
  let is_in_string = ref false
  let in_string () = !is_in_string

  let char_for_backslash = function
    | 'n' -> '\010'
    | 'r' -> '\013'
    | 'b' -> '\008'
    | 't' -> '\009'
    | c   -> c

  let curr_loc lexbuf =
    make_loc lexbuf.lex_curr_p lexbuf.lex_curr_p

  let integer lexbuf num =
    try INT (int_of_string num) with Failure _ ->
      let loc = make_loc (lexeme_start_p lexbuf) (lexeme_end_p lexbuf) in
      raise (Report_toplevel ("Numeric literal exceeds the source coefficient range", Some loc))

  (* [c] is one UTF-8 character or one byte that belongs to none. The code
     point tells apart characters that look alike or print as nothing, such
     as a no-break space. It stands alone for a character that would break
     the line of the message or reorder it: the controls U+0080 to U+009F,
     the two separators and the marks of bidirectional text. *)
  let show_character c =
    let decoded = String.get_utf_8_uchar c 0 in
    if c.[0] >= ' ' && c.[0] <= '~' then c
    else if c.[0] < '\128' then Char.escaped c.[0]
    else if Uchar.utf_decode_is_valid decoded then
      (match Uchar.to_int (Uchar.utf_decode_uchar decoded) with
       | code when code <= 0x9F || code = 0x61C || code = 0x200E || code = 0x200F
                   || (code >= 0x2028 && code <= 0x202E)
                   || (code >= 0x2066 && code <= 0x2069) -> Printf.sprintf "U+%04X" code
       | code -> Printf.sprintf "%s (U+%04X)" c code)
    else Printf.sprintf "\\x%02X (not UTF-8)" (Char.code c.[0])

  let refuse_lexeme lexbuf what =
    let loc = make_loc (lexeme_start_p lexbuf) (lexeme_end_p lexbuf) in
    raise (Report_toplevel ("Lexer error: " ^ what, Some loc))

  let char_for_decimal_code lexbuf i =
    let c = 100 * (Char.code(Lexing.lexeme_char lexbuf i) - 48) +
              10 * (Char.code(Lexing.lexeme_char lexbuf (i+1)) - 48) +
              (Char.code(Lexing.lexeme_char lexbuf (i+2)) - 48) in
    if (c < 0 || c > 255) then
      if in_comment ()
      then 'x'
      else refuse_lexeme lexbuf ("illegal escape sequence " ^ lexeme lexbuf)
    else Char.chr c
        
  let char_for_hexadecimal_code lexbuf i =
    let d1 = Char.code (Lexing.lexeme_char lexbuf i) in
    let val1 = if d1 >= 97 then d1 - 87
      else if d1 >= 65 then d1 - 55
      else d1 - 48 in
    let d2 = Char.code (Lexing.lexeme_char lexbuf (i+1)) in
    let val2 = if d2 >= 97 then d2 - 87
      else if d2 >= 65 then d2 - 55
      else d2 - 48 in
    Char.chr (val1 * 16 + val2)

  let store_lexeme lexbuf =
    let s = Lexing.lexeme lexbuf in
    Buffer.add_string string_buff s

  (* Signature output copies doc comments verbatim, including the escapes
     that delimit strings inside them. *)
  let store_string_escape lexbuf decode =
    if in_comment () then store_lexeme lexbuf
    else Buffer.add_char string_buff (decode ())
}
let digit = ['0'-'9']
let lowercase = ['a'-'z']
let uppercase = ['A'-'Z']
let ident_body = lowercase | uppercase | digit | '_' | '''
let ocaml_ident_body = ident_body | ['\128'-'\255']
let ocaml_ident = (uppercase | lowercase | '_' | ['\128'-'\255']) ocaml_ident_body*
let ocaml_blank = [' ' '\t' '\012']
let ocaml_extension = '%' '%'? ocaml_ident ('.' ocaml_ident)*
let ocaml_delimiter = ['a'-'z' '_']*
let ocaml_string = '"' ([^ '"' '\\'] | '\\' _)* '"'
let hex_digit = ['0'-'9' 'a'-'f' 'A'-'F']
let oct_digit = ['0'-'7']
(* An unmatched closing quote can pair with the next opening quote and
   expose a literal ']' or '"' to the enclosing attribute or comment. *)
let ocaml_char = '''
  ([^ '\\' ''' '\n' '\r'] | '\r'* '\n'
   | '\\' (['\\' '"' ''' 'n' 't' 'b' 'r' ' '] | digit digit digit
           | 'x' hex_digit hex_digit | 'o' ['0'-'3'] oct_digit oct_digit)) '''
let newline = '\n' | "\r\n"
let utf8_tail = ['\128'-'\191']
(* The well-formed sequences of several bytes: no overlong form, no surrogate
   and nothing past U+10FFFF. *)
let utf8_multibyte =
    ['\194'-'\223'] utf8_tail
  | '\224' ['\160'-'\191'] utf8_tail
  | ['\225'-'\236' '\238' '\239'] utf8_tail utf8_tail
  | '\237' ['\128'-'\159'] utf8_tail
  | '\240' ['\144'-'\191'] utf8_tail utf8_tail
  | ['\241'-'\243'] utf8_tail utf8_tail utf8_tail
  | '\244' ['\128'-'\143'] utf8_tail utf8_tail
rule token = parse
  | [' ' '\t']	{ token lexbuf }
  | newline     { incr_lineno lexbuf; token lexbuf }
  | ('-' digit+) as num
		{ integer lexbuf num }
  | digit+ as num
		{ integer lexbuf num }
  | "+="	{ PLUSEQUAL }
  | '+'		{ PLUS }
  | '-'		{ MINUS }
  | '*'		{ STAR }
  | '/'		{ SLASH }
  | '('		{ LPAREN }
  | ')'		{ RPAREN }
  | '['		{ LBRACKET }
  | ']'		{ RBRACKET }
  | '='		{ EQUAL }
  | ','		{ COMMA }
  | ".."	{ DOTDOT }
  | '.'		{ DOT }
  | ':'		{ COLON }
  | "function"  { FUNCTION }
  | "efunction" { EFUNCTION }
  | "fun"       { FUN }
  | "match"     { MATCH }
  | "ematch"    { EMATCH }
  | "when"      { WHEN }
  | "with"      { WITH }
  | "if"        { IF }
  | "eif"       { EIF }
  | "then"      { THEN }
  | "else"      { ELSE }
  | "num"       { NUM }
  | "int"       { INT_SORT }
  | "order"     { ORDER }
  | "lattice"   { LATTICE }
  | "type"      { TYPE }
  | "\\bot"     { BOT }
  | "⊥"         { BOT }
  | "top"       { TOP }
  | "\\top"     { TOP }
  | "⊤"         { TOP }
  | "\\sqcup"   { JOIN }
  | "⊔"         { JOIN }
  | "\\/"       { JOIN }
  | "\\sqcap"   { MEET }
  | "⊓"         { MEET }
  | "/\\"       { MEET }
  | "<="        { LESSEQUAL }
  | "≤"         { LESSEQUAL }
  | ';'         { SEMICOLON }
  | '{'         { LBRACE }
  | '}'         { RBRACE }
  | "assert"    { ASSERT }
  | "false"     { FALSE }
  | "runtime_failure" { RUNTIME_FAILURE }
  | "test"      { TEST }
  | "and"       { AND }
  | "&&"        { LOGAND }
  | "∧"         { LOGAND }
  | "ex"        { EX }
  | "\\E"       { EX }
  | "exists"    { EX }
  | "∃"         { EX }
  | "all"       { ALL }
  | "\\A"       { ALL }
  | "∀"         { ALL }
  | "datacons"   { DATACONS }
  | "datatype"   { DATATYPE }
  | "external"  { EXTERNAL }
  | "-->"       { LONGARROW }
  | "⟶"        { LONGARROW }
  | '?' (lowercase | uppercase | digit | '_') ident_body*
      { let loc = make_loc (lexeme_start_p lexbuf) (lexeme_end_p lexbuf) in
        raise (Report_toplevel ("Named holes (?x) are not supported yet",
                                Some loc)) }
  | '?'         { QUESTION }
  | '#' (ident_body* as name)
      { let start = lexbuf.lex_start_p in
        if name <> "options" then
          raise (Report_toplevel ("Unknown item #" ^ name ^ ", expected #options",
                                  Some (make_loc start lexbuf.lex_curr_p)));
        let words = option_words [] lexbuf in
        lexbuf.lex_start_p <- start;
        OPTIONS words }
  | '_'		{ UNDERSCORE }
  | '|'		{ BAR }
  | '!'		{ EXCLAMATION }
  | "let"       { LET }
  | "rec"       { REC }
  | "in"        { IN }
  | "as"        { AS }
  | "->"        { ARROW }
  | "→"         { ARROW }
  | "min"       { MIN }
  | "max"       { MAX }
  | "==>"       { DOUBLEARROW }
  | "⟹"        { DOUBLEARROW }
  | "(**"
      { let start_loc = curr_loc lexbuf  in
        let comment_start = lexbuf.lex_start_p in
        comment_start_loc := [start_loc];
        Buffer.reset string_buff;
        let (* end_loc *) _ = comment lexbuf in
        let s = Buffer.contents string_buff in
        Buffer.reset string_buff;
        lexbuf.lex_start_p <- comment_start;
        DOCUCOMMENT s
      }
  | "(*"
      { let start_loc = curr_loc lexbuf  in
        comment_start_loc := [start_loc];
        Buffer.reset string_buff;
        let (* end_loc *) _ = comment lexbuf in
        Buffer.reset string_buff;
        token lexbuf
      }
  | "(*)"
      { let loc = curr_loc lexbuf  in
        raise (Report_toplevel ("Lexer error: ambiguous start of comment",
			        Some loc))
      }
  | "*)"
      { let loc = curr_loc lexbuf in
        raise (Report_toplevel ("Lexer error: unmatched end of comment",
			        Some loc))
      }
  | "\""
      { Buffer.reset string_buff;
        is_in_string := true;
        let string_start = lexbuf.lex_start_p in
        string_start_loc := curr_loc lexbuf;
        string lexbuf;
        is_in_string := false;
        lexbuf.lex_start_p <- string_start;
        STRING (Buffer.contents string_buff) }
  | (['a' 'b' 'c' 'r' 's' 't'] ident_body*) as id
      { LIDENT_ABCRST id }
  | (['i' 'j' 'k' 'l' 'm' 'n' 'w' 'x' 'y' 'z'] ident_body*) as id
      { LIDENT_NUMERIC id }
  | (['e' 'f' 'g' 'h'] ident_body*) as id
      { LIDENT_EFGH id }
  | (['d' 'u' 'v'] ident_body*) as id
      { LIDENT_RESERVED id }
  | (['o' 'p' 'q'] ident_body*) as id
      { LIDENT_OPQ id }
  | (uppercase ident_body*) as id
      { UIDENT id }
  | eof		{ EOF }
  | (utf8_multibyte | _) as c
      { refuse_lexeme lexbuf ("unknown character " ^ show_character c) }

(* The rest of the line, as words that blanks separate. Quotes, escapes and
   comments have no meaning here: the options that a source may hold need
   none, and InvarGenT.ml refuses any other word at its place. *)
and option_words words = parse
  | [' ' '\t']+ { option_words words lexbuf }
  | [^ ' ' '\t' '\r' '\n']+ as word
      { let loc = make_loc (lexeme_start_p lexbuf) (lexeme_end_p lexbuf) in
        option_words ((word, loc) :: words) lexbuf }
  | ""          { List.rev words }

and comment = parse
    "(*"
      { comment_start_loc := (curr_loc lexbuf) :: !comment_start_loc;
        store_lexeme lexbuf;
        comment lexbuf;
      }
  | "*)"
      { match !comment_start_loc with
        | [] -> assert false
        | [_] -> comment_start_loc := []; curr_loc lexbuf
        | _ :: l -> comment_start_loc := l;
                  store_lexeme lexbuf;
                  comment lexbuf
       }
  | "\""
      {
        string_start_loc := curr_loc lexbuf;
        Buffer.add_char string_buff '"';
        is_in_string := true;
        string lexbuf;
        is_in_string := false;
        Buffer.add_char string_buff '"';
        comment lexbuf }
  | "''"
      { store_lexeme lexbuf; comment lexbuf }
  | "'" newline "'"
      { incr_lineno ~after:1 lexbuf;
        store_lexeme lexbuf;
        comment lexbuf
      }
  | "'" [^ '\\' '\'' '\010' '\013' ] "'"
      { store_lexeme lexbuf; comment lexbuf }
  | "'\\" ['\\' '"' '\'' 'n' 't' 'b' 'r' ' '] "'"
      { store_lexeme lexbuf; comment lexbuf }
  | "'\\" ['0'-'9'] ['0'-'9'] ['0'-'9'] "'"
      { store_lexeme lexbuf; comment lexbuf }
  | "'\\" 'x' ['0'-'9' 'a'-'f' 'A'-'F'] ['0'-'9' 'a'-'f' 'A'-'F'] "'"
      { store_lexeme lexbuf; comment lexbuf }
  | eof
      { match !comment_start_loc with
        | [] -> assert false
        | loc :: _ ->
          comment_start_loc := [];
          raise (Report_toplevel
                   ("Lexer error: unterminated comment",
		    Some loc)) }
  | newline
      { incr_lineno lexbuf;
        store_lexeme lexbuf;
        comment lexbuf
      }
  | _
      { store_lexeme lexbuf; comment lexbuf }

and string = parse
    '"'
      { () }
  | '\\' newline ([' ' '\t'] * as space)
      { incr_lineno ~after:(String.length space) lexbuf;
        if in_comment () then store_lexeme lexbuf;
        string lexbuf
      }
  | '\\' ['\\' '\'' '"' 'n' 't' 'b' 'r' ' ']
      { store_string_escape lexbuf (fun () -> char_for_backslash (Lexing.lexeme_char lexbuf 1));
        string lexbuf }
  | '\\' ['0'-'9'] ['0'-'9'] ['0'-'9']
      { store_string_escape lexbuf (fun () -> char_for_decimal_code lexbuf 1);
         string lexbuf }
  | '\\' 'x' ['0'-'9' 'a'-'f' 'A'-'F'] ['0'-'9' 'a'-'f' 'A'-'F']
      { store_string_escape lexbuf (fun () -> char_for_hexadecimal_code lexbuf 2);
         string lexbuf }
  | '\\' ((utf8_multibyte | _) as c)
      { if in_comment ()
        then (store_lexeme lexbuf; string lexbuf)
        else refuse_lexeme lexbuf ("illegal escape sequence \\" ^ show_character c) }
  | newline
      { incr_lineno lexbuf;
        store_lexeme lexbuf;
        string lexbuf
      }
  | eof
      { is_in_string := false;
        raise (Report_toplevel
                 ("Lexer error: unterminated string",
		  Some !string_start_loc)) }
  | _
      { Buffer.add_char string_buff (Lexing.lexeme_char lexbuf 0);
        string lexbuf }

(* For OCaml export only. Read one valid external type RHS. Look for
   variant heads at the start or after [=], [private] or [|], including
   re-exports and GADTs, and the constructors [true], [false] and [()] that
   OCaml lets a type declare. Skip line directives, nested comments and
   square brackets (attributes, extensions and polymorphic variants),
   accounting for character and string literals and quoted strings (including quoted
   extensions) with lowercase ASCII and underscore delimiters. Extra
   structure items, PPX expansion and value definitions are outside this
   scan. *)
and expansion_token = parse
  | (ocaml_blank | '\n' | '\r')+ { expansion_token lexbuf }
  (* A line directive starts in the first column. *)
  | (ocaml_blank | '\n' | '\r')* ('\n' | '\r') '#' ocaml_blank* ['0'-'9'] [^ '\n' '\r']*
      { expansion_token lexbuf }
  | "(*" { expansion_skip `Comment lexbuf; expansion_token lexbuf }
  | '[' { expansion_skip `Bracket lexbuf; expansion_token lexbuf }
  | '{' ocaml_extension '|' { expansion_quoted "" lexbuf; `Other }
  | '{' ocaml_extension ocaml_blank+ (ocaml_delimiter as id) '|'
      { expansion_quoted id lexbuf; `Other }
  | '|' | '=' | "private" { `Head }
  | "true" | "false" as name { `Builtin name }
  | '(' { `Open }
  | ')' { `Close }
  | uppercase ocaml_ident_body* as name { `Name name }
  | "of" | ':' | "constraint" | "and" { `After_name }
  | eof { `End }
  | ocaml_ident_body+ | _ { `Other }

and expansion_skip kind = parse
  | "(*" { expansion_skip `Comment lexbuf; expansion_skip kind lexbuf }
  | "*)" { if kind <> `Comment then expansion_skip kind lexbuf }
  | '[' { if kind = `Bracket then expansion_skip `Bracket lexbuf;
          expansion_skip kind lexbuf }
  | ']' { if kind <> `Bracket then expansion_skip kind lexbuf }
  | '{' ocaml_extension '|' { expansion_quoted "" lexbuf; expansion_skip kind lexbuf }
  | '{' (ocaml_extension ocaml_blank+)? (ocaml_delimiter as id) '|'
      { expansion_quoted id lexbuf; expansion_skip kind lexbuf }
  | eof { () }
  (* Consume the prime in f' before looking for a character such as ']'.
     OCaml's comment lexer reads two adjacent apostrophes as one token,
     not as the start of a character literal, and so must this scan. The
     "empty quotes in a comment" test puts the pair before a quote
     character literal and a string that holds a comment closer. Read
     alone, the second apostrophe and the following space would form a
     character literal, so the quote would open a string that ends before
     the closer, and the comment would end early, exposing [Ex1]. *)
  | ocaml_ident | ocaml_string | ocaml_char | "''" | _ { expansion_skip kind lexbuf }

and expansion_quoted id = parse
  | '|' (ocaml_delimiter as closing) '}'
      { if closing <> id then expansion_quoted id lexbuf }
  | eof { () }
  | _ { expansion_quoted id lexbuf }

{
let add_external_constructors text names =
  let lexbuf = Lexing.from_string text in
  let rec scan names head =
    match expansion_token lexbuf with
    | `End -> names
    | `Head -> scan names true
    | `Builtin name when head -> scan (Aux.Strings.add name names) false
    | `Open when head ->
      (match expansion_token lexbuf with
       | `Close -> scan (Aux.Strings.add "()" names) false
       | `End -> names
       | _ -> scan names false)
    | `Name name when head ->
      (* A module path such as Ex1.t starts with the same token. *)
      let taken = Aux.Strings.add name names in
      (match expansion_token lexbuf with
       | `End -> taken
       | `Head -> scan taken true
       | `After_name -> scan taken false
       | _ -> scan names false)
    | _ -> scan names false in
  scan names true
}
