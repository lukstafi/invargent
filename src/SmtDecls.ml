(** Fail-closed analyzer of opaque SMT-LIB declarations (such as
    [-horn_model] [define-fun]s) for {!Checker.query}'s solver routing and
    rational-vs-real soundness guard.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2026
*)

type facts = {
  has_nonlinear_real : bool;
  has_quantifier : bool;
  has_real_quantifier : bool;
}

let empty_facts = {
  has_nonlinear_real = false;
  has_quantifier = false;
  has_real_quantifier = false;
}

let unsafe_facts = {
  has_nonlinear_real = true;
  has_quantifier = true;
  has_real_quantifier = true;
}

let merge_facts a b = {
  has_nonlinear_real = a.has_nonlinear_real || b.has_nonlinear_real;
  has_quantifier = a.has_quantifier || b.has_quantifier;
  has_real_quantifier = a.has_real_quantifier || b.has_real_quantifier;
}

type summary = {
  global : facts;
  by_name : (string, facts) Hashtbl.t;
  has_decls : bool;
}

let empty_summary = {
  global = empty_facts;
  by_name = Hashtbl.create 0;
  has_decls = false;
}

let has_decls summary = summary.has_decls

let global_facts summary = summary.global

let facts_of_summary summary =
  Hashtbl.fold (fun _ f acc -> merge_facts acc f) summary.by_name summary.global

let facts_for_pred summary name =
  match Hashtbl.find_opt summary.by_name name with
  | Some f -> merge_facts summary.global f
  | None -> if summary.has_decls then unsafe_facts else summary.global

type sexpr =
  | Sym of string
  | Int_lit of string
  | Dec_lit of string * string
  | Bv_lit
  | Str_lit
  | List of sexpr list

let is_digit = function '0'..'9' -> true | _ -> false
let is_hex = function '0'..'9' | 'a'..'f' | 'A'..'F' -> true | _ -> false
let is_sym_char = function
  | 'A'..'Z' | 'a'..'z' | '0'..'9'
  | '~' | '!' | '@' | '$' | '%' | '^' | '&' | '*' | '_'
  | '-' | '+' | '=' | '<' | '>' | '.' | '?' | '/' -> true
  | _ -> false

let is_delim s i =
  i >= String.length s ||
  match s.[i] with ' ' | '\t' | '\n' | '\r' | '(' | ')' | ';' -> true | _ -> false

type token =
  | LParen
  | RParen
  | Atom of sexpr

type spanned_token = {
  tok : token;
  start : int;
  stop : int;
  quoted : bool;
}

let tokenize_spans s =
  let n = String.length s in
  let rec skip_ws i =
    if i >= n then n else
    match s.[i] with
    | ' ' | '\t' | '\n' | '\r' -> skip_ws (i + 1)
    | ';' ->
      let rec skip_line j =
        if j >= n then n
        else if s.[j] = '\n' then skip_ws (j + 1)
        else skip_line (j + 1) in
      skip_line (i + 1)
    | _ -> i in
  let mk ?(quoted = false) start stop tok = { tok; start; stop; quoted } in
  let rec scan i acc =
    let i = skip_ws i in
    if i >= n then Ok (List.rev acc) else
    match s.[i] with
    | '(' -> scan (i + 1) (mk i (i + 1) LParen :: acc)
    | ')' -> scan (i + 1) (mk i (i + 1) RParen :: acc)
    | '|' ->
      let rec close j =
        if j >= n || s.[j] = '\\' then None
        else if s.[j] = '|' then Some j
        else close (j + 1) in
      (match close (i + 1) with
       | None -> Error "malformed quoted symbol"
       | Some stop ->
         let sym = Atom (Sym (String.sub s (i + 1) (stop - i - 1))) in
         scan (stop + 1) (mk ~quoted:true i (stop + 1) sym :: acc))
    | '"' ->
      let rec close j =
        if j >= n then None
        else if s.[j] = '"' then
          if j + 1 < n && s.[j + 1] = '"' then close (j + 2)
          else Some j
        else close (j + 1) in
      (match close (i + 1) with
       | None -> Error "unterminated string literal"
       | Some stop -> scan (stop + 1) (mk i (stop + 1) (Atom Str_lit) :: acc))
    | '#' ->
      if i + 2 >= n then Error "malformed SMT-LIB token" else
      let pred = match s.[i + 1] with
        | 'b' -> Some (function '0' | '1' -> true | _ -> false)
        | 'x' -> Some is_hex
        | _ -> None in
      (match pred with
       | None -> Error "malformed SMT-LIB token"
       | Some ok ->
         let rec digits j = if j < n && ok s.[j] then digits (j + 1) else j in
         let stop = digits (i + 2) in
         if stop = i + 2 || not (is_delim s stop) then Error "malformed SMT-LIB token"
         else scan stop (mk i stop (Atom Bv_lit) :: acc))
    | '0'..'9' ->
      let rec digits j = if j < n && is_digit s.[j] then digits (j + 1) else j in
      let j = digits i in
      if j < n && s.[j] = '.' then
        let k = digits (j + 1) in
        if k = j + 1 || not (is_delim s k) then Error "malformed SMT-LIB token"
        else
          let a = String.sub s i (j - i)
          and b = String.sub s (j + 1) (k - j - 1) in
          scan k (mk i k (Atom (Dec_lit (a, b))) :: acc)
      else if is_delim s j then
        scan j (mk i j (Atom (Int_lit (String.sub s i (j - i)))) :: acc)
      else Error "malformed SMT-LIB token"
    | ':' ->
      let rec rest j = if j < n && is_sym_char s.[j] then rest (j + 1) else j in
      let stop = rest (i + 1) in
      if stop = i + 1 || not (is_delim s stop) then Error "malformed SMT-LIB token"
      else scan stop (mk i stop (Atom (Sym (String.sub s i (stop - i)))) :: acc)
    | c when is_sym_char c ->
      let rec rest j = if j < n && is_sym_char s.[j] then rest (j + 1) else j in
      let stop = rest (i + 1) in
      if not (is_delim s stop) then Error "malformed SMT-LIB token"
      else scan stop (mk i stop (Atom (Sym (String.sub s i (stop - i)))) :: acc)
    | _ -> Error "malformed SMT-LIB token" in
  scan 0 []

let tokenize s =
  match tokenize_spans s with
  | Ok toks -> Ok (List.map (fun t -> t.tok) toks)
  | Error _ -> Error ()

(* Consume tokens after an opening [LParen] through its matching [RParen],
   returning the closing [RParen]'s exclusive end offset and the remaining
   tokens. *)
let rec close_list depth = function
  | [] -> Error "unbalanced parentheses"
  | { tok = LParen; _ } :: rest -> close_list (depth + 1) rest
  | { tok = RParen; stop; _ } :: rest ->
    if depth = 1 then Ok (stop, rest) else close_list (depth - 1) rest
  | { tok = Atom _; _ } :: rest -> close_list depth rest

(* If [rest] (starting right after an opening [LParen]) begins with an
   unquoted [define-fun], return [Some name_opt], where [name_opt] is
   [Some sym] for a valid simple or quoted symbol name and [None]
   otherwise. *)
let define_fun_name = function
  | { tok = Atom (Sym "define-fun"); quoted = false; _ } :: tail ->
    let name = match tail with
      | { tok = Atom (Sym n); quoted; _ } :: _
        when quoted || (n <> "" && n.[0] <> ':') -> Some n
      | _ -> None in
    Some name
  | _ -> None

let is_model_head = function
  | { tok = Atom (Sym "model"); quoted = false; _ } :: _ -> true
  | _ -> false

let take_command text start rest =
  match close_list 1 rest with
  | Error _ as err -> err
  | Ok (stop, after) ->
    let item = match define_fun_name rest with
      | Some name -> Some (name, String.sub text start (stop - start))
      | None -> None in
    Ok (item, after)

let define_funs_named text =
  match tokenize_spans text with
  | Error _ as err -> err
  | Ok toks ->
    let cons_opt x acc = match x with Some v -> v :: acc | None -> acc in
    let rec scan_container acc = function
      | [] -> Error "unbalanced parentheses"
      | { tok = RParen; _ } :: rest -> Ok (acc, rest)
      | { tok = LParen; start; _ } :: rest ->
        (match take_command text start rest with
         | Error _ as err -> err
         | Ok (item, after) -> scan_container (cons_opt item acc) after)
      | { tok = Atom _; _ } :: rest -> scan_container acc rest in
    let rec scan_top acc = function
      | [] -> Ok (List.rev acc)
      | { tok = RParen; _ } :: _ -> Error "unbalanced parentheses"
      | { tok = Atom _; _ } :: rest -> scan_top acc rest
      | { tok = LParen; start; _ } :: rest ->
        if is_model_head rest then
          (match scan_container acc (List.tl rest) with
           | Error _ as err -> err
           | Ok (acc, after) -> scan_top acc after)
        else
          (match rest with
           | { tok = LParen | RParen; _ } :: _ ->
             (match scan_container acc rest with
              | Error _ as err -> err
              | Ok (acc, after) -> scan_top acc after)
           | _ ->
             (match take_command text start rest with
              | Error _ as err -> err
              | Ok (item, after) -> scan_top (cons_opt item acc) after)) in
    scan_top [] toks

let define_funs text =
  Result.map (List.map snd) (define_funs_named text)

let defined_name d =
  match tokenize_spans d with
  | Ok ({ tok = LParen; _ } :: rest) ->
    (match define_fun_name rest, close_list 1 rest with
     | Some (Some name), Ok (_, []) -> Some name
     | _ -> None)
  | _ -> None

let max_depth = 4096
let max_lit_digits = 1000
let max_const_bits = 4096

let parse_one s =
  match tokenize s with
  | Error () -> Error ()
  | Ok toks ->
    let rec parse_expr depth = function
      | _ when depth > max_depth -> Error ()
      | Atom e :: rest -> Ok (e, rest)
      | LParen :: rest -> parse_list (depth + 1) [] rest
      | RParen :: _ | [] -> Error ()
    and parse_list depth acc = function
      | RParen :: rest -> Ok (List (List.rev acc), rest)
      | [] -> Error ()
      | toks ->
        match parse_expr depth toks with
        | Error () -> Error ()
        | Ok (e, rest) -> parse_list depth (e :: acc) rest in
    match parse_expr 0 toks with
    | Ok (e, []) -> Ok e
    | _ -> Error ()

type decl_sort =
  | S_real
  | S_int
  | S_bool
  | S_ty
  | S_other
  | S_unknown

type expr_kind =
  | K_const_int of Num.num
  | K_int
  | K_const_real of Num.num
  | K_linear_real
  | K_bool
  | K_other

let num_bits q =
  let r = Num.ratio_of_num q in
  max (Big_int.num_bits_big_int (Ratio.numerator_ratio r))
      (Big_int.num_bits_big_int (Ratio.denominator_ratio r))

let num_of_int_lit s =
  if String.length s > max_lit_digits then None
  else Some (Num.num_of_big_int (Big_int.big_int_of_string s))

let is_positive_numeral s =
  String.exists (fun c -> c <> '0') s

let num_of_dec_lit a b =
  if String.length a + String.length b > max_lit_digits then None
  else
    let num_bi = Big_int.big_int_of_string (a ^ b) in
    let den_bi = Big_int.power_int_positive_int 10 (String.length b) in
    Some (Num.div_num (Num.num_of_big_int num_bi) (Num.num_of_big_int den_bi))

let add_bounded a b =
  if num_bits a + num_bits b + 1 > max_const_bits then None
  else
    let c = Num.add_num a b in
    if num_bits c > max_const_bits then None else Some c

let sub_bounded a b =
  if num_bits a + num_bits b + 1 > max_const_bits then None
  else
    let c = Num.sub_num a b in
    if num_bits c > max_const_bits then None else Some c

let mul_bounded a b =
  if num_bits a + num_bits b > max_const_bits then None
  else
    let c = Num.mult_num a b in
    if num_bits c > max_const_bits then None else Some c

let div_bounded a b =
  if Num.sign_num b = 0 || num_bits a + num_bits b > max_const_bits then None
  else
    let c = Num.div_num a b in
    if num_bits c > max_const_bits then None else Some c

let fold_bounded f init xs =
  List.fold_left (fun acc x ->
      match acc with
      | None -> None
      | Some a -> f a x) (Some init) xs

let parse_sort = function
  | Sym "Real" -> S_real
  | Sym "Int" -> S_int
  | Sym "Bool" -> S_bool
  | Sym "Ty" -> S_ty
  | Sym ("Ord" | "Lat") -> S_other
  | List [Sym "_"; Sym "BitVec"; Int_lit k] when is_positive_numeral k -> S_other
  | _ -> S_unknown

let kind_of_sort = function
  | S_real -> K_linear_real
  | S_int -> K_int
  | S_bool -> K_bool
  | S_ty | S_other -> K_other
  | S_unknown -> K_linear_real

let is_int_kind = function K_const_int _ | K_int -> true | _ -> false
let is_numeric_kind = function
  | K_const_int _ | K_int | K_const_real _ | K_linear_real -> true
  | _ -> false

let compat_with_sort s k =
  match s, k with
  | S_real, (K_const_int _ | K_int | K_const_real _ | K_linear_real) -> true
  | S_int, (K_const_int _ | K_int) -> true
  | S_bool, K_bool -> true
  | (S_ty | S_other), K_other -> true
  | _ -> false

let builtin_names = [
  "define-fun"; "let"; "forall"; "exists"; "_"; "!"; "as"; "match";
  "true"; "false"; "not"; "and"; "or"; "=>"; "xor"; "ite"; "="; "distinct";
  "<"; "<="; ">"; ">="; "+"; "-"; "*"; "/"; "div"; "mod"; "abs";
  "to_real"; "to_int"; "is_int";
  "O_Bot"; "O_Top"; "oleq"; "L_Bot"; "L_Top"; "ljoin"; "lmeet"; "lleq";
  "bvor"; "bvand"; "bvnot"; "concat"; "Fun";
]

let all_digits s i stop =
  let rec go j = j >= stop || (is_digit s.[j] && go (j + 1)) in
  i < stop && go i

let is_ty_ctor_sym ~arity s =
  if s = "Fun" then arity = 2
  else if not (String.contains s '.') then
    match String.rindex_opt s '/' with
    | Some slash when all_digits s (slash + 1) (String.length s) ->
      let valid_head =
        String.starts_with ~prefix:"T_" s && slash > 2
        || (String.starts_with ~prefix:"Ex" s && all_digits s 2 slash) in
      if not valid_head then false else
      (match int_of_string_opt (String.sub s (slash + 1) (String.length s - slash - 1)) with
       | Some n -> n = arity
       | None -> false)
    | _ -> false
  else false

let is_lat_scoped_op s =
  let check prefix =
    String.starts_with ~prefix s
    && all_digits s (String.length prefix) (String.length s) in
  check "lleq_k" || check "leq_k"

type def_entry = {
  param_sorts : decl_sort list;
  ret_sort : decl_sort;
  const_val : expr_kind option;
  facts : facts;
}

let analyze declarations =
  if declarations = [] then empty_summary else
  let global = ref empty_facts in
  let by_name : (string, facts) Hashtbl.t = Hashtbl.create 16 in
  let defined : (string, def_entry) Hashtbl.t = Hashtbl.create 16 in
  let analyze_one decl =
    match parse_one decl with
    | Ok (List [Sym "define-fun"; Sym name; List params; ret_e; body])
      when not (List.mem name builtin_names) && not (Hashtbl.mem defined name) ->
      let facts = ref empty_facts in
      let add_facts f = facts := merge_facts !facts f in
      let mark_nonlinear () =
        facts := { !facts with has_nonlinear_real = true } in
      let fail_closed () = add_facts unsafe_facts in
      let rec check_expr env = function
        | Int_lit s ->
          (match num_of_int_lit s with
           | Some q -> K_const_int q
           | None -> K_int)
        | Dec_lit (a, b) ->
          (match num_of_dec_lit a b with
           | Some q -> K_const_real q
           | None -> K_linear_real)
        | Bv_lit -> K_other
        | Str_lit -> fail_closed (); K_linear_real
        | Sym s ->
          (match List.assoc_opt s env with
           | Some k -> k
           | None ->
             match Hashtbl.find_opt defined s with
             | Some ({ param_sorts = []; ret_sort; const_val; facts = callee_facts }) ->
               add_facts callee_facts;
               (match const_val with
                | Some k -> k
                | None -> kind_of_sort ret_sort)
             | Some _ -> fail_closed (); K_linear_real
             | None ->
               if s = "true" || s = "false" || String.starts_with ~prefix:"LC_cex_" s then K_bool
               else if s = "O_Bot" || s = "O_Top" || s = "L_Bot" || s = "L_Top"
                       || String.starts_with ~prefix:"OC_" s
                       || (String.starts_with ~prefix:"LC_" s
                           && not (String.starts_with ~prefix:"LC_fn_" s))
                       || is_ty_ctor_sym ~arity:0 s then K_other
               else (fail_closed (); K_linear_real))
        | List [] -> fail_closed (); K_linear_real
        | List (Sym "let" :: List bindings :: [body]) ->
          let seen = Hashtbl.create (List.length bindings) in
          let ok = ref (bindings <> []) in
          let new_bindings = List.filter_map (function
              | List [Sym v; e] ->
                let k = check_expr env e in
                if Hashtbl.mem seen v then (ok := false; None)
                else (Hashtbl.add seen v (); Some (v, k))
              | other ->
                ignore (check_expr env other);
                ok := false;
                None) bindings in
          if not !ok then fail_closed ();
          check_expr (new_bindings @ env) body
        | List (Sym ("forall" | "exists") :: rest) ->
          facts := { !facts with has_quantifier = true };
          (match rest with
           | [List binders; body] ->
             let seen = Hashtbl.create (List.length binders) in
             let ok = ref (binders <> []) in
             let bound = List.filter_map (function
                 | List [Sym v; sort_e] ->
                   let s = parse_sort sort_e in
                   (match s with
                    | S_real | S_ty -> facts := { !facts with has_real_quantifier = true }
                    | S_unknown -> fail_closed ()
                    | S_int | S_bool | S_other -> ());
                   if Hashtbl.mem seen v then (ok := false; None)
                   else (Hashtbl.add seen v (); Some (v, kind_of_sort s))
                 | _ ->
                   ok := false;
                   None) binders in
             if not !ok then fail_closed ();
             let bk = check_expr (bound @ env) body in
             if bk <> K_bool then fail_closed ();
             K_bool
           | _ ->
             fail_closed ();
             List.iter (fun e -> ignore (check_expr env e)) rest;
             K_bool)
        | List (Sym "!" :: body :: attrs) when attrs <> [] ->
          let rec check_attrs = function
            | [] -> true
            | Sym ":weight" :: Int_lit _ :: rest -> check_attrs rest
            | Sym (":qid" | ":skolemid") :: Sym _ :: rest -> check_attrs rest
            | Sym ":pattern" :: List _ :: rest -> check_attrs rest
            | Sym ":no-pattern" :: _ :: rest -> check_attrs rest
            | _ -> false in
          if not (check_attrs attrs) then fail_closed ();
          check_expr env body
        | List [List [Sym "_"; Sym "divisible"; Int_lit k]; e]
          when is_positive_numeral k ->
          let k = check_expr env e in
          if not (is_int_kind k) then fail_closed ();
          K_bool
        | List (Sym op :: args) ->
          let ks = List.map (check_expr env) args in
          (match op, ks with
           | "not", [K_bool] -> K_bool
           | ("and" | "or"), (_ :: _ as ks) when List.for_all ((=) K_bool) ks -> K_bool
           | ("=>" | "xor"), (_ :: _ :: _ as ks) when List.for_all ((=) K_bool) ks -> K_bool
           | "ite", [K_bool; t; e] ->
             (match t, e with
              | K_bool, K_bool -> K_bool
              | (K_const_int _ | K_int), (K_const_int _ | K_int) -> K_int
              | a, b when is_numeric_kind a && is_numeric_kind b -> K_linear_real
              | K_other, K_other -> K_other
              | _ -> fail_closed (); K_linear_real)
           | ("=" | "distinct"), (_ :: _ :: _ as ks) ->
             let all_ok =
               List.for_all ((=) K_bool) ks
               || List.for_all is_numeric_kind ks
               || List.for_all ((=) K_other) ks in
             if not all_ok then fail_closed ();
             K_bool
           | ("<" | "<=" | ">" | ">="), (_ :: _ :: _ as ks) ->
             if not (List.for_all is_numeric_kind ks) then fail_closed ();
             K_bool
           | "+", (_ :: _ as ks) when List.for_all is_numeric_kind ks ->
             if List.for_all (function K_const_int _ -> true | _ -> false) ks then
               let qs = List.map (function K_const_int q -> q | _ -> assert false) ks in
               (match fold_bounded add_bounded (Num.num_of_int 0) qs with
                | Some q -> K_const_int q
                | None -> K_int)
             else if List.for_all is_int_kind ks then K_int
             else if List.for_all (function K_const_int _ | K_const_real _ -> true | _ -> false) ks then
               let qs = List.map (function
                   | K_const_int q | K_const_real q -> q | _ -> assert false) ks in
               (match fold_bounded add_bounded (Num.num_of_int 0) qs with
                | Some q -> K_const_real q
                | None -> K_linear_real)
             else K_linear_real
           | "-", (first :: rest as ks) when List.for_all is_numeric_kind ks ->
             let fold_sub q0 qs =
               if qs = [] then Some (Num.minus_num q0)
               else fold_bounded sub_bounded q0 qs in
             if List.for_all (function K_const_int _ -> true | _ -> false) ks then
               let q0 = match first with K_const_int q -> q | _ -> assert false in
               let qs = List.map (function K_const_int q -> q | _ -> assert false) rest in
               (match fold_sub q0 qs with Some q -> K_const_int q | None -> K_int)
             else if List.for_all is_int_kind ks then K_int
             else if List.for_all (function K_const_int _ | K_const_real _ -> true | _ -> false) ks then
               let val_of = function K_const_int q | K_const_real q -> q | _ -> assert false in
               (match fold_sub (val_of first) (List.map val_of rest) with
                | Some q -> K_const_real q
                | None -> K_linear_real)
             else K_linear_real
           | "*", (_ :: _ as ks) when List.for_all is_numeric_kind ks ->
             if List.for_all (function K_const_int _ -> true | _ -> false) ks then
               let qs = List.map (function K_const_int q -> q | _ -> assert false) ks in
               (match fold_bounded mul_bounded (Num.num_of_int 1) qs with
                | Some q -> K_const_int q
                | None -> K_int)
             else if List.for_all is_int_kind ks then K_int
             else
               let non_const = List.fold_left (fun n -> function
                   | K_const_int _ | K_const_real _ -> n
                   | K_int | K_linear_real -> n + 1
                   | K_bool | K_other -> n + 2) 0 ks in
               if non_const = 0 then
                 let qs = List.map (function
                     | K_const_int q | K_const_real q -> q | _ -> assert false) ks in
                 (match fold_bounded mul_bounded (Num.num_of_int 1) qs with
                  | Some q -> K_const_real q
                  | None -> K_linear_real)
               else if non_const = 1 then K_linear_real
               else (mark_nonlinear (); K_linear_real)
           | "/", (first :: (_ :: _ as divs)) when List.for_all is_numeric_kind (first :: divs) ->
             let nonzero_const = function
               | K_const_int q | K_const_real q when Num.sign_num q <> 0 -> Some q
               | _ -> None in
             let div_qs = List.map nonzero_const divs in
             if List.exists Option.is_none div_qs then (mark_nonlinear (); K_linear_real)
             else
               (match first with
                | K_const_int q | K_const_real q ->
                  (match fold_bounded div_bounded q (List.map Option.get div_qs) with
                   | Some r -> K_const_real r
                   | None -> K_linear_real)
                | K_int | K_linear_real -> K_linear_real
                | K_bool | K_other -> assert false)
           | ("div" | "mod"), [a; b] when is_int_kind a && is_int_kind b -> K_int
           | "abs", [K_const_int q] -> K_const_int (Num.abs_num q)
           | "abs", [K_int] -> K_int
           | "abs", [K_const_real q] -> K_const_real (Num.abs_num q)
           | "abs", [K_linear_real] -> K_linear_real
           | "to_real", [K_const_int q] -> K_const_real q
           | "to_real", [K_int] -> K_linear_real
           | "to_int", [k] when is_numeric_kind k -> K_int
           | "is_int", [k] when is_numeric_kind k -> K_bool
           | ("oleq" | "lleq"), [K_other; K_other] -> K_bool
           | op, [K_other; K_other] when is_lat_scoped_op op -> K_bool
           | ("ljoin" | "lmeet" | "bvor" | "bvand" | "concat"), (_ :: _ :: _ as ks)
             when List.for_all ((=) K_other) ks -> K_other
           | "bvnot", [K_other] -> K_other
           | op, [K_bool] when String.starts_with ~prefix:"LC_fn_" op -> K_other
           | op, ks when is_ty_ctor_sym ~arity:(List.length ks) op -> K_other
           | op, ks ->
             (match Hashtbl.find_opt defined op with
              | Some ({ param_sorts; ret_sort; facts = callee_facts; _ })
                when List.length param_sorts = List.length ks
                     && List.for_all2 compat_with_sort param_sorts ks ->
                add_facts callee_facts;
                kind_of_sort ret_sort
              | _ -> fail_closed (); K_linear_real))
        | List (head :: args) ->
          ignore (check_expr env head);
          List.iter (fun a -> ignore (check_expr env a)) args;
          fail_closed ();
          K_linear_real in
      let ret = parse_sort ret_e in
      if ret = S_unknown then fail_closed ();
      let seen = Hashtbl.create (List.length params) in
      let ok = ref true in
      let param_info = List.filter_map (function
          | List [Sym v; sort_e] ->
            let s = parse_sort sort_e in
            if s = S_unknown then fail_closed ();
            if Hashtbl.mem seen v then (ok := false; None)
            else (Hashtbl.add seen v (); Some (v, s))
          | _ -> ok := false; None) params in
      if not !ok then fail_closed ();
      let env = List.map (fun (v, s) -> v, kind_of_sort s) param_info in
      let bk = check_expr env body in
      if not (compat_with_sort ret bk) then fail_closed ();
      let const_val =
        if params = [] && !ok && !facts = empty_facts then
          match ret, bk with
          | S_real, (K_const_int q | K_const_real q) -> Some (K_const_real q)
          | S_int, K_const_int q -> Some (K_const_int q)
          | _ -> None
        else None in
      Hashtbl.replace by_name name !facts;
      if !ok && ret <> S_unknown then
        Hashtbl.add defined name {
          param_sorts = List.map snd param_info;
          ret_sort = ret;
          const_val;
          facts = !facts;
        }
    | _ -> global := unsafe_facts in
  List.iter analyze_one declarations;
  { global = !global; by_name; has_decls = true }
