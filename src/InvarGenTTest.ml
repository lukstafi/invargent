(** Main executable tests for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)
open OUnit

let debug = ref (*[* true *]*)false
let short_tests_only = ref false

let input_file file =
  let f = open_in file in
  Fun.protect ~finally:(fun () -> close_in_noerr f) (fun () ->
      let buf = Buffer.create 256 in
      (try
         while true do Buffer.add_channel buf f 1 done
       with End_of_file -> ());
      Buffer.contents buf)

let signature_tokens text =
  let buf = Lexing.from_string text in
  let rec read acc = match Lexer.token buf with
    | Parser.EOF -> List.rev acc
    | token -> read (token :: acc) in
  read []

let equal_signature_tokens a b =
  signature_tokens a = signature_tokens b

type linear_addend =
  | Add_cst of int * int
  | Add_lin of int * int * string

(* Round-trip verifier for printed [.gadti] signatures (#546).

   Boundary (fail-closed):
   - Reads every [val], [external], and [external val] item parsed by
     [InvarGenT.parse_signature], slicing each item's exact source span from
     its parser location and verifying its optional doc-comment and header
     tokens before reprinting its [typ_scheme] with [Terms.pr_typscheme].
   - Reads the arguments of parsed [datacons] items between the optional
     constructor intro and the constructor arrow. Reprints the argument
     list with [Terms.pr_ty] and compares the tokens.
   - Canonicalizes only three benign parser/printer normalizations on both
     target and reprinted token streams:
     1. Order of comma-separated binders in [∃v1, ..., vk] headers.
     2. Order of addends in flat linear [+] sums bounded by delimiter tokens.
     3. Pivot choice in flat linear [Opti]/[Subopti] guard atoms
        ([v ≤ max (a1, a2)], [min (a1, a2) ≤ v], [v = min/max (a1, a2)]).
   - Deliberately does not normalize parentheses, arrows, tuples, type
     constructors, [∀] binders, nonlinear [*] products, [Eqty]/order/lattice
     atoms, or [datacons] results. Their indices can be desugared by
     [extract_datatyp]. *)
let lident_of_token = function
  | Parser.LIDENT_ABCRST s
  | Parser.LIDENT_NUMERIC s
  | Parser.LIDENT_RESERVED s
  | Parser.LIDENT_OPQ s
  | Parser.LIDENT_EFGH s -> Some s
  | _ -> None

(* Fail-closed token canonicalizer for [check_signature_roundtrip] (#546).
   Normalizes only:
   1. Order of comma-separated binders in [∃v1, ..., vk] headers.
   2. Order of addends in flat linear [+] sums bounded by delimiter tokens.
   3. Pivot choice in flat linear [Opti]/[Subopti] guard atoms
      ([v ≤ max (a1, a2)], [min (a1, a2) ≤ v], [v = min/max (a1, a2)]). *)
let canonicalize_scheme_tokens tokens =
  let take_linear_addend = function
    | Parser.LPAREN :: Parser.INT n :: Parser.SLASH :: Parser.INT d
      :: Parser.RPAREN :: Parser.LIDENT_NUMERIC v :: rest
      when n <> 0 && d > 1 ->
      Some (Add_lin (n, d, v), rest)
    | Parser.LPAREN :: Parser.INT n :: Parser.SLASH :: Parser.INT d
      :: Parser.RPAREN :: rest
      when n <> 0 && d > 1 ->
      Some (Add_cst (n, d), rest)
    | Parser.INT n :: Parser.LIDENT_NUMERIC v :: rest
      when n <> 0 && n <> 1 && n <> -1 ->
      Some (Add_lin (n, 1, v), rest)
    | Parser.MINUS :: Parser.LIDENT_NUMERIC v :: rest ->
      Some (Add_lin (-1, 1, v), rest)
    | Parser.LIDENT_NUMERIC v :: rest ->
      Some (Add_lin (1, 1, v), rest)
    | Parser.INT n :: rest ->
      Some (Add_cst (n, 1), rest)
    | _ -> None in
  let negate_addend = function
    | Add_cst (n, d) ->
      if n = min_int then None else Some (Add_cst (-n, d))
    | Add_lin (n, d, v) ->
      if n = min_int then None else Some (Add_lin (-n, d, v)) in
  let tokens_of_addend = function
    | Add_cst (n, 1) -> [Parser.INT n]
    | Add_cst (n, d) ->
      [Parser.LPAREN; Parser.INT n; Parser.SLASH; Parser.INT d; Parser.RPAREN]
    | Add_lin (1, 1, v) -> [Parser.LIDENT_NUMERIC v]
    | Add_lin (-1, 1, v) -> [Parser.MINUS; Parser.LIDENT_NUMERIC v]
    | Add_lin (n, 1, v) -> [Parser.INT n; Parser.LIDENT_NUMERIC v]
    | Add_lin (n, d, v) ->
      [Parser.LPAREN; Parser.INT n; Parser.SLASH; Parser.INT d; Parser.RPAREN;
       Parser.LIDENT_NUMERIC v] in
  let tokens_of_sorted_sum addends =
    let rec join = function
      | [] -> [Parser.INT 0]
      | [a] -> tokens_of_addend a
      | a :: rest -> tokens_of_addend a @ (Parser.PLUS :: join rest) in
    join (List.sort compare addends) in
  let take_linear_sum toks =
    match take_linear_addend toks with
    | None -> None
    | Some (first, rest) ->
      let rec loop acc = function
        | Parser.PLUS :: rest ->
          (match take_linear_addend rest with
           | Some (a, rest') -> loop (a :: acc) rest'
           | None -> None)
        | rest -> Some (List.rev acc, rest) in
      loop [first] rest in
  let take_opti_pivot toks =
    match take_linear_addend toks with
    | Some ((Add_lin (n, _, _) | Add_cst (n, 1)) as pivot, rest)
      when (match pivot with Add_lin _ -> n > 0 | Add_cst _ -> n = 0) ->
      Some (pivot, rest)
    | _ -> None in
  let subtract_sums lhs rhs =
    let lhs = match lhs with [Add_cst (0, 1)] -> [] | _ -> lhs in
    let rhs = match rhs with [Add_cst (0, 1)] -> [] | _ -> rhs in
    let neg_rhs = List.fold_right (fun a acc ->
        match acc, negate_addend a with
        | Some xs, Some na -> Some (na :: xs)
        | _ -> None) rhs (Some []) in
    Option.map (fun neg -> lhs @ neg) neg_rhs in
  let canonicalize_opti_atom atom_toks =
    let take_pair = function
      | Parser.LPAREN :: rest ->
        (match take_linear_sum rest with
         | Some (a1, Parser.COMMA :: rest) ->
           (match take_linear_sum rest with
            | Some (a2, [Parser.RPAREN]) -> Some (a1, a2)
            | _ -> None)
         | _ -> None)
      | _ -> None in
    let emit_subopti t1 t2 =
      match t1, t2 with
      | Some s1, Some s2 ->
        Some ([Parser.MIN; Parser.LPAREN]
              @ tokens_of_sorted_sum s1
              @ [Parser.COMMA]
              @ tokens_of_sorted_sum s2
              @ [Parser.RPAREN; Parser.LESSEQUAL; Parser.INT 0])
      | _ -> None in
    let emit_opti t1 t2 =
      match t1, t2 with
      | Some s1, Some s2 ->
        Some ([Parser.INT 0; Parser.EQUAL; Parser.MAX; Parser.LPAREN]
              @ tokens_of_sorted_sum s1
              @ [Parser.COMMA]
              @ tokens_of_sorted_sum s2
              @ [Parser.RPAREN])
      | _ -> None in
    match atom_toks with
    | Parser.MIN :: Parser.LPAREN :: rest ->
      (match take_linear_sum rest with
       | Some (a1, Parser.COMMA :: rest) ->
         (match take_linear_sum rest with
          | Some (a2, Parser.RPAREN :: Parser.LESSEQUAL :: rhs_toks) ->
            (match take_opti_pivot rhs_toks with
             | Some (rhs, []) ->
               emit_subopti (subtract_sums a1 [rhs]) (subtract_sums a2 [rhs])
             | _ -> None)
          | _ -> None)
       | _ -> None)
    | _ ->
      (match take_opti_pivot atom_toks with
       | Some (lhs, Parser.LESSEQUAL :: Parser.MAX :: rest) ->
         (match take_pair rest with
          | Some (a1, a2) ->
            emit_subopti (subtract_sums [lhs] a1) (subtract_sums [lhs] a2)
          | None -> None)
       | Some (lhs, Parser.EQUAL :: Parser.MIN :: rest) ->
         (match take_pair rest with
          | Some (a1, a2) ->
            emit_opti (subtract_sums [lhs] a1) (subtract_sums [lhs] a2)
          | None -> None)
       | Some (lhs, Parser.EQUAL :: Parser.MAX :: rest) ->
         (match take_pair rest with
          | Some (a1, a2) ->
            emit_opti (subtract_sums a1 [lhs]) (subtract_sums a2 [lhs])
          | None -> None)
       | _ -> None) in
  let take_ex_binders toks =
    let rec loop acc = function
      | tok :: Parser.COMMA :: rest when lident_of_token tok <> None ->
        loop (tok :: acc) rest
      | tok :: ((Parser.LBRACKET | Parser.DOT) :: _ as rest)
        when lident_of_token tok <> None ->
        Some (List.rev (tok :: acc), rest)
      | _ -> None in
    loop [] toks in
  let split_bracket_contents toks =
    let rec loop depth acc = function
      | [] -> None
      | Parser.RBRACKET :: rest when depth = 0 -> Some (List.rev acc, rest)
      | Parser.LBRACKET :: rest -> loop (depth + 1) (Parser.LBRACKET :: acc) rest
      | Parser.RBRACKET :: rest -> loop (depth - 1) (Parser.RBRACKET :: acc) rest
      | tok :: rest -> loop depth (tok :: acc) rest in
    loop 0 [] toks in
  let split_conjuncts toks =
    let rec loop depth cur acc = function
      | [] -> List.rev (List.rev cur :: acc)
      | Parser.LOGAND :: rest when depth = 0 ->
        loop 0 [] (List.rev cur :: acc) rest
      | Parser.LBRACKET :: rest ->
        loop (depth + 1) (Parser.LBRACKET :: cur) acc rest
      | Parser.RBRACKET :: rest ->
        loop (max 0 (depth - 1)) (Parser.RBRACKET :: cur) acc rest
      | tok :: rest -> loop depth (tok :: cur) acc rest in
    loop 0 [] [] toks in
  let is_sum_start_prev = function
    | None -> true
    | Some (Parser.LPAREN | Parser.COMMA | Parser.LBRACKET
           | Parser.LOGAND | Parser.LESSEQUAL | Parser.EQUAL) -> true
    | Some _ -> false in
  let is_sum_end_next = function
    | [] -> true
    | (Parser.RPAREN | Parser.COMMA | Parser.RBRACKET
      | Parser.LOGAND | Parser.LESSEQUAL | Parser.EQUAL) :: _ -> true
    | _ -> false in
  let rec canonicalize_tokens prev = function
    | [] -> []
    | Parser.EX :: rest ->
      (match take_ex_binders rest with
       | Some (binders, after) ->
         let sorted = List.sort compare binders in
         let rec intersperse = function
           | [] -> []
           | [b] -> [b]
           | b :: bs -> b :: Parser.COMMA :: intersperse bs in
         let emitted = Parser.EX :: intersperse sorted in
         let last = List.hd (List.rev emitted) in
         emitted @ canonicalize_tokens (Some last) after
       | None -> Parser.EX :: canonicalize_tokens (Some Parser.EX) rest)
    | Parser.LBRACKET :: rest ->
      (match split_bracket_contents rest with
       | Some (inside, after) ->
         let atoms = split_conjuncts inside in
         let canon_atoms = List.map (fun atom ->
             match canonicalize_opti_atom atom with
             | Some canon -> canon
             | None -> canonicalize_tokens None atom) atoms in
         let rec join_and = function
           | [] -> []
           | [a] -> a
           | a :: rest -> a @ (Parser.LOGAND :: join_and rest) in
         (Parser.LBRACKET :: join_and canon_atoms)
         @ (Parser.RBRACKET :: canonicalize_tokens (Some Parser.RBRACKET) after)
       | None ->
         Parser.LBRACKET :: canonicalize_tokens (Some Parser.LBRACKET) rest)
    | (tok :: rest) as all ->
      if is_sum_start_prev prev then
        match take_linear_sum all with
        | Some (addends, after)
          when List.length addends >= 2 && is_sum_end_next after ->
          let emitted = tokens_of_sorted_sum addends in
          let last = List.hd (List.rev emitted) in
          emitted @ canonicalize_tokens (Some last) after
        | _ -> tok :: canonicalize_tokens (Some tok) rest
      else tok :: canonicalize_tokens (Some tok) rest in
  canonicalize_tokens None tokens

let check_signature_roundtrip ?filename label content =
  let strip_docu docu tokens =
    match docu, tokens with
    | Some doc, Parser.DOCUCOMMENT d :: rest when d = doc -> Some rest
    | None, tokens -> Some tokens
    | Some _, _ -> None in
  let strip_val_header docu kind item_name tokens =
    match strip_docu docu tokens with
    | None -> None
    | Some tokens ->
      (match kind, tokens with
       | Aux.Left _, Parser.EXTERNAL :: name_tok :: Parser.COLON :: rest
         when lident_of_token name_tok = Some item_name -> Some rest
       | Aux.Right _, Parser.EXTERNAL :: Parser.LIDENT_RESERVED "val"
                      :: name_tok :: Parser.COLON :: rest
         when lident_of_token name_tok = Some item_name -> Some rest
       | Aux.Right _, Parser.LIDENT_RESERVED "val" :: name_tok :: Parser.COLON :: rest
         when lident_of_token name_tok = Some item_name -> Some rest
       | _ -> None) in
  (* The parser has already validated the header. A dot inside a precondition
     can belong to an existential type, so only a top-level dot ends the intro. *)
  let rec after_intro depth = function
    | Parser.LBRACKET :: rest -> after_intro (depth + 1) rest
    | Parser.RBRACKET :: rest when depth > 0 -> after_intro (depth - 1) rest
    | Parser.DOT :: rest when depth = 0 -> Some rest
    | _ :: rest -> after_intro depth rest
    | [] -> None in
  let constructor_arguments docu name args tokens =
    let rec before_arrow acc = function
      | Parser.LONGARROW :: _ when args <> [] && acc <> [] -> Some (List.rev acc)
      | Parser.LONGARROW :: _ -> None
      | [] -> if args = [] then Some [] else None
      | t :: rest -> before_arrow (t :: acc) rest in
    match strip_docu docu tokens with
    | Some (Parser.DATACONS :: Parser.UIDENT n :: Parser.COLON :: rest)
      when n = name ->
      let body = match rest with
        | Parser.ALL :: intro -> after_intro 0 intro
        | _ -> Some rest in
      Option.bind body (before_arrow [])
    | _ -> None in
  let compare_item item_name loc strip reprint what =
    let start = loc.Defs.beg_pos.Lexing.pos_cnum in
    let stop = loc.Defs.end_pos.Lexing.pos_cnum in
    if start < 0 || stop < start || stop > String.length content then
      Some (Printf.sprintf "%s (%s): invalid source span %d..%d"
              label item_name start stop)
    else
      let raw = String.sub content start (stop - start) in
      match strip (signature_tokens raw) with
      | None ->
        Some (Printf.sprintf "%s (%s): unexpected item header in %S"
                label item_name raw)
      | Some target_tokens ->
        let reprinted = reprint () in
        let target_canon = canonicalize_scheme_tokens target_tokens in
        let reprinted_canon =
          canonicalize_scheme_tokens (signature_tokens reprinted) in
        if target_canon = reprinted_canon then None
        else
          Some (Printf.sprintf
                  "%s (%s): reprinted %s differs\n  target:    %s\n  reprinted: %s"
                  label item_name what (String.trim raw) reprinted) in
  Terms.reset_state ();
  Fun.protect ~finally:Terms.reset_state (fun () ->
      let lexbuf = Lexing.from_string content in
      Option.iter (Lexing.set_filename lexbuf) filename;
      match InvarGenT.parse_signature lexbuf with
      | items ->
        List.filter_map (function
            | Terms.PrimVal (docu, item_name, sch, kind, loc) ->
              compare_item item_name loc (strip_val_header docu kind item_name)
                (fun () -> Terms.pr_to_str Terms.pr_typscheme sch) "scheme"
            | Terms.ValConstr (docu, Terms.CNam name, _, _, args, _, _, loc) ->
              compare_item name loc (constructor_arguments docu name args)
                (fun () -> Terms.pr_to_str (Aux.pr_sep_list " *" Terms.pr_ty) args)
                "constructor arguments"
            | Terms.OrderDecl _ | Terms.LatticeDecl _ | Terms.TypConstr _
            | Terms.PrimTyp _ | Terms.ValConstr _ -> None
            | Terms.LetVal _ | Terms.LetRecVal _ ->
              Some (label ^ ": unexpected let item in parsed signature")) items
      | exception Defs.Report_toplevel (msg, loc) ->
        let place = match loc with
          | None -> label
          | Some loc -> Format.asprintf "%a" Defs.pr_loc loc in
        [place ^ " " ^ msg])

let example_path = TestFixtures.example_path
let floor_path = TestFixtures.fixture_path "bench/floor"
let floor_dir () = TestFixtures.fixture_dir "bench/floor" ""

(* Strict fixture-editing helper from [TestFixtures]. Do not shadow this name
   locally; use [TestFixtures.substitute_all] when an absent fragment is valid. *)
let replace_all = TestFixtures.replace_all

(** Runs [k] on the base name of a fresh copy of [file ^ ".gadt"] in the
    temporary directory, then removes the copy and everything generated
    next to it. Tests run in parallel and several share an example, so
    nothing is written beside the fixtures. Afterwards error locations
    name the fixture again, not the deleted copy. *)
let with_scratch_copy file k =
  let prefix = "invargent_" ^ Filename.basename file ^ "_" in
  let copy = Filename.temp_file prefix ".gadt" in
  let base = Filename.chop_suffix copy ".gadt" in
  let cleanup () =
    Defs.current_file_name := file ^ ".gadt";
    List.iter (fun ext ->
        let path = base ^ ext in
        if Sys.file_exists path then Sys.remove path)
      [".gadt"; ".gadti"; ".ml"; ".mli"; ".cmi"; ".cmo"] in
  Fun.protect ~finally:cleanup (fun () ->
      let chan = open_out_bin copy in
      Fun.protect ~finally:(fun () -> close_out_noerr chan) (fun () ->
          output_string chan (input_file (file ^ ".gadt"));
          close_out chan);
      k base)

(** Fixture targets that the checker of #16 refutes, each with the filed
    issue recording the finding. Their outputs are compared with the
    targets as for any other fixture, and each must stay rejected, so that
    fixing the finding also updates this list.

    Most fixtures fail only on definite verdicts. When the solver runs out of
    its limit on an obligation, the tool rejects the program, but how far
    the solver gets depends on the machine and its load, so here the
    undecided obligation is reported and the fixture passes (#39). This
    holds for a listed fixture outside [must_decide]. A listed fixture
    that the checker accepts still fails. *)
let expected_rejections : (string * string) list = [
  (* An exact divisor needs an integral witness at every call. These
     exact-division controls pass arguments that can be odd. *)
  "liquid_bsearch_simpler_exact", "#147";
  "liquid_bsearch_exact", "#147";
  "liquid_bsearch_harder_exact", "#147";
  "liquid_bsearch2_simpler_exact", "#147";
  "liquid_bsearch2_exact", "#147";
  "liquid_bsearch2_harder1_exact", "#147";
  "liquid_bsearch2_harder2_exact", "#147";
  "liquid_bsearch2_harder3_exact", "#147";
  "liquid_bsearch2_harder4_exact", "#147";
  "liquid_heapsort_exact", "#147";
  "liquid_fft_simpler_exact", "#147";
  "liquid_fft_exact", "#147";
  "liquid_fft_tests_exact", "#147";
  "liquid_fft_full_exact", "#147";
  "liquid_fft_full_asserted_exact", "#147";
]

(** Fixtures whose every obligation reaches the solver without a
    quantifier, because the search exports its witnesses (#44): the checker
    must accept them on any machine. They run at the configured limits, and
    an undecided obligation fails such a fixture instead of falling back to
    the unchecked run (#39), because that fallback skips the count of
    quantified queries (#448). *)
let quantifier_free = [
  "limit_result_keys";
  "folded_cyclic_value"; "inferred_folded_cycle"; "weighted_prefix_cycle";
  "folded_quadratic_cycle";
  "liquid_heapsort_heapify_simpler";
  "liquid_heapsort_heapify_simpler2"; "liquid_heapsort_heapify_simpler3";
]

(** These quantified fixtures require a definite verdict. The checker uses
    the solver's resource limit alone so runner load cannot change that
    verdict. *)
let must_decide = [
  "affine_quarters";
  "moving_interval_guard"; "moving_native_menu"; "matrix_flatten"; "lattice_guard";
  "avl_tree_merge3_annotated"; "binary_plus_harder_annotated";
  "non_pointwise_fd_comp_harder_annotated";
  "liquid_bsearch2_harder4"; "liquid_bsearch2_harder4_exact";
  "liquid_bsearch2_harder4_annotated";
  "liquid_simplex_step_3_annotated"; "liquid_simplex_step_4_annotated";
  "liquid_gauss_rowMax_annotated"; "liquid_gauss_harder_annotated";
  "liquid_bsearch2_harder4_annotated_inplace"; "liquid_simplex_step_4_annotated_inplace";
  "liquid_gauss_harder_annotated_inplace";
  "separate_subst_min_int";
  "disjelim_min_int_rhs";
]

(* Use the checker's SMT-LIB session so a wrapper can launch z3 in stdin
   mode. Display the single version reply as a label. When checker logging
   is enabled, the log includes the version session's setup. *)
let solver_version () =
  try
    Checker.with_solver (fun solver ->
        Smt.send ~record:false solver "(get-info :version)";
        flush solver.Smt.oc;
        Printf.sprintf "%s %s" solver.Smt.name (Smt.read_line ~record:false solver))
  with Defs.Report_toplevel _ | Unix.Unix_error _ | Sys_error _ ->
    "solver version unavailable"

let explain_required_verdict name rlimit msg =
  Printf.sprintf "%s\n%s ran with %s, base -check_rlimit %d and -check_timeout 0"
    msg name (solver_version ()) rlimit

let run_required_verdict name run =
  let rlimit = !Checker.rlimit and timeout = !Checker.timeout_ms in
  Checker.timeout_ms := 0;
  match Fun.protect ~finally:(fun () -> Checker.timeout_ms := timeout) run with
  | res -> res
  | exception Checker.Rejected { msg; loc; refuted } ->
    let msg = explain_required_verdict name rlimit msg in
    raise (Checker.Rejected { msg; loc; refuted })

(* Appends one record ["new", fixture, case, budget, count] to [path]. The
   case is the suite case's label and the budget is [Settings.budget] from
   [SearchWiring.settings_of_globals ()]. Only tests write that budget, so it
   holds for the whole run; the record refuses a run that changes it. *)
let record_fixture_pass_count ~path ~case name f =
  if case = "" || String.exists (fun c -> c = '\t' || c = '\n' || c = '\r') case then
    invalid_arg (Printf.sprintf "fixture pass-count case label is empty or has a tab or line break: %S" case);
  let current_budget () =
    (SearchWiring.settings_of_globals ()).Invargent_search.Settings.budget in
  let budget = current_budget () in
  let report count =
    let now = current_budget () in
    if now <> budget then
      failwith (Printf.sprintf "%s: iteration budget changed from %d to %d during the fixture run"
                  case budget now);
    (* Each shard appends a complete record in one write. Dune may
       truncate the test's buffered output. *)
    let record = Printf.sprintf "new\t%s\t%s\t%d\t%d\n" name case budget count in
    let fd = Unix.openfile path [Unix.O_WRONLY; Unix.O_CREAT; Unix.O_APPEND] 0o600 in
    Fun.protect ~finally:(fun () -> Unix.close fd) (fun () ->
        if Unix.single_write_substring fd record 0 (String.length record) <> String.length record then
          failwith ("Incomplete fixture pass-count record in " ^ path)) in
  Trace.with_max_pass_count report f

let with_fixture_pass_count ~case name f =
  match Sys.getenv_opt "INVARGENT_PASS_COUNTS" with
  | None | Some "" -> f ()
  | Some path -> record_fixture_pass_count ~path ~case name f

(* Run a fixture through the production checked driver. For listed expected
   rejections, compare the golden output from an explicitly unchecked run and
   assert rejection separately through the production driver. *)
let run_fixture ?(expected_rejections=expected_rejections) ?(must_decide=must_decide)
    ?(quantifier_free=quantifier_free) ~do_ml ~full_annot file out =
  let name = Filename.basename file in
  let listed = List.assoc_opt name expected_rejections in
  let decide = List.mem name must_decide in
  let unquantified = List.mem name quantifier_free in
  let rlimit = !Checker.rlimit in
  let run_checked () =
    if unquantified then (
      let before = Checker.stats.Checker.quantified in
      let res = InvarGenT.process_file ~do_sig:true ~do_ml ~full_annot
          (out ^ ".gadt") in
      assert_equal ~printer:string_of_int
        ~msg:("quantified solver queries for " ^ name) 0
        (Checker.stats.Checker.quantified - before);
      res)
    else
      InvarGenT.process_file ~do_sig:true ~do_ml ~full_annot
        (out ^ ".gadt") in
  match listed with
  | Some issue ->
    let verif_res =
      InvarGenT.process_file ~do_sig:true ~do_ml ~full_annot
        ~check:ignore (out ^ ".gadt") in
    Terms.reset_state ();
    Infer.reset_state ();
    let check () =
      InvarGenT.process_file ~do_sig:false ~do_ml:false ~verif_ml:false ~full_annot (out ^ ".gadt") in
    (match (if decide then run_required_verdict name check else check ()) with
     | _ ->
       let msg = Printf.sprintf
           "the checker now accepts %s: remove it from the expected rejections (%s)"
           name issue in
       assert_failure (if decide then explain_required_verdict name rlimit msg else msg)
     | exception Checker.Rejected { refuted = true; _ } -> ()
     | exception Checker.Rejected { refuted = false; msg; _ } when not decide ->
       Format.printf "@\nUndecided, passing (#39): %s, listed as refuted (%s)@\n%s@\n%!"
         name issue msg);
    verif_res
  | None when decide -> run_required_verdict name run_checked
  | None ->
    match run_checked () with
    | res -> res
    | exception Checker.Rejected { refuted = false; msg; _ } when unquantified ->
      assert_failure (Printf.sprintf
          "the checker left quantifier-free %s undecided; it must accept it (#448)\n%s"
          name msg)
    | exception Checker.Rejected { refuted = false; msg; _ } ->
      Format.printf "@\nUndecided, passing (#39): %s@\n%s@\n%!" name msg;
      Terms.reset_state ();
      Infer.reset_state ();
      InvarGenT.process_file ~do_sig:true ~do_ml ~full_annot
        ~check:ignore (out ^ ".gadt")

let fixture_case ?description ?(around=(fun run -> run ())) ?todo_reason file run =
  let name = Filename.basename file in
  let label =
    if List.mem name must_decide then name ^ ": required verdict for " ^ name
    else name in
  let label = match description with
    | None -> label
    | Some description -> label ^ ": " ^ description in
  label >:: (fun () ->
      Option.iter todo todo_reason;
      around (fun () -> run label))

let skip_debug_fixture run =
  skip_if !debug "debug";
  run ()

let skip_long_fixture reason run =
  skip_debug_fixture (fun () ->
      skip_if !short_tests_only reason;
      run ())

let skip_non_63_bit_fixture run =
  skip_debug_fixture (fun () ->
      skip_if (Sys.int_size <> 63) "63-bit int fixture";
      run ())

(* Every fixture compared by a runnable golden case in [tests], with whether
   it needs 63-bit ints. Cases skipped with [~todo_reason] are excluded so no
   target goes uncompared silently. *)
let golden_targets : (string, bool) Hashtbl.t = Hashtbl.create 300

let fixture_int_size_mismatch name =
  Sys.int_size <> 63 && Hashtbl.find_opt golden_targets name = Some true

let register_golden_target ?(needs_63_bit=false) name =
  let prev = Option.value ~default:false (Hashtbl.find_opt golden_targets name) in
  Hashtbl.replace golden_targets name (prev || needs_63_bit)

let compare_additional_target ?(transform = Fun.id) name =
  register_golden_target name;
  fun out ->
    assert_equal ~cmp:equal_signature_tokens ~printer:(fun x -> x)
      (input_file (example_path name ^ ".gadti.target"))
      (transform (input_file (out ^ ".gadti")))

let test_case ?description ?around ?todo_reason
    ?(test_annot=false) ?(full_annot=test_annot) ?(do_ml=true) ?(cmp_sig=equal_signature_tokens)
    ?drop_assert_false
    ?richer_answers ?more_general_num
    ?prefer_guess ?ty_abd_timeout
    ?prefer_bound_to_local ?prefer_bound_to_outer
    ?only_off_by_1 ?same_with_assertions ?reward_constrn
    ?abd_rotations ?num_abd_timeout
    ?num_abd_fail_timeout ?nodeadcode ?iterations_timeout
    ?(after=fun _ -> ()) file =
  if Option.is_none todo_reason then (
    let needs_63_bit = match around with
      | Some f -> f == skip_non_63_bit_fixture
      | None -> false in
    register_golden_target ~needs_63_bit (Filename.basename file));
  fixture_case ?description ?around ?todo_reason file @@ fun case ->
  if !debug then Printexc.record_backtrace true;
  Terms.reset_state ();
  Infer.reset_state ();
  let file = example_path file in
  let old_drop_assert_false = !OCaml.drop_assert_false in
  (match drop_assert_false with
   | None -> ()
   | Some drop_assert_false -> OCaml.drop_assert_false := drop_assert_false);
  let old_richer_answers = !SearchConfig.richer_answers in
  (match richer_answers with
   | None -> ()
   | Some richer_answers -> SearchConfig.richer_answers := richer_answers);
  let old_more_general_num = !SearchConfig.num_more_general in
  (match more_general_num with
   | None -> ()
   | Some more_general_num -> SearchConfig.num_more_general := more_general_num);
  let old_prefer_guess = !SearchConfig.prefer_guess in
  (match prefer_guess with
   | None -> ()
   | Some prefer_guess -> SearchConfig.prefer_guess := prefer_guess);
  let old_timeout_count = !SearchConfig.term_abd_timeout in
  (match ty_abd_timeout with
   | None -> ()
   | Some timeout_count -> SearchConfig.term_abd_timeout := timeout_count);
  let old_prefer_bound_to_local = !SearchConfig.prefer_bound_to_local in
  (match prefer_bound_to_local with
   | None -> ()
   | Some prefer_bound_to_local ->
     SearchConfig.prefer_bound_to_local := prefer_bound_to_local);
  let old_prefer_bound_to_outer = !SearchConfig.prefer_bound_to_outer in
  (match prefer_bound_to_outer with
   | None -> ()
   | Some prefer_bound_to_outer ->
     SearchConfig.prefer_bound_to_outer := prefer_bound_to_outer);
  let old_only_off_by_1 = !SearchConfig.only_off_by_1 in
  (match only_off_by_1 with
   | None -> ()
   | Some only_off_by_1 ->
     SearchConfig.only_off_by_1 := only_off_by_1);
  let old_same_with_assertions = !SearchConfig.same_with_assertions in
  (match same_with_assertions with
   | None -> ()
   | Some same_with_assertions ->
     SearchConfig.same_with_assertions := same_with_assertions);
  let old_reward_constrn = !SearchConfig.reward_constrn in
  (match reward_constrn with
   | None -> ()
   | Some reward_constrn ->
     SearchConfig.reward_constrn := reward_constrn);
  let old_abd_rotations = !SearchConfig.num_abd_rotations in
  (match abd_rotations with
   | None -> ()
   | Some abd_rotations -> SearchConfig.num_abd_rotations := abd_rotations);
  let old_num_abd_timeout = !GuardBudget.abd_timeout_count in
  (match num_abd_timeout with
   | None -> ()
   | Some num_abd_timeout -> GuardBudget.abd_timeout_count := num_abd_timeout);
  let old_num_abd_fail_timeout = !SearchConfig.num_abd_fail_timeout_count in
  (match num_abd_fail_timeout with
   | None -> ()
   | Some num_abd_fail_timeout ->
     SearchConfig.num_abd_fail_timeout_count := num_abd_fail_timeout);
  let old_nodeadcode = !Defs.nodeadcode in
  (match nodeadcode with
   | None -> ()
   | Some nodeadcode -> Defs.nodeadcode := nodeadcode);
  let old_iterations_timeout = !SearchConfig.iterations_timeout in
  Option.iter (fun n -> SearchConfig.iterations_timeout := n) iterations_timeout;
  (try
     with_scratch_copy file (fun out ->
       let verif_res =
         (*[* Format.printf "test_case: file=%s@\n%!" file; *]*)
         with_fixture_pass_count ~case (Filename.basename file) (fun () ->
             run_fixture ~do_ml ~full_annot file out) in
       assert_equal ~cmp:cmp_sig ~printer:(fun x->x)
         (input_file (file^".gadti.target"))
         (input_file (out^".gadti"));
       assert_bool "Failed verification of .ml/.mli code"
         (verif_res = None || verif_res = Some 0);
       if test_annot
       then assert_equal ~cmp:Aux.equal_modulo_layout ~printer:(fun x->x)
           (input_file (file^".ml.target"))
           (input_file (out^".ml"));
       after out)
   with
   | (Defs.Report_toplevel _ | Terms.Contradiction _
     | Terms.NoAnswer _ | Checker.Rejected _) as exn ->
     ignore (Format.flush_str_formatter ());
     (match exn with
      | Checker.Rejected {msg; loc; _} ->
        Format.fprintf Format.str_formatter "%a@\n%s" Defs.pr_loc_long loc msg
      | exn -> Terms.pr_exception Format.str_formatter exn);
     let msg = Format.flush_str_formatter () in
     Format.printf "@\n%s@\n%!"  msg;
     Printexc.print_backtrace stdout;
     OCaml.drop_assert_false := old_drop_assert_false;
     SearchConfig.richer_answers := old_richer_answers;
     SearchConfig.num_more_general := old_more_general_num;
     SearchConfig.prefer_guess := old_prefer_guess;
     SearchConfig.term_abd_timeout := old_timeout_count;
     SearchConfig.prefer_bound_to_local := old_prefer_bound_to_local;
     SearchConfig.prefer_bound_to_outer := old_prefer_bound_to_outer;
     SearchConfig.only_off_by_1 := old_only_off_by_1;
     SearchConfig.same_with_assertions := old_same_with_assertions;
     SearchConfig.reward_constrn := old_reward_constrn;
     SearchConfig.num_abd_rotations := old_abd_rotations;
     GuardBudget.abd_timeout_count := old_num_abd_timeout;
     SearchConfig.num_abd_fail_timeout_count := old_num_abd_fail_timeout;
     Defs.nodeadcode := old_nodeadcode;
     SearchConfig.iterations_timeout := old_iterations_timeout;
     assert_failure msg
   | exn ->
     OCaml.drop_assert_false := old_drop_assert_false;
     SearchConfig.richer_answers := old_richer_answers;
     SearchConfig.num_more_general := old_more_general_num;
     SearchConfig.prefer_guess := old_prefer_guess;
     SearchConfig.term_abd_timeout := old_timeout_count;
     SearchConfig.prefer_bound_to_local := old_prefer_bound_to_local;
     SearchConfig.prefer_bound_to_outer := old_prefer_bound_to_outer;
     SearchConfig.only_off_by_1 := old_only_off_by_1;
     SearchConfig.same_with_assertions := old_same_with_assertions;
     SearchConfig.reward_constrn := old_reward_constrn;
     SearchConfig.num_abd_rotations := old_abd_rotations;
     GuardBudget.abd_timeout_count := old_num_abd_timeout;
     SearchConfig.num_abd_fail_timeout_count := old_num_abd_fail_timeout;
     Defs.nodeadcode := old_nodeadcode;
     SearchConfig.iterations_timeout := old_iterations_timeout;
     raise exn);
  OCaml.drop_assert_false := old_drop_assert_false;
  SearchConfig.richer_answers := old_richer_answers;
  SearchConfig.num_more_general := old_more_general_num;
  SearchConfig.prefer_guess := old_prefer_guess;
  SearchConfig.term_abd_timeout := old_timeout_count;
  SearchConfig.prefer_bound_to_local := old_prefer_bound_to_local;
  SearchConfig.prefer_bound_to_outer := old_prefer_bound_to_outer;
  SearchConfig.only_off_by_1 := old_only_off_by_1;
  SearchConfig.same_with_assertions := old_same_with_assertions;
  SearchConfig.reward_constrn := old_reward_constrn;
  SearchConfig.num_abd_rotations := old_abd_rotations;
  GuardBudget.abd_timeout_count := old_num_abd_timeout;
  SearchConfig.num_abd_fail_timeout_count := old_num_abd_fail_timeout;
  Defs.nodeadcode := old_nodeadcode;
  SearchConfig.iterations_timeout := old_iterations_timeout

let run_example ?description ?around ?todo_reason
    ?test_annot ?cmp_sig ?full_annot ?nodeadcode ?expect_exn name =
  test_case ?description ?around ?todo_reason ?test_annot ?cmp_sig ?full_annot ?nodeadcode
    ~after:(fun out ->
      let command = "ocaml -noinit " ^ Filename.quote (out ^ ".ml") in
      let command = match expect_exn with
        | None -> command
        | Some name ->
          (* The toplevel can wrap an uncaught exception report across lines. *)
          command ^ " 2>&1 | tr '\\n' ' ' | grep -q " ^
          Filename.quote ("Exception: *" ^ name) in
      assert_equal ~printer:string_of_int 0
        (Sys.command command))
    name

let selected_solve ?on_unreachable_arm check_only =
  InvarGenT.solve_checked_with ?on_unreachable_arm check_only

let infer_program ?check ?solver ?accept ?on_commit ?on_holes
    ?on_written_schemes ?extra_layers program =
  let check_excluded check_only = selected_solve check_only in
  let solver = match solver with Some solver -> solver | None -> check_excluded [] in
  InvarGenT.infer ?check ?accept ?on_commit ?on_holes ?on_written_schemes
    ?extra_layers ~check_excluded ~solver (Infer.normalize_program program)

(* [~fixture:(case, key)] records the pass count of [key] under the suite case
   labelled [case]. *)
let infer_source ?check ?on_written_schemes ?extra_layers ?fixture source =
  let infer () =
    Terms.reset_state ();
    Infer.reset_state ();
    let program = InvarGenT.parse (Lexing.from_string source) in
    infer_program ?check ?on_written_schemes ?extra_layers program in
  match fixture with
  | None -> infer ()
  | Some (case, name) -> with_fixture_pass_count ~case name infer

let check_and_run ?expect_output annot =
  InvarGenT.check_annotated annot;
  let ml, ch = Filename.open_temp_file "invargent_inline_" ".ml" in
  Fun.protect ~finally:(fun () -> close_out_noerr ch; Sys.remove ml) (fun () ->
      Format.fprintf (Format.formatter_of_out_channel ch) "%a@.%!"
        (OCaml.pr_ml ~funtys:false ~lettys:false) annot;
      close_out ch;
      let cmd = "ocaml -noinit " ^ Filename.quote ml in
      match expect_output with
      | None -> assert_equal ~printer:string_of_int 0 (Sys.command cmd)
      | Some expected ->
        let ic = Unix.open_process_in cmd in
        let output =
          match In_channel.input_all ic with
          | output -> output
          | exception exn -> ignore (Unix.close_process_in ic); raise exn in
        assert_equal (Unix.WEXITED 0) (Unix.close_process_in ic);
        assert_equal ~printer:Fun.id expected output)

let uses_for name annot =
  List.concat_map (function
      | Terms.ILetVal (_, _, _, _, _, ch, _, _)
      | Terms.ILetRecVal (_, _, _, _, _, ch, _, _) ->
        List.filter (fun ((k, _), _) -> k = name) ch.Terms.uses
      | _ -> []) annot

let contains = Aux.contains

let assert_fixture_refuted name expected =
  Terms.reset_state ();
  Infer.reset_state ();
  let timeout = !Checker.timeout_ms in
  Checker.timeout_ms := 0;
  Fun.protect ~finally:(fun () -> Checker.timeout_ms := timeout) (fun () ->
      with_scratch_copy (example_path name) (fun out ->
          match InvarGenT.process_file (out ^ ".gadt") with
          | _ -> assert_failure (name ^ " passed the checker")
          | exception Checker.Rejected {refuted = true; msg; _} ->
            assert_bool msg (contains msg expected)))

let compile_exported_ml ?(drop_assert_false=true) ?(funtys=false) ?(lettys=false)
    ?(ocamlc_flags="-w -25") ?(run_suffix="") annot =
  let saved_drop = !OCaml.drop_assert_false in
  OCaml.drop_assert_false := drop_assert_false;
  let ml = Filename.temp_file "invargent_export_" ".ml" in
  let base = Filename.chop_suffix ml ".ml" in
  Fun.protect ~finally:(fun () ->
      OCaml.drop_assert_false := saved_drop;
      List.iter (fun ext -> if Sys.file_exists (base ^ ext) then Sys.remove (base ^ ext))
        [".ml"; ".cmi"; ".cmo"]) (fun () ->
      let rendered = Terms.pr_to_str (OCaml.pr_ml ~funtys ~lettys) annot in
      let ch = open_out ml in
      Fun.protect ~finally:(fun () -> close_out_noerr ch) (fun () ->
          output_string ch rendered;
          if run_suffix <> "" then (output_char ch '\n'; output_string ch run_suffix);
          output_char ch '\n');
      let cmd = Printf.sprintf "ocamlc %s -c %s" ocamlc_flags (Filename.quote ml) in
      assert_equal ~msg:("ocamlc failed:\n" ^ rendered) ~printer:string_of_int 0
        (Sys.command cmd);
      if run_suffix <> "" then
        assert_equal ~msg:("ocaml -noinit failed:\n" ^ rendered) ~printer:string_of_int 0
          (Sys.command ("ocaml -noinit " ^ Filename.quote ml));
      rendered)

let check_export ~expect ?(run_suffix="") label src =
  let _, annot = infer_source src in
  Checker.check_program annot;
  List.iter (fun (drop_assert_false, funtys, lettys) ->
      let rendered =
        compile_exported_ml ~drop_assert_false ~funtys ~lettys
          ~ocamlc_flags:"-w +8-25 -warn-error +8"
          ~run_suffix annot in
      match expect with
      | `Refutes ->
        assert_bool (label ^ " should emit refutation -> .:\n" ^ rendered)
          (contains rendered "-> .")
      | `Falls_back ->
        assert_bool (label ^ " must not emit -> .:\n" ^ rendered)
          (not (contains rendered "-> ."));
        assert_bool (label ^ " should fall back to assert false:\n" ^ rendered)
          (contains rendered "assert false"))
    [true, false, false; false, false, false; false, true, true]

let check_neighbour_main label source =
  let gamma, annot = infer_source source in
  Checker.check_program annot;
  assert_bool (label ^ " infers f and main")
    (List.mem_assoc "f" gamma && List.mem_assoc "main" gamma);
  ignore (compile_exported_ml ~run_suffix:"let () = assert main" annot)

let write_text_file path text =
  let channel = open_out path in
  Fun.protect ~finally:(fun () -> close_out_noerr channel) (fun () ->
      output_string channel text; close_out channel)

let remove_if_exists path =
  if Sys.file_exists path then Sys.remove path

(** Runs [f] on a fresh directory and removes the directory and its
    entries afterwards, making them writable first. *)
let with_export_dir ?(prefix = "invargent_export_") f =
  let dir = Filename.temp_dir prefix "" in
  let rec remove path =
    match (Unix.lstat path).Unix.st_kind with
    | Unix.S_DIR ->
      Unix.chmod path 0o755;
      Array.iter (fun f -> remove (Filename.concat path f)) (Sys.readdir path);
      Unix.rmdir path
    | _ -> Sys.remove path in
  Fun.protect ~finally:(fun () -> remove dir) (fun () -> f dir)

let listing dir = List.sort compare (Array.to_list (Sys.readdir dir))
let pr_listing = String.concat ", "

type cli_streams =
  | Merged  (** standard output and standard error share one file *)
  | Split   (** standard output and standard error are captured separately *)

(** Runs the built [invargent] executable with exact [args] and optional
    child [env], returning its exit status, stdout (or merged stdout+stderr
    under [Merged]), and stderr (empty under [Merged]). *)
let run_cli_raw ?env ~streams args =
  let exe = Filename.concat (Filename.dirname Sys.executable_name) MainExePath.path in
  assert_bool ("missing CLI executable: " ^ exe) (Sys.file_exists exe);
  let open_out_fd path =
    Unix.openfile path [Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC] 0o600 in
  let rec wait pid =
    try Unix.waitpid [] pid
    with Unix.Unix_error (Unix.EINTR, _, _) -> wait pid in
  let spawn argv fd_out fd_err =
    match env with
    | None -> Unix.create_process exe argv Unix.stdin fd_out fd_err
    | Some env -> Unix.create_process_env exe argv env Unix.stdin fd_out fd_err in
  let argv = Array.of_list (exe :: args) in
  with_export_dir ~prefix:"invargent_cli_" (fun dir ->
      let out_file = Filename.concat dir "stdout.txt" in
      match streams with
      | Merged ->
        let fd = open_out_fd out_file in
        let pid =
          Fun.protect ~finally:(fun () -> Unix.close fd) (fun () ->
              spawn argv fd fd) in
        let _, status = wait pid in
        status, input_file out_file, ""
      | Split ->
        let err_file = Filename.concat dir "stderr.txt" in
        let fd_out = open_out_fd out_file and fd_err = open_out_fd err_file in
        let pid =
          Fun.protect ~finally:(fun () -> Unix.close fd_out; Unix.close fd_err) (fun () ->
              spawn argv fd_out fd_err) in
        let _, status = wait pid in
        status, input_file out_file, input_file err_file)

(** Runs the built [invargent] executable on [args]. *)
let run_cli ~streams args =
  run_cli_raw ~streams args

let run_invargent_cli args =
  let status, out, _ = run_cli ~streams:Merged args in
  status, out

let run_cli_on_source ?(prefix = "invargent_cli_src_") ~streams extra_args source =
  with_export_dir ~prefix (fun dir ->
      let src_file = Filename.concat dir "source.gadt" in
      write_text_file src_file source;
      run_cli ~streams (extra_args @ [src_file]))

let run_invargent_cli_on_source extra_args source =
  let status, out, _ = run_cli_on_source ~streams:Merged extra_args source in
  status, out

let pr_process_status = function
  | Unix.WEXITED n -> Printf.sprintf "WEXITED %d" n
  | Unix.WSIGNALED n -> Printf.sprintf "WSIGNALED %d" n
  | Unix.WSTOPPED n -> Printf.sprintf "WSTOPPED %d" n

let dead_code_hint = "To allow unreachable branches, try -allow_dead_code."

(** Runs the CLI on [source] and asserts a rejection that prints [expect]
    and no [-allow_dead_code] hint (#389, #440). *)
let assert_cli_rejects_without_hint ~expect flags source =
  let status, out = run_invargent_cli_on_source flags source in
  assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 2) status;
  assert_bool out (contains out expect);
  assert_bool ("unexpected hint:\n" ^ out) (not (contains out dead_code_hint))

(** Runs the CLI on [source], whose dead arm is a type mismatch: by default
    it rejects with the [-allow_dead_code] hint, and the flag admits it. *)
let assert_cli_dead_arm_hint source =
  let status, out = run_invargent_cli_on_source [] source in
  assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 2) status;
  assert_bool out (contains out "Contradiction in type: Type mismatch");
  assert_bool ("missing hint:\n" ^ out) (contains out dead_code_hint);
  let status, out = run_invargent_cli_on_source ["-allow_dead_code"] source in
  assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 0) status

(** Runs the CLI on [source] and asserts default [Type mismatch] with no
    [-allow_dead_code] hint, plus a located refusal matching [expect] and no
    hint under [-allow_dead_code]. *)
let assert_cli_dead_arm_located_refusal ~expect source =
  assert_cli_rejects_without_hint ~expect:"Contradiction in type: Type mismatch"
    [] source;
  let status, out =
    run_invargent_cli_on_source ["-allow_dead_code"] source in
  assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 2) status;
  assert_bool ("expected located refusal matching " ^ expect ^ ":\n" ^ out)
    ((contains out "line " || contains out "lines ")
     && contains out expect);
  assert_bool ("unexpected hint:\n" ^ out)
    (not (contains out dead_code_hint))

(** The reason a negative control expects its program to be rejected.
    A control names one, so that a typo in its program fails the test
    instead of passing as the expected rejection. *)
type rejection =
  | Type_mismatch  (** two types do not unify *)
  | Quantifier_violation of Defs.sort
    (** a [Terms.NoAnswer] answer in the given sort would let a variable escape its quantifier *)
  | Num_contradiction  (** numeric constraints, such as min/max alternatives, have no solution *)
  | Num_abduction  (** numeric abduction finds no guard that admits the program *)
  | Num_deadcode  (** numeric abduction rejects every candidate under [nodeadcode] *)
  | Order_contradiction  (** order constraints have no finite-domain solution *)
  | Order_abduction  (** order abduction finds no guard that admits the program *)
  | Lattice_contradiction  (** lattice constraints have no distributive-lattice solution *)
  | Lattice_abduction  (** lattice abduction finds no guard that admits the program *)
  | Num_budget  (** numeric abduction exhausts its budget and leaves the obligation undecided *)
  | Guard_budget  (** cumulative work in a guarded search exhausts its budget *)
  | Guard_projection_budget  (** required projections repeatedly reach their row limits *)
  | Reachable_assert  (** an [assert false] branch is reachable *)
  | Range  (** a number exceeds the source coefficient range *)
  | Not_converging  (** the main loop runs out of iterations: a budget stop, not a refutation *)
  | Hidden_extremum  (** a min/max requirement constrains an index beyond its precondition or branch premise (#7, #76) *)
  | Unavailable_key  (** no single admitted call key avoids every guarded band (#98) *)
  | Unreachable_arm  (** a real-code source arm's premise is unsatisfiable (#205) *)
  | Type_abduction  (** term abduction finds no type answer *)
  | Source of string  (** a lexer, parser or scope error whose message contains the string *)

let pr_rejection = function
  | Type_mismatch -> "a type mismatch"
  | Quantifier_violation sort -> "a quantifier violation in " ^ Defs.sort_str sort
  | Num_contradiction -> "a numeric contradiction"
  | Num_abduction -> "a failed numeric abduction"
  | Num_deadcode -> "a numeric dead-code rejection"
  | Order_contradiction -> "an order contradiction"
  | Order_abduction -> "a failed order abduction"
  | Lattice_contradiction -> "a lattice contradiction"
  | Lattice_abduction -> "a failed lattice abduction"
  | Num_budget -> "an exhausted numeric abduction"
  | Guard_budget -> "an exhausted guarded numeric search"
  | Guard_projection_budget -> "repeated projection row limits in a guarded numeric search"
  | Reachable_assert -> "a reachable assert false"
  | Range -> "a range stop"
  | Not_converging -> "non-converging answers"
  | Hidden_extremum -> "a min/max requirement beyond the precondition or branch premise"
  | Unavailable_key -> "no admitted call key avoids every guarded band"
  | Unreachable_arm -> "an unreachable real-code match arm"
  | Type_abduction -> "a failed term abduction"
  | Source s -> "a source error mentioning \"" ^ s ^ "\""

let starts_with prefix text = String.starts_with ~prefix text

(** The reason a rejection names, or [None] for an exception that is not
    a rejection of the program. Messages are matched only where one
    constructor carries several reasons. *)
let rejection_of = function
  | Defs.Report_toplevel (msg, _) | Terms.NoAnswer (_, msg, _, _)
    when contains msg "source coefficient range" -> Some Range
  | Defs.Report_toplevel (msg, _) -> Some (Source msg)
  | Terms.Contradiction (Defs.Type_sort, "Type mismatch", _, _) -> Some Type_mismatch
  | Terms.Contradiction (_, msg, _, _) | Terms.NoAnswer (_, msg, _, _)
    when msg = Invargent_search.Problem.reachable_assert_msg -> Some Reachable_assert
  | Terms.NoAnswer (sort, msg, _, _)
    when starts_with "Quantifier violation" msg -> Some (Quantifier_violation sort)
  (* Keep Contradiction quantifier violations distinct from both NoAnswer
     Quantifier_violation and the sort-contradiction catch-alls below. *)
  | Terms.Contradiction (_, msg, _, _)
    when starts_with "Quantifier violation" msg -> None
  | Terms.Contradiction (Defs.Num_sort, msg, _, _)
    when msg = NumDefs.hidden_extremum_msg -> Some Hidden_extremum
  | Terms.Contradiction (Defs.Num_sort, msg, _, _)
    when msg = Infer.unavailable_key_msg -> Some Unavailable_key
  | Terms.Contradiction (_, msg, _, _)
    when msg = Invargent_search.Problem.unreachable_arm_msg -> Some Unreachable_arm
  | Terms.Contradiction (Defs.Num_sort, _, _, _) -> Some Num_contradiction
  | Terms.Contradiction (Defs.Order_sort, _, _, _) -> Some Order_contradiction
  | Terms.NoAnswer (Defs.Order_sort, "order abduction failed", _, _) -> Some Order_abduction
  | Terms.Contradiction (Defs.Lattice_sort, _, _, _) -> Some Lattice_contradiction
  | Terms.NoAnswer (Defs.Lattice_sort, "lattice abduction failed", _, _) -> Some Lattice_abduction
  | Terms.NoAnswer (Defs.Num_sort, msg, _, _)
    when msg = NumLogic.abd_projection_limit_msg || msg = NumLogic.case_split_limit_msg ->
    Some Num_budget
  | Terms.NoAnswer (Defs.Num_sort, msg, _, _) when msg = NumDefs.guard_search_limit_msg ->
    Some Guard_budget
  | Terms.NoAnswer (Defs.Num_sort, msg, _, _) when msg = NumDefs.guard_projection_limit_msg ->
    Some Guard_projection_budget
  | Terms.NoAnswer (Defs.Num_sort, "numerical abduction failed", _, _) ->
    (* The same flags select the command line's hints to raise a limit. *)
    if !Defs.num_abd_timeout_flag || !Defs.num_abd_candidates_flag || !Defs.num_abd_fail_flag
    then Some Num_budget
    else if !Defs.deadcode_flag && !Defs.nodeadcode
    then Some Num_deadcode
    else Some Num_abduction
  | Terms.NoAnswer (Defs.Type_sort, "Answers do not converge", _, _) -> Some Not_converging
  | Terms.NoAnswer (Defs.Type_sort, "term abduction failed", _, _) -> Some Type_abduction
  | _ -> None

let matches expected actual = match expected, actual with
  | Source part, Source msg -> contains msg part
  | _ -> expected = actual

(** Fails unless [run ()] raises a rejection for the [expected] reason.
    The failure message prints the raised error and any recognized reason. *)
let assert_rejected msg expected run =
  let failure got = assert_failure
      (msg ^ ": expected " ^ pr_rejection expected ^ ", got " ^ got) in
  match run () with
  | () -> failure "no error"
  | exception exn ->
    match rejection_of exn with
    | Some actual when matches expected actual -> ()
    | actual ->
      let shown = try Terms.pr_to_str Terms.pr_exception exn
        with _ -> Printexc.to_string exn in
      let shown = String.trim shown in
      match actual with
      | Some (Source _) -> failure ("a source error\n" ^ shown)
      | Some actual -> failure (pr_rejection actual ^ "\n" ^ shown)
      | None -> failure shown

(** A negative control: [source] must be rejected for the [expected]
    reason. *)
let assert_rejects msg expected source =
  let file = !Defs.current_file_name in
  Defs.current_file_name := "<inline source>";
  Fun.protect ~finally:(fun () -> Defs.current_file_name := file) (fun () ->
      assert_rejected msg expected (fun () -> ignore (infer_source source)))

let assert_num_reject ?(abd_fail=false) ?flag_label expected msg source =
  let prefix = match flag_label with Some label -> label | None -> msg in
  assert_rejects msg expected source;
  if abd_fail then
    assert_bool (prefix ^ ": Joint abd_fail_flag fired") !Defs.num_abd_fail_flag
  else
    assert_bool (prefix ^ ": Joint abd_fail_flag did not fire") (not !Defs.num_abd_fail_flag);
  assert_bool (prefix ^ ": step budget did not fire") (not !Defs.num_abd_timeout_flag);
  assert_bool (prefix ^ ": candidate budget did not fire") (not !Defs.num_abd_candidates_flag)


(** {2 Guarded arms of real code (#6, #12)}

    A path that ends in [assert false] must be unreachable, and the solver
    may narrow the domain to make it so. A path that ends in real code
    must type-check and is never excluded. Each fixture below once relied
    on excluding an ill-typed arm of real code. It now writes that arm as
    [assert false]; its original program must be rejected. *)

(* For each fixture: the guards whose arm was real code, with that code,
   and the reason the original program is rejected. *)
let real_code_originals = [
  "circular_result_keys", ["1 <= r && r <= size", "True"], Type_mismatch;
  "erased_interval", ["0 <= r && r <= 0", "True"; "(-2) <= q && q <= (-2)", "True"], Type_mismatch;
  "fixed_result_input", ["1 <= r", "True"], Type_mismatch;
  "four_state_interval", ["2 <= r && r <= 4", "True"; "10 <= r && r <= 12", "True"], Type_mismatch;
  "fractional_guard_result", ["1 <= r && r <= flag", "True"], Type_mismatch;
  "guard_contract", ["m when 1 <= m", {|
      let unused = efunction x -> x in
      let ok = (let (x,y) = f (Third Box) (S Z) in same x Box) in
      let (x,y) = f (First Box) (S Z) in same x Box|}], Type_mismatch;
  "guarded_interval_bands", ["1 <= r && r <= 2", "True"], Type_mismatch;
  "interior_interval", ["(-1) <= r && r <= 0", "True"; "4 <= r && r <= 5", "True"], Type_mismatch;
  "interior_result_key", ["1 <= r && r <= flag", "True"], Type_mismatch;
  "joint_native_guard", ["1 <= r && r <= hi", "True"], Type_mismatch;
  "lattice_guard", ["1 <= r && r <= hi", "True"], Type_mismatch;
  "limit_result_keys", ["lo <= r", "True"], Type_mismatch;
  "local_guard_pair", ["1 <= relay n (S Z)", {|
      let ok = (let (x,y) = f (Third Box) (S Z) in same x Box) in
      let (x,y) = f (First Box) (S Z) in same x Box|}], Quantifier_violation Defs.Type_sort;
  "local_packed_guards", ["r when 1 <= r", {|
      let ok = (let (x,y) = f (Third Box) (S Z) in same x Box) in
      let (x,y) = f (First Box) (S Z) in same x Box|}], Type_mismatch;
  "missing_result_key", ["1 <= r && r <= size", "True"], Type_mismatch;
  "moving_interval_guard", ["origin <= r && r <= origin", "True"], Type_mismatch;
  "moving_native_menu", ["1 <= r", "True"], Type_mismatch;
  "narrowed_guard_key", ["1 <= r && r <= flag", "True"], Type_mismatch;
  "narrowed_result_band", ["1 <= r && r <= size", "True"; "r <= (-1)", "True"], Type_mismatch;
  "observed_coordinate", ["r when r <= 0", "2"], Unreachable_arm;
  "opposite_result_bands", ["1 <= r && r <= width", "True"], Type_mismatch;
  "private_result_key", ["1 <= r && r <= flag", "True"], Type_mismatch;
  "public_interval_bound", ["2 <= r && r <= 4", "True"], Type_mismatch;
  "punctured_two_keys", ["1 <= r && r <= size", "True"], Type_mismatch;
  "reflected_result_key", ["1 <= r && r <= size", "True"], Type_mismatch;
  "result_dependent_key", ["1 <= r && r <= size", "True"], Type_mismatch;
  "scaled_coordinate", ["r when r <= 0", "5"], Unreachable_arm;
  "scaled_result_key", ["1 <= r && r <= flag", "True"], Type_mismatch;
  "separated_result_keys", ["1 <= r && r <= size", "True"; "r <= (-1)", "True"], Type_mismatch;
  "staged_result_keys", ["1 <= r && r <= size", "True"], Type_mismatch;
  "state_coordinate", ["r when r <= 0", "2"], Unreachable_arm;
  "state_dependent_interval", ["2 <= r && r <= 4", "True"], Type_mismatch;
  "switched_result_band", ["1 <= r && r <= flag", "True"], Type_mismatch;
  "tied_result_keys", ["1 <= r && r <= flag", "True"], Type_mismatch;
  "translated_coordinate", ["r when r <= 1", "3"], Unreachable_arm;
  "two_input_interval", ["2 <= r && r <= 4", "True"], Type_mismatch;
  "unavailable_interval_key", ["0 <= r && r <= 0", "True"; "(-2) <= q && q <= (-2)", "True"], Type_mismatch;
  "unreachable_payload", ["tick n <= n && 1 <= n", " let unused = efunction x -> x in let ok = (let (x,y) = f (Third Box) (S Z) in same x Box) in let (x,y) = f (First Box) (S Z) in same x Box"], Type_mismatch;
  "unused_result_key", ["1 <= r && r <= size", "True"; "r <= (-1)", "True"], Type_mismatch;
  "variable_width_interval", ["0 <= r && r <= 0", "True"], Type_mismatch;
]

(** The scheme inference gives [name], compared by its tokens. *)
let assert_scheme ?(check=false) expected name source =
  let sigs, annot = infer_source source in
  let actual = Format.asprintf "%a" Terms.pr_typscheme (List.assoc name sigs) in
  assert_bool (Printf.sprintf "expected %s, got %s" expected actual)
    (signature_tokens expected = signature_tokens actual);
  if check then InvarGenT.check_annotated annot

(** Asserts that [source] is refused under [Contract.refuse] at [expected_name]
    with a [Contract.Strengthened] verdict whose missing atoms contain
    [expected_atom], and checks the resulting diagnostic and location (#468). *)
let assert_rigid_refuses ?line ?check ~expected_atom ~expected_name source =
  let failing = ref None in
  let check_and_refuse vs =
    (if !failing = None then
       match List.find_opt (fun (v : Contract.verdict) ->
           not v.flexible && v.outcome <> Contract.Satisfied) vs with
       | Some v -> failing := Some v
       | None -> ());
    Contract.refuse vs in
  match infer_source ?check ~on_written_schemes:check_and_refuse source with
  | _ -> assert_failure ("expected rigid-scheme refusal for " ^ expected_name)
  | exception Defs.Report_toplevel (msg, loc_opt) ->
    (match !failing with
     | None ->
       assert_failure ("expected a non-satisfied rigid verdict before refusal:\n" ^ msg)
     | Some v ->
       assert_equal ~msg:"failing rigid definition name" ~printer:Fun.id
         expected_name v.Contract.name;
       (match v.Contract.outcome with
        | Contract.Strengthened (ws, atoms) ->
          let missing = Contract.format_strengthened ws atoms in
          assert_bool
            (Printf.sprintf "expected missing atom %S in %S (refusal:\n%s)"
               expected_atom missing msg)
            (contains missing expected_atom)
        | Contract.Undetermined reason ->
          assert_failure
            (Printf.sprintf "expected Strengthened verdict for %s, got Undetermined: %s"
               expected_name reason)
        | Contract.Satisfied ->
          assert_failure ("unexpected Satisfied verdict for " ^ expected_name)));
    assert_bool ("missing definition name " ^ expected_name ^ " in:\n" ^ msg)
      (contains msg ("The written type of " ^ expected_name ^ " is a contract"));
    assert_bool ("missing atom " ^ expected_atom ^ " in:\n" ^ msg)
      (contains msg expected_atom);
    assert_bool ("missing search-answer caveat in:\n" ^ msg)
      (contains msg "The search chose this answer; it does not prove that the written type fails.");
    (match line, loc_opt with
     | Some expected_line, Some loc ->
       assert_equal ~msg:("error line for " ^ expected_name)
         ~printer:string_of_int expected_line loc.Defs.beg_pos.Lexing.pos_lnum
     | Some _, None ->
       assert_failure ("expected location for " ^ expected_name)
     | None, Some _ -> ()
     | None, None ->
       assert_failure ("expected location for " ^ expected_name))

let pick_seed = "datatype Seed\ndatacons Pick : ∀i[i≤0]. Integer i ⟶ Seed\n"

(** The original program of a fixture in [real_code_originals]. *)
let real_code_original name =
  let _, arms, _ = List.find (fun (n, _, _) -> n = name) real_code_originals in
  List.fold_left (fun source (guard, body) ->
      replace_all source ~sub:(guard ^ " -> assert false") ~by:(guard ^ " -> " ^ body))
    (input_file (example_path name ^ ".gadt")) arms

(* The JCA notes in jca/agent-collab keep their own copies of the programs
   they review. A copy that shares its name with a fixture in examples/
   should match it byte for byte, except for these four, which the notes
   reviewed before examples/ moved on (#21, #468). *)
let jca_copies_that_differ =
  ["guarded_interval_bands"; "interior_interval"; "packed_payload"; "symbolic_floor_hint"]

let read_file path =
  In_channel.with_open_bin path In_channel.input_all

let jca_copy_differences () =
  let jca =
    if Sys.file_exists "./jca/agent-collab" then "./jca/agent-collab"
    else "../jca/agent-collab" in
  Sys.readdir jca |> Array.to_list |> List.sort compare
  |> List.filter_map (fun file ->
    if not (Filename.check_suffix file ".gadt") then None
    else
      let name = Filename.chop_suffix file ".gadt" in
      let fixture = example_path name ^ ".gadt" in
      if not (Sys.file_exists fixture) then None
      else
        let copy = read_file (Filename.concat jca file) in
        if read_file fixture = copy then None
        (* A note that reviewed the original program of a converted fixture. *)
        else if List.exists (fun (n, _, _) -> n = name) real_code_originals
             && real_code_original name = copy then None
        else Some name)


(** {2 Min/max requirements on hidden indices (#7)}

    A callee's min/max requirement can relate a parameter of the definition
    to an index that only the callee's instance chooses. The definition is
    sound only if, at every parameter value its precondition admits, some
    value of that index meets the requirement. *)

let need_min =
  "external let need : ∀i,k[min(k, i) ≤ 0 ∧ 1 ≤ k]. Integer i → Bool = \"fun i -> assert (i <= 0); true\"\n"

let bounded_witness extremum domain =
  "external let need : ∀x,y[x ≤ y ∧ y ≤ x + 1/2 ∧ " ^ extremum ^ "]. " ^
  "Num x → Bool = \"fun _ -> true\"\n" ^
  "let f : ∀x[" ^ domain ^ "]. Num x → Bool = fun s -> need s"

let phantom_use ~mk ~use =
  "datatype Phantom : int\n" ^
  "external let mk : ∀k [" ^ mk ^ "]. Integer 0 → Phantom k = \"fun _ -> Obj.magic 0\"\n" ^
  "external let use : ∀i, k [" ^ use ^ "]. Integer i → Phantom k → Bool = \"fun a _ -> true\"\n"

let hidden_wrap = "datatype Hidden\ndatacons Wrap : ∀n. Integer n ⟶ Hidden\n"

let bounded_wrap guard =
  "datatype Bounded\ndatacons BWrap : ∀n[" ^ guard ^ "]. Integer n ⟶ Bounded\n"

let phantom_max5 = phantom_use ~mk:"k ≤ 5" ~use:"i ≤ max (k, 3)"

let choice_decls b1 b2 =
  "datatype Choice\n" ^
  "datacons A : ∀n[" ^ b1 ^ "]. Integer n ⟶ Choice\n" ^
  "datacons B : ∀n[" ^ b2 ^ "]. Integer n ⟶ Choice\n"

let two_sibling_box bound =
  "datatype Box : int * type\n" ^
  "datacons BWrap : ∀m, n[n ≤ m]. Box (m, Integer n)\n" ^
  "datacons BOther : ∀m, n. Box (m, Integer n)\n" ^
  "datatype Flag : type\ndatacons Left : Flag Int\ndatacons Right : Flag Bool\n" ^
  "external let id_int : ∀j. Integer j → Bool = \"fun _ -> true\"\n" ^
  phantom_max5 ^
  "let f : ∀m, a, c[" ^ bound ^ "]. Box (m, a) → a → Flag c → Bool = fun b y fl -> match b with\n" ^
  "  | BWrap -> let t = mk 0 in (match fl with Left -> use y t | Right -> use y t)\n" ^
  "  | BOther -> id_int y"

let nat = "datatype Nat\ndatacons Z : Nat\ndatacons S : Nat ⟶ Nat\n"

let written_result ~domain ~post ~result =
  nat ^ "let run : ∀k[" ^ domain ^ "]. Nat → ∃l,m[" ^ post ^ "]. Integer l =\n" ^
  "  efunction\n  | Z -> " ^ result ^ "\n  | S d -> " ^ result ^ "\n"

let with_iterations n k =
  let old = !SearchConfig.iterations_timeout in
  SearchConfig.iterations_timeout := n;
  Fun.protect ~finally:(fun () -> SearchConfig.iterations_timeout := old) k

let with_nodeadcode flag k =
  let saved_nodeadcode = !Defs.nodeadcode
  and saved_deadcode = !Defs.deadcode_flag in
  Defs.nodeadcode := flag;
  Fun.protect ~finally:(fun () ->
      Defs.nodeadcode := saved_nodeadcode;
      Defs.deadcode_flag := saved_deadcode) k

(* Read only `(default N)` and `(default N, ...)` in the CLI option table,
   where N is a decimal integer and the option sets an integer ref.
   A `(default ` marker on such an option must have one of these forms.
   Other spellings, option targets, and documentation are outside this test. *)
let cli_help_defaults =
  (* The test runner can override the checker's timeout after module loading. *)
  let options, _ = InvarGenT.cli_options () in
  let defaults = List.filter_map (fun ((name, _, help), target) ->
      Option.map (fun target -> name, help, !target) target) options in
  "CLI help matches initial integer defaults" >:: (fun () ->
      let marker = "(default " in
      let marker_length = String.length marker in
      List.iter (fun (name, help, initial) ->
          let rec check_from pos =
            match String.index_from_opt help pos '(' with
            | None -> ()
            | Some start ->
              let first = start + marker_length in
              if first <= String.length help &&
                 String.sub help start marker_length = marker then (
                let malformed () =
                  assert_failure (name ^ ": expected a decimal integer default in " ^ help) in
                let close = match String.index_from_opt help first ')' with
                  | Some close -> close
                  | None -> malformed () in
                let last = match String.index_from_opt help first ',' with
                  | Some comma when comma < close -> comma
                  | _ -> close in
                let token = String.sub help first (last - first) in
                match int_of_string_opt token with
                | Some documented when string_of_int documented = token ->
                  assert_equal ~msg:(name ^ ": help default differs from the initial value")
                    ~printer:string_of_int initial documented
                | _ -> malformed ());
              check_from (start + 1) in
          check_from 0) defaults)


(** {2 Typed holes (#432)} *)

(** Runs the CLI on [source] in a fresh directory with standard output and
    standard error apart. Returns the status, both streams with the file's
    path shown as [<src>], and the outputs that exist beside it afterwards. *)
let run_hole_cli ?(args = []) source =
  let outputs = [".gadti"; ".ml"; ".ml.failed"; ".cmi"; ".cmo"] in
  with_export_dir ~prefix:"invargent_hole_" (fun dir ->
      let base = Filename.concat dir "hole" in
      let src_file = base ^ ".gadt" in
      write_text_file src_file source;
      let status, out, err = run_cli ~streams:Split (args @ [src_file]) in
      let produced = List.filter (fun ext -> Sys.file_exists (base ^ ext)) outputs in
      let clean s =
        TestFixtures.substitute_all ~sub:("\"" ^ src_file ^ "\"") ~by:"\"<src>\"" s in
      status, clean out, clean err, produced)

let incomplete_note n =
  Printf.sprintf "InvarGenT: %d typed hole%s; the program is incomplete, so it was not \
                  checked and no file was written.\n" n (if n = 1 then "" else "s")

(** The report is the whole output: no file is written, and the run exits
    with status 1. *)
let assert_hole_report ?(args = []) source expected =
  let status, out, err, produced = run_hole_cli ~args source in
  assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
  assert_equal ~printer:(String.concat ", ") [] produced;
  assert_equal ~printer:Fun.id "" err;
  assert_equal ~printer:Fun.id expected out

let assert_guard_cli ?args ?(msg = "") ?(stderr = "") source =
  let status, out, err, produced = run_hole_cli ?args source in
  assert_equal ~msg ~printer:pr_process_status (Unix.WEXITED 1) status;
  assert_equal ~msg ~printer:Fun.id stderr err;
  out, produced

let apply_guard source =
  Terms.reset_state ();
  Infer.reset_state ();
  let reports = ref [] in
  ignore (infer_program ~check:false
            ~on_holes:(fun rs -> reports := rs @ !reports)
            (InvarGenT.parse (Lexing.from_string source)));
  let r = match List.filter (fun r -> r.Holes.guard <> None) !reports with
    | [r] -> r
    | rs -> assert_failure (Printf.sprintf "expected 1 guard report, got %d" (List.length rs)) in
  match Holes.guard_replacement ~source r with
  | None -> assert_failure "expected a single-comparison guard replacement"
  | Some rep ->
    let beg = rep.Holes.rep_start.Lexing.pos_cnum
    and end_ = rep.Holes.rep_end.Lexing.pos_cnum in
    String.sub source 0 beg ^ rep.Holes.rep_text ^
    String.sub source end_ (String.length source - end_)

let hole_bad = {hole|let bad : ∀m, n, k [k=max (m, n)]. Integer m → Integer n → Integer k =
  fun a b -> ?
|hole}
let hole_guarded = {hole|let bad : ∀m, n, k [k=max (m, n)]. Integer m → Integer n → Integer k =
  fun a b -> if b <= a then ? else ?
|hole}

let avl_source () = input_file (example_path "avl_tree" ^ ".gadt")
let avl_before name =
  let s = avl_source () in
  let rec find i =
    if String.sub s i (String.length name) = name then i else find (i + 1) in
  String.sub s 0 (find 0)

(* Replaces the first occurrence of [sub], which must occur. *)
let replace_once ~sub ~by s =
  let n = String.length sub in
  let rec find i =
    if i > String.length s - n then
      assert_failure ("the fixture no longer holds: " ^ sub)
    else if String.sub s i n = sub then i else find (i + 1) in
  let i = find 0 in
  String.sub s 0 i ^ by ^ String.sub s (i + n) (String.length s - i - n)

let hole_avl_create () =
  avl_before "let create" ^ {hole|let create :
   ∀k, n, a[k ≤ n + 2 ∧ 0 ≤ k ∧ n ≤ k + 2 ∧ 0 ≤ n].
   Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1)].Avl (a, i) =
  fun l x r ->
  eif height l <= height r then Node (l, x, r, ?)
  else Node (l, x, r, height l + 1)
|hole}

let hole_avl_rotr () =
  replace_once ~sub:"          create l' lrx r'" ~by:"          ?" (avl_before "let rotl")

let hole_avl_skipped () =
  replace_once ~sub:"    | Empty -> assert false" ~by:"    | Empty -> let y = assert false in ?"
    (avl_before "let rotl")

let skipped_rigid_f =
  "let f : ∀x[x * x = -1]. Num x → Bool = fun _ -> ?\n"

let goals_after_skip source =
  Terms.reset_state ();
  Infer.reset_state ();
  let goals = ref [] in
  match infer_program ~check:false ~on_written_schemes:ignore
          ~on_holes:(fun rs -> goals := !goals @ rs)
          (InvarGenT.parse (Lexing.from_string source)) with
  | _ -> assert_failure "expected the deferred rigid refusal"
  | exception Terms.NoAnswer (Defs.Num_sort, msg, _, _) ->
    assert_equal ~printer:Fun.id "Could not witness satisfiability of numeric precondition" msg;
    List.iter (fun r -> assert_equal ~msg:(Format.asprintf "%a" (Holes.pr_text ?source:None) [r])
                  ~printer:Holes.json_status Holes.Goal r.Holes.status) !goals;
    !goals

let decode_strict_utf8_json s =
  assert_bool "JSON output must be valid UTF-8" (String.is_valid_utf_8 s);
  let len = String.length s in
  let i = ref 0 in
  let skip_ws () =
    while !i < len && match s.[!i] with ' ' | '\n' | '\r' | '\t' -> true | _ -> false do
      incr i
    done in
  let expect c =
    if !i >= len || s.[!i] <> c then
      assert_failure (Printf.sprintf "JSON: expected %C at %d" c !i);
    incr i in
  let expect_lit lit =
    let n = String.length lit in
    if !i + n > len || String.sub s !i n <> lit then
      assert_failure (Printf.sprintf "JSON: expected %s at %d" lit !i);
    i := !i + n in
  let is_digit = function '0'..'9' -> true | _ -> false in
  let parse_string () =
    expect '"';
    let buf = Buffer.create 32 in
    while !i < len && s.[!i] <> '"' do
      let c = s.[!i] in
      if Char.code c < 0x20 then
        assert_failure (Printf.sprintf "JSON: unescaped control byte at %d" !i);
      incr i;
      if c = '\\' then begin
        if !i >= len then assert_failure "JSON: truncated escape";
        match s.[!i] with
        | '"' -> Buffer.add_char buf '"'; incr i
        | '\\' -> Buffer.add_char buf '\\'; incr i
        | '/' -> Buffer.add_char buf '/'; incr i
        | 'b' -> Buffer.add_char buf '\b'; incr i
        | 'f' -> Buffer.add_char buf '\012'; incr i
        | 'n' -> Buffer.add_char buf '\n'; incr i
        | 'r' -> Buffer.add_char buf '\r'; incr i
        | 't' -> Buffer.add_char buf '\t'; incr i
        | 'u' ->
          incr i;
          if !i + 4 > len then assert_failure "JSON: truncated \\u escape";
          let hex = String.sub s !i 4 in
          String.iter (function
              | '0'..'9' | 'a'..'f' | 'A'..'F' -> ()
              | _ -> assert_failure "JSON: bad \\u hex digit") hex;
          i := !i + 4;
          Buffer.add_utf_8_uchar buf (Uchar.of_int (int_of_string ("0x" ^ hex)))
        | _ -> assert_failure "JSON: bad escape"
      end else Buffer.add_char buf c
    done;
    expect '"';
    Buffer.contents buf in
  let parse_number () =
    let start = !i in
    if !i < len && s.[!i] = '-' then incr i;
    if !i >= len then assert_failure "JSON: bare '-'";
    (match s.[!i] with
     | '0' -> incr i
     | '1'..'9' ->
       incr i;
       while !i < len && is_digit s.[!i] do incr i done
     | _ -> assert_failure (Printf.sprintf "JSON: bad number at %d" !i));
    if !i < len && s.[!i] = '.' then begin
      incr i;
      if !i >= len || not (is_digit s.[!i]) then
        assert_failure (Printf.sprintf "JSON: missing fraction digits at %d" !i);
      while !i < len && is_digit s.[!i] do incr i done
    end;
    if !i < len && (s.[!i] = 'e' || s.[!i] = 'E') then begin
      incr i;
      if !i < len && (s.[!i] = '+' || s.[!i] = '-') then incr i;
      if !i >= len || not (is_digit s.[!i]) then
        assert_failure (Printf.sprintf "JSON: missing exponent digits at %d" !i);
      while !i < len && is_digit s.[!i] do incr i done
    end;
    `Num (String.sub s start (!i - start)) in
  let rec parse_value () =
    skip_ws ();
    if !i >= len then assert_failure "JSON: unexpected EOF";
    match s.[!i] with
    | '"' -> `Str (parse_string ())
    | '{' ->
      incr i; skip_ws ();
      if !i < len && s.[!i] = '}' then (incr i; `Obj [])
      else begin
        let fields = ref [] in
        let more = ref true in
        while !more do
          skip_ws ();
          let k = parse_string () in
          skip_ws (); expect ':';
          let v = parse_value () in
          fields := (k, v) :: !fields;
          skip_ws ();
          if !i < len && s.[!i] = ',' then incr i else more := false
        done;
        expect '}';
        `Obj (List.rev !fields)
      end
    | '[' ->
      incr i; skip_ws ();
      if !i < len && s.[!i] = ']' then (incr i; `Arr [])
      else begin
        let items = ref [] in
        let more = ref true in
        while !more do
          items := parse_value () :: !items;
          skip_ws ();
          if !i < len && s.[!i] = ',' then incr i else more := false
        done;
        expect ']';
        `Arr (List.rev !items)
      end
    | 't' -> expect_lit "true"; `Bool true
    | 'f' -> expect_lit "false"; `Bool false
    | 'n' -> expect_lit "null"; `Null
    | '-' | '0'..'9' -> parse_number ()
    | c -> assert_failure (Printf.sprintf "JSON: unexpected %C at %d" c !i) in
  let v = parse_value () in
  skip_ws ();
  assert_equal ~printer:string_of_int len !i;
  v

let jfield k = function
  | `Obj fs ->
    (match List.assoc_opt k fs with
     | Some v -> v
     | None -> assert_failure ("JSON: missing field " ^ k))
  | _ -> assert_failure ("JSON: expected object for field " ^ k)

let assert_withheld_json ~expected_patterns ~reason_substr src =
  let status, out, err, produced = run_hole_cli ~args:["-holes_json"] src in
  assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
  assert_equal ~printer:(String.concat ", ") [] produced;
  assert_equal ~printer:Fun.id (incomplete_note 1) err;
  let doc = decode_strict_utf8_json out in
  let split = match jfield "holes" doc with
    | `Arr [h] -> jfield "split" h
    | _ -> assert_failure "expected one hole in JSON" in
  assert_equal ~msg:"replacement must be null" `Null (jfield "replacement" split);
  (match jfield "reason" split with
   | `Str msg ->
     assert_bool (Printf.sprintf "expected %S in reason %S" reason_substr msg)
       (contains msg reason_substr)
   | _ -> assert_failure "expected string reason");
  match jfield "arms" split with
  | `Arr arms ->
    let pats = List.map (fun a ->
        assert_equal ~msg:"open arm" (`Bool false) (jfield "assert_false" a);
        match jfield "pattern" a with
        | `Str p -> p
        | _ -> assert_failure "expected string pattern") arms in
    assert_equal ~printer:(String.concat ", ") expected_patterns pats
  | _ -> assert_failure "expected arms array"

let assert_withheld_guard ~label ~guard_sub ~carrier_sub
    ?(else_sub = "else branch: checks under negation") ~reason_sub src =
  let out, produced = assert_guard_cli ~msg:label src in
  assert_equal ~msg:label ~printer:(String.concat ", ") [] produced;
  assert_bool (label ^ " missing guard:\n" ^ out) (contains out guard_sub);
  assert_bool (label ^ " missing carriers:\n" ^ out) (contains out carrier_sub);
  assert_bool (label ^ " missing else:\n" ^ out) (contains out else_sub);
  assert_bool (label ^ " missing reason:\n" ^ out) (contains out reason_sub);
  assert_bool (label ^ " unexpected suggest:\n" ^ out) (not (contains out "suggest:"));
  let json_out, _ =
    assert_guard_cli ~msg:(label ^ " json") ~stderr:(incomplete_note 1)
      ~args:["-holes_json"] src in
  let doc = decode_strict_utf8_json json_out in
  let hole = match jfield "holes" doc with
    | `Arr [h] -> h
    | _ -> assert_failure (label ^ ": expected one hole in JSON") in
  assert_equal ~msg:(label ^ ": null replacement") `Null
    (jfield "replacement" (jfield "guard" hole))

let joffset pos = match jfield "offset" pos with
  | `Num n -> int_of_string n
  | _ -> assert_failure "expected numeric offset"

let decode_and_splice_split_cli src =
  let status, out, err, produced = run_hole_cli ~args:["-holes_json"] src in
  assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
  assert_equal ~printer:(String.concat ", ") [] produced;
  assert_equal ~printer:Fun.id (incomplete_note 1) err;
  let doc = decode_strict_utf8_json out in
  let h = match jfield "holes" doc with
    | `Arr [h] -> h
    | _ -> assert_failure "expected one hole in JSON" in
  let split = jfield "split" h in
  assert_equal ~msg:"reason must be null" `Null (jfield "reason" split);
  let arms = match jfield "arms" split with
    | `Arr arms ->
      List.map (fun a ->
          let pat = match jfield "pattern" a with
            | `Str p -> p
            | _ -> assert_failure "expected string pattern" in
          let af = match jfield "assert_false" a with
            | `Bool b -> b
            | _ -> assert_failure "expected boolean assert_false" in
          pat, af) arms
    | _ -> assert_failure "expected arms array" in
  let rep = jfield "replacement" split in
  let beg = joffset (jfield "start" rep) in
  let end_ = joffset (jfield "end" rep) in
  let rep_text = match jfield "text" rep with
    | `Str s -> s
    | _ -> assert_failure "expected string replacement text" in
  let spliced =
    String.sub src 0 beg ^ rep_text ^
    String.sub src end_ (String.length src - end_) in
  h, split, arms, (beg, end_, rep_text), spliced

let assert_available_split_cli ~expected_patterns ~fills src =
  let _, _, arms, _, spliced = decode_and_splice_split_cli src in
  let pats = List.map (fun (pat, af) ->
      assert_equal ~msg:"open arm" false af;
      pat) arms in
  assert_equal ~printer:(String.concat ", ") expected_patterns pats;
  let filled =
    List.fold_left (fun acc (sub, by) -> replace_once ~sub ~by acc) spliced fills in
  ignore (infer_source ~check:true filled)

let run_hole_obs_stats src =
  Terms.reset_state ();
  Infer.reset_state ();
  let program = Infer.normalize_program
      (InvarGenT.parse (Lexing.from_string src)) in
  let reports = ref [] and stats = ref HoleObs.empty_obs_stats in
  ignore (Infer.infer_prog ~check:false
            ~on_holes:(fun rs -> reports := rs @ !reports)
            ~on_hole_obs:(fun s -> stats := HoleObs.add_obs_stats !stats s)
            (selected_solve []) program);
  List.sort Holes.compare_reports !reports, !stats

let run_hole_obs_test src =
  let reports, stats = run_hole_obs_stats src in
  reports, stats.HoleObs.obs_visits

(* Snapshot all printed split fields before a subsequent run resets [Terms.sigma]. *)
let snapshot_split_report label src =
  let show_ty = Holes.one_line Terms.pr_ty in
  let show_sch = Holes.one_line Terms.pr_typscheme in
  let show_atoms = Holes.atoms_str in
  let snapshot_body r =
    let locals =
      List.filter_map (fun b ->
          if b.Holes.local then Some (b.Holes.name, show_sch b.Holes.scheme)
          else None) r.Holes.bindings in
    r.Holes.status, r.Holes.any_type, Option.map show_ty r.Holes.goal,
    show_atoms r.Holes.given, show_atoms r.Holes.requires, locals in
  match fst (run_hole_obs_test src) with
  | [r] ->
    let outer = snapshot_body r in
    let split = match r.Holes.split with
      | None -> assert_failure (label ^ ": expected split in report")
      | Some s ->
        let arms = List.map (fun (pat, arm) ->
            Holes.one_line Terms.pr_pat pat,
            match arm with
            | Holes.Impossible -> None
            | Holes.Open arm_r -> Some (snapshot_body arm_r)) s.Holes.arms in
        show_ty s.Holes.scrutinee, s.Holes.reason, arms in
    outer, split
  | _ -> assert_failure (label ^ ": expected 1 report")

let assert_split_parity ?(check_given = true) ?drop_binder ~label ~actual_src ~ref_src () =
  let a_outer, (a_scrut, a_reason, a_arms) = snapshot_split_report (label ^ " actual") actual_src in
  let r_outer, (r_scrut, r_reason, r_arms) = snapshot_split_report (label ^ " ref") ref_src in
  let assert_body ~cmp_given ctx
      (a_st, a_any, a_goal, a_given, a_req, a_locals)
      (r_st, r_any, r_goal, r_given, r_req, r_locals) =
    assert_equal ~msg:(ctx ^ " status") a_st r_st;
    assert_equal ~msg:(ctx ^ " any_type") ~printer:string_of_bool a_any r_any;
    assert_equal ~msg:(ctx ^ " goal") ~printer:(Option.value ~default:"None") a_goal r_goal;
    if cmp_given then
      assert_equal ~msg:(ctx ^ " given") ~printer:(String.concat " ∧ ") a_given r_given;
    assert_equal ~msg:(ctx ^ " requires") ~printer:(String.concat " ∧ ") a_req r_req;
    let r_locals = match drop_binder with
      | None -> r_locals
      | Some binder ->
        assert_bool (ctx ^ ": reference form should bind " ^ binder)
          (List.mem_assoc binder r_locals);
        assert_bool (ctx ^ ": actual form should not bind " ^ binder)
          (not (List.mem_assoc binder a_locals));
        List.filter (fun (n, _) -> n <> binder) r_locals in
    assert_equal ~msg:(ctx ^ " locals")
      ~printer:(fun xs -> String.concat ", " (List.map (fun (n, t) -> n ^ ":" ^ t) xs))
      a_locals r_locals in
  assert_body ~cmp_given:true (label ^ " outer") a_outer r_outer;
  assert_equal ~msg:(label ^ " scrutinee") ~printer:Fun.id a_scrut r_scrut;
  assert_equal ~msg:(label ^ " reason") a_reason r_reason;
  assert_equal ~msg:(label ^ " arm count") ~printer:string_of_int
    (List.length a_arms) (List.length r_arms);
  List.iter2 (fun (ap_s, aa) (rp_s, ra) ->
      assert_equal ~msg:(label ^ " pattern") ~printer:Fun.id ap_s rp_s;
      match aa, ra with
      | None, None -> ()
      | Some ar, Some rr ->
        assert_body ~cmp_given:check_given (label ^ " arm " ^ ap_s) ar rr
      | _ -> assert_failure (label ^ " arm " ^ ap_s ^ ": mismatch on Impossible vs Open"))
    a_arms r_arms

let assert_split_refusals ~expected_arm ~label split_src =
  let q_col =
    let idx = String.index split_src '?' in
    idx - (try String.rindex_from split_src idx '\n' + 1 with Not_found -> 0) in
  List.iter (fun args ->
      let status, out, _, produced = run_hole_cli ~args split_src in
      let tag = label ^ " " ^ String.concat " " args in
      assert_equal ~msg:tag ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_equal ~msg:tag ~printer:(String.concat ", ") [] produced;
      assert_bool (tag ^ ": split report")
        (contains out "split on Bool:" && contains out expected_arm))
    [[]; ["-no_check"]; ["-overwrite_ml"]];
  let sentinel = Filename.temp_file "invargent_split_sentinel_" ".ml" in
  let horn_out = Filename.temp_file "invargent_split_horn_" ".smt2" in
  remove_if_exists horn_out;
  Fun.protect ~finally:(fun () -> remove_if_exists sentinel; remove_if_exists horn_out) (fun () ->
      write_text_file sentinel "let sentinel = ()\n";
      let status, _, _, _ =
        run_hole_cli ~args:["-overwrite_ml"; "-ml_file"; sentinel; "-horn"; horn_out] split_src in
      assert_equal ~msg:label ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_equal ~msg:label ~printer:Fun.id "let sentinel = ()\n" (input_file sentinel);
      assert_bool (label ^ ": horn file must not be written") (not (Sys.file_exists horn_out)));
  Terms.reset_state ();
  Infer.reset_state ();
  let parsed = InvarGenT.parse (Lexing.from_string split_src) in
  (match infer_program ~check:false parsed with
   | _ -> assert_failure (label ^ ": inference accepted split without on_holes")
   | exception Defs.Report_toplevel (msg, Some loc) ->
     assert_bool msg (contains msg "typed hole");
     assert_equal ~msg:(label ^ " infer loc") ~printer:string_of_int q_col
       (loc.Defs.beg_pos.pos_cnum - loc.Defs.beg_pos.pos_bol));
  Terms.reset_state ();
  Infer.reset_state ();
  let _, annot = infer_program ~check:false ~on_holes:ignore
      (InvarGenT.parse (Lexing.from_string split_src)) in
  match Format.asprintf "%a" (OCaml.pr_ml ~funtys:false ~lettys:false) annot with
  | _ -> assert_failure (label ^ ": OCaml printer accepted split")
  | exception Defs.Report_toplevel (msg, Some loc) ->
    assert_bool msg (contains msg "typed hole");
    assert_equal ~msg:(label ^ " ocaml loc") ~printer:string_of_int q_col
      (loc.Defs.beg_pos.pos_cnum - loc.Defs.beg_pos.pos_bol)

let assert_hole_unavail label substr r =
  match r.Holes.status with
  | Holes.Unavailable msg ->
    assert_bool (label ^ ": " ^ msg) (contains msg substr)
  | _ ->
    assert_failure
      (Printf.sprintf "%s: expected Unavailable (%s), got:\n%s"
         label substr (Format.asprintf "%a" (Holes.pr_report ?source:None) r))

let rec series_deltas = function
  | a :: (b :: _ as rest) -> (b - a) :: series_deltas rest
  | _ -> []

let assert_linear_series label metric max_step_delta counts =
  let ds = series_deltas counts in
  List.iter (fun delta ->
      assert_bool
        (Printf.sprintf "%s: non-linear %s increment %d (counts=%s)"
           label metric delta (String.concat "," (List.map string_of_int counts)))
        (delta > 0 && delta <= max_step_delta))
    ds;
  let first_d = List.hd ds and last_d = List.hd (List.rev ds) in
  assert_bool
    (Printf.sprintf "%s: growing %s increments first=%d last=%d (counts=%s)"
       label metric first_d last_d (String.concat "," (List.map string_of_int counts)))
    (last_d <= first_d + 20)

let assert_linear_obs_depths ?(expect_one = true) ~check_reports label max_step_delta mk_src =
  let depths = [4; 8; 12; 16; 20] in
  let counts = List.map (fun d ->
      let reports, visits = run_hole_obs_test (mk_src d) in
      if expect_one then
        assert_equal ~msg:label ~printer:string_of_int 1 (List.length reports);
      check_reports d reports;
      assert_bool (Printf.sprintf "%s: positive visits at depth %d" label d) (visits > 0);
      visits) depths in
  assert_linear_series label "visit" max_step_delta counts

let rebind_tuples fresh depth inner =
  let rec loop n acc =
    if n <= 0 then acc
    else loop (n - 1) ("(x, let x = fresh 0 in " ^ acc ^ ")") in
  Printf.sprintf
    "external let positive : ∀n[0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n\
     let g = fun u -> %s in let x = 0 in %s\n"
    fresh (loop depth inner)

let check_rebind_goal label d r =
  let msg = Printf.sprintf "%s (depth %d)" label d in
  assert_equal ~msg Holes.Goal r.Holes.status;
  assert_equal ~msg ~printer:Fun.id "Integer n" (Holes.goal_str r);
  assert_equal ~msg ~printer:(String.concat "; ") ["0 ≤ n"] (Holes.atoms_str r.Holes.requires)

let check_rec_branch label body =
  let src = Printf.sprintf
      "external let nonneg : ∀n[0 ≤ n]. Integer n → Integer n = \"fun x -> x\"\n\
       external let needs_bool : ∀n[0 ≤ n]. Bool → Integer n → Bool = \"fun _ _ -> true\"\n\
       let g = fun u -> let rec pos : ∀n[0 ≤ n]. Integer n → Bool =\n\
       fun x -> match True with True -> True | False -> False in %s\n" body in
  let rs, _ = run_hole_obs_test src in
  assert_equal ~msg:label ~printer:string_of_int 1 (List.length rs);
  assert_hole_unavail label "unresolved branch" (List.hd rs)

let hole_report_tests = [
  "#432: a hole in the body of a written scheme" >:: (fun () ->
      let expected = {hole|File "<src>", line 2, characters 13-14:
Hole in bad : ∀k, m, n[k=max (m, n)]. Integer m → Integer n → Integer k
  goal: Integer k
  given: k=max (m, n)
  a : Integer m
  b : Integer n
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole} in
      assert_hole_report hole_bad expected);
  "#596: a lattice hole uses the published index in local bindings" >:: (fun () ->
      assert_hole_report {hole|lattice A, B
datatype Cap : lattice
let rec outer : ∀e, f[e = f ∧ _]. Cap e → Cap f = fun x ->
  let rec inner : ∀g[g ≤ e]. Cap g → Cap g = fun y -> y in ?
|hole} {hole|File "<src>", line 4, characters 65-66:
Hole in outer : ∀e. Cap e → Cap e
  goal: Cap e
  x : Cap e
  inner : ∀f[f ≤ e]. Cap f → Cap f
  in scope:
    outer : ∀e. Cap e → Cap e
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#432: a hole nothing constrains has any type" >:: (fun () ->
      assert_hole_report {hole|let bad = fun a b -> ?
|hole} {hole|File "<src>", line 1, characters 21-22:
Hole in bad : ∀a, b, c. a → b → c
  goal: any type
  a : a
  b : b
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#432: each arm of a numeric if sees its own comparison" >:: (fun () ->
      let expected = {hole|File "<src>", line 2, characters 28-29:
Hole in bad : ∀k, m, n[k=max (m, n)]. Integer m → Integer n → Integer k
  goal: Integer k
  given: k=max (m, n) ∧ n ≤ m
  a : Integer m
  b : Integer n
File "<src>", line 2, characters 35-36:
Hole in bad : ∀k, m, n[k=max (m, n)]. Integer m → Integer n → Integer k
  goal: Integer k
  given: k=max (m, n) ∧ m + 1 ≤ n
  a : Integer m
  b : Integer n
InvarGenT: 2 typed holes; the program is incomplete, so it was not checked and no file was written.
|hole} in
      assert_hole_report hole_guarded expected);
  "#432: a constructor argument requires the constructor's relation" >:: (fun () ->
      let expected = {hole|File "<src>", line 26, characters 47-48:
Hole in create : ∀k, n, a[k ≤ n + 2 ∧ 0 ≤ k ∧ n ≤ k + 2 ∧ 0 ≤ n]. Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1)].Avl (a, i)
  goal: Integer i
  given: k ≤ n + 2 ∧ 0 ≤ k ∧ n ≤ k + 2 ∧ 0 ≤ n ∧ k ≤ n
  requires: i=max (k + 1, n + 1)
  l : Avl (a, k)
  x : a
  r : Avl (a, n)
  in scope:
    height : ∀n, a. Avl (a, n) → Integer n
    compare : ∀a. a → a → LinOrder
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole} in
      assert_hole_report (hole_avl_create ()) expected);
  "#432: an existential goal and the indices of pattern variables" >:: (fun () ->
      assert_hole_report (hole_avl_rotr ()) {hole|File "<src>", line 41, characters 10-11:
Hole in rotr : ∀k, n, a[k ≤ n + 3 ∧ n + 2 ≤ k ∧ 0 ≤ n]. Avl (a, k) → a → Avl (a, n) → ∃n[n ≤ k + 1 ∧ k ≤ n].Avl (a, n)
  goal: ∃n[n ≤ k + 1 ∧ k ≤ n].Avl (a, n)
  given: k=max (i + 1, j + 1) ∧ 0 ≤ i ∧ 0 ≤ j ∧ j ≤ i + 2 ∧ i ≤ j + 2 ∧ i + 1 ≤ j ∧ j=max (m + 1, n1 + 1) ∧ 0 ≤ m ∧ 0 ≤ n1 ∧ n1 ≤ m + 2 ∧ m ≤ n1 + 2 ∧ i1=max (i + 1, m + 1) ∧ i ≤ m + 2 ∧ m ≤ i + 2 ∧ k1=max (n1 + 1, n + 1) ∧ n1 ≤ n + 2 ∧ n ≤ n1 + 2 ∧ 0 ≤ n
  l : Avl (a, k)
  x : a
  r : Avl (a, n)
  lr : Avl (a, j)
  lx : a
  ll : Avl (a, i)
  lrr : Avl (a, n1)
  lrx : a
  lrl : Avl (a, m)
  l' : Avl (a, i1)
  r' : Avl (a, k1)
  in scope:
    singleton : ∀a. a → Avl (a, 1)
    create : ∀k, n, a[k ≤ n + 2 ∧ 0 ≤ k ∧ n ≤ k + 2 ∧ 0 ≤ n]. Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1)].Avl (a, i)
    height : ∀n, a. Avl (a, n) → Integer n
    compare : ∀a. a → a → LinOrder
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#432: a hole after an opened package sees its postcondition" >:: (fun () ->
      assert_hole_report {hole|datatype T : int
datacons A : ∀k[k = 0]. Integer k ⟶ T k
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
external let produce : Integer 0 → ∃k[1 ≤ k]. T k = "fun _ -> B 1"
let f x = let y = produce x in ?
|hole} {hole|File "<src>", line 5, characters 31-32:
Hole in f : ∀a. Integer 0 → a
  goal: any type
  given: 1 ≤ n
  x : Integer 0
  y : T n
  in scope:
    produce : Integer 0 → ∃k[1 ≤ k].T k
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#432: one report per source hole, nearest bindings, a hole as a value" >:: (fun () ->
      let expected = {hole|File "<src>", line 2, characters 16-17:
Hole in operand : ∀m, n. Integer m → Integer n → Integer n
  goal: Integer k
  a : Integer m
  b : Integer n
File "<src>", line 3, characters 32-33:
Hole in shadow : ∀a, b. a → b
  goal: any type
  a : Bool
  in scope:
    operand : ∀m, n. Integer m → Integer n → Integer n
File "<src>", line 4, characters 13-14:
Hole in rf : ∀a. a
  goal: any type
  in scope:
    rf : ∀a. a
    shadow : ∀a, b. a → b
    operand : ∀m, n. Integer m → Integer n → Integer n
InvarGenT: 3 typed holes; the program is incomplete, so it was not checked and no file was written.
|hole} in
      assert_hole_report {hole|let operand : ∀m, n. Integer m → Integer n → Integer n =
  fun a b -> if ? <= a then b else b
let shadow = fun a -> (fun a -> ?) True
let rec rf = ?
|hole} expected);
  "#432: a hole typing skipped is reported as unreached" >:: (fun () ->
      assert_hole_report (hole_avl_skipped ()) {hole|File "<src>", line 30, characters 39-40:
Hole in rotr
  goal: unreached: typing skipped this code
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#588: skipped and committed items keep their own hole statuses" >:: (fun () ->
      let source = skipped_rigid_f ^ "let f = fun y -> ?\n" ^ hole_avl_skipped () in
      let run args =
        let status, out, err, produced = run_hole_cli ~args source in
        assert_equal ~msg:(out ^ err) ~printer:pr_process_status (Unix.WEXITED 2) status;
        assert_equal ~printer:(String.concat ", ") [] produced;
        let diagnostic = if args = [] then out else err in
        assert_bool diagnostic (contains diagnostic "Could not witness satisfiability");
        out in
      let text = run [] in
      assert_bool text (contains text "Hole in f\n  goal: unsolved");
      assert_bool text (contains text "Hole in rotr\n  goal: unreached");
      let doc = decode_strict_utf8_json (run ["-holes_json"]) in
      match jfield "holes" doc with
      | `Arr holes ->
        assert_equal [`Str "f", `Str "unsolved"; `Str "f", `Str "goal";
                      `Str "rotr", `Str "unreached"]
          (List.map (fun h -> jfield "item" h, jfield "status" h) holes)
      | _ -> assert_failure "expected a JSON array of holes");
  "#655: discarded runtime_failure continuation does not taint independent holes" >:: (fun () ->
      let run_skipped source =
        let run args =
          let status, out, err, produced = run_hole_cli ~args source in
          assert_equal ~msg:(out ^ err) ~printer:pr_process_status (Unix.WEXITED 2) status;
          assert_equal ~printer:(String.concat ", ") [] produced;
          let diagnostic = if args = [] then out else err in
          assert_bool diagnostic (contains diagnostic "Could not witness satisfiability");
          out in
        let text = run [] in
        let doc = decode_strict_utf8_json (run ["-holes_json"]) in
        match jfield "holes" doc with
        | `Arr holes -> text, holes
        | _ -> assert_failure "expected a JSON array of holes" in
      let check_independent source =
        let text, holes = run_skipped source in
        assert_bool text (contains text "Hole in f\n  goal: unsolved");
        assert_bool text (contains text "Hole in g : ∀a, b. a → b\n  goal: String");
        assert_bool text (contains text "Hole in g\n  goal: unreached");
        assert_bool text (contains text "Hole in h : ∀a, b. b → a\n  goal: any type");
        assert_equal
          [`Str "f", `Str "unsolved", `Null, `Bool false;
           `Str "g", `Str "goal", `Str "String", `Bool false;
           `Str "g", `Str "unreached", `Null, `Bool false;
           `Str "h", `Str "goal", `Str "a", `Bool true]
          (List.map (fun h ->
               jfield "item" h, jfield "status" h, jfield "goal" h, jfield "any_type" h) holes);
        match jfield "variables" (List.nth holes 3) with
        | `Arr vars ->
          assert_bool "later caller h sees committed g in scope"
            (List.exists (fun v ->
                 jfield "name" v = `Str "g" && jfield "type" v = `Str "∀a, b. a → b") vars)
        | _ -> assert_failure "expected a JSON array of variables" in
      check_independent
        (skipped_rigid_f ^
         "let g = fun x -> let _ = runtime_failure ? in f ?\n\
          let h = fun y -> let _ = g y in ?\n");
      check_independent
        (skipped_rigid_f ^
         "let g = fun x -> let _ = runtime_failure ? in ?\n\
          let h = fun y -> let _ = g y in ?\n");
      (* Real dependency in the failure argument itself keeps g and its caller unsolved. *)
      let arg_text, arg_holes =
        run_skipped
          (skipped_rigid_f ^
           "let g = fun x -> let _ = runtime_failure (f ?) in ?\n\
            let h = fun y -> let _ = g y in ?\n") in
      assert_bool arg_text (contains arg_text "Hole in g\n  goal: unsolved");
      assert_bool arg_text (contains arg_text "Hole in h\n  goal: unsolved");
      assert_equal
        [`Str "f", `Str "unsolved";
         `Str "g", `Str "unsolved";
         `Str "g", `Str "unsolved";
         `Str "h", `Str "unsolved"]
        (List.map (fun h -> jfield "item" h, jfield "status" h) arg_holes));
  "#655: discarded assert false continuation and nested let controls" >:: (fun () ->
      let run_json source =
        let status, out, err, produced = run_hole_cli ~args:["-holes_json"] source in
        assert_equal ~msg:(out ^ err) ~printer:pr_process_status (Unix.WEXITED 2) status;
        assert_equal ~printer:(String.concat ", ") [] produced;
        assert_bool err (contains err "Could not witness satisfiability");
        match jfield "holes" (decode_strict_utf8_json out) with
        | `Arr holes -> holes
        | _ -> assert_failure "expected a JSON array of holes" in
      let af_holes =
        run_json
          (skipped_rigid_f ^
           "let g = fun x -> if x <= 0 then (let _ = assert false in f ?) else ?\n\
            let h = fun y -> g ?\n") in
      assert_equal
        [`Str "f", `Str "unsolved", `Null, `Bool false;
         `Str "g", `Str "unreached", `Null, `Bool false;
         `Str "g", `Str "goal", `Str "a", `Bool true;
         `Str "h", `Str "goal", `Str "Integer n", `Bool false]
        (List.map (fun h ->
             jfield "item" h, jfield "status" h, jfield "goal" h, jfield "any_type" h) af_holes);
      assert_equal (`Arr [`Str "1 ≤ n"]) (jfield "requires" (List.nth af_holes 3));
      (* A discarded continuation nested inside a failure argument also stays independent. *)
      let nested_rf_holes =
        run_json
          (skipped_rigid_f ^
           "let g = fun x -> let _ = runtime_failure (let _ = runtime_failure ? in f ?) in ?\n\
            let h = fun y -> let _ = g y in ?\n") in
      assert_equal
        [`Str "f", `Str "unsolved", `Null, `Bool false;
         `Str "g", `Str "goal", `Str "String", `Bool false;
         `Str "g", `Str "unreached", `Null, `Bool false;
         `Str "g", `Str "unreached", `Null, `Bool false;
         `Str "h", `Str "goal", `Str "a", `Bool true]
        (List.map (fun h ->
             jfield "item" h, jfield "status" h, jfield "goal" h, jfield "any_type" h)
           nested_rf_holes);
      (* Outer lets over nested aborting lets are not discarded by constraint generation;
         they must stay unsolved rather than raising Undefined variable f. *)
      List.iter (fun rhs ->
          let holes =
            run_json
              (skipped_rigid_f ^
               "let g = fun x -> " ^ rhs ^ "\n\
                let h = fun y -> let _ = g y in ?\n") in
          assert_equal
            [`Str "f", `Str "unsolved";
             `Str "g", `Str "unsolved";
             `Str "h", `Str "unsolved"]
            (List.map (fun h -> jfield "item" h, jfield "status" h) holes))
        ["let _ = (let _ = assert false in 0) in f ?";
         "let _ = (let _ = runtime_failure \"boom\" in 0) in f ?"]);
  "#432: -holes_json prints one JSON document alone on stdout" >:: (fun () ->
      let status, out, err, produced = run_hole_cli ~args:["-holes_json"] hole_bad in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_equal ~printer:(String.concat ", ") [] produced;
      assert_equal ~printer:Fun.id (incomplete_note 1) err;
      let expected =
        {hole|{"file": "<src>", "holes": [{"start": {"line": 2, "col": 13, "offset": 90}, "end": {"line": 2, "col": 14, "offset": 91}, "item": "bad", "scheme": "∀k, m, n[k=max (m, n)]. Integer m → Integer n → Integer k", "status": "goal", "goal": "Integer k", "any_type": false, "given": ["k=max (m, n)"], "requires": [], "variables": [{"name": "a", "type": "Integer m", "local": true}, {"name": "b", "type": "Integer n", "local": true}]}]}
|hole} in
      assert_equal ~printer:Fun.id expected out);
  "#432: a program with a hole writes no file, whatever the options" >:: (fun () ->
      let expected_goal = "  goal: Integer k\n" in
      List.iter (fun args ->
          let status, out, _, produced = run_hole_cli ~args hole_bad in
          let label = String.concat " " args in
          assert_equal ~msg:label ~printer:pr_process_status (Unix.WEXITED 1) status;
          assert_equal ~msg:label ~printer:(String.concat ", ") [] produced;
          assert_bool (label ^ ": a located report")
            (contains out "File \"<src>\", line 2, characters 13-14:\n" &&
             contains out expected_goal))
        [[]; ["-no_check"]; ["-overwrite_ml"]];
      let sentinel = Filename.temp_file "invargent_hole_sentinel_" ".ml" in
      Fun.protect ~finally:(fun () -> remove_if_exists sentinel) (fun () ->
          write_text_file sentinel "let sentinel = ()\n";
          let status, out, _, _ =
            run_hole_cli ~args:["-overwrite_ml"; "-ml_file"; sentinel] hole_bad in
          assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
          assert_bool "a located report" (contains out expected_goal);
          assert_equal ~printer:Fun.id "let sentinel = ()\n" (input_file sentinel)));
  "#432: the OCaml printer refuses a program with a hole" >:: (fun () ->
      Terms.reset_state ();
      Infer.reset_state ();
      let _, annot = infer_program ~check:false ~on_holes:ignore
          (InvarGenT.parse (Lexing.from_string hole_bad)) in
      match Format.asprintf "%a" (OCaml.pr_ml ~funtys:false ~lettys:false) annot with
      | _ -> assert_failure "the OCaml printer accepted a program with a hole"
      | exception Defs.Report_toplevel (msg, Some loc) ->
        assert_bool msg (contains msg "typed hole");
        assert_equal ~printer:string_of_int 13
          (loc.Defs.beg_pos.pos_cnum - loc.Defs.beg_pos.pos_bol));
  "#432: the guarded bad without holes keeps its written type and runs" >:: (fun () ->
      let filled = replace_once ~sub:"then ? else ?" ~by:"then a else b" hole_guarded in
      let sigs, annot = infer_source filled in
      let actual = Format.asprintf "%a" Terms.pr_typscheme (List.assoc "bad" sigs) in
      let expected =
        "∀k, m, n[k=max (m, n)]. Integer m → Integer n → Integer k" in
      assert_bool (Printf.sprintf "expected %s, got %s" expected actual)
        (signature_tokens expected = signature_tokens actual);
      check_and_run annot);
  "#432: a hole in a local let rec assumes its written precondition" >:: (fun () ->
      assert_hole_report {hole|let g = fun y ->
  let rec f : ∀n[0 ≤ n]. Integer n → Integer n = fun x -> ? in f y
|hole} {hole|File "<src>", line 2, characters 64-65:
Hole in g : ∀n[0 ≤ n]. Integer n → Integer n
  goal: Integer k
  given: 0 ≤ k
  y : Integer n
  f : ∀i[0 ≤ i]. Integer i → Integer i
  x : Integer k
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#432: a later failure keeps the reports already made" >:: (fun () ->
      let status, out, err, produced = run_hole_cli {hole|let f = ?
let g = missing
|hole} in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 2) status;
      assert_equal ~printer:(String.concat ", ") [] produced;
      assert_equal ~printer:Fun.id "" err;
      assert_equal ~printer:Fun.id {hole|File "<src>", line 1, characters 8-9:
Hole in f : ∀a. a
  goal: any type
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
File "<src>", line 2, characters 8-15:
Undefined variable missing

|hole} out;
      let status, out, err, _ = run_hole_cli ~args:["-holes_json"] {hole|let f = ?
let g = missing
|hole} in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 2) status;
      assert_bool out (contains out "\"status\": \"goal\"" &&
                       not (contains out "Undefined"));
      assert_equal ~printer:Fun.id
        (incomplete_note 1 ^ "File \"<src>\", line 2, characters 8-15:\nUndefined variable missing\n\n")
        err);
  "#432: an earlier definition of the same name keeps its own scheme" >:: (fun () ->
      let status, out, _, _ = run_hole_cli ~args:["-holes_json"] {hole|let f = 0
let h = fun x -> ?
let f = fun x -> ?
|hole} in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_bool out (contains out "{\"name\": \"f\", \"type\": \"Integer 0\", \"local\": false}" &&
                       not (contains out "{\"name\": \"f\", \"type\": \"∀")));
  "#432: a guard operand sees the comparisons that passed before it" >:: (fun () ->
      assert_hole_report {hole|let f = function x when 0 <= x && ? <= x -> True | _ -> False
|hole} {hole|File "<src>", line 1, characters 34-35:
Hole in f : ∀n. Integer n → Bool
  goal: Integer k
  given: 0 ≤ n
  x : Integer n
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#432: holes of an unfinished definition are unsolved, not unreached" >:: (fun () ->
      let status, out, err, produced = run_hole_cli {hole|let f = ?
let g = (?, missing)
let h = ?
let rotr = fun x -> let y = assert false in ?
|hole} in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 2) status;
      assert_equal ~printer:(String.concat ", ") [] produced;
      assert_equal ~printer:Fun.id "" err;
      assert_equal ~printer:Fun.id {hole|File "<src>", line 1, characters 8-9:
Hole in f : ∀a. a
  goal: any type
File "<src>", line 2, characters 9-10:
Hole in g
  goal: unsolved: inference did not finish this definition
File "<src>", line 3, characters 8-9:
Hole in h
  goal: unsolved: inference did not finish this definition
File "<src>", line 4, characters 44-45:
Hole in rotr
  goal: unsolved: inference did not finish this definition
InvarGenT: 4 typed holes; the program is incomplete, so it was not checked and no file was written.
File "<src>", line 2, characters 12-19:
Undefined variable missing

|hole} out);
  "#432: earlier definitions keep their declared schemes, contradictions included" >:: (fun () ->
      assert_hole_report {hole|let builtin_progseq = 0
external let even : ∀n,k[k = 1/2 n]. Integer n → Bool = "fun _ -> true"
external never : ∀a[false]. a → Bool = "fun _ -> true"
let h = ?
|hole} {hole|File "<src>", line 4, characters 8-9:
Hole in h : ∀a. a
  goal: any type
  in scope:
    never : ∀a[FALSE]. a → Bool
    even : ∀n, k[k = (1/2) n]. Integer n → Bool
    builtin_progseq : Integer 0
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#432: a ground lattice premise is kept (#26)" >:: (fun () ->
      assert_hole_report {hole|lattice A
external let need_top : ∀a[⊤ ≤ A]. a → Bool = "fun _ -> true"
let rec keep_ground : ∀a[⊤ ≤ A]. a → Bool = fun x -> ?
let rec arg_ground : ∀a[⊤ ≤ A]. a → Bool = fun x -> need_top ?
|hole} {hole|File "<src>", line 3, characters 61-62:
Hole in keep_ground : ∀a[⊤ ≤ A]. a → Bool
  goal: Bool
  given: ⊤ ≤ A
  x : a
  in scope:
    keep_ground : ∀a[⊤ ≤ A]. a → Bool
    need_top : ∀a[⊤ ≤ A]. a → Bool
File "<src>", line 4, characters 69-70:
Hole in arg_ground : ∀a[⊤ ≤ A]. a → Bool
  goal: any type
  given: ⊤ ≤ A
  x : a
  in scope:
    arg_ground : ∀a[⊤ ≤ A]. a → Bool
    keep_ground : ∀a[⊤ ≤ A]. a → Bool
    need_top : ∀a[⊤ ≤ A]. a → Bool
InvarGenT: 2 typed holes; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#432: create of avl_tree with its field restored keeps its written type" >:: (fun () ->
      let filled = replace_once ~sub:"Node (l, x, r, ?)" ~by:"Node (l, x, r, height r + 1)"
          (hole_avl_create ()) in
      let sigs, annot = infer_source filled in
      let actual = Format.asprintf "%a" Terms.pr_typscheme (List.assoc "create" sigs) in
      let expected =
        "∀k, n, a[k ≤ n + 2 ∧ 0 ≤ k ∧ n ≤ k + 2 ∧ 0 ≤ n]. Avl (a, k) → a → \
         Avl (a, n) → ∃i[i=max (k + 1, n + 1)].Avl (a, i)" in
      assert_bool (Printf.sprintf "expected %s, got %s" expected actual)
        (signature_tokens expected = signature_tokens actual);
      check_and_run annot);
  "#432: a local scheme keeps an enclosing index free" >:: (fun () ->
      assert_hole_report {hole|let f : ∀n. Integer n → Integer n = fun x ->
  let rec g : ∀k. Integer k → Integer n = fun y -> x in ?
let h = fun z -> let rec r = fun y -> r y in ?
|hole} {hole|File "<src>", line 2, characters 60-61:
Hole in f : ∀n. Integer n → Integer n
  goal: Integer n
  x : Integer n
  g : ∀k. Integer k → Integer n
File "<src>", line 3, characters 45-46:
Hole in h : ∀a, b. a → b
  goal: any type
  z : a
  r : ∀c, s. s → c
  in scope:
    f : ∀n. Integer n → Integer n
InvarGenT: 2 typed holes; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#432: inference refuses a program with a hole unless reports are asked for" >:: (fun () ->
      (* Typing drops the skipped continuation, so without the refusal the
         hole would vanish from the annotated program. *)
      let source = hole_avl_skipped () in
      Terms.reset_state ();
      Infer.reset_state ();
      let program = InvarGenT.parse (Lexing.from_string source) in
      match infer_program ~check:false program with
      | _ -> assert_failure "inference accepted a program with a hole"
      | exception Defs.Report_toplevel (msg, Some loc) ->
        assert_bool msg (contains msg "typed hole");
        assert_equal ~printer:string_of_int 30 loc.Defs.beg_pos.pos_lnum);
  "#432: a variable of an enclosing local written scheme is not any type" >:: (fun () ->
      assert_hole_report {hole|let outer = fun y -> let rec g : ∀a. Integer 0 → a = fun x -> ? in g
|hole} {hole|File "<src>", line 1, characters 66-67:
Hole in outer : ∀a, b. a → Integer 0 → b
  goal: c
  y : a
  g : ∀r. Integer 0 → r
  x : Integer 0
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#432: a local let rec nothing constrains gets the scheme its annotation quantifies" >:: (fun () ->
      assert_hole_report {hole|let outer = fun x -> let rec g = ? in ?
|hole} {hole|File "<src>", line 1, characters 33-34:
Hole in outer : ∀a, b. a → b
  goal: any type
  x : a
  g : ∀r. r
File "<src>", line 1, characters 38-39:
Hole in outer : ∀a, b. a → b
  goal: any type
  x : a
  g : ∀c. c
InvarGenT: 2 typed holes; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#432: a local scheme keeps an enclosing type variable free" >:: (fun () ->
      assert_hole_report {hole|let f : ∀a. a → a = fun x -> let rec g : ∀b[b = (a, a)]. b → a = fun y -> x in ?
|hole} {hole|File "<src>", line 1, characters 87-88:
Hole in f : ∀a. a → a
  goal: a
  x : a
  g : (a, a) → a
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#432: named holes are refused at the token" >:: (fun () ->
      let status, out = run_invargent_cli_on_source [] "let f = fun x -> f ?x\n" in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 2) status;
      match String.split_on_char '\n' out with
      | loc_line :: msg :: _ ->
        assert_bool loc_line
          (String.starts_with ~prefix:"File \"" loc_line &&
           String.ends_with ~suffix:".gadt\", line 1, characters 19-21:" loc_line);
        assert_bool msg (contains msg "Named holes (?x) are not supported yet")
      | _ -> assert_failure out);
  "#470: a pattern refines a local scheme's free type variable" >:: (fun () ->
      let source = {hole|datatype Ty : type
datacons TInt : Ty Int
let f : ∀a. a → Ty a → a = fun x ->
  let rec g : a → a = fun y -> x in
  function TInt -> ? | _ -> x
|hole} in
      assert_hole_report source {hole|File "<src>", line 5, characters 19-20:
Hole in f : ∀a. a → Ty a → a
  goal: Int
  x : Int
  g : Int → Int
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole};
      let filled = replace_once ~sub:"?" ~by:"g x" source in
      let _, annot = infer_source filled in
      check_and_run annot);
  "#470: a local scheme captures an enclosing local binder" >:: (fun () ->
      let type_source = {hole|let outer = fun y ->
  let rec f : ∀a. a → a = fun x ->
    let rec g : a → a = fun z -> x in
    ?
  in y
|hole} in
      assert_hole_report type_source {hole|File "<src>", line 4, characters 4-5:
Hole in outer : ∀a. a → a
  goal: b
  y : a
  f : ∀c. c → c
  x : b
  g : b → b
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole};
      let filled = replace_once ~sub:"?" ~by:"g x" type_source in
      let _, annot = infer_source filled in
      check_and_run annot;
      assert_hole_report {hole|let outer = fun y ->
  let rec f : ∀n. Integer n → Integer n = fun x ->
    let rec g : Integer n → Integer n = fun z -> x in
    ?
  in y
|hole} {hole|File "<src>", line 4, characters 4-5:
Hole in outer : ∀a. a → a
  goal: Integer n
  y : a
  f : ∀k. Integer k → Integer k
  x : Integer n
  g : Integer n → Integer n
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#470: refining a local scheme's own binder keeps its recursive binding polymorphic" >:: (fun () ->
      assert_hole_report {hole|datatype Ty : type
datacons TInt : Ty Int
let outer = fun y ->
  let rec g : ∀a. Ty a → a → a =
    function TInt -> (fun x -> ?) | _ -> fun x -> x
  in g
|hole} {hole|File "<src>", line 5, characters 31-32:
Hole in outer : ∀a, b. a → Ty b → b → b
  goal: Int
  y : a
  g : ∀c. Ty c → c → c
  x : Int
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole};
      assert_hole_report {hole|datatype Ty : type
datacons TInt : Ty Int
let outer = fun y ->
  let rec f : ∀a. a → Ty a → a = fun x ->
    let rec g : a → a = fun z -> x in
    function TInt -> ? | _ -> x
  in y
|hole} {hole|File "<src>", line 6, characters 21-22:
Hole in outer : ∀a. a → a
  goal: Int
  y : a
  f : ∀b. b → Ty b → b
  x : Int
  g : Int → Int
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole};
      let g_sig = "g : ∀i[n ≤ i]. Integer i → Integer n" in
      assert_hole_report {hole|let outer = fun y ->
  let rec f : ∀n[0 ≤ n]. Integer n → Integer n = fun x ->
    let rec g : ∀k[n ≤ k]. Integer k → Integer n = fun z -> x in
    ?
  in y
|hole} (Printf.sprintf {hole|File "<src>", line 4, characters 4-5:
Hole in outer : ∀a. a → a
  goal: Integer n
  given: 0 ≤ n
  y : a
  f : ∀k[0 ≤ k]. Integer k → Integer k
  x : Integer n
  %s
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole} g_sig));
  "#470: an applied lambda or match adds its shallow body obligations to requires" >:: (fun () ->
      let source = {hole|external let positive : ∀n[0 ≤ n]. Integer n → Bool = "fun _ -> true"
let f = fun u -> (fun x -> positive x) ?
|hole} in
      assert_hole_report source {hole|File "<src>", line 2, characters 39-40:
Hole in f : ∀a. a → Bool
  goal: Integer n
  requires: 0 ≤ n
  u : a
  in scope:
    positive : ∀n[0 ≤ n]. Integer n → Bool
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole};
      let _, annot = infer_source (replace_once ~sub:"?" ~by:"0" source) in
      check_and_run annot;
      assert_hole_report {hole|external let positive : ∀n[0 ≤ n]. Integer n → Bool = "fun _ -> true"
external let nonneg : ∀n[0 ≤ n]. Integer n → Integer n = "fun x -> x"
external let at_least : ∀n, m[m ≤ n]. Integer n → Integer m → Bool = "fun _ _ -> true"
external let clamp : ∀n, k[k = max (n, 0)]. Integer n → Integer k = "fun x -> max x 0"
let f = fun u -> match ? with x -> positive x
let g = fun u -> (fun x y -> positive y) 0 ?
let h = fun u -> (fun x y -> at_least y x) ? (clamp u)
let m = fun u -> match ? with x when nonneg x <= 10 -> True | _ -> False
|hole} {hole|File "<src>", line 5, characters 23-24:
Hole in f : ∀a. a → Bool
  goal: Integer n
  requires: 0 ≤ n
  u : a
  in scope:
    clamp : ∀n, k[k=max (n, 0)]. Integer n → Integer k
    at_least : ∀n, m[m ≤ n]. Integer n → Integer m → Bool
    nonneg : ∀n[0 ≤ n]. Integer n → Integer n
    positive : ∀n[0 ≤ n]. Integer n → Bool
File "<src>", line 6, characters 43-44:
Hole in g : ∀a. a → Bool
  goal: Integer n
  requires: 0 ≤ n
  u : a
  in scope:
    f : ∀a. a → Bool
    clamp : ∀n, k[k=max (n, 0)]. Integer n → Integer k
    at_least : ∀n, m[m ≤ n]. Integer n → Integer m → Bool
    nonneg : ∀n[0 ≤ n]. Integer n → Integer n
    positive : ∀n[0 ≤ n]. Integer n → Bool
File "<src>", line 7, characters 43-44:
Hole in h : ∀n. Integer n → Bool
  goal: Integer i
  requires: i ≤ k ∧ k=max (n, 0)
  u : Integer n
  in scope:
    g : ∀a. a → Bool
    f : ∀a. a → Bool
    clamp : ∀n, k[k=max (n, 0)]. Integer n → Integer k
    at_least : ∀n, m[m ≤ n]. Integer n → Integer m → Bool
    nonneg : ∀n[0 ≤ n]. Integer n → Integer n
    positive : ∀n[0 ≤ n]. Integer n → Bool
File "<src>", line 8, characters 23-24:
Hole in m : ∀a. a → Bool
  goal: Integer n
  requires: 0 ≤ n
  u : a
  in scope:
    h : ∀n. Integer n → Bool
    g : ∀a. a → Bool
    f : ∀a. a → Bool
    clamp : ∀n, k[k=max (n, 0)]. Integer n → Integer k
    at_least : ∀n, m[m ≤ n]. Integer n → Integer m → Bool
    nonneg : ∀n[0 ≤ n]. Integer n → Integer n
    positive : ∀n[0 ≤ n]. Integer n → Bool
InvarGenT: 4 typed holes; the program is incomplete, so it was not checked and no file was written.
|hole};
      assert_hole_report {hole|external let mk_ex : Integer 0 → ∃k[0 ≤ k]. Integer k = "fun x -> x"
external let positive : ∀n[0 ≤ n]. Integer n → Bool = "fun _ -> true"
external let at_least : ∀n, m[m ≤ n]. Integer n → Integer m → Bool = "fun _ _ -> true"
external let clamp : ∀n, k[k = max (n, 0)]. Integer n → Integer k = "fun x -> max x 0"
let f_alias_direct = fun u -> at_least ? (let id = fun z -> z in clamp u)
let f_called_alias = fun u -> at_least ? (let g = fun z -> clamp z in g u)
let f_called_param = fun u -> (fun k x -> k x) (fun z -> positive z) ?
let f_returned_param = fun u -> (fun k -> k) (fun z -> positive z) ?
let f_indirect_called = fun u -> (fun f -> f) (fun k x -> k x) (fun z -> positive z) ?
let f_indirect_returned = fun u -> (fun f -> f) (fun k -> k) (fun z -> positive z) ?
let f_pattern_alias = fun u -> (fun (k as callback) x -> callback x) (fun z -> positive z) ?
|hole} {hole|File "<src>", line 5, characters 39-40:
Hole in f_alias_direct : ∀n. Integer n → Bool
  goal: Integer k
  requires: i=max (n, 0) ∧ i ≤ k
  u : Integer n
  in scope:
    clamp : ∀n, k[k=max (n, 0)]. Integer n → Integer k
    at_least : ∀n, m[m ≤ n]. Integer n → Integer m → Bool
    positive : ∀n[0 ≤ n]. Integer n → Bool
    mk_ex : Integer 0 → ∃k[0 ≤ k].Integer k
File "<src>", line 6, characters 39-40:
Hole in f_called_alias : ∀n. Integer n → Bool
  goal: Integer k
  requires: i=max (n, 0) ∧ i ≤ k
  u : Integer n
  in scope:
    f_alias_direct : ∀n. Integer n → Bool
    clamp : ∀n, k[k=max (n, 0)]. Integer n → Integer k
    at_least : ∀n, m[m ≤ n]. Integer n → Integer m → Bool
    positive : ∀n[0 ≤ n]. Integer n → Bool
    mk_ex : Integer 0 → ∃k[0 ≤ k].Integer k
File "<src>", line 7, characters 69-70:
Hole in f_called_param : ∀a. a → Bool
  goal: Integer n
  requires: 0 ≤ n
  u : a
  in scope:
    f_called_alias : ∀n. Integer n → Bool
    f_alias_direct : ∀n. Integer n → Bool
    clamp : ∀n, k[k=max (n, 0)]. Integer n → Integer k
    at_least : ∀n, m[m ≤ n]. Integer n → Integer m → Bool
    positive : ∀n[0 ≤ n]. Integer n → Bool
    mk_ex : Integer 0 → ∃k[0 ≤ k].Integer k
File "<src>", line 8, characters 67-68:
Hole in f_returned_param : ∀a. a → Bool
  goal: Integer n
  requires: 0 ≤ n
  u : a
  in scope:
    f_called_param : ∀a. a → Bool
    f_called_alias : ∀n. Integer n → Bool
    f_alias_direct : ∀n. Integer n → Bool
    clamp : ∀n, k[k=max (n, 0)]. Integer n → Integer k
    at_least : ∀n, m[m ≤ n]. Integer n → Integer m → Bool
    positive : ∀n[0 ≤ n]. Integer n → Bool
    mk_ex : Integer 0 → ∃k[0 ≤ k].Integer k
File "<src>", line 9, characters 85-86:
Hole in f_indirect_called : ∀a. a → Bool
  goal: Integer n
  requires: 0 ≤ n
  u : a
  in scope:
    f_returned_param : ∀a. a → Bool
    f_called_param : ∀a. a → Bool
    f_called_alias : ∀n. Integer n → Bool
    f_alias_direct : ∀n. Integer n → Bool
    clamp : ∀n, k[k=max (n, 0)]. Integer n → Integer k
    at_least : ∀n, m[m ≤ n]. Integer n → Integer m → Bool
    positive : ∀n[0 ≤ n]. Integer n → Bool
    mk_ex : Integer 0 → ∃k[0 ≤ k].Integer k
File "<src>", line 10, characters 83-84:
Hole in f_indirect_returned : ∀a. a → Bool
  goal: Integer n
  requires: 0 ≤ n
  u : a
  in scope:
    f_indirect_called : ∀a. a → Bool
    f_returned_param : ∀a. a → Bool
    f_called_param : ∀a. a → Bool
    f_called_alias : ∀n. Integer n → Bool
    f_alias_direct : ∀n. Integer n → Bool
    clamp : ∀n, k[k=max (n, 0)]. Integer n → Integer k
    at_least : ∀n, m[m ≤ n]. Integer n → Integer m → Bool
    positive : ∀n[0 ≤ n]. Integer n → Bool
    mk_ex : Integer 0 → ∃k[0 ≤ k].Integer k
File "<src>", line 11, characters 91-92:
Hole in f_pattern_alias : ∀a. a → Bool
  goal: Integer n
  requires: 0 ≤ n
  u : a
  in scope:
    f_indirect_returned : ∀a. a → Bool
    f_indirect_called : ∀a. a → Bool
    f_returned_param : ∀a. a → Bool
    f_called_param : ∀a. a → Bool
    f_called_alias : ∀n. Integer n → Bool
    f_alias_direct : ∀n. Integer n → Bool
    clamp : ∀n, k[k=max (n, 0)]. Integer n → Integer k
    at_least : ∀n, m[m ≤ n]. Integer n → Integer m → Bool
    positive : ∀n[0 ≤ n]. Integer n → Bool
    mk_ex : Integer 0 → ∃k[0 ≤ k].Integer k
InvarGenT: 7 typed holes; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#470: an applied lambda attaches body obligations only to argument holes" >:: (fun () ->
      assert_hole_report {hole|external let positive : ∀n[0 ≤ n]. Integer n → Bool = "fun _ -> true"
let f_fn_vs_arg = fun u -> (fun x y -> ?) ? (positive u)
let f_guarded = fun u -> (fun x -> if 0 <= x then positive x else False) ?
let f_partial = fun u -> (fun ignored y -> positive u) ?
let f_tuple = fun u -> (fun x -> (0, (fun y -> positive x))) ?
let f_ignored_closure = fun u -> (fun x ignored -> x) ? (fun y -> positive u)
let f_returned_partial = fun u -> (fun k -> k) (fun a b -> positive b) ?
let f_inner_callback = fun u -> (fun k -> k (fun z -> positive z) ?) (fun cb x -> cb x)
let f_callback_passed = fun u -> let cb = fun k -> k ? in (fun invoke -> invoke (fun z -> positive z)) cb
|hole} {hole|File "<src>", line 2, characters 39-40:
Hole in f_fn_vs_arg : ∀n, a[0 ≤ n]. Integer n → a
  goal: any type
  u : Integer n
  x : b
  y : Bool
  in scope:
    positive : ∀n[0 ≤ n]. Integer n → Bool
File "<src>", line 2, characters 42-43:
Hole in f_fn_vs_arg : ∀n, a[0 ≤ n]. Integer n → a
  goal: any type
  requires: 0 ≤ n
  u : Integer n
  in scope:
    positive : ∀n[0 ≤ n]. Integer n → Bool
File "<src>", line 3, characters 73-74:
Hole in f_guarded : ∀a. a → Bool
  goal: Integer n
  u : a
  in scope:
    f_fn_vs_arg : ∀n, a[0 ≤ n]. Integer n → a
    positive : ∀n[0 ≤ n]. Integer n → Bool
File "<src>", line 4, characters 55-56:
Hole in f_partial : ∀n, a[0 ≤ n]. Integer n → a → Bool
  goal: any type
  u : Integer n
  in scope:
    f_guarded : ∀a. a → Bool
    f_fn_vs_arg : ∀n, a[0 ≤ n]. Integer n → a
    positive : ∀n[0 ≤ n]. Integer n → Bool
File "<src>", line 5, characters 61-62:
Hole in f_tuple : ∀a, b. a → (Integer 0, (b → Bool))
  goal: Integer n
  u : a
  in scope:
    f_partial : ∀n, a[0 ≤ n]. Integer n → a → Bool
    f_guarded : ∀a. a → Bool
    f_fn_vs_arg : ∀n, a[0 ≤ n]. Integer n → a
    positive : ∀n[0 ≤ n]. Integer n → Bool
File "<src>", line 6, characters 54-55:
Hole in f_ignored_closure : ∀n, a[0 ≤ n]. Integer n → a
  goal: any type
  u : Integer n
  in scope:
    f_tuple : ∀a, b. a → (Integer 0, (b → Bool))
    f_partial : ∀n, a[0 ≤ n]. Integer n → a → Bool
    f_guarded : ∀a. a → Bool
    f_fn_vs_arg : ∀n, a[0 ≤ n]. Integer n → a
    positive : ∀n[0 ≤ n]. Integer n → Bool
File "<src>", line 7, characters 71-72:
Hole in f_returned_partial : ∀n, a[0 ≤ n]. a → Integer n → Bool
  goal: any type
  u : a
  in scope:
    f_ignored_closure : ∀n, a[0 ≤ n]. Integer n → a
    f_tuple : ∀a, b. a → (Integer 0, (b → Bool))
    f_partial : ∀n, a[0 ≤ n]. Integer n → a → Bool
    f_guarded : ∀a. a → Bool
    f_fn_vs_arg : ∀n, a[0 ≤ n]. Integer n → a
    positive : ∀n[0 ≤ n]. Integer n → Bool
File "<src>", line 8, characters 66-67:
Hole in f_inner_callback : ∀a. a → Bool
  goal: Integer n
  requires: 0 ≤ n
  u : a
  k : (Integer n → Bool) → Integer n → Bool
  in scope:
    f_returned_partial : ∀n, a[0 ≤ n]. a → Integer n → Bool
    f_ignored_closure : ∀n, a[0 ≤ n]. Integer n → a
    f_tuple : ∀a, b. a → (Integer 0, (b → Bool))
    f_partial : ∀n, a[0 ≤ n]. Integer n → a → Bool
    f_guarded : ∀a. a → Bool
    f_fn_vs_arg : ∀n, a[0 ≤ n]. Integer n → a
    positive : ∀n[0 ≤ n]. Integer n → Bool
File "<src>", line 9, characters 53-54:
Hole in f_callback_passed : ∀a. a → Bool
  goal: Integer n
  requires: 0 ≤ n
  u : a
  k : Integer n → Bool
  in scope:
    f_inner_callback : ∀a. a → Bool
    f_returned_partial : ∀n, a[0 ≤ n]. a → Integer n → Bool
    f_ignored_closure : ∀n, a[0 ≤ n]. Integer n → a
    f_tuple : ∀a, b. a → (Integer 0, (b → Bool))
    f_partial : ∀n, a[0 ≤ n]. Integer n → a → Bool
    f_guarded : ∀a. a → Bool
    f_fn_vs_arg : ∀n, a[0 ≤ n]. Integer n → a
    positive : ∀n[0 ≤ n]. Integer n → Bool
InvarGenT: 9 typed holes; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#470: conditional arm and refutable-let holes behind caller callbacks report Unavailable" >:: (fun () ->
      assert_hole_report {hole|external let positive : ∀n[0 ≤ n]. Integer n → Bool = "fun _ -> true"
external let nonneg : ∀n[0 ≤ n]. Integer n → Integer n = "fun x -> x"
let f_guarded_cb = fun u -> match (fun cb x -> cb x) with k when u <= 10 -> k (fun z -> positive z) ? | _ -> False
let f_later_arm_outer = fun u v -> let k = fun cb x -> False in (function k when v <= 0 -> False | _ -> k (fun z -> positive u) ?) (fun cb x -> cb x)
let f_match_arms_cb = fun b -> let cb = fun k -> k ? in match b with True -> cb (fun z -> positive z) | False -> cb (fun z -> positive z)
let f_unreachable_arm = fun u -> let run = fun b k -> match b with True -> k ? | False -> u in (run True (fun z -> u), run False (fun z -> nonneg u))
let f_unreachable_guard = fun u -> let run = fun b k -> match b with True when k ? <= 10 -> 0 | _ -> 0 in (run True (fun z -> u), run False (fun z -> nonneg u))
let f_unreachable_let = fun u -> let run = fun b k -> let True = b in k ? in (run True (fun z -> u), run False (fun z -> nonneg u))
let f_later_guard_cb = fun u -> match (fun cb x -> cb x) with k when u <= 10 && k (fun z -> nonneg z) ? <= 10 -> True | _ -> False
let f_refutable_let_fn = fun b -> (let True = b in (fun z -> positive z)) ?
let f_first_guard_cb = fun u -> match (fun cb x -> cb x) with k when k (fun z -> nonneg z) ? <= 10 -> True | _ -> False
|hole} {hole|File "<src>", line 3, characters 100-101:
Hole in f_guarded_cb : ∀n. Integer n → Bool
  goal: Integer i
  given: n ≤ 10
  requires: 0 ≤ i
  u : Integer n
  k : (Integer i → Bool) → Integer i → Bool
  in scope:
    nonneg : ∀n[0 ≤ n]. Integer n → Integer n
    positive : ∀n[0 ≤ n]. Integer n → Bool
File "<src>", line 4, characters 128-129:
Hole in f_later_arm_outer : ∀k, n[0 ≤ k]. Integer k → Integer n → Bool
  goal: a
  u : Integer k
  v : Integer n
  k : (b → Bool) → a → Bool
  in scope:
    f_guarded_cb : ∀n. Integer n → Bool
    nonneg : ∀n[0 ≤ n]. Integer n → Integer n
    positive : ∀n[0 ≤ n]. Integer n → Bool
File "<src>", line 5, characters 51-52:
Hole in f_match_arms_cb : Bool → Bool
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 6, characters 77-78:
Hole in f_unreachable_arm : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 7, characters 81-82:
Hole in f_unreachable_guard : ∀n[0 ≤ n]. Integer n → (Integer 0, Integer 0)
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 8, characters 72-73:
Hole in f_unreachable_let : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 9, characters 102-103:
Hole in f_later_guard_cb : ∀n. Integer n → Bool
  goal: Integer i
  given: n ≤ 10
  requires: 0 ≤ i
  u : Integer n
  k : (Integer i → Integer i) → Integer i → Integer i
  in scope:
    f_unreachable_let : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
    f_unreachable_guard : ∀n[0 ≤ n]. Integer n → (Integer 0, Integer 0)
    f_unreachable_arm : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
    f_match_arms_cb : Bool → Bool
    f_later_arm_outer : ∀k, n[0 ≤ k]. Integer k → Integer n → Bool
    f_guarded_cb : ∀n. Integer n → Bool
    nonneg : ∀n[0 ≤ n]. Integer n → Integer n
    positive : ∀n[0 ≤ n]. Integer n → Bool
File "<src>", line 10, characters 74-75:
Hole in f_refutable_let_fn : Bool → Bool
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 11, characters 91-92:
Hole in f_first_guard_cb : ∀a. a → Bool
  goal: Integer n
  requires: 0 ≤ n
  u : a
  k : (Integer n → Integer n) → Integer n → Integer n
  in scope:
    f_refutable_let_fn : Bool → Bool
    f_later_guard_cb : ∀n. Integer n → Bool
    f_unreachable_let : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
    f_unreachable_guard : ∀n[0 ≤ n]. Integer n → (Integer 0, Integer 0)
    f_unreachable_arm : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
    f_match_arms_cb : Bool → Bool
    f_later_arm_outer : ∀k, n[0 ≤ k]. Integer k → Integer n → Bool
    f_guarded_cb : ∀n. Integer n → Bool
    nonneg : ∀n[0 ≤ n]. Integer n → Integer n
    positive : ∀n[0 ≤ n]. Integer n → Bool
InvarGenT: 9 typed holes; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#470: branch choices on the path to a hole report Unavailable" >:: (fun () ->
      assert_hole_report {hole|external let positive : ∀n[0 ≤ n]. Integer n → Bool = "fun _ -> true"
let f_shadowed = fun b -> let cb = fun k -> k ? in match b with _ -> cb (fun z -> True) | _ -> cb (fun z -> positive z)
let f_known_ctor = fun u -> let cb = fun k -> k ? in match True with True -> cb (fun z -> True) | False -> cb (fun z -> positive z)
let f_returned_cb = fun b -> let cb = fun k -> k ? in (match b with True -> cb | False -> cb) (fun z -> positive z)
let f_ambiguous = fun b -> (match b with True -> (fun z -> positive z) | False -> (fun z -> True)) ?
let f_ambiguous_cb = fun b -> let cb = fun k -> k ? in (match b with True -> cb | False -> (fun k -> True)) (fun z -> positive z)
let f_ambiguous_pair = fun b -> let cb1 = fun k -> k ? in let cb2 = fun k -> k ? in let id = fun x -> x in let _ = id (match b with True -> cb1 | False -> (fun k -> True)) (fun z -> positive z) in id (match b with True -> cb2 | False -> (fun k -> True)) (fun z -> positive z)
let f_repeated_ctor = fun b -> let cb = fun k -> k ? in match b with True -> cb (fun z -> True) | True -> cb (fun z -> positive z) | False -> cb (fun z -> True)
let f_taut_guard = fun u -> let cb = fun k -> k ? in match u with x when x <= x -> cb (fun z -> True) | _ -> cb (fun z -> positive z)
let f_nested_test = fun b -> let cb = fun k -> k ? in match b with True -> (match b with True -> cb (fun z -> True) | False -> cb (fun z -> positive z)) | False -> cb (fun z -> True)
let f_joined_tuple = fun b -> let cb = fun k -> k ? in let p = match b with True -> (True, True) | False -> (True, False) in match p with (True, _) -> cb (fun z -> True) | _ -> cb (fun z -> positive z)
let f_returned_inline_cb = fun b -> (match b with True -> (fun k -> k ?) | False -> (fun k -> True)) (fun z -> positive z)
let f_let_inline_cb = fun b -> (let True = b in (fun k -> k ?)) (fun z -> positive z)
|hole} {hole|File "<src>", line 2, characters 46-47:
Hole in f_shadowed : ∀a. a → Bool
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 3, characters 48-49:
Hole in f_known_ctor : ∀a. a → Bool
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 4, characters 49-50:
Hole in f_returned_cb : Bool → Bool
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 5, characters 99-100:
Hole in f_ambiguous : Bool → Bool
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 6, characters 50-51:
Hole in f_ambiguous_cb : Bool → Bool
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 7, characters 53-54:
Hole in f_ambiguous_pair : Bool → Bool
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 7, characters 79-80:
Hole in f_ambiguous_pair : Bool → Bool
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 8, characters 51-52:
Hole in f_repeated_ctor : Bool → Bool
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 9, characters 48-49:
Hole in f_taut_guard : ∀n. Integer n → Bool
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 10, characters 49-50:
Hole in f_nested_test : Bool → Bool
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 11, characters 50-51:
Hole in f_joined_tuple : Bool → Bool
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 12, characters 70-71:
Hole in f_returned_inline_cb : Bool → Bool
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 13, characters 60-61:
Hole in f_let_inline_cb : Bool → Bool
  goal: unavailable: hole requirement depends on an unresolved branch
InvarGenT: 13 typed holes; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#470: enclosing calls and constructors withhold attachments across unresolved choices" >:: (fun () ->
      assert_hole_report {hole|external let nonneg : ∀n[0 ≤ n]. Integer n → Integer n = "fun x -> x"
let f_outer_call_arm = fun u -> let run = fun b k -> k (match b with True -> ? | False -> 0) in (run True (fun z -> u), run False (fun z -> nonneg u))
let f_outer_call_guard = fun u -> let run = fun b k -> k (match b with True when ? <= 10 -> 0 | _ -> 0) in (run True (fun z -> u), run False (fun z -> nonneg u))
let f_outer_call_let = fun u -> let run = fun b k -> k (let True = b in ?) in (run True (fun z -> u), run False (fun z -> nonneg u))
let f_outer_tuple = fun u -> let run = fun b k -> ((match b with True -> ? | False -> 0), k 0) in (run True (fun z -> u), run False (fun z -> nonneg u))
let f_outer_curried = fun u -> let run = fun b k -> k ((fun x y -> match b with True -> ? | False -> 0) 0 1) in (run True (fun z -> u), run False (fun z -> nonneg u))
let f_outer_lam_arg = fun u -> let run = fun k -> k (fun y -> ?) in (run (fun _ -> u), run (fun _ -> nonneg u))
|hole} {hole|File "<src>", line 2, characters 77-78:
Hole in f_outer_call_arm : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 3, characters 81-82:
Hole in f_outer_call_guard : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 4, characters 72-73:
Hole in f_outer_call_let : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 5, characters 73-74:
Hole in f_outer_tuple : ∀n[0 ≤ n]. Integer n → ((Integer 0, Integer n), (Integer 0, Integer n))
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 6, characters 88-89:
Hole in f_outer_curried : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 7, characters 62-63:
Hole in f_outer_lam_arg : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
  goal: b
  u : Integer n
  k : (a → b) → Integer n
  y : a
  in scope:
    f_outer_curried : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
    f_outer_tuple : ∀n[0 ≤ n]. Integer n → ((Integer 0, Integer n), (Integer 0, Integer n))
    f_outer_call_let : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
    f_outer_call_guard : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
    f_outer_call_arm : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
    nonneg : ∀n[0 ≤ n]. Integer n → Integer n
InvarGenT: 6 typed holes; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#470: refutable or branching computations before an attachment report Unavailable" >:: (fun () ->
      assert_hole_report {hole|external let nonneg : ∀n[0 ≤ n]. Integer n → Integer n = "fun x -> x"
let f_seq_arg = fun u -> let run = fun b k -> (fun x -> k x) (let _ = (let True = b in 0) in ?) in (run True (fun z -> u), run False (fun z -> nonneg u))
let f_seq_body = fun u -> let run = fun b k -> (fun x -> let _ = (let True = b in 0) in k x) ? in (run True (fun z -> u), run False (fun z -> nonneg u))
let f_seq_before = fun u -> let run = fun b k -> let _ = (let True = b in 0) in k ? in (run True (fun z -> u), run False (fun z -> nonneg u))
let f_seq_helper = fun u -> let run = fun b k -> let check = fun x -> let True = x in 0 in let _ = check b in k ? in (run True (fun z -> u), run False (fun z -> nonneg u))
let f_seq_match = fun u -> let run = fun b k -> (fun x -> let _ = (match b with True -> 0 | False -> 0) in k x) ? in (run True (fun z -> u), run False (fun z -> nonneg u))
let f_seq_tuple_rev = fun u -> let run = fun b k -> (k ?, (let True = b in 0)) in (run True (fun z -> u), run False (fun z -> nonneg u))
let f_seq_add_rev = fun u -> let run = fun b k -> (k ?) + (let True = b in 0) in (run True (fun z -> u), run False (fun z -> nonneg u))
|hole} {hole|File "<src>", line 2, characters 93-94:
Hole in f_seq_arg : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 3, characters 93-94:
Hole in f_seq_body : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 4, characters 82-83:
Hole in f_seq_before : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 5, characters 112-113:
Hole in f_seq_helper : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 6, characters 112-113:
Hole in f_seq_match : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 7, characters 55-56:
Hole in f_seq_tuple_rev : ∀n[0 ≤ n]. Integer n → ((Integer n, Integer 0), (Integer n, Integer 0))
  goal: unavailable: hole requirement depends on an unresolved branch
File "<src>", line 8, characters 53-54:
Hole in f_seq_add_rev : ∀n[0 ≤ n]. Integer n → (Integer n, Integer n)
  goal: unavailable: hole requirement depends on an unresolved branch
InvarGenT: 7 typed holes; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#470: shared closure replay deduplicates a 25-deep call DAG" >:: (fun () ->
      let buf = Buffer.create 1024 in
      Buffer.add_string buf "external let positive : ∀n[0 ≤ n]. Integer n → Bool = \"fun x -> true\"\n";
      Buffer.add_string buf "let f = fun u ->\n  let g0 = fun k x -> let _ = k x in x in\n";
      for i = 1 to 25 do
        Buffer.add_string buf
          (Printf.sprintf "  let g%d = fun k x -> g%d k (g%d k x) in\n" i (i - 1) (i - 1))
      done;
      Buffer.add_string buf "  let _ = g25 (fun z -> positive z) ? in True\n";
      let reports, visits = run_hole_obs_test (Buffer.contents buf) in
      assert_equal ~printer:string_of_int 1 (List.length reports);
      let report = List.hd reports in
      assert_equal ~printer:(fun s -> s) "Integer n" (Holes.goal_str report);
      assert_equal ~printer:(String.concat "; ") ["0 ≤ n"]
        (Holes.atoms_str report.Holes.requires);
      assert_bool
        (Printf.sprintf "expected linear observation visits (< 2000), got %d" visits)
        (visits > 0 && visits < 2000));
  "#470: closure hash-consing avoids exhaustion on g13 and exhaustion reports Unavailable" >:: (fun () ->
      let mk_g13 g0_rhs items =
        let buf = Buffer.create 1024 in
        Buffer.add_string buf "external let positive : ∀n[0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n";
        List.iter (fun (name, tail) ->
            Buffer.add_string buf (Printf.sprintf "let %s = fun u ->\n  let g0 = %s in\n" name g0_rhs);
            for i = 1 to 13 do
              Buffer.add_string buf
                (Printf.sprintf "  let g%d = fun k -> g%d (g%d k) in\n" i (i - 1) (i - 1))
            done;
            Buffer.add_string buf ("  " ^ tail ^ "\n"))
          items;
        Buffer.contents buf in
      let id_reports, id_visits =
        run_hole_obs_test (mk_g13 "fun k -> fun z -> z" [
            "f_active", "g13 (fun z -> z) (fun z -> positive z) ?";
            "f_enclosing", "let id = g13 (fun z -> z) in id (fun z -> positive z) ?";
          ]) in
      assert_equal ~printer:string_of_int 2 (List.length id_reports);
      List.iter (fun r ->
          assert_equal ~printer:(fun s -> s) "Integer n" (Holes.goal_str r);
          assert_equal ~printer:(String.concat "; ") ["0 ≤ n"]
            (Holes.atoms_str r.Holes.requires))
        id_reports;
      assert_bool
        (Printf.sprintf "expected hash-consed observation visits (< 2000), got %d" id_visits)
        (id_visits > 0 && id_visits < 2000);
      let exh_reports, _ =
        run_hole_obs_test (mk_g13 "fun k -> fun x -> k x" [
            "f_active_exh", "g13 (fun z -> positive z) ?";
            "f_enclosing_exh", "let h = g13 (fun z -> positive z) in h ?";
          ]) in
      assert_equal ~printer:string_of_int 2 (List.length exh_reports);
      List.iter (fun r ->
          match r.Holes.status with
          | Holes.Unavailable msg ->
            assert_bool msg (contains msg "step budget")
          | _ ->
            assert_failure
              ("expected Unavailable on step-budget exhaustion, got:\n" ^
               Format.asprintf "%a" (Holes.pr_report ?source:None) r))
        exh_reports);
  "#543: Oe_seq reverse re-walk skips unchanged env and scales linearly in tuple depth" >:: (fun () ->
      let wrap_tuples depth inner =
        let rec loop n acc =
          if n <= 0 then acc else loop (n - 1) ("(0, " ^ acc ^ ")") in
        loop depth inner in
      let wrap_two_branch depth inner =
        let rec loop n acc =
          if n <= 0 then acc else loop (n - 1) ("(" ^ acc ^ ", (let True = b in 0))") in
        loop depth inner in
      let wrap_two_branch_dormant depth inner =
        let rec loop n acc =
          if n <= 0 then acc
          else loop (n - 1) ("(" ^ acc ^ ", (let True = b in let unused = fun x -> ? in 0))") in
        loop depth inner in
      let check_unavail label d rs =
        assert_hole_unavail (Printf.sprintf "%s (depth %d)" label d) "unresolved branch" (List.hd rs) in
      let check_goal label expected_reqs d rs =
        let r = List.hd rs in
        assert_equal ~msg:(Printf.sprintf "%s (depth %d) status" label d)
          Holes.Goal r.Holes.status;
        assert_equal ~msg:(Printf.sprintf "%s (depth %d) requires" label d)
          ~printer:(String.concat "; ") expected_reqs (Holes.atoms_str r.Holes.requires) in
      assert_linear_obs_depths ~check_reports:(check_unavail "plain nested tuples")
        "plain nested tuples" 120 (fun d ->
          Printf.sprintf "let f = fun b -> %s\n"
            (wrap_tuples d "(?, (let True = b in 0))"));
      assert_linear_obs_depths ~check_reports:(check_unavail "nested tuples with caller callback")
        "nested tuples with caller callback" 200 (fun d ->
          Printf.sprintf
            "external let nonneg : ∀n[0 ≤ n]. Integer n → Integer n = \"fun x -> x\"\n\
             let f = fun u -> let run = fun b k -> %s in (run True (fun z -> u), run False (fun z -> nonneg u))\n"
            (wrap_tuples d "(k ?, (let True = b in 0))"));
      assert_linear_obs_depths ~check_reports:(check_unavail "nested two-branch tuples")
        "nested two-branch tuples" 250 (fun d ->
          Printf.sprintf
            "let f = fun b -> let run = fun k -> %s in run (fun z -> 0)\n"
            (wrap_two_branch d "(k ?, (let True = b in 0))"));
      assert_linear_obs_depths ~expect_one:false
        ~check_reports:(fun d rs ->
            assert_equal ~msg:"dormant two-branch hole count" ~printer:string_of_int
              (d + 1) (List.length rs);
            assert_hole_unavail (Printf.sprintf "nested two-branch dormant (depth %d)" d)
              "unresolved branch" (List.hd rs))
        "nested two-branch tuples with dormant holes" 400 (fun d ->
          Printf.sprintf
            "let f = fun b -> let run = fun k -> %s in run (fun z -> 0)\n"
            (wrap_two_branch_dormant d "(k ?, (let True = b in 0))"));
      assert_linear_obs_depths ~expect_one:false
        ~check_reports:(fun d rs ->
            assert_equal ~msg:"dormant two-branch captured-hole count" ~printer:string_of_int
              (d + 2) (List.length rs);
            assert_hole_unavail (Printf.sprintf "nested two-branch dormant + captured hole (depth %d)" d)
              "unresolved branch" (List.hd rs))
        "nested two-branch tuples with dormant and captured holes" 400 (fun d ->
          Printf.sprintf
            "let f = fun b -> let run = fun k -> %s in run (fun z -> ?)\n"
            (wrap_two_branch_dormant d "(k ?, (let True = b in 0))"));
      assert_linear_obs_depths
        ~check_reports:(fun d rs ->
            assert_hole_unavail (Printf.sprintf "nested tuples around bare callback (depth %d)" d)
              "constrained function passed as a callback" (List.hd rs))
        "nested tuples around bare callback" 160 (fun d ->
          Printf.sprintf
            "external let positive : ∀n[0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n\
             let f = fun u -> %s\n"
            (wrap_tuples d "((fun k -> k ?) positive)"));
      (* Nested tuples around an available per-arm Goal hole also scale linearly
         because inner tuple attachments reuse the outer collection. *)
      assert_linear_obs_depths ~check_reports:(check_goal "nested tuples around Goal match arm" [])
        "nested tuples around Goal match arm" 120 (fun d ->
          Printf.sprintf "let f = fun b -> %s\n"
            (wrap_tuples d "(match b with True -> ? | False -> 0)"));
      assert_linear_obs_depths
        ~check_reports:(check_goal "nested tuples around constrained match arm" ["0 ≤ n"])
        "nested tuples around constrained match arm" 120 (fun d ->
          Printf.sprintf
            "external let positive : ∀n[0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n\
             let f = fun b -> %s\n"
            (wrap_tuples d "(match b with True -> positive ? | False -> True)"));
      let wrap_letrec_tuples depth inner =
        let rec loop n acc =
          if n <= 0 then acc
          else loop (n - 1) ("(f 0, let rec f = fun x -> x in " ^ acc ^ ")") in
        loop depth inner in
      assert_linear_obs_depths
        ~check_reports:(check_goal "nested tuples with shadowed let rec" ["0 ≤ n"])
        "nested tuples with shadowed let rec" 160 (fun d ->
          Printf.sprintf
            "external let positive : ∀n[0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n\
             let g = fun u -> let rec f = fun x -> x in %s\n"
            (wrap_letrec_tuples d "(positive ?)"));
      (* Two branching siblings: the first branching sibling still re-walks when
         a later sibling also branches. *)
      let two_branch_reports, _ = run_hole_obs_test
          "external let nonneg : ∀n[0 ≤ n]. Integer n → Integer n = \"fun x -> x\"\n\
           let f = fun u -> let run = fun b c k -> ((let _ = k ? in let True = b in 0), (let True = c in 0)) in\n\
           (run True True (fun z -> u), run True False (fun z -> nonneg u))\n" in
      assert_equal ~printer:string_of_int 1 (List.length two_branch_reports);
      assert_hole_unavail "two branching siblings" "unresolved branch" (List.hd two_branch_reports));
  "#597: linear tuple replay when fresh returns a hole" >:: (fun () ->
      let label = "rebinding to a hole" in
      assert_linear_obs_depths ~expect_one:false
        ~check_reports:(fun d rs ->
            assert_equal ~msg:label ~printer:string_of_int 2 (List.length rs);
            check_rebind_goal label d (List.nth rs 1))
        label 180 (fun d -> rebind_tuples "let fresh = fun _ -> ?" d "(positive ?)"));
  "#597: linear tuple replay when fresh is recursive" >:: (fun () ->
      let label = "rebinding to a local recursive result" in
      assert_linear_obs_depths
        ~check_reports:(fun d rs -> check_rebind_goal label d (List.hd rs))
        label 180 (fun d -> rebind_tuples "let rec fresh = fun _ -> 0" d "(positive ?)"));
  "#597: rebinding preserves the outer callback cutoff" >:: (fun () ->
      let label = "rebinding around a bare callback" in
      assert_linear_obs_depths
        ~check_reports:(fun _ rs ->
            assert_hole_unavail label "constrained function passed as a callback" (List.hd rs))
        label 180 (fun d ->
          rebind_tuples "let rec fresh = fun _ -> 0" d "(let g = positive in g ?)"));
  "#597: branch before a callback" >:: (fun () ->
      check_rec_branch "forward taint" "let run = fun k -> (pos 0, k ?) in run (fun z -> nonneg z)");
  "#597: branch result used as a scalar" >:: (fun () ->
      check_rec_branch "branch result" "(0, let y = pos 0 in needs_bool y ?)");
  "#597: branch after a callback" >:: (fun () ->
      check_rec_branch "reverse taint" "let run = fun k -> (k ?, pos 0) in run (fun z -> nonneg z)");
  "#597: discovery shares closures across distinct hole arguments" >:: (fun () ->
      let buf = Buffer.create 1024 in
      Buffer.add_string buf
        "external let positive : ∀n[0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n\
         let f = fun u -> let a = ? in let b = ? in\n\
         let wrap = fun x k z -> let _ = x in k z in\n\
         let g0 = fun k -> k 0 in\n";
      for i = 1 to 12 do
        Printf.bprintf buf "let g%d = fun k -> let _ = g%d (wrap a k) in g%d (wrap b k) in\n"
          i (i - 1) (i - 1)
      done;
      Buffer.add_string buf "let _ = g12 (fun z -> z) in (fun _ -> positive ?) 0\n";
      let rs, visits = run_hole_obs_test (Buffer.contents buf) in
      assert_equal ~printer:string_of_int 3 (List.length rs);
      let r = List.nth rs 2 in
      assert_equal ~msg:(Format.asprintf "%a" (Holes.pr_report ?source:None) r) Holes.Goal r.Holes.status;
      assert_equal ~printer:(String.concat "; ") ["0 ≤ n"] (Holes.atoms_str r.Holes.requires);
      assert_bool (Printf.sprintf "expected shared calls, got %d visits" visits) (visits < 2000));
  "#597: a constrained local let rec capturing a known scalar" >:: (fun () ->
      let rs, _ = run_hole_obs_test
          "let g = fun u -> let b = True in\n\
           let rec pos : ∀n[0 ≤ n]. Integer n → Bool = fun x -> b in pos ?\n" in
      assert_equal ~printer:string_of_int 1 (List.length rs);
      assert_hole_unavail "known scalar capture" "unresolved branch" (List.hd rs));
  "#597: a scalar call on a hole supplies another scalar argument" >:: (fun () ->
      let rs, _ = run_hole_obs_test
          "external let positive : ∀n[0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n\
           external let needs_bool : ∀n[0 ≤ n]. Bool → Integer n → Bool = \"fun _ _ -> true\"\n\
           let g = fun u -> let y = positive ? in needs_bool y ?\n" in
      assert_equal ~printer:string_of_int 2 (List.length rs);
      let r = List.nth rs 1 in
      assert_equal Holes.Goal r.Holes.status;
      assert_equal ~printer:(String.concat "; ") ["0 ≤ n"] (Holes.atoms_str r.Holes.requires));
  "#597: component of a destructured hole" >:: (fun () ->
      let rs, _ = run_hole_obs_test
          "external let at_least : ∀n, m[m ≤ n]. Integer n → Integer m → Bool = \"fun _ _ -> true\"\n\
           let g = fun u -> let (a, _) = ? in at_least ? a\n" in
      assert_equal ~printer:string_of_int 2 (List.length rs);
      assert_hole_unavail "hole component" "unresolved branch" (List.nth rs 1));
  "#662: nested tuples with a fresh hole per level have linear visits and quadratic coverage ops" >:: (fun () ->
      let depths = [4; 8; 12; 16; 20] in
      let wrap_fresh_tuples elem depth =
        let rec loop n acc =
          if n <= 0 then acc else loop (n - 1) ("(" ^ elem ^ ", " ^ acc ^ ")") in
        loop depth "0" in
      let plain_stats =
        List.map (fun d ->
            let src = Printf.sprintf "let f = fun u -> %s\n" (wrap_fresh_tuples "?" d) in
            let rs, s = run_hole_obs_stats src in
            assert_equal ~msg:"plain nested hole count" ~printer:string_of_int d (List.length rs);
            List.iter (fun r ->
                assert_equal ~msg:"plain nested status" Holes.Goal r.Holes.status;
                assert_equal ~msg:"plain nested requires" ~printer:(String.concat "; ") []
                  (Holes.atoms_str r.Holes.requires))
              rs;
            assert_equal ~msg:"plain lookups" ~printer:string_of_int
              (d * (d + 1) / 2) s.HoleObs.obs_coverage_lookups;
            assert_equal ~msg:"plain pass checks" ~printer:string_of_int
              (d * (d - 1) / 2) s.HoleObs.obs_coverage_pass_checks;
            assert_equal ~msg:"plain pair checks" ~printer:string_of_int
              (d * (d - 1)) s.HoleObs.obs_coverage_pair_checks;
            assert_equal ~msg:"plain inserts" ~printer:string_of_int
              (d * (d - 1) / 2) s.HoleObs.obs_coverage_inserts;
            assert_equal ~msg:"plain removes" ~printer:string_of_int
              s.HoleObs.obs_coverage_inserts s.HoleObs.obs_coverage_removes;
            assert_equal ~msg:"plain coverage ops" ~printer:string_of_int
              (3 * d * d - 2 * d) (HoleObs.obs_coverage_ops s);
            s)
          depths in
      assert_linear_series "plain nested fresh holes" "visit" 120
        (List.map (fun s -> s.HoleObs.obs_visits) plain_stats);
      let constrained_stats =
        List.map (fun d ->
            let src =
              Printf.sprintf
                "external let positive : ∀n[0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n\
                 let f = fun u -> %s\n"
                (wrap_fresh_tuples "positive ?" d) in
            let rs, s = run_hole_obs_stats src in
            assert_equal ~msg:"constrained nested hole count" ~printer:string_of_int
              d (List.length rs);
            List.iter (check_rebind_goal "constrained nested fresh holes" d) rs;
            assert_equal ~msg:"constrained lookups" ~printer:string_of_int
              (d * (d + 3) / 2) s.HoleObs.obs_coverage_lookups;
            assert_equal ~msg:"constrained pass checks" ~printer:string_of_int
              (d * (d + 1) / 2) s.HoleObs.obs_coverage_pass_checks;
            assert_equal ~msg:"constrained pair checks" ~printer:string_of_int
              (2 * d * d - d) s.HoleObs.obs_coverage_pair_checks;
            assert_equal ~msg:"constrained inserts" ~printer:string_of_int
              (d * (d + 1) / 2) s.HoleObs.obs_coverage_inserts;
            assert_equal ~msg:"constrained removes" ~printer:string_of_int
              s.HoleObs.obs_coverage_inserts s.HoleObs.obs_coverage_removes;
            assert_equal ~msg:"constrained coverage ops" ~printer:string_of_int
              (4 * d * d + 2 * d) (HoleObs.obs_coverage_ops s);
            s)
          depths in
      assert_linear_series "constrained nested fresh holes" "visit" 200
        (List.map (fun s -> s.HoleObs.obs_visits) constrained_stats);
      let rebind_fresh_tuples depth =
        let rec loop n acc =
          if n <= 0 then acc
          else loop (n - 1) ("(x, (positive ?, let x = fresh 0 in " ^ acc ^ "))") in
        Printf.sprintf
          "external let positive : ∀n[0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n\
           let g = fun u -> let rec fresh = fun _ -> 0 in let x = 0 in %s\n"
          (loop depth "(positive ?)") in
      let rebind_stats =
        List.map (fun d ->
            let rs, s = run_hole_obs_stats (rebind_fresh_tuples d) in
            assert_equal ~msg:"rebind nested hole count" ~printer:string_of_int
              (d + 1) (List.length rs);
            List.iter (check_rebind_goal "rebind nested fresh holes" d) rs;
            assert_equal ~msg:"rebind lookups" ~printer:string_of_int
              (d * d + 4 * d + 1) s.HoleObs.obs_coverage_lookups;
            assert_equal ~msg:"rebind pass checks" ~printer:string_of_int
              (d * d + 3 * d) s.HoleObs.obs_coverage_pass_checks;
            assert_equal ~msg:"rebind pair checks" ~printer:string_of_int
              (3 * d * d + 3 * d) s.HoleObs.obs_coverage_pair_checks;
            assert_equal ~msg:"rebind inserts" ~printer:string_of_int
              (d * d + 3 * d) s.HoleObs.obs_coverage_inserts;
            assert_equal ~msg:"rebind removes" ~printer:string_of_int
              s.HoleObs.obs_coverage_inserts s.HoleObs.obs_coverage_removes;
            assert_equal ~msg:"rebind coverage ops" ~printer:string_of_int
              (7 * d * d + 16 * d + 1) (HoleObs.obs_coverage_ops s);
            s)
          depths in
      assert_linear_series "rebind nested fresh holes" "visit" 320
        (List.map (fun s -> s.HoleObs.obs_visits) rebind_stats));
  "#662: flat tuple of constrained holes isolates quadratic pair checks" >:: (fun () ->
      let widths = [4; 8; 12; 16; 20] in
      let flat_stats =
        List.map (fun d ->
            let elems = List.init d (fun _ -> "positive ?") in
            let src =
              Printf.sprintf
                "external let positive : ∀n[0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n\
                 let f = fun u -> (%s)\n"
                (String.concat ", " elems) in
            let rs, s = run_hole_obs_stats src in
            assert_equal ~msg:"flat tuple hole count" ~printer:string_of_int d (List.length rs);
            List.iter (check_rebind_goal "flat tuple constrained holes" d) rs;
            assert_equal ~msg:"flat lookups" ~printer:string_of_int
              (2 * d) s.HoleObs.obs_coverage_lookups;
            assert_equal ~msg:"flat pass checks" ~printer:string_of_int
              d s.HoleObs.obs_coverage_pass_checks;
            assert_equal ~msg:"flat pair checks" ~printer:string_of_int
              (d * d) s.HoleObs.obs_coverage_pair_checks;
            assert_equal ~msg:"flat inserts" ~printer:string_of_int
              d s.HoleObs.obs_coverage_inserts;
            assert_equal ~msg:"flat removes" ~printer:string_of_int
              d s.HoleObs.obs_coverage_removes;
            assert_equal ~msg:"flat coverage ops" ~printer:string_of_int
              (d * d + 5 * d) (HoleObs.obs_coverage_ops s);
            s)
          widths in
      assert_linear_series "flat tuple constrained holes" "visit" 160
        (List.map (fun s -> s.HoleObs.obs_visits) flat_stats));
  "#662: fixed-hole rebinding tuples keep coverage ops linear" >:: (fun () ->
      let _, bare_s = run_hole_obs_stats "let f = fun u -> ?\n" in
      assert_bool "bare hole visits" (bare_s.HoleObs.obs_visits > 0);
      assert_equal ~msg:"bare hole coverage ops" ~printer:string_of_int
        0 (HoleObs.obs_coverage_ops bare_s);
      let _, single_s =
        run_hole_obs_stats
          "external let positive : ∀n[0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n\
           let f = fun u -> positive ?\n" in
      assert_equal ~msg:"single attach lookups" ~printer:string_of_int
        1 single_s.HoleObs.obs_coverage_lookups;
      assert_equal ~msg:"single attach pass checks" ~printer:string_of_int
        0 single_s.HoleObs.obs_coverage_pass_checks;
      assert_equal ~msg:"single attach pair checks" ~printer:string_of_int
        0 single_s.HoleObs.obs_coverage_pair_checks;
      assert_equal ~msg:"single attach inserts" ~printer:string_of_int
        0 single_s.HoleObs.obs_coverage_inserts;
      assert_equal ~msg:"single attach removes" ~printer:string_of_int
        0 single_s.HoleObs.obs_coverage_removes;
      let depths = [4; 8; 12; 16; 20] in
      let fixed_stats =
        List.map (fun d ->
            let rs, s =
              run_hole_obs_stats (rebind_tuples "let rec fresh = fun _ -> 0" d "(positive ?)") in
            assert_equal ~msg:"fixed-hole count" ~printer:string_of_int 1 (List.length rs);
            check_rebind_goal "fixed-hole rebinding" d (List.hd rs);
            assert_equal ~msg:"fixed-hole lookups" ~printer:string_of_int
              (d + 1) s.HoleObs.obs_coverage_lookups;
            assert_equal ~msg:"fixed-hole pass checks" ~printer:string_of_int
              d s.HoleObs.obs_coverage_pass_checks;
            assert_equal ~msg:"fixed-hole pair checks" ~printer:string_of_int
              d s.HoleObs.obs_coverage_pair_checks;
            assert_equal ~msg:"fixed-hole inserts" ~printer:string_of_int
              d s.HoleObs.obs_coverage_inserts;
            assert_equal ~msg:"fixed-hole removes" ~printer:string_of_int
              s.HoleObs.obs_coverage_inserts s.HoleObs.obs_coverage_removes;
            assert_equal ~msg:"fixed-hole coverage ops" ~printer:string_of_int
              (5 * d + 1) (HoleObs.obs_coverage_ops s);
            s)
          depths in
      assert_linear_series "fixed-hole rebinding" "visit" 180
        (List.map (fun s -> s.HoleObs.obs_visits) fixed_stats);
      assert_linear_series "fixed-hole rebinding" "coverage_ops" 40
        (List.map HoleObs.obs_coverage_ops fixed_stats));
  "#543: per-arm replay for match arms and refutable lets" >:: (fun () ->
      let run_reports src = fst (run_hole_obs_test src) in
      let assert_goal_reqs label ~goal ~reqs ?given r =
        assert_equal ~msg:(label ^ " status") Holes.Goal r.Holes.status;
        assert_equal ~msg:(label ^ " goal") ~printer:Fun.id goal (Holes.goal_str r);
        assert_equal ~msg:(label ^ " requires") ~printer:(String.concat "; ") reqs
          (Holes.atoms_str r.Holes.requires);
        Option.iter (fun expected_given ->
            assert_equal ~msg:(label ^ " given") ~printer:(String.concat "; ") expected_given
              (Holes.atoms_str r.Holes.given))
          given in
      let prelude = {hole|external let positive : ∀n[0 ≤ n]. Integer n → Bool = "fun _ -> true"
external let nonneg : ∀n[0 ≤ n]. Integer n → Integer n = "fun x -> x"
external let at_least : ∀n, m[m ≤ n]. Integer n → Integer m → Bool = "fun _ _ -> true"
external let clamp : ∀n, k[k = max (n, 0)]. Integer n → Integer k = "fun x -> max x 0"
datatype W : int
datacons Wrap : ∀n[0 ≤ n]. Integer n ⟶ W n
|hole} in
      let per_arm_src = prelude ^ {hole|let f_two_arms = fun u b -> positive (match b with True -> ? | False -> (let _ = nonneg u in ?))
let f_applied_lam_match = fun u b -> (fun x -> positive x) (match b with True -> ? | False -> u)
let f_refut_let = fun b -> positive (let True = b in ?)
let f_applied_lam_let = fun b -> (fun x -> positive x) (let True = b in ?)
let f_nested_match_let = fun u b c -> positive (match b with True -> (let True = c in ?) | False -> u)
let f_mixed_arm = fun u b c -> positive (match b with True -> (let _ = ? in let True = c in ?) | False -> u)
let f_ctor_match = fun b -> Wrap (match b with True -> ? | False -> ?)
let f_ctor_let = fun b -> Wrap (let True = b in ?)
let f_sibling_arg = fun u b -> at_least (match b with True -> ? | False -> u) (clamp u)
let f_lexical_match_cb = fun b -> let k = fun cb x -> cb x in match b with True -> k (fun z -> positive z) ? | False -> False
let f_lexical_let_cb = fun b -> let k = fun cb x -> cb x in let True = b in k (fun z -> positive z) ?
|hole} in
      let rs = run_reports per_arm_src in
      assert_equal ~printer:string_of_int 14 (List.length rs);
      assert_goal_reqs "f_two_arms[True]" ~goal:"Integer k" ~reqs:["0 ≤ k"] ~given:[] (List.nth rs 0);
      assert_goal_reqs "f_two_arms[False]" ~goal:"Integer k" ~reqs:["0 ≤ k"] ~given:["0 ≤ n"] (List.nth rs 1);
      assert_goal_reqs "f_applied_lam_match" ~goal:"Integer n" ~reqs:["0 ≤ n"] (List.nth rs 2);
      assert_goal_reqs "f_refut_let" ~goal:"Integer n" ~reqs:["0 ≤ n"] (List.nth rs 3);
      assert_goal_reqs "f_applied_lam_let" ~goal:"Integer n" ~reqs:["0 ≤ n"] (List.nth rs 4);
      assert_goal_reqs "f_nested_match_let" ~goal:"Integer n" ~reqs:["0 ≤ n"] (List.nth rs 5);
      assert_hole_unavail "f_mixed_arm[before refut let]" "unresolved branch" (List.nth rs 6);
      assert_goal_reqs "f_mixed_arm[inside refut let]" ~goal:"Integer n" ~reqs:["0 ≤ n"] (List.nth rs 7);
      assert_goal_reqs "f_ctor_match[True]" ~goal:"Integer n" ~reqs:["0 ≤ n"] (List.nth rs 8);
      assert_goal_reqs "f_ctor_match[False]" ~goal:"Integer n" ~reqs:["0 ≤ n"] (List.nth rs 9);
      assert_goal_reqs "f_ctor_let" ~goal:"Integer n" ~reqs:["0 ≤ n"] (List.nth rs 10);
      assert_goal_reqs "f_sibling_arg" ~goal:"Integer n" ~reqs:["k=max (n, 0)"; "k ≤ n"] (List.nth rs 11);
      assert_goal_reqs "f_lexical_match_cb" ~goal:"Integer n" ~reqs:["0 ≤ n"] (List.nth rs 12);
      assert_goal_reqs "f_lexical_let_cb" ~goal:"Integer n" ~reqs:["0 ≤ n"] (List.nth rs 13);
      (* Filling the per-arm holes with a value satisfying 0 <= n type-checks and runs. *)
      let filled = prelude ^ {hole|let f_fill_match = fun b -> positive (match b with True -> 0 | False -> 0)
let f_fill_let = fun b -> positive (let True = b in 0)
|hole} in
      let _, annot = infer_source filled in
      check_and_run annot;
      (* Soundness controls: caller-dependent closures and unresolved branches stay Unavailable. *)
      let unavail_src = prelude ^ {hole|let f_returned_caller_cb = fun u -> let run = fun b k -> let h = k 0 in match b with True -> h ? | False -> u in (run True (fun _ -> fun z -> u), run False (fun _ -> fun z -> nonneg u))
let f_bound_choice_lam = fun u -> let m = function k when u <= 10 -> k ? | _ -> u in (m (fun z -> u), m (fun z -> nonneg u))
let f_sibling_match = fun u b c -> at_least (match b with True -> ? | False -> u) (match c with True -> clamp u | False -> 0)
let f_head_match = fun u b -> (match b with True -> (fun z -> positive z) | False -> (fun z -> True)) (match b with True -> ? | False -> u)
let f_shadowed_arm = fun u b -> positive (match b with _ -> u | True -> ?)
let f_guard_in_call = fun u -> positive (match u with x when ? <= 10 -> u | _ -> 0)
let f_arm_abort = fun u b -> positive (match b with True -> (let _ = ? in runtime_failure "boom") | False -> u)
let f_caller_dep_let = fun b -> ((fun k -> k) (fun z -> positive z)) (let True = b in ?)
let f_caller_dep_match = fun u b -> ((fun k -> k) (fun z -> positive z)) (match b with True -> ? | False -> u)
datatype T_late
datacons A_late : T_late
let f_late_ctor = fun b -> (let A_late = b in (fun z -> positive z)) ?
datacons B_late : T_late
|hole} in
      let urs = run_reports unavail_src in
      assert_equal ~printer:string_of_int 10 (List.length urs);
      List.iteri (fun i r ->
          assert_hole_unavail (Printf.sprintf "soundness control %d" i) "unresolved branch" r)
        urs);
  "#543: bare constrained function callbacks report Unavailable" >:: (fun () ->
      let src = {hole|external let positive : ∀n[0 ≤ n]. Integer n → Bool = "fun _ -> true"
external let at_least : ∀n, m[m ≤ n]. Integer n → Integer m → Bool = "fun _ _ -> true"
external let clamp : ∀n, k[k = max (n, 0)]. Integer n → Integer k = "fun x -> max x 0"
external let invoke : ∀a, b. (a → b) → a → b = "fun f x -> f x"
datatype Box : type
datacons Box : ∀a. a ⟶ Box a
external let invoke_box : ∀n[n ≤ 10]. Box (Integer n → Bool) → Integer n → Bool = "fun (Box k) x -> k x"
external let make_box : ∀m, n[0 ≤ m]. Integer m → Box (Integer n → Bool) = "fun _ -> Box (fun x -> x = 0)"
external let use_str : ∀n[0 ≤ n]. String → Integer n → Bool = "fun _ _ -> true"
external let needs_bool : ∀n[0 ≤ n]. Bool → Integer n → Bool = "fun _ _ -> true"
let f_cb_bare = fun u -> let cb = fun k -> k ? in cb positive
let f_cb_partial = fun u -> let cb = fun k -> k ? in cb (at_least 0)
let f_let_bare = fun u -> let g = positive in g ?
let f_let_bare_tuple = fun u -> (0, (let g = positive in g ?))
let f_lam_bare = fun u -> (fun k -> k ?) positive
let f_lam_bare_tuple = fun u -> (0, (fun k -> k ?) positive)
let f_letrec_cb = fun u -> let rec pos : ∀n[0 ≤ n]. Integer n → Bool = fun x -> positive x in let cb = fun k -> k ? in cb pos
let f_letrec_caller = fun u -> let rec cb = fun k -> k ? in cb positive
let f_letrec_ap_bare = fun u -> let h = positive in let rec ap = fun f x -> f x in ap h ?
let f_letrec_cap_cb = fun u -> let cb = fun k -> let rec ap = fun x -> k x in ap ? in cb positive
let f_opaque_invoke_bare = fun u -> let h = positive in let rec ap = fun f x -> invoke f x in ap h ?
let f_opaque_invoke_direct = fun u -> let h = positive in invoke h ?
let f_opaque_invoke_box = fun u -> let boxed = Box positive in invoke_box boxed ?
let f_opaque_invoke_box_inline = fun u -> invoke_box (Box positive) ?
let f_letrec_ap_inline_pos = fun u -> let rec ap = fun f x -> f x in ap positive ?
let f_tuple_cb = fun u -> let cb = fun (k, _) -> k ? in cb (positive, 0)
let f_box_cb = fun u -> let Box k = Box positive in k ?
let f_tuple_id_cb = fun u -> let (id, _) = ((fun x -> x), 0) in let cb = fun k -> k ? in cb (id positive)
let f_tuple_lam_cb = fun u -> let cb = fun (k, _) -> k ? in cb ((fun z -> positive z), 0)
let f_box_lam_cb = fun u -> let Box k = Box (fun z -> positive z) in k ?
let f_tuple_ho_cb = fun u -> let (call, _) = ((fun f -> f positive), 0) in call (fun k -> k ?)
let f_letrec_ap_lam = fun u -> let rec ap = fun f x -> f x in ap (fun z -> positive z) ?
let f_letrec_cap_lam = fun u -> let cb = fun k -> let rec ap = fun x -> k x in ap ? in cb (fun z -> positive z)
let f_letrec_unbound_cap = fun k -> let rec ap = fun x -> k x in ap ?
let f_letrec_id_lam = fun u -> let rec id = fun x -> x in id (fun z -> positive z) ?
let f_opaque_box_param = fun k -> invoke_box (Box k) ?
let f_opaque_box_closure = fun u -> invoke_box (Box (fun x -> ?)) 0
let f_opaque_box_make = fun make -> let k = make 0 in invoke_box (Box k) ?
let f_opaque_make_box = fun u -> let b = make_box 0 in invoke_box b ?
let f_opaque_box_hole = fun u -> invoke_box (Box ?) ?
let f_letrec_alias_cycle = fun u -> let rec f = (let alias = f in alias) in f ?
let f_letrec_two_alias_cycle = fun u -> let rec f = (let rec g = f in g) in f ?
let f_param_cb = fun k -> k ?
let f_letrec_keep = fun u -> let rec keep = fun f x -> x in keep (fun z -> z) ?
let f_branch_int_arg = fun b -> let y = match b with True -> 0 | False -> 0 in at_least ? y
let f_cb_eta = fun u -> let cb = fun k -> k ? in cb (fun z -> positive z)
let f_inline_apply = fun u -> (fun f x -> f x) positive ?
let f_inline_apply_tuple = fun u -> (0, (fun f x -> f x) positive ?)
let f_ignored_bare = fun u -> (fun ignored -> ?) positive
let f_letrec_direct = fun u -> let rec pos : ∀n[0 ≤ n]. Integer n → Bool = fun x -> True in pos ?
let f_letrec_zero_arg = fun u -> let rec zero = fun x -> 0 in let y = zero 0 in at_least ? y
let f_sat_clamp_arg = fun u -> let x = clamp u in at_least ? x
let f_cap_literal = fun u -> let s = "ok" in let k = fun x -> use_str s ? in k 0
let f_sat_curried_bool = fun u -> let ok = at_least 0 0 in needs_bool ok ?
let f_letrec_tuple_outer_cb = fun u -> let rec sneaky = fun _ -> positive in let x = 0 in (x, let x = sneaky 0 in x ?)
|hole} in
      let rs, _ = run_hole_obs_test src in
      assert_equal ~printer:string_of_int 46 (List.length rs);
      List.iter (fun i ->
          assert_hole_unavail (Printf.sprintf "bare callback %d" i)
            "constrained function passed as a callback" (List.nth rs i))
        [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17];
      List.iter (fun (label, idx) ->
          assert_hole_unavail label "unresolved branch" (List.nth rs idx))
        [
          "destructured lambda callback", 18;
          "boxed lambda callback", 19;
          "destructured higher-order callback", 20;
          "letrec applying lambda callback", 21;
          "letrec capturing lambda callback", 22;
          "letrec capturing unbound callback", 23;
          "letrec returning lambda callback", 24;
          "boxed unknown callback parameter", 25;
          "boxed hole-bearing closure passed to external", 26;
          "boxed result of unknown call", 27;
          "saturated constrained external returning box", 28;
          "boxed callback hole (callback position)", 29;
          "boxed callback hole (integer position)", 30;
          "cyclic let rec alias terminates", 31;
          "two-binding cyclic let rec alias terminates", 32;
          "unknown parameter callback (loud)", 33;
          "letrec ignoring lambda callback (loud)", 34;
          "branch-result integer arg to constrained external (loud)", 35;
          "letrec returning positive in nested tuple", 45;
        ];
      List.iter (fun (label, idx, expected_goal, expected_reqs) ->
          let r = List.nth rs idx in
          assert_equal ~msg:(label ^ " status") Holes.Goal r.Holes.status;
          Option.iter (fun g ->
              assert_equal ~msg:(label ^ " goal") ~printer:Fun.id g (Holes.goal_str r))
            expected_goal;
          assert_equal ~msg:(label ^ " requires") ~printer:(String.concat "; ") expected_reqs
            (Holes.atoms_str r.Holes.requires))
        [
          "f_cb_eta", 36, Some "Integer n", ["0 ≤ n"];
          "f_inline_apply", 37, Some "Integer n", ["0 ≤ n"];
          "f_inline_apply_tuple", 38, Some "Integer n", ["0 ≤ n"];
          "f_ignored_bare", 39, None, [];
          "f_letrec_direct", 40, Some "Integer n", ["0 ≤ n"];
          "f_letrec_zero_arg", 41, Some "Integer n", ["0 ≤ n"];
          "f_sat_clamp_arg", 42, Some "Integer i", ["k ≤ i"];
          "f_cap_literal", 43, Some "Integer n", ["0 ≤ n"];
          "f_sat_curried_bool", 44, Some "Integer n", ["0 ≤ n"];
        ]);
  "#543: attachment targets through invoked local closures report Unavailable" >:: (fun () ->
      let src = {hole|external let positive : ∀n[0 ≤ n]. Integer n → Bool = "fun _ -> true"
external let invoke : ∀a, b. (a → b) → a → b = "fun f x -> f x"
datatype W : int
datacons Wrap : ∀n[0 ≤ n]. Integer n ⟶ W n
datatype Box : type
datacons Box : ∀a. a ⟶ Box a
let f_local_let = fun u -> positive (let g = fun x -> ? in g 0)
let f_outer_local = fun u -> let g = fun x -> ? in positive (g 0)
let f_cached_local = fun u -> let g = fun x -> ? in let _ = g 0 in positive (g 0)
let f_cached_chain = fun u -> let h2 = fun x -> ? in let h1 = fun x -> let _ = ? in h2 x in let _ = h1 0 in positive (h1 0)
let f_passed_local = fun u -> positive ((fun k -> k 0) (fun x -> ?))
let f_ctor_local = fun u -> Wrap (let g = fun x -> ? in g 0)
let f_letrec_local = fun u -> let rec g = fun x -> ? in positive (g 0)
let f_letrec_self = fun u -> let rec g = fun use -> let _ = use (fun x -> g (fun y -> True)) in ? in g (fun again -> positive (again 0))
let f_opaque_invoke_local = fun u -> let rec ap = fun f -> invoke f 0 in let g = fun x -> ? in positive (ap g)
let f_tuple_destruct = fun u -> let g = fun x -> ? in let (h, _) = (g, 0) in positive (h 0)
let f_box_destruct = fun u -> let g = fun x -> ? in let Box h = Box g in positive (h 0)
let f_tuple_ho_arg = fun u -> let (call, _) = ((fun f -> f 0), 0) in let g = fun x -> ? in positive (call g)
let f_inline_lam = fun u -> positive ((fun x -> ?) 0)
let f_uninvoked_local = fun u -> positive (let g = fun x -> ? in 0)
let f_uninvoked_letrec = fun u -> let rec g = fun x -> ? in positive 0
let f_uninvoked_destruct = fun u -> let g = fun x -> ? in let (h, y) = (g, 0) in positive y
let f_tuple_local = fun u -> let g = fun x -> positive ? in (g 0, g 0)
|hole} in
      let rs, _ = run_hole_obs_test src in
      assert_equal ~printer:string_of_int 18 (List.length rs);
      List.iter (fun i ->
          assert_hole_unavail (Printf.sprintf "invoked local closure %d" i)
            "invoked local closure" (List.nth rs i))
        [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12];
      assert_hole_unavail "f_uninvoked_destruct (loud)" "unresolved branch" (List.nth rs 16);
      List.iter (fun (label, idx, expected_goal, expected_reqs) ->
          let r = List.nth rs idx in
          assert_equal ~msg:(label ^ " status") Holes.Goal r.Holes.status;
          Option.iter (fun g ->
              assert_equal ~msg:(label ^ " goal") ~printer:Fun.id g (Holes.goal_str r))
            expected_goal;
          assert_equal ~msg:(label ^ " requires") ~printer:(String.concat "; ") expected_reqs
            (Holes.atoms_str r.Holes.requires))
        [
          "f_inline_lam", 13, Some "Integer n", ["0 ≤ n"];
          "f_uninvoked_local", 14, None, [];
          "f_uninvoked_letrec", 15, None, [];
          "f_tuple_local", 17, Some "Integer n", ["0 ≤ n"];
        ]);
  "#432 split: rotr with written scheme refutes Empty and opens Node" >:: (fun () ->
      let source = avl_before "let rotr" ^ {hole|let rotr :
   ∀k, n, a[k ≤ n + 3 ∧ n + 2 ≤ k ∧ 0 ≤ n].
   Avl (a, k) → a → Avl (a, n) → ∃i[k ≤ i ∧ i ≤ k + 1].Avl (a, i) =
  fun l x r ->
    ematch l with ?
|hole} in
      let expected = {hole|File "<src>", line 32, characters 18-19:
Hole in rotr : ∀k, n, a[k ≤ n + 3 ∧ n + 2 ≤ k ∧ 0 ≤ n]. Avl (a, k) → a → Avl (a, n) → ∃i[k ≤ i ∧ i ≤ k + 1].Avl (a, i)
  goal: ∃i[k ≤ i ∧ i ≤ k + 1].Avl (a, i)
  given: k ≤ n + 3 ∧ n + 2 ≤ k ∧ 0 ≤ n
  l : Avl (a, k)
  x : a
  r : Avl (a, n)
  split on Avl (a, k):
    | Empty -> assert false
    | Node (avl_1, x_1, avl_2, integer_1) -> ?
      goal: ∃i[k ≤ i ∧ i ≤ k + 1].Avl (a, i)
      given: i + 1 = k ∧ k ≤ n + 3 ∧ n + 2 ≤ k ∧ 0 ≤ n ∧ i=max (j, m) ∧ j ≤ m + 2 ∧ m ≤ j + 2 ∧ 0 ≤ m ∧ 0 ≤ j
      l : Avl (a, k)
      x : a
      r : Avl (a, n)
      avl_1 : Avl (a, j)
      x_1 : a
      avl_2 : Avl (a, m)
      integer_1 : Integer (i + 1)
  in scope:
    singleton : ∀a. a → Avl (a, 1)
    create : ∀k, n, a[k ≤ n + 2 ∧ 0 ≤ k ∧ n ≤ k + 2 ∧ 0 ≤ n]. Avl (a, k) → a → Avl (a, n) → ∃i[i=max (n + 1, k + 1)].Avl (a, i)
    height : ∀n, a. Avl (a, n) → Integer n
    compare : ∀a. a → a → LinOrder
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole} in
      assert_hole_report source expected);
  "#432 split: unwritten rotr inner ematch lr refutes Empty" >:: (fun () ->
      let source = replace_once
          ~sub:{hole|        ematch lr with
        | Empty -> assert false
        | Node (lrl, lrx, lrr, _) ->
          let l' = create ll lx lrl in
          let r' = create lrr x r in
          create l' lrx r'|hole}
          ~by:"        ematch lr with ?"
          (avl_before "let rotl") in
      assert_hole_report source {hole|File "<src>", line 36, characters 23-24:
Hole in rotr : ∀k, n, a[k ≤ n + 3 ∧ n + 1 ≤ k ∧ 0 ≤ n]. Avl (a, k) → a → Avl (a, n) → ∃i[i ≤ k + 1 ∧ n + 2 ≤ i ∧ k ≤ i].Avl (a, i)
  goal: ∃i[i ≤ k + 1 ∧ n + 2 ≤ i ∧ k ≤ i].Avl (a, i)
  given: k=max (i + 1, j + 1) ∧ 0 ≤ i ∧ 0 ≤ j ∧ j ≤ i + 2 ∧ i ≤ j + 2 ∧ i + 1 ≤ j
  l : Avl (a, k)
  x : a
  r : Avl (a, n)
  lr : Avl (a, j)
  lx : a
  ll : Avl (a, i)
  split on Avl (a, j):
    | Empty -> assert false
    | Node (avl_1, x_1, avl_2, integer_1) -> ?
      goal: ∃i[i ≤ k + 1 ∧ n + 2 ≤ i ∧ k ≤ i].Avl (a, i)
      given: m + 1 = j ∧ k=max (i + 1, j + 1) ∧ 0 ≤ i ∧ 0 ≤ j ∧ j ≤ i + 2 ∧ i ≤ j + 2 ∧ i + 1 ≤ j ∧ m=max (n1, k1) ∧ n1 ≤ k1 + 2 ∧ k1 ≤ n1 + 2 ∧ 0 ≤ k1 ∧ 0 ≤ n1
      l : Avl (a, k)
      x : a
      r : Avl (a, n)
      lr : Avl (a, j)
      lx : a
      ll : Avl (a, i)
      avl_1 : Avl (a, n1)
      x_1 : a
      avl_2 : Avl (a, k1)
      integer_1 : Integer (m + 1)
  in scope:
    singleton : ∀a. a → Avl (a, 1)
    create : ∀k, n, a[k ≤ n + 2 ∧ 0 ≤ k ∧ n ≤ k + 2 ∧ 0 ≤ n]. Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1)].Avl (a, i)
    height : ∀n, a. Avl (a, n) → Integer n
    compare : ∀a. a → a → LinOrder
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#432 split: height with written scheme opens both arms" >:: (fun () ->
      let source = avl_before "let height" ^
        "let height : ∀n, a. Avl (a, n) → Integer n = fun t -> match t with ?\n" in
      assert_hole_report source {hole|File "<src>", line 18, characters 71-72:
Hole in height : ∀n, a. Avl (a, n) → Integer n
  goal: Integer n
  t : Avl (a, n)
  split on Avl (a, n):
    | Empty -> ?
      goal: Integer n
      given: 0 = n
      t : Avl (a, n)
    | Node (avl_1, x_1, avl_2, integer_1) -> ?
      goal: Integer n
      given: k + 1 = n ∧ k=max (i, j) ∧ i ≤ j + 2 ∧ j ≤ i + 2 ∧ 0 ≤ j ∧ 0 ≤ i
      t : Avl (a, n)
      avl_1 : Avl (a, i)
      x_1 : a
      avl_2 : Avl (a, j)
      integer_1 : Integer (k + 1)
  in scope:
    compare : ∀a. a → a → LinOrder
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#432 split: opened package refutes impossible arm and pins JSON" >:: (fun () ->
      let source = {hole|datatype T : int
datacons A : ∀k[k = 0]. Integer k ⟶ T k
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
external let produce : Integer 0 → ∃k[1 ≤ k]. T k = "fun _ -> B 1"
let f x = let y = produce x in match y with ?
|hole} in
      assert_hole_report source {hole|File "<src>", line 5, characters 44-45:
Hole in f : ∀a. Integer 0 → a
  goal: any type
  given: 1 ≤ n
  x : Integer 0
  y : T n
  split on T n:
    | A _ -> assert false
    | B integer_1 -> ?
      goal: any type
      given: k = n ∧ 1 ≤ n ∧ 1 ≤ k
      x : Integer 0
      y : T n
      integer_1 : Integer k
  in scope:
    produce : Integer 0 → ∃k[1 ≤ k].T k
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole};
      let status, out, err, produced = run_hole_cli ~args:["-holes_json"] source in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_equal ~printer:(String.concat ", ") [] produced;
      assert_equal ~printer:Fun.id (incomplete_note 1) err;
      assert_equal ~printer:Fun.id {hole|{"file": "<src>", "holes": [{"start": {"line": 5, "col": 44, "offset": 224}, "end": {"line": 5, "col": 45, "offset": 225}, "item": "f", "scheme": "∀a. Integer 0 → a", "status": "goal", "goal": "a", "any_type": true, "given": ["1 ≤ n"], "requires": [], "variables": [{"name": "x", "type": "Integer 0", "local": true}, {"name": "y", "type": "T n", "local": true}, {"name": "produce", "type": "Integer 0 → ∃k[1 ≤ k].T k", "local": false}], "split": {"scrutinee": "T n", "reason": null, "arms": [{"pattern": "A _", "assert_false": true}, {"pattern": "B integer_1", "assert_false": false, "status": "goal", "goal": "a", "any_type": true, "given": ["k = n", "1 ≤ n", "1 ≤ k"], "requires": [], "variables": [{"name": "x", "type": "Integer 0", "local": true}, {"name": "y", "type": "T n", "local": true}, {"name": "integer_1", "type": "Integer k", "local": true}]}], "replacement": {"start": {"line": 5, "col": 31, "offset": 211}, "end": {"line": 5, "col": 45, "offset": 225}, "text": "(match y with | A _ -> assert false\n| B integer_1 -> ?)"}}}]}
|hole} out);
  "#432 split: type-indexed GADT refutes clash and polymorphic eval refines goal" >:: (fun () ->
      assert_hole_report {hole|datatype Expr : type
datacons EInt : Integer 0 ⟶ Expr (Integer 0)
datacons EBool : Bool ⟶ Expr Bool
let eval_bool : Expr Bool → Bool = fun e -> match e with ?
let eval : ∀a. Expr a → a = fun e -> match e with ?
|hole} {hole|File "<src>", line 4, characters 59-60:
Hole in eval_bool : Expr Bool → Bool
  goal: Bool
  e : Expr Bool
  split on Expr Bool:
    | EInt _ -> assert false
    | EBool bool_1 -> ?
      goal: Bool
      e : Expr Bool
      bool_1 : Bool
File "<src>", line 5, characters 54-55:
Hole in eval : ∀a. Expr a → a
  goal: a
  e : Expr a
  split on Expr a:
    | EInt integer_1 -> ?
      goal: Integer 0
      e : Expr (Integer 0)
      integer_1 : Integer 0
    | EBool bool_1 -> ?
      goal: Bool
      e : Expr Bool
      bool_1 : Bool
  in scope:
    eval_bool : Expr Bool → Bool
InvarGenT: 2 typed holes; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#432 split: order, lattice, and false-guarded constructors" >:: (fun () ->
      assert_hole_report {hole|order Lo <= Hi
lattice LA, LB
datatype Level : order
datacons Low : Level Lo
datacons High : Level Hi
let f_ord : Level Hi → Bool = fun x -> match x with ?
datatype LTag : lattice
datacons LTA : LTag LA
datacons LTB : LTag LB
let f_lat : LTag LA → Bool = fun x -> match x with ?
datatype BadC
datacons OkC : BadC
datacons DeadC : ∀a[false]. a ⟶ BadC
let f_cfalse : BadC → Bool = fun x -> match x with ?
|hole} {hole|File "<src>", line 6, characters 54-55:
Hole in f_ord : Level Hi → Bool
  goal: Bool
  x : Level Hi
  split on Level Hi:
    | Low -> assert false
    | High -> ?
      goal: Bool
      x : Level Hi
File "<src>", line 10, characters 53-54:
Hole in f_lat : LTag LA → Bool
  goal: Bool
  x : LTag LA
  split on LTag LA:
    | LTA -> ?
      goal: Bool
      x : LTag LA
    | LTB -> assert false
  in scope:
    f_ord : Level Hi → Bool
File "<src>", line 14, characters 53-54:
Hole in f_cfalse : BadC → Bool
  goal: Bool
  x : BadC
  split on BadC:
    | OkC -> ?
      goal: Bool
      x : BadC
    | DeadC _ -> assert false
  in scope:
    f_lat : LTag LA → Bool
    f_ord : Level Hi → Bool
InvarGenT: 3 typed holes; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#432 split: inferred scheme precondition refutes arm in body but not in test" >:: (fun () ->
      assert_hole_report {hole|datatype T : int
datacons Z : T 0
datacons Pos : ∀k[1 ≤ k]. Integer k ⟶ T k
external let need_pos : ∀k[1 ≤ k]. T k → Bool = "fun _ -> true"
external let any_t : ∀k. () → T k = "fun _ -> Z"
let rec g = fun b t ->
  if b then need_pos t else match t with ?
  test let u = any_t () in match u with ?
|hole} {hole|File "<src>", line 7, characters 41-42:
Hole in g : ∀n[1 ≤ n]. Bool → T n → Bool
  goal: Bool
  b : Bool
  t : T n
  split on T n:
    | Z -> assert false
    | Pos integer_1 -> ?
      goal: Bool
      given: k = n ∧ 1 ≤ k
      b : Bool
      t : T n
      integer_1 : Integer k
  in scope:
    g : ∀n[1 ≤ n]. Bool → T n → Bool
    any_t : ∀k. () → T k
    need_pos : ∀k[1 ≤ k]. T k → Bool
File "<src>", line 8, characters 40-41:
Hole in g : ∀n[1 ≤ n]. Bool → T n → Bool
  goal: Bool
  u : T k
  split on T k:
    | Z -> ?
      goal: Bool
      given: 0 = k
      u : T k
    | Pos integer_1 -> ?
      goal: Bool
      given: i = k ∧ 1 ≤ i
      u : T k
      integer_1 : Integer i
  in scope:
    g : ∀n[1 ≤ n]. Bool → T n → Bool
    any_t : ∀k. () → T k
    need_pos : ∀k[1 ≤ k]. T k → Bool
InvarGenT: 2 typed holes; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#432 split: call scrutinee, Bool, Tuple with collision avoidance, and constructor requires" >:: (fun () ->
      let source = avl_before "let create" ^ {hole|let cmp = fun x y -> match compare x y with ?
let tup : ∀a, b. (a, b) → a = fun x_1 -> match x_1 with ?
let unit_split : () → Bool = fun u -> match u with ?
let create :
   ∀k, n, a[k ≤ n + 2 ∧ 0 ≤ k ∧ n ≤ k + 2 ∧ 0 ≤ n].
   Bool → Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1)].Avl (a, i) =
  fun b l x r ->
    eif height l <= height r then Node (l, x, r, match b with ?)
    else Node (l, x, r, height l + 1)
|hole} in
      assert_hole_report source ({hole|File "<src>", line 22, characters 44-45:
Hole in cmp : ∀a, b. b → b → a
  goal: any type
  x : b
  y : b
  split on LinOrder:
    | LT -> ?
      goal: any type
      x : b
      y : b
    | EQ -> ?
      goal: any type
      x : b
      y : b
    | GT -> ?
      goal: any type
      x : b
      y : b
  in scope:
    height : ∀n, a. Avl (a, n) → Integer n
    compare : ∀a. a → a → LinOrder
File "<src>", line 23, characters 60-61:
Hole in tup : ∀a, b. (a, b) → a
  goal: a
  x_1 : (a, b)
  split on (a, b):
    | (x_2, x_3) -> ?
      goal: a
      x_1 : (a, b)
      x_2 : a
      x_3 : b
  in scope:
    cmp : ∀a, b. b → b → a
    height : ∀n, a. Avl (a, n) → Integer n
    compare : ∀a. a → a → LinOrder
File "<src>", line 24, characters 53-54:
Hole in unit_split : () → Bool
  goal: Bool
  u : ()
  split on ():
    | () -> ?
      goal: Bool
      u : ()
  in scope:
    tup : ∀a, b. (a, b) → a
    cmp : ∀a, b. b → b → a
    height : ∀n, a. Avl (a, n) → Integer n
    compare : ∀a. a → a → LinOrder
File "<src>", line 29, characters 62-63:
Hole in create : ∀k, n, a[k ≤ n + 2 ∧ 0 ≤ k ∧ n ≤ k + 2 ∧ 0 ≤ n]. Bool → Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1)].Avl (a, i)
  goal: Integer i
  given: k ≤ n + 2 ∧ 0 ≤ k ∧ n ≤ k + 2 ∧ 0 ≤ n ∧ k ≤ n
  requires: i=max (k + 1, n + 1)
  b : Bool
  l : Avl (a, k)
  x : a
  r : Avl (a, n)
  split on Bool:
    | True -> ?
      goal: Integer i
      given: k ≤ n + 2 ∧ 0 ≤ k ∧ n ≤ k + 2 ∧ 0 ≤ n ∧ k ≤ n
      requires: i=max (k + 1, n + 1)
      b : Bool
      l : Avl (a, k)
      x : a
      r : Avl (a, n)
    | False -> ?
      goal: Integer i
      given: k ≤ n + 2 ∧ 0 ≤ k ∧ n ≤ k + 2 ∧ 0 ≤ n ∧ k ≤ n
      requires: i=max (k + 1, n + 1)
      b : Bool
      l : Avl (a, k)
      x : a
      r : Avl (a, n)
  in scope:
    unit_split : () → Bool
    tup : ∀a, b. (a, b) → a
    cmp : ∀a, b. b → b → a
    height : ∀n, a. Avl (a, n) → Integer n
    compare : ∀a. a → a → LinOrder
InvarGenT: 4 typed holes; the program is incomplete, so it was not checked and no file was written.
|hole}));
  "#432 split: unsplittable types, primitive with constructor, later constructor, and empty datatype" >:: (fun () ->
      let source = {hole|datacons NZero : Integer 0
let f_int : Integer 0 → Bool = fun x -> match x with ?
external type Ext = "int"
datacons MkExt : Ext
let f_ext : Ext → Bool = fun x -> match x with ?
datatype Cargo : int
datacons Load : ∀n[0 ≤ n]. Integer n ⟶ Cargo n
let f_cargo : Cargo 0 → Bool = fun c -> match c with ?
datacons Owed : Cargo (-1)
datatype Void
let f_void : Void → Bool = fun v -> match v with ?
let f_free = fun x -> match x with ?
|hole} in
      assert_hole_report source {hole|File "<src>", line 2, characters 55-56:
Hole in f_int : Integer 0 → Bool
  goal: Bool
  x : Integer 0
  split on Integer 0: primitive type Integer cannot be split
File "<src>", line 5, characters 49-50:
Hole in f_ext : Ext → Bool
  goal: Bool
  x : Ext
  split on Ext: primitive type Ext cannot be split
  in scope:
    f_int : Integer 0 → Bool
File "<src>", line 8, characters 55-56:
Hole in f_cargo : Cargo 0 → Bool
  goal: Bool
  c : Cargo 0
  split on Cargo 0: datatype Cargo declares additional constructors later in the file
  in scope:
    f_ext : Ext → Bool
    f_int : Integer 0 → Bool
File "<src>", line 11, characters 51-52:
Hole in f_void : Void → Bool
  goal: Bool
  v : Void
  split on Void: datatype Void has no constructors
  in scope:
    f_cargo : Cargo 0 → Bool
    f_ext : Ext → Bool
    f_int : Integer 0 → Bool
File "<src>", line 12, characters 35-36:
Hole in f_free : ∀a, b. b → a
  goal: any type
  x : b
  split on b: the scrutinee's type is not determined
  in scope:
    f_void : Void → Bool
    f_cargo : Cargo 0 → Bool
    f_ext : Ext → Bool
    f_int : Integer 0 → Bool
InvarGenT: 5 typed holes; the program is incomplete, so it was not checked and no file was written.
|hole};
      (* None of these unsplittable splits emits a replacement. *)
      let status, out, _, _ = run_hole_cli ~args:["-holes_json"] source in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_bool out (not (contains out "\"text\":")));
  "#432 split: ordinary ematch hole unchanged, unwritten ematch split, skipped, unsolved, and nested hole" >:: (fun () ->
      assert_hole_report {hole|datatype LinOrder
datacons LT : LinOrder
datacons EQ : LinOrder
datacons GT : LinOrder
external let compare : ∀a. a → a → LinOrder = "fun _ _ -> EQ"
datatype Z : int
datacons Z0 : Z 0
datacons Z1 : ∀k[1 ≤ k]. Integer k ⟶ Z k
let ematch_plain = fun x y -> ematch compare x y with | LT -> ? | EQ -> True | GT -> False
let ematch_split = fun x y -> ematch compare x y with ?
let skipped : Z 0 → Bool → Integer 0 = fun z b ->
  match z with | Z0 -> 0 | Z1 _ -> let y = assert false in match b with ?
let both = fun x -> match ? with ?
|hole} {hole|File "<src>", line 9, characters 62-63:
Hole in ematch_plain : ∀a. a → a → ∃.Bool
  goal: ∃.Bool
  x : a
  y : a
  in scope:
    compare : ∀a. a → a → LinOrder
File "<src>", line 10, characters 54-55:
Hole in ematch_split : ∀a, b. b → b → a
  goal: any type
  x : b
  y : b
  split on LinOrder:
    | LT -> ?
      goal: any type
      x : b
      y : b
    | EQ -> ?
      goal: any type
      x : b
      y : b
    | GT -> ?
      goal: any type
      x : b
      y : b
  in scope:
    ematch_plain : ∀a. a → a → ∃.Bool
    compare : ∀a. a → a → LinOrder
File "<src>", line 12, characters 72-73:
Hole in skipped
  goal: unreached: typing skipped this code
File "<src>", line 13, characters 26-27:
Hole in both : ∀a, b. a → b
  goal: any type
  x : a
  in scope:
    skipped : Z 0 → Bool → Integer 0
    ematch_split : ∀a, b. b → b → a
    ematch_plain : ∀a. a → a → ∃.Bool
    compare : ∀a. a → a → LinOrder
File "<src>", line 13, characters 33-34:
Hole in both : ∀a, b. a → b
  goal: any type
  x : a
  split on c: the scrutinee's type is not determined
  in scope:
    skipped : Z 0 → Bool → Integer 0
    ematch_split : ∀a, b. b → b → a
    ematch_plain : ∀a. a → a → ∃.Bool
    compare : ∀a. a → a → LinOrder
InvarGenT: 5 typed holes; the program is incomplete, so it was not checked and no file was written.
|hole};
      let status, out, _, produced = run_hole_cli {hole|let f = fun b -> (match b with ?, missing)
|hole} in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 2) status;
      assert_equal ~printer:(String.concat ", ") [] produced;
      assert_bool out (contains out "goal: unsolved: inference did not finish this definition"
                       && contains out "Undefined variable missing"));
  "#432 split: round-trip replacement on package, written rotr with comment, and nested outer match" >:: (fun () ->
      let apply_split source =
        Terms.reset_state ();
        Infer.reset_state ();
        let reports = ref [] in
        ignore (infer_program ~check:false
                  ~on_holes:(fun rs -> reports := rs @ !reports)
                  (InvarGenT.parse (Lexing.from_string source)));
        let split_r = match List.filter (fun r -> r.Holes.split <> None) !reports with
          | [r] -> r
          | rs -> assert_failure (Printf.sprintf "expected 1 split report, got %d" (List.length rs)) in
        match Holes.split_replacement ~source split_r with
        | None -> assert_failure "expected a split replacement"
        | Some rep ->
          let beg = rep.Holes.rep_start.Lexing.pos_cnum in
          let end_ = rep.Holes.rep_end.Lexing.pos_cnum in
          String.sub source 0 beg ^ rep.Holes.rep_text ^
          String.sub source end_ (String.length source - end_) in
      (* 1. Package fixture round trip. *)
      let pkg_src = {hole|datatype T : int
datacons A : ∀k[k = 0]. Integer k ⟶ T k
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
external let produce : Integer 0 → ∃k[1 ≤ k]. T k = "fun _ -> B 1"
let f x = let y = produce x in match y with ?
|hole} in
      let pkg_spliced = apply_split pkg_src in
      let pkg_filled = replace_once ~sub:"| B integer_1 -> ?"
          ~by:"| B integer_1 -> if 1 <= integer_1 then True else assert false" pkg_spliced in
      let _, pkg_annot = infer_source pkg_filled in
      check_and_run pkg_annot;
      (* 2. Written rotr with comment inside scrutinee preserved. *)
      let rotr_src = avl_before "let rotr" ^ {hole|let rotr :
   ∀k, n, a[k ≤ n + 3 ∧ n + 2 ≤ k ∧ 0 ≤ n].
   Avl (a, k) → a → Avl (a, n) → ∃i[k ≤ i ∧ i ≤ k + 1].Avl (a, i) =
  fun l x r ->
    ematch (* tree *) l with ?
|hole} in
      let rotr_spliced = apply_split rotr_src in
      assert_bool ("comment lost in replacement:\n" ^ rotr_spliced)
        (contains rotr_spliced "(* tree *)");
      assert_bool ("Empty arm missing:\n" ^ rotr_spliced)
        (contains rotr_spliced "| Empty -> assert false");
      let rotr_filled = replace_once
          ~sub:"| Node (avl_1, x_1, avl_2, integer_1) -> ?"
          ~by:{hole|| Node (avl_1, x_1, avl_2, integer_1) ->
      eif height avl_2 <= height avl_1 then
        let r' = create avl_2 x r in
        create avl_1 x_1 r'
      else
        ematch avl_2 with
        | Empty -> assert false
        | Node (lrl, lrx, lrr, _) ->
          let l' = create avl_1 x_1 lrl in
          let r' = create lrr x r in
          create l' lrx r'|hole}
          rotr_spliced in
      let rotr_sigs, rotr_annot = infer_source rotr_filled in
      let actual = Format.asprintf "%a" Terms.pr_typscheme (List.assoc "rotr" rotr_sigs) in
      let expected =
        "∀k, n, a[k ≤ n + 3 ∧ n + 2 ≤ k ∧ 0 ≤ n]. Avl (a, k) → a → \
         Avl (a, n) → ∃i[k ≤ i ∧ i ≤ k + 1].Avl (a, i)" in
      assert_bool (Printf.sprintf "expected %s, got %s" expected actual)
        (signature_tokens expected = signature_tokens actual);
      check_and_run rotr_annot;
      (* 3. Nested split in a non-final arm of an outer match: outer arm stays outside. *)
      let nested_src = {hole|datatype Outer
datacons X : Outer
datacons Y : Outer
let f : Outer → Bool → Integer 0 = fun a b ->
  match a with
  | X -> match b with ?
  | Y -> 0
|hole} in
      let nested_spliced = apply_split nested_src in
      Terms.reset_state ();
      let parsed_nested = InvarGenT.parse (Lexing.from_string nested_spliced) in
      let outer_arm_count = List.find_map (function
          | Terms.LetVal (_, Terms.PVar ("f", _),
              Terms.Lam (_, [_, _, Terms.Lam (_, [_, _, Terms.App (Terms.Lam (_, cls, _), _, _)], _)], _),
              _, _) -> Some (List.length cls)
          | _ -> None) parsed_nested in
      assert_equal ~printer:(function None -> "None" | Some n -> string_of_int n)
        (Some 2) outer_arm_count;
      let nested_filled =
        replace_once ~sub:"| False -> ?" ~by:"| False -> 0"
          (replace_once ~sub:"| True -> ?" ~by:"| True -> 0" nested_spliced) in
      let _, nested_annot = infer_source nested_filled in
      check_and_run nested_annot;
      (* 4. False-guarded constructor round trip through the CLI. *)
      let deadc_src = {hole|datatype BadC
datacons OkC : BadC
datacons DeadC : ∀a[false]. a ⟶ BadC
let f_cfalse : BadC → Bool = fun x -> match x with ?
|hole} in
      let deadc_spliced = apply_split deadc_src in
      let deadc_filled = replace_once ~sub:"| OkC -> ?" ~by:"| OkC -> True" deadc_spliced in
      let _, deadc_annot = infer_source deadc_filled in
      check_and_run deadc_annot;
      let status, _, _, _ =
        run_hole_cli ~args:["-no_ml"; "-no_sig"] deadc_filled in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 0) status);
  "#432 split: unannotated top-level call, packaged scrutinee, and ordinary assertion budget" >:: (fun () ->
      assert_hole_report {hole|external let read_bool : () → Bool = "fun () -> true"
let r = match read_bool () with ?
|hole} {hole|File "<src>", line 2, characters 32-33:
Hole in r : ∀a. a
  goal: any type
  split on Bool:
    | True -> ?
      goal: any type
    | False -> ?
      goal: any type
  in scope:
    read_bool : () → Bool
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole};
      (* Completed non-value call binding still enforces the value restriction (#261). *)
      let completed_nonval = {hole|external let read_bool : () → Bool = "fun () -> true"
let r = match read_bool () with | True -> (fun x -> x) | False -> (fun x -> x)
|hole} in
      let status, out, _, _ = run_hole_cli completed_nonval in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 2) status;
      assert_bool out (contains out "not a value");
      (* A plain Fill hole in a non-value call still hits #261, unchanged from stage 1. *)
      let plain_nonval = "let id x = x\nlet r = id ?\n" in
      let status, out, _, _ = run_hole_cli plain_nonval in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 2) status;
      assert_bool out (contains out "goal: unsolved" && contains out "not a value");
      let pkg_direct = {hole|datatype T : int
datacons A : ∀k[k = 0]. Integer k ⟶ T k
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
external let produce : Integer 0 → ∃k[1 ≤ k]. T k = "fun _ -> B 1"
let f x = match produce x with ?
|hole} in
      assert_hole_report pkg_direct {hole|File "<src>", line 5, characters 31-32:
Hole in f : ∀a. Integer 0 → a
  goal: any type
  x : Integer 0
  split on ∃k[1 ≤ k].T k: cannot split on an existential type; open it with let first
  in scope:
    produce : Integer 0 → ∃k[1 ≤ k].T k
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole};
      let status, out, _, _ = run_hole_cli ~args:["-holes_json"] pkg_direct in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_bool out (contains out "\"replacement\": null");
      (* Ordinary assertion checks keep the unbounded first numeric pass even when
         [-num_search_rows] is 0, while bounded split checks treat the limit conservatively. *)
      let n = Defs.VNam (Defs.Int_sort, "n") in
      let cnj = [
        Terms.A (Terms.Num_atom (NumDefs.Leq (NumDefs.Cst (1, 1), NumDefs.Lin (1, 1, n), Defs.dummy_loc)));
        Terms.A (Terms.Num_atom (NumDefs.Leq (NumDefs.Lin (1, 1, n), NumDefs.Cst (0, 1), Defs.dummy_loc)));
      ] in
      let saved = !GuardBudget.search_max_rows in
      Fun.protect ~finally:(fun () -> GuardBudget.search_max_rows := saved) (fun () ->
          GuardBudget.search_max_rows := 0;
          assert_equal ~msg:"unbounded base refutes under 0-row limit" (Error ())
            (Infer.check_conjunction_sat ~check_cfalse:true ~bound_base:false Defs.empty_q cnj);
          assert_bool "bounded split check is conservative under 0-row limit"
            (Result.is_ok
               (Infer.check_conjunction_sat ~check_cfalse:true ~bound_base:true Defs.empty_q cnj)));
      (* Open-arm requires filtering also respects [!GuardBudget.search_max_rows]: when
         the row budget drops to 0 right before reporting, it retains [requires]
         instead of running unbounded. *)
      let req_src = {hole|datatype Pos : int
datacons MkPos : ∀k[0 ≤ k]. Integer k ⟶ Pos k
let f : ∀n[0 ≤ n]. Bool → Integer n → Pos n = fun b x -> MkPos (match b with ?)
|hole} in
      let run_req_hole ~report_rows src =
        let saved = !GuardBudget.search_max_rows in
        Fun.protect ~finally:(fun () -> GuardBudget.search_max_rows := saved) (fun () ->
            Terms.reset_state ();
            Infer.reset_state ();
            let reports = ref [] in
            let accept items =
              if List.exists (function Terms.ILetVal _ | Terms.ILetRecVal _ -> true | _ -> false) items then
                GuardBudget.search_max_rows := report_rows;
              Proposer.Accepted in
            ignore (infer_program ~check:false ~accept
                      ~on_holes:(fun rs -> reports := rs @ !reports)
                      (InvarGenT.parse (Lexing.from_string src)));
            !reports) in
      let run_req_split ~report_rows =
        match run_req_hole ~report_rows req_src with
        | [{ Holes.requires = outer_req;
             split = Some { Holes.arms = [_, Holes.Open arm1; _, Holes.Open arm2]; _ }; _ }] ->
          outer_req, arm1.Holes.requires, arm2.Holes.requires
        | _ -> assert_failure "expected a two-arm Bool split" in
      let outer_ok, arm1_ok, arm2_ok = run_req_split ~report_rows:8192 in
      assert_equal ~msg:"outer split drops implied requirement with normal budget" [] outer_ok;
      assert_equal ~msg:"first arm drops implied requirement with normal budget" [] arm1_ok;
      assert_equal ~msg:"second arm drops implied requirement with normal budget" [] arm2_ok;
      let outer_zero, arm1_zero, arm2_zero = run_req_split ~report_rows:0 in
      assert_bool "outer split retains requirement when report-time row budget is 0"
        (outer_zero <> []);
      assert_bool "first arm retains requirement when report-time row budget is 0"
        (arm1_zero <> []);
      assert_bool "second arm retains requirement when report-time row budget is 0"
        (arm2_zero <> []);
      (* A plain Fill hole must not inherit the split's row budget. *)
      let plain_req_src = {hole|datatype Pos : int
datacons MkPos : ∀k[0 ≤ k]. Integer k ⟶ Pos k
let f : ∀n[0 ≤ n]. Bool → Integer n → Pos n = fun b x -> MkPos (match b with | _ -> ?)
|hole} in
      (match run_req_hole ~report_rows:0 plain_req_src with
       | [r] ->
         assert_equal ~msg:"plain hole drops implied requirement even under 0-row split budget"
           [] r.Holes.requires
       | _ -> assert_failure "expected one plain hole report"));
  "#432 split: built-ins and singleton Tuple" >:: (fun () ->
      (* User constructor named Tuple is refused at parse time (#540). *)
      let user_tuple_src = {hole|datatype T
datacons Tuple : T
let f : T → Bool = fun t -> match t with ?
|hole} in
      Terms.reset_state ();
      Infer.reset_state ();
      (match InvarGenT.parse (Lexing.from_string user_tuple_src) with
       | _ -> assert_failure "expected datacons Tuple : T to be refused"
       | exception Defs.Report_toplevel (msg, Some loc) ->
         assert_equal ~printer:Fun.id
           "Cannot declare constructor Tuple: Tuple is the built-in tuple constructor" msg;
         assert_equal ~printer:string_of_int 2 loc.Defs.beg_pos.Lexing.pos_lnum;
         assert_equal ~printer:string_of_int 9
           (loc.Defs.beg_pos.Lexing.pos_cnum - loc.Defs.beg_pos.Lexing.pos_bol);
         assert_equal ~printer:string_of_int 14
           (loc.Defs.end_pos.Lexing.pos_cnum - loc.Defs.end_pos.Lexing.pos_bol)
       | exception Defs.Report_toplevel (msg, None) ->
         assert_failure ("expected located Tuple refusal, got: " ^ msg));
      let refuse = TestFixtures.assert_constructor_refused in
      refuse ~first:2 ~line:4 "K" {hole|datatype A
datacons K : Bool * Bool ⟶ A
datatype B
datacons K : Bool ⟶ B
let f : B → Bool = fun b -> match b with ?
|hole};
      refuse ~line:2 "True" {hole|datatype T
datacons True : T
let f : T → Bool = fun t -> match t with ?
|hole};
      refuse ~line:2 "True" {hole|datatype Shade
datacons True : Shade
let f : Bool → Bool = fun b -> match b with ?
|hole};
      refuse ~first:2 ~line:4 "K" {hole|datatype T
datacons K : T
let f : T → Bool = fun x -> match x with ?
datacons K : Bool ⟶ T
|hole};
      refuse ~first:2 ~line:3 "K" {hole|datatype T
datacons K : T
datacons K : Bool ⟶ T
let f : T → Bool = fun x -> match x with ?
|hole};
      (* Custom constructors on Bool or Tuple, and singleton Tuple Bool. *)
      let custom_and_single = {hole|datacons Maybe : Bool
let f : Bool → Bool = fun b -> match b with ?
datacons Other : ()
let g : () → Bool = fun u -> match u with ?
let h : Tuple Bool → Bool = fun t -> match t with ?
|hole} in
      assert_hole_report custom_and_single {hole|File "<src>", line 2, characters 46-47:
Hole in f : Bool → Bool
  goal: Bool
  b : Bool
  split on Bool: built-in type Bool has custom constructors
File "<src>", line 4, characters 44-45:
Hole in g : () → Bool
  goal: Bool
  u : ()
  split on (): built-in type Tuple has custom constructors
  in scope:
    f : Bool → Bool
File "<src>", line 5, characters 52-53:
Hole in h : (Bool) → Bool
  goal: Bool
  t : (Bool)
  split on (Bool): built-in type Tuple has custom constructors
  in scope:
    g : () → Bool
    f : Bool → Bool
InvarGenT: 3 typed holes; the program is incomplete, so it was not checked and no file was written.
|hole};
      assert_hole_report "let h : Tuple Bool → Bool = fun t -> match t with ?\n" {hole|File "<src>", line 1, characters 52-53:
Hole in h : (Bool) → Bool
  goal: Bool
  t : (Bool)
  split on (Bool): singleton tuple type Tuple cannot be split
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#540: split on Bool with a later datatype" >:: (fun () ->
      let later_true_src = {hole|let f : Bool → Bool = fun b -> match b with ?
datatype Shade
datacons True : Shade
let g : Shade → Shade = fun s -> match s with | True -> True
|hole} in
      TestFixtures.assert_constructor_refused ~line:3 "True" later_true_src;
      let later_true_src = TestFixtures.replace_all later_true_src ~sub:"True" ~by:"Light" in
      assert_hole_report later_true_src {hole|File "<src>", line 1, characters 46-47:
Hole in f : Bool → Bool
  goal: Bool
  b : Bool
  split on Bool:
    | True -> ?
      goal: Bool
      b : Bool
    | False -> ?
      goal: Bool
      b : Bool
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole};
      assert_available_split_cli ~expected_patterns:["True"; "False"]
        ~fills:["| True -> ?", "| True -> False"; "| False -> ?", "| False -> True"]
        later_true_src);
  "#540: split on binary K after a unary constructor" >:: (fun () ->
      let earlier_unary_src = {hole|datatype A
datacons K : Bool ⟶ A
datatype B
datacons K : Bool * Bool ⟶ B
let f : B → Bool = fun b -> match b with ?
|hole} in
      TestFixtures.assert_constructor_refused ~first:2 ~line:4 "K" earlier_unary_src;
      let earlier_unary_src = replace_once ~sub:"K" ~by:"Single" earlier_unary_src in
      assert_hole_report earlier_unary_src {hole|File "<src>", line 5, characters 43-44:
Hole in f : B → Bool
  goal: Bool
  b : B
  split on B:
    | K (bool_1, bool_2) -> ?
      goal: Bool
      b : B
      bool_1 : Bool
      bool_2 : Bool
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole};
      assert_available_split_cli ~expected_patterns:["K (bool_1, bool_2)"]
        ~fills:["| K (bool_1, bool_2) -> ?", "| K (bool_1, bool_2) -> bool_1"]
        earlier_unary_src);
  "#540: pre-declaration constructor use fails in unchecked inference and mockup" >:: (fun () ->
      Terms.reset_state ();
      Infer.reset_state ();
      let forward_src = "let f = fun x -> match x with | Late -> True\ndatatype D\ndatacons Late : D\n" in
      let forward_parsed = InvarGenT.parse (Lexing.from_string forward_src) in
      (match infer_program ~check:false forward_parsed with
       | _ -> assert_failure "expected pre-declaration constructor Late to fail inference"
       | exception Defs.Report_toplevel (msg, Some loc) ->
         assert_equal ~printer:Fun.id "Undefined constructor Late" msg;
         assert_equal ~printer:string_of_int 1 loc.Defs.beg_pos.Lexing.pos_lnum
       | exception Defs.Report_toplevel (msg, None) ->
         assert_failure ("expected located undefined constructor error, got: " ^ msg));
      Terms.reset_state ();
      Infer.reset_state ();
      let forward_prog = Infer.normalize_program (InvarGenT.parse (Lexing.from_string forward_src)) in
      (match Infer.infer_prog_mockup forward_prog with
       | _ -> assert_failure "expected infer_prog_mockup to refuse pre-declaration Late"
       | exception Defs.Report_toplevel (msg, _) ->
         assert_equal ~printer:Fun.id "Undefined constructor Late" msg));
  "#592: CLI shows both constructor declarations before writing files" >:: (fun () ->
      let status, out, _, files = run_hole_cli
          "datatype T\ndatacons K : T\n\ndatacons K : T\n" in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 2) status;
      assert_equal ~printer:(String.concat ", ") [] files;
      assert_bool out (contains out "File \"<src>\", line 4, characters 9-10:");
      assert_bool out (contains out TestFixtures.duplicate_k));
  "#592: redeclarations in order, arity, forward and embedded OCaml examples" >:: (fun () ->
      let refuse = TestFixtures.assert_constructor_refused in
      refuse ~line:3 "True" {|let f : Bool → Bool = fun b -> match b with | True -> False | False -> True
datatype Shade
datacons True : Shade
let g : Shade → Shade = fun s -> match s with | True -> True
|};
      refuse ~first:3 ~line:6 "K" {|order A <= B
datatype D : order
datacons K : ∀o, p[p <= A && o <= p]. D o
let f : D A = K
datatype E : order
datacons K : ∀o[B <= o]. E o
let g : E B = K
|};
      refuse ~first:2 ~line:6 "K" {|datatype A
datacons K : Bool ⟶ A
let mk_a : A = K True
let get_a : A → Bool = fun a -> match a with | K x -> x
datatype B
datacons K : Bool * Bool ⟶ B
let mk_b : B = K (True, False)
let get_b : B → Bool = fun b -> match b with | K (x1, x2) -> x1
let pair_fst : (Bool, Bool) → Bool = fun (x1, x2) -> x1
|};
      refuse ~first:4 ~line:8 "K" {|datatype A : type * type
datatype B : type * type
datacons Unique : ∀a, b. a * b ⟶ A (a, b)
datacons K : ∀a. a ⟶ A (a, Bool)
external let ok_ext : Bool = "let _ = K true in true"
let ok : Bool = let _ = K True in True
let get_u : A (Bool, Bool) → Bool = fun a -> match a with | Unique (x, _) -> x | K x -> x
datacons K : ∀a, b. a * b ⟶ B (a, b)
external let ext_b : B (Bool, Bool) = "K (true, false)"
let mk_b : B (Bool, Bool) = K (True, False)
|};
      refuse ~first:2 ~line:5 "K" {|datatype T
datacons K : T
external let early : T = "K"
let t0 : T = K
datacons K : Bool ⟶ T
let t1 : T = K True
external let t2 : T = "K false"
let f : T → Bool = fun t -> match t with | K x -> x | _ -> False
|};
      refuse ~first:2 ~line:5 "K" {|datatype U
datacons K : U
external let u_early : U = "K"
let u0 : U = K
datacons K : U
let u1 : U = K
external let u_late : U = "K"
|};
      refuse ~line:1 "True" {|datacons True : Bool
datacons False : Bool
let x : Bool = True
let flip : Bool → Bool = fun b -> match b with | True -> False | False -> True
|};
      refuse ~first:1 ~line:6 "K" {|datacons K : A
external let early_a : A = "K"
datatype A
datatype B
external let still_a : A = "K"
datacons K : B
external let now_b : B = "K"
let match_b : B → Bool = fun b -> match b with | K -> True
|};
      refuse ~first:1 ~line:3 "K" {|datacons K : Helper ⟶ T
datatype T
datacons K : T
datatype Helper
datacons H : Helper
let t0 : T = K
external let ext_t : T = "K"
|};
      refuse ~first:1 ~line:2 "K" {|datacons K : Bool
datacons K : Bool
let b0 : Bool = K
external let ext_b : Bool = "K"
|};
      refuse ~first:3 ~line:5 "K" {|datatype A
datatype B
datacons K : A
datacons L : A
datacons K : B
let mid : (B, A) = (K, L)
datacons L : B
|};
      refuse ~first:3 ~line:5 "K" {|datatype A
datatype B
datacons K : A
datacons L : A
datacons K : B
datacons L : B
|};
      refuse ~first:4 ~line:6 "Some" {|datatype A
datatype B
external let ok : Bool = "let _ = Some true in true"
datacons Some : A
external let ext_a : A = "Some"
datacons Some : B
external let ext_b : B = "Some"
|};
      refuse ~first:3 ~line:6 "Some" {|datatype A
external type B = "Some of bool"
datacons Some : Bool ⟶ B
datacons K : A
external let b : B = "let v = Some true in v"
datacons Some : A
external let a_some : A = "Some"
|};
      refuse ~first:2 ~line:6 "K" {|datatype A
datacons K : A
external type B = "K of bool"
external let b : B = "K true"
datatype C
datacons K : C
external let c0 : C = "K"
|};
      refuse ~first:2 ~line:6 "K" {|datatype A
datacons K : B ⟶ A
external type B = "X"
datacons X : B
datatype C
datacons K : C
let b : B = X
|};
      refuse ~first:2 ~line:6 "K" {|datatype A
datacons K : B ⟶ A
datacons X : A
external type B = "X of bool"
datatype C
datacons K : C
external let b : B = "let v = X true in v"
|});
  "#540: replay, order witnesses, arities and closed variants" >:: (fun () ->
      Terms.reset_state ();
      Infer.reset_state ();
      let source = {|
let f : Bool → Bool = fun b -> match b with | True -> False | False -> True
datatype Shade
datacons Light : Shade
let g : Shade → Shade = fun s -> match s with | Light -> Light
|} in
      let prog = Infer.normalize_program (InvarGenT.parse (Lexing.from_string source)) in
      let check_excluded check_only = selected_solve check_only in
      let solver = check_excluded [] in
      let _, annot = InvarGenT.infer ~check:true ~check_excluded ~solver prog in
      ignore (InvarGenT.infer ~check:true ~check_excluded ~solver prog);
      ignore (Infer.infer_prog_mockup prog);
      ignore (compile_exported_ml
                ~run_suffix:"let () = assert (not (f true)); assert (f false); assert (g Light = Light)"
                annot);
      ignore (infer_source ~check:true {|
order A <= B
datatype D : order
datacons K : ∀o, p[p <= A && o <= p]. D o
let f : D A = K
datatype E : order
datacons L : ∀o[B <= o]. E o
let g : E B = L
|});
      let _, arity_annot = infer_source ~check:true {|
datatype A
datacons K : Bool ⟶ A
let mk_a : A = K True
let get_a : A → Bool = fun a -> match a with | K x -> x
datatype B
datacons Pair : Bool * Bool ⟶ B
let mk_b : B = Pair (True, False)
let get_b : B → Bool = fun b -> match b with | Pair (x1, x2) -> x1
let pair_fst : (Bool, Bool) → Bool = fun (x1, x2) -> x1
|} in
      let arity_ml =
        compile_exported_ml
          ~ocamlc_flags:"-w +8-25 -warn-error +8"
          ~run_suffix:"let () = assert (get_a mk_a = true); assert (get_b mk_b = true); assert (pair_fst (true, false) = true)"
          arity_annot in
      assert_bool ("get_a must not be erased to assert false:\n" ^ arity_ml)
        (not (contains arity_ml "assert false"));
      let _, upfront_annot = infer_source ~check:true {|
datatype A : type * type
datatype B : type * type
datacons Unique : ∀a, b. a * b ⟶ A (a, b)
datacons K : ∀a. a ⟶ A (a, Bool)
external let ok_ext : Bool = "let _ = K true in true"
let ok : Bool = let _ = K True in True
let get_u : A (Bool, Bool) → Bool = fun a -> match a with | Unique (x, _) -> x | K x -> x
datacons Pair : ∀a, b. a * b ⟶ B (a, b)
external let ext_b : B (Bool, Bool) = "Pair (true, false)"
let mk_b : B (Bool, Bool) = Pair (True, False)
|} in
      let upfront_ml =
        compile_exported_ml
          ~ocamlc_flags:"-w +8-25 -warn-error +8"
          ~run_suffix:"let () = assert (ok_ext = true); assert (ok = true); assert (ext_b = mk_b); assert (get_u (Unique (true, false)) = true)"
          upfront_annot in
      let client_dir = Filename.temp_dir "invargent_ext_client_" "" in
      Fun.protect ~finally:(fun () ->
          List.iter (fun f ->
              let p = Filename.concat client_dir f in
              if Sys.file_exists p then Sys.remove p)
            ["lib.ml"; "lib.cmi"; "lib.cmo"; "client.ml"; "client.cmi"; "client.cmo"; "client.byte"];
          Sys.rmdir client_dir) (fun () ->
          let write_file name content =
            let ch = open_out (Filename.concat client_dir name) in
            Fun.protect ~finally:(fun () -> close_out_noerr ch) (fun () ->
                output_string ch content) in
          write_file "lib.ml" upfront_ml;
          write_file "client.ml"
            "let () =\n\
             \  let u = Lib.Unique (true, false) in\n\
             \  assert (Lib.get_u u = true);\n\
             \  let early : (bool, bool) Lib.a = Lib.K true in\n\
             \  assert (Lib.get_u early = true);\n\
             \  let k = Lib.Pair (true, false) in\n\
             \  assert (k = Lib.mk_b);\n\
             \  let first (b : (bool, bool) Lib.b) =\n\
             \    match b with Lib.Pair (x, _) -> x in\n\
             \  assert (first k = true)\n";
          let lib_ml = Filename.quote (Filename.concat client_dir "lib.ml") in
          let client_ml = Filename.quote (Filename.concat client_dir "client.ml") in
          let exe = Filename.quote (Filename.concat client_dir "client.byte") in
          assert_equal ~msg:("cross-module ocamlc failed:\n" ^ upfront_ml) ~printer:string_of_int 0
            (Sys.command (Printf.sprintf "ocamlc -I %s -w +8-25 -warn-error +8 -o %s %s %s"
                            (Filename.quote client_dir) exe lib_ml client_ml));
          assert_equal ~msg:"cross-module client failed" ~printer:string_of_int 0
            (Sys.command exe)));
  "#592: forward constructors and opaque OCaml constructors" >:: (fun () ->
      let run source run_suffix =
        let _, annot = infer_source ~check:true source in
        ignore (compile_exported_ml ~ocamlc_flags:"-w +8-25 -warn-error +8" ~run_suffix annot) in
      run {|datacons K : A
external let early_a : A = "K"
datatype A
external let still_a : A = "K"
let a : A = K
|} "let () = assert (early_a = still_a && a = K)";
      run {|datacons K : A ⟶ T
datatype A
datacons H : A
external type T = "K of a"
let t0 : T = K H
external let ext_t : T = "K H"
|} "let () = assert (t0 = ext_t)";
      run {|datatype A
external type B = "Some of bool"
datacons Some : Bool ⟶ B
datacons K : A
external let b : B = "let v = Some true in v"
|} "let () = assert (b = (Some true : b))";
      run {|datatype A
external type B = "X of bool"
datacons K : A
external let b : B = "let v = X true in v"
datacons X : A
external let a_x : A = "X"
|} "let () = assert (b = (X true : b)); assert (a_x = (X : a))";
      run {|datatype A
datacons K : A
external type B = "K of bool"
external let b : B = "K true"
|} "let () = assert (b = (K true : b))";
      run {|datatype A
datacons K : B ⟶ A
external type B = "X"
datacons X : B
let b : B = X
|} "let () = assert (b = X)";
      run {|datatype A
datacons K : B ⟶ A
datacons X : A
external type B = "X of bool"
datatype C
external let b : B = "let v : b = X true in v"
|} "let () = assert (b = (X true : b))");
  "#592: OCaml rejects unqualified constructors hidden in embedded code" >:: (fun () ->
      let refused name source =
        let status, out, err, files = run_hole_cli source in
        assert_equal ~printer:pr_process_status (Unix.WEXITED 2) status;
        assert_bool err (contains err ("constructor " ^ name ^ " expects 0 argument"));
        assert_bool out (contains out "did not compile");
        assert_equal ~printer:(String.concat ", ") [".gadti"; ".ml.failed"] files in
      refused "Some" {|datatype A
datatype B
external let ok : Bool = "let _ = Some true in true"
datacons Some : A
external let ext_a : A = "Some"
|};
      refused "X" {|datatype A
datacons K : B ⟶ A
datacons X : A
external type B = "X of bool"
datatype C
external let b : B = "let v = X true in v"
|});
  "#659: external type cannot capture generated constructors in polymorphic calls" >:: (fun () ->
      let modes = [false, false; true, false; true, true] in
      let _, annot = infer_source ~check:true {|datatype A
external type B = "X | Y"
external let lt : ∀a. a → a → Bool = "(<)"
external let id : ∀a. a → a = "fun x -> x"
external let not_b : Bool → Bool = "not"
datacons Y : A
datacons X : A
let r_xy : Bool = lt X Y
let r_yx : Bool = lt Y X
external let ext_xy : Bool = "X < Y"
let a0 : A = X
let take_a : A → Bool = fun z -> match z with | Y -> True | X -> False
let r_mono : Bool = take_a X
let pair_a : (A, A) = (X, Y)
let r_let : Bool = let x = X in let y = Y in lt x y
let v_id : A = id X
let r_live_ann : Bool = match id with f -> lt (f X) (f Y)
external let pick : ∀a. a → (A → A → Bool) → a = "fun x _ -> x"
let r_poly_let : Bool = let f = lt in pick f f X Y
let r_poly_match : Bool = match lt with f -> pick f f X Y
let r_poly_nested : Bool = (let f = lt in pick f f) X Y
let r_curried_expr : Bool = (fun f b -> f X) take_a True
let rec check_test : Bool → Bool = fun b -> b
  test (not_b (lt X Y))
let rec check_test2 : Bool → Bool = fun b -> b
  test (lt Y X)
|} in
      let run_suffix =
        "let () = assert (not r_xy); assert r_yx; assert ext_xy; \
         assert (a0 = (X : a)); assert (not r_mono); \
         assert (pair_a = ((X : a), (Y : a))); assert (not r_let); \
         assert (v_id = (X : a)); assert (not r_live_ann); \
         assert (not r_poly_let); assert (not r_poly_match); \
         assert (not r_poly_nested); assert (not r_curried_expr); \
         assert (check_test true)" in
      List.iter (fun (funtys, lettys) ->
          let rendered =
            compile_exported_ml ~funtys ~lettys
              ~ocamlc_flags:"-w +8-25 -warn-error +8"
              ~run_suffix annot in
          if not funtys && not lettys then begin
            assert_bool ("first polymorphic arg annotated, second bare:\n" ^ rendered)
              (contains rendered "let r_xy : bool = lt (X : a) Y");
            assert_bool ("directly typed binding stays bare:\n" ^ rendered)
              (contains rendered "let a0 : a = X");
            assert_bool ("monomorphic argument stays bare:\n" ^ rendered)
              (contains rendered "let r_mono : bool = take_a X");
            assert_bool ("known-type tuple stays bare:\n" ^ rendered)
              (contains rendered "let pair_a : (a * a) = (X, Y)");
            assert_bool ("argument of polymorphic id is annotated:\n" ^ rendered)
              (contains rendered "let v_id : a = id (X : a)");
            assert_bool ("live unprinted-ann match annotates both calls:\n" ^ rendered)
              (contains rendered "lt (f (X : a)) (f (Y : a))")
          end)
        modes;
      let _, order_annot = infer_source ~check:true {|datatype A
datacons Y : A
datacons X : A
external let lt : ∀a. a → a → Bool = "(<)"
let early : Bool = lt X Y
external type B = "X | Y"
let late : Bool = lt X Y
datatype C
datacons W : C
datacons V : C
let after_ext : Bool = lt V W
|} in
      let rendered_order =
        compile_exported_ml ~ocamlc_flags:"-w +8-25 -warn-error +8"
          ~run_suffix:"let () = assert (not early); assert (not late); assert (not after_ext)"
          order_annot in
      assert_bool ("use before later external type stays bare:\n" ^ rendered_order)
        (contains rendered_order "let early : bool = lt X Y");
      assert_bool ("use after external type is annotated:\n" ^ rendered_order)
        (contains rendered_order "let late : bool = lt (X : a) Y");
      assert_bool ("owner emitted after external type stays bare:\n" ^ rendered_order)
        (contains rendered_order "let after_ext : bool = lt V W"));
  "#659: neighbouring GADT, existential, erased-index and arity-clash cases" >:: (fun () ->
      let modes = [false, false; true, false; true, true] in
      let _, tag_annot = infer_source ~check:true {|datatype Tag : type
external type Shadow = "T2 | T1"
external let lt : ∀a. a → a → Bool = "(<)"
datacons T1 : Tag Bool
datacons T2 : Tag Bool
datacons TStr : Tag String
let r_tag : Bool = lt T2 T1
let rec same_tag : ∀a. Tag a → Tag a = function
  | T1 -> T1
  | T2 -> T2
  | TStr -> TStr
let rec from_tag : ∀a. Tag a → a = function
  | T1 -> True
  | T2 -> False
  | TStr -> "ok"
|} in
      List.iter (fun (funtys, lettys) ->
          let rendered =
            compile_exported_ml ~funtys ~lettys
              ~ocamlc_flags:"-w +8-25 -warn-error +8"
              ~run_suffix:
                "let () = assert (not r_tag); assert (same_tag T1 = T1); \
                 assert (same_tag T2 = T2); assert (from_tag T1); \
                 assert (not (from_tag T2)); assert (from_tag TStr = \"ok\")"
              tag_annot in
          if not funtys && not lettys then
            assert_bool ("single-param GADT uses _ tag:\n" ^ rendered)
              (contains rendered "let r_tag : bool = lt (T2 : _ tag) T1"))
        modes;
      let _, eq_annot = infer_source ~check:true {|datatype Eq : type * type
datacons Refl : ∀a. Eq (a, a)
datatype A
datacons Y : A
datacons X : A
external type Shadow = "X | Y | Refl of int"
external let eq : ∀a. a → a → Bool = "(=)"
let r_refl : Bool = eq Refl Refl
let choose : ∀a. Eq (a, A) → a = function Refl -> X
|} in
      List.iter (fun (funtys, lettys) ->
          let rendered =
            compile_exported_ml ~funtys ~lettys
              ~ocamlc_flags:"-w +8-25 -warn-error +8"
              ~run_suffix:"let () = assert r_refl; assert (choose Refl = (X : a))"
              eq_annot in
          if not funtys && not lettys then begin
            assert_bool ("two-param GADT uses (_, _) eq:\n" ^ rendered)
              (contains rendered "let r_refl : bool = eq (Refl : (_, _) eq) Refl");
            assert_bool ("branch equation fixes owner without annotation:\n" ^ rendered)
              (contains rendered "fun Refl -> X")
          end)
        modes;
      let _, payload_annot = infer_source ~check:true {|datatype A
datacons Y : A
datacons X : A
datatype G : type
datacons GA : A ⟶ G Int
datacons GPoly : ∀a. a ⟶ G a
datacons GPair : ∀a, b. a * b ⟶ G (a, b)
external type Shadow = "X | Y | GA | GPoly of int * int | GPair"
external let lt : ∀a. a → a → Bool = "(<)"
let r_ga : Bool = lt (GA X) (GA Y)
let r_gpoly : Bool = lt (GPoly X) (GPoly Y)
let r_gpair : Bool = lt (GPair (X, Y)) (GPair (Y, X))
let anchored_g : G A = GPoly X
|} in
      List.iter (fun (funtys, lettys) ->
          let rendered =
            compile_exported_ml ~funtys ~lettys
              ~ocamlc_flags:"-w +8-25 -warn-error +8"
              ~run_suffix:
                "let () = assert (not r_ga); assert (not r_gpoly); \
                 assert (not r_gpair); assert (anchored_g = GPoly (X : a))"
              payload_annot in
          if not funtys && not lettys then begin
            assert_bool ("monomorphic GADT payload keeps X bare:\n" ^ rendered)
              (contains rendered "lt (GA X : _ g) (GA Y)");
            assert_bool ("polymorphic GADT payload annotates X and GPoly:\n" ^ rendered)
              (contains rendered "lt (GPoly (X : a) : _ g) (GPoly Y)");
            assert_bool ("multi-field GADT payload annotates whole application:\n" ^ rendered)
              (contains rendered "lt (GPair ((X : a), (Y : a)) : _ g) (GPair (Y, X))");
            assert_bool ("anchored GADT expression stays bare:\n" ^ rendered)
              (contains rendered "let anchored_g : a g = GPoly X")
          end)
        modes;
      let _, ex_annot = infer_source ~check:true {|datatype Box : type
datacons Wrap : ∀a. a ⟶ Box a
datatype Dyn
datacons Pack : ∀a. a ⟶ Dyn
external type Shadow = "Wrap | Pack"
external let eq : ∀a. a → a → Bool = "(=)"
let check_dyn : Dyn → Bool = fun d ->
  match d with
  | Pack x -> eq (Wrap x) (Wrap x)
|} in
      List.iter (fun (funtys, lettys) ->
          let rendered =
            compile_exported_ml ~funtys ~lettys
              ~ocamlc_flags:"-w +8-25 -warn-error +8"
              ~run_suffix:"let () = assert (check_dyn (Pack 1))"
              ex_annot in
          if not funtys && not lettys then
            assert_bool ("existential payload uses wildcard _ box:\n" ^ rendered)
              (contains rendered "eq (Wrap x : _ box) (Wrap x)"))
        modes;
      let _, erased_annot = infer_source ~check:true {|datatype Vec : int
datacons V2 : Vec 0
datacons V1 : Vec 0
datatype Vec2 : type * int
datacons U2 : ∀a. Vec2 (a, 0)
datacons U1 : ∀a. Vec2 (a, 0)
external type Shadow = "V1 | V2 | U1 | U2"
external let lt : ∀a. a → a → Bool = "(<)"
let r_vec : Bool = lt V1 V2
let r_vec2 : Bool = lt U1 U2
|} in
      let rendered_erased =
        compile_exported_ml ~ocamlc_flags:"-w +8-25 -warn-error +8"
          ~run_suffix:"let () = assert (not r_vec); assert (not r_vec2)"
          erased_annot in
      assert_bool ("erased int index has zero OCaml type args:\n" ^ rendered_erased)
        (contains rendered_erased "lt (V1 : vec) V2");
      assert_bool ("mixed type and int index keeps one wildcard:\n" ^ rendered_erased)
        (contains rendered_erased "lt (U1 : _ vec2) U2"));
  "#659: unanchored patterns, one-clause match let, mutual groups and external aliases" >:: (fun () ->
      let modes = [false, false; true, false; true, true] in
      let _, pat_annot = infer_source ~check:true {|datatype A
external type B = "X | Y"
datacons Y : A
datacons X : A
let a0 : A = X
let r_pat : Bool = let f = (function | Y -> True | X -> False) in f a0
datatype OneA
datacons OnlyA : OneA
external type ShadowOne = "OnlyA of int"
let one0 : OneA = OnlyA
let OnlyA = one0
let r_curried_pat : Bool = (fun OnlyA b -> b) one0 True
datatype Wrap
datacons Box : A ⟶ Wrap
external type ShadowBox = "Box of int * int"
let unwrap : Wrap → A = fun w -> match w with | Box x -> x
|} in
      List.iter (fun (funtys, lettys) ->
          let rendered =
            compile_exported_ml ~funtys ~lettys
              ~ocamlc_flags:"-w +8-25 -warn-error +8"
              ~run_suffix:
                "let () = assert (not r_pat); assert r_curried_pat; \
                 assert (unwrap (Box a0) = a0)"
              pat_annot in
          if not funtys && not lettys then begin
            assert_bool ("unanchored local function annotates patterns:\n" ^ rendered)
              (contains rendered "(Y : a) -> true" && contains rendered "(X : a) -> false");
            assert_bool ("top-level pattern binding annotates LHS:\n" ^ rendered)
              (contains rendered "let (OnlyA : oneA)");
            assert_bool ("curried lambda head annotates pattern:\n" ^ rendered)
              (contains rendered "((fun (OnlyA : oneA) b -> b)) one0 true");
            assert_bool ("one-clause match printed as let keeps known scrutinee pattern bare:\n" ^ rendered)
              (contains rendered "let Box x = w in")
          end)
        modes;
      let _, mut1_annot = infer_source ~check:true {|datatype A
datacons FromB : B ⟶ A
datacons Y : A
datacons X : A
external type B = "X | Y"
external let lt : ∀a. a → a → Bool = "(<)"
let r_mut1 : Bool = lt X Y
|} in
      ignore (compile_exported_ml ~ocamlc_flags:"-w +8-25 -warn-error +8"
                ~run_suffix:"let () = assert (not r_mut1)" mut1_annot);
      let _, mut2_annot = infer_source ~check:true {|datatype C
datacons PullB : B ⟶ C
datacons PullA : A ⟶ C
external type B = "X | Y"
datatype A
datacons Y : A
datacons X : A
external let lt : ∀a. a → a → Bool = "(<)"
let r_mut2 : Bool = lt X Y
|} in
      let rendered_mut2 =
        compile_exported_ml ~ocamlc_flags:"-w +8-25 -warn-error +8"
          ~run_suffix:"let () = assert (not r_mut2)" mut2_annot in
      assert_bool ("mutual group with B before A still annotates A:\n" ^ rendered_mut2)
        (contains rendered_mut2 "lt (X : a) Y");
      let _, alias_annot = infer_source ~check:true {|external type C = "Some of bool"
external type B = "int option"
datacons Some : ∀n. Integer n ⟶ B
external let lt : ∀a. a → a → Bool = "(<)"
let r_alias : Bool = lt (Some 1) (Some 2)
|} in
      let rendered_alias =
        compile_exported_ml ~ocamlc_flags:"-w +8-25 -warn-error +8"
          ~run_suffix:"let () = assert r_alias" alias_annot in
      assert_bool ("shadowed external alias annotates Some with b:\n" ^ rendered_alias)
        (contains rendered_alias "lt (Some 1 : b) (Some 2)");
      let _, spec_alias_annot = infer_source ~check:true {|datatype A
datacons Y : A
datacons X : A
external type Opt : type = "'a option"
datacons Some : A ⟶ Opt A
datacons None : Opt A
external type Holder : type = "Hold of 'a"
datacons Hold : (A → A → Bool) ⟶ Holder (A → A → Bool)
external type Shadow = "X | Y"
external let lt : ∀a. a → a → Bool = "(<)"
let r_spec : Bool = lt (Some X) (Some Y)
let r_spec_pat : Bool =
  match Some X with
  | Some v -> lt v Y
  | None -> True
let r_nested_hold : Bool = (let Hold f = Hold lt in f) X Y
|} in
      List.iter (fun (funtys, lettys) ->
          let rendered_spec =
            compile_exported_ml ~funtys ~lettys
              ~ocamlc_flags:"-w +8-25 -warn-error +8"
              ~run_suffix:
                "let () = assert (not r_spec); assert (not r_spec_pat); \
                 assert (not r_nested_hold)"
              spec_alias_annot in
          if not funtys && not lettys then
            assert_bool ("specialized external constructor annotates payload X:\n" ^ rendered_spec)
              (contains rendered_spec "lt (Some (X : a) : _ opt) (Some (Y : a))"))
        modes);
  "#540: whole-family irrefutability keeps ArmCheck when a later constructor exists" >:: (fun () ->
      let rec has_arm_check = function
        | Infer.ArmCheck _ -> true
        | Infer.A _ | Infer.RigidInhab _ -> false
        | Infer.And cs -> List.exists has_arm_check cs
        | Infer.Impl (_, c) | Infer.Ex (_, c) | Infer.All (_, c) -> has_arm_check c
        | Infer.Or (_, ds, c) ->
          has_arm_check c || List.exists (fun (_, d, _, _) -> has_arm_check d) ds in
      let box_has_arm_check extra =
        Terms.reset_state ();
        Infer.reset_state ();
        let src =
          "datatype Box\ndatacons Wrap : Bool ⟶ Box\n\
           let f : Box → Bool = fun b -> let Wrap x = b in x\n" ^ extra in
        let prog = Infer.normalize_program (InvarGenT.parse (Lexing.from_string src)) in
        let _, _, cn = Infer.infer_prog_mockup prog in
        has_arm_check cn in
      assert_bool "single unrefined constructor Box skips ArmCheck"
        (not (box_has_arm_check ""));
      assert_bool "later Other : Box keeps let Wrap x = b refutable with ArmCheck"
        (box_has_arm_check "datacons Other : Box\n"));
  "#592: unchecked inference refuses duplicate ValConstr items" >:: (fun () ->
      Terms.reset_state ();
      Infer.reset_state ();
      let prog = List.map (fun item -> [], item) TestFixtures.duplicate_program in
      TestFixtures.assert_duplicate_program (fun () ->
          InvarGenT.infer ~check:false ~check_excluded:(fun xs -> selected_solve xs) prog));
  "#592: mockup refuses duplicate ValConstr items" >:: (fun () ->
      Terms.reset_state ();
      Infer.reset_state ();
      let prog = List.map (fun item -> [], item) TestFixtures.duplicate_program in
      TestFixtures.assert_duplicate_program (fun () -> Infer.infer_prog_mockup prog));
  "#660: CLI refuses repeated datatype and built-in Bool before writing files" >:: (fun () ->
      let check_cli ?args source expected_loc expected_msg =
        let status, out, _, files = run_hole_cli ?args source in
        assert_equal ~printer:pr_process_status (Unix.WEXITED 2) status;
        assert_equal ~printer:(String.concat ", ") [] files;
        assert_bool out (contains out expected_loc);
        assert_bool out (contains out expected_msg) in
      let dup_a = "datatype A\ndatacons K : A\ndatatype A\nlet x : A = K\n" in
      let user_bool = "datatype Bool\ndatacons Light : Bool\nlet x : Bool = True\n" in
      List.iter (fun args ->
          check_cli ~args dup_a
            "File \"<src>\", line 3, characters 9-10:"
            "Cannot declare type A: A is already declared at line 1, characters 9-10";
          check_cli ~args user_bool
            "File \"<src>\", line 1, characters 9-13:"
            "Cannot declare type Bool: Bool is a built-in type")
        [[]; ["-no_ml"]]);
  "#660: forward declarations, single Array and distinct neighbors compile and run" >:: (fun () ->
      let run source run_suffix =
        let _, annot = infer_source ~check:true source in
        ignore (compile_exported_ml ~ocamlc_flags:"-w +8-25 -warn-error +8" ~run_suffix annot) in
      TestFixtures.assert_type_refused ~line:1 "Bool" {|datatype Bool
datacons True : Bool
datacons False : Bool
let x : Bool = True
|};
      TestFixtures.assert_type_refused ~line:2 "Bool" {|datacons K : Bool
datatype Bool
datacons K : Bool
|};
      run {|datacons K : A
datatype A
let x : A = K
|} "let () = assert (x = K)";
      run {|datacons K : ∀n[0 ≤ n]. Integer n ⟶ A n
datatype A : int
let x : A 0 = K 0
|} "let () = assert (x = K 0)";
      run {|datatype A
datacons K : A
datatype B
let x : A = K
|} "let () = assert (x = K)";
      run {|datatype Lamp
datacons Light : Lamp
let x : Bool = True
let y : Lamp = Light
|} "let () = assert x; assert (y = Light)";
      run {|datatype Array : type * int
external let array_make : ∀n, a[0 ≤ n]. Integer n → a → Array (a, n) = "fun n v -> Array.make n v"
external let array_length : ∀n, a[0 ≤ n]. Array (a, n) → Integer n = "fun a -> Array.length a"
let n : Integer 3 = array_length (array_make 3 True)
|} "let () = assert (n = 3)");
  "#660: unchecked inference and mockup refuse duplicate and built-in types" >:: (fun () ->
      let run_infer items =
        Terms.reset_state ();
        Infer.reset_state ();
        let prog = List.map (fun item -> [], item) items in
        ignore (InvarGenT.infer ~check:false ~check_excluded:(fun xs -> selected_solve xs) prog) in
      let run_mockup items =
        Terms.reset_state ();
        Infer.reset_state ();
        let prog = List.map (fun item -> [], item) items in
        ignore (Infer.infer_prog_mockup prog) in
      List.iter (fun run ->
          TestFixtures.assert_duplicate_type_program (fun () ->
              run TestFixtures.duplicate_type_program);
          TestFixtures.assert_builtin_type_program "Bool" (fun () ->
              run TestFixtures.builtin_bool_program);
          TestFixtures.assert_builtin_type_program "Array" (fun () ->
              run TestFixtures.external_array_program))
        [run_infer; run_mockup]);
  "#540: programmatic Tuple constructor refused in unchecked inference and mockup" >:: (fun () ->
      let tuple_prog = [
        [], Terms.TypConstr (None, Terms.CNam "T", [], Defs.dummy_loc);
        [], Terms.ValConstr (None, Terms.CNam "Tuple", [], [], [], Terms.CNam "T", [], Defs.dummy_loc);
      ] in
      let check_excluded check_only = selected_solve check_only in
      let solver = check_excluded [] in
      Terms.reset_state ();
      Infer.reset_state ();
      (match InvarGenT.infer ~check:false ~check_excluded ~solver tuple_prog with
       | _ -> assert_failure "expected unchecked infer to refuse programmatic Tuple constructor"
       | exception Defs.Report_toplevel (msg, _) ->
         assert_equal ~printer:Fun.id
           "Cannot declare constructor Tuple: Tuple is the built-in tuple constructor" msg);
      Terms.reset_state ();
      Infer.reset_state ();
      (match Infer.infer_prog_mockup tuple_prog with
       | _ -> assert_failure "expected infer_prog_mockup to refuse programmatic Tuple constructor"
       | exception Defs.Report_toplevel (msg, _) ->
         assert_equal ~printer:Fun.id
           "Cannot declare constructor Tuple: Tuple is the built-in tuple constructor" msg));
  "#432 split: local let rec inferred precondition refutes arm inside its body only" >:: (fun () ->
      assert_hole_report {hole|datatype T : int
datacons Z : T 0
datacons Pos : ∀k[1 ≤ k]. Integer k ⟶ T k
external let need_pos : ∀k[1 ≤ k]. T k → Bool = "fun _ -> true"
external let any_t : ∀k. () → T k = "fun _ -> Z"
let outer () =
  let rec g = fun b t -> if b then need_pos t else match t with ? in
  let _ = g False (Pos 1) in
  let u = any_t () in match u with ?
|hole} {hole|File "<src>", line 7, characters 64-65:
Hole in outer : ∀a. () → a
  goal: Bool
  g : ∀k[1 ≤ k]. Bool → T k → Bool
  b : Bool
  t : T n
  split on T n:
    | Z -> assert false
    | Pos integer_1 -> ?
      goal: Bool
      given: k = n ∧ 1 ≤ k
      g : ∀i[1 ≤ i]. Bool → T i → Bool
      b : Bool
      t : T n
      integer_1 : Integer k
  in scope:
    any_t : ∀k. () → T k
    need_pos : ∀k[1 ≤ k]. T k → Bool
File "<src>", line 9, characters 35-36:
Hole in outer : ∀a. () → a
  goal: any type
  given: 1 ≤ 1
  g : ∀k[1 ≤ k]. Bool → T k → Bool
  u : T n
  split on T n:
    | Z -> ?
      goal: any type
      given: 0 = n ∧ 1 ≤ 1
      g : ∀k[1 ≤ k]. Bool → T k → Bool
      u : T n
    | Pos integer_1 -> ?
      goal: any type
      given: k = n ∧ 1 ≤ 1 ∧ 1 ≤ k
      g : ∀i[1 ≤ i]. Bool → T i → Bool
      u : T n
      integer_1 : Integer k
  in scope:
    any_t : ∀k. () → T k
    need_pos : ∀k[1 ≤ k]. T k → Bool
InvarGenT: 2 typed holes; the program is incomplete, so it was not checked and no file was written.
|hole});
  "#432 split: non-UTF-8 bytes in split prefix withhold replacement and keep strict UTF-8 JSON" >:: (fun () ->
      let src = "let f : Bool \xe2\x86\x92 Bool = fun b -> match (* caf\xe9 *) b with ?\n" in
      assert_withheld_json ~expected_patterns:["True"; "False"]
        ~reason_substr:"non-UTF-8" src);
  "#432 split: no export on CLI, OCaml printer refusal, and infer_prog refusal" >:: (fun () ->
      let split_src = "let f : Bool → Bool = fun b -> match b with ?\n" in
      List.iter (fun args ->
          let status, out, _, produced = run_hole_cli ~args split_src in
          let label = String.concat " " args in
          assert_equal ~msg:label ~printer:pr_process_status (Unix.WEXITED 1) status;
          assert_equal ~msg:label ~printer:(String.concat ", ") [] produced;
          assert_bool (label ^ ": split report")
            (contains out "split on Bool:" && contains out "| True -> ?"))
        [[]; ["-no_check"]; ["-overwrite_ml"]];
      let sentinel = Filename.temp_file "invargent_split_sentinel_" ".ml" in
      Fun.protect ~finally:(fun () -> remove_if_exists sentinel) (fun () ->
          write_text_file sentinel "let sentinel = ()\n";
          let status, out, _, _ =
            run_hole_cli ~args:["-overwrite_ml"; "-ml_file"; sentinel] split_src in
          assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
          assert_bool "split report" (contains out "split on Bool:");
          assert_equal ~printer:Fun.id "let sentinel = ()\n" (input_file sentinel));
      Terms.reset_state ();
      Infer.reset_state ();
      let parsed = InvarGenT.parse (Lexing.from_string split_src) in
      (match infer_program ~check:false parsed with
       | _ -> assert_failure "inference accepted a split without on_holes"
       | exception Defs.Report_toplevel (msg, Some loc) ->
         assert_bool msg (contains msg "typed hole");
         assert_equal ~printer:string_of_int 46
           (loc.Defs.beg_pos.pos_cnum - loc.Defs.beg_pos.pos_bol));
      Terms.reset_state ();
      Infer.reset_state ();
      let _, annot = infer_program ~check:false ~on_holes:ignore
          (InvarGenT.parse (Lexing.from_string split_src)) in
      match Format.asprintf "%a" (OCaml.pr_ml ~funtys:false ~lettys:false) annot with
      | _ -> assert_failure "the OCaml printer accepted a split"
      | exception Defs.Report_toplevel (msg, Some loc) ->
        assert_bool msg (contains msg "typed hole");
        assert_equal ~printer:string_of_int 46
          (loc.Defs.beg_pos.pos_cnum - loc.Defs.beg_pos.pos_bol));
  "#678: AVL height with function ? pins text, JSON, unfilled reparse, splice check, and negative controls" >:: (fun () ->
      let source = avl_before "let height" ^
        "let height : ∀a, n. Avl (a, n) → Integer n = function ?\n" in
      assert_hole_report source {hole|File "<src>", line 18, characters 58-59:
Hole in height : ∀n, a. Avl (a, n) → Integer n
  goal: Integer n
  split on Avl (a, n):
    | Empty -> ?
      goal: Integer n
      given: 0 = n
    | Node (avl_1, x_1, avl_2, integer_1) -> ?
      goal: Integer n
      given: k + 1 = n ∧ k=max (i, j) ∧ i ≤ j + 2 ∧ j ≤ i + 2 ∧ 0 ≤ j ∧ 0 ≤ i
      avl_1 : Avl (a, i)
      x_1 : a
      avl_2 : Avl (a, j)
      integer_1 : Integer (k + 1)
  in scope:
    compare : ∀a. a → a → LinOrder
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole};
      let h, _, arms, (beg, end_, rep_text), spliced = decode_and_splice_split_cli source in
      let q_idx = String.index source '?' in
      assert_equal ~msg:"report start keyed to ?" ~printer:string_of_int q_idx (joffset (jfield "start" h));
      assert_equal ~msg:"report end keyed to ?" ~printer:string_of_int (q_idx + 1) (joffset (jfield "end" h));
      assert_equal ~msg:"replacement spans function ?" ~printer:Fun.id
        "function ?" (String.sub source beg (end_ - beg));
      assert_equal ~msg:"replacement text" ~printer:Fun.id
        "(function | Empty -> ?\n| Node (avl_1, x_1, avl_2, integer_1) -> ?)" rep_text;
      assert_equal ~printer:(fun xs -> String.concat ", " (List.map fst xs))
        ["Empty", false; "Node (avl_1, x_1, avl_2, integer_1)", false] arms;
      (* Unfilled splice reparses to two ordinary fill holes and zero split requests. *)
      Terms.reset_state ();
      let reparsed = InvarGenT.parse (Lexing.from_string spliced) in
      let fill_count =
        List.length (List.concat_map (Terms.struct_item_holes ~filter:(function Terms.Fill -> true | _ -> false)) reparsed) in
      let split_count =
        List.length (List.concat_map (Terms.struct_item_holes ~filter:(function Terms.Cases _ -> true | _ -> false)) reparsed) in
      assert_equal ~msg:"unfilled splice fill holes" ~printer:string_of_int 2 fill_count;
      assert_equal ~msg:"unfilled splice split requests" ~printer:string_of_int 0 split_count;
      let filled =
        replace_once ~sub:"| Node (avl_1, x_1, avl_2, integer_1) -> ?" ~by:"| Node (avl_1, x_1, avl_2, integer_1) -> integer_1"
          (replace_once ~sub:"| Empty -> ?" ~by:"| Empty -> 0" spliced) in
      let sigs, annot = infer_source ~check:true filled in
      let actual = Format.asprintf "%a" Terms.pr_typscheme (List.assoc "height" sigs) in
      let expected = "∀n, a. Avl (a, n) → Integer n" in
      assert_bool (Printf.sprintf "expected %s, got %s" expected actual)
        (signature_tokens expected = signature_tokens actual);
      check_and_run annot;
      let status, _, _, _ = run_hole_cli ~args:["-no_ml"; "-no_sig"] filled in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 0) status;
      (* Semantic negative control 1: wrong Node body 0 is rejected by numeric abduction. *)
      let wrong_node =
        replace_once ~sub:"| Node (avl_1, x_1, avl_2, integer_1) -> ?" ~by:"| Node (avl_1, x_1, avl_2, integer_1) -> 0"
          (replace_once ~sub:"| Empty -> ?" ~by:"| Empty -> 0" spliced) in
      assert_rejected "wrong Node fill 0" Num_abduction
        (fun () -> ignore (infer_source ~check:true wrong_node));
      (* Semantic negative control 2: spurious assert false in unrestricted Empty arm
         violates the rigid written contract (needs [1 ≤ n]). *)
      let wrong_empty =
        replace_once ~sub:"| Node (avl_1, x_1, avl_2, integer_1) -> ?" ~by:"| Node (avl_1, x_1, avl_2, integer_1) -> integer_1"
          (replace_once ~sub:"| Empty -> ?" ~by:"| Empty -> assert false" spliced) in
      assert_rejected "spurious assert false in unrestricted Empty arm"
        (Source "The written type of height is a contract, and the inferred type needs more:\n  1 ≤ n")
        (fun () -> ignore (infer_source ~check:true wrong_empty)));
  "#678: parity between function ?/efunction ? and explicit match/ematch splits" >:: (fun () ->
      let assert_split_parity ?check_given ~label ~binder ~fn_src ~match_src () =
        assert_split_parity ?check_given ~drop_binder:binder ~label
          ~actual_src:fn_src ~ref_src:match_src () in
      let avl_hdr = avl_before "let height" in
      (* 1. Unrestricted AVL height: both arms open. *)
      assert_split_parity ~label:"avl height" ~binder:"t"
        ~fn_src:(avl_hdr ^ "let height : ∀a, n. Avl (a, n) → Integer n = function ?\n")
        ~match_src:(avl_hdr ^ "let height : ∀a, n. Avl (a, n) → Integer n = fun t -> match t with ?\n") ();
      (* 2a. Positive-height AVL function ? where n stays in goal: full given parity. *)
      assert_split_parity ~label:"avl pos height function" ~binder:"t"
        ~fn_src:(avl_hdr ^ "let pos_height : ∀n, a[1 ≤ n]. Avl (a, n) → Integer n = function ?\n")
        ~match_src:(avl_hdr ^ "let pos_height : ∀n, a[1 ≤ n]. Avl (a, n) → Integer n = fun t -> match t with ?\n") ();
      (* 2b. Positive-height AVL min_binding (input-only n): Empty refuted, Node simplifies n to k + 1; splice, reparse, fill, check. *)
      let pos_fn_src = avl_hdr ^ "let min_binding : ∀n, a[1 ≤ n]. Avl (a, n) → a = function ?\n" in
      let pos_m_src = avl_hdr ^ "let min_binding : ∀n, a[1 ≤ n]. Avl (a, n) → a = fun t -> match t with ?\n" in
      assert_split_parity ~check_given:false ~label:"avl pos min_binding function" ~binder:"t"
        ~fn_src:pos_fn_src ~match_src:pos_m_src ();
      (match fst (run_hole_obs_test pos_fn_src) with
       | [{ Holes.split = Some { Holes.arms = [_, Holes.Impossible; _, Holes.Open node_r]; _ }; _ }] ->
         assert_equal ~msg:"min_binding Node given simplifies input-only n"
           ~printer:(String.concat " ∧ ")
           ["1 ≤ k + 1"; "k=max (i, j)"; "i ≤ j + 2"; "j ≤ i + 2"; "0 ≤ j"; "0 ≤ i"]
           (Holes.atoms_str node_r.Holes.given)
       | _ -> assert_failure "expected refuted Empty and open Node for min_binding");
      let _, _, pos_arms, _, pos_spliced = decode_and_splice_split_cli pos_fn_src in
      assert_equal ~msg:"pos function arms"
        ["Empty", true; "Node (avl_1, x_1, avl_2, integer_1)", false] pos_arms;
      assert_bool ("Empty assert false missing:\n" ^ pos_spliced)
        (contains pos_spliced "| Empty -> assert false");
      Terms.reset_state ();
      let pos_parsed = InvarGenT.parse (Lexing.from_string pos_spliced) in
      assert_equal ~msg:"pos function unfilled fill count" ~printer:string_of_int 1
        (List.length (List.concat_map (Terms.struct_item_holes ~filter:(function Terms.Fill -> true | _ -> false)) pos_parsed));
      assert_equal ~msg:"pos function unfilled split count" ~printer:string_of_int 0
        (List.length (List.concat_map (Terms.struct_item_holes ~filter:(function Terms.Cases _ -> true | _ -> false)) pos_parsed));
      let pos_filled =
        replace_once ~sub:"| Node (avl_1, x_1, avl_2, integer_1) -> ?" ~by:"| Node (avl_1, x_1, avl_2, integer_1) -> x_1"
          pos_spliced in
      let pos_sigs, pos_annot = infer_source ~check:true pos_filled in
      assert_bool "pos function signature"
        (signature_tokens "∀n, a[1 ≤ n]. Avl (a, n) → a"
         = signature_tokens (Format.asprintf "%a" Terms.pr_typscheme (List.assoc "min_binding" pos_sigs)));
      check_and_run pos_annot;
      (* 3. Written existential AVL efunction ? with index equation (both arms open). *)
      let ex_fn_src = avl_hdr ^ "let height_ex : ∀a, n. Avl (a, n) → ∃i[i = n]. Integer i = efunction ?\n" in
      let ex_m_src = avl_hdr ^ "let height_ex : ∀a, n. Avl (a, n) → ∃i[i = n]. Integer i = fun t -> ematch t with ?\n" in
      assert_split_parity ~label:"avl height_ex efunction" ~binder:"t"
        ~fn_src:ex_fn_src ~match_src:ex_m_src ();
      let _, _, ex_arms, _, ex_spliced = decode_and_splice_split_cli ex_fn_src in
      assert_equal ~msg:"height_ex arms"
        ["Empty", false; "Node (avl_1, x_1, avl_2, integer_1)", false] ex_arms;
      let ex_filled =
        replace_once ~sub:"| Node (avl_1, x_1, avl_2, integer_1) -> ?" ~by:"| Node (avl_1, x_1, avl_2, integer_1) -> integer_1"
          (replace_once ~sub:"| Empty -> ?" ~by:"| Empty -> 0" ex_spliced) in
      let ex_sigs, ex_annot = infer_source ~check:true ex_filled in
      assert_bool "height_ex signature"
        (signature_tokens "∀n, a. Avl (a, n) → ∃i[i = n].Integer i"
         = signature_tokens (Format.asprintf "%a" Terms.pr_typscheme (List.assoc "height_ex" ex_sigs)));
      check_and_run ex_annot;
      (* 4. Positive-height written existential AVL efunction ?: Empty refuted; splice, reparse, fill, check. *)
      let pos_ex_fn_src = avl_hdr ^
        "let keep_pos : ∀n, a[1 ≤ n]. Avl (a, n) → ∃k[1 ≤ k ∧ k = n]. Avl (a, k) = efunction ?\n" in
      let pos_ex_m_src = avl_hdr ^
        "let keep_pos : ∀n, a[1 ≤ n]. Avl (a, n) → ∃k[1 ≤ k ∧ k = n]. Avl (a, k) = fun t -> ematch t with ?\n" in
      assert_split_parity ~label:"avl pos efunction" ~binder:"t"
        ~fn_src:pos_ex_fn_src ~match_src:pos_ex_m_src ();
      let _, _, pos_ex_arms, _, pos_ex_spliced = decode_and_splice_split_cli pos_ex_fn_src in
      assert_equal ~msg:"pos efunction arms"
        ["Empty", true; "Node (avl_1, x_1, avl_2, integer_1)", false] pos_ex_arms;
      assert_bool ("Empty assert false missing:\n" ^ pos_ex_spliced)
        (contains pos_ex_spliced "| Empty -> assert false");
      Terms.reset_state ();
      let pos_ex_parsed = InvarGenT.parse (Lexing.from_string pos_ex_spliced) in
      assert_equal ~msg:"pos efunction unfilled fill count" ~printer:string_of_int 1
        (List.length (List.concat_map (Terms.struct_item_holes ~filter:(function Terms.Fill -> true | _ -> false)) pos_ex_parsed));
      assert_equal ~msg:"pos efunction unfilled split count" ~printer:string_of_int 0
        (List.length (List.concat_map (Terms.struct_item_holes ~filter:(function Terms.Cases _ -> true | _ -> false)) pos_ex_parsed));
      let pos_ex_filled =
        replace_once ~sub:"| Node (avl_1, x_1, avl_2, integer_1) -> ?"
          ~by:"| Node (avl_1, x_1, avl_2, integer_1) -> Node (avl_1, x_1, avl_2, integer_1)" pos_ex_spliced in
      let pos_ex_sigs, pos_ex_annot = infer_source ~check:true pos_ex_filled in
      assert_bool "pos efunction signature"
        (signature_tokens "∀n, a[1 ≤ n]. Avl (a, n) → ∃k[1 ≤ k ∧ k = n].Avl (a, k)"
         = signature_tokens (Format.asprintf "%a" Terms.pr_typscheme (List.assoc "keep_pos" pos_ex_sigs)));
      check_and_run pos_ex_annot;
      (* 5. Curried function with preceding Bool argument. *)
      assert_split_parity ~label:"curried function" ~binder:"t"
        ~fn_src:(avl_hdr ^ "let f : ∀a, n. Bool → Avl (a, n) → Integer n = fun b -> function ?\n")
        ~match_src:(avl_hdr ^ "let f : ∀a, n. Bool → Avl (a, n) → Integer n = fun b t -> match t with ?\n") ();
      assert_split_parity ~label:"curried efunction" ~binder:"t"
        ~fn_src:(avl_hdr ^ "let f : ∀a, n. Bool → Avl (a, n) → ∃i[i = n]. Integer i = fun b -> efunction ?\n")
        ~match_src:(avl_hdr ^ "let f : ∀a, n. Bool → Avl (a, n) → ∃i[i = n]. Integer i = fun b t -> ematch t with ?\n") ();
      (* 6. Tuple, unit, and type-indexed GADT Expr. *)
      assert_split_parity ~label:"tuple" ~binder:"p"
        ~fn_src:"let fst : ∀a, b. (a, b) → a = function ?\n"
        ~match_src:"let fst : ∀a, b. (a, b) → a = fun p -> match p with ?\n" ();
      assert_split_parity ~label:"unit" ~binder:"u"
        ~fn_src:"let unit_fn : () → Bool = function ?\n"
        ~match_src:"let unit_fn : () → Bool = fun u -> match u with ?\n" ();
      let expr_hdr = {hole|datatype Expr : type
datacons EInt : Integer 0 ⟶ Expr (Integer 0)
datacons EBool : Bool ⟶ Expr Bool
|hole} in
      assert_split_parity ~label:"gadt eval" ~binder:"e"
        ~fn_src:(expr_hdr ^ "let eval : ∀a. Expr a → a = function ?\n")
        ~match_src:(expr_hdr ^ "let eval : ∀a. Expr a → a = fun e -> match e with ?\n") ();
      (* 7. Unknown input family parity (including existential result). *)
      assert_split_parity ~label:"unknown input -> Bool" ~binder:"x"
        ~fn_src:"let f : ∀a. a → Bool = function ?\n"
        ~match_src:"let f : ∀a. a → Bool = fun x -> match x with ?\n" ();
      assert_split_parity ~label:"unknown input -> exists Avl" ~binder:"x"
        ~fn_src:(avl_hdr ^ "let f : ∀a. a → ∃i[0 ≤ i]. Avl (a, i) = efunction ?\n")
        ~match_src:(avl_hdr ^ "let f : ∀a. a → ∃i[0 ≤ i]. Avl (a, i) = fun x -> ematch x with ?\n") ());
  "#678: unknown input family with known result withholds edit; unwritten and plain-fill controls" >:: (fun () ->
      let avl_hdr = avl_before "let height" in
      let assert_undetermined ~label ~expect_any src =
        let status, out, err, produced = run_hole_cli ~args:["-holes_json"] src in
        assert_equal ~msg:label ~printer:pr_process_status (Unix.WEXITED 1) status;
        assert_equal ~msg:label ~printer:(String.concat ", ") [] produced;
        assert_equal ~msg:label ~printer:Fun.id (incomplete_note 1) err;
        let doc = decode_strict_utf8_json out in
        let h = match jfield "holes" doc with
          | `Arr [h] -> h
          | _ -> assert_failure (label ^ ": expected one hole") in
        assert_equal ~msg:(label ^ " any_type") (`Bool expect_any) (jfield "any_type" h);
        let split = jfield "split" h in
        (match jfield "reason" split with
         | `Str msg ->
           assert_bool (label ^ ": " ^ msg)
             (contains msg "not determined")
         | _ -> assert_failure (label ^ ": expected reason string"));
        assert_equal ~msg:(label ^ " empty arms") (`Arr []) (jfield "arms" split);
        assert_equal ~msg:(label ^ " null replacement") `Null (jfield "replacement" split) in
      assert_undetermined ~label:"poly -> Bool function ?" ~expect_any:false
        "let f : ∀a. a → Bool = function ?\n";
      assert_undetermined ~label:"poly -> exists Avl efunction ?" ~expect_any:false
        (avl_hdr ^ "let f : ∀a. a → ∃i[0 ≤ i]. Avl (a, i) = efunction ?\n");
      assert_undetermined ~label:"unwritten function ?" ~expect_any:true
        "let f = function ?\n";
      assert_undetermined ~label:"unwritten efunction ?" ~expect_any:true
        "let f = efunction ?\n";
      (* Ordinary function/efunction arms with ? stay Fill holes, not splits. *)
      List.iter (fun src ->
          let reports, _ = run_hole_obs_test src in
          match reports with
          | [r] -> assert_equal ~msg:src None r.Holes.split
          | _ -> assert_failure (src ^ ": expected 1 report"))
        ["let f : Bool → Bool = function | _ -> ?\n";
         "let f : Bool → ∃k[0 ≤ k]. Integer k = efunction | _ -> ?\n"]);
  "#678: splicing inside outer match, comment prefix, and directly applied function split" >:: (fun () ->
      let outer_hdr = {hole|datatype Outer
datacons X : Outer
datacons Y : Outer
|hole} in
      (* 1. function ? in first arm of outer match keeps second outer arm outside replacement. *)
      let nested_fn_src = outer_hdr ^ {hole|let f : Outer → Bool → Integer 0 = fun a ->
  match a with
  | X -> function ?
  | Y -> fun _ -> 0
|hole} in
      let _, _, _, _, nested_fn_spliced = decode_and_splice_split_cli nested_fn_src in
      Terms.reset_state ();
      let parsed_nested_fn = InvarGenT.parse (Lexing.from_string nested_fn_spliced) in
      let outer_arms = List.find_map (function
          | Terms.LetVal (_, Terms.PVar ("f", _),
              Terms.Lam (_, [_, _, Terms.App (Terms.Lam (_, cls, _), _, _)], _),
              _, _) -> Some (List.length cls)
          | _ -> None) parsed_nested_fn in
      assert_equal ~msg:"outer match arms for function ?"
        ~printer:(function None -> "None" | Some n -> string_of_int n) (Some 2) outer_arms;
      let nested_fn_filled =
        replace_once ~sub:"| False -> ?" ~by:"| False -> 0"
          (replace_once ~sub:"| True -> ?" ~by:"| True -> 0" nested_fn_spliced) in
      let _, nested_fn_annot = infer_source ~check:true nested_fn_filled in
      check_and_run nested_fn_annot;
      (* 2. efunction ? in first arm of outer match keeps second outer arm outside replacement. *)
      let nested_efn_src = outer_hdr ^ {hole|let f : Outer → Bool → ∃k[0 ≤ k]. Integer k = fun a ->
  match a with
  | X -> efunction ?
  | Y -> (efunction | True -> 0 | False -> 1)
|hole} in
      let _, _, _, _, nested_efn_spliced = decode_and_splice_split_cli nested_efn_src in
      Terms.reset_state ();
      let parsed_nested_efn = InvarGenT.parse (Lexing.from_string nested_efn_spliced) in
      let outer_earms = List.find_map (function
          | Terms.LetVal (_, Terms.PVar ("f", _),
              Terms.Lam (_, [_, _, Terms.App (Terms.Lam (_, cls, _), _, _)], _),
              _, _) -> Some (List.length cls)
          | _ -> None) parsed_nested_efn in
      assert_equal ~msg:"outer match arms for efunction ?"
        ~printer:(function None -> "None" | Some n -> string_of_int n) (Some 2) outer_earms;
      let nested_efn_filled =
        replace_once ~sub:"| False -> ?" ~by:"| False -> 1"
          (replace_once ~sub:"| True -> ?" ~by:"| True -> 0" nested_efn_spliced) in
      let _, nested_efn_annot = infer_source ~check:true nested_efn_filled in
      check_and_run nested_efn_annot;
      (* 3. Comment between keyword and ? is preserved in replacement. *)
      let avl_hdr = avl_before "let height" in
      let comment_fn = avl_hdr ^ "let height : ∀a, n. Avl (a, n) → Integer n = function (* tree *) ?\n" in
      let _, _, _, (_, _, c_rep), c_spliced = decode_and_splice_split_cli comment_fn in
      assert_bool ("comment lost:\n" ^ c_rep) (contains c_rep "(* tree *)");
      let c_filled =
        replace_once ~sub:"| Node (avl_1, x_1, avl_2, integer_1) -> ?" ~by:"| Node (avl_1, x_1, avl_2, integer_1) -> integer_1"
          (replace_once ~sub:"| Empty -> ?" ~by:"| Empty -> 0" c_spliced) in
      ignore (infer_source ~check:true c_filled);
      let comment_efn = avl_hdr ^
        "let height_ex : ∀a, n. Avl (a, n) → ∃i[i = n]. Integer i = efunction (* tree *) ?\n" in
      let _, _, _, (_, _, ce_rep), ce_spliced = decode_and_splice_split_cli comment_efn in
      assert_bool ("comment lost:\n" ^ ce_rep) (contains ce_rep "(* tree *)");
      let ce_filled =
        replace_once ~sub:"| Node (avl_1, x_1, avl_2, integer_1) -> ?" ~by:"| Node (avl_1, x_1, avl_2, integer_1) -> integer_1"
          (replace_once ~sub:"| Empty -> ?" ~by:"| Empty -> 0" ce_spliced) in
      ignore (infer_source ~check:true ce_filled);
      (* 4. Immediately applied (function ?) arg: replacement excludes arg and checks after fill. *)
      let applied_src = avl_hdr ^ "let cmp = fun x y -> (function ?) (compare x y)\n" in
      let _, _, app_arms, (abeg, aend, _), app_spliced = decode_and_splice_split_cli applied_src in
      assert_equal ~msg:"applied span excludes arg" ~printer:Fun.id
        "function ?" (String.sub applied_src abeg (aend - abeg));
      assert_equal ~msg:"applied arms"
        ["LT", false; "EQ", false; "GT", false] app_arms;
      let app_filled =
        replace_once ~sub:"| GT -> ?" ~by:"| GT -> False"
          (replace_once ~sub:"| EQ -> ?" ~by:"| EQ -> True"
             (replace_once ~sub:"| LT -> ?" ~by:"| LT -> False" app_spliced)) in
      ignore (infer_source ~check:true app_filled);
      (* 5. Directly applied (function ?) on existential package reports open-with-let diagnostic. *)
      let pkg_src = {hole|datatype T : int
datacons A : ∀k[k = 0]. Integer k ⟶ T k
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
external let produce : Integer 0 → ∃k[1 ≤ k]. T k = "fun _ -> B 1"
let f x = (function ?) (produce x)
|hole} in
      let status, out, _, _ = run_hole_cli ~args:["-holes_json"] pkg_src in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      let doc = decode_strict_utf8_json out in
      let split = match jfield "holes" doc with
        | `Arr [h] -> jfield "split" h
        | _ -> assert_failure "expected one hole" in
      (match jfield "reason" split with
       | `Str msg -> assert_bool msg (contains msg "open it with let first")
       | _ -> assert_failure "expected existential reason");
      assert_equal `Null (jfield "replacement" split));
  "#678: CLI, Horn, OCaml export, and infer_prog refuse function ? and efunction ?" >:: (fun () ->
      assert_split_refusals ~expected_arm:"| True -> ?" ~label:"function ?"
        "let f : Bool → Bool = function ?\n";
      assert_split_refusals ~expected_arm:"| True -> ?" ~label:"efunction ?"
        "let f : Bool → ∃k[0 ≤ k]. Integer k = efunction ?\n");
  "#679: AVL height, min_binding, and remove_min_binding with ?[left] pin text, JSON, splice check, and negative controls" >:: (fun () ->
      let avl_hdr = avl_before "let height" in
      let height_src = avl_hdr ^
        "let height : ∀a, n. Avl (a, n) → Integer n = function\n\
         \  | Empty -> 0\n\
         \  | Node (left, x, r, h) -> ?[left]\n" in
      assert_hole_report height_src {hole|File "<src>", line 20, characters 28-35:
Hole in height : ∀n, a. Avl (a, n) → Integer n
  goal: Integer n
  given: k + 1 = n ∧ k=max (i, j) ∧ 0 ≤ i ∧ 0 ≤ j ∧ j ≤ i + 2 ∧ i ≤ j + 2
  h : Integer (k + 1)
  r : Avl (a, j)
  x : a
  left : Avl (a, i)
  split on Avl (a, i):
    | Node ((Empty as left), x, r, h) -> ?
      goal: Integer n
      given: 0 = i ∧ k + 1 = n ∧ k=max (i, j) ∧ 0 ≤ i ∧ 0 ≤ j ∧ j ≤ i + 2 ∧ i ≤ j + 2
      h : Integer (k + 1)
      r : Avl (a, j)
      x : a
      left : Avl (a, i)
    | Node ((Node (avl_1, x_1, avl_2, integer_1) as left), x, r, h) -> ?
      goal: Integer n
      given: m + 1 = i ∧ k + 1 = n ∧ k=max (i, j) ∧ 0 ≤ i ∧ 0 ≤ j ∧ j ≤ i + 2 ∧ i ≤ j + 2 ∧ m=max (l, n1) ∧ l ≤ n1 + 2 ∧ n1 ≤ l + 2 ∧ 0 ≤ n1 ∧ 0 ≤ l
      h : Integer (k + 1)
      r : Avl (a, j)
      x : a
      left : Avl (a, i)
      avl_1 : Avl (a, l)
      x_1 : a
      avl_2 : Avl (a, n1)
      integer_1 : Integer (m + 1)
  in scope:
    compare : ∀a. a → a → LinOrder
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole};
      let h, _, arms, (beg, end_, rep_text), spliced = decode_and_splice_split_cli height_src in
      let q_idx = String.index height_src '?' in
      assert_equal ~msg:"report start keyed to ?[left]" ~printer:string_of_int q_idx (joffset (jfield "start" h));
      assert_equal ~msg:"report end keyed to ?[left]" ~printer:string_of_int (q_idx + 7) (joffset (jfield "end" h));
      assert_equal ~msg:"replacement spans arm excluding bar" ~printer:Fun.id
        "Node (left, x, r, h) -> ?[left]" (String.sub height_src beg (end_ - beg));
      assert_equal ~msg:"bytes before arm unchanged" ~printer:Fun.id
        (String.sub height_src 0 beg) (String.sub spliced 0 beg);
      assert_equal ~msg:"bytes after arm unchanged" ~printer:Fun.id
        (String.sub height_src end_ (String.length height_src - end_))
        (String.sub spliced (beg + String.length rep_text) (String.length height_src - end_));
      assert_equal ~msg:"replacement text" ~printer:Fun.id
        "Node ((Empty as left), x, r, h) -> ?\n| Node ((Node (avl_1, x_1, avl_2, integer_1) as left), x, r, h) -> ?"
        rep_text;
      assert_equal ~printer:(fun xs -> String.concat ", " (List.map fst xs))
        ["Node ((Empty as left), x, r, h)", false;
         "Node ((Node (avl_1, x_1, avl_2, integer_1) as left), x, r, h)", false] arms;
      Terms.reset_state ();
      let reparsed = InvarGenT.parse (Lexing.from_string spliced) in
      let fill_count =
        List.length (List.concat_map (Terms.struct_item_holes ~filter:(function Terms.Fill -> true | _ -> false)) reparsed) in
      let field_count =
        List.length (List.concat_map (Terms.struct_item_holes ~filter:(function Terms.Field_split _ -> true | _ -> false)) reparsed) in
      assert_equal ~msg:"unfilled splice fill holes" ~printer:string_of_int 2 fill_count;
      assert_equal ~msg:"unfilled splice field-split requests" ~printer:string_of_int 0 field_count;
      let filled =
        replace_once ~sub:"Node ((Node (avl_1, x_1, avl_2, integer_1) as left), x, r, h) -> ?"
          ~by:"Node ((Node (avl_1, x_1, avl_2, integer_1) as left), x, r, h) -> h"
          (replace_once ~sub:"Node ((Empty as left), x, r, h) -> ?"
             ~by:"Node ((Empty as left), x, r, h) -> h" spliced) in
      let sigs, annot = infer_source ~check:true filled in
      assert_bool "height signature"
        (signature_tokens "∀n, a. Avl (a, n) → Integer n"
         = signature_tokens (Format.asprintf "%a" Terms.pr_typscheme (List.assoc "height" sigs)));
      check_and_run annot;
      let status, _, _, _ = run_hole_cli ~args:["-no_ml"; "-no_sig"] filled in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 0) status;
      (* Negative controls on height: wrong fill and spurious assert false. *)
      let wrong_fill =
        replace_once ~sub:"Node ((Node (avl_1, x_1, avl_2, integer_1) as left), x, r, h) -> ?"
          ~by:"Node ((Node (avl_1, x_1, avl_2, integer_1) as left), x, r, h) -> 0"
          (replace_once ~sub:"Node ((Empty as left), x, r, h) -> ?"
             ~by:"Node ((Empty as left), x, r, h) -> h" spliced) in
      assert_rejected "wrong inner Node fill 0" Num_abduction
        (fun () -> ignore (infer_source ~check:true wrong_fill));
      let spurious_af =
        replace_once ~sub:"Node ((Node (avl_1, x_1, avl_2, integer_1) as left), x, r, h) -> ?"
          ~by:"Node ((Node (avl_1, x_1, avl_2, integer_1) as left), x, r, h) -> h"
          (replace_once ~sub:"Node ((Empty as left), x, r, h) -> ?"
             ~by:"Node ((Empty as left), x, r, h) -> assert false" spliced) in
      assert_rejected "spurious assert false in reachable inner Empty arm"
        Reachable_assert
        (fun () -> ignore (infer_source ~check:true spurious_af));
      (* AVL min_binding (function) and remove_min_binding (efunction) using preserved [left] alias. *)
      let min_src = avl_hdr ^
        "let rec min_binding : ∀n, a[1 ≤ n]. Avl (a, n) → a = function\n\
         \  | Empty -> assert false\n\
         \  | Node (left, x, r, _) -> ?[left]\n" in
      let _, _, _, _, min_spliced = decode_and_splice_split_cli min_src in
      let min_filled =
        replace_once ~sub:"Node ((Node (avl_1, x_1, avl_2, integer_1) as left), x, r, _) -> ?"
          ~by:"Node ((Node (avl_1, x_1, avl_2, integer_1) as left), x, r, _) -> min_binding left"
          (replace_once ~sub:"Node ((Empty as left), x, r, _) -> ?"
             ~by:"Node ((Empty as left), x, r, _) -> x" min_spliced) in
      let min_sigs, min_annot = infer_source ~check:true min_filled in
      assert_bool "min_binding signature"
        (signature_tokens "∀n, a[1 ≤ n]. Avl (a, n) → a"
         = signature_tokens (Format.asprintf "%a" Terms.pr_typscheme (List.assoc "min_binding" min_sigs)));
      check_and_run min_annot;
      let rem_src = avl_before "let rec remove_min_binding" ^
        "let rec remove_min_binding : ∀n, a[1 ≤ n]. Avl (a, n) → ∃k[0 ≤ k ∧ k ≤ n ∧ n ≤ k + 1]. Avl (a, k) = efunction\n\
         \  | Empty -> assert false\n\
         \  | Node (left, x, r, _) -> ?[left]\n" in
      let _, _, _, _, rem_spliced = decode_and_splice_split_cli rem_src in
      let rem_filled =
        replace_once ~sub:"Node ((Node (avl_1, x_1, avl_2, integer_1) as left), x, r, _) -> ?"
          ~by:"Node ((Node (avl_1, x_1, avl_2, integer_1) as left), x, r, _) ->\n\
              \    let l' = remove_min_binding left in\n\
              \    eif height r <= height l' + 2 then create l' x r else rotl l' x r"
          (replace_once ~sub:"Node ((Empty as left), x, r, _) -> ?"
             ~by:"Node ((Empty as left), x, r, _) -> r" rem_spliced) in
      let rem_sigs, rem_annot = infer_source ~check:true rem_filled in
      assert_bool "remove_min_binding signature"
        (signature_tokens "∀n, a[1 ≤ n]. Avl (a, n) → ∃k[0 ≤ k ∧ k ≤ n ∧ n ≤ k + 1].Avl (a, k)"
         = signature_tokens (Format.asprintf "%a" Terms.pr_typscheme (List.assoc "remove_min_binding" rem_sigs)));
      check_and_run rem_annot);
  "#679: parity between ?[name] and explicit nested match name with ?" >:: (fun () ->
      let assert_field_parity ~label ~field_src ~nested_src =
        assert_split_parity ~label ~actual_src:field_src ~ref_src:nested_src () in
      let avl_hdr = avl_before "let height" in
      assert_field_parity ~label:"avl height"
        ~field_src:(avl_hdr ^ "let height : ∀a, n. Avl (a, n) → Integer n = function | Empty -> 0 | Node (left, x, r, h) -> ?[left]\n")
        ~nested_src:(avl_hdr ^ "let height : ∀a, n. Avl (a, n) → Integer n = function | Empty -> 0 | Node (left, x, r, h) -> match left with ?\n");
      assert_field_parity ~label:"avl pos refutation"
        ~field_src:(avl_hdr ^ "let f : ∀n, a[2 ≤ n]. Avl (a, n) → a = function | Empty -> assert false | Node (left, x, Empty, h) -> ?[left] | Node (l, x, Node (_, _, _, _), h) -> x\n")
        ~nested_src:(avl_hdr ^ "let f : ∀n, a[2 ≤ n]. Avl (a, n) → a = function | Empty -> assert false | Node (left, x, Empty, h) -> match left with ? | Node (l, x, Node (_, _, _, _), h) -> x\n");
      assert_field_parity ~label:"avl efunction"
        ~field_src:(avl_hdr ^ "let keep : ∀n, a[1 ≤ n]. Avl (a, n) → ∃k[1 ≤ k ∧ k = n]. Avl (a, k) = efunction | Empty -> assert false | Node (left, x, r, h) -> ?[left]\n")
        ~nested_src:(avl_hdr ^ "let keep : ∀n, a[1 ≤ n]. Avl (a, n) → ∃k[1 ≤ k ∧ k = n]. Avl (a, k) = efunction | Empty -> assert false | Node (left, x, r, h) -> ematch left with ?\n");
      assert_field_parity ~label:"tuple Bool"
        ~field_src:"let f : ∀a. (Bool, a) → a = function | (b, x) -> ?[b]\n"
        ~nested_src:"let f : ∀a. (Bool, a) → a = function | (b, x) -> match b with ?\n");
  "#679: tuple splits, unary constructors, shared-index refutation, numeric refutation, and inconclusive budget control" >:: (fun () ->
      (* 1. Tuple (Bool, a), parenthesised and unparenthesised. *)
      let tup_src = "let f : ∀a. (Bool, a) → a = function\n  | (b, x) -> ?[b]\n" in
      let _, _, tup_arms, _, tup_spliced = decode_and_splice_split_cli tup_src in
      assert_equal ~printer:(fun xs -> String.concat ", " (List.map fst xs))
        ["((True as b), x)", false; "((False as b), x)", false] tup_arms;
      let tup_filled =
        replace_once ~sub:"((False as b), x) -> ?" ~by:"((False as b), x) -> x"
          (replace_once ~sub:"((True as b), x) -> ?" ~by:"((True as b), x) -> x" tup_spliced) in
      let _, tup_annot = infer_source ~check:true tup_filled in
      check_and_run tup_annot;
      let unpar_src = "let f : ∀a. (Bool, a) → a = function\n  | b, x -> ?[b]\n" in
      let _, _, _, (_, _, unpar_rep), unpar_spliced = decode_and_splice_split_cli unpar_src in
      assert_equal ~printer:Fun.id "(True as b), x -> ?\n| (False as b), x -> ?" unpar_rep;
      let unpar_filled =
        replace_once ~sub:"(False as b), x -> ?" ~by:"(False as b), x -> x"
          (replace_once ~sub:"(True as b), x -> ?" ~by:"(True as b), x -> x" unpar_spliced) in
      let _, unpar_annot = infer_source ~check:true unpar_filled in
      check_and_run unpar_annot;
      (* 2. Tuple-valued field (Tuple_family) and datatype field under a unary constructor. *)
      let box_hdr = "datatype Box : type\ndatacons Box : ∀a. a ⟶ Box a\n" in
      let box_tup_src = box_hdr ^ "let f : ∀a, b. Box (a, b) → a = function\n  | Box p -> ?[p]\n" in
      let _, _, box_tup_arms, (_, _, box_tup_rep), box_tup_spliced =
        decode_and_splice_split_cli box_tup_src in
      assert_equal ~printer:(fun xs -> String.concat ", " (List.map fst xs))
        ["Box ((x_1, x_2) as p)", false] box_tup_arms;
      assert_equal ~printer:Fun.id "Box ((x_1, x_2) as p) -> ?" box_tup_rep;
      let box_tup_filled = replace_once ~sub:"-> ?" ~by:"-> x_1" box_tup_spliced in
      let _, box_tup_annot = infer_source ~check:true box_tup_filled in
      check_and_run box_tup_annot;
      let box_avl_src = avl_before "let height" ^ box_hdr ^
        "let f : ∀a, n. Box (Avl (a, n)) → Integer n = function\n  | Box left -> ?[left]\n" in
      let _, _, _, (_, _, box_avl_rep), box_avl_spliced =
        decode_and_splice_split_cli box_avl_src in
      assert_equal ~printer:Fun.id
        "Box (Empty as left) -> ?\n| Box (Node (avl_1, x_1, avl_2, integer_1) as left) -> ?" box_avl_rep;
      let box_avl_filled =
        replace_once ~sub:"Box (Node (avl_1, x_1, avl_2, integer_1) as left) -> ?"
          ~by:"Box (Node (avl_1, x_1, avl_2, integer_1) as left) -> integer_1"
          (replace_once ~sub:"Box (Empty as left) -> ?"
             ~by:"Box (Empty as left) -> 0" box_avl_spliced) in
      let _, box_avl_annot = infer_source ~check:true box_avl_filled in
      check_and_run box_avl_annot;
      (* 3. Shared-index Tag / Both refutation and reopening. *)
      let tag_hdr =
        "datatype Tag : type\n\
         datacons A : Tag (Integer 0)\n\
         datacons B : Tag Bool\n\
         datatype Pair\n\
         datacons Both : ∀a. Tag a * Tag a ⟶ Pair\n" in
      let tag_refute_src = tag_hdr ^
        "let f : Pair → Integer 0 = function\n  | Both (A, t) -> ?[t]\n  | Both (B, _) -> 0\n" in
      let _, _, tag_arms, _, tag_spliced = decode_and_splice_split_cli tag_refute_src in
      assert_equal ~msg:"Both (A, t) refutes B"
        ["Both (A, (A as t))", false; "Both (A, (B as t))", true] tag_arms;
      assert_bool ("B assert false missing:\n" ^ tag_spliced)
        (contains tag_spliced "Both (A, (B as t)) -> assert false");
      let tag_filled = replace_once ~sub:"Both (A, (A as t)) -> ?" ~by:"Both (A, (A as t)) -> 0" tag_spliced in
      let _, tag_annot = infer_source ~check:true tag_filled in
      check_and_run tag_annot;
      let tag_open_src = tag_hdr ^
        "let f : Pair → Integer 0 = function\n  | Both (u, t) -> ?[t]\n" in
      let _, _, tag_open_arms, _, _ = decode_and_splice_split_cli tag_open_src in
      assert_equal ~msg:"Both (u, t) keeps both A and B open"
        ["Both (u, (A as t))", false; "Both (u, (B as t))", false] tag_open_arms;
      (* 4. AVL numeric outer-fact refutation preserving surrounding alternatives. *)
      let avl_refute_src = avl_before "let height" ^
        "let f : ∀a, n[2 ≤ n]. Avl (a, n) → a = function\n\
         \  | Empty -> assert false\n\
         \  | Node (left, x, Empty, h) -> ?[left]\n\
         \  | Node (l, x, Node (_, _, _, _), h) -> x\n" in
      let _, _, avl_ref_arms, _, avl_ref_spliced = decode_and_splice_split_cli avl_refute_src in
      assert_equal ~msg:"Node (left, x, Empty, h) under 2<=n refutes Empty"
        ["Node ((Empty as left), x, Empty, h)", true;
         "Node ((Node (avl_1, x_1, avl_2, integer_1) as left), x, Empty, h)", false] avl_ref_arms;
      assert_bool "surrounding Empty arm kept" (contains avl_ref_spliced "  | Empty -> assert false\n");
      assert_bool "surrounding Node arm kept" (contains avl_ref_spliced "\n  | Node (l, x, Node (_, _, _, _), h) -> x\n");
      let avl_ref_filled =
        replace_once ~sub:"Node ((Node (avl_1, x_1, avl_2, integer_1) as left), x, Empty, h) -> ?"
          ~by:"Node ((Node (avl_1, x_1, avl_2, integer_1) as left), x, Empty, h) -> x_1" avl_ref_spliced in
      let _, avl_ref_annot = infer_source ~check:true avl_ref_filled in
      check_and_run avl_ref_annot;
      (* 5. Inconclusive refutation under zero-row reporting budget stays Open. *)
      let proj_src =
        "datatype Inner : int\n\
         datacons Bad : ∀k[k ≤ 0]. Integer k ⟶ Inner k\n\
         datacons Good : ∀k[1 ≤ k]. Integer k ⟶ Inner k\n\
         datatype Outer\n\
         datacons Wrap : ∀m, n[1 ≤ m ∧ m ≤ n]. Integer m * Inner n ⟶ Outer\n\
         let f : Outer → Integer 0 = function\n\
         \  | Wrap (a, inner) -> ?[inner]\n" in
      let run_budget ~report_rows =
        let saved = !GuardBudget.search_max_rows in
        Fun.protect ~finally:(fun () -> GuardBudget.search_max_rows := saved) (fun () ->
            Terms.reset_state ();
            Infer.reset_state ();
            let reports = ref [] in
            let accept items =
              if List.exists (function Terms.ILetVal _ | Terms.ILetRecVal _ -> true | _ -> false) items then
                GuardBudget.search_max_rows := report_rows;
              Proposer.Accepted in
            ignore (infer_program ~check:false ~accept
                      ~on_holes:(fun rs -> reports := rs @ !reports)
                      (InvarGenT.parse (Lexing.from_string proj_src)));
            match !reports with
            | [{ Holes.split = Some { Holes.arms; _ }; _ }] ->
              List.map (fun (p, a) ->
                  Holes.one_line Terms.pr_pat p,
                  match a with Holes.Impossible -> true | Holes.Open _ -> false) arms
            | _ -> assert_failure "expected one field-split report") in
      assert_equal ~msg:"normal budget refutes Bad via projection 1 <= m <= n <= 0"
        ["Bad _", true; "Good integer_1", false] (run_budget ~report_rows:8192);
      assert_equal ~msg:"zero-row budget leaves Bad open when projection is inconclusive"
        ["Bad integer_1", false; "Good integer_1", false] (run_budget ~report_rows:0));
  "#679: name-capture avoidance, guard order preservation, observable runtime trace, and negative controls" >:: (fun () ->
      (* 1. Enclosing [integer_1] in guard + overlapping earlier/later arms + observable runtime trace. *)
      let guard_trace_src =
        "datatype Box : int\n\
         datacons Zero : Box 0\n\
         datacons Wrap : ∀k[0 ≤ k]. Integer k * Integer k ⟶ Box (k + 1)\n\
         external let obs : ∀k. String → Integer k → Integer k =\n\
         \  \"fun tag n -> Printf.printf \\\"%s:%d;\\\" tag n; n\"\n\
         let f : ∀n, m, i[0 ≤ m ∧ 0 ≤ i]. Integer m → (Box n, Integer i) → ∃j[0 ≤ j]. Integer j = fun integer_1 p ->\n\
         \  ematch p with\n\
         \  | (Zero, y) when obs \"g1\" y <= 0 -> 1\n\
         \  | (b, y) when obs \"g2\" integer_1 <= y -> ?[b]\n\
         \  | (Wrap (_, _), y) when obs \"g3\" y <= integer_1 -> 3\n\
         \  | (_, y) -> 4\n" in
      let _, _, trace_arms, (_, _, trace_rep), trace_spliced =
        decode_and_splice_split_cli guard_trace_src in
      assert_equal ~msg:"fresh binders skip outer integer_1"
        ["((Zero as b), y)", false; "((Wrap (integer_2, integer_3) as b), y)", false] trace_arms;
      assert_bool ("guard must be copied onto both expanded arms:\n" ^ trace_rep)
        (contains trace_rep "((Zero as b), y) when obs \"g2\" integer_1 <= y -> ?"
         && contains trace_rep "((Wrap (integer_2, integer_3) as b), y) when obs \"g2\" integer_1 <= y -> ?");
      let driver =
        "\nlet r1 = f 10 (Zero, 0)\n\
         let r2 = f 10 (Zero, 5)\n\
         let r3 = f 10 (Wrap (1, 1), 5)\n\
         let r4 = f 2 (Wrap (100, 100), 5)\n\
         let _ = let v1 = r1 in let _ = obs \"res1\" v1 in ()\n\
         let _ = let v2 = r2 in let _ = obs \"res2\" v2 in ()\n\
         let _ = let v3 = r3 in let _ = obs \"res3\" v3 in ()\n\
         let _ = let v4 = r4 in let _ = obs \"res4\" v4 in ()\n" in
      let trace_filled =
        replace_once ~sub:"((Wrap (integer_2, integer_3) as b), y) when obs \"g2\" integer_1 <= y -> ?"
          ~by:"((Wrap (integer_2, integer_3) as b), y) when obs \"g2\" integer_1 <= y -> 21"
          (replace_once ~sub:"((Zero as b), y) when obs \"g2\" integer_1 <= y -> ?"
             ~by:"((Zero as b), y) when obs \"g2\" integer_1 <= y -> 20" trace_spliced) ^ driver in
      let _, trace_annot = infer_source ~check:true trace_filled in
      let expected_trace =
        "g1:0;g1:5;g2:10;g2:10;g3:5;g2:2;res1:1;res2:4;res3:3;res4:21;" in
      check_and_run ~expect_output:expected_trace trace_annot;
      (* Name-capture negative control: binding integer_1 in Wrap silently captures outer integer_1
         even while passing typechecking and z3, altering which guard runs and the result. *)
      let captured =
        replace_once ~sub:"Wrap (integer_2, integer_3)" ~by:"Wrap (integer_1, integer_2)" trace_filled in
      let _, cap_annot = infer_source ~check:true captured in
      let captured_trace =
        "g1:0;g1:5;g2:10;g2:1;g2:100;g3:5;res1:1;res2:4;res3:21;res4:4;" in
      check_and_run ~expect_output:captured_trace cap_annot;
      assert_bool "naive capture alters guard sequence and result" (captured_trace <> expected_trace);
      (* 2. Sibling avl_1 and x_1 avoidance. *)
      let sib_src = avl_before "let height" ^
        "let f : ∀a, n[1 ≤ n]. Avl (a, n) → a = function\n\
         \  | Empty -> assert false\n\
         \  | Node (left, x_1, avl_1, h) -> ?[left]\n" in
      let _, _, sib_arms, _, sib_spliced = decode_and_splice_split_cli sib_src in
      assert_equal ~msg:"fresh binders skip sibling avl_1 and x_1"
        ["Node ((Empty as left), x_1, avl_1, h)", false;
         "Node ((Node (avl_2, x_2, avl_3, integer_1) as left), x_1, avl_1, h)", false] sib_arms;
      let sib_filled =
        replace_once ~sub:"Node ((Node (avl_2, x_2, avl_3, integer_1) as left), x_1, avl_1, h) -> ?"
          ~by:"Node ((Node (avl_2, x_2, avl_3, integer_1) as left), x_1, avl_1, h) -> x_1"
          (replace_once ~sub:"Node ((Empty as left), x_1, avl_1, h) -> ?"
             ~by:"Node ((Empty as left), x_1, avl_1, h) -> x_1" sib_spliced) in
      let _, sib_annot = infer_source ~check:true sib_filled in
      check_and_run sib_annot;
      (* 3. Guarded refutation preserves when guard on refuted arm; dropping it fails. *)
      let guarded_ref_src = avl_before "let height" ^
        "external let emit : String → () = \"fun s -> Printf.printf \\\"%s;\\\" s\"\n\
         let f : ∀a, n. Avl (a, n) → a → a = fun t d ->\n\
         \  match t with\n\
         \  | Empty -> d\n\
         \  | Node (left, x, Empty, h) when 2 <= h -> ?[left]\n\
         \  | Node (Empty, x, Empty, h) when 1 <= h -> x\n\
         \  | Node (_, _, _, _) -> d\n" in
      let _, _, gref_arms, (_, _, gref_rep), gref_spliced =
        decode_and_splice_split_cli guarded_ref_src in
      assert_equal ~msg:"guarded Node refutes Empty under 2 <= h"
        ["Node ((Empty as left), x, Empty, h)", true;
         "Node ((Node (avl_1, x_1, avl_2, integer_1) as left), x, Empty, h)", false] gref_arms;
      assert_bool ("refuted arm must keep when 2 <= h:\n" ^ gref_rep)
        (contains gref_rep "Node ((Empty as left), x, Empty, h) when 2 <= h -> assert false");
      let gref_filled =
        replace_once ~sub:"Node ((Node (avl_1, x_1, avl_2, integer_1) as left), x, Empty, h) when 2 <= h -> ?"
          ~by:"Node ((Node (avl_1, x_1, avl_2, integer_1) as left), x, Empty, h) when 2 <= h -> x_1"
          gref_spliced ^
        "\nlet t1 = Node (Empty, \"arm3\", Empty, 1)\n\
         let t2 = Node (Node (Empty, \"arm2b\", Empty, 1), \"outer\", Empty, 2)\n\
         let _ = emit (f t1 \"fallback\")\n\
         let _ = emit (f t2 \"fallback\")\n" in
      let _, gref_annot = infer_source ~check:true gref_filled in
      check_and_run ~expect_output:"arm3;arm2b;" gref_annot;
      (* Guard-order negative control: dropping [when 2 <= h] on the refuted arm is rejected. *)
      let dropped_guard =
        replace_once
          ~sub:"Node ((Empty as left), x, Empty, h) when 2 <= h -> assert false"
          ~by:"Node ((Empty as left), x, Empty, h) -> assert false"
          gref_filled in
      assert_rejected "dropping when guard on refuted arm makes assert false reachable"
        Reachable_assert
        (fun () -> ignore (infer_source ~check:true dropped_guard)));
  "#679: source fidelity (barless first arm, grouped pattern, comments, Unicode, nested match, applied function)" >:: (fun () ->
      let avl_hdr = avl_before "let height" in
      (* 1. Barless first arm + Unicode + multiline comments. *)
      let barless_src = avl_hdr ^
        "(* α — leading Unicode comment *)\n\
         let height : ∀a, n. Avl (a, n) → Integer n = function\n\
         \  Node (left (* left\n\
         \     subtree *), x, r, h) -> (* split *) ?[left]\n\
         \  | Empty -> 0\n" in
      let _, _, _, (beg, end_, rep_text), barless_spliced =
        decode_and_splice_split_cli barless_src in
      assert_bool "leading bar not duplicated" (not (String.starts_with ~prefix:"|" rep_text));
      assert_bool "multiline comment preserved" (contains rep_text "(* left\n     subtree *)");
      assert_bool "arrow comment preserved" (contains rep_text "(* split *)");
      assert_equal ~printer:Fun.id (String.sub barless_src 0 beg) (String.sub barless_spliced 0 beg);
      assert_equal ~printer:Fun.id
        (String.sub barless_src end_ (String.length barless_src - end_))
        (String.sub barless_spliced (beg + String.length rep_text) (String.length barless_src - end_));
      let barless_filled =
        replace_once ~sub:"(* split *) ?" ~by:"h"
          (replace_once ~sub:"(* split *) ?" ~by:"h" barless_spliced) in
      let _, barless_annot = infer_source ~check:true barless_filled in
      check_and_run barless_annot;
      (* 2. Grouped outer pattern [(Node (left, x, r, h))]. *)
      let grouped_src = avl_hdr ^
        "let height : ∀a, n. Avl (a, n) → Integer n = function\n\
         \  | Empty -> 0\n\
         \  | (Node (left, x, r, h)) -> ?[left]\n" in
      let _, _, _, (_, _, grouped_rep), grouped_spliced =
        decode_and_splice_split_cli grouped_src in
      assert_equal ~printer:Fun.id
        "(Node ((Empty as left), x, r, h)) -> ?\n| (Node ((Node (avl_1, x_1, avl_2, integer_1) as left), x, r, h)) -> ?"
        grouped_rep;
      let grouped_filled =
        replace_once ~sub:"-> ?" ~by:"-> h"
          (replace_once ~sub:"-> ?" ~by:"-> h" grouped_spliced) in
      let _, grouped_annot = infer_source ~check:true grouped_filled in
      check_and_run grouped_annot;
      (* 3. Nested match inside outer match keeps outer arms intact. *)
      let nested_src =
        "datatype Outer\n\
         datacons X : Outer\n\
         datacons Y : Outer\n\
         let f : Outer → (Bool, Integer 0) → Integer 0 = fun o p ->\n\
         \  match o with\n\
         \  | X -> (match p with | (b, z) -> ?[b])\n\
         \  | Y -> 0\n" in
      let _, _, _, _, nested_spliced = decode_and_splice_split_cli nested_src in
      Terms.reset_state ();
      let parsed_nested = InvarGenT.parse (Lexing.from_string nested_spliced) in
      let outer_arms = List.find_map (function
          | Terms.LetVal (_, Terms.PVar ("f", _),
              Terms.Lam (_, [_, _, Terms.Lam (_, [_, _, Terms.App (Terms.Lam (_, cls, _), _, _)], _)], _),
              _, _) -> Some (List.length cls)
          | _ -> None) parsed_nested in
      assert_equal ~printer:(function None -> "None" | Some n -> string_of_int n) (Some 2) outer_arms;
      let nested_filled =
        replace_once ~sub:"-> ?" ~by:"-> z"
          (replace_once ~sub:"-> ?" ~by:"-> z" nested_spliced) in
      let _, nested_annot = infer_source ~check:true nested_filled in
      check_and_run nested_annot;
      (* 4. Directly applied function carrying ?[b]. *)
      let applied_src =
        "let f : (Bool, Integer 0) → Integer 0 = fun p ->\n\
         \  (function | (b, z) -> ?[b]) p\n" in
      let _, _, _, _, applied_spliced = decode_and_splice_split_cli applied_src in
      let applied_filled =
        replace_once ~sub:"-> ?" ~by:"-> z"
          (replace_once ~sub:"-> ?" ~by:"-> z" applied_spliced) in
      let _, applied_annot = infer_source ~check:true applied_filled in
      check_and_run applied_annot;
      (* 5. Adjacent keyword after ] receives trailing space so ? does not merge into ?else. *)
      let adj_src =
        "let f : (Bool, Bool) → Bool = fun p ->\n\
         \  if True then match p with | (b, x) -> ?[b]else False\n" in
      let _, _, _, (_, _, adj_rep), adj_spliced = decode_and_splice_split_cli adj_src in
      assert_bool ("expected trailing space before else:\n" ^ adj_rep)
        (String.ends_with ~suffix:" " adj_rep);
      assert_bool ("must not merge into ?else:\n" ^ adj_spliced)
        (not (contains adj_spliced "?else"));
      let adj_filled =
        replace_once ~sub:"-> ?" ~by:"-> x"
          (replace_once ~sub:"-> ?" ~by:"-> x" adj_spliced) in
      let _, adj_annot = infer_source ~check:true adj_filled in
      check_and_run adj_annot;
      (* 6. Escaped quotes and newlines in guard string literals stay intact in text output. *)
      let esc_guard_src =
        "external let obs : ∀k. String → Integer k → Integer k = \"fun _ n -> n\"\n\
         let f : (Bool, Integer 0) → Integer 0 = function\n\
         \  | (b, z) when obs \"a\\\"b\\nc\" z <= 0 -> ?[b]\n\
         \  | (_, z) -> z\n" in
      let st_e, text_e, _, _ = run_hole_cli esc_guard_src in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) st_e;
      assert_bool ("guard string must stay escaped in text output:\n" ^ text_e)
        (contains text_e "when obs \"a\\\"b\\nc\" z <= 0 -> ?");
      (* 7. Text preview preserves original guard source: parenthesized let in tuple
            (no variable capture), assert num/type syntax, and \255 string escape. *)
      let extract_preview_arms text =
        String.split_on_char '\n' text
        |> List.filter_map (fun line ->
            let trimmed = String.trim line in
            if String.starts_with ~prefix:"| " trimmed then Some trimmed else None) in
      let cap_hdr =
        "external let second : ∀a, b. (a, b) → b = \"snd\"\n\
         external let emit : String → () = \"fun s -> Printf.printf \\\"%s;\\\" s\"\n" in
      let cap_src = cap_hdr ^
        "let f : ∀n. (Bool, Integer n) → String = function\n\
         \  | (b, z) when second ((let z = 0 in z), z) <= 0 -> ?[b]\n\
         \  | (_, _) -> \"fallback\"\n" in
      let st_cap, text_cap, _, _ = run_hole_cli cap_src in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) st_cap;
      let cap_arms = extract_preview_arms text_cap in
      assert_equal ~msg:"capture preview arm count" ~printer:string_of_int 2 (List.length cap_arms);
      let cap_filled = cap_hdr ^
        "let f : ∀n. (Bool, Integer n) → String = function\n  "
        ^ String.concat "\n  "
            (List.map (fun arm -> replace_once ~sub:"-> ?" ~by:"-> \"guarded\"" arm) cap_arms)
        ^ "\n  | (_, _) -> \"fallback\"\n\
           let _ = emit (f (True, 1))\n\
           let _ = emit (f (True, 0))\n" in
      let _, cap_annot = infer_source ~check:true cap_filled in
      check_and_run ~expect_output:"fallback;guarded;" cap_annot;
      (* Negative control: dropping the parens around [let z = 0 in z] lets it
         capture the sibling tuple element [z], making the guard fire for z = 1. *)
      let cap_broken =
        replace_once ~sub:"((let z = 0 in z), z)" ~by:"(let z = 0 in z, z)"
          (replace_once ~sub:"((let z = 0 in z), z)" ~by:"(let z = 0 in z, z)" cap_filled) in
      let _, cap_broken_annot = infer_source ~check:true cap_broken in
      check_and_run ~expect_output:"guarded;guarded;" cap_broken_annot;
      let assert_num_src =
        "let f : ∀n. (Bool, Integer n) → Integer n = function\n\
         \  | (b, z) when (assert num 0 <= 0; z) <= 0 -> ?[b]\n\
         \  | (_, z) -> z\n" in
      let st_an, text_an, _, _ = run_hole_cli assert_num_src in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) st_an;
      let an_arms = extract_preview_arms text_an in
      assert_equal ~msg:"assert num preview arm count" ~printer:string_of_int 2 (List.length an_arms);
      assert_bool ("expected assert num in preview:\n" ^ text_an)
        (List.for_all (fun a -> contains a "assert num 0 <= 0") an_arms);
      let an_filled =
        "let f : ∀n. (Bool, Integer n) → Integer n = function\n  "
        ^ String.concat "\n  "
            (List.map (fun arm -> replace_once ~sub:"-> ?" ~by:"-> z" arm) an_arms)
        ^ "\n  | (_, z) -> z\n" in
      ignore (infer_source ~check:true an_filled);
      let assert_ty_src =
        "let f : ∀n. (Bool, Integer n) → Integer n = function\n\
         \  | (b, z) when (assert type z = z; z) <= 0 -> ?[b]\n\
         \  | (_, z) -> z\n" in
      let st_at, text_at, _, _ = run_hole_cli assert_ty_src in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) st_at;
      let at_arms = extract_preview_arms text_at in
      assert_equal ~msg:"assert type preview arm count" ~printer:string_of_int 2 (List.length at_arms);
      assert_bool ("expected assert type in preview:\n" ^ text_at)
        (List.for_all (fun a -> contains a "assert type z = z") at_arms);
      let at_filled =
        "let f : ∀n. (Bool, Integer n) → Integer n = function\n  "
        ^ String.concat "\n  "
            (List.map (fun arm -> replace_once ~sub:"-> ?" ~by:"-> z" arm) at_arms)
        ^ "\n  | (_, z) -> z\n" in
      ignore (infer_source ~check:true at_filled);
      let esc255_src =
        "external let obs : ∀k. String → Integer k → Integer k = \"fun _ n -> n\"\n\
         let f : (Bool, Integer 0) → Integer 0 = function\n\
         \  | (b, z) when obs \"\\255\" z <= 0 -> ?[b]\n\
         \  | (_, z) -> z\n" in
      let st_255, text_255, _, _ = run_hole_cli esc255_src in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) st_255;
      assert_bool ("\\255 guard preview must be valid UTF-8:\n" ^ text_255)
        (String.is_valid_utf_8 text_255);
      assert_bool ("\\255 escape must stay intact in preview:\n" ^ text_255)
        (contains text_255 "when obs \"\\255\" z <= 0 -> ?");
      let arms_255 = extract_preview_arms text_255 in
      let filled_255 =
        "external let obs : ∀k. String → Integer k → Integer k = \"fun _ n -> n\"\n\
         let f : (Bool, Integer 0) → Integer 0 = function\n  "
        ^ String.concat "\n  "
            (List.map (fun arm -> replace_once ~sub:"-> ?" ~by:"-> z" arm) arms_255)
        ^ "\n  | (_, z) -> z\n" in
      ignore (infer_source ~check:true filled_255);
      (* Without [~source], guarded field splits mark the guard preview unavailable
         and omit reconstructed arm text while keeping patterns and goals. *)
      let no_src_text =
        Format.asprintf "%a" (Holes.pr_text ?source:None) (fst (run_hole_obs_test esc255_src)) in
      assert_bool ("no-source preview must be valid UTF-8:\n" ^ no_src_text)
        (String.is_valid_utf_8 no_src_text);
      assert_bool ("no-source preview must note guard preview unavailable:\n" ^ no_src_text)
        (contains no_src_text "guard preview unavailable: guard source unavailable");
      assert_bool ("no-source preview must keep patterns and goals:\n" ^ no_src_text)
        (contains no_src_text "pattern: ((True as b), z)"
         && contains no_src_text "pattern: ((False as b), z)"
         && contains no_src_text "goal: Integer 0");
      assert_bool ("no-source preview must omit reconstructed arm text:\n" ^ no_src_text)
        (not (contains no_src_text "-> ?"));
      (* Non-UTF-8 bytes inside a guard omit reconstructed arm text in CLI output
         (never falling back to lossy [pr_uexpr]) while retaining patterns and goals. *)
      let check_bad_utf8_guard label src =
        let st, text, _, prod = run_hole_cli src in
        assert_equal ~msg:label ~printer:pr_process_status (Unix.WEXITED 1) st;
        assert_equal ~msg:label ~printer:(String.concat ", ") [] prod;
        assert_bool (label ^ ": CLI text must be valid UTF-8:\n" ^ text)
          (String.is_valid_utf_8 text);
        assert_bool (label ^ ": expected guard preview unavailable note:\n" ^ text)
          (contains text "guard preview unavailable: guard source contains non-UTF-8 bytes");
        assert_bool (label ^ ": expected candidate patterns and goals:\n" ^ text)
          (contains text "pattern: ((True as b), z)"
           && contains text "pattern: ((False as b), z)"
           && contains text "goal: Integer");
        assert_bool (label ^ ": reconstructed arm text must be omitted:\n" ^ text)
          (not (contains text "-> ?") && not (contains text "| ((True as b), z)"));
        assert_withheld_json
          ~expected_patterns:["((True as b), z)"; "((False as b), z)"]
          ~reason_substr:"non-UTF-8" src in
      check_bad_utf8_guard "non-UTF-8 comment before sequence let in guard"
        "let f : ∀n. (Bool, Integer n) → Integer n = function\n\
         \  | (b, z) when (* \xff *) ((let z = 0 in ()); z) <= 0 -> ?[b]\n\
         \  | (_, z) -> z\n";
      check_bad_utf8_guard "non-UTF-8 comment before assert num in guard"
        "let f : ∀n. (Bool, Integer n) → Integer n = function\n\
         \  | (b, z) when (* \xff *) (assert num 0 <= 0; z) <= 0 -> ?[b]\n\
         \  | (_, z) -> z\n";
      check_bad_utf8_guard "non-UTF-8 doc comment on let in guard"
        "let f : ∀n. (Bool, Integer n) → Integer n = function\n\
         \  | (b, z) when ((** \xff *) let x = z in x) <= 0 -> ?[b]\n\
         \  | (_, z) -> z\n");
  "#679: withholdings (when ?, when ? <= h, unsplittable types, non-UTF-8) and CLI/OCaml/infer_prog refusals" >:: (fun () ->
      let avl_hdr = avl_before "let height" in
      (* 1. when ? -> ?[left] matches when ? -> match left with ?: detached body is unreached. *)
      let when_q_src = avl_hdr ^
        "let f : ∀a, n. Avl (a, n) → Integer n = function\n\
         \  | Empty -> 0\n\
         \  | Node (left, x, r, h) when ? -> ?[left]\n" in
      let status, out, _, produced = run_hole_cli when_q_src in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_equal ~printer:(String.concat ", ") [] produced;
      assert_bool ("expected guard hole explanation:\n" ^ out)
        (contains out "then branch contains an unresolved hole");
      assert_bool ("expected unreached field split:\n" ^ out)
        (contains out "unreached: typing skipped this code");
      (* 2. Operand hole in when guard withholds replacement while keeping arms. *)
      let when_op_src = avl_hdr ^
        "let f : ∀a, n. Avl (a, n) → Integer n = function\n\
         \  | Empty -> 0\n\
         \  | Node (left, x, r, h) when ? <= h -> ?[left]\n" in
      let status, json_out, err, produced = run_hole_cli ~args:["-holes_json"] when_op_src in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_equal ~printer:(String.concat ", ") [] produced;
      assert_equal ~printer:Fun.id (incomplete_note 2) err;
      let doc = decode_strict_utf8_json json_out in
      let field_hole = match jfield "holes" doc with
        | `Arr [_; h2] -> h2
        | _ -> assert_failure "expected 2 holes in JSON for when ? <= h -> ?[left]" in
      let split = jfield "split" field_hole in
      assert_equal ~msg:"replacement must be null with guard operand hole" `Null (jfield "replacement" split);
      (match jfield "reason" split with
       | `Str msg -> assert_bool msg (contains msg "when guard contains an unresolved hole")
       | _ -> assert_failure "expected string reason for guard operand hole");
      (match jfield "arms" split with
       | `Arr [_; _] -> ()
       | _ -> assert_failure "expected 2 candidate arms despite guard operand hole");
      (* 3. Unsplittable field types withhold edit with reason. *)
      let check_unsplittable label needle src =
        let st, jout, _, prod = run_hole_cli ~args:["-holes_json"] src in
        assert_equal ~msg:label ~printer:pr_process_status (Unix.WEXITED 1) st;
        assert_equal ~msg:label ~printer:(String.concat ", ") [] prod;
        let d = decode_strict_utf8_json jout in
        let sp = match jfield "holes" d with
          | `Arr [h] -> jfield "split" h
          | _ -> assert_failure (label ^ ": expected 1 hole") in
        assert_equal ~msg:(label ^ " replacement") `Null (jfield "replacement" sp);
        match jfield "reason" sp with
        | `Str msg -> assert_bool (label ^ ": " ^ msg) (contains msg needle)
        | _ -> assert_failure (label ^ ": expected reason") in
      check_unsplittable "undetermined TVar" "not determined"
        "let f : ∀a, b. (a, b) → a = function | (x, y) -> ?[x]\n";
      check_unsplittable "function field" "function type"
        "let f : ∀a. ((a → a), a) → a = function | (g, x) -> ?[g]\n";
      check_unsplittable "primitive Integer field" "primitive type Integer"
        "let f : ∀n. (Integer n, Bool) → Bool = function | (k, b) -> ?[k]\n";
      check_unsplittable "existential field" "open it with let first"
        (avl_hdr ^ "let f : ∀a. (∃k[0 ≤ k]. Avl (a, k), a) → a = function | (t, x) -> ?[t]\n");
      (* 4. Sibling-refined field type that cannot satisfy Checker.pat_fits withholds edit,
            while enclosing-arm refinement still emits an edit that checks. *)
      let sib_ref_hdr =
        "datatype Tag : type\n\
         datacons TB : Tag Bool\n\
         datatype Pair\n\
         datacons Pair : ∀a. Tag a * a ⟶ Pair\n" in
      let sib_ref_src = sib_ref_hdr ^
        "let f : Pair → Bool = function | Pair (TB, x) -> ?[x]\n" in
      assert_withheld_json
        ~expected_patterns:["Pair (TB, (True as x))"; "Pair (TB, (False as x))"]
        ~reason_substr:"sibling pattern refinement" sib_ref_src;
      let enc_ref_src = sib_ref_hdr ^
        "let f : ∀a. Tag a → (a, Bool) → Bool = fun tg p ->\n\
         \  match tg with | TB -> (match p with | (x, y) -> ?[x])\n" in
      let _, _, _, _, enc_spliced = decode_and_splice_split_cli enc_ref_src in
      let enc_filled =
        replace_once ~sub:"-> ?" ~by:"-> y"
          (replace_once ~sub:"-> ?" ~by:"-> y" enc_spliced) in
      let _, enc_annot = infer_source ~check:true enc_filled in
      check_and_run enc_annot;
      (* 5. Non-UTF-8 bytes in pattern comment or inside request comment withhold JSON replacement. *)
      assert_withheld_json
        ~expected_patterns:["((True as b), z)"; "((False as b), z)"]
        ~reason_substr:"non-UTF-8"
        "let f : (Bool, Integer 0) → Integer 0 = function\n  | (b (* \xff *), z) -> ?[b]\n";
      assert_withheld_json
        ~expected_patterns:["((True as b), z)"; "((False as b), z)"]
        ~reason_substr:"non-UTF-8"
        "let f : (Bool, Integer 0) → Integer 0 = function\n  | (b, z) -> ?[(* \xff *)b]\n";
      (* 6. CLI, Horn, OCaml export, and infer_prog refuse ?[name]. *)
      assert_split_refusals ~expected_arm:"((True as b), x) -> ?" ~label:"function ?[b]"
        "let f : (Bool, Bool) → Bool = function | (b, x) -> ?[b]\n";
      assert_split_refusals ~expected_arm:"((True as b), x) -> ?" ~label:"efunction ?[b]"
        "let f : (Bool, Bool) → ∃k[0 ≤ k]. Integer k = efunction | (b, x) -> ?[b]\n");
  "#680: Holes.binder_stem_of_typ and Holes.fresh_split_binders unit tests" >:: (fun () ->
      let open Terms in
      let ty_c name args = TCons (CNam name, args) in
      let ty_a = TVar (Defs.VNam (Defs.Type_sort, "a")) in
      let ty_vid = TVar (Defs.VId (Defs.Type_sort, 42)) in
      let ty_ext1 = TCons (Extype 1, []) in
      let ty_ext99 = TCons (Extype 99, []) in
      let ty_alien = Alien (Num_term (NumDefs.Cst (0, 1))) in
      let ty_unit = ty_c "Tuple" [] in
      let ty_pair = ty_c "Tuple" [ty_c "Bool" []; ty_a] in
      let ty_fn = Fun (ty_a, ty_c "Bool" []) in
      List.iter (fun (expected, ty) ->
          assert_equal ~msg:expected ~printer:Fun.id expected (Holes.binder_stem_of_typ ty))
        [ "avl", ty_c "Avl" [ty_a];
          "avl", ty_c "AVL" [ty_a];
          "cpu", ty_c "CPU" [];
          "llist", ty_c "LList" [ty_a];
          "compact_array", ty_c "Compact_array" [ty_a];
          "min01", ty_c "Min01" [];
          "a'", ty_c "A'" [];
          "integer", ty_c "Integer" [];
          "int", ty_c "Int" [];
          "num", ty_c "Num" [];
          "bool", ty_c "Bool" [];
          "string", ty_c "String" [];
          "unit", ty_unit;
          "tuple", ty_pair;
          "fn", ty_fn;
          "x", ty_a;
          "x", ty_vid;
          "x", ty_ext1;
          "x", ty_alien;
          "x", ty_c "" [];
          "x", ty_c "9bad" [];
          "x", ty_c "Bad-Name" [];
          "x", ty_c "_under" [];
        ];
      let show_list = String.concat ", " in
      let avl_fields = [ty_c "Avl" [ty_a]; ty_a; ty_c "Avl" [ty_a]; ty_c "Integer" []] in
      assert_equal ~msg:"AVL Node fields" ~printer:show_list
        ["avl_1"; "x_1"; "avl_2"; "integer_1"]
        (Holes.fresh_split_binders ~used:Aux.Strings.empty avl_fields);
      let used = Aux.Strings.of_list ["avl_1"; "integer_1"; "x_2"] in
      assert_equal ~msg:"occupied ordinals skipped without advancing unrelated stems" ~printer:show_list
        ["avl_2"; "x_1"; "avl_3"; "integer_2"; "x_3"]
        (Holes.fresh_split_binders ~used (avl_fields @ [ty_vid]));
      assert_equal ~msg:"keywords, acronyms, digits, primes, unit, tuple, fn" ~printer:show_list
        ["match_1"; "order_1"; "val_1"; "runtime_failure_1"; "min01_1"; "min01_2"; "a'_1"; "unit_1"; "tuple_1"; "fn_1"]
        (Holes.fresh_split_binders ~used:Aux.Strings.empty
           [ty_c "Match" []; ty_c "Order" []; ty_c "Val" []; ty_c "Runtime_failure" [];
            ty_c "Min01" []; ty_c "Min01" []; ty_c "A'" []; ty_unit; ty_pair; ty_fn]);
      assert_equal ~msg:"independent of internal VId and Extype ids" ~printer:show_list
        (Holes.fresh_split_binders ~used:Aux.Strings.empty [ty_ext1; ty_vid])
        (Holes.fresh_split_binders ~used:Aux.Strings.empty
           [ty_ext99; TVar (Defs.VId (Defs.Type_sort, 7))]));
  "#680: type-directed split binders for instantiated, polymorphic, existential, mixed, and keyword fields" >:: (fun () ->
      let avl_hdr = avl_before "let height" in
      let arm_var_names arm_json =
        match jfield "variables" arm_json with
        | `Arr vs ->
          List.map (fun v -> match jfield "name" v with
              | `Str n -> n
              | _ -> assert_failure "expected string variable name") vs
        | _ -> assert_failure "expected variables array" in
      (* 1. Polymorphic Box a vs concrete Box Bool distinguishes declared and instantiated field types. *)
      let box_hdr = "datatype Box : type\ndatacons Box : ∀a. a ⟶ Box a\n" in
      let _, box_poly_split, box_poly_arms, _, _ =
        decode_and_splice_split_cli (box_hdr ^ "let f : ∀a. Box a → a = function ?\n") in
      assert_equal ~msg:"Box a pattern" ["Box x_1", false] box_poly_arms;
      (match jfield "arms" box_poly_split with
       | `Arr [a] -> assert_equal ~msg:"Box a variables" ~printer:(String.concat ", ") ["x_1"] (arm_var_names a)
       | _ -> assert_failure "expected 1 arm for Box a");
      let _, box_bool_split, box_bool_arms, _, box_bool_spliced =
        decode_and_splice_split_cli (box_hdr ^ "let f : Box Bool → Bool = function ?\n") in
      assert_equal ~msg:"Box Bool pattern" ["Box bool_1", false] box_bool_arms;
      (match jfield "arms" box_bool_split with
       | `Arr [a] -> assert_equal ~msg:"Box Bool variables" ~printer:(String.concat ", ") ["bool_1"] (arm_var_names a)
       | _ -> assert_failure "expected 1 arm for Box Bool");
      let box_bool_filled = replace_once ~sub:"| Box bool_1 -> ?" ~by:"| Box bool_1 -> bool_1" box_bool_spliced in
      check_and_run (snd (infer_source ~check:true box_bool_filled));
      (* Concrete payload in Avl (Bool, n) names payload bool_1 while subtrees stay avl_1, avl_2. *)
      let _, _, avl_bool_arms, _, _ =
        decode_and_splice_split_cli
          (avl_hdr ^ "let f : ∀n. Avl (Bool, n) → Integer n = function ?\n") in
      assert_equal ~msg:"Avl (Bool, n) arms"
        ["Empty", false; "Node (avl_1, bool_1, avl_2, integer_1)", false] avl_bool_arms;
      (* 2. Unknown / existential payload and existential package tuple fields fall back to x_1, x_2. *)
      let dyn_src =
        "datatype Dyn\n\
         datacons Pack : ∀a. a ⟶ Dyn\n\
         let f : Dyn → Bool = function ?\n" in
      let _, _, dyn_arms, _, _ = decode_and_splice_split_cli dyn_src in
      assert_equal ~msg:"existential payload fallback" ["Pack x_1", false] dyn_arms;
      let ex_tup_src = avl_hdr ^
        "let f : ∀a. (∃k[0 ≤ k]. Avl (a, k), Bool) → Bool = function ?\n" in
      let _, _, ex_tup_arms, _, ex_tup_spliced = decode_and_splice_split_cli ex_tup_src in
      assert_equal ~msg:"existential package + Bool tuple" ["(x_1, bool_1)", false] ex_tup_arms;
      let ex_tup_filled = replace_once ~sub:"| (x_1, bool_1) -> ?" ~by:"| (x_1, bool_1) -> bool_1" ex_tup_spliced in
      check_and_run (snd (infer_source ~check:true ex_tup_filled));
      let ex_pair_src = avl_hdr ^
        "let f : ∀a. (∃k[0 ≤ k]. Avl (a, k), ∃m[0 ≤ m]. Avl (a, m)) → Bool = function ?\n" in
      let _, _, ex_pair_arms, _, _ = decode_and_splice_split_cli ex_pair_src in
      assert_equal ~msg:"two existential packages fallback" ["(x_1, x_2)", false] ex_pair_arms;
      (* 3. Function, unit, tuple, and polymorphic payload fields in one constructor. *)
      let mix_src =
        "datatype Mix : type * type\n\
         datacons Mix : ∀a, b. (a → b) * () * (a, b) * a ⟶ Mix (a, b)\n\
         let f : ∀a, b. Mix (a, b) → b = function ?\n" in
      let _, _, mix_arms, _, mix_spliced = decode_and_splice_split_cli mix_src in
      assert_equal ~msg:"mixed fn/unit/tuple/poly fields"
        ["Mix (fn_1, unit_1, tuple_1, x_1)", false] mix_arms;
      let mix_filled =
        replace_once ~sub:"| Mix (fn_1, unit_1, tuple_1, x_1) -> ?"
          ~by:"| Mix (fn_1, unit_1, tuple_1, x_1) -> fn_1 x_1" mix_spliced in
      check_and_run (snd (infer_source ~check:true mix_filled));
      (* 4. Keyword-named types: InvarGenT-only keywords (Order, Test, Int) and uppercase
            OCaml-keyword datatypes (MATCH, VAL, whose OCaml export uses mATCH/vAL while
            type-directed naming lowercases to match_1/val_1) parse, check, compile, and run;
            negative controls prove bare InvarGenT keywords fail parsing and bare val fails
            ocamlc with a syntax error on the same fixture. *)
      let kw_run_src =
        "datatype Order\n\
         datacons MkOrder : Order\n\
         datatype Test\n\
         datacons MkTest : Test\n\
         datatype KwRun\n\
         datacons KwRun : Order * Test * Int ⟶ KwRun\n\
         let f : KwRun → Order = function ?\n" in
      let _, _, kw_run_arms, _, kw_run_spliced = decode_and_splice_split_cli kw_run_src in
      assert_equal ~msg:"InvarGenT keyword stems get _1 suffix"
        ["KwRun (order_1, test_1, int_1)", false] kw_run_arms;
      let kw_run_filled =
        replace_once ~sub:"| KwRun (order_1, test_1, int_1) -> ?"
          ~by:"| KwRun (order_1, test_1, int_1) -> order_1" kw_run_spliced in
      let _, kw_run_annot = infer_source ~check:true kw_run_filled in
      ignore (compile_exported_ml ~run_suffix:"let () = assert (f (KwRun (MkOrder, MkTest, 0)) = MkOrder)" kw_run_annot);
      let bare_order_src = replace_once ~sub:"order_1" ~by:"order" kw_run_filled in
      (Terms.reset_state ();
       match InvarGenT.parse (Lexing.from_string bare_order_src) with
       | _ -> assert_failure "negative control: bare InvarGenT keyword 'order' must fail parsing"
       | exception Defs.Report_toplevel _ -> ());
      let bare_int_src = replace_once ~sub:"int_1" ~by:"int" kw_run_filled in
      (Terms.reset_state ();
       match InvarGenT.parse (Lexing.from_string bare_int_src) with
       | _ -> assert_failure "negative control: bare InvarGenT keyword 'int' must fail parsing"
       | exception Defs.Report_toplevel _ -> ());
      let kw_match_src =
        "datatype MATCH\n\
         datacons MkMatch : MATCH\n\
         datatype VAL\n\
         datacons MkVal : VAL\n\
         datatype KwWrap\n\
         datacons KwWrap : MATCH * VAL ⟶ KwWrap\n\
         let f : KwWrap → VAL = function ?\n" in
      let _, _, kw_match_arms, _, kw_match_spliced = decode_and_splice_split_cli kw_match_src in
      assert_equal ~msg:"MATCH and VAL datatype stems get match_1 and val_1"
        ["KwWrap (match_1, val_1)", false] kw_match_arms;
      let kw_match_filled =
        replace_once ~sub:"| KwWrap (match_1, val_1) -> ?"
          ~by:"| KwWrap (match_1, val_1) -> val_1" kw_match_spliced in
      let _, kw_match_annot = infer_source ~check:true kw_match_filled in
      ignore (compile_exported_ml ~run_suffix:"let () = assert (f (KwWrap (MkMatch, MkVal)) = MkVal)" kw_match_annot);
      let bare_match_src = replace_once ~sub:"match_1" ~by:"match" kw_match_filled in
      (Terms.reset_state ();
       match InvarGenT.parse (Lexing.from_string bare_match_src) with
       | _ -> assert_failure "negative control: bare keyword 'match' must fail parsing"
       | exception Defs.Report_toplevel _ -> ());
      let bare_val_src =
        replace_once ~sub:"val_1" ~by:"val"
          (replace_once ~sub:"val_1" ~by:"val" kw_match_filled) in
      let _, bare_val_annot = infer_source ~check:true bare_val_src in
      let ml = Filename.temp_file "invargent_kw_neg_" ".ml" in
      let err_file = Filename.temp_file "invargent_kw_neg_" ".err" in
      let base = Filename.chop_suffix ml ".ml" in
      Fun.protect ~finally:(fun () ->
          List.iter remove_if_exists [ml; err_file; base ^ ".cmi"; base ^ ".cmo"]) (fun () ->
          let rendered = Terms.pr_to_str (OCaml.pr_ml ~funtys:false ~lettys:false) bare_val_annot in
          write_text_file ml rendered;
          let rc = Sys.command ("ocamlc -c " ^ Filename.quote ml ^ " 2>" ^ Filename.quote err_file) in
          let err = input_file err_file in
          assert_bool ("negative control: bare OCaml keyword 'val' must fail ocamlc:\n" ^ rendered) (rc <> 0);
          assert_bool ("negative control: expected OCaml syntax error on bare 'val', got:\n" ^ err)
            (contains err "Syntax error")));
  "#680: shadowing avoidance (local, outer def, as-pattern), JSON/text consistency, and determinism" >:: (fun () ->
      let avl_hdr = avl_before "let height" in
      let arm_local_names arm_json =
        match jfield "variables" arm_json with
        | `Arr vs ->
          List.filter_map (fun v ->
              match jfield "local" v, jfield "name" v with
              | `Bool true, `Str n -> Some n
              | _ -> None) vs
        | _ -> assert_failure "expected variables array" in
      (* 1. Existing locals matching preferred stems skip occupied ordinals without advancing x_1. *)
      let shadow_src = avl_hdr ^
        "let f : ∀a, n. Avl (a, n) → Integer n → Avl (a, n) → Integer n =\n\
         \  fun avl_1 integer_1 t -> match t with ?\n" in
      let _, shadow_split, shadow_arms, (_, _, shadow_rep), shadow_spliced =
        decode_and_splice_split_cli shadow_src in
      assert_equal ~msg:"shadowed local stems"
        ["Empty", false; "Node (avl_2, x_1, avl_3, integer_2)", false] shadow_arms;
      assert_bool ("replacement must use shifted binders:\n" ^ shadow_rep)
        (contains shadow_rep "| Node (avl_2, x_1, avl_3, integer_2) -> ?");
      (match jfield "arms" shadow_split with
       | `Arr [_; node_arm] ->
         assert_equal ~msg:"JSON arm locals match pattern binders in order"
           ~printer:(String.concat ", ")
           ["avl_1"; "integer_1"; "t"; "avl_2"; "x_1"; "avl_3"; "integer_2"]
           (arm_local_names node_arm)
       | _ -> assert_failure "expected 2 arms for shadowed AVL split");
      let st_t1, text_1, err_t1, _ = run_hole_cli shadow_src in
      let st_t2, text_2, err_t2, _ = run_hole_cli shadow_src in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) st_t1;
      assert_equal ~printer:pr_process_status st_t1 st_t2;
      assert_equal ~msg:"repeated CLI text run must be byte-identical" ~printer:Fun.id text_1 text_2;
      assert_equal ~msg:"repeated CLI text stderr must be identical" ~printer:Fun.id err_t1 err_t2;
      assert_bool ("text report must list pattern and bindings consistently:\n" ^ text_1)
        (contains text_1 "| Node (avl_2, x_1, avl_3, integer_2) -> ?"
         && contains text_1 "avl_2 : Avl (a, "
         && contains text_1 "x_1 : a"
         && contains text_1 "avl_3 : Avl (a, "
         && contains text_1 "integer_2 : Integer (");
      let st_j1, json_1, err_j1, _ = run_hole_cli ~args:["-holes_json"] shadow_src in
      let st_j2, json_2, err_j2, _ = run_hole_cli ~args:["-holes_json"] shadow_src in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) st_j1;
      assert_equal ~printer:pr_process_status st_j1 st_j2;
      assert_equal ~msg:"repeated CLI JSON run must be byte-identical" ~printer:Fun.id json_1 json_2;
      assert_equal ~msg:"repeated CLI JSON stderr must be identical" ~printer:Fun.id err_j1 err_j2;
      let shadow_filled =
        replace_once ~sub:"| Node (avl_2, x_1, avl_3, integer_2) -> ?"
          ~by:"| Node (avl_2, x_1, avl_3, integer_2) -> integer_2"
          (replace_once ~sub:"| Empty -> ?" ~by:"| Empty -> 0" shadow_spliced) in
      let shadow_sigs, shadow_annot = infer_source ~check:true shadow_filled in
      assert_bool "scheme index names preserved after fill"
        (signature_tokens "∀n, a. Avl (a, n) → Integer n → Avl (a, n) → Integer n"
         = signature_tokens (Format.asprintf "%a" Terms.pr_typscheme (List.assoc "f" shadow_sigs)));
      check_and_run shadow_annot;
      (* 2. Earlier top-level definition occupying bool_1 is skipped. *)
      let outer_def_src =
        "let bool_1 = True\n\
         let f : (Bool, Bool) → Bool = function ?\n" in
      let _, _, outer_def_arms, _, outer_def_spliced = decode_and_splice_split_cli outer_def_src in
      assert_equal ~msg:"earlier top-level bool_1 skipped"
        ["(bool_2, bool_3)", false] outer_def_arms;
      let outer_def_filled =
        replace_once ~sub:"| (bool_2, bool_3) -> ?"
          ~by:"| (bool_2, bool_3) -> bool_1" outer_def_spliced in
      check_and_run (snd (infer_source ~check:true outer_def_filled));
      (* 3. Enclosing as-pattern binder avl_1 in ?[left] is skipped. *)
      let as_src = avl_hdr ^
        "let height : ∀a, n. Avl (a, n) → Integer n = function\n\
         \  | Empty -> 0\n\
         \  | (Node (left, x, r, h) as avl_1) -> ?[left]\n" in
      let _, _, as_arms, _, as_spliced = decode_and_splice_split_cli as_src in
      assert_equal ~msg:"enclosing as-pattern avl_1 skipped"
        ["Node ((Empty as left), x, r, h) as avl_1", false;
         "Node ((Node (avl_2, x_1, avl_3, integer_1) as left), x, r, h) as avl_1", false]
        as_arms;
      let as_filled =
        replace_once ~sub:"(Node ((Node (avl_2, x_1, avl_3, integer_1) as left), x, r, h) as avl_1) -> ?"
          ~by:"(Node ((Node (avl_2, x_1, avl_3, integer_1) as left), x, r, h) as avl_1) -> h"
          (replace_once ~sub:"(Node ((Empty as left), x, r, h) as avl_1) -> ?"
             ~by:"(Node ((Empty as left), x, r, h) as avl_1) -> h" as_spliced) in
      check_and_run (snd (infer_source ~check:true as_filled)));
  "#432 guard: written maximum if ? pins text, JSON, splice round-trip, and ocaml execution" >:: (fun () ->
      let src = {hole|let bad : ∀m, n, k [k=max (m, n)]. Integer m → Integer n → Integer k =
  fun a b -> if ? then a else b
|hole} in
      let expected_text, expected_json =
        {hole|File "<src>", line 2, characters 16-17:
Hole in bad : ∀k, m, n[k=max (m, n)]. Integer m → Integer n → Integer k
  goal: Integer k
  given: k=max (m, n)
  a : Integer m
  b : Integer n
  guard (if): n ≤ m
    carried by: n in b : Integer n; m in a : Integer m
    else branch: checks under negation
    suggest: b <= a
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|hole},
        ("{\"file\": \"<src>\", \"holes\": [{\"start\": {\"line\": 2, \"col\": 16, \"offset\": 93}, " ^
         "\"end\": {\"line\": 2, \"col\": 17, \"offset\": 94}, \"item\": \"bad\", " ^
         "\"scheme\": \"∀k, m, n[k=max (m, n)]. Integer m → Integer n → Integer k\", " ^
         "\"status\": \"goal\", \"goal\": \"Integer k\", \"any_type\": false, " ^
         "\"given\": [\"k=max (m, n)\"], \"requires\": [], " ^
         "\"variables\": [{\"name\": \"a\", \"type\": \"Integer m\", \"local\": true}, " ^
         "{\"name\": \"b\", \"type\": \"Integer n\", \"local\": true}], " ^
         "\"guard\": {\"kind\": \"if\", \"status\": \"ok\", \"condition\": [\"n ≤ m\"], " ^
         "\"carriers\": [{\"var\": \"n\", \"bindings\": [{\"name\": \"b\", \"type\": \"Integer n\"}]}, " ^
         "{\"var\": \"m\", \"bindings\": [{\"name\": \"a\", \"type\": \"Integer m\"}]}], " ^
         "\"else_status\": \"checks\", \"else_checks\": true, \"else_reason\": null, \"reason\": null, " ^
         "\"replacement\": {\"start\": {\"line\": 2, \"col\": 16, \"offset\": 93}, " ^
         "\"end\": {\"line\": 2, \"col\": 17, \"offset\": 94}, \"text\": \"b <= a\"}}}]}\n") in
      assert_hole_report src expected_text;
      let json_out, produced = assert_guard_cli ~stderr:(incomplete_note 1) ~args:["-holes_json"] src in
      assert_equal ~printer:(String.concat ", ") [] produced;
      assert_equal ~printer:Fun.id expected_json json_out;
      (* Splice the returned byte range, check under the written scheme, and run
         the generated OCaml on tie and both strict orderings. *)
      let spliced = apply_guard src in
      assert_bool ("unexpected spliced source:\n" ^ spliced)
        (contains spliced "if b <= a then a else b");
      let run_src = spliced ^ {hole|
external let print_int : ∀n. Integer n → () = "fun n -> print_int n; print_newline ()"
let _ = print_int (bad 3 3)
let _ = print_int (bad 5 2)
let _ = print_int (bad 2 5)
|hole} in
      let _, annot = infer_source run_src in
      check_and_run ~expect_output:"3\n5\n5\n" annot);
  "#432 guard: written AVL create and rotr eif ?, hl/hr splice, and Node 4th-arg requires" >:: (fun () ->
      (* 1. Written AVL create: accessor edit height l <= height r, JSON span, splice, check, and run. *)
      let create_src = avl_before "let create" ^ {hole|let create :
   ∀k, n, a[k ≤ n + 2 ∧ 0 ≤ k ∧ n ≤ k + 2 ∧ 0 ≤ n].
   Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1)].Avl (a, i) =
  fun l x r ->
  eif ? then Node (l, x, r, height r + 1)
  else Node (l, x, r, height l + 1)
|hole} in
      let out, produced = assert_guard_cli create_src in
      assert_equal ~printer:(String.concat ", ") [] produced;
      let expected_eif_guard, expected_eif_carriers =
        "guard (eif): k ≤ n",
        "carried by: k in l : Avl (a, k); n in r : Avl (a, n)" in
      assert_bool out (contains out expected_eif_guard);
      assert_bool out (contains out expected_eif_carriers);
      assert_bool out (contains out "else branch: checks under negation");
      assert_bool out (contains out "suggest: height l <= height r");
      assert_bool ("must not withhold edit:\n" ^ out) (not (contains out "edit withheld:"));
      let q_off = String.index create_src '?' in
      let create_json, _ =
        assert_guard_cli ~stderr:(incomplete_note 1) ~args:["-holes_json"] create_src in
      let doc = decode_strict_utf8_json create_json in
      let hole = match jfield "holes" doc with
        | `Arr [h] -> h
        | _ -> assert_failure "expected one hole in create JSON" in
      let guard = jfield "guard" hole in
      assert_equal ~printer:(fun _ -> "eif") (`Str "eif") (jfield "kind" guard);
      assert_equal ~printer:(fun _ -> "true") (`Bool true) (jfield "else_checks" guard);
      let rep = jfield "replacement" guard in
      assert_equal (`Str "height l <= height r") (jfield "text" rep);
      assert_equal (`Num (string_of_int q_off)) (jfield "offset" (jfield "start" rep));
      assert_equal (`Num (string_of_int (q_off + 1))) (jfield "offset" (jfield "end" rep));
      let create_acc_spliced = apply_guard create_src in
      assert_bool create_acc_spliced
        (contains create_acc_spliced "eif height l <= height r then");
      let create_run_src = create_acc_spliced ^ {hole|
external let print_int : ∀n. Integer n → () = "fun n -> print_int n; print_newline ()"
let t0 = Empty
let t1 = Node (Empty, 0, Empty, 1)
let t2 = Node (t1, 0, Empty, 2)
let _ = let a = create t0 0 t0 in print_int (height a)
let _ = let b = create t0 0 t2 in print_int (height b)
let _ = let c = create t2 0 t0 in print_int (height c)
|hole} in
      let _, create_acc_annot = infer_source create_run_src in
      check_and_run ~expect_output:"1\n3\n3\n" create_acc_annot;
      (* 2. create with explicit hl/hr integer bindings keeps direct hl <= hr
            even with height visible; binding only hl yields hl <= height r. *)
      let create_hl = avl_before "let create" ^ {hole|let create :
   ∀k, n, a[k ≤ n + 2 ∧ 0 ≤ k ∧ n ≤ k + 2 ∧ 0 ≤ n].
   Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1)].Avl (a, i) =
  fun l x r ->
  let hl = height l in
  let hr = height r in
  eif ? then Node (l, x, r, hr + 1)
  else Node (l, x, r, hl + 1)
|hole} in
      let create_spliced = apply_guard create_hl in
      assert_bool create_spliced (contains create_spliced "eif hl <= hr then");
      let _, create_annot = infer_source create_spliced in
      check_and_run create_annot;
      let create_mixed = avl_before "let create" ^ {hole|let create :
   ∀k, n, a[k ≤ n + 2 ∧ 0 ≤ k ∧ n ≤ k + 2 ∧ 0 ≤ n].
   Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1)].Avl (a, i) =
  fun l x r ->
  let hl = height l in
  eif ? then Node (l, x, r, height r + 1)
  else Node (l, x, r, hl + 1)
|hole} in
      let mixed_spliced = apply_guard create_mixed in
      assert_bool mixed_spliced (contains mixed_spliced "eif hl <= height r then");
      let _, mixed_annot = infer_source mixed_spliced in
      check_and_run mixed_annot;
      (* 3. Node 4th-argument contextual requires (not in given) drives if ?
            and retains direct hl <= hr with height visible. *)
      let node_req_src = avl_before "let create" ^ {hole|let f :
   ∀a, k, n [n ≤ k + 2 ∧ k ≤ n + 2 ∧ 0 ≤ k ∧ 0 ≤ n].
   Avl (a, k) → a → Avl (a, n) → Integer 0 =
  fun l x r ->
    let hl = height l in
    let hr = height r in
    let _ = Node (l, x, r, if ? then hr + 1 else hl + 1) in
    0
|hole} in
      let status, node_out, _, _ = run_hole_cli node_req_src in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_bool node_out (contains node_out "requires: i=max (k + 1, n + 1)");
      assert_bool node_out (contains node_out "guard (if): k ≤ n");
      assert_bool node_out (contains node_out "suggest: hl <= hr");
      let node_spliced = apply_guard node_req_src in
      let _, node_annot = infer_source node_spliced in
      check_and_run node_annot;
      (* 4. Written AVL rotr eif ? checks nested ematch else branch under negation
            and splices height lr <= height ll + 1. *)
      let rotr_src = avl_before "let rotr" ^ {hole|let rotr :
   ∀k, n, a[k ≤ n + 3 ∧ n + 2 ≤ k ∧ 0 ≤ n].
   Avl (a, k) → a → Avl (a, n) → ∃i[k ≤ i ∧ i ≤ k + 1].Avl (a, i) =
  fun l x r ->
    ematch l with
    | Empty -> assert false
    | Node (ll, lx, lr, _) ->
      eif ? then
        let r' = create lr x r in
        create ll lx r'
      else
        ematch lr with
        | Empty -> assert false
        | Node (lrl, lrx, lrr, _) ->
          let l' = create ll lx lrl in
          let r' = create lrr x r in
          create l' lrx r'
|hole} in
      let rotr_out, _ = assert_guard_cli rotr_src in
      assert_bool rotr_out (contains rotr_out "guard (eif): j ≤ i + 1");
      assert_bool rotr_out (contains rotr_out "carried by: j in lr : Avl (a, j); i in ll : Avl (a, i)");
      assert_bool rotr_out (contains rotr_out "else branch: checks under negation");
      assert_bool rotr_out (contains rotr_out "suggest: height lr <= height ll + 1");
      let rotr_spliced = apply_guard rotr_src in
      assert_bool rotr_spliced (contains rotr_spliced "eif height lr <= height ll + 1 then");
      let _, rotr_annot = infer_source rotr_spliced in
      check_and_run rotr_annot);
  "#432 guard: when ? on binomial_heap, avl_tree_merge3, shadowing, wildcard, and operand hole" >:: (fun () ->
      (* 1. binomial_heap ins_tree when ? splices i + 1 <= j and checks. *)
      let bh_src =
        replace_once ~sub:"| i, j when i+1<=j -> HCons (t, ts)"
          ~by:"| i, j when ? -> HCons (t, ts)"
          (input_file (example_path "binomial_heap" ^ ".gadt")) in
      let bh_out, _ = assert_guard_cli bh_src in
      assert_bool bh_out (contains bh_out "guard (when):");
      assert_bool bh_out (contains bh_out "else branch: none (when clause)");
      assert_bool bh_out (contains bh_out "suggest: i + 1 <= j");
      let bh_spliced = apply_guard bh_src in
      let _, bh_annot = infer_source bh_spliced in
      check_and_run bh_annot;
      (* 2. avl_tree_merge3_annotated when ? splices ht1 <= ht2' + 2 and checks. *)
      let m3_src =
        replace_once ~sub:"| ht1, ht2' when ht1 <= ht2'+2 && ht2' <= ht1+2 -> create t1 x t2'"
          ~by:"| ht1, ht2' when ? -> create t1 x t2'"
          (input_file (example_path "avl_tree_merge3_annotated" ^ ".gadt")) in
      let m3_out, _ = assert_guard_cli m3_src in
      let expected_m3_guard = "guard (when): n ≤ n1 + 2" in
      assert_bool m3_out (contains m3_out expected_m3_guard);
      assert_bool m3_out (contains m3_out "else branch: none (when clause)");
      assert_bool m3_out (contains m3_out "suggest: ht1 <= ht2' + 2");
      let m3_spliced = apply_guard m3_src in
      let _, m3_annot = infer_source m3_spliced in
      InvarGenT.check_annotated m3_annot;
      (* 3. Two-comparison when ? reports both comparisons and withholds edit. *)
      let two_when = {hole|external let need_band : ∀k[0 ≤ k ∧ k ≤ 5]. Integer k → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Integer 0 = function
  | x when ? -> need_band x
  | _ -> 0
|hole} in
      let status, two_out, _, _ = run_hole_cli two_when in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_bool two_out (contains two_out "guard (when):");
      assert_bool two_out (contains two_out "else branch: none (when clause)");
      assert_bool two_out (contains two_out "edit withheld: conjunction of 2 comparisons");
      assert_bool two_out (not (contains two_out "suggest:"));
      (* 4. Pattern-bound integer shadowing outer name resolves to nearest binding. *)
      let shadow_src = {hole|external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
let f : ∀m, n. Integer m → Integer n → Integer 0 = fun x y ->
  match y with
  | x when ? -> need_pos x
  | _ -> 0
|hole} in
      let shadow_spliced = apply_guard shadow_src in
      assert_bool shadow_spliced (contains shadow_spliced "when 1 <= x ->");
      let _, shadow_annot = infer_source shadow_spliced in
      check_and_run shadow_annot;
      (* 5. Nonrecursive shadowing resolves earlier binding, not the item under construction. *)
      let nonrec_src = {hole|external let need_pos : ∀k[1 ≤ k]. Integer k → Integer k = "fun x -> x"
let f : ∀k[1 ≤ k]. Integer k → Integer k = fun x -> need_pos x
let f : ∀n. Integer n → Integer 0 = fun x ->
  match x with
  | y when ? -> let _ = f y in 0
  | _ -> 0
|hole} in
      let nonrec_spliced = apply_guard nonrec_src in
      assert_bool nonrec_spliced (contains nonrec_spliced "when 1 <= y ->");
      let _, nonrec_annot = infer_source nonrec_spliced in
      check_and_run nonrec_annot;
      (* 6. Sibling wildcard violating rigid contract withholds when ? edit and keeps deferred refusal. *)
      let bad_wild = {hole|external let need_pos : ∀k[1 ≤ k]. Integer k → Integer k = "fun x -> x"
let f : ∀n. Integer n → Integer n = function
  | x when ? -> need_pos x
  | y -> need_pos y
|hole} in
      let status, wild_out, _, _ = run_hole_cli bad_wild in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 2) status;
      assert_bool wild_out (contains wild_out "guard (when): 1 ≤ n");
      assert_bool wild_out (contains wild_out "edit withheld: enclosing written scheme is not satisfied by the other branches");
      assert_bool wild_out (not (contains wild_out "suggest:"));
      assert_bool wild_out (contains wild_out "The written type of f is a contract");
      (* 7. when ? <= 10 remains an ordinary operand hole, not a guard hole. *)
      let op_hole = {hole|let f : ∀n. Integer n → Integer 0 = function
  | x when ? <= 10 -> 0
  | _ -> 0
|hole} in
      let status, op_out, _, _ = run_hole_cli op_hole in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_bool op_out (not (contains op_out "guard (when):"));
      assert_bool op_out (contains op_out "goal: Integer"));
  "#432 guard: independent else check, conjunction negation, and local let rec in else" >:: (fun () ->
      (* 1. Single-comparison if ? with broken else still reports then condition and fails else. *)
      let bad_else = {hole|let bad : ∀m, n, k [k=max (m, n)]. Integer m → Integer n → Integer k =
  fun a b -> if ? then a else a
|hole} in
      let out, _ = assert_guard_cli bad_else in
      let expected_bad_else_guard = "guard (if): n ≤ m" in
      assert_bool out (contains out expected_bad_else_guard);
      assert_bool out (contains out "else branch: does not check under negation");
      assert_bool out (contains out "edit withheld: else branch does not check under the negation");
      assert_bool out (not (contains out "suggest:"));
      (* 2. Two-comparison if ?: checks when both negated disjuncts pass, fails when one fails. *)
      let two_ok = {hole|external let need_band : ∀k[0 ≤ k ∧ k ≤ 5]. Integer k → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Integer 0 = fun a ->
  if ? then need_band a else 0
|hole} in
      let status, ok_out, _, _ = run_hole_cli two_ok in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_bool ok_out (contains ok_out "guard (if):");
      assert_bool ok_out (contains ok_out "else branch: checks under negation");
      assert_bool ok_out (contains ok_out "edit withheld: conjunction of 2 comparisons");
      let two_bad_one = {hole|external let need_band : ∀k[0 ≤ k ∧ k ≤ 5]. Integer k → Integer 0 = "fun _ -> 0"
external let need_le5 : ∀k[k ≤ 5]. Integer k → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Integer 0 = fun a ->
  if ? then need_band a else need_le5 a
|hole} in
      let status, b1_out, _, _ = run_hole_cli two_bad_one in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_bool b1_out (contains b1_out "guard (if):");
      assert_bool b1_out (contains b1_out "else branch: does not check under negation");
      assert_bool b1_out (not (contains b1_out "suggest:"));
      (* 3. Local let rec inside else reports else undecided and withholds edit. *)
      let local_rec_else = {hole|let bad : ∀m, n, k [k=max (m, n)]. Integer m → Integer n → Integer k =
  fun a b ->
    if ? then a
    else
      let rec id x = id x in
      id b
|hole} in
      let status, lr_out, _, _ = run_hole_cli local_rec_else in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_bool lr_out (contains lr_out expected_bad_else_guard);
      assert_bool lr_out (contains lr_out "else branch: undecided under negation");
      assert_bool lr_out (not (contains lr_out "suggest:"));
      (* 4. Unconstrained if ? checks that both arms share one result type:
            Integer 0 vs Bool fails else and withholds edit; Integer 0 vs 0 checks and splices. *)
      let mismatch_if = {hole|external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Integer 0 = fun x ->
  let _ = if ? then need_pos x else True in
  0
|hole} in
      let status, mm_out, _, _ = run_hole_cli mismatch_if in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_bool mm_out (contains mm_out "guard (if): 1 ≤ n");
      assert_bool mm_out (contains mm_out "else branch: does not check under negation");
      assert_bool mm_out (not (contains mm_out "suggest:"));
      let matching_if = {hole|external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Integer 0 = fun x ->
  let _ = if ? then need_pos x else 0 in
  0
|hole} in
      let status, ok_if_out, _, _ = run_hole_cli matching_if in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_bool ok_if_out (contains ok_if_out "guard (if): 1 ≤ n");
      assert_bool ok_if_out (contains ok_if_out "else branch: checks under negation");
      assert_bool ok_if_out (contains ok_if_out "suggest: 1 <= x");
      (* 5. Contradictory else preserves the abduced then condition (not Unavailable),
            and contradictory then reports guard failure (not Unavailable). *)
      let contra_else = {hole|external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Integer 0 = fun x ->
  if ? then need_pos x else need_pos 0
|hole} in
      let ce_out, _ = assert_guard_cli contra_else in
      assert_bool ce_out (contains ce_out "guard (if): 1 ≤ n");
      assert_bool ce_out (contains ce_out "else branch: does not check under negation");
      assert_bool ce_out (not (contains ce_out "suggest:"));
      assert_bool ce_out (not (contains ce_out "unavailable:"));
      let contra_then = {hole|external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Integer 0 = fun x ->
  if ? then need_pos 0 else 0
|hole} in
      let ct_out, _ = assert_guard_cli contra_then in
      assert_bool ct_out (contains ct_out "guard (if): no guard found");
      assert_bool ct_out (not (contains ct_out "unavailable:"));
      (* 6. Unreachable inner real-code arm in else fails under default flags
            and succeeds (with spliceable edit) under -allow_dead_code. *)
      let dead_inner_else = {hole|external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Integer 0 = fun x ->
  if ? then need_pos x else (if 1 <= x then 0 else 0)
|hole} in
      let status, dead_out, _, _ = run_hole_cli dead_inner_else in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_bool dead_out (contains dead_out "guard (if): 1 ≤ n");
      assert_bool dead_out (contains dead_out "else branch: does not check under negation (unreachable match arm)");
      assert_bool dead_out (not (contains dead_out "suggest:"));
      let status, allow_out, _, _ = run_hole_cli ~args:["-allow_dead_code"] dead_inner_else in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_bool allow_out (contains allow_out "else branch: checks under negation");
      assert_bool allow_out (contains allow_out "suggest: 1 <= x");
      let dead_spliced =
        replace_once ~sub:"if ? then" ~by:"if 1 <= x then" dead_inner_else in
      let status_def, out_def = run_invargent_cli_on_source [] dead_spliced in
      assert_bool ("default flags must reject spliced dead inner arm:\n" ^ out_def)
        (status_def <> Unix.WEXITED 0);
      let status_allow, out_allow =
        run_invargent_cli_on_source ["-allow_dead_code"] dead_spliced in
      assert_equal ~msg:out_allow ~printer:pr_process_status
        (Unix.WEXITED 0) status_allow;
      (* 7. Unwritten eif ? with downstream consumer must not certify an edit
            when the solved existential package is unconstrained. *)
      let unwritten_eif_consumer = {hole|external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
external let only_zero : Integer 0 → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Integer 0 = fun x ->
  let y = eif ? then need_pos x else 1 in
  only_zero y
|hole} in
      let status, eif_out, _, _ = run_hole_cli unwritten_eif_consumer in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_bool eif_out (contains eif_out "guard (eif): 1 ≤ n");
      assert_bool eif_out (contains eif_out "else branch: undecided under negation (unwritten eif has no written existential result type)");
      assert_bool eif_out (not (contains eif_out "suggest:"));
      let unwritten_eif_triv = {hole|external let only_zero : Integer 0 → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Integer 0 = fun x ->
  let y = eif ? then 1 else 0 in
  only_zero y
|hole} in
      let status, eif_t_out, _, _ = run_hole_cli unwritten_eif_triv in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_bool eif_t_out (contains eif_t_out "guard (eif): undecided (unwritten eif has no written existential result type)");
      assert_bool eif_t_out (not (contains eif_t_out "no guard needed"));
      (* 8. Confirm regressions:
            (a) Dead inner arm under -allow_dead_code with phantom order/lattice
                witness (if 0 <= 0 then use_bot v else use_top v) drops the dead
                arm after operand propagation and checks. *)
      let dead_ord_else = {hole|order P <= Q
datatype Level : order
datacons MkL : ∀o. Level o
external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
external let use_p : Level P → Integer 0 = "fun _ -> 0"
external let use_q : Level Q → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Integer 0 = fun x ->
  if ? then need_pos x
  else
    let v = MkL in
    if 0 <= 0 then use_p v else use_q v
|hole} in
      let do_out, _ = assert_guard_cli ~args:["-allow_dead_code"] dead_ord_else in
      assert_bool do_out (contains do_out "else branch: checks under negation");
      assert_bool do_out (contains do_out "suggest: 1 <= x");
      let dead_lat_else = {hole|lattice A
datatype Cap : lattice
datacons MkC : ∀e. Cap e
external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
external let use_bot : Cap ⊥ → Integer 0 = "fun _ -> 0"
external let use_top : Cap ⊤ → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Integer 0 = fun x ->
  if ? then need_pos x
  else
    let v = MkC in
    if 0 <= 0 then use_bot v else use_top v
|hole} in
      let dl_out, _ = assert_guard_cli ~args:["-allow_dead_code"] dead_lat_else in
      assert_bool dl_out (contains dl_out "else branch: checks under negation");
      assert_bool dl_out (contains dl_out "suggest: 1 <= x");
      (* (b) Dead inner arm with contradictory need_pos 0 under -allow_dead_code
             propagates operand definitions (including extremum relations like
             clamp) and drops unreachable order/lattice contradictions before
             reporting failure; reachable contradictions remain rejected. *)
      let dead_contra_else = {hole|external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Integer 0 = fun x ->
  if ? then need_pos x else (if 0 <= 0 then 0 else need_pos 0)
|hole} in
      let dc_out, _ = assert_guard_cli ~args:["-allow_dead_code"] dead_contra_else in
      assert_bool dc_out (contains dc_out "else branch: checks under negation");
      assert_bool dc_out (contains dc_out "suggest: 1 <= x");
      let dc_spliced =
        replace_once ~sub:"if ? then" ~by:"if 1 <= x then" dead_contra_else in
      let status_dc, out_dc =
        run_invargent_cli_on_source ["-allow_dead_code"] dc_spliced in
      assert_equal ~msg:out_dc ~printer:pr_process_status (Unix.WEXITED 0) status_dc;
      let dead_clamp_else = {hole|external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
external let clamp : ∀n, k[k = max (n, 0)]. Integer n → Integer k = "fun x -> max x 0"
let f : ∀n. Integer n → Integer 0 = fun x ->
  if ? then need_pos x else (if 0 <= clamp x then 0 else need_pos 0)
|hole} in
      let dcl_out, _ = assert_guard_cli ~args:["-allow_dead_code"] dead_clamp_else in
      assert_bool dcl_out (contains dcl_out "else branch: checks under negation");
      assert_bool dcl_out (contains dcl_out "suggest: 1 <= x");
      let live_clamp_else = {hole|external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
external let clamp : ∀n, k[k = max (n, 0)]. Integer n → Integer k = "fun x -> max x 0"
let f : ∀n. Integer n → Integer 0 = fun x ->
  if ? then need_pos x else (if 0 <= clamp x then need_pos 0 else 0)
|hole} in
      let lcl_out, _ = assert_guard_cli ~args:["-allow_dead_code"] live_clamp_else in
      assert_bool lcl_out (contains lcl_out "else branch: does not check under negation");
      assert_bool lcl_out (not (contains lcl_out "suggest:"));
      let cond_op_else = {hole|external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
external let clamp : ∀n, k[k = max (n, 0)]. Integer n → Integer k = "fun x -> max x 0"
let f : ∀n, m. Integer n → Integer m → Integer 0 = fun x y ->
  if ? then need_pos x
  else if 0 <= (if y <= 0 then clamp y else clamp y) then 0 else need_pos 0
|hole} in
      let cop_out, _ = assert_guard_cli ~args:["-allow_dead_code"] cond_op_else in
      let expected_cop_guard = "guard (if): 1 ≤ n" in
      assert_bool cop_out (contains cop_out expected_cop_guard);
      assert_bool cop_out (contains cop_out "else branch: undecided under negation");
      assert_bool cop_out (not (contains cop_out "does not check under negation"));
      assert_bool cop_out (not (contains cop_out "suggest:"));
      let local_rec_op_else = {hole|external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Integer 0 = fun x ->
  if ? then need_pos x
  else
    let rec zero = fun z -> 0 in
    if 0 <= zero x then 0 else need_pos 0
|hole} in
      let lro_out, _ = assert_guard_cli ~args:["-allow_dead_code"] local_rec_op_else in
      assert_bool lro_out (contains lro_out "guard (if): 1 ≤ n");
      assert_bool lro_out (contains lro_out "else branch: undecided under negation");
      assert_bool lro_out (not (contains lro_out "does not check under negation"));
      assert_bool lro_out (not (contains lro_out "suggest:"));
      (* Under default flags with both bodies returning 0 (no body contradiction),
         incomplete conditional/local-rec operand constraints must still report
         arm reachability as Undecided rather than certifying Checks. *)
      let cond_op_zero_else = {hole|external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
external let clamp : ∀n, k[k = max (n, 0)]. Integer n → Integer k = "fun x -> max x 0"
let f : ∀n, m. Integer n → Integer m → Integer 0 = fun x y ->
  if ? then need_pos x
  else if 0 <= (if y <= 0 then clamp y else clamp y) then 0 else 0
|hole} in
      let coz_out, _ = assert_guard_cli cond_op_zero_else in
      assert_bool coz_out (contains coz_out expected_cop_guard);
      assert_bool coz_out (contains coz_out "else branch: undecided under negation");
      assert_bool coz_out (not (contains coz_out "checks under negation"));
      assert_bool coz_out (not (contains coz_out "suggest:"));
      let local_rec_zero_else = {hole|external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Integer 0 = fun x ->
  if ? then need_pos x
  else
    let rec zero = fun z -> 0 in
    if 0 <= zero x then 0 else 0
|hole} in
      let lrz_out, _ = assert_guard_cli local_rec_zero_else in
      assert_bool lrz_out (contains lrz_out "guard (if): 1 ≤ n");
      assert_bool lrz_out (contains lrz_out "else branch: undecided under negation");
      assert_bool lrz_out (not (contains lrz_out "checks under negation"));
      assert_bool lrz_out (not (contains lrz_out "suggest:"));
      let dead_ord_contra = {hole|order P <= Q
datatype Level : order
external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
external let use_q : Level Q → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Level P → Integer 0 = fun x v ->
  if ? then need_pos x else (if 0 <= 0 then 0 else use_q v)
|hole} in
      let doc_out, _ = assert_guard_cli ~args:["-allow_dead_code"] dead_ord_contra in
      assert_bool doc_out (contains doc_out "else branch: checks under negation");
      assert_bool doc_out (contains doc_out "suggest: 1 <= x");
      let live_ord_contra = {hole|order P <= Q
datatype Level : order
external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
external let use_q : Level Q → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Level P → Integer 0 = fun x v ->
  if ? then need_pos x else (if 0 <= 0 then use_q v else 0)
|hole} in
      let loc_out, _ = assert_guard_cli ~args:["-allow_dead_code"] live_ord_contra in
      assert_bool loc_out (contains loc_out "else branch: does not check under negation");
      assert_bool loc_out (not (contains loc_out "suggest:"));
      let dead_lat_contra = {hole|lattice A
datatype Cap : lattice
external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
external let use_top : Cap ⊤ → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Cap ⊥ → Integer 0 = fun x v ->
  if ? then need_pos x else (if 0 <= 0 then 0 else use_top v)
|hole} in
      let dlc_out, _ = assert_guard_cli ~args:["-allow_dead_code"] dead_lat_contra in
      assert_bool dlc_out (contains dlc_out "else branch: checks under negation");
      assert_bool dlc_out (contains dlc_out "suggest: 1 <= x");
      let live_lat_contra = {hole|lattice A
datatype Cap : lattice
external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
external let use_top : Cap ⊤ → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Cap ⊥ → Integer 0 = fun x v ->
  if ? then need_pos x else (if 0 <= 0 then use_top v else 0)
|hole} in
      let llc_out, _ = assert_guard_cli ~args:["-allow_dead_code"] live_lat_contra in
      assert_bool llc_out (contains llc_out "else branch: does not check under negation");
      assert_bool llc_out (not (contains llc_out "suggest:"));
      (* #590: compile the actual edit. Moving the same call into the live
         arm must still expose its precondition or index mismatch. *)
      let check_splice ?default failure dead live =
        let spliced = with_nodeadcode false (fun () -> apply_guard dead) in
        assert_rejects "default flags reject the dead arm"
          (Option.value default ~default:failure) spliced;
        with_nodeadcode false (fun () ->
            let _, annot = infer_source spliced in
            check_and_run annot;
            assert_rejects "the reachable call must check" failure
              (replace_once ~sub:"if ? then" ~by:"if 1 <= x then" live)) in
      check_splice ~default:Num_budget Num_abduction dead_clamp_else live_clamp_else;
      check_splice Order_abduction dead_ord_contra live_ord_contra;
      check_splice Lattice_abduction dead_lat_contra live_lat_contra;
      (* #656: spliced dead_ord_else and dead_lat_else check with MkL / MkC
         witnesses under -allow_dead_code, while making both inner arms
         reachable (0 <= x under x <= 0) stays rejected. *)
      let live_ord_else =
        replace_once ~sub:"if 0 <= 0 then" ~by:"if 0 <= x then" dead_ord_else in
      let live_lat_else =
        replace_once ~sub:"if 0 <= 0 then" ~by:"if 0 <= x then" dead_lat_else in
      let loe_out, _ = assert_guard_cli ~args:["-allow_dead_code"] live_ord_else in
      assert_bool loe_out (contains loe_out "else branch: undecided under negation");
      assert_bool loe_out (not (contains loe_out "suggest:"));
      let lle_out, _ = assert_guard_cli ~args:["-allow_dead_code"] live_lat_else in
      assert_bool lle_out (contains lle_out "else branch: undecided under negation");
      assert_bool lle_out (not (contains lle_out "suggest:"));
      check_splice Order_abduction dead_ord_else live_ord_else;
      check_splice Lattice_abduction dead_lat_else live_lat_else;
      with_nodeadcode false (fun () ->
          let check_phantom_witness ctor expected_term expected_refusal src =
            let spliced = apply_guard src in
            let _, annot = infer_source spliced in
            check_and_run annot;
            let entries = uses_for ctor annot in
            assert_equal ~msg:(ctor ^ ": expected one use witness")
              ~printer:string_of_int 1 (List.length entries);
            let _, (ws, _) = List.hd entries in
            assert_bool (ctor ^ ": expected witness " ^ Terms.pr_to_str Terms.pr_ty expected_term)
              (List.exists (fun Terms.{ wdef; _ } -> wdef = Terms.WEq expected_term) ws);
            let stripped = List.map (function
                | Terms.ILetVal (d, p, e, s, ss, ch, prov, lc) ->
                  Terms.ILetVal (d, p, e, s, ss, {ch with Terms.uses = []}, prov, lc)
                | Terms.ILetRecVal (d, x, e, s, ts, ch, prov, lc) ->
                  Terms.ILetRecVal (d, x, e, s, ts, {ch with Terms.uses = []}, prov, lc)
                | item -> item) annot in
            match Checker.check_program stripped with
            | () -> assert_failure (ctor ^ ": stripping witness must fail checker")
            | exception Checker.Rejected { refuted = true; msg; _ } ->
              assert_bool msg (contains msg expected_refusal)
            | exception Checker.Rejected { refuted = false; msg; _ } ->
              assert_failure (ctor ^ ": expected refuted, got undecided:\n" ^ msg) in
          check_phantom_witness "MkL"
            (Terms.Alien (Terms.Order_term (OrderDefs.Const "P")))
            "order existential requires a term witness" dead_ord_else;
          check_phantom_witness "MkC"
            (Terms.Alien (Terms.Lattice_term LatticeDefs.Bot))
            "lattice existential requires a term witness" dead_lat_else);
      with_nodeadcode false (fun () ->
          assert_rejects "the dead arm must fit the written result" Type_abduction
            (replace_once ~sub:"else need_pos 0" ~by:"else \"bad\"" dc_spliced);
          assert_rejects "both arms must share a result type" Type_abduction
            "let f = fun x -> if 0 <= 0 then 0 else \"bad\"");
      (* (c) Conjunction negation checks inner-arm reachability across the whole
             negation (a <= -1 \/ 6 <= a), both directly and inside an
             unconstrained wildcard binding (check_joint_if_result). *)
      let two_inner_if = {hole|external let need_band : ∀k[0 ≤ k ∧ k ≤ 5]. Integer k → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Integer 0 = fun a ->
  if ? then need_band a else (if a <= 0 then 0 else 0)
|hole} in
      let ti_out, _ = assert_guard_cli two_inner_if in
      assert_bool ti_out (contains ti_out "guard (if): 0 ≤ n ∧ n ≤ 5");
      assert_bool ti_out (contains ti_out "else branch: checks under negation");
      assert_bool ti_out (contains ti_out "edit withheld: conjunction of 2 comparisons");
      let two_inner_wild_ok = {hole|external let need_band : ∀k[0 ≤ k ∧ k ≤ 5]. Integer k → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Integer 0 = fun a ->
  let _ = if ? then need_band a else (if a <= 0 then 0 else 0) in
  0
|hole} in
      let tiw_out, _ = assert_guard_cli two_inner_wild_ok in
      assert_bool tiw_out (contains tiw_out "guard (if): 0 ≤ n ∧ n ≤ 5");
      assert_bool tiw_out (contains tiw_out "else branch: checks under negation");
      assert_bool tiw_out (contains tiw_out "edit withheld: conjunction of 2 comparisons");
      let two_inner_wild_bad = {hole|external let need_band : ∀k[0 ≤ k ∧ k ≤ 5]. Integer k → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Integer 0 = fun a ->
  let _ = if ? then need_band a else (if a <= 0 then True else True) in
  0
|hole} in
      let tiwb_out, _ = assert_guard_cli two_inner_wild_bad in
      assert_bool tiwb_out (contains tiwb_out "guard (if): 0 ≤ n ∧ n ≤ 5");
      assert_bool tiwb_out (contains tiwb_out "else branch: does not check under negation");
      (* (d) Empty guard_vars preserves Undecided_abd when check_branches is
             undecided on an existential integer witness. *)
      let hidden_undec = {hole|datatype Hidden
datacons Wrap : ∀n. Integer n ⟶ Hidden
external let need_half : ∀n, k[n ≤ 2 k ∧ 2 k ≤ n + 1]. Integer n → Integer 0 = "fun _ -> 0"
let f : Hidden → Integer 0 = fun h ->
  if ? then (match h with | Wrap x -> need_half x) else 0
|hole} in
      let hu_out, _ = assert_guard_cli hidden_undec in
      assert_bool hu_out (contains hu_out "guard (if): undecided (existential integer witness could not be discharged)");
      assert_bool hu_out (not (contains hu_out "no integer index variables")));
  "#432 guard: syntax, spacing, holed bodies, rigid refusal, UTF-8, CLI, and refusals" >:: (fun () ->
      (* 1. Parenthesized if (?) stays an ordinary Boolean expression hole, not a guard hole. *)
      let paren_src = "let f : Bool = if (?) then True else False\n" in
      let status, p_out, _, _ = run_hole_cli paren_src in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_bool p_out (not (contains p_out "guard (if):"));
      let _, p_json, _, _ = run_hole_cli ~args:["-holes_json"] paren_src in
      assert_bool p_json (not (contains p_json "\"guard\":"));
      (* 2. Adjacent if? gets a leading space in its replacement text. *)
      let adj_src = {hole|let bad : ∀m, n, k [k=max (m, n)]. Integer m → Integer n → Integer k =
  fun a b -> if? then a else b
|hole} in
      Terms.reset_state ();
      Infer.reset_state ();
      let reports = ref [] in
      ignore (infer_program ~check:false
                ~on_holes:(fun rs -> reports := rs @ !reports)
                (InvarGenT.parse (Lexing.from_string adj_src)));
      let rep = match List.find_map (Holes.guard_replacement ~source:adj_src) !reports with
        | Some r -> r
        | None -> assert_failure "expected replacement for adjacent if?" in
      assert_equal ~printer:Fun.id " b <= a" rep.Holes.rep_text;
      let beg = rep.Holes.rep_start.Lexing.pos_cnum
      and end_ = rep.Holes.rep_end.Lexing.pos_cnum in
      let adj_spliced =
        String.sub adj_src 0 beg ^ rep.Holes.rep_text ^
        String.sub adj_src end_ (String.length adj_src - end_) in
      let _, adj_annot = infer_source adj_spliced in
      check_and_run adj_annot;
      (* 3. Holed bodies refuse to certify. *)
      let holed_then = {hole|let bad : ∀m, n, k [k=max (m, n)]. Integer m → Integer n → Integer k =
  fun a b -> if ? then ? else b
|hole} in
      let status, ht_out, _, _ = run_hole_cli holed_then in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_bool ht_out (contains ht_out "then branch contains an unresolved hole");
      let holed_else = {hole|let bad : ∀m, n, k [k=max (m, n)]. Integer m → Integer n → Integer k =
  fun a b -> if ? then a else ?
|hole} in
      let status, he_out, _, _ = run_hole_cli holed_else in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      let expected_holed_else_guard = "guard (if): n ≤ m" in
      assert_bool he_out (contains he_out expected_holed_else_guard);
      assert_bool he_out (contains he_out "else branch: undecided under negation (else branch contains an unresolved hole)");
      assert_bool he_out (not (contains he_out "suggest:"));
      (* 4. Rigid ∀a, b. a → b stays rejected (no silent specialization). *)
      let rigid_src = {hole|let f : ∀a, b. a → b = fun x -> if ? then x else x
|hole} in
      let status, rig_out, _, _ = run_hole_cli rigid_src in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_bool rig_out (contains rig_out "no guard found");
      (* 5. Terms.catches_all is false on a guard-hole clause. *)
      let parsed_when = InvarGenT.parse (Lexing.from_string
          "let f = function | x when ? -> x | _ -> 0\n") in
      let has_guard_clause = ref false in
      List.iter (function
          | Terms.LetVal (_, _, Terms.Lam (_, cls, _), _, _) ->
            (match cls with
             | c1 :: _ ->
               has_guard_clause := true;
               assert_bool "guard-hole clause must not satisfy catches_all"
                 (not (Terms.catches_all c1))
             | [] -> ())
          | _ -> ()) parsed_when;
      assert_bool "expected parsed when ? clause" !has_guard_clause;
      (* 6. Multibyte UTF-8 offsets match exact byte positions and splice cleanly. *)
      let utf8_src = "(* → café *)\nlet bad : ∀m, n, k [k=max (m, n)]. Integer m → Integer n → Integer k =\n  fun a b -> if ? then a else b\n" in
      let expected_off = String.index utf8_src '?' in
      let status, u_json, _, _ = run_hole_cli ~args:["-holes_json"] utf8_src in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_bool u_json
        (contains u_json (Printf.sprintf "\"offset\": %d" expected_off));
      (* 7. CLI guard-hole flags leave overwrite sentinel untouched and mix
            fill/split/guard cleanly. *)
      let guard_src = {hole|let bad : ∀m, n, k [k=max (m, n)]. Integer m → Integer n → Integer k =
  fun a b -> if ? then a else b
|hole} in
      List.iter (fun args ->
          let label = String.concat " " args in
          let out, produced = assert_guard_cli ~msg:label ~args guard_src in
          assert_equal ~msg:label ~printer:(String.concat ", ") [] produced;
          assert_bool (label ^ ": " ^ out) (contains out "suggest: b <= a"))
        [[]; ["-no_check"]; ["-overwrite_ml"]];
      let sentinel = Filename.temp_file "invargent_guard_sentinel_" ".ml" in
      Fun.protect ~finally:(fun () -> remove_if_exists sentinel) (fun () ->
          write_text_file sentinel "let sentinel = ()\n";
          let status, out, _, _ =
            run_hole_cli ~args:["-overwrite_ml"; "-ml_file"; sentinel] guard_src in
          assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
          assert_bool out (contains out "suggest: b <= a");
          assert_equal ~printer:Fun.id "let sentinel = ()\n" (input_file sentinel));
      let mixed_src = {hole|let f1 : Integer 0 = ?
let f2 : Bool → Bool = fun b -> match b with ?
let bad : ∀m, n, k [k=max (m, n)]. Integer m → Integer n → Integer k =
  fun a b -> if ? then a else b
|hole} in
      let mix_json, _ = assert_guard_cli ~stderr:(incomplete_note 3) ~args:["-holes_json"] mixed_src in
      assert_bool mix_json (contains mix_json "\"item\": \"f1\"");
      assert_bool mix_json (contains mix_json "\"split\":");
      assert_bool mix_json (contains mix_json "\"guard\":");
      (* 8. infer_prog without on_holes and OCaml.pr_ml both refuse guard holes at ?. *)
      let q_col = 16 in
      Terms.reset_state ();
      Infer.reset_state ();
      let parsed_guard = InvarGenT.parse (Lexing.from_string guard_src) in
      (match infer_program ~check:false parsed_guard with
       | _ -> assert_failure "inference accepted a guard hole without on_holes"
       | exception Defs.Report_toplevel (msg, Some loc) ->
         assert_bool msg (contains msg "typed hole");
         assert_equal ~printer:string_of_int q_col
           (loc.Defs.beg_pos.pos_cnum - loc.Defs.beg_pos.pos_bol));
      Terms.reset_state ();
      Infer.reset_state ();
      let _, annot = infer_program ~check:false ~on_holes:ignore
          (InvarGenT.parse (Lexing.from_string guard_src)) in
      match Format.asprintf "%a" (OCaml.pr_ml ~funtys:false ~lettys:false) annot with
      | _ -> assert_failure "the OCaml printer accepted a guard hole"
      | exception Defs.Report_toplevel (msg, Some loc) ->
        assert_bool msg (contains msg "typed hole");
        assert_equal ~printer:string_of_int q_col
          (loc.Defs.beg_pos.pos_cnum - loc.Defs.beg_pos.pos_bol));
  "#681 guard accessor: projection forms, preconditions, scaling, and when ?" >:: (fun () ->
      (* 1. fun t -> match t with ... projection form works and splices. *)
      let match_form_src = {hole|datatype Box : type * int
datacons MkBox : ∀a, n. a * Integer n ⟶ Box (a, n)
external let need_le : ∀a, b, k, n[k ≤ n]. Box (a, k) → Box (b, n) → Integer 0 = "fun _ _ -> 0"
let size t = match t with MkBox (_, k) -> k
let f : ∀a, b, k, n. Box (a, k) → Box (b, n) → Integer 0 = fun l r ->
  if ? then need_le l r else 0
|hole} in
      let mf_spliced = apply_guard match_form_src in
      assert_bool mf_spliced (contains mf_spliced "if size l <= size r then");
      let _, mf_annot = infer_source mf_spliced in
      check_and_run mf_annot;
      (* 1b. Polymorphic projection unbox : ∀a. Box a → a on Box (Integer k)
             resolves after parameter unification, splices, and checks. *)
      let poly_unbox_src = {hole|datatype Wrap : type
datacons Wrap : ∀a. a ⟶ Wrap a
external let need_le : ∀k, n[k ≤ n]. Wrap (Integer k) → Wrap (Integer n) → Integer 0 = "fun _ _ -> 0"
let unbox = function Wrap x -> x
let f : ∀k, n. Wrap (Integer k) → Wrap (Integer n) → Integer 0 = fun l r ->
  if ? then need_le l r else 0
|hole} in
      let pu_spliced = apply_guard poly_unbox_src in
      assert_bool pu_spliced (contains pu_spliced "if unbox l <= unbox r then");
      let _, pu_annot = infer_source pu_spliced in
      check_and_run pu_annot;
      (* 1c. Budget exhaustion on a second candidate withholds rather than
             claiming the first candidate is unique. *)
      let budget_amb_src = {hole|datatype Box : int
datacons Box : ∀n. Integer n ⟶ Box n
external let need_pos_box : ∀k[1 ≤ k]. Box k → Integer 0 = "fun _ -> 0"
let size1 = function Box k -> k
let size2 : ∀n[1 ≤ n + 10 ∧ 2 ≤ n + 11 ∧ 3 ≤ n + 12 ∧ 4 ≤ n + 13]. Box n → Integer n = function Box k -> k
let size3 : ∀n[100 ≤ n ∧ 101 ≤ n ∧ 102 ≤ n ∧ 103 ≤ n]. Box n → Integer n = function Box k -> k
let f : ∀k[0 ≤ k]. Box k → Integer 0 = fun b ->
  if ? then need_pos_box b else 0
|hole} in
      let _, b_out, _, _ = run_hole_cli ~args:["-num_search_rows"; "4"] budget_amb_src in
      assert_bool b_out (contains b_out "guard (if): 1 ≤ k");
      assert_bool b_out
        (contains b_out
           "edit withheld: accessor uniqueness could not be verified for index k (size1 b; inconclusive: size2 b)");
      assert_bool b_out (not (contains b_out "suggest:"));
      (* 2. Written numeric precondition: met vs. unmet (even when the abduced
            guard itself would imply 1 <= k). *)
      let box_pre = {hole|datatype Box : int
datacons Box : ∀n. Integer n ⟶ Box n
external let need_pos_box : ∀k[1 ≤ k]. Box k → Integer 0 = "fun _ -> 0"
let pos_val : ∀n[1 ≤ n]. Box n → Integer n = function Box k -> k
|hole} in
      let unmet_pre_src = box_pre ^ {hole|let f : ∀k. Box k → Integer 0 = fun b ->
  if ? then need_pos_box b else 0
|hole} in
      assert_withheld_guard ~label:"unmet_pre"
        ~guard_sub:"guard (if): 1 ≤ k"
        ~carrier_sub:"carried by: k in b : Box k"
        ~reason_sub:"edit withheld: accessor precondition not satisfied for index k (pos_val b)"
        unmet_pre_src;
      let met_pre_src = box_pre ^ {hole|external let need_two_box : ∀k[2 ≤ k]. Box k → Integer 0 = "fun _ -> 0"
let f : ∀k[1 ≤ k]. Box k → Integer 0 = fun b ->
  if ? then need_two_box b else 0
|hole} in
      let met_spliced = apply_guard met_pre_src in
      assert_bool met_spliced (contains met_spliced "if 2 <= pos_val b then");
      let _, met_annot = infer_source met_spliced in
      check_and_run met_annot;
      (* 3. Repeated parameter in Pair (i, i) yields residual equality k = n:
            withheld when unmet, accepted when entry facts prove k = n. *)
      let eq_pair_pre = {hole|datatype Pair : int * int
datacons Pair : ∀m, n. Integer m * Integer n ⟶ Pair (m, n)
external let need_pos_first : ∀k, n[1 ≤ k]. Pair (k, n) → Integer 0 = "fun _ -> 0"
let diag_first : ∀i. Pair (i, i) → Integer i = function Pair (x, _) -> x
|hole} in
      let diag_unmet = eq_pair_pre ^ {hole|let f : ∀k, n. Pair (k, n) → Integer 0 = fun p ->
  if ? then need_pos_first p else 0
|hole} in
      assert_withheld_guard ~label:"diag_unmet"
        ~guard_sub:"guard (if): 1 ≤ k"
        ~carrier_sub:"carried by: k in p : Pair (k, n)"
        ~reason_sub:"edit withheld: accessor precondition not satisfied for index k (diag_first p)"
        diag_unmet;
      let diag_met = eq_pair_pre ^ {hole|let f : ∀k, n[k = n]. Pair (k, n) → Integer 0 = fun p ->
  if ? then need_pos_first p else 0
|hole} in
      let diag_spliced = apply_guard diag_met in
      assert_bool diag_spliced (contains diag_spliced "if 1 <= diag_first p then");
      let _, diag_annot = infer_source diag_spliced in
      check_and_run diag_annot;
      (* 4. Non-numeric (order) precondition fails closed even when satisfied on entry. *)
      let ord_pre_src = {hole|order Lo <= Hi
datatype Tagged : order * int
datacons Tag : ∀o, n. Integer n ⟶ Tagged (o, n)
external let need_pos : ∀o, k[1 ≤ k]. Tagged (o, k) → Integer 0 = "fun _ -> 0"
let ord_val : ∀o, n[o ≤ Lo]. Tagged (o, n) → Integer n = function Tag k -> k
let f : ∀o, k[o ≤ Lo]. Tagged (o, k) → Integer 0 = fun t ->
  if ? then need_pos t else 0
|hole} in
      assert_withheld_guard ~label:"order_pre_fail_closed"
        ~guard_sub:"guard (if): 1 ≤ k"
        ~carrier_sub:"carried by: k in t : Tagged (o, k)"
        ~reason_sub:"edit withheld: index k is not directly bound as an Integer variable in scope"
        ord_pre_src;
      (* 5. Scaled coefficient 2 * size l parses, splices, checks, and runs. *)
      let scaled_src = {hole|datatype Box : int
datacons Box : ∀n. Integer n ⟶ Box n
external let need_double : ∀k, n[2 k ≤ n]. Box k → Box n → Integer 0 = "fun _ _ -> 0"
let size = function Box k -> k
let f : ∀k, n. Box k → Box n → Integer 0 = fun l r ->
  if ? then need_double l r else 0
|hole} in
      let scaled_spliced = apply_guard scaled_src in
      assert_bool scaled_spliced (contains scaled_spliced "if 2 * size l <= size r then");
      let _, scaled_annot = infer_source scaled_spliced in
      check_and_run scaled_annot;
      (* 6. when ? with accessor splices and checks, and still withholds when a
            sibling arm breaks the rigid written contract. *)
      let when_ok_src = {hole|datatype Box : int
datacons Box : ∀n. Integer n ⟶ Box n
external let need_pos_box : ∀k[1 ≤ k]. Box k → Integer 0 = "fun _ -> 0"
let size = function Box k -> k
let f : ∀k. Box k → Integer 0 = function
  | b when ? -> need_pos_box b
  | _ -> 0
|hole} in
      let when_spliced = apply_guard when_ok_src in
      assert_bool when_spliced (contains when_spliced "| b when 1 <= size b ->");
      let _, when_annot = infer_source when_spliced in
      check_and_run when_annot;
      let when_bad_wild = {hole|datatype Box : int
datacons Box : ∀n. Integer n ⟶ Box n
external let need_pos_box : ∀k[1 ≤ k]. Box k → Integer 0 = "fun _ -> 0"
let size = function Box k -> k
let f : ∀k. Box k → Integer 0 = function
  | b when ? -> need_pos_box b
  | b -> need_pos_box b
|hole} in
      let status, wb_out, _, _ = run_hole_cli when_bad_wild in
      assert_equal ~printer:pr_process_status (Unix.WEXITED 2) status;
      assert_bool wb_out (contains wb_out "guard (when): 1 ≤ n");
      assert_bool wb_out (contains wb_out "edit withheld: enclosing written scheme is not satisfied by the other branches");
      assert_bool wb_out (not (contains wb_out "suggest:")));
  "#681 guard accessor: shadowing, unrelated index, effects, ambiguity, and #583 gates" >:: (fun () ->
      let base_box = {hole|datatype Box : type * int
datacons EmptyB : ∀a. Box (a, 0)
datacons FullB : ∀a, n[1 ≤ n]. a * Integer n ⟶ Box (a, n)
external let need_le : ∀a, k, n[k ≤ n]. Box (a, k) → Box (a, n) → Integer 0 = "fun _ _ -> 0"
|hole} in
      let pure_size = {hole|let size = function
  | EmptyB -> 0
  | FullB (_, k) -> k
|hole} in
      (* 1. Shadowing: local parameter shadows pure size. *)
      let local_shadow = base_box ^ pure_size ^ {hole|let f : ∀a, k, n. (Box (a, k) → Integer k) → Box (a, k) → Box (a, n) → Integer 0 =
  fun size l r -> if ? then need_le l r else 0
|hole} in
      assert_withheld_guard ~label:"local_shadow"
        ~guard_sub:"guard (if): k ≤ n"
        ~carrier_sub:"l : Box (a, k); n in r : Box (a, n)"
        ~reason_sub:"edit withheld: index k is not directly bound as an Integer variable in scope"
        local_shadow;
      (* 2. Shadowing: later opaque external binding shadows pure size. *)
      let top_shadow_ext = base_box ^ pure_size ^ {hole|external let size : ∀a, n. Box (a, n) → Integer n = "fun _ -> 0"
let f : ∀a, k, n. Box (a, k) → Box (a, n) → Integer 0 = fun l r ->
  if ? then need_le l r else 0
|hole} in
      assert_withheld_guard ~label:"top_shadow_ext"
        ~guard_sub:"guard (if): k ≤ n"
        ~carrier_sub:"carried by: k in l : Box (a, k); n in r : Box (a, n)"
        ~reason_sub:"edit withheld: index k is not directly bound as an Integer variable in scope"
        top_shadow_ext;
      (* 3. Shadowing: later unrelated pure binding shadows pure size. *)
      let top_shadow_const = base_box ^ pure_size ^ {hole|let size = function
  | EmptyB -> 0
  | FullB (_, _) -> 0
let f : ∀a, k, n. Box (a, k) → Box (a, n) → Integer 0 = fun l r ->
  if ? then need_le l r else 0
|hole} in
      assert_withheld_guard ~label:"top_shadow_const"
        ~guard_sub:"guard (if): k ≤ n"
        ~carrier_sub:"carried by: k in l : Box (a, k); n in r : Box (a, n)"
        ~reason_sub:"edit withheld: index k is not directly bound as an Integer variable in scope"
        top_shadow_const;
      (* 4. Shadowing: recursive self-binding [let rec size] with the same unary
            indexed scheme as the earlier certified [let size] must not inherit
            the earlier certification. *)
      let rec_self_shadow = base_box ^ pure_size ^ {hole|external let need_pos : ∀a, k[1 ≤ k]. Box (a, k) → Integer k = "fun _ -> 0"
external let read_box : ∀a, k. Box (a, k) → Integer k = "fun _ -> 0"
let rec size : ∀a, k. Box (a, k) → Integer k = fun b ->
  if ? then need_pos b else read_box b
|hole} in
      assert_withheld_guard ~label:"rec_self_shadow"
        ~guard_sub:"guard (if): 1 ≤ k"
        ~carrier_sub:"carried by: k in b : Box (a, k)"
        ~reason_sub:"edit withheld: index k is not directly bound as an Integer variable in scope"
        rec_self_shadow;
      (* 5. Shadowing: inner binding shadows carrier l so outer l does not leak
            or create ambiguity with keep. *)
      let carrier_shadow = base_box ^ pure_size ^ {hole|external let need_pos : ∀a, k[1 ≤ k]. Box (a, k) → Integer 0 = "fun _ -> 0"
let f : ∀a, k. Box (a, k) → Integer 0 = fun l ->
  let keep = l in
  let l = EmptyB in
  if ? then need_pos keep else 0
|hole} in
      let cs_spliced = apply_guard carrier_shadow in
      assert_bool cs_spliced (contains cs_spliced "if 1 <= size keep then");
      assert_bool cs_spliced (not (contains cs_spliced "size l"));
      let _, cs_annot = infer_source cs_spliced in
      check_and_run cs_annot;
      (* 6. Unrelated result index: second index of Pair, certified projection
            with shifted result index i + 1, and monomorphic parameter mismatch
            Box (Int, i) vs Box (a, k). *)
      let wrong_pair_idx = {hole|datatype Pair : int * int
datacons Pair : ∀m, n. Integer m * Integer n ⟶ Pair (m, n)
external let need_pos_first : ∀k, n[1 ≤ k]. Pair (k, n) → Integer 0 = "fun _ -> 0"
let snd_idx = function Pair (_, y) -> y
let f : ∀k, n. Pair (k, n) → Integer 0 = fun p ->
  if ? then need_pos_first p else 0
|hole} in
      assert_withheld_guard ~label:"wrong_pair_idx"
        ~guard_sub:"guard (if): 1 ≤ k"
        ~carrier_sub:"carried by: k in p : Pair (k, n)"
        ~reason_sub:"edit withheld: index k is not directly bound as an Integer variable in scope"
        wrong_pair_idx;
      let shifted_idx = {hole|datatype Shift : int
datacons MkShift : ∀i. Integer (i + 1) ⟶ Shift i
external let need_pos_shift : ∀i[1 ≤ i]. Shift i → Integer 0 = "fun _ -> 0"
let shifted = function MkShift x -> x
let f : ∀i. Shift i → Integer 0 = fun s ->
  if ? then need_pos_shift s else 0
|hole} in
      assert_withheld_guard ~label:"shifted_idx"
        ~guard_sub:"guard (if): 1 ≤ i"
        ~carrier_sub:"carried by: i in s : Shift i"
        ~reason_sub:"edit withheld: index i is not directly bound as an Integer variable in scope"
        shifted_idx;
      let mono_param = base_box ^ {hole|let int_size : ∀n. Box (Int, n) → Integer n = function
  | EmptyB -> 0
  | FullB (_, k) -> k
let f : ∀a, k, n. Box (a, k) → Box (a, n) → Integer 0 = fun l r ->
  if ? then need_le l r else 0
|hole} in
      assert_withheld_guard ~label:"mono_param"
        ~guard_sub:"guard (if): k ≤ n"
        ~carrier_sub:"carried by: k in l : Box (a, k); n in r : Box (a, n)"
        ~reason_sub:"edit withheld: index k is not directly bound as an Integer variable in scope"
        mono_param;
      (* 7. Effects and partiality: external, wrapper calling external, let rec,
            runtime_failure, assert false arm, incomplete match, local param. *)
      let check_impure label decl =
        let src = base_box ^ decl ^ {hole|let f : ∀a, k, n. Box (a, k) → Box (a, n) → Integer 0 = fun l r ->
  if ? then need_le l r else 0
|hole} in
        assert_withheld_guard ~label
          ~guard_sub:"guard (if): k ≤ n"
          ~carrier_sub:"carried by: k in l : Box (a, k); n in r : Box (a, n)"
          ~reason_sub:"edit withheld: index k is not directly bound as an Integer variable in scope"
          src in
      check_impure "ext_accessor"
        "external let size : ∀a, n. Box (a, n) → Integer n = \"fun _ -> 0\"\n";
      check_impure "ext_wrapper"
        ("external let ping : Integer 0 → Integer 0 = \"fun _ -> 0\"\n" ^
         "let size = function EmptyB -> ping 0 | FullB (_, k) -> k\n");
      check_impure "rec_accessor"
        "let rec size : ∀a, n. Box (a, n) → Integer n = fun b -> size b\n";
      check_impure "fail_accessor"
        "let size : ∀a, n. Box (a, n) → Integer n = fun _ -> runtime_failure \"boom\"\n";
      check_impure "assert_false_accessor"
        "let size : ∀a, n[1 ≤ n]. Box (a, n) → Integer n = function EmptyB -> assert false | FullB (_, k) -> k\n";
      check_impure "incomplete_match"
        "let size = function FullB (_, k) -> k\n";
      (* One certified pure accessor alongside an impure one is not ambiguous. *)
      let pure_plus_ext = base_box ^ pure_size ^ {hole|external let ext_size : ∀a, n. Box (a, n) → Integer n = "fun _ -> 0"
let f : ∀a, k, n. Box (a, k) → Box (a, n) → Integer 0 = fun l r ->
  if ? then need_le l r else 0
|hole} in
      let pe_spliced = apply_guard pure_plus_ext in
      assert_bool pe_spliced (contains pe_spliced "if size l <= size r then");
      let _, pe_annot = infer_source pe_spliced in
      check_and_run pe_annot;
      (* 8. Ambiguity: two pure projections, two carriers of the same raw index,
            direct binding winning over ambiguous accessors, and an entry-equal
            second carrier not causing false ambiguity. *)
      let two_accessors = base_box ^ pure_size ^ {hole|let depth = function
  | EmptyB -> 0
  | FullB (_, k) -> k
let f : ∀a, k, n. Box (a, k) → Box (a, n) → Integer 0 = fun l r ->
  if ? then need_le l r else 0
|hole} in
      assert_withheld_guard ~label:"two_accessors"
        ~guard_sub:"guard (if): k ≤ n"
        ~carrier_sub:"carried by: k in l : Box (a, k); n in r : Box (a, n)"
        ~reason_sub:"edit withheld: ambiguous accessor for index k: depth l, size l"
        two_accessors;
      let direct_beats_amb = base_box ^ pure_size ^ {hole|let depth = function
  | EmptyB -> 0
  | FullB (_, k) -> k
let f : ∀a, k, n. Box (a, k) → Box (a, n) → Integer 0 = fun l r ->
  let sl = size l in
  let sr = size r in
  if ? then need_le l r else 0
|hole} in
      let dba_spliced = apply_guard direct_beats_amb in
      assert_bool dba_spliced (contains dba_spliced "if sl <= sr then");
      let two_carriers = base_box ^ pure_size ^ {hole|external let need_pos : ∀a, k[1 ≤ k]. Box (a, k) → Integer 0 = "fun _ -> 0"
let f : ∀a, k. Box (a, k) → Box (a, k) → Integer 0 = fun l1 l2 ->
  if ? then need_pos l1 else 0
|hole} in
      assert_withheld_guard ~label:"two_carriers"
        ~guard_sub:"guard (if): 1 ≤ k"
        ~carrier_sub:"carried by: k in l1 : Box (a, k), l2 : Box (a, k)"
        ~reason_sub:"edit withheld: ambiguous accessor for index k: size l1, size l2"
        two_carriers;
      let entry_eq_no_false_amb = base_box ^ pure_size ^ {hole|external let need_pos : ∀a, k[1 ≤ k]. Box (a, k) → Integer 0 = "fun _ -> 0"
let f : ∀a, k, n. Box (a, k) → Box (a, n) → Integer 0 = fun l r ->
  if size l <= size r then
    if size r <= size l then
      if ? then need_pos l else 0
    else 0
  else 0
|hole} in
      let eqa_spliced = apply_guard entry_eq_no_false_amb in
      assert_bool eqa_spliced (contains eqa_spliced "if 1 <= size l then");
      let _, eqa_annot = infer_source eqa_spliced in
      check_and_run eqa_annot;
      (* 9. Retained #583 gates: two-comparison guard and failing else branch. *)
      let two_cmp_acc = base_box ^ pure_size ^ {hole|external let need_band : ∀a, k[1 ≤ k ∧ k ≤ 5]. Box (a, k) → Integer 0 = "fun _ -> 0"
let f : ∀a, k. Box (a, k) → Integer 0 = fun b ->
  if ? then need_band b else 0
|hole} in
      assert_withheld_guard ~label:"two_cmp_acc"
        ~guard_sub:"guard (if): 1 ≤ k ∧ k ≤ 5"
        ~carrier_sub:"carried by: k in b : Box (a, k)"
        ~reason_sub:"edit withheld: conjunction of 2 comparisons; single-comparison edits only"
        two_cmp_acc;
      let bad_else_create = avl_before "let create" ^ {hole|let create :
   ∀k, n, a[k ≤ n + 2 ∧ 0 ≤ k ∧ n ≤ k + 2 ∧ 0 ≤ n].
   Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1)].Avl (a, i) =
  fun l x r ->
  eif ? then Node (l, x, r, height r + 1)
  else Node (l, x, r, height r + 1)
|hole} in
      assert_withheld_guard ~label:"bad_else_create"
        ~guard_sub:"guard (eif): k ≤ n"
        ~carrier_sub:"carried by: k in l : Avl (a, k); n in r : Avl (a, n)"
        ~else_sub:"else branch: does not check under negation"
        ~reason_sub:"edit withheld: else branch does not check under the negation"
        bad_else_create);
]

(** {2 The -allow_dead_code hint (#389)}

    The CLI suggests -allow_dead_code only when an arm is dead. *)

let tag_decls =
  "datatype Tag : type\n" ^
  "datacons A : Tag Bool\n" ^
  "datacons B : Tag String\n"

let tag_pair_decls =
  tag_decls ^
  "datatype Pair\n" ^
  "datacons Both : ∀a. Tag a * Tag a ⟶ Pair\n"

let type_mismatch = "Contradiction in type: Type mismatch"

type floor_fixture = {
  case : string;
  name : string;
  source : string;
}

let tests =
  (* Every bench/floor verdict test registers its fixture name(s) here when
     the suite is constructed; the #329 coverage test compares that registered
     set against every [bench/floor/*.gadt] file on disk (non-[.gadt] files
     such as NOTES.md are ignored). Each registered name must be read by its
     test, and [read] refuses names that were not registered for that test. *)
  let floor_variants_registered = ref [] in
  let floor_test names label f =
    floor_variants_registered := List.rev_append names !floor_variants_registered;
    label >:: (fun () ->
      let used = ref [] in
      let read name =
        if not (List.mem name names) then
          invalid_arg ("unregistered bench/floor variant: " ^ name);
        used := name :: !used;
        { case = label; name; source = input_file (floor_path name ^ ".gadt") } in
      f read;
      assert_equal
        ~msg:(label ^ ": registered bench/floor variant was not read")
        ~printer:(String.concat ", ")
        (List.sort_uniq String.compare names)
        (List.sort_uniq String.compare !used)) in
  (* [read_floor] pairs each fixture with the label of the case reading it. *)
  let infer_floor { case; name; source } =
    infer_source ~check:true ~fixture:(case, "bench/floor/" ^ name) source in
  let floor_fft_accepts name label expected =
    floor_test [name] label (fun read_floor ->
      let sigs, annot = infer_floor (read_floor name) in
      Checker.check_program annot;
      let actual = Terms.pr_to_str Terms.pr_typscheme (List.assoc "fft" sigs) in
      assert_bool (Printf.sprintf "fft: expected %s, got %s" expected actual)
        (equal_signature_tokens expected actual);
      ignore (compile_exported_ml annot)) in
  (* Shared scaffold for solver-exhaustion controls: saves and restores
     [Checker.rlimit] and [Checker.timeout_ms], and runs [run_fixture] on a
     fresh scratch copy of [name] after resetting compiler state. *)
  let with_low_limit_fixture name f =
    let file = example_path name in
    let rlimit = !Checker.rlimit and timeout = !Checker.timeout_ms in
    let run ?expected_rejections ?must_decide ?quantifier_free () =
      Terms.reset_state ();
      Infer.reset_state ();
      with_scratch_copy file (fun out ->
          ignore (run_fixture ?expected_rejections ?must_decide ?quantifier_free
                    ~do_ml:false ~full_annot:false file out)) in
    Fun.protect ~finally:(fun () ->
        Checker.rlimit := rlimit;
        Checker.timeout_ms := timeout)
      (fun () -> f ~timeout run) in
  "InvarGenT" >::: hole_report_tests @ [
      cli_help_defaults;
      "#350: a fixture pass-count record carries its suite case and budget" >:: (fun () ->
        let path = Filename.temp_file "invargent_pass_counts_" ".tsv" in
        Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
            let case = "inline: a budget of 7" in
            with_iterations 7 (fun () ->
                record_fixture_pass_count ~path ~case "inline_pair" (fun () ->
                    ignore (infer_source "let f = (1, 2)")));
            let fields = match String.split_on_char '\n' (input_file path) with
              | [record; ""] -> String.split_on_char '\t' record
              | _ -> assert_failure ("expected one record in " ^ path) in
            (match fields with
             | [search_field; "inline_pair"; recorded_case; "7"; count] ->
               assert_equal ~printer:(fun x -> x) "new" search_field;
               assert_equal ~printer:(fun x -> x) case recorded_case;
               (match int_of_string_opt count with
                | Some n -> assert_bool ("pass count within the budget: " ^ count) (1 <= n && n <= 7)
                | None -> assert_failure ("malformed pass count: " ^ count))
             | _ -> assert_failure ("unexpected record: " ^ String.concat " | " fields));
            List.iter (fun bad ->
                assert_raises (Invalid_argument (Printf.sprintf
                    "fixture pass-count case label is empty or has a tab or line break: %S" bad))
                  (fun () -> record_fixture_pass_count ~path ~case:bad "x" ignore))
              [""; "a\tb"; "a\rb"; "a\nb"];
            (match with_iterations 7 (fun () ->
                 record_fixture_pass_count ~path ~case "x" (fun () ->
                     SearchConfig.iterations_timeout := 8)) with
             | () -> assert_failure "a budget change during the run was recorded"
             | exception Fun.Finally_raised (Failure msg) ->
               assert_equal ~printer:(fun x -> x)
                 (case ^ ": iteration budget changed from 7 to 8 during the fixture run") msg)));
      "all GADT example sources have well-sorted written indices" >:: (fun () ->
        let dir = Filename.dirname (example_path "pointwise_head") in
        let saved_file = !Defs.current_file_name in
        let errors =
          Fun.protect ~finally:(fun () -> Defs.current_file_name := saved_file) (fun () ->
              Sys.readdir dir |> Array.to_list |> List.filter_map (fun file ->
                  match Filename.chop_suffix_opt ~suffix:".gadt" file with
                  | None -> None
                  | Some name
                    when ProgramManifest.is_untranslated name || fixture_int_size_mismatch name -> None
                  | Some _ ->
                    Terms.reset_state ();
                    let path = Filename.concat dir file in
                    Defs.current_file_name := path;
                    match In_channel.with_open_text path (fun input ->
                        let lexbuf = Lexing.from_channel input in
                        Lexing.set_filename lexbuf path;
                        ignore (InvarGenT.parse lexbuf)) with
                    | () -> None
                    | exception Defs.Report_toplevel (msg, loc) ->
                      let place = match loc with
                        | None -> file
                        | Some loc -> Format.asprintf "%s %a" file Defs.pr_loc loc in
                      Some (place ^ " " ^ msg))) in
        assert_equal ~printer:(String.concat "\n") [] errors);
      "#477: every .gadti.target parses back and is compared by a golden case" >:: (fun () ->
        let dir = Filename.dirname (example_path "pointwise_head") in
        let suffix = ".gadti.target" in
        let targets =
          Sys.readdir dir |> Array.to_list
          |> List.filter (fun file -> Filename.check_suffix file suffix)
          |> List.sort String.compare in
        assert_bool "expected .gadti.target fixtures in examples/" (targets <> []);
        let saved_file = !Defs.current_file_name in
        let parse_errors = List.concat_map (fun file ->
            let name = Filename.chop_suffix file suffix in
            if fixture_int_size_mismatch name
            then []
            else (
              let path = Filename.concat dir file in
              let content = input_file path in
              Defs.current_file_name := file;
              Fun.protect ~finally:(fun () ->
                  Defs.current_file_name := saved_file) (fun () ->
                  check_signature_roundtrip ~filename:path file content))) targets in
        let orphans = List.filter_map (fun file ->
            let name = Filename.chop_suffix file suffix in
            if Hashtbl.mem golden_targets name then None else Some file) targets in
        let errors =
          parse_errors
          @ List.map (fun file -> file ^ ": no golden test case compares this target") orphans in
        assert_equal ~printer:(String.concat "\n") [] errors);
      "#546: signature round-trip check catches silent precedence misparses" >:: (fun () ->
        let assert_roundtrip_ok label sig_text =
          assert_equal ~msg:label ~printer:(String.concat "\n")
            [] (check_signature_roundtrip label sig_text) in
        let assert_silent_misparse ?(what = "scheme") label expected_item sig_text =
          (* Confirm the broken signature parses silently first, then verify
             the reprint comparison catches the regrouped scheme. *)
          Terms.reset_state ();
          Fun.protect ~finally:Terms.reset_state (fun () ->
              ignore (InvarGenT.parse_signature (Lexing.from_string sig_text)));
          match check_signature_roundtrip label sig_text with
          | [] ->
            assert_failure (label ^ ": expected reprint mismatch, but check passed")
          | errs ->
            let combined = String.concat "\n" errs in
            assert_bool
              (Printf.sprintf "%s: expected mismatch for %s, got:\n%s"
                 label expected_item combined)
              (contains combined ("(" ^ expected_item ^ "): reprinted " ^ what ^ " differs")) in
        let datacons args =
          "datatype T : int\n" ^
          "datacons C : ∀n[0 ≤ n]. " ^ args ^ " ⟶ T (n + 1)\n" in
        assert_roundtrip_ok "datacons argument list"
          (datacons "Integer n * Bool");
        assert_silent_misparse ~what:"constructor arguments"
          "redundant constructor argument parentheses" "C"
          (datacons "(Integer n) * Bool");
        (* Real motivating fixture (#519 / #546): removing the parens around
           rowMax's function element inside the returned pair still parses as a
           five-argument function returning a pair, and must fail the sweep.
           Locate the parens by token position so formatting changes cannot
           break the mutation. *)
        let rowmax_ok = input_file (example_path "liquid_gauss_rowMax_2" ^ ".gadti.target") in
        assert_roundtrip_ok "liquid_gauss_rowMax_2 intact" rowmax_ok;
        let rowmax_broken =
          let buf = Lexing.from_string rowmax_ok in
          let rec lex acc = match Lexer.token buf with
            | Parser.EOF -> List.rev acc
            | tok -> lex ((Lexing.lexeme_start buf, tok) :: acc) in
          let rec find_rowmax = function
            | (_, Parser.LIDENT_RESERVED "val")
              :: (_, Parser.LIDENT_ABCRST "rowMax")
              :: (_, Parser.COLON) :: rest -> rest
            | _ :: rest -> find_rowmax rest
            | [] -> assert_failure "val rowMax not found in liquid_gauss_rowMax_2.gadti.target" in
          let rec find_inner_open = function
            | (_, Parser.LPAREN) :: (open_pos, Parser.LPAREN) :: rest ->
              let rec find_close depth = function
                | (close_pos, Parser.RPAREN) :: (_, Parser.COMMA) :: _ when depth = 0 ->
                  open_pos, close_pos
                | (_, Parser.LPAREN) :: rest -> find_close (depth + 1) rest
                | (_, Parser.RPAREN) :: rest when depth > 0 -> find_close (depth - 1) rest
                | _ :: rest -> find_close depth rest
                | [] -> assert_failure "matching inner ')' not found in rowMax" in
              find_close 0 rest
            | _ :: rest -> find_inner_open rest
            | [] -> assert_failure "parenthesized pair element '((' not found in rowMax" in
          let open_pos, close_pos = find_inner_open (find_rowmax (lex [])) in
          String.sub rowmax_ok 0 open_pos
          ^ String.sub rowmax_ok (open_pos + 1) (close_pos - open_pos - 1)
          ^ String.sub rowmax_ok (close_pos + 1) (String.length rowmax_ok - close_pos - 1) in
        assert_silent_misparse "liquid_gauss_rowMax_2 unparenthesized arrow in pair"
          "rowMax" rowmax_broken;
        (* Unparenthesized arrow in a unary constructor wrapping a tuple. *)
        assert_roundtrip_ok "unary constructor wrapping tuple of arrow"
          "datatype Box : type\nval f : ∀a, b, c. Box (((a → b), c))";
        assert_silent_misparse "unparenthesized arrow in Box tuple" "f"
          "datatype Box : type\nval f : ∀a, b, c. Box (a → b, c)";
        (* Multi-argument constructor with parenthesized arrow arguments. *)
        assert_roundtrip_ok "multi-arg constructor with arrows"
          "datatype Pair : type * type\nval f : ∀a, b, c. Pair ((a → b), (b → c))";
        (* Right-associated arrow with redundant parens vs left-associated arrow. *)
        assert_roundtrip_ok "left-associated arrow"
          "val f : ∀a, b, c. (a → b) → c";
        assert_silent_misparse "redundant parens on right-associated arrow" "f"
          "val f : ∀a, b, c. a → (b → c)";
        (* Unparenthesized tuple containing an existential. *)
        assert_roundtrip_ok "parenthesized tuple with existential"
          "val f : ∀b. (∃a.a, b)";
        assert_silent_misparse "unparenthesized tuple with existential" "f"
          "val f : ∀b. ∃a.a, b";
        (* Redundant parens around a linear sum stay caught. *)
        assert_silent_misparse "redundant parens around linear sum" "f"
          "val f : ∀n. Integer ((n + 1))";
        (* Guard formulas: Eqty regrouping, expanded constant products, and
           redundant parens in a retained nonlinear product stay caught. *)
        assert_silent_misparse "Eqty with unparenthesized arrow in tuple" "f"
          "val f : ∀a, b, c[a = (b → c, b)]. a → b";
        assert_silent_misparse "constant product over parenthesized sum" "f"
          "val f : ∀i, k, n[2 * (i + k) = n]. Integer i → Integer k → Integer n";
        assert_roundtrip_ok "retained nonlinear product"
          "val f : ∀i, k, n[i*(k + n) = n]. Integer i → Integer k → Integer n";
        assert_silent_misparse "redundant parens in retained nonlinear product" "f"
          "val f : ∀i, k, n[i * ((k + n)) = n]. Integer i → Integer k → Integer n";
        (* Allowed benign normalizations and all val/external header forms pass. *)
        assert_roundtrip_ok "headers, doc comments, and allowed normalizations"
          "(** doc *)\n\
           datatype T : int\n\
           external raw : ∀i, k, n[i + k + 1 ≤ n]. Integer (n + k + i) → T n\n\
           external val prim : ∀i, k, n[i = max (2 k + n, k + n + 19)]. Integer i → Bool\n\
           (** val doc *)\n\
           val f : ∀i, k, n. Integer i → ∃n, k[0 ≤ n ∧ n ≤ k ∧ i ≤ max (2 k + n, k + n + 19)]. (Integer n, Integer k)";
        (* Extremum canonicalization equates equivalent pivots and distinguishes
           different constants and Opti vs Subopti (#546). *)
        let canon s = canonicalize_scheme_tokens (signature_tokens s) in
        let sub_i = "[i ≤ max (2 k + n, k + n + 19)]" in
        let sub_n = "[min (-2 k + i, -k + i + -19) ≤ n]" in
        let sub_n_20 = "[min (-2 k + i, -k + i + -20) ≤ n]" in
        assert_equal ~msg:"skew_floor Subopti pivots compare equal"
          (canon sub_i) (canon sub_n);
        assert_bool "Subopti rejects constant change 19 -> 20 across pivots"
          (canon sub_i <> canon sub_n_20);
        let opt_i = "[i = max (2 k + n, k + n + 19)]" in
        let opt_n = "[n = min (i + -2 k, i + -k + -19)]" in
        let opt_n_20 = "[n = min (i + -2 k, i + -k + -20)]" in
        assert_equal ~msg:"Opti pivots compare equal"
          (canon opt_i) (canon opt_n);
        assert_bool "Opti rejects constant change 19 -> 20 across pivots"
          (canon opt_i <> canon opt_n_20);
        assert_bool "Subopti and Opti stay distinct"
          (canon sub_i <> canon opt_i));
      "the JCA notes' copies of the fixtures differ only where listed" >:: (fun () ->
        assert_equal ~printer:(String.concat ", ")
          ~msg:"copies in jca/agent-collab that differ from examples/"
          jca_copies_that_differ (jca_copy_differences ()));
      "an expected refutation with a required verdict fails on solver exhaustion" >:: (fun () ->
        let name = "liquid_bsearch_simpler_exact" in
        with_low_limit_fixture name (fun ~timeout run ->
            let run_with must_decide =
              run ~expected_rejections:[name, "#147"] ~must_decide () in
            run_with [name];
            Checker.rlimit := 1;
            run_with [];
            match run_with [name] with
            | () -> assert_failure "required refutation passed without a definite verdict"
            | exception Checker.Rejected {refuted = false; msg; _} ->
              assert_bool msg (contains msg "resource limit");
              assert_bool msg (contains msg "base -check_rlimit 1 and -check_timeout 0");
              assert_equal timeout !Checker.timeout_ms));
      "a quantifier-free fixture fails on solver exhaustion" >:: (fun () ->
        (* At a resource limit of 1 the checker decides nothing. Unlisted, the
           fixture passes through the unchecked fallback (#39); listed as
           quantifier-free, it must fail, since that fallback would skip the
           count of quantified queries (#448). Both halves run without a wall
           clock, so the resource limit alone leaves the check undecided, and
           with the fixture's own abduction budget (bench/programs.tsv). *)
        let name = "limit_result_keys" in
        assert_bool (name ^ " is quantifier-free") (List.mem name quantifier_free);
        let abd = !GuardBudget.abd_timeout_count in
        Fun.protect ~finally:(fun () -> GuardBudget.abd_timeout_count := abd) (fun () ->
            GuardBudget.abd_timeout_count := 40;
            with_low_limit_fixture name (fun ~timeout:_ run ->
                let run_with quantifier_free = run ~quantifier_free () in
                run_with [name];
                Checker.rlimit := 1;
                Checker.timeout_ms := 0;
                run_with [];
                match run_with [name] with
                | () -> assert_failure "a quantifier-free fixture passed without an accepted verdict"
                | exception OUnitTest.OUnit_failure msg ->
                  assert_bool msg (contains msg ("quantifier-free " ^ name ^ " undecided"));
                  assert_bool msg (contains msg "the solver could not decide");
                  assert_bool msg (contains msg "[the solver ran out of its resource limit: canceled; see -check_rlimit]");
                  assert_bool msg (not (contains msg "ambiguous"));
                  assert_bool msg (not (contains msg "-check_timeout")))));
      "quantifier_free and expected_rejections are disjoint" >:: (fun () ->
        let check_disjoint ~quantifier_free ~expected_rejections =
          let overlap =
            List.filter (fun name -> List.mem_assoc name expected_rejections) quantifier_free in
          assert_equal
            ~msg:"quantifier_free and expected_rejections must be disjoint (expected rejections skip the quantifier-free check)"
            ~printer:(String.concat ", ") [] overlap in
        check_disjoint ~quantifier_free ~expected_rejections;
        (* Negative control: an overlapping fixture must fail the assertion. *)
        let sample = List.hd quantifier_free in
        match check_disjoint ~quantifier_free ~expected_rejections:((sample, "#0") :: expected_rejections) with
        | () -> assert_failure "overlapping quantifier_free and expected_rejections was accepted"
        | exception OUnitTest.OUnit_failure msg ->
          assert_bool msg (contains msg sample));
      "fixture basenames select both fixture runners and the README verdict selectors one fixture through -only-name" >:: (fun () ->
        let exe = Sys.executable_name in
        let selects selector name =
          let input = Unix.open_process_args_in exe
              [|exe; "-slice"; "1/1"; "-only-name"; selector; "-list-test"|] in
          let paths =
            match In_channel.input_lines input with
            | paths -> paths
            | exception exn -> ignore (Unix.close_process_in input); raise exn in
          assert_equal ~msg:selector (Unix.WEXITED 0) (Unix.close_process_in input);
          assert_equal ~msg:selector ~printer:(String.concat "\n")
            [name] (List.map (fun path ->
                match String.split_on_char ':' path with
                | "InvarGenT" :: _ :: "InvarGenT" :: _ :: label :: _ -> label
                | _ -> path) paths) in
        List.iter (fun name -> selects ("InvarGenT:" ^ name) name)
          ["pointwise_rbtree_rotate"; "only_guarded_arm"; "matrix_flatten"];
        (* README.md gives these selectors for checking a new z3 pin. *)
        List.iter (fun name -> selects ("required verdict for " ^ name) name)
          ["moving_interval_guard"; "moving_native_menu"]);
      "rejection_of distinguishes quantifier violations by exception constructor" >:: (fun () ->
        let msg = "Quantifier violation" in
        let loc = Defs.dummy_loc in
        let print = function
          | None -> "None"
          | Some rejection -> pr_rejection rejection in
        List.iter (fun sort ->
            assert_equal ~printer:print (Some (Quantifier_violation sort))
              (rejection_of (Terms.NoAnswer (sort, msg, None, loc)));
            assert_equal ~printer:print None
              (rejection_of (Terms.Contradiction (sort, msg, None, loc))))
          [Defs.Num_sort; Defs.Type_sort]);
      "a failed fully annotated solve restores the annotation settings" >:: (fun () ->
        let file, channel = Filename.open_temp_file "invargent_annotations" ".gadt" in
        output_string channel "let bad : Bool = 1";
        close_out channel;
        Terms.reset_state (); Infer.reset_state ();
        let before = !Infer.annotating_fun, !Infer.annotating_letin in
        Fun.protect ~finally:(fun () -> Sys.remove file) (fun () ->
            assert_rejected "the written type is inconsistent" Type_mismatch (fun () ->
                ignore (InvarGenT.process_file ~full_annot:true file)));
        assert_equal before (!Infer.annotating_fun, !Infer.annotating_letin));
      "#9: a definition whose result type is unconstrained (unconstrained_result)" >:: (fun () ->
        (* [let rec y = any True] binds a call (#261). The fixture used to
           get [v : ∀a. a], [k : ∀a. a → a] and [h : ∀a. Bool → a]. *)
        let source = input_file (example_path "unconstrained_result" ^ ".gadt") in
        assert_rejects "a call is not a value"
          (Source "right-hand side of let rec y is not a value") source;
        (* Its first definition alone is a call at the toplevel, and its
           unconstrained type would be generalized. *)
        assert_rejects "the type of a call is not generalized"
          (Source "definition of v is not a value")
          "external let any : ∀a. Bool → a = \"fun _ -> Obj.magic 0\"\nlet v = any True\n");
      "#9: a call that never returns has any result type (diverging_result)" >:: (fun () ->
        (* [let diverge = loop True] used to get [∀a. a] (#261). *)
        assert_rejects "the type of a call is not generalized"
          (Source "definition of diverge is not a value")
          (input_file (example_path "diverging_result" ^ ".gadt")));
      (* [Pick 0] fails the guard on [only]'s sole arm. *)
      run_example
        ~description:"#9: a function whose only arm is unreachable keeps its result type"
        ~test_annot:true ~nodeadcode:false ~expect_exn:"Match_failure" "only_guarded_arm";
      run_example
        ~description:"arithmetic abduction combines independent premise rows"
        "joint_affine_abduction";
      run_example
        ~description:"a verified broader guard preserves both caller alternatives"
        "broader_guard";
      run_example
        ~description:"an identity view exposes a constructor invariant to append"
        "constructor_value_view";
      run_example
        ~description:"finite constructor observations broaden ordinary value bindings"
        ~full_annot:true "constructor_value_bounds";
      run_example
        ~description:"affine constructor cycles recover their limiting guards"
        ~full_annot:true "affine_cyclic_values";
      run_example
        ~description:"spectral bounds admit the sharp caller of a cyclic value"
        ~full_annot:true "spectral_cyclic_value";
      run_example
        ~description:"the written octagon covers every field of a fixed-root cycle"
        ~full_annot:true "fixed_orbit";
      "the next unfolding excludes a smaller scale" >:: (fun () ->
        let code = input_file (example_path "spectral_cyclic_value" ^ ".gadt") in
        assert_rejects "the first tile requires at least eight thirds" Num_abduction
          (code ^ "\nlet bad : Orbit (0,0,0,5/2,5/2,5/2) = ring"));
      run_example
        ~description:"later caller families can select a deeper common cyclic scheme"
        ~full_annot:true "caller_cyclic_value";
      "#386: inapplicable guards stay unreached when the caller guard proposes" >:: (fun () ->
        let source = input_file (example_path "caller_cyclic_value" ^ ".gadt") in
        let _, reached =
          TestFixtures.reached_during (fun () -> ignore (infer_source source)) in
        assert_bool "cycle_caller should be reached" (List.memq Strategy.cycle_caller reached);
        let earlier =
          [Strategy.cycle_affine; Strategy.cycle_planar;
           Strategy.cycle_word; Strategy.cycle_spectral] in
        assert_equal ~printer:(String.concat ", ") []
          (List.filter_map (fun s ->
               if List.memq s reached then Some s.Strategy.name else None) earlier));
      run_example
        ~description:"private folds can open afresh at the rotating child"
        ~full_annot:true "folded_cyclic_value";
      "a plain alias preserves the deep inferred cyclic scheme" >:: (fun () ->
        let source = "datatype Probe : num * num * num\n" ^
          "datacons Spin : ∀x,y,z[x≤1+z]. Probe (3/5 x + -4/5 y,4/5 x + 3/5 y,2 z) ⟶ Probe (x,y,z)\n" ^
          "let rec probe = Spin probe\nlet alias = probe\nlet family : ∀w[1/4096≤w]. Probe (1,0,w) = alias" in
        ignore (infer_source source));
      run_example
        ~description:"folded witnesses cover a point, a box and an unbounded ray through an alias"
        ~full_annot:true "inferred_folded_cycle";
      run_example
        ~description:"recursive guards can require a weighted prefix and a zero-slack face"
        ~full_annot:true "weighted_prefix_cycle";
      run_example
        ~description:"recursive values admit the finite word domain and the limiting shear face"
        ~full_annot:true "word_guard_cycle";
      "a caller can violate only the last layer of a recursive guard" >:: (fun () ->
        let source = input_file (example_path "word_guard_cycle" ^ ".gadt") in
        assert_rejects "the fifth layer excludes the caller" Num_abduction
          (source ^ "\nlet wrong : Node (-11,-5,-5,1) = node");
        assert_rejects "the shear fails after three steps" Num_abduction
          (source ^ "\nlet wrong : Shear (-7,6,1) = shear"));
      run_example
        ~description:"ten private folds admit a thousand-step quadratic caller"
        ~full_annot:true "folded_quadratic_cycle";
      "#435: the caller guard stays unreached when only the folded guard proposes" >:: (fun () ->
        let source = input_file (example_path "folded_quadratic_cycle" ^ ".gadt") in
        let _, reached =
          TestFixtures.reached_during (fun () -> ignore (infer_source source)) in
        assert_bool "cycle_folded should be reached" (List.memq Strategy.cycle_folded reached);
        assert_bool "cycle_caller should stay unreached"
          (not (List.memq Strategy.cycle_caller reached)));
      "the quadratic guard can first fail at step 1024" >:: (fun () ->
        let source = input_file (example_path "folded_quadratic_cycle" ^ ".gadt") in
        assert_rejects "one less than the square violates the guard at step 1024" Num_abduction
          (source ^ "\nlet wrong : Curve (1024,1048575) = alias"));
      "a cheaper five-step word can invalidate a costly one-step opening" >:: (fun () ->
        let source = input_file (example_path "weighted_prefix_cycle" ^ ".gadt") in
        assert_rejects "the fifth forward guard excludes this point" Num_abduction
          (source ^ "\nlet wrong : Hex (2,2,1) = hex"));
      "a safe point with an infinite neutral orbit has no polyhedral typing" >:: (fun () ->
        let source = input_file (example_path "weighted_prefix_cycle" ^ ".gadt") in
        assert_rejects "positive slack still permits infinitely many neutral steps" Num_abduction
          (source ^ "\nlet wrong : Held (1/4,0,20) = held"));
      "a near-isometric recursive field admits the boundary caller" >:: (fun () ->
        let code = "datatype Probe : num * num * num\n" ^
          "datacons Spin : ∀x,y,z[x≤1+z]. Probe (15/17 x + -8/17 y,8/17 x + 15/17 y,1025/1024 z) ⟶ Probe (x,y,z)\n" ^
          "let rec probe = Spin probe\nlet use : Probe (2,0,1) = probe" in
        (* The acceptance must be definite: its checker query takes about 14 s
           on a Ryzen AI Max+ 395, past the 10 s wall-clock default. As for a
           [must_decide] fixture, the solver's resource limit alone decides. *)
        let timeout = !Checker.timeout_ms in
        Checker.timeout_ms := 0;
        Fun.protect ~finally:(fun () -> Checker.timeout_ms := timeout) (fun () ->
            ignore (infer_source code)));
      "large index sums cannot wrap to a different singleton type" >:: (fun () ->
        let c = string_of_int max_int in
        let source = "external let scale : ∀i. Integer i → Integer ("^c^" i + "^c^" i) = \"fun _ -> 0\"\n" in
        assert_rejects "two maximal coefficients at one do not give minus two" Num_abduction
          (source ^ "let wrong : Integer (-2) = scale 1");
        ignore (infer_source (source ^ "let at_origin : Integer 0 = scale 0")));
      "a constructor can retain an oversized sum in its written guard" >:: (fun () ->
        let c = string_of_int max_int in
        let source = "datatype Input : int\ndatacons One : Input 1\ndatacons Origin : Input 0\n" ^
          "datatype Output : int\ndatacons Scaled : ∀i. Input i ⟶ Output ("^c^" i + "^c^" i)\n" in
        ignore (infer_source (source ^ "let at_origin : Output 0 = Scaled Origin"));
        assert_rejects "a constructor result with two maximal coefficients cannot wrap" Range
          (source ^ "let wrong : Output (-2) = Scaled One"));
      "signed literals and denominators are checked at the source" >:: (fun () ->
        let literal n = "external let sample : Integer ("^n^") = \"0\"" in
        let lower = string_of_int min_int in
        List.iter (fun (n, reason) -> assert_rejects n reason (literal n))
          ["- "^lower, Range; String.sub lower 1 (String.length lower-1), Range;
           "1/0", Source "Zero denominator"];
        ignore (infer_source (literal lower));
        ignore (infer_source ("external let sample : ∀i[i=min(0,"^lower^")]. Integer i = \"0\"")));
      "a negative denominator moves its sign to the numerator" >:: (fun () ->
        let program = InvarGenT.parse (Lexing.from_string
            "external let f : ∀x. Num x → Num (x + 1/-2) = \"fun x -> x\"\n\
             external let g : ∀x. Num x → Num (-3/-4 x) = \"fun x -> x\"") in
        let printed = Format.asprintf "%a" Terms.pr_program program in
        assert_bool printed (contains printed "(-1/2)" && contains printed "(3/4) x");
        assert_bool printed (not (contains printed "/-")));
      "parse and file errors are reported, not raised as exceptions" >:: (fun () ->
        assert_rejects "a test as the first phrase" (Source "Syntax error") "test (1)";
        assert_rejects "a parenthesized negative denominator" (Source "Syntax error")
          "external let sample : Integer (1/(-2)) = \"0\"";
        let dir = Filename.temp_dir "invargent_missing" "" in
        Fun.protect ~finally:(fun () -> Sys.rmdir dir) (fun () ->
            assert_rejected "a missing input file" (Source "No such file") (fun () ->
                ignore (InvarGenT.process_file (Filename.concat dir "missing.gadt")))));
      "a refused type variable's error lists the letters of each sort" >:: (fun () ->
        let source = "datatype T : type\ndatacons K : ∀u. T u" in
        assert_rejects "a variable that starts with u"
          (Source "type variable <u> starts with a letter reserved for a future sort. \
                   The first letter selects the sort: \
                   a b c r s t for type; i j k l m n for int; w x y z for num; o p q for order; e f g h for lattice") source);
      "declared integer indices and the external numeric conversion" >:: (fun () ->
        List.iter (fun (source, reason) ->
            assert_rejects source (Source reason) source)
          ["external let f : ∀x. Integer x = \"0\"", "Sort mismatch for Integer";
           "external let f : Integer (1/2) = \"0\"", "Sort mismatch for Integer";
           "datatype Box : int\ndatacons K : ∀x. Box x", "Sort mismatch for Box";
           "external let f : Int 0 = \"0\"", "Type arity mismatch for Int"];
        let source = {|
external let to_num : ∀n[0≤n ∧ n≤1024]. Integer n → Num n = "float_of_int"
external let needs_half : ∀x[2 x = 1]. Num x → Bool = "fun x -> x = 0.5"
external let half : Num (1/2) = "0.5"
external let output : ∀n. Num n → Int = "int_of_float"
let good = output (to_num (2 + 3))
let fractional = needs_half half
|} in
        let _, annot = infer_source source in
        InvarGenT.check_annotated annot;
        let path, chan = Filename.open_temp_file "invargent_conversion" ".ml" in
        Fun.protect ~finally:(fun () -> close_out_noerr chan; Sys.remove path) (fun () ->
            Format.fprintf (Format.formatter_of_out_channel chan)
              "%a@\nlet () = assert (good = 5 && fractional)@\n%!"
              (OCaml.pr_ml ~funtys:false ~lettys:false) annot;
            close_out chan;
            assert_equal 0 (Sys.command ("ocaml -noinit " ^ Filename.quote path))));
      "numeric conditionals prove the integer else guard" >:: (fun () ->
        let source = {|
external let below : ∀n[n≤0]. Integer n → Integer 0 = "fun n -> assert (n <= 0); 0"
external let above : ∀n[1≤n]. Integer n → Integer 1 = "fun n -> assert (n >= 1); 1"
external let check_zero : ∀n. Integer n → Bool = "fun n -> assert (n = 0); true"
external let one : ∀n. Integer n → Bool = "fun n -> assert (n = 1); true"
let plain : ∀n. Integer n → Bool = fun a ->
  if a <= 0 then check_zero (below a) else one (above a)
let packed : ∀n. Integer n → ∃i[0≤i ∧ i≤1]. Integer i = fun a ->
  eif a <= 0 then below a else above a
let eq = plain 0
let gt = plain 1
let packed_eq = let r = packed 0 in check_zero r
let packed_gt = let r = packed 1 in one r
|} in
        let _, annot = infer_source source in
        check_and_run annot);
      "rational values cannot be guard operands" >::: (
        let externals = {|
external let half : Num (1/2) = "0.5"
external let limit : Num 1 = "1."
|} in
        let reject body () = assert_rejects "a rational guard operand" Type_mismatch
            (externals ^ "let bad = " ^ body) in
        ["if" >:: reject "if half <= limit && limit <= limit then True else False";
         "when" >:: reject "match True with True when half <= limit -> True | _ -> False"]);
      "recursive affine guard 2 y = i keeps integer index connected across substitution" >:: (fun () ->
        let source_with arm = {|
datatype Nat
datacons Z : Nat
datacons S : Nat ⟶ Nat

external let observe : ∀i. Integer i → Bool = "fun v -> print_endline (string_of_int v); v = 0"
external let seed : ∀i,y[2 y=i ∧ 0≤i ∧ y≤2]. Integer i → ∃l[0≤l ∧ 2 l+2 y≤5 ∧ min(l,5 + -2 y + -2 l)≤0]. Integer l = "fun x -> if x = 3 then 1 else 0"
external let hit : ∀n. Integer n → Integer 0 = "fun v -> print_endline (string_of_int v); 0"
let rec run : ∀i,y,x[2 y=i ∧ 0≤i ∧ y≤2 ∧ 0≤x ∧ x≤1]. Integer i → Nat →
  ∃l[0≤l ∧ 2 l+2 y≤5 ∧ min(l,5 + -2 y + -2 l)≤0 ∧ l≤x+3]. Integer l =
  fun flag -> efunction
  | Z -> let seed_value = seed flag in seed_value
  | S d -> let prior = run flag d in
           (match prior with r when 1 <= r && r <= flag -> |} ^ arm ^ {| | _ -> 0)
test (let p = run 3 (S (S Z)) in observe p)
|} in
        let _, annot = infer_source (source_with "hit r") in
        check_and_run ~expect_output:"1\n0\n" annot;
        assert_rejects "odd input reaches guarded assert false"
          Unavailable_key (source_with "assert false"));
      "export_defs refuses fractional witnesses for integer variables" >:: (fun () ->
        let k = Defs.VNam (Defs.Int_sort, "k") and n = Defs.VNam (Defs.Int_sort, "n")
        and y = Defs.VNam (Defs.Num_sort, "y") in
        let resolve v = Terms.WScope v in
        let half_n = NumDefs.Lin (1, 2, n) and twice_n = NumDefs.Lin (2, 1, n) in
        assert_equal None
          (Infer.export_defs ~resolve ~skip:(fun _ -> false) ~name:Fun.id
             [k, NumLinear.Opening_eq half_n]);
        assert_equal None
          (Infer.export_defs ~resolve ~skip:(fun _ -> false) ~name:Fun.id
             [k, NumLinear.Opening_abs half_n]);
        assert_bool "rational witness accepts half_n"
          (Option.is_some
             (Infer.export_defs ~resolve ~skip:(fun _ -> false) ~name:Fun.id
                [y, NumLinear.Opening_eq half_n]));
        assert_bool "integer witness accepts twice_n"
          (Option.is_some
             (Infer.export_defs ~resolve ~skip:(fun _ -> false) ~name:Fun.id
                [k, NumLinear.Opening_eq twice_n])));
      "a failing caller's error points at the call and notes the guard" >:: (fun () ->
        let positive = "external let positive : ∀i[1≤i]. Integer i → Integer i = \"fun x -> x\"" in
        let negative = "external let negative : ∀i[i≤0]. Integer i → Integer i = \"fun x -> x\"" in
        let exact = "external let exact : ∀i[Integer i = Integer 1]. Integer i → Integer i = \"fun x -> x\"" in
        let reject binding call =
          match infer_source (binding ^ "\n\nlet bad = " ^ call) with
          | _ -> assert_failure ("the invalid call was accepted: " ^ call)
          | exception (Terms.NoAnswer _ as exn) ->
            let shown = Terms.pr_to_str Terms.pr_exception exn in
            assert_bool shown (contains shown "No answer in num: numerical abduction failed");
            shown in
        let file = !Defs.current_file_name in
        Defs.current_file_name := "<inline source>";
        Fun.protect ~finally:(fun () -> Defs.current_file_name := file) (fun () ->
            List.iter (fun (binding, call, span, guard) ->
                let shown = reject binding call in
                let prefix = "File \"<inline source>\", " ^ span ^ ":" in
                assert_bool shown (String.starts_with ~prefix shown);
                assert_bool shown (contains shown (guard ^ ":\nNote: Callee guard originates here.")))
              [positive, "positive 0", "line 3, characters 10-20", "line 1, characters 29-34";
               positive, "(let ignored = 1 in positive) 0",
               "line 3, characters 10-41", "line 1, characters 29-34";
               exact, "exact 0", "line 3, characters 10-17", "line 1, characters 26-47";
               positive, "(positive 1, positive 0)", "line 3, characters 23-33",
               "line 1, characters 29-34"];
            let shown = reject (positive ^ "\n" ^ negative)
                "function x -> (positive x, negative x)" in
            assert_bool shown (String.starts_with
                ~prefix:"File \"<inline source>\", lines 1-4, characters 29-48:" shown);
            List.iter (fun span ->
                assert_bool shown (contains shown (span ^ ":\nNote: A guard is required at this call.")))
              ["line 4, characters 25-35"; "line 4, characters 37-47"];
            let shown = reject positive "(positive 1, (assert num 1 <= 0; 0))" in
            assert_bool shown (String.starts_with
                ~prefix:"File \"<inline source>\", line 3, characters 24-44:" shown)));
      "#478: error locations stay on one line when the file path is long" >:: (fun () ->
        let long_path = "/tmp/" ^ String.make 85 'a' ^ "/long_location_test.gadt" in
        assert_bool "path exceeds 80 characters" (String.length long_path > 80);
        let pos line bol col =
          {Lexing.pos_fname = long_path; pos_lnum = line; pos_bol = bol; pos_cnum = bol + col} in
        let single_loc = Defs.make_loc (pos 1 0 10) (pos 1 0 20) in
        let multi_loc = Defs.make_loc (pos 1 0 5) (pos 4 30 12) in
        let expected_single = Printf.sprintf "File \"%s\", line 1, characters 10-20:" long_path in
        let expected_multi = Printf.sprintf "File \"%s\", lines 1-4, characters 5-12:" long_path in
        let old_file = !Defs.current_file_name in
        Defs.current_file_name := long_path;
        Fun.protect ~finally:(fun () -> Defs.current_file_name := old_file) (fun () ->
            assert_equal ~printer:Fun.id expected_single
              (Format.asprintf "%a" Defs.pr_loc_long single_loc);
            assert_equal ~printer:Fun.id expected_multi
              (Format.asprintf "%a" Defs.pr_loc_long multi_loc);
            assert_bool "single-line location stays unbroken inside a box"
              (contains (Format.asprintf "@[<2>error at@ %a@]" Defs.pr_loc_long single_loc)
                 expected_single);
            assert_bool "multi-line location stays unbroken inside a box"
              (contains (Format.asprintf "@[<2>error at@ %a@]" Defs.pr_loc_long multi_loc)
                 expected_multi);
            let buf = Buffer.create 16 in
            let ppf = Format.formatter_of_buffer buf in
            Format.pp_set_margin ppf 4;
            Defs.pr_loc_long ppf Defs.dummy_loc;
            Format.pp_print_flush ppf ();
            assert_equal ~printer:Fun.id "{no loc}" (Buffer.contents buf));
        (* End-to-end CLI check with a temporary file whose path exceeds 80 characters. *)
        with_export_dir ~prefix:("invargent_long_path_" ^ String.make 70 'x' ^ "_") (fun dir ->
            let src_file = Filename.concat dir "source.gadt" in
            assert_bool ("temp path exceeds 80 characters: " ^ src_file) (String.length src_file > 80);
            write_text_file src_file "let f = fun x -> f ?x\n";
            let status, out = run_invargent_cli [src_file] in
            assert_equal ~printer:pr_process_status (Unix.WEXITED 2) status;
            let expected_line = Printf.sprintf "File \"%s\", line 1, characters 19-21:" src_file in
            assert_bool out (contains out (expected_line ^ "\nNamed holes (?x) are not supported yet"));
            write_text_file src_file
              "external let positive : ∀i[1≤i]. Integer i → Integer i = \"fun x -> x\"\n\
               external let negative : ∀i[i≤0]. Integer i → Integer i = \"fun x -> x\"\n\
               let bad = function x ->\n  (positive x, negative x)\n";
            let status, out = run_invargent_cli [src_file] in
            assert_equal ~printer:pr_process_status (Unix.WEXITED 2) status;
            let expected_multi_line = Printf.sprintf "File \"%s\", lines 1-4, characters 29-26:" src_file in
            let expected_note_line = Printf.sprintf "File \"%s\", line 4, characters 3-13:" src_file in
            assert_bool out (contains out (expected_multi_line ^ "\nNo answer in num:"));
            assert_bool out (contains out (expected_note_line ^ "\nNote: A guard is required at this call."))));
      "a missing solver predicate names the binding being inferred" >:: (fun () ->
        Terms.reset_state ();
        Infer.reset_state ();
        let remaining = ref 1 in
        let solver ?written ?rigid_params ~uses_pos_assertions ~new_ex_types ~preserve cn =
          let q, residual, predicates =
            selected_solve [] ?written ?rigid_params ~uses_pos_assertions ~new_ex_types ~preserve cn in
          (* Omit the answer for the second binding to exercise the lookup. *)
          if !remaining = 0 then q, residual, []
          else (decr remaining; q, residual, predicates) in
        let program = InvarGenT.parse (Lexing.from_string "let ready = 1\nlet broken = 2") in
        let file = !Defs.current_file_name and recording = Printexc.backtrace_status () in
        Defs.current_file_name := "<inline source>";
        Printexc.record_backtrace true;
        Fun.protect ~finally:(fun () ->
            Defs.current_file_name := file;
            Printexc.record_backtrace recording) (fun () ->
            match infer_program ~solver program with
            | _ -> assert_failure "an incomplete solver answer is accepted"
            | exception exn ->
              let shown = Terms.pr_to_str Terms.pr_exception exn in
              let prefix = "File \"<inline source>\", line 2, characters 0-14:\n\
                            Internal error while inferring broken (unexpected Not_found)\n" in
              assert_bool shown (String.starts_with ~prefix shown);
              if Printexc.raw_backtrace_length (Printexc.get_callstack 1) > 0 then
                assert_bool shown (String.length (String.trim shown) > String.length prefix)));
      "lookup audit: Infer.refined_pattern skips undefined constructor in discarded continuation" >:: (fun () ->
        assert_rejects "undefined constructor in discarded continuation" Reachable_assert
          "let f = function x ->\n  let _ = assert false in\n  ((function Unknown -> 0) x) + 1");
      "lookup audit: Infer.freshen_cns_scheme keeps package parameters in allvs" >:: (fun () ->
        let gamma, annot = infer_source
            "let f = function x ->\n  let _ = runtime_failure \"boom\" in\n  \
             (efunction | True -> 0 | False -> 1) x\nlet g = let y = 1 in y" in
        Checker.check_program annot;
        let rendered = Terms.pr_to_str (OCaml.pr_ml ~funtys:false ~lettys:false) annot in
        assert_bool "rendered OCaml is empty" (String.length (String.trim rendered) > 0);
        assert_equal ~printer:(fun s -> s) "Integer 1"
          (Terms.pr_to_str Terms.pr_typscheme (List.assoc "g" gamma)));
      "lookup audit: Infer.annotate_expr handles missing local letrec predicate" >:: (fun () ->
        (* The dead [let rec g = runtime_failure "boom"] that reached the
           missing predicate binds no value and is refused first (#261). *)
        assert_rejects "a failure is not a value"
          (Source "right-hand side of let rec g is not a value")
          "datatype Tag : num\ndatacons A : Tag (0)\ndatacons B : Tag (1)\n\
           let f = match A with\n  | B -> let rec g = runtime_failure \"boom\" in assert false\n  | A -> 0");
      "lookup audit: Infer.normalize skips dead-branch v_exty lookup under -allow_dead_code" >:: (fun () ->
        with_nodeadcode false (fun () ->
            let gamma, annot = infer_source
                "datatype Tag : type\ndatacons A : Tag Bool\ndatacons B : Tag String\n\
                 let f = match A with\n  | B -> let _ = (efunction | True -> 0 | False -> 1) True in 0\n  | A -> 0" in
            Checker.check_program annot;
            assert_equal ~printer:(fun s -> s) "Integer 0"
              (Terms.pr_to_str Terms.pr_typscheme (List.assoc "f" gamma));
            ignore (compile_exported_ml ~run_suffix:"let () = assert (f = 0)" annot);
            (* A reachable-arm body mismatch still enters [simplify_brs] with
               [dead = true] and [entry_clash = None]; step 3 must skip [v_exty]. *)
            assert_rejects "reachable body mismatch with efunction under -allow_dead_code"
              Type_abduction
              "datatype Tag : type\ndatacons A : Tag Bool\ndatacons B : Tag String\n\
               datatype Pair\ndatacons Both : all a. Tag a * Tag a --> Pair\n\
               external let as_string : Tag String -> Bool = \"fun _ -> true\"\n\
               let f = match Both (A, A) with\n\
               | Both (A, x) -> let _ = (efunction | True -> 0 | False -> 1) True in as_string x\n\
               | _ -> False"));
      "lookup audit: Infer.normalize keeps dead-branch packages out of live let bindings" >:: (fun () ->
        with_nodeadcode false (fun () ->
            (* Disable [name_consumed_matches] so a retry cannot hide [v_exty] poisoning
               on the first normalization pass. *)
            Strategy.without ["name_consumed_matches"] (fun () ->
                let gamma, annot = infer_source
                    "datatype Tag : type\ndatacons A : Tag Bool\ndatacons B : Tag String\n\
                     datatype Pair\ndatacons Both : all a. Tag a * Tag a --> Pair\n\
                     let packaged = efunction | True -> 0 | False -> 1\n\
                     let f = let y = match Both (A, A) with\n  | _ -> True\n  | Both (A, B) -> packaged True in y" in
                Checker.check_program annot;
                assert_equal ~printer:(fun s -> s) "Bool"
                  (Terms.pr_to_str Terms.pr_typscheme (List.assoc "f" gamma));
                List.iter (fun (drop_assert_false, funtys, lettys) ->
                    let rendered =
                      compile_exported_ml ~drop_assert_false ~funtys ~lettys
                        ~run_suffix:"let () = assert f" annot in
                    assert_bool ("incompatible pattern Both (A, B) should be dropped:\n" ^ rendered)
                      (not (contains rendered "Both (A, B)")))
                  [true, false, false; false, false, false; false, true, true])));
      "premise-only numeric dead code is rejected under nodeadcode" >:: (fun () ->
        let header =
          "datatype Positive : int\n\
           datacons Pos : ∀n [0 ≤ n]. Integer n ⟶ Positive n\n\
           datatype Choice : int\n\
           datacons Low : ∀n [n ≤ 0]. Integer n ⟶ Choice n\n\
           datacons High : ∀n, m [0 ≤ m]. Integer n * Integer m ⟶ Choice n\n" in
        let dead_prog = header ^
          "let f = function\n\
           | Low _, y -> let _ = Pos y in 0\n\
           | High (x, _), _ -> let _ = Pos (x + -1) in 0" in
        let live_prog = header ^
          "let f = function\n\
           | Low _, y -> let _ = Pos y in 0\n\
           | High (x, _), _ -> let _ = Pos x in 0\n\
           let main = f (Low 0, 1) + f (High (0, 2), 3)" in
        let avoid_prog =
          "datatype Positive : int\n\
           datacons Pos : ∀n [0 ≤ n]. Integer n ⟶ Positive n\n\
           datatype Choice : int * int\n\
           datacons Low : ∀n, m [n ≤ 0]. Integer m ⟶ Choice (n, m)\n\
           datacons High : ∀n, m [m ≤ n]. Integer n ⟶ Choice (n, m)\n\
           let f = function\n\
           | Low _, y -> let _ = Pos y in 0\n\
           | High x, _ -> let _ = Pos (x + -1) in 0\n\
           let main = f (Low 1, 0) + f (High 2, 1)" in
        with_nodeadcode true (fun () ->
            Defs.deadcode_flag := false;
            assert_rejects "1<=n kills Low arm even when n is premise-only"
              Num_deadcode dead_prog;
            assert_bool "deadcode_flag is set on premise-only dead-code rejection"
              !Defs.deadcode_flag;
            assert_bool "premise-only dead code does not trip num timeout"
              (not !Defs.num_abd_timeout_flag);
            assert_bool "premise-only dead code does not trip num candidates"
              (not !Defs.num_abd_candidates_flag);
            assert_bool "premise-only dead code does not trip num fail"
              (not !Defs.num_abd_fail_flag);
            let overlap_dead_prog =
              "datatype Positive : int\n\
               datacons Pos : ∀n [0 ≤ n]. Integer n ⟶ Positive n\n\
               datatype Choice : int\n\
               datacons Low : ∀n [n ≤ 0]. Integer n ⟶ Choice n\n\
               datacons High : ∀n [n ≤ 10]. Integer n ⟶ Choice n\n\
               let f = function\n\
               | Low x -> let _ = Pos (0 - x) in 0\n\
               | High x -> let _ = Pos (x + -1) in 0" in
            assert_rejects "subsumed-premise dead code rejects cleanly under nodeadcode"
              Num_deadcode overlap_dead_prog;
            assert_bool "subsumed-premise dead code does not trip num timeout"
              (not !Defs.num_abd_timeout_flag);
            assert_bool "subsumed-premise dead code does not trip num fail"
              (not !Defs.num_abd_fail_flag);
            let live_disjunctive_prog =
              "datatype Positive : int\n\
               datacons Pos : ∀n [0 ≤ n]. Integer n ⟶ Positive n\n\
               datatype Choice : int * int\n\
               datacons Low : ∀n, m [n ≤ 0 ∧ n = m]. Integer n ⟶ Choice (n, m)\n\
               datacons High : ∀n, m [0 ≤ n ∧ n = m]. Integer n ⟶ Choice (n, m)\n\
               let f = function\n\
               | Low x -> let _ = Pos (0 - x) in 0\n\
               | High x -> let _ = Pos (x + -1) in 0" in
            let overlap_eq_dead_prog =
              replace_all live_disjunctive_prog
                ~sub:"datacons High : ∀n, m [0 ≤ n ∧ n = m]. Integer n ⟶ Choice (n, m)"
                ~by:"datacons High : ∀n, m [n ≤ 10 ∧ n = m]. Integer n ⟶ Choice (n, m)" in
            (* The first 1 ≤ n kills Low. The budget covers that attempt,
               but not rotating the arithmetic aliases after it (#320). *)
            let saved = !SearchConfig.num_abd_candidates_count in
            Fun.protect ~finally:(fun () -> SearchConfig.num_abd_candidates_count := saved)
              (fun () ->
                 SearchConfig.num_abd_candidates_count := 32;
                 assert_num_reject Num_deadcode
                   "shared equation cannot rescue a subsumed dead arm"
                   overlap_eq_dead_prog);
            (* Low (n <= 0 /\ n = m) does not imply High (0 <= n /\ n = m):
               min(n+1, 1-n) <= 0 keeps both arms live, so a step timeout on
               the shared parameter equation n = m must stay reported. *)
            assert_rejects "strict search timeout stays Num_budget when live-arm answer is not ruled out"
              Num_budget live_disjunctive_prog;
            assert_bool "strict timeout stays set when live-arm answer is not ruled out"
              !Defs.num_abd_timeout_flag;
            let gamma, annot = infer_source live_prog in
            Checker.check_program annot;
            assert_bool "neighbouring live program infers f and calls both arms"
              (List.mem_assoc "f" gamma && List.mem_assoc "main" gamma);
            let avoid_gamma, avoid_annot = infer_source avoid_prog in
            Checker.check_program avoid_annot;
            assert_bool "avoidable dead branch keeps Low callable"
              (List.mem_assoc "f" avoid_gamma && List.mem_assoc "main" avoid_gamma);
            Defs.nodeadcode := false;
            let dead_gamma, dead_annot = infer_source dead_prog in
            Checker.check_program dead_annot;
            assert_bool "dead_prog is accepted under -allow_dead_code"
              (List.mem_assoc "f" dead_gamma)));
      "#259: extremum candidates trigger conclusion-consistency validation" >:: (fun () ->
        let opti_header =
          "datatype Branch : int\n\
           datacons A0 : ∀m. Branch m\n\
           datacons B : ∀m [m ≤ 0]. Branch m\n\
           datacons A : ∀m, j1, j2 [0 ≤ j1 ∧ 0 ≤ j2]. Integer j1 * Integer j2 ⟶ Branch m\n\
           external let tie : ∀m. Branch m → Integer m → Branch m = \"fun b _ -> b\"\n\
           external let need_max1 : ∀n, m [1 ≤ max(n, m)]. Integer n → Integer m → Bool = \"fun _ _ -> true\"\n\
           external let need_pos : ∀n [1 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n" in
        let opti_bad = opti_header ^
          "external let need_opti : ∀n, k [0 = max(n, k)]. Integer n → Integer k → Bool = \"fun _ _ -> true\"\n\
           let f = fun br m n k ->\n\
             match tie br m with\n\
             | A0 -> need_max1 n m\n\
             | B -> need_pos n\n\
             | A (_, _) -> need_opti n k" in
        let opti_ok = opti_header ^
          "external let need_opti : ∀n, k [0 = max(n + -1, k)]. Integer n → Integer k → Bool = \"fun _ _ -> true\"\n\
           let f = fun br m n k ->\n\
             match tie br m with\n\
             | A0 -> need_max1 n m\n\
             | B -> need_pos n\n\
             | A (_, _) -> need_opti n k\n\
           let main =\n\
             let _ = f A0 0 1 0 in\n\
             let _ = f B 0 1 0 in\n\
             f (A (0, 0)) 0 1 0" in
        let subopti_header =
          "datatype Branch : int\n\
           datacons A0 : ∀i. Branch i\n\
           datacons B : ∀i [1 ≤ i]. Branch i\n\
           datacons A : ∀i, m1, m2, m3 [0 ≤ m1 ∧ 0 ≤ m2 ∧ 0 ≤ m3]. Integer m1 * Integer m2 * Integer m3 ⟶ Branch i\n\
           external let tie : ∀i. Branch i → Integer i → Branch i = \"fun b _ -> b\"\n\
           external let need_ik : ∀i, k [min(i, k) ≤ 0 ∧ 0 ≤ k]. Integer i → Integer k → Bool = \"fun _ _ -> true\"\n\
           external let need_k0 : ∀k [k = 0]. Integer k → Bool = \"fun _ -> true\"\n" in
        let subopti_bad = subopti_header ^
          "external let need_sub : ∀i, k [min(1 + -k, i) ≤ 0]. Integer i → Integer k → Bool = \"fun _ _ -> true\"\n\
           let f = fun br i k ->\n\
             match tie br i with\n\
             | A0 -> need_ik i k\n\
             | B -> need_k0 k\n\
             | A (_, _, _) -> need_sub i k" in
        let subopti_ok = subopti_header ^
          "external let need_sub : ∀i, k [min(-k, i) ≤ 0]. Integer i → Integer k → Bool = \"fun _ _ -> true\"\n\
           let f = fun br i k ->\n\
             match tie br i with\n\
             | A0 -> need_ik i k\n\
             | B -> need_k0 k\n\
             | A (_, _, _) -> need_sub i k\n\
           let main =\n\
             let _ = f A0 1 0 in\n\
             let _ = f B 1 0 in\n\
             f (A (0, 0, 0)) 1 0" in
        with_nodeadcode true (fun () ->
            assert_num_reject Num_abduction
              "Opti_w contradicting B's conclusion is refused during abduction"
              opti_bad;
            assert_num_reject Num_deadcode
              "Subopti_w contradicting B's conclusion is refused during abduction"
              subopti_bad;
            check_neighbour_main "Opti_w neighbour" opti_ok;
            check_neighbour_main "Subopti_w neighbour" subopti_ok;
            Defs.nodeadcode := false;
            let dead_gamma, dead_annot = infer_source opti_bad in
            Checker.check_program dead_annot;
            assert_bool "opti_bad is accepted under -allow_dead_code when B is unreachable"
              (List.mem_assoc "f" dead_gamma);
            let sub_dead_gamma, sub_dead_annot = infer_source subopti_bad in
            Checker.check_program sub_dead_annot;
            assert_bool "subopti_bad is accepted under -allow_dead_code when B is unreachable"
              (List.mem_assoc "f" sub_dead_gamma);
            let opti_live_bad =
              replace_all opti_bad ~sub:"datacons B : ∀m [m ≤ 0]. Branch m"
                ~by:"datacons B : ∀m [0 ≤ m]. Branch m" in
            assert_num_reject Num_abduction
              "Opti_w against a live B arm is still refused under -allow_dead_code"
              opti_live_bad));
      "#331: opti_tied eqs alias triggers conclusion validation" >:: (fun () ->
        let opti_tied = input_file (example_path "opti_tied" ^ ".gadt") in
        let lin_tied =
          opti_tied
          |> replace_all
               ~sub:"external let need_opti : ∀n, k [0 = max(n, k)]. Integer n → Integer k → Bool = \"fun _ _ -> true\""
               ~by:"external let need_le0 : ∀n [n ≤ 0]. Integer n → Bool = \"fun _ -> true\""
          |> replace_all ~sub:"| A (_, _) -> need_opti n2 k"
               ~by:"| A (_, _) -> need_le0 n2" in
        let opti_tied_ok =
          replace_all opti_tied ~sub:"[0 = max(n, k)]" ~by:"[0 = max(n + -1, k)]" ^
          "\nlet main =\n\
           \  let _ = f A00 0 1 1 0 in\n\
           \  let _ = f A0 0 1 1 0 in\n\
           \  let _ = f B 0 1 1 0 in\n\
           \  f (A (0, 0)) 0 1 1 0\n" in
        with_nodeadcode true (fun () ->
            assert_num_reject ~abd_fail:true ~flag_label:"opti_tied" Num_budget
              "opti_tied: candidate alias in eqs refuses during abduction" opti_tied;
            assert_num_reject ~abd_fail:true ~flag_label:"lin_tied" Num_budget
              "lin_tied: linear candidate alias in eqs refuses during abduction" lin_tied;
            check_neighbour_main "opti_tied neighbour" opti_tied_ok));
      "#331: opti_bad2 pattern-bound d_eqs triggers Opti_w validation" >:: (fun () ->
        let opti_bad2 = input_file (example_path "opti_bad2" ^ ".gadt") in
        let opti_bad2_ok =
          replace_all opti_bad2 ~sub:"[0 = max(n, k)]" ~by:"[0 = max(n + -1, k)]" ^
          "\nlet main =\n\
           \  let _ = f A0 0 1 0 in\n\
           \  let _ = f (B 1) 0 1 0 in\n\
           \  f (A (0, 0)) 0 1 0\n" in
        with_nodeadcode true (fun () ->
            assert_num_reject ~abd_fail:false ~flag_label:"opti_bad2" Num_abduction
              "opti_bad2: pattern-bound index in d_eqs refuses during abduction" opti_bad2;
            check_neighbour_main "opti_bad2 neighbour" opti_bad2_ok));
      "#331, #383: subopti_bad2 requires an unreachable B arm" >:: (fun () ->
        let subopti_bad2 = input_file (example_path "subopti_bad2" ^ ".gadt") in
        let subopti_bad2_ok =
          replace_all subopti_bad2 ~sub:"[min(1 + -k, i) ≤ 0]" ~by:"[min(-k, i) ≤ 0]" ^
          "\nlet main =\n\
           \  let _ = f A0 1 0 in\n\
           \  let _ = f (B 0) 1 0 in\n\
           \  f (A (0, 0, 0)) 1 0\n" in
        with_nodeadcode true (fun () ->
            assert_num_reject Num_deadcode
              "subopti_bad2: the extremum leaves no live B arm" subopti_bad2;
            check_neighbour_main "subopti_bad2 neighbour" subopti_bad2_ok);
        with_nodeadcode false (fun () ->
            let gamma, annot = infer_source subopti_bad2 in
            Checker.check_program annot;
            assert_bool "subopti_bad2 infers f when B may be dead" (List.mem_assoc "f" gamma)));
      "lookup audit: Quantifier.matchup_vars registers negative-only predicate variable" >:: (fun () ->
        assert_rejects "top-level assert false" Reachable_assert "let f = assert false";
        (* A dead [let rec g = assert false] was accepted under
           -allow_dead_code and erased on export. It binds no value (#261). *)
        with_nodeadcode false (fun () ->
            assert_rejects "assert false is not a value"
              (Source "right-hand side of let rec g is not a value")
              "datatype Tag : num\ndatacons A : Tag (0)\ndatacons B : Tag (1)\n\
               let f = match A with\n  | B -> let rec g = assert false in 0\n  | A -> 0"));
      "lookup audit: Search.Make.prepare registers chiK_anchor from negative branch" >:: (fun () ->
        assert_rejects "efunction paired with assert false" Reachable_assert
          "let f = (efunction | x -> 0, assert false)");
      "lookup audit: Search.Make.prepare keeps predicates without a negative branch" >:: (fun () ->
        let gamma, annot = infer_source
            "let f = efunction | x -> runtime_failure \"boom\"\nlet g = let y = 1 in y" in
        Checker.check_program annot;
        let rendered = Terms.pr_to_str (OCaml.pr_ml ~funtys:false ~lettys:false) annot in
        assert_bool "rendered OCaml is empty" (String.length (String.trim rendered) > 0);
        assert_equal ~printer:(fun s -> s) "Integer 1"
          (Terms.pr_to_str Terms.pr_typscheme (List.assoc "g" gamma));
        (* A failure at the toplevel has an unconstrained type, which is
           not generalized, and a failure is no value for [let rec] (#261). *)
        assert_rejects "the type of a failure is not generalized"
          (Source "definition of f is not a value") "let f = runtime_failure \"boom\"";
        assert_rejects "a failure is not a value"
          (Source "right-hand side of let rec g is not a value")
          "let f = function x -> let rec g = runtime_failure \"boom\" in 0");
      "#261: a generalized call would let an array be read at a wrong index" >:: (fun () ->
        (* [r] is a call. Generalized over [n], the array is written at
           [n = 7] and read at [n = 3], and [bad] reads index 7 of an array of
           size 4. OCaml erases the index, so the export compiled and ran
           into "index out of bounds". *)
        let arrays = {|
datatype Array : type * int
external let array_make : ∀n, a [0≤n]. Integer n → a → Array (a, n) = "fun a b -> Array.make a b"
external let array_get : ∀n, k, a [0≤k ∧ k+1≤n]. Array (a, n) → Integer k → a = "fun a b -> Array.get a b"
external let array_set : ∀n, k, a [0≤k ∧ k+1≤n]. Array (a, n) → Integer k → a → () = "fun a b c -> Array.set a b c"
external let idint : ∀n. Integer n → Integer n = "fun x -> x"
|} in
        assert_rejects "a toplevel call is not generalized"
          (Source "definition of r is not a value") (arrays ^ {|
let r = array_make 1 idint
let bad = function arr ->
  array_set r 0 (fun k -> 7);
  array_get arr ((array_get r 0) 3)
|});
        assert_rejects "let rec does not bind a call"
          (Source "right-hand side of let rec r is not a value") (arrays ^ {|
let bad = function arr ->
  let rec r = array_make 1 idint in
  array_set r 0 (fun k -> 7);
  array_get arr ((array_get r 0) 3)
|});
        (* The same with a type variable, which only ocamlc used to catch. *)
        assert_rejects "a toplevel call is not generalized over a type"
          (Source "definition of r is not a value")
          (arrays ^ "let r = array_make 1 (fun x -> x)\n"));
      "#261: let rec binds a value" >:: (fun () ->
        List.iter (fun (name, source) ->
            assert_rejects source
              (Source ("right-hand side of let rec " ^ name ^ " is not a value")) source)
          ["g", "let rec g = g";
           "g", "let f = function x -> let rec g = g in 0";
           "g", "let id = function x -> x\nlet f = function x -> let rec g = id g in 0";
           "g", "let f = function b ->\n\
                 \  let rec g = (function True -> runtime_failure \"boom\" | False -> fun x -> x) b in\n\
                 \  (g 0, g True)";
           (* A constructor argument has to be a value too. *)
           "ones", "datatype L\ndatacons C : Integer 1 * L ⟶ L\n\
                    let id = function x -> x\nlet rec ones = C (1, id ones)"];
        (* A constructor applied to the bound name, an alias, and a function
           under a local definition are values. *)
        assert_scheme ~check:true "L" "ones"
          "datatype L\ndatacons C : Integer 1 * L ⟶ L\nlet rec ones = C (1, ones)";
        assert_scheme ~check:true "∀a. a → a" "same"
          "let id = function x -> x\nlet rec same = id";
        assert_scheme ~check:true "∀a. a → a" "f"
          "let rec f = let rec g = function x -> x in function y -> g y";
        (* A local binding that takes the name hides the recursive one. *)
        assert_scheme ~check:true "Bool" "flag"
          "let rec flag : Bool = let flag = True in flag");
      "#261: a toplevel let generalizes a value" >:: (fun () ->
        assert_scheme ~check:true "∀a, b. ((a → a), (b → b))" "pair"
          "let pair = ((function x -> x), (function y -> y))";
        (* A match of values is a value. *)
        assert_scheme ~check:true "∀a. a → a" "pick"
          "let pick = match True with True -> (function x -> x) | False -> (function y -> y)";
        (* A call whose type has no variable needs no generalization. *)
        assert_scheme ~check:true "Integer 3" "three"
          "let id = function x -> x\nlet three = id 3";
        (* A numeric [if] of values is a value: the parser's guard for its
           else arm adds one to an operand. *)
        with_nodeadcode false (fun () ->
            assert_scheme "∀a. a → a" "pick"
              "let pick = if 1 <= 2 then (function x -> x) else (function y -> y)"));
      "#261: the checker refuses a non-value on its own" >:: (fun () ->
        (* The checker does not rely on inference having refused these. *)
        let open Terms in
        let loc = Defs.dummy_loc in
        let a = Defs.VNam (Defs.Type_sort, "a") in
        let refused part annot =
          match Checker.check_program annot with
          | () -> assert_failure ("the checker accepted: " ^ part)
          | exception Checker.Rejected { refuted = true; msg; _ } ->
            assert_bool msg (contains msg part)
          | exception Checker.Rejected { msg; _ } -> assert_failure msg in
        refused "right-hand side of let rec g is not a value"
          [ILetRecVal (None, "g", Var ("g", loc), ([a], [], TVar a), [],
                       no_choices, Inferred, loc)];
        let any = "any", ([a], [], Fun (TCons (booltype, []), TVar a)) in
        let call = App (Var ("any", loc), Cons (CNam "True", [], loc), loc) in
        let prim = IPrimVal (None, fst any, snd any, Aux.Right "fun _ -> assert false", loc) in
        refused "definition of v is not a value"
          [prim;
           ILetVal (None, PVar ("v", loc), call,
                    ([a], [], TVar a), ["v", ([a], [], TVar a)],
                    no_choices, Inferred, loc)];
        (* A pattern over a call: each name is published at a type without
           variables, but as an instance of a scheme that has one, so the two
           names could take different instances of one value. *)
        let bool = TCons (booltype, []) and unit = TCons (tuple, []) in
        refused "is not a value"
          [prim;
           ILetVal (None, PCons (tuple, [PVar ("x", loc); PVar ("y", loc)], loc),
                    Cons (tuple, [call; call], loc),
                    ([a], [], TCons (tuple, [TVar a; TVar a])),
                    ["x", ([], [], bool); "y", ([], [], unit)],
                    no_choices, Inferred, loc)]);
      "#188: a self-referential dead local let rec is not a value (#261)" >:: (fun () ->
        (* Once accepted in a dead arm and erased on export. *)
        List.iter (fun rhs ->
            assert_rejects rhs (Source "right-hand side of let rec g is not a value")
              (Printf.sprintf
                 "datatype Tag : num\ndatacons A : Tag (0)\ndatacons B : Tag (1)\n\
                  let f = match A with\n  | B -> let rec g = %s in assert false\n  | A -> 0"
                 rhs))
          ["let _ = g in runtime_failure \"boom\""; "g"; "g + 1"]);
      "#248: a local let rec's own ∀ shadows the enclosing scheme's name" >:: (fun () ->
        (* Were the inner [n] the outer one, [g 7] would force [n = 7]. *)
        assert_scheme ~check:true "∀n. Integer n → Integer n" "f" {|
let f : ∀n. Integer n → Integer n = fun x ->
  let rec g : ∀n. Integer n → Integer n = fun y -> y in
  let z = g 7 in
  x
|});
      "#248: a name a local scheme does not quantify is the enclosing scheme's" >:: (fun () ->
        (* [g 7] instantiates the outer [n], and abduction adds [n = 7] to the
           written precondition of [f]. *)
        assert_scheme ~check:true "Integer 7 → Integer 7" "f" {|
let f : ∀n[_]. Integer n → Integer n = fun x ->
  let rec g : Integer n → Integer n = fun y -> y in
  let z = g 7 in
  x
|});
      "#248: a local scheme name with no enclosing binder is a source error" >:: (fun () ->
        let unbound = Source "uses n, which neither its own ∀ nor an enclosing written scheme binds" in
        assert_rejects "an unannotated enclosing definition" unbound {|
let f = fun x ->
  let rec g : Integer n → Integer n = fun y -> y in
  g x
|};
        (* A pattern binding's written variables are bound nowhere around
           its body. *)
        assert_rejects "a pattern binding's written name" unbound {|
let (a, b) : ∀n. (Integer n, Integer n) =
  let rec g : Integer n → Integer n = fun y -> y in
  (g 3, g 3)
|};
        (* A sibling's ∀ does not reach a later local definition. *)
        assert_rejects "a sibling's quantified name" unbound {|
let f : ∀k. Integer k → Integer k = fun x ->
  let rec h : ∀n. Integer n → Integer n = fun y -> y in
  let rec g : Integer n → Integer n = fun y -> y in
  h x
|});
      "#248: inference rejects a wrong local scheme" >:: (fun () ->
        assert_rejects "a result off by one" Num_abduction {|
let f : ∀n. Integer n → Integer n = fun x ->
  let rec g : ∀k. Integer k → Integer (k + 1) = fun y -> y in
  x
|};
        assert_rejects "a result of the wrong type" Type_mismatch {|
let f : ∀n. Integer n → Integer n = fun x ->
  let rec g : ∀k. Integer k → Bool = fun y -> y in
  x
|});
      "#248: an unannotated local let rec infers what it did before local schemes" >:: (fun () ->
        (* The compiler at 5a337f8, before written local schemes, infers the
           same interface for both definitions. *)
        let source = {|
datatype Array : type * int
external let array_length : ∀n, a [0≤n]. Array (a, n) → Integer n = "fun a -> Array.length a"
external let array_get :
  ∀n, k, a [0≤k ∧ k+1≤n]. Array (a, n) → Integer k → a = "fun a b -> Array.get a b"
external let consume : ∀a. a → () = "ignore"

let walk : ∀n, a[0 ≤ n]. Array (a, n) → () = fun arr ->
  let len = array_length arr in
  let rec loop i =
    if i + 1 <= len then (consume (array_get arr i); loop (i + 1)) else () in
  loop 0

let walk2 arr =
  let len = array_length arr in
  let rec loop i =
    if i + 1 <= len then (consume (array_get arr i); loop (i + 1)) else () in
  loop 0
|} in
        assert_scheme ~check:true "∀n, a[0 ≤ n]. Array (a, n) → ()" "walk" source;
        assert_scheme ~check:true "∀n, a[0 ≤ n]. Array (a, n) → ()" "walk2" source);
      "#248: the source printout keeps a local scheme" >:: (fun () ->
        let print source =
          Terms.reset_state ();
          Format.asprintf "%a" Terms.pr_program
            (InvarGenT.parse (Lexing.from_string source)) in
        let printed = print {|
let rec f : ∀n. Integer n → Integer n = fun x ->
  let rec g : ∀k[0 ≤ k]. Integer k → Integer n = fun y -> x in
  x
test (let rec h : ∀m. Integer m → Integer m = fun y -> y in h 1)
|} in
        assert_bool printed (contains printed "∀k[0 ≤ k]");
        assert_bool printed (contains printed "∀m.");
        assert_equal ~printer:Fun.id printed (print printed));
      "#248: local schemes take part in the source checks" >:: (fun () ->
        assert_rejects "an order constant used before its declaration"
          (Source "Order declaration must precede") {|
let f = fun x ->
  let rec g : ∀o[Low ≤ o]. Bool → Bool = fun y -> y in
  g x
order Low ≤ High
|};
        assert_rejects "an ill-sorted scheme in a test" (Source "Type arity mismatch for Integer") {|
let rec f x = x
test (let rec g : Integer = 1 in g)
|});
      "#188: type-impossible GADT arms drop regardless of order and preserve live arms" >:: (fun () ->
        with_nodeadcode false (fun () ->
            let prefix =
              "datatype Tag : type\ndatacons A : Tag Bool\ndatacons B : Tag String\n\
               datatype Pair\ndatacons Both : all a. Tag a * Tag a --> Pair\n\
               let packaged = efunction | True -> 0 | False -> 1\n" in
            let _, annot_first = infer_source (prefix ^
                "let f = let y = match Both (A, A) with\n  \
                 | Both (A, B) -> packaged True\n  | _ -> True in y") in
            Checker.check_program annot_first;
            List.iter (fun (funtys, lettys) ->
                let rendered =
                  compile_exported_ml ~funtys ~lettys
                    ~run_suffix:"let () = assert f" annot_first in
                assert_bool ("Both (A, B) before wildcard should be dropped:\n" ^ rendered)
                  (not (contains rendered "Both (A, B)")))
              [false, false; true, true];
            let _, annot_mid = infer_source (prefix ^
                "let f = let y = match Both (A, A) with\n  \
                 | Both (A, A) -> True\n  | Both (A, B) -> packaged True\n  | _ -> False in y") in
            Checker.check_program annot_mid;
            let rendered_mid =
              compile_exported_ml ~run_suffix:"let () = assert f" annot_mid in
            assert_bool ("Both (A, B) between live arms should be dropped:\n" ^ rendered_mid)
              (not (contains rendered_mid "Both (A, B)"));
            let _, annot_fn = infer_source (prefix ^
                "let f = function\n  | Both (A, A) -> True\n  | Both (B, B) -> False\n  \
                 | Both (A, B) -> packaged True\n  | Both (B, A) -> packaged False") in
            Checker.check_program annot_fn;
            let rendered_fn =
              compile_exported_ml ~ocamlc_flags:"-w +8-25 -warn-error +8"
                ~run_suffix:"let () = assert (f (Both (A, A))); assert (not (f (Both (B, B))))"
                annot_fn in
            assert_bool ("Both (A, B) should be dropped from exhaustive function:\n" ^ rendered_fn)
              (not (contains rendered_fn "Both (A, B)"));
            assert_bool ("Both (B, A) should be dropped from exhaustive function:\n" ^ rendered_fn)
              (not (contains rendered_fn "Both (B, A)"))));
      "#188: all-impossible uninhabited GADT match emits refutation case" >:: (fun () ->
        let eq_header =
          "datatype Eq : type * type\ndatacons Refl : ∀a. Eq (a, a)\n" in
        let _, annot_absurd = infer_source (eq_header ^
            "let absurd : ∀a. Eq (Int, Bool) → a = function Refl -> assert false") in
        Checker.check_program annot_absurd;
        List.iter (fun (drop_assert_false, funtys, lettys) ->
            let rendered =
              compile_exported_ml ~drop_assert_false ~funtys ~lettys
                ~ocamlc_flags:"-w +8-25 -warn-error +8" annot_absurd in
            assert_bool ("absurd should emit refutation -> .:\n" ^ rendered)
              (contains rendered "-> ."))
          [true, false, false; false, false, false; false, true, true];
        let _, annot_match = infer_source (eq_header ^
            "let f : ∀a. Eq (Int, Bool) → a = fun x -> match x with Refl -> assert false") in
        Checker.check_program annot_match;
        List.iter (fun (funtys, lettys) ->
            let rendered =
              compile_exported_ml ~funtys ~lettys
                ~ocamlc_flags:"-w +8-25 -warn-error +8" annot_match in
            assert_bool ("match absurd should emit refutation -> .:\n" ^ rendered)
              (contains rendered "-> ."))
          [false, false; true, true];
        let _, annot_apply = infer_source (eq_header ^
            "let apply : (Eq (Int, Bool) → Bool) → Eq (Int, Bool) → Bool = fun g x -> g x\n\
             let f : Eq (Int, Bool) → Bool = fun x -> apply (function Refl -> assert false) x") in
        Checker.check_program annot_apply;
        let rendered_apply =
          compile_exported_ml ~ocamlc_flags:"-w +8-25 -warn-error +8" annot_apply in
        assert_bool ("unanchored refutation should emit -> .:\n" ^ rendered_apply)
          (contains rendered_apply "-> .");
        let _, annot_nested = infer_source (eq_header ^
            "datatype Tag : type\ndatacons A : Tag Bool\ndatacons B : Tag String\n\
             let f : ∀a. Eq (a, Bool) → Tag a → Bool = fun eq t ->\n  \
             match eq with\n  | Refl -> (match t with | B -> assert false | A -> True)") in
        Checker.check_program annot_nested;
        let rendered_nested =
          compile_exported_ml ~drop_assert_false:false
            ~ocamlc_flags:"-w +8-25 -warn-error +8"
            ~run_suffix:"let () = assert (f Refl A)" annot_nested in
        assert_bool ("outer-Refl-refined dead arm B should be dropped:\n" ^ rendered_nested)
          (not (contains rendered_nested "B ->")));
      "#188: unanchored uninhabited GADT match annotates the refutation pattern" >:: (fun () ->
        let _, annot = infer_source
            "datatype Eq : type * type\ndatacons Refl : ∀a. Eq (a, a)\n\
             let f : ∀a. Eq (Int, Bool) → a = fun x ->\n\
               match (fun y -> y) x with Refl -> assert false" in
        Checker.check_program annot;
        let rendered =
          compile_exported_ml ~ocamlc_flags:"-w +8-25 -warn-error +8" annot in
        assert_bool ("expected a typed wildcard refutation:\n" ^ rendered)
          (contains rendered "(_ : (int, bool) eq) -> ."));
      "#188: export boundaries preserve inhabited matches, type aliases, and equal_assert" >:: (fun () ->
        let _, annot_pair = infer_source
            "datatype Tag : type\ndatacons A : Tag Bool\ndatacons B : Tag String\n\
             datatype Pair\ndatacons Both : all a. Tag a * Tag a --> Pair\n\
             let f : Pair → Bool = function Both (A, B) -> assert false" in
        Checker.check_program annot_pair;
        let rendered_pair =
          compile_exported_ml
            ~run_suffix:"let () = match f (Both (A, A)) with exception Assert_failure _ -> () | _ -> assert false"
            annot_pair in
        assert_bool ("inhabited Pair match must not emit -> .:\n" ^ rendered_pair)
          (not (contains rendered_pair "-> ."));
        let _, annot_alias = infer_source
            "datatype Eq : type * type\ndatacons Refl : ∀a. Eq (a, a)\n\
             let f : Eq (Int, Integer 0) → Bool = function Refl -> assert false" in
        Checker.check_program annot_alias;
        let rendered_alias = compile_exported_ml annot_alias in
        assert_bool ("Int/Integer alias must not emit unrefutable -> .:\n" ^ rendered_alias)
          (not (contains rendered_alias "-> ."));
        assert_bool ("Int/Integer alias should retain Refl:\n" ^ rendered_alias)
          (contains rendered_alias "fun Refl ->");
        let _, annot_phantom = infer_source
            "external type Phantom : type = \"unit\"\n\
             datatype Eq : type * type\ndatacons Refl : ∀a. Eq (a, a)\n\
             let f : Eq (Phantom Int, Phantom Bool) → Bool = function Refl -> assert false" in
        Checker.check_program annot_phantom;
        let rendered_phantom = compile_exported_ml annot_phantom in
        assert_bool ("non-injective external alias must not emit -> .:\n" ^ rendered_phantom)
          (not (contains rendered_phantom "-> ."));
        assert_bool ("non-injective external alias should retain Refl:\n" ^ rendered_phantom)
          (contains rendered_phantom "fun Refl ->");
        with_nodeadcode false (fun () ->
            let _, annot_phantom_cycle = infer_source
                "external type Phantom : type = \"unit\"\n\
                 datatype Eq : type * type\ndatacons Refl : ∀a. Eq (a, a)\n\
                 datatype Box : type\ndatacons Wrap : ∀a. a ⟶ Box a\n\
                 datatype Pack\ndatacons Mk : ∀a. Eq (a, Phantom a) * a ⟶ Pack\n\
                 let f = function\n  | Mk (Refl, x) -> (match Wrap x with Wrap _ -> True)\n  | _ -> False" in
            Checker.check_program annot_phantom_cycle;
            ignore (compile_exported_ml
                      ~run_suffix:"let () = assert (f (Mk (Refl, ())))"
                      annot_phantom_cycle));
        let _, annot_two_cns = infer_source
            "datatype Eq : type * type\ndatacons Refl : ∀a. Eq (a, a)\n\
             datatype Box\n\
             datacons L : Eq (Int, Bool) ⟶ Box\n\
             datacons R : Eq (Int, Bool) ⟶ Box\n\
             let f : Box → Bool = function L Refl -> assert false | R Refl -> assert false" in
        Checker.check_program annot_two_cns;
        let rendered_two_cns = compile_exported_ml annot_two_cns in
        assert_bool ("multi-constructor empty payload must fall back instead of _ -> .:\n" ^ rendered_two_cns)
          (not (contains rendered_two_cns "-> ."));
        let _, annot_gbox = infer_source
            "datatype Eq : type * type\ndatacons Refl : ∀a. Eq (a, a)\n\
             datatype GBox : type\n\
             datacons L : Eq (Int, Bool) ⟶ GBox Int\n\
             datacons R : String ⟶ GBox String\n\
             let f : GBox Int → Bool = function L Refl -> assert false" in
        Checker.check_program annot_gbox;
        let rendered_gbox = compile_exported_ml annot_gbox in
        assert_bool ("multi-constructor GADT with matching constructor must not emit _ -> .:\n" ^ rendered_gbox)
          (not (contains rendered_gbox "-> ."));
        let equal_src = input_file (example_path "equal_assert" ^ ".gadt") in
        let _, annot_eq = infer_source equal_src in
        Checker.check_program annot_eq;
        ignore (compile_exported_ml ~drop_assert_false:false annot_eq));
      "#593: external type with two type parameters compiles" >:: (fun () ->
        let _, annot = infer_source
            "external type Pair : type * type = \"'a * 'b\"" in
        ignore (compile_exported_ml annot));
      "#661: external type past 26 type parameters compiles and binds 'a1 and 'a2" >:: (fun () ->
        let type_sorts n = String.concat " * " (List.init n (fun _ -> "type")) in
        let middle_ints = String.concat ", " (List.init 24 (fun _ -> "Int")) in
        let src27 =
          Printf.sprintf
            "external type Big27 : %s = \"'a * 'z * 'a1\"\n\
             external let mk27 : ∀a, b, c. a → b → c → Big27 (a, %s, b, c) = \
             \"fun x y z -> (x, y, z)\""
            (type_sorts 27) middle_ints in
        let _, annot27 = infer_source src27 in
        Checker.check_program annot27;
        let run27 =
          Printf.sprintf
            "let () = let (x, y, z) : (int, %s, string, bool) big27 = \
             mk27 1 \"ok\" true in assert (x = 1 && y = \"ok\" && z)"
            (String.concat ", " (List.init 24 (fun _ -> "int"))) in
        ignore (compile_exported_ml ~run_suffix:run27 annot27);
        let src_mixed =
          Printf.sprintf
            "external type Mixed27 : int * %s * int = \"'a * 'a1\""
            (type_sorts 27) in
        let _, annot_mixed = infer_source src_mixed in
        Checker.check_program annot_mixed;
        let run_mixed =
          Printf.sprintf
            "let () = let (x, y) : (int, %s, bool) mixed27 = (1, true) in \
             assert (x = 1 && y)"
            (String.concat ", " (List.init 25 (fun _ -> "int"))) in
        ignore (compile_exported_ml ~run_suffix:run_mixed annot_mixed);
        let src53 =
          Printf.sprintf
            "external type Big53 : %s = \"'a * 'z * 'a1 * 'z1 * 'a2\""
            (type_sorts 53) in
        let _, annot53 = infer_source src53 in
        Checker.check_program annot53;
        let run53 =
          Printf.sprintf
            "let () = let (a, b, c, d, e) : (int, %s, string, bool, %s, float, unit) big53 = \
             (1, \"z\", true, 2.5, ()) in \
             assert (a = 1 && b = \"z\" && c && d = 2.5 && e = ())"
            (String.concat ", " (List.init 24 (fun _ -> "int")))
            (String.concat ", " (List.init 24 (fun _ -> "int"))) in
        ignore (compile_exported_ml ~run_suffix:run53 annot53));
      run_example
        ~description:"#260: single-clause assert-false lambda bound by local let compiles and runs"
        "local_let_assert_false";
      run_example
        ~description:"#260: single-clause assert-false lambda bound by local let compiles and runs (full_annot)"
        ~full_annot:true "local_let_assert_false";
      "#260: neighbouring local-let assert-false export shapes compile" >:: (fun () ->
        let eq_header =
          "datatype Eq : type * type\ndatacons Refl : ∀a. Eq (a, a)\n" in
        check_export ~expect:`Refutes "local let wrapping single-clause match" (eq_header ^
          "let f : Eq (Int, Bool) → Bool = fun x ->\n  \
           let h = (fun y -> match y with Refl -> assert false) in h x");
        check_export ~expect:`Refutes "multi-argument single-clause assert false lambda" (eq_header ^
          "let f : Int → Eq (Int, Bool) → Bool = fun y x ->\n  \
           let h = (fun _ Refl -> assert false) in h y x");
        check_export ~expect:`Refutes "local let binding match returning single-clause refutation lambdas"
          (eq_header ^
           "let f : Bool → Eq (Int, Bool) → Bool = fun b x ->\n  \
            let h = match b with\n    \
            | True -> (function Refl -> assert false)\n    \
            | False -> (function Refl -> assert false) in h x");
        check_export ~expect:`Refutes "local higher-order apply of single-clause refutation lambda"
          (eq_header ^
           "let f : Eq (Int, Bool) → Bool = fun x ->\n  \
            let apply = fun g y -> g y in\n  \
            apply (function Refl -> assert false) x");
        check_export ~expect:`Refutes "local let under enclosing Refl refinement" (eq_header ^
          "let f : ∀a. Eq (a, Int) → Eq (a, Bool) → Bool = fun e1 e2 ->\n  \
           match e1 with Refl -> let h = (function Refl -> assert false) in h e2");
        check_export ~expect:`Refutes ~run_suffix:"let () = assert (decide (Mk (TInt, Refl)))"
          "local let under GADT existential refinement" (eq_header ^
          "datatype Tag : type\ndatacons TInt : Tag Int\ndatacons TBool : Tag Bool\n\
           datatype Box\ndatacons Mk : ∀a. Tag a * Eq (a, Int) ⟶ Box\n\
           let rec decide : Box → Bool = function\n  \
           | Mk (TInt, Refl) -> True\n  \
           | Mk (TBool, eq) -> let h = (function Refl -> assert false) in h eq");
        check_export ~expect:`Refutes "local let under Letin existential disjunction" (eq_header ^
          "let packaged = efunction | True -> 0 | False -> 1\n\
           let f : Eq (Int, Bool) → Bool = fun x ->\n  \
           let _ = packaged True in\n  \
           let h = (function Refl -> assert false) in\n  \
           let _ = h x in True");
        (* Inhabited local-let single-clause lambdas keep their existing fallback/pattern behavior. *)
        let _, annot_pair = infer_source
            "datatype Tag : type\ndatacons A : Tag Bool\ndatacons B : Tag String\n\
             datatype Pair\ndatacons Both : all a. Tag a * Tag a --> Pair\n\
             let f : Pair → Bool = fun p ->\n  \
             let h = (function Both (A, B) -> assert false) in h p" in
        Checker.check_program annot_pair;
        List.iter (fun (funtys, lettys) ->
            let rendered =
              compile_exported_ml ~funtys ~lettys
                ~run_suffix:"let () = match f (Both (A, A)) with exception Assert_failure _ -> () | _ -> assert false"
                annot_pair in
            assert_bool ("inhabited Pair local-let must not emit -> .:\n" ^ rendered)
              (not (contains rendered "-> .")))
          [false, false; true, true];
        let _, annot_alias = infer_source (eq_header ^
            "let f : Eq (Int, Integer 0) → Bool = fun x ->\n  \
             let h = (function Refl -> assert false) in h x") in
        Checker.check_program annot_alias;
        List.iter (fun (funtys, lettys) ->
            let rendered = compile_exported_ml ~funtys ~lettys annot_alias in
            assert_bool ("Int/Integer alias local-let must not emit -> .:\n" ^ rendered)
              (not (contains rendered "-> ."));
            assert_bool ("Int/Integer alias local-let should retain fun Refl ->:\n" ^ rendered)
              (contains rendered "fun Refl ->"))
          [false, false; true, true];
        (* An unanchored uninhabited lambda whose type mentions an unprintable
           variable falls back to [fun _ -> assert false] instead of emitting
           an unannotated [_ -> .] that OCaml cannot refute. *)
        let _, annot_unprintable = infer_source (eq_header ^
            "datatype Box : type\ndatacons Mk : ∀a. Eq (Int, Bool) ⟶ Box a\n\
             let f : Bool = let _ = (function Mk Refl -> assert false) in True") in
        Checker.check_program annot_unprintable;
        List.iter (fun (funtys, lettys) ->
            let rendered =
              compile_exported_ml ~funtys ~lettys
                ~run_suffix:"let () = assert f" annot_unprintable in
            assert_bool ("unprintable unanchored refutation must fall back:\n" ^ rendered)
              (not (contains rendered "-> .")))
          [false, false; true, true]);
      run_example
        ~description:"#332: occurs-check equality export compiles and runs"
        "occurs_check_refutation";
      run_example
        ~description:"#332: occurs-check equality export compiles and runs (full_annot)"
        ~full_annot:true "occurs_check_refutation";
      "#332: occurs-check falls back to assert false while head clash keeps refutation" >:: (fun () ->
        let eq_list_header =
          "datatype Eq : type * type\ndatacons Refl : ∀a. Eq (a, a)\n\
           datatype List : type\ndatacons Nil : ∀a. List a\n\
           datacons Cons : ∀a. a * List a ⟶ List a\n" in
        check_export ~expect:`Falls_back "local let on Eq (a, List a)" (eq_list_header ^
          "let f_poly : ∀a. Eq (a, List a) → Bool = fun x ->\n  \
           let h = (function Refl -> assert false) in h x");
        check_export ~expect:`Falls_back "direct function on Eq (a, List a)" (eq_list_header ^
          "let f : ∀a. Eq (a, List a) → Bool = function Refl -> assert false");
        check_export ~expect:`Falls_back "match on Eq (a, List a)" (eq_list_header ^
          "let f : ∀a. Eq (a, List a) → Bool = fun x -> match x with Refl -> assert false");
        check_export ~expect:`Falls_back "mutual occurs-check across two Eq arguments" (eq_list_header ^
          "let f : ∀a, b. Eq (a, List b) → Eq (b, List a) → Bool = fun e1 e2 ->\n  \
           match e1 with Refl -> (match e2 with Refl -> assert false)");
        check_export ~expect:`Falls_back "single-constructor wrapper around Eq (a, List a)" (eq_list_header ^
          "datatype Box : type\ndatacons Mk : ∀a. Eq (a, List a) ⟶ Box a\n\
           let f : ∀a. Box a → Bool = function Mk Refl -> assert false");
        check_export ~expect:`Falls_back "multi-constructor GADT with occurs-check constructor" (eq_list_header ^
          "datatype M : type * type\n\
           datacons M1 : ∀b. M (b, b)\n\
           datacons M2 : M (Int, Bool)\n\
           let f : ∀a. M (a, List a) → Bool = function M1 -> assert false | M2 -> assert false");
        check_export ~expect:`Refutes "head clash under List constructor" (eq_list_header ^
          "let f : Eq (List Int, List Bool) → Bool = function Refl -> assert false");
        check_export ~expect:`Refutes "multi-constructor GADT where every constructor has head clash" (eq_list_header ^
          "datatype M : type * type\n\
           datacons M1 : ∀b. M (b, b)\n\
           datacons M2 : M (Int, Bool)\n\
           let f : M (Bool, Int) → Bool = function M1 -> assert false | M2 -> assert false"));
      "a default run verifies only the OCaml file it wrote" >:: (fun () ->
        let source = Filename.temp_file "invargent_stale" ".gadt" in
        let base = Filename.chop_suffix source ".gadt" in
        Fun.protect ~finally:(fun () ->
            List.iter (fun ext -> remove_if_exists (base ^ ext))
              [".gadt"; ".gadti"; ".ml"; ".cmi"; ".cmo"]) (fun () ->
            write_text_file source "let x = 1";
            write_text_file (base ^ ".ml") "let x : int = \"stale\"";
            Terms.reset_state (); Infer.reset_state ();
            let status = InvarGenT.process_file ~do_ml:true ~overwrite_ml:false
                ~check:ignore source in
            assert_equal ~printer:(function None -> "None" | Some n -> string_of_int n)
              None status;
            assert_equal "let x : int = \"stale\"" (input_file (base ^ ".ml"))));
      "#441: an interrupted export leaves no partial file at its path" >:: (fun () ->
        with_export_dir (fun dir ->
            let path = Filename.concat dir "prog.gadti" in
            (* The printer flushes the first byte of a three-byte character,
               looks at [path] as a reader would, then fails. *)
            let seen = ref None in
            let interrupted ppf () =
              Format.pp_print_string ppf "val f : \xe2";
              Format.pp_print_flush ppf ();
              seen := Some (if Sys.file_exists path then Some (input_file path) else None);
              raise Exit in
            assert_raises Exit (fun () ->
                Aux.write_file_atomically path interrupted ());
            assert_equal ~msg:"mid-write, a first export is absent"
              (Some None) !seen;
            assert_equal ~msg:"an interrupted first write publishes nothing"
              ~printer:pr_listing [] (listing dir);
            write_text_file path "val f : Int\n";
            assert_raises Exit (fun () ->
                Aux.write_file_atomically path interrupted ());
            assert_equal ~msg:"mid-write, a rewritten export holds the previous text"
              (Some (Some "val f : Int\n")) !seen;
            assert_equal ~msg:"an interrupted rewrite keeps the previous file"
              "val f : Int\n" (input_file path);
            assert_equal ~msg:"an interrupted rewrite leaves no sibling"
              ~printer:pr_listing ["prog.gadti"] (listing dir);
            Aux.write_file_atomically path Format.pp_print_string "val g : Bool";
            assert_equal ~msg:"a completed write publishes the whole text"
              "val g : Bool\n" (input_file path);
            assert_equal ~msg:"a completed write leaves no sibling"
              ~printer:pr_listing ["prog.gadti"] (listing dir)));
      "#441: an export gets open_out's mode and keeps a replaced file's mode" >:: (fun () ->
        with_export_dir (fun dir ->
            let old_umask = Unix.umask 0o022 in
            Fun.protect ~finally:(fun () -> ignore (Unix.umask old_umask)) (fun () ->
                let path = Filename.concat dir "prog.gadti" in
                let mode file = (Unix.stat file).Unix.st_perm in
                let pr_mode = Printf.sprintf "%o" in
                Aux.write_file_atomically path Format.pp_print_string "val f : Int";
                assert_equal ~msg:"a new export gets open_out's 0666 under the umask"
                  ~printer:pr_mode 0o644 (mode path);
                (* The printer reports the widest mode of any file in [dir]
                   while the replacement is being written. *)
                let widest = ref 0 in
                let probe ppf text =
                  Array.iter (fun f -> widest := !widest lor mode (Filename.concat dir f))
                    (Sys.readdir dir);
                  Format.pp_print_string ppf text in
                Unix.chmod path 0o600;
                Aux.write_file_atomically path probe "val g : Int";
                assert_equal ~msg:"a 0600 file stays 0600" ~printer:pr_mode 0o600 (mode path);
                assert_equal ~msg:"mid-write, no file is wider than 0600"
                  ~printer:pr_mode 0o600 !widest;
                Unix.chmod path 0o664;
                Aux.write_file_atomically path Format.pp_print_string "val h : Int";
                assert_equal ~msg:"a 0664 file keeps the bits the umask masks"
                  ~printer:pr_mode 0o664 (mode path))));
      "#441: a symlinked or descriptor destination is written in place" >:: (fun () ->
        with_export_dir (fun dir ->
            let path = Filename.concat dir "prog.gadti" in
            let link = Filename.concat dir "link.gadti" in
            write_text_file path "val f : Int\n";
            Unix.symlink "prog.gadti" link;
            Aux.write_file_atomically link Format.pp_print_string "val k : Int";
            assert_equal ~msg:"a link stays a link"
              Unix.S_LNK (Unix.lstat link).Unix.st_kind;
            assert_equal ~msg:"the linked file receives the text"
              "val k : Int\n" (input_file path);
            assert_equal ~msg:"a write through a link leaves no sibling"
              ~printer:pr_listing ["link.gadti"; "prog.gadti"] (listing dir);
            (* [/dev/fd/<n>] names an open descriptor (a symbolic link into
               /proc on Linux, a device on macOS). The integer behind a
               [Unix.file_descr] is its descriptor number on Unix. *)
            let fd_path fd = "/dev/fd/" ^ string_of_int (Obj.magic fd : int) in
            let read_all fd =
              let buf = Bytes.create 64 in
              Bytes.sub_string buf 0 (Unix.read fd buf 0 64) in
            let r, w = Unix.pipe () in
            Fun.protect ~finally:(fun () -> Unix.close r) (fun () ->
                Fun.protect ~finally:(fun () -> Unix.close w) (fun () ->
                    Aux.write_file_atomically (fd_path w)
                      Format.pp_print_string "let x = 1");
                assert_equal ~msg:"a pipe behind /dev/fd receives the text"
                  "let x = 1\n" (read_all r));
            let redirected = Filename.concat dir "redirected.ml" in
            let fd = Unix.openfile redirected [Unix.O_RDWR; Unix.O_CREAT; Unix.O_TRUNC] 0o644 in
            Fun.protect ~finally:(fun () -> Unix.close fd) (fun () ->
                Aux.write_file_atomically (fd_path fd)
                  Format.pp_print_string "let y = 1";
                ignore (Unix.lseek fd 0 Unix.SEEK_SET);
                assert_equal ~msg:"the open descriptor of a redirected file sees the text"
                  "let y = 1\n" (read_all fd))));
      "#441: an export refuses a read-only file and writes in place where it cannot rename" >:: (fun () ->
        with_export_dir (fun dir ->
            let path = Filename.concat dir "prog.gadti" in
            write_text_file path "val f : Int\n";
            Unix.chmod path 0o444;
            (* Root may write a 0444 file, as open_out would let it. *)
            if Unix.geteuid () <> 0 then (
              assert_raises (Sys_error (path ^ ": " ^ Unix.error_message Unix.EACCES))
                (fun () -> Aux.write_file_atomically path Format.pp_print_string "x");
              assert_equal ~msg:"a read-only file keeps its text"
                "val f : Int\n" (input_file path);
              (* A writable file in a directory that refuses new files. *)
              let locked = Filename.concat dir "locked" in
              Unix.mkdir locked 0o755;
              let inside = Filename.concat locked "prog.gadti" in
              write_text_file inside "val f : Int\n";
              Unix.chmod locked 0o555;
              Aux.write_file_atomically inside Format.pp_print_string "val g : Int";
              assert_equal ~msg:"a read-only directory's file is written in place"
                "val g : Int\n" (input_file inside));
            let fifo = Filename.concat dir "out.ml" in
            Unix.mkfifo fifo 0o644;
            let reader = Unix.openfile fifo [Unix.O_RDONLY; Unix.O_NONBLOCK] 0 in
            Fun.protect ~finally:(fun () -> Unix.close reader) (fun () ->
                Aux.write_file_atomically fifo Format.pp_print_string "let x = 1";
                let buf = Bytes.create 64 in
                let n = Unix.read reader buf 0 64 in
                assert_equal ~msg:"the FIFO receives the text"
                  "let x = 1\n" (Bytes.sub_string buf 0 n));
            assert_equal ~msg:"the FIFO stays a FIFO"
              Unix.S_FIFO (Unix.lstat fifo).Unix.st_kind));
      "#441: an export with a 255-byte name is written" >:: (fun () ->
        with_export_dir (fun dir ->
            (* A 249-byte stem gives a 254-byte source and a 255-byte .gadti,
               the longest name most file systems allow. *)
            let source = Filename.concat dir (String.make 249 'a' ^ ".gadt") in
            write_text_file source "let x = 1\n";
            let status, out = run_invargent_cli ["-no_ml"; source] in
            assert_equal ~msg:("-no_ml output:\n" ^ out) ~printer:pr_process_status
              (Unix.WEXITED 0) status;
            assert_bool ("the long .gadti names x:\n" ^ out)
              (contains (input_file (Filename.chop_suffix source ".gadt" ^ ".gadti")) "val x");
            (* The long name still gets a sibling, not the in-place write. *)
            let path = Filename.concat dir (String.make 249 'b' ^ ".gadti") in
            let seen = ref true in
            assert_raises Exit (fun () ->
                Aux.write_file_atomically path
                  (fun ppf () ->
                     Format.pp_print_string ppf "val f : Int";
                     Format.pp_print_flush ppf ();
                     seen := Sys.file_exists path;
                     raise Exit) ());
            assert_bool "mid-write, a 255-byte name is absent" (not !seen)));
      "#441: a sibling that cannot be created leaves the signature untouched" >:: (fun () ->
        with_export_dir (fun dir ->
            (* A path of 1501 bytes is too long on macOS (PATH_MAX 1024) and
               not on Linux (PATH_MAX 4096). *)
            let probe = "/" ^ String.concat "/" (List.init 15 (fun _ -> String.make 99 'x')) in
            let path_max =
              match Unix.lstat probe with
              | exception Unix.Unix_error (Unix.ENAMETOOLONG, _, _) -> 1024
              | _ | exception Unix.Unix_error _ -> 4096 in
            (* Nest directories so that a signature's absolute path is one
               byte under the limit, and its sibling's path is over it. *)
            let target_len = path_max - 1 in
            let rec descend d =
              if target_len - String.length d - 1 > 230 then (
                let sub = Filename.concat d (String.make 200 'd') in
                Unix.mkdir sub 0o755; descend sub)
              else d in
            (* From the resolved directory, so no link (macOS's /var ->
               /private/var) lengthens the path the kernel walks. *)
            let deep = descend (Unix.realpath dir) in
            let name_len = target_len - String.length deep - 1 in
            let path = Filename.concat deep (String.make (name_len - 6) 'p' ^ ".gadti") in
            assert_equal ~msg:"the signature's path is one byte under the limit"
              ~printer:string_of_int target_len (String.length path);
            write_text_file path "val f : Int\n";
            assert_raises (Sys_error (path ^ ": " ^ Unix.error_message Unix.ENAMETOOLONG))
              (fun () -> Aux.write_file_atomically path Format.pp_print_string "val g : Bool");
            assert_equal ~msg:"the signature keeps its bytes"
              "val f : Int\n" (input_file path);
            assert_equal ~msg:"no sibling is created"
              ~printer:pr_listing [Filename.basename path] (listing deep)));
      "#278: ocamlc rejection of exported OCaml exits non-zero" >:: (fun () ->
        with_export_dir (fun dir ->
            let bad_base = Filename.concat dir "invargent_278_bad" in
            let bad_source = bad_base ^ ".gadt" in
            let ok_base = Filename.concat dir "invargent_278_ok" in
            let ok_source = ok_base ^ ".gadt" in
            write_text_file bad_source
              "external let bad : Int = \"unbound_ocaml_identifier_278\"\n\
               let x = bad\n";
            (* Default run: writes .gadti and .ml, fails ocamlc (and fallback),
               moves the failing export aside to .ml.failed, reports both files,
               and exits non-zero. *)
            let status, out = run_invargent_cli [bad_source] in
            assert_equal ~msg:("default run output:\n" ^ out) ~printer:pr_process_status
              (Unix.WEXITED 2) status;
            assert_bool "default run keeps .gadti"
              (Sys.file_exists (bad_base ^ ".gadti"));
            let signature_after_failure = input_file (bad_base ^ ".gadti") in
            assert_bool "default run moves failing .ml aside"
              (not (Sys.file_exists (bad_base ^ ".ml")));
            assert_bool "default run keeps failing export as .ml.failed"
              (Sys.file_exists (bad_base ^ ".ml.failed"));
            let wrote_msg =
              Printf.sprintf
                "InvarGenT: Wrote interface %s, but OCaml export %s did not compile. \
                 Moved the failed export to %s."
                (bad_base ^ ".gadti") (bad_base ^ ".ml") (bad_base ^ ".ml.failed") in
            assert_bool ("missing interface-written message:\n" ^ out)
              (contains out wrote_msg);
            assert_bool ("missing opt-out hint:\n" ^ out)
              (contains out
                 "To skip OCaml export, use -no_ml; to skip compilation, use -no_verif.");
            (* -full_annot skips fallback regeneration and still exits non-zero. *)
            let status, out = run_invargent_cli ["-full_annot"; "-overwrite_ml"; bad_source] in
            assert_equal ~msg:("-full_annot output:\n" ^ out) ~printer:pr_process_status
              (Unix.WEXITED 2) status;
            assert_bool ("-full_annot should not regenerate:\n" ^ out)
              (not (contains out "Regenerated file"));
            assert_bool ("-full_annot missing interface-written message:\n" ^ out)
              (contains out wrote_msg);
            assert_bool "-full_annot moves failing .ml aside"
              (not (Sys.file_exists (bad_base ^ ".ml"))
               && Sys.file_exists (bad_base ^ ".ml.failed"));
            (* -no_sig writes no .gadti and omits the interface clause. *)
            remove_if_exists (bad_base ^ ".gadti");
            let status, out = run_invargent_cli ["-no_sig"; "-overwrite_ml"; bad_source] in
            assert_equal ~msg:("-no_sig output:\n" ^ out) ~printer:pr_process_status
              (Unix.WEXITED 2) status;
            assert_bool "-no_sig writes no .gadti"
              (not (Sys.file_exists (bad_base ^ ".gadti")));
            assert_bool ("-no_sig should not claim interface was written:\n" ^ out)
              (not (contains out "Wrote interface"));
            assert_bool ("-no_sig missing export failure message:\n" ^ out)
              (contains out
                 (Printf.sprintf
                    "InvarGenT: OCaml export %s did not compile. Moved the failed export to %s."
                    (bad_base ^ ".ml") (bad_base ^ ".ml.failed")));
            (* -no_ml skips export and compilation and exits 0. *)
            remove_if_exists (bad_base ^ ".gadti");
            remove_if_exists (bad_base ^ ".ml");
            remove_if_exists (bad_base ^ ".ml.failed");
            let status, out = run_invargent_cli ["-no_ml"; bad_source] in
            assert_equal ~msg:("-no_ml output:\n" ^ out) ~printer:pr_process_status
              (Unix.WEXITED 0) status;
            assert_bool "-no_ml writes .gadti"
              (Sys.file_exists (bad_base ^ ".gadti"));
            (* #441: the failed verification left the completed signature. *)
            assert_equal ~msg:"a failed verification keeps the whole signature"
              (input_file (bad_base ^ ".gadti")) signature_after_failure;
            assert_bool ("signature names x:\n" ^ signature_after_failure)
              (contains signature_after_failure "val x");
            let temp_siblings =
              let prefix = Filename.basename bad_base ^ ".gadti." in
              Array.to_list (Sys.readdir dir)
              |> List.filter (fun f -> String.starts_with ~prefix f) in
            assert_equal ~msg:"no temporary signature sibling is left"
              ~printer:(String.concat ", ") [] temp_siblings;
            assert_bool "-no_ml writes no .ml"
              (not (Sys.file_exists (bad_base ^ ".ml")));
            (* -no_verif writes .ml without running ocamlc and exits 0. *)
            let status, out = run_invargent_cli ["-no_verif"; "-overwrite_ml"; bad_source] in
            assert_equal ~msg:("-no_verif output:\n" ^ out) ~printer:pr_process_status
              (Unix.WEXITED 0) status;
            assert_bool "-no_verif writes .ml"
              (Sys.file_exists (bad_base ^ ".ml"));
            (* Neighbouring valid export compiles, exits 0, and runs under ocaml. *)
            write_text_file ok_source
              "external let ok : Int = \"42\"\n\
               let x = ok\n";
            let status, out = run_invargent_cli [ok_source] in
            assert_equal ~msg:("valid export output:\n" ^ out) ~printer:pr_process_status
              (Unix.WEXITED 0) status;
            assert_equal ~msg:"valid export runs under ocaml" ~printer:string_of_int
              0 (Sys.command ("ocaml -noinit " ^ Filename.quote (ok_base ^ ".ml")))));
      "#335: rerunning after a failed ocamlc check regenerates and exits non-zero" >:: (fun () ->
        with_export_dir (fun dir ->
            let bad_base = Filename.concat dir "invargent_335_bad" in
            let bad_source = bad_base ^ ".gadt" in
            let custom_ml = bad_base ^ "_custom.ml" in
            let user_base = Filename.concat dir "invargent_335_user" in
            let user_source = user_base ^ ".gadt" in
            let blocked_base = Filename.concat dir "invargent_335_blocked" in
            let blocked_source = blocked_base ^ ".gadt" in
            let blocked_dir = blocked_base ^ ".ml.failed" in
            write_text_file bad_source
              "external let bad : Int = \"unbound_ocaml_identifier_335\"\n\
               let x = bad\n";
            (* First default run fails ocamlc and moves .ml aside to .ml.failed. *)
            let failed_ml = bad_base ^ ".ml.failed" in
            let moved_msg = Printf.sprintf "Moved the failed export to %s." failed_ml in
            let status1, out1 = run_invargent_cli [bad_source] in
            assert_equal ~msg:("first run output:\n" ^ out1) ~printer:pr_process_status
              (Unix.WEXITED 2) status1;
            assert_bool "first run removes failing .ml from its target path"
              (not (Sys.file_exists (bad_base ^ ".ml")));
            assert_bool "first run keeps failing export at .ml.failed"
              (Sys.file_exists failed_ml);
            assert_bool ("first run output names .ml.failed:\n" ^ out1)
              (contains out1 moved_msg);
            assert_bool "kept .ml.failed holds the exported code"
              (contains (input_file failed_ml) "unbound_ocaml_identifier_335");
            (* Second default run without -overwrite_ml regenerates and exits non-zero again. *)
            let status2, out2 = run_invargent_cli [bad_source] in
            assert_equal ~msg:("second run output:\n" ^ out2) ~printer:pr_process_status
              (Unix.WEXITED 2) status2;
            assert_bool ("second run should regenerate .ml:\n" ^ out2)
              (contains out2 (Printf.sprintf "InvarGenT: Generated file %s" (bad_base ^ ".ml")));
            assert_bool ("second run should not skip generation:\n" ^ out2)
              (not (contains out2 "not generated or verified"));
            assert_bool ("second run output names .ml.failed:\n" ^ out2)
              (contains out2 moved_msg);
            assert_bool "second run removes failing .ml from its target path"
              (not (Sys.file_exists (bad_base ^ ".ml")));
            assert_bool "second run keeps failing export at .ml.failed"
              (Sys.file_exists failed_ml);
            (* Once the source is fixed, a default rerun without -overwrite_ml succeeds. *)
            write_text_file bad_source
              "external let ok : Int = \"42\"\n\
               let x = ok\n";
            let status3, out3 = run_invargent_cli [bad_source] in
            assert_equal ~msg:("fixed rerun output:\n" ^ out3) ~printer:pr_process_status
              (Unix.WEXITED 0) status3;
            assert_bool "fixed rerun writes .ml" (Sys.file_exists (bad_base ^ ".ml"));
            assert_equal ~msg:"fixed rerun export runs under ocaml" ~printer:string_of_int
              0 (Sys.command ("ocaml -noinit " ^ Filename.quote (bad_base ^ ".ml")));
            (* -ml_file moves a failing export aside to <ml_file>.failed and reruns fail too. *)
            write_text_file bad_source
              "external let bad : Int = \"unbound_ocaml_identifier_335_custom\"\n\
               let x = bad\n";
            let custom_failed = custom_ml ^ ".failed" in
            let status_c1, out_c1 = run_invargent_cli ["-ml_file"; custom_ml; bad_source] in
            assert_equal ~msg:("-ml_file first run:\n" ^ out_c1) ~printer:pr_process_status
              (Unix.WEXITED 2) status_c1;
            assert_bool "-ml_file first run moves target aside"
              (not (Sys.file_exists custom_ml) && Sys.file_exists custom_failed);
            assert_bool ("-ml_file first run names .failed path:\n" ^ out_c1)
              (contains out_c1 (Printf.sprintf "Moved the failed export to %s." custom_failed));
            let status_c2, out_c2 = run_invargent_cli ["-ml_file"; custom_ml; bad_source] in
            assert_equal ~msg:("-ml_file second run:\n" ^ out_c2) ~printer:pr_process_status
              (Unix.WEXITED 2) status_c2;
            assert_bool ("-ml_file second run does not skip:\n" ^ out_c2)
              (not (contains out_c2 "not generated or verified"));
            (* A rerun over a user's own .ml without -overwrite_ml keeps exit status 0
               and leaves the user's file untouched. *)
            write_text_file user_source
              "external let bad : Int = \"unbound_ocaml_identifier_335_user\"\n\
               let x = bad\n";
            let user_ml_text = "(* user-owned file *)\nlet x = 0\n" in
            write_text_file (user_base ^ ".ml") user_ml_text;
            let status_u, out_u = run_invargent_cli [user_source] in
            assert_equal ~msg:("user .ml run output:\n" ^ out_u) ~printer:pr_process_status
              (Unix.WEXITED 0) status_u;
            assert_bool ("user .ml run reports skip:\n" ^ out_u)
              (contains out_u "not generated or verified, use option -overwrite_ml");
            assert_equal ~printer:Fun.id user_ml_text (input_file (user_base ^ ".ml"));
            assert_bool "user .ml run creates no .ml.failed"
              (not (Sys.file_exists (user_base ^ ".ml.failed")));
            (* If renaming to .ml.failed fails, invargent removes .ml so a rerun
               without -overwrite_ml still regenerates and exits non-zero. *)
            write_text_file blocked_source
              "external let bad : Int = \"unbound_ocaml_identifier_335_blocked\"\n\
               let x = bad\n";
            Unix.mkdir blocked_dir 0o700;
            let status_b1, out_b1 = run_invargent_cli [blocked_source] in
            assert_equal ~msg:("blocked rename first run:\n" ^ out_b1) ~printer:pr_process_status
              (Unix.WEXITED 2) status_b1;
            assert_bool ("blocked rename reports compile failure:\n" ^ out_b1)
              (contains out_b1
                 (Printf.sprintf
                    "InvarGenT: Wrote interface %s, but OCaml export %s did not compile."
                    (blocked_base ^ ".gadti") (blocked_base ^ ".ml")));
            assert_bool ("blocked rename reports rename failure and removal:\n" ^ out_b1)
              (contains out_b1
                 (Printf.sprintf "Could not move %s to %s" (blocked_base ^ ".ml") blocked_dir)
               && contains out_b1
                    (Printf.sprintf "Removed %s so a rerun regenerates it." (blocked_base ^ ".ml")));
            assert_bool ("blocked rename does not claim move succeeded:\n" ^ out_b1)
              (not (contains out_b1 "Moved the failed export to"));
            assert_bool "blocked rename removes failing .ml"
              (not (Sys.file_exists (blocked_base ^ ".ml")));
            let status_b2, out_b2 = run_invargent_cli [blocked_source] in
            assert_equal ~msg:("blocked rename second run:\n" ^ out_b2) ~printer:pr_process_status
              (Unix.WEXITED 2) status_b2;
            assert_bool ("blocked rename second run regenerates .ml:\n" ^ out_b2)
              (contains out_b2
                 (Printf.sprintf "InvarGenT: Generated file %s" (blocked_base ^ ".ml")));
            assert_bool ("blocked rename second run does not skip:\n" ^ out_b2)
              (not (contains out_b2 "not generated or verified"));
            assert_bool "blocked rename second run removes failing .ml"
              (not (Sys.file_exists (blocked_base ^ ".ml")))));
      "every rotating field must accept the caller" >:: (fun () ->
        let source = input_file (example_path "caller_cyclic_value" ^ ".gadt") in
        assert_rejects "the second field violates the next guard" Num_abduction
          (source ^ "\nlet wrong : Branch (0,3,1/4) = both"));
      "a cyclic or late constructor cannot justify an index guard" >:: (fun () ->
        let code = input_file (example_path "constructor_value_bounds" ^ ".gadt") in
        assert_rejects "the cyclic tower can have a negative index" Num_abduction
          (code ^ "\nlet bad = use observed (-1)");
        let late = code ^ "\ndatacons Owed : Cargo (-1)\n" in
        ignore (infer_source (late ^ "let ok = closes_cycle observed"));
        assert_rejects "every constructor of Cargo must justify the weakened guard" Num_abduction
          (late ^ "let bad = unpack Owed"));
      run_example
        ~description:"GADT match result indices refine inside the branches"
        ~full_annot:true "compare_term_indices";
      test_case
        ~description:"repeating a supplier preserves the other upper bound"
        "choice_arms";
      test_case
        ~description:"one witness for three equal result indices"
        "equal_triple";
      test_case
        ~description:"separate existential indices after the first unequal pair"
        "separating_pair";
      "an equality client needs a shared result index" >:: (fun () ->
        let program step =
          "datatype Nat\ndatacons Z : Nat\ndatacons S : Nat ⟶ Nat\n" ^
          "external let equal : ∀i. (Integer i, Integer i) → Bool = \"fun (x,y) -> x=y\"\n" ^
          "let rec pair = efunction Z -> (0,0) | S t -> let (x,y) = pair t in " ^ step ^
          "\nlet seen = let xy = pair (S (S Z)) in equal xy" in
        ignore (infer_source (program "(y+1,x+1)"));
        (* At the default of ten backtracking steps the abduction stops on
           its budget before it refutes the client. *)
        let old_fail = !SearchConfig.num_abd_fail_timeout_count in
        SearchConfig.num_abd_fail_timeout_count := 100;
        Fun.protect ~finally:(fun () -> SearchConfig.num_abd_fail_timeout_count := old_fail) (fun () ->
            assert_rejects "the second successor returns (1,2)" Num_abduction
              (program "(1,x+1)")));
      "a scaled index can become an independent witness" >:: (fun () ->
        let code = "datatype Nat\ndatacons Z : Nat\ndatacons S : Nat ⟶ Nat\n" ^
          "datatype Seed\ndatacons V : ∀i. Integer i ⟶ Seed\n" ^
          "external let seed : Seed = \"V 1\"\n" ^
          "external let band : ∀i,j[2 i≤j]. (Integer i, Integer j) → Bool = \"fun _ -> true\"\n" ^
          "let rec pair = efunction Z -> let V z = seed in (z,2*z) " ^
          "| S t -> let (x,y) = pair t in (x,y+1)\n" in
        ignore (infer_source (code ^ "let seen = let xy = pair (S Z) in band xy")));
      "partial annotations can infer stronger guards" >:: (fun () ->
        let code = "external let positive : ∀i[1≤i]. Integer i → Integer i = \"fun x -> x\"\n" ^
          "let f : ∀i[_]. Integer i → Integer i = fun x -> positive x\n" in
        ignore (infer_source (code ^ "let ok = f 1"));
        assert_rejects "the inferred guard must reach the caller" Num_abduction
          (code ^ "let bad = f 0"));
      "candidate exhaustion stops a first numeric abduction search" >:: (fun () ->
        let code = "external let positive : ∀i[1≤i]. Integer i → Integer i = \"fun x -> x\"\n" ^
          "let f : ∀i[_]. Integer i → Integer i = fun x -> positive x\nlet ok = f 1" in
        ignore (infer_source code);
        let saved = !SearchConfig.num_abd_candidates_count and exhausted = !Defs.num_abd_candidates_flag in
        SearchConfig.num_abd_candidates_count := 0;
        Fun.protect ~finally:(fun () ->
            SearchConfig.num_abd_candidates_count := saved;
            Defs.num_abd_candidates_flag := exhausted) (fun () ->
            assert_rejects "the stronger guard needs a candidate" Num_budget code;
            assert_bool "the candidate budget ran out" !Defs.num_abd_candidates_flag;
            assert_bool "the step budget is separate" (not !Defs.num_abd_timeout_flag)));
      "a negative control fails on a typo and on the wrong reason" >:: (fun () ->
        let code = "external let positive : ∀i[1≤i]. Integer i → Integer i = \"fun x -> x\"\n" ^
          "let f : ∀i[1≤i]. Integer i → Integer i = fun x -> positive x\n" in
        let fails expected source =
          match assert_rejects "control" expected source with
          | () -> false
          | exception OUnitTest.OUnit_failure _ -> true in
        assert_bool "an undefined name is not a failed abduction"
          (fails Num_abduction (code ^ "let bad = g 0"));
        assert_bool "a failed abduction is not a type mismatch"
          (fails Type_mismatch (code ^ "let bad = f 0"));
        assert_rejects "the typo is a scope error" (Source "Undefined variable")
          (code ^ "let bad = g 0"));
      "a rejection mismatch reports both classes and the exception" >:: (fun () ->
        let saved = !Defs.num_abd_timeout_flag in
        let message = "numerical abduction failed" in
        let mismatch = Fun.protect
            ~finally:(fun () -> Defs.num_abd_timeout_flag := saved) (fun () ->
              Defs.num_abd_timeout_flag := true;
              match assert_rejected "control" Num_abduction (fun () ->
                  raise (Terms.NoAnswer (Defs.Num_sort, message, None, Defs.dummy_loc))) with
              | () -> assert_failure "the control must fail on a budget stop"
              | exception OUnitTest.OUnit_failure msg -> msg) in
        assert_bool mismatch
          (contains mismatch "expected a failed numeric abduction, got an exhausted numeric abduction");
        assert_bool mismatch (contains mismatch message));
      "a source rejection mismatch prints the diagnostic once" >:: (fun () ->
        let diagnostic = "Undefined variable missing\nCheck the name of the binding." in
        match assert_rejected "control" Type_mismatch (fun () ->
            raise (Defs.Report_toplevel (diagnostic, None))) with
        | () -> assert_failure "the control must fail on a source error"
        | exception OUnitTest.OUnit_failure msg ->
          assert_equal ~printer:Fun.id
            ("control: expected a type mismatch, got a source error\n" ^ diagnostic)
            msg);
      "hidden constructor indices have a joint witness at the call" >:: (fun () ->
        let code = "datatype Gate : num * num\n" ^
          "datacons Bad : ∀x,y[min|max(x,y)]. Gate (x,y)\n" in
        let call guard = code ^ "external let require : ∀x,y[" ^ guard ^
          "]. Gate (x,y) → Bool = \"fun _ -> true\"\nlet result = require Bad" in
        ignore (infer_source (call "x≤-1 ∧ y≤0"));
        assert_rejects "max(x,y)=0 excludes two strictly negative arguments" Num_contradiction
          (call "x≤-1 ∧ y≤-1");
        let f = code ^ "datacons Live : Gate ((-1/2),(-1/3))\n" ^
          "let accept = function Live -> True | Bad -> assert false\n" in
        ignore (infer_source (f ^ "let ok = accept Live"));
        assert_rejects "the inferred domain must exclude the erased branch at use" Num_contradiction
          (f ^ "let bad = accept Bad"));
      "split cases of one premise cannot discard each other" >:: (fun () ->
        let code premise guard = "datatype Pair : int * int\n" ^
          "datacons P : ∀i,j,n[" ^ premise ^ "]. " ^
          "Integer n * Integer i ⟶ Pair (i,j)\n" ^
          "external let lt : ∀i,j[" ^ guard ^ "]. Integer i → Integer j → Bool = " ^
          "\"fun _ _ -> true\"\n" ^
          "let rec f = function P (x, a) -> lt x a\n" in
        (* The weak bounds already force n = i = j before splitting. *)
        let tied = code "n = max (i,j) ∧ n = min (i,j)" in
        let _, annot = infer_source (tied "i ≤ j") in
        let printed = Format.asprintf "%a" Terms.pr_signature annot in
        assert_bool printed
          (contains printed "∀i, n[i = n].Integer i * Integer i ⟶ Pair (i, n)");
        assert_rejects "the premise forces x = a, so x + 1 ≤ a fails"
          Num_abduction (tied "i + 1 ≤ j");
        (* Both arms force n = i, but the weak bounds only give i ≤ n.
           Each case contradicts the other's conclusion. Discarding both
           must still leave the call to [lt] checked. *)
        assert_rejects "both choices force x = a"
          Num_contradiction (code "n = max (i, 2 i + -n)" "i + 1 ≤ j"));
      run_example
        ~description:"a satisfiable split premise keeps its branch"
        "extremum_split_live";
      "#89: repeated affine result indices print an equality" >:: (fun () ->
        let _, annot = infer_source {|
datatype Pair : num * num
datacons P : ∀x,y,z[2 y = 3 x ∧ y = max (y,z) ∧ y = min (y,z)]. Pair (y,z)
|} in
        let printed = Format.asprintf "%a" Terms.pr_signature annot in
        assert_bool printed (contains printed "Pair ((3/2) x," && contains printed "(3/2) x =");
        Terms.reset_state ();
        ignore (InvarGenT.parse (Lexing.from_string printed)));
      "#89: order packages print order variable names" >:: (fun () ->
        let _, annot = infer_source {|
datatype Order : order
datatype Choice
datacons Left : ∀o. Order o ⟶ Choice
datacons Right : ∀o. Order o ⟶ Choice
let pick = efunction
  | Left x -> x
  | Right y -> y
|} in
        InvarGenT.check_annotated annot;
        let printed = Format.asprintf "%a" Terms.pr_signature annot in
        assert_bool printed (contains printed "Choice → ∃o.Order o"));
      run_example
        ~description:"#126: keep_discarded_retry recovers mutually discarded split extremum cases"
        "kept_discarded_retry";
      "#80: abd_branches retries with discarded cases kept under default flags" >:: (fun () ->
        let source = input_file (example_path "kept_discarded_retry" ^ ".gadt") in
        let _, reached =
          TestFixtures.reached_during (fun () -> ignore (infer_source source)) in
        assert_bool "keep_discarded_retry should be reached"
          (List.memq Strategy.keep_discarded_retry reached);
        assert_rejects "k = 1 is outside the inferred domain"
          Num_abduction (source ^ "\nlet bad = f (Left CA) M 1 0"));
      "recursive uses satisfy the written guard" >:: (fun () ->
        let code = "let rec f : ∀i[1≤i]. Integer i → Integer 0 = fun x -> " in
        ignore (infer_source (code ^ "f (x+1)"));
        assert_rejects "a recursive call at zero is outside the declared domain" Num_abduction
          (code ^ "f 0");
        assert_rejects "decrement eventually leaves the declared domain" Num_abduction
          (code ^ "f (x+ -1)"));
      "#78: recursive guard refutation" >:: (fun () ->
        let code = "let rec f : ∀i[1≤i]. Integer i → Integer 0 = fun x -> " in
        with_iterations 40 (fun () ->
          assert_rejects "raising the iteration budget still refutes the decrement" Num_abduction
            (code ^ "f (x+ -1)"));
        assert_rejects "decrement by two leaves the declared domain" Num_abduction
          (code ^ "f (x+ -2)");
        assert_rejects "a when guard already implied by the precondition still refutes" Num_abduction
          (code ^ "match x with n when 0 <= n -> f (n + -1) | _ -> 0");
        ignore (infer_source
          (code ^ "match x with n when 2 <= n -> f (n + -1) | _ -> 0\nlet ok = f 3"));
        assert_rejects "increment leaves an upper bound" Num_abduction
          "let rec f : ∀i[i≤10]. Integer i → Integer 0 = fun x -> f (x + 1)";
        assert_rejects "a two-step swap decreases the sum below its lower bound" Num_abduction
          "let rec f : ∀i,j[1≤i ∧ 1≤j]. Integer i → Integer j → Integer 0 = fun x y -> f y (x + -1)";
        ignore (infer_source
          "let rec f : ∀i,j[1≤i ∧ -1≤j ∧ _]. Integer i → Integer j → Integer 0 = fun x y -> f (x + y) y");
        assert_rejects "a strictly negative step leaves the lower bound" Num_abduction
          "let rec f : ∀i,j[1≤i ∧ j≤-1]. Integer i → Integer j → Integer 0 = fun x y -> f (x + y) y";
        ignore (infer_source
          "let rec f : ∀i,k[1≤k ∧ k≤i]. Integer i → Integer 0 = fun x -> f (x + 1)");
        assert_rejects "guard-only indices still refute the decrement" Num_abduction
          "let rec f : ∀i,k[1≤k ∧ k≤i]. Integer i → Integer 0 = fun x -> f (x + -1)";
        assert_rejects "pattern-bound constructor index still refutes the decrement" Num_budget
          ("datatype Box : int\ndatacons Wrap : ∀n. Integer n ⟶ Box n\n" ^
           "let rec f : ∀i[1≤i]. Box i → Integer 0 = function Wrap x -> f (Wrap (x + -1))");
        ignore (infer_source
          ("external let pos : ∀i[1≤i]. Integer i → Bool = \"fun _ -> true\"\n" ^
           "let rec f = fun x y -> let _ = pos y in f (x + -1) 1"));
        let helper_src =
          "external let lower : ∀i[1≤i]. Integer i → Integer i = \"fun i -> i\"\n" ^
          "let rec f = fun x -> f (lower x + -1)" in
        (match infer_source helper_src with
         | _ -> assert_failure "expected helper-guarded decrement to be rejected"
         | exception (Terms.Contradiction (Defs.Num_sort, _, _, loc) as exn) ->
           let shown = Terms.pr_to_str Terms.pr_exception exn in
           assert_bool ("expected recursive occurrence line 2 as primary span, got:\n" ^ shown)
             (loc.Defs.beg_pos.Lexing.pos_lnum = 2 &&
              loc.Defs.beg_pos.Lexing.pos_cnum - loc.Defs.beg_pos.Lexing.pos_bol = 21);
           assert_bool ("expected helper guard provenance note, got:\n" ^ shown)
             (contains shown "Callee guard originates here")
         | exception exn ->
           assert_failure ("expected numeric contradiction, got " ^
                           Terms.pr_to_str Terms.pr_exception exn)));
      "written existential checks each returning branch" >:: (fun () ->
        let code = "datatype Nat\ndatacons Z : Nat\ndatacons S : Nat ⟶ Nat\n" ^
          "let f : Nat → ∃n[1≤n]. Integer n = efunction Z -> 1 | S _ -> " in
        ignore (infer_source (code ^ "2"));
        assert_rejects "zero does not inhabit the annotated package" Num_abduction
          (code ^ "0"));
      test_case
        ~description:"partial annotation for both symbolic floor shifts"
        "symbolic_floor_hint";
      run_example
        ~description:"#93: a min requirement projects onto the parameter"
        "exported_min_precondition";
      "#93: an alias preserves the projected precondition" >:: (fun () ->
        assert_scheme ~check:true "∀n[n ≤ 0]. Integer n → Bool" "f"
          (need_min ^ "external let id : ∀i,j[i = j]. Integer i → Integer j = \"fun i -> i\"\n" ^
           "let f = fun s -> need (id s)\nlet good = f 0"));
      run_example
        ~description:"#77: the written precondition admits the min requirement"
        "written_precondition";
      run_example
        ~description:"#77: the linear control keeps the same precondition"
        "written_precondition_linear";
      run_example
        ~description:"#388: a written pattern precondition discharges the RHS requirement"
        "pattern_written_precondition";
      "#388: a pattern binding may specialize its written index" >:: (fun () ->
        let sigs, annot = infer_source
            "let (a, b) : ∀n[_]. (Integer n, Integer n) = (7, 7)" in
        List.iter (fun x ->
            let actual = Format.asprintf "%a" Terms.pr_typscheme (List.assoc x sigs) in
            assert_bool (x ^ " : " ^ actual)
              (signature_tokens "Integer 7" = signature_tokens actual))
          ["a"; "b"];
        check_and_run annot;
        let source = input_file (example_path "pattern_written_precondition" ^ ".gadt") in
        assert_scheme ~check:true "Integer 0" "n"
          (replace_all source ~sub:"let A n : ∀k[k = 0]" ~by:"let A n : ∀k[k ≤ 0 ∧ _]"));
      "#388: a written guard follows the fields of a tuple" >:: (fun () ->
        assert_scheme ~check:true "∀n[0 ≤ n]. Integer n" "a" {|
external let mk_nat : ∀n[0 ≤ n]. Integer n = "3"
let (a, b) : ∀n[0 ≤ n]. (Integer n, Integer n) = (mk_nat, mk_nat)
|});
      "#388: a pattern binding needs an inhabited domain" >:: (fun () ->
        let source = input_file (example_path "pattern_written_precondition" ^ ".gadt") in
        assert_rejects "the pair requires index zero at index one" Num_abduction
          (source ^ "\nlet (a, b) : ∀k[k = 1]. (T k, T k) = (mk_zero_val, mk_zero_val)");
        assert_rejects "A is unreachable at a positive index" Unreachable_arm
          (source ^ {|
external let mk_pos_val : ∀k[1 ≤ k]. T k = "B 1"
let A p : ∀k[1 ≤ k]. T k = mk_pos_val
|}));
      "#388: a field keeps a bound through another written index" >:: (fun () ->
        let source = {|
let (f, b) : ∀n,k[n ≤ k ∧ k ≤ 0]. ((Integer n → Bool), Bool) = ((fun x -> True), True)
|} in
        let _, annot = infer_source (source ^ "let ok = f 0") in
        check_and_run annot;
        assert_rejects "one exceeds the bound through k" Num_abduction
          (source ^ "let outside = f 1"));
      "#388: a written equality fixes the fields of a non-value" >:: (fun () ->
        assert_scheme ~check:true "Integer 0" "a" {|
external let make : Bool → (Integer 0, Integer 0) = "fun _ -> (0, 0)"
let (a, b) : ∀k[k = 0]. (Integer k, Integer k) = make True
|});
      "#77: a caller must prove the written precondition" >:: (fun () ->
        let source = input_file (example_path "written_precondition" ^ ".gadt") in
        assert_rejects "one is outside the declared domain" Num_abduction
          (source ^ "\nlet outside = f 1"));
      "#129: the written precondition admits the min requirement in let rec" >:: (fun () ->
        Strategy.without ["export_precondition"] (fun () ->
            assert_scheme ~check:true "∀n[n ≤ 0]. Integer n → Bool" "f"
              (need_min ^ "let rec f : ∀n[n ≤ 0]. Integer n → Bool = fun s -> need s\n" ^
               "let at_boundary = f 0")));
      run_example
        ~description:"#192/#181: recursive written precondition fixture passes"
        ~nodeadcode:false "separate_precondition";
      "#181: written body premise reaches hidden-index check without repeating item search" >:: (fun () ->
        let check_single_solve ?(nodeadcode=true) source =
          let written_calls = ref 0 in
          let solver ?written ?rigid_params ~uses_pos_assertions ~new_ex_types ~preserve cn =
            (match written, rigid_params with
             | Some _, _ -> incr written_calls
             | None, Some rp when not (Defs.VarSet.is_empty rp) -> incr written_calls
             | _ -> ());
            selected_solve [] ?written ?rigid_params ~uses_pos_assertions ~new_ex_types ~preserve cn in
          with_nodeadcode nodeadcode (fun () ->
              Strategy.without ["export_precondition"] (fun () ->
                  Terms.reset_state ();
                  Infer.reset_state ();
                  let program = InvarGenT.parse (Lexing.from_string source) in
                  let _, annot = infer_program ~solver program in
                  check_and_run annot;
                  assert_equal ~msg:"expected one solver call for the written recursive item"
                    ~printer:string_of_int 1 !written_calls);
              (* Default strategies should also solve in one call without reaching export_precondition. *)
              written_calls := 0;
              Strategy.without [] (fun () ->
                  Terms.reset_state ();
                  Infer.reset_state ();
                  let program = InvarGenT.parse (Lexing.from_string source) in
                  let _, annot = infer_program ~solver program in
                  InvarGenT.check_annotated annot;
                  assert_equal ~msg:"expected one solver call under default strategies"
                    ~printer:string_of_int 1 !written_calls;
                  assert_bool "export_precondition should not be reached by default"
                    (not (List.memq Strategy.export_precondition (Strategy.reached ()))))) in
        check_single_solve ~nodeadcode:false
          (input_file (example_path "separate_precondition" ^ ".gadt"));
        check_single_solve
          (need_min ^ "let rec f : ∀n[n ≤ 0]. Integer n → Bool = fun s -> need s\n" ^
           "let at_boundary = f 0");
        check_single_solve
          ("external let need2 : ∀i,j,k[min(k, i + j) ≤ 0 ∧ 1 ≤ k]. Integer i → Integer j → Bool = " ^
           "\"fun i j -> assert (i + j <= 0); true\"\n" ^
           "let rec f : ∀n,m[n ≤ 0]. Integer n → Integer m → Bool = fun x y -> " ^
           "if y <= 0 then need2 x y else True\nlet ok = f -1 0");
        check_single_solve ~nodeadcode:false
          (need_min ^ "let rec f : ∀n,k[n ≤ k ∧ k ≤ 0]. Integer n → Bool = fun s -> " ^
           "let _ = if s <= -1 then f (s + 1) else if s <= 0 then True else False in need s\n" ^
           "let at_boundary = f -1");
        check_single_solve ~nodeadcode:false
          (need_min ^ "let rec f : ∀n[min(n, 1) ≤ 0]. Integer n → Bool = fun s -> " ^
           "let _ = if s <= -1 then f (s + 1) else if s <= 0 then True else False in need s\n" ^
           "let at_boundary = f -1");
        (* Disconnected guard-only extrema are dropped from admission so
           independent written min/max constraints do not expand projection. *)
        let many_extrema =
          let vars = List.init 6 (fun i -> Printf.sprintf "k%d, m%d" i i) in
          let atoms = List.init 6 (fun i -> Printf.sprintf "min(k%d, m%d) ≤ 0" i i) in
          need_min ^ "let rec f : ∀n, " ^ String.concat ", " vars ^
          "[n ≤ 0 ∧ " ^ String.concat " ∧ " atoms ^ "]. Integer n → Bool = fun s -> need s\n" ^
          "let at_boundary = f 0" in
        check_single_solve many_extrema);
      "#181: partial written extremum still strengthens and rejects without export" >:: (fun () ->
        let source =
          need_min ^ "let rec f : ∀n[min(n, 2) ≤ 1 ∧ _]. Integer n → Bool = fun s -> " ^
          "let _ = if s <= -1 then f (s + 1) else if s <= 1 then True else False in need s\n" ^
          "let at_boundary = f -1" in
        let saved = !Defs.nodeadcode in
        Defs.nodeadcode := false;
        Fun.protect ~finally:(fun () -> Defs.nodeadcode := saved) (fun () ->
            Strategy.without [] (fun () ->
                assert_scheme ~check:true "∀n[n ≤ 0]. Integer n → Bool" "f" source);
            Strategy.without ["export_precondition"] (fun () ->
                assert_rejects "weak written extremum does not cover n = 1" Hidden_extremum source;
                assert_bool "disabled export_precondition must stay unreached"
                  (not (List.memq Strategy.export_precondition (Strategy.reached ()))))));
      "#181: written-guard component drop and extremum budget fallback" >:: (fun () ->
        (* Solve an unannotated body against a synthetic written guard so
           [relevant_written] is exercised past [hidden_extremum_budget = 12]
           without abduction first hitting its own row limit on those atoms. *)
        let run_with_written pre =
          Terms.reset_state ();
          Infer.reset_state ();
          let source = need_min ^ "let rec f = fun s -> need s" in
          let prog = Infer.normalize_program (InvarGenT.parse (Lexing.from_string source)) in
          let new_ex_types, preserve, cn = Infer.infer_prog_mockup prog in
          let q_ops, cn = Infer.prenexize cn in
          let exty_res, brs = Infer.normalize q_ops cn in
          let brs = Infer.simplify preserve q_ops brs in
          let n = Defs.VNam (Defs.Int_sort, "wn") in
          let ty = Terms.Fun (Terms.TCons (Terms.CNam "Integer", [Terms.num (NumDefs.Lin (1, 1, n))]),
                              Terms.TCons (Terms.CNam "Bool", [])) in
          let chi_id = 1 in
          Strategy.without ["export_precondition"] (fun () ->
              ignore (SearchReplays.solve ~written:(chi_id, ty, pre)
                        ~uses_pos_assertions:false q_ops new_ex_types exty_res brs)) in
        let loc = Defs.dummy_loc in
        let n = NumDefs.Lin (1, 1, Defs.VNam (Defs.Int_sort, "wn")) in
        let kv i = NumDefs.Lin (1, 1, Defs.VNam (Defs.Int_sort, Printf.sprintf "wk%d" i)) in
        let mv i = NumDefs.Lin (1, 1, Defs.VNam (Defs.Int_sort, Printf.sprintf "wm%d" i)) in
        let c0 = NumDefs.Cst (0, 1) and c1 = NumDefs.Cst (1, 1) in
        let atom a = Terms.A (Terms.Num_atom a) in
        let leq a b = atom (NumDefs.Leq (a, b, loc)) in
        let min_le0 a b = atom (NumDefs.Subopti (a, b, loc)) in
        (* 2 connected extrema (<= 12) cover need s without a linear n <= 0 atom. *)
        run_with_written [leq c1 (kv 0); min_le0 n (kv 0); min_le0 n (kv 1)];
        (* 13 connected extrema (> 12) trigger the linear fallback, so without n <= 0
           the hidden-index check conservatively refuses. *)
        let conn13 = List.init 13 (fun i -> min_le0 n (kv i)) in
        assert_rejected "13 connected written extrema fall back to linear bounds"
          Hidden_extremum (fun () -> run_with_written (leq c1 (kv 0) :: conn13));
        (* With linear n <= 0 alongside the 13 connected extrema, the linear fallback
           keeps n <= 0 and still accepts. *)
        run_with_written (leq n c0 :: conn13);
        (* 15 disconnected guard-only extrema are dropped before the budget check
           and before projection, leaving only n <= 0. *)
        let disc15 = List.init 15 (fun i -> min_le0 (kv i) (mv i)) in
        run_with_written (leq n c0 :: disc15));
      "#129: preserve indices that occur only in the written guard" >:: (fun () ->
        assert_scheme ~check:true "∀k,n[n ≤ k ∧ k ≤ 0]. Integer n → Bool" "f"
          (need_min ^ "let rec f : ∀n,k[n ≤ k ∧ k ≤ 0]. Integer n → Bool = fun s -> need s\n" ^
           "let at_boundary = f 0"));
      "#129: partial recursive annotations can gain a stronger precondition" >:: (fun () ->
        assert_scheme ~check:true "∀n[n ≤ 0]. Integer n → Bool" "f"
          (need_min ^ "let rec f : ∀n[n ≤ 1 ∧ _]. Integer n → Bool = fun s -> need s\n" ^
           "let at_boundary = f 0"));
      "#129: a recursive call proves the guard at its own instance" >:: (fun () ->
        let body arg = need_min ^
          "let rec f : ∀n[n ≤ 0]. Integer n → Bool = fun s -> if s <= -1 then f " ^
          arg ^ " else need s" in
        assert_scheme ~check:true "∀n[n ≤ 0]. Integer n → Bool" "f"
          (body "(s + 1)" ^ "\nlet inside = f -2");
        let source = body "1" in
        let text (start, stop) =
          String.sub source start.Lexing.pos_cnum (stop.Lexing.pos_cnum - start.Lexing.pos_cnum) in
        match infer_source source with
        | _ -> assert_failure "the recursive call must prove 1 ≤ 0"
        | exception (Terms.NoAnswer (Defs.Num_sort, "numerical abduction failed", _, loc) as exn) ->
          assert_bool (Terms.pr_to_str Terms.pr_exception exn)
            (List.exists (function
                 | call, Some guard -> text call = "f 1" && text guard = "n ≤ 0"
                 | _, None -> false) loc.Defs.call_guards));
      "#77: solve the written constraints before publishing the type" >:: (fun () ->
        let schemes, annot = infer_source
            ("let equal : ∀a[a = Bool]. a = True\n" ^
             "let ground : ∀n[min(0, 1) ≤ 0]. Bool = True") in
        InvarGenT.check_annotated annot;
        List.iter (fun name ->
            assert_equal ~printer:(fun s -> s) "Bool"
              (Terms.pr_to_str Terms.pr_typscheme (List.assoc name schemes)))
          ["equal"; "ground"];
        assert_rejects "neither arm of the min requirement holds" Num_contradiction
          ("let f : ∀n[0 ≤ n ∧ n ≤ 1 ∧ min(1 + n, 2 + -n) ≤ 1/2]. Integer n → Bool = " ^
           "fun s -> True"));
      "#130: skip value-pattern trials when the written guard covers the domain" >::: (
        let packet =
          "datatype Packet : int\n" ^
          "datacons Pack : ∀n[0 ≤ n]. Integer n ⟶ Packet n\n" ^
          "external let use : ∀n[n ≤ 5]. Packet n → Bool = \"fun _ -> true\"\n" in
        let rpacket =
          "datatype RPacket : num\n" ^
          "datacons RPack : ∀x[0 ≤ x]. Num x ⟶ RPacket x\n" ^
          "external let ruse : ∀x[x ≤ 5]. RPacket x → Bool = \"fun _ -> true\"\n" in
        let count_solves lines =
          List.length (List.filter (fun line -> contains line "TRACE solve converged") lines) in
        let skipped_case label prefix expected def =
          label >:: (fun () ->
            let ((schemes, annot), lines), reached =
              Strategy.without [] (fun () ->
                  let res = Trace.capture (fun () ->
                      infer_source (prefix ^ def)) in
                  res, List.memq Strategy.value_patterns (Strategy.reached ())) in
            assert_equal ~msg:(label ^ ": expected one solve without a value-pattern retry")
              ~printer:string_of_int 1 (count_solves lines);
            assert_bool (label ^ ": value_patterns should not be consulted") (not reached);
            InvarGenT.check_annotated annot;
            assert_equal ~msg:label ~printer:(fun s -> s) expected
              (Terms.pr_to_str Terms.pr_typscheme (List.assoc "f" schemes))) in
        [
          skipped_case "nonrecursive covered" packet "∀n[n ≤ 5]. Packet n → Bool"
            "let f : ∀n[n ≤ 5]. Packet n → Bool = fun p -> use p";
          skipped_case "recursive covered" packet "∀n[n ≤ 5]. Packet n → Bool"
            "let rec f : ∀n[n ≤ 5]. Packet n → Bool = fun p -> use p";
          skipped_case "repeated written index covered" packet
            "∀n[n ≤ 5]. Packet n → Packet n → Bool"
            "let f : ∀n[n ≤ 5]. Packet n → Packet n → Bool = fun p _ -> use p";
          skipped_case "rational guard-only written index covered" rpacket
            "∀x, y[x ≤ y ∧ y ≤ 5]. RPacket x → Bool"
            "let f : ∀x,y[x ≤ y ∧ y ≤ 5]. RPacket x → Bool = fun p -> ruse p";
          "extremum on a guard-only variable fails closed" >:: (fun () ->
            let ((schemes, annot), lines), reached =
              Strategy.without [] (fun () ->
                  let res = Trace.capture (fun () ->
                      infer_source
                        (rpacket ^
                         "let f : ∀x,y[x ≤ 5 ∧ y = min(0, x) ∧ _]. RPacket x → Bool = fun p -> ruse p")) in
                  res, List.memq Strategy.value_patterns (Strategy.reached ())) in
            assert_bool "extremum on a guard-only variable fails closed to the retry" reached;
            assert_equal ~msg:"expected fail-closed retry" ~printer:string_of_int 2
              (count_solves lines);
            InvarGenT.check_annotated annot;
            assert_equal ~printer:(fun s -> s) "∀x, y[x ≤ 5 ∧ y=min (0, x)]. RPacket x → Bool"
              (Terms.pr_to_str Terms.pr_typscheme (List.assoc "f" schemes)));
          "seven written extrema still skip value-pattern retries (#183)" >:: (fun () ->
            let pairs k = List.init k (fun i ->
                let s = string_of_int (i + 1) in "x" ^ s, "y" ^ s) in
            let mk_def k =
              let ps = pairs k in
              let vars = "x," ^ String.concat "," (List.concat_map (fun (a, b) -> [a; b]) ps) in
              let guard = String.concat " ∧ "
                  ("x ≤ 5" :: List.map (fun (a, b) -> a ^ " = min(0, " ^ b ^ ")") ps) in
              let args = String.concat " → "
                  ("RPacket x" :: List.concat_map (fun (a, b) ->
                       ["RPacket " ^ a; "RPacket " ^ b]) ps) in
              let binders = String.concat " "
                  ("p" :: List.concat_map (fun _ -> ["_"; "_"]) ps) in
              Printf.sprintf "let f : ∀%s[%s]. %s → Bool = fun %s -> ruse p"
                vars guard args binders in
            let ((_, annot7), lines7), reached7 =
              Strategy.without [] (fun () ->
                  let res = Trace.capture (fun () -> infer_source (rpacket ^ mk_def 7)) in
                  res, List.memq Strategy.value_patterns (Strategy.reached ())) in
            assert_equal ~msg:"7 written extrema should skip value_patterns"
              ~printer:string_of_int 1 (count_solves lines7);
            assert_bool "value_patterns should not be consulted for 7 written extrema"
              (not reached7);
            InvarGenT.check_annotated annot7);
          "twelve and thirteen written extrema reject fast with a row-budget diagnosis (#252)" >:: (fun () ->
            let pairs k = List.init k (fun i ->
                let s = string_of_int (i + 1) in "x" ^ s, "y" ^ s) in
            let mk_def k =
              let ps = pairs k in
              let vars = "x," ^ String.concat "," (List.concat_map (fun (a, b) -> [a; b]) ps) in
              let guard = String.concat " ∧ "
                  ("x ≤ 5" :: List.map (fun (a, b) -> a ^ " = min(0, " ^ b ^ ")") ps) in
              let args = String.concat " → "
                  ("RPacket x" :: List.concat_map (fun (a, b) ->
                       ["RPacket " ^ a; "RPacket " ^ b]) ps) in
              let binders = String.concat " "
                  ("p" :: List.concat_map (fun _ -> ["_"; "_"]) ps) in
              Printf.sprintf "let f : ∀%s[%s]. %s → Bool = fun %s -> ruse p"
                vars guard args binders in
            List.iter (fun k ->
                let (), lines = Trace.capture (fun () ->
                    assert_rejected
                      (Printf.sprintf "%d independent written extrema should exhaust the case-split row budget" k)
                      Num_budget (fun () -> ignore (infer_source (rpacket ^ mk_def k)))) in
                assert_bool
                  (Printf.sprintf "expected abd_branches.choices limit trace for k=%d in:\n%s"
                     k (String.concat "\n" lines))
                  (List.exists
                     (String.starts_with ~prefix:"TRACE num_limit check=abd_branches.choices used=0 limit=8192 ")
                     lines))
              [12; 13];
            let _, annot3 = infer_source ~check:true (rpacket ^ mk_def 3) in
            check_and_run annot3);
        ]);
      "#130: keep value-pattern trials when inference narrows the written domain" >:: (fun () ->
        let packet =
          "datatype Packet : int\n" ^
          "datacons Pack : ∀n[0 ≤ n]. Integer n ⟶ Packet n\n" ^
          "external let use : ∀n[0 ≤ n ∧ n ≤ 5]. Packet n → Bool = \"fun _ -> true\"\n" in
        let count_solves lines =
          List.length (List.filter (fun line -> contains line "TRACE solve converged") lines) in
        let check_kept label expected_narrowed def =
          let (schemes, annot), lines =
            Strategy.without [] (fun () ->
                let res = Trace.capture (fun () ->
                    infer_source (packet ^ def)) in
                assert_bool (label ^ ": value_patterns should be consulted")
                  (List.memq Strategy.value_patterns (Strategy.reached ()));
                res) in
          InvarGenT.check_annotated annot;
          (* Rigid solving without χ fails attempt 1 directly and converges once
             on layer 6's value-pattern retry. *)
          assert_equal ~msg:(label ^ ": expected solve count with value_patterns")
            ~printer:string_of_int 1 (count_solves lines);
          assert_equal ~msg:label ~printer:(fun s -> s) "∀n[n ≤ 5]. Packet n → Bool"
            (Terms.pr_to_str Terms.pr_typscheme (List.assoc "f" schemes));
          (* Without [value_patterns], rigid solving without χ refuses directly
             in the solver (since n = -1 violates 0 ≤ n without constructor bounds)
             while default [Contract.refuse] still reports the missing [0 ≤ n]
             (#349, #468); the flexible twin still observes the narrower guard. *)
          Strategy.without ["value_patterns"] (fun () ->
              assert_rigid_refuses ~expected_name:"f" ~expected_atom:"0 ≤ n" (packet ^ def);
              assert_rejected (label ^ ": solver refuses directly without value_patterns")
                Num_abduction
                (fun () ->
                   ignore (infer_source ~check:false ~on_written_schemes:ignore (packet ^ def))));
          let flex_def = replace_all def ~sub:"n ≤ 5" ~by:"n ≤ 5 ∧ _" in
          let (flex_schemes, flex_annot), flex_lines =
            Strategy.without [] (fun () ->
                Trace.capture (fun () -> infer_source (packet ^ flex_def))) in
          InvarGenT.check_annotated flex_annot;
          assert_equal ~msg:(label ^ " flexible: expected initial solve plus value-pattern retry")
            ~printer:string_of_int 2 (count_solves flex_lines);
          assert_equal ~msg:(label ^ " flexible") ~printer:(fun s -> s) "∀n[n ≤ 5]. Packet n → Bool"
            (Terms.pr_to_str Terms.pr_typscheme (List.assoc "f" flex_schemes));
          let narrowed, _ =
            Strategy.without ["value_patterns"] (fun () ->
                infer_source (packet ^ flex_def)) in
          let actual_narrowed = Terms.pr_to_str Terms.pr_typscheme (List.assoc "f" narrowed) in
          assert_bool
            (Printf.sprintf "%s: disabling value_patterns expected %s, got %s"
               label expected_narrowed actual_narrowed)
            (equal_signature_tokens expected_narrowed actual_narrowed) in
        check_kept "nonrecursive narrowed" "∀n[0 ≤ n ∧ n ≤ 5]. Packet n → Bool"
          "let f : ∀n[n ≤ 5]. Packet n → Bool = fun p -> use p";
        check_kept "recursive narrowed" "∀n[n ≤ 5 ∧ 0 ≤ n]. Packet n → Bool"
          "let rec f : ∀n[n ≤ 5]. Packet n → Bool = fun p -> use p");
      "#182: value_patterns is reached only when a pattern trial runs" >::: [
        "on-answer layer stays unreached without applicable constructor bounds" >:: (fun () ->
          let need = "external let need : ∀n[0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n" in
          let box =
            "datatype Box : int\n" ^
            "datacons Mk : ∀n. Integer n ⟶ Box n\n" ^
            "external let use_box : ∀n[0 ≤ n]. Box n → Bool = \"fun _ -> true\"\n" in
          let check_unreached label source expected =
            let (schemes, annot), reached =
              Strategy.without [] (fun () ->
                  let res = infer_source source in
                  res, List.memq Strategy.value_patterns (Strategy.reached ())) in
            assert_bool (label ^ ": value_patterns must stay unreached when no pattern applies")
              (not reached);
            InvarGenT.check_annotated annot;
            assert_equal ~msg:label ~printer:(fun s -> s) expected
              (Terms.pr_to_str Terms.pr_typscheme (List.assoc "f" schemes)) in
          check_unreached "integer parameter" (need ^ "let f = fun x -> need x")
            "∀n[0 ≤ n]. Integer n → Bool";
          check_unreached "unbounded datatype parameter" (box ^ "let f = fun b -> use_box b")
            "∀n[0 ≤ n]. Box n → Bool");
        "on-failure layer stays unreached without applicable constructor bounds" >:: (fun () ->
          let source =
            "let f : ∀n[n ≤ -1]. Integer n → Bool = fun x -> assert false" in
          let reached =
            Strategy.without [] (fun () ->
                assert_rejected "written signature without constructor bounds" Reachable_assert
                  (fun () -> ignore (infer_source ~check:false source));
                List.memq Strategy.value_patterns (Strategy.reached ())) in
          assert_bool "value_patterns must stay unreached on failure when no pattern applies"
            (not reached));
        "on-failure layer marks reached and runs trial when constructor bounds apply" >:: (fun () ->
          let source =
            "datatype Packet : int\n" ^
            "datacons Pack : ∀n[0 ≤ n]. Integer n ⟶ Packet n\n" ^
            "let f : ∀n[n ≤ -1]. Packet n → Bool = fun p -> assert false" in
          let (schemes, annot), reached =
            Strategy.without [] (fun () ->
                let res = infer_source source in
                res, List.memq Strategy.value_patterns (Strategy.reached ())) in
          assert_bool "value_patterns should be reached when failure recovery runs a trial"
            reached;
          InvarGenT.check_annotated annot;
          assert_bool "expected ∀n[n + 1 ≤ 0]. Packet n → Bool"
            (equal_signature_tokens "∀n[n + 1 ≤ 0]. Packet n → Bool"
               (Terms.pr_to_str Terms.pr_typscheme (List.assoc "f" schemes)));
          Strategy.without ["value_patterns"] (fun () ->
              assert_rejected "without value_patterns failure recovery rejects" Reachable_assert
                (fun () -> ignore (infer_source ~check:false source))));
        "disabling value_patterns skips constructor-bound analysis in both layers" >:: (fun () ->
          let weird =
            "datatype Weird : int\n" ^
            "datacons W : ∀n[Bool = Bool]. Integer n ⟶ Weird n\n" in
          let on_answer_src =
            weird ^
            "external let need : ∀n[0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n" ^
            "let f = fun x -> need x" in
          let on_failure_src =
            weird ^
            "let f : ∀n[n ≤ -1]. Integer n → Bool = fun x -> assert false" in
          let observe_bounds run =
            let observed = ref None in
            let observer = Proposer.make_layer
                ~on_enter:(fun p -> observed := Some p; p) [] in
            let result = run observer in
            (match !observed with
             | None -> assert_failure "the observer must see the inference problem"
             | Some p ->
               assert_bool "disabled value_patterns must leave constructor bounds lazy"
                 (not (Infer.problem_value_bounds_computed p)));
            result in
          Strategy.without ["value_patterns"] (fun () ->
              let schemes, annot =
                observe_bounds (fun observer ->
                    infer_source ~extra_layers:[observer] on_answer_src) in
              InvarGenT.check_annotated annot;
              assert_equal ~printer:(fun s -> s) "∀n[0 ≤ n]. Integer n → Bool"
                (Terms.pr_to_str Terms.pr_typscheme (List.assoc "f" schemes));
              observe_bounds (fun observer ->
                  assert_rejected "disabled value_patterns skips constructor bounds on failure"
                    Reachable_assert
                    (fun () ->
                       ignore (infer_source ~check:false ~extra_layers:[observer] on_failure_src)))));
      ];
      "#258: constructor_value_bounds handles concrete-type equalities in constructor guards" >::: [
        "concrete-type equality in constructor guard does not crash enabled value_patterns" >:: (fun () ->
          let weird =
            "datatype Weird : int\n" ^
            "datacons W : ∀n[Bool = Bool]. Integer n ⟶ Weird n\n" in
          let on_answer_src =
            weird ^
            "external let need : ∀n[0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n" ^
            "let f = fun x -> need x" in
          let on_failure_src =
            weird ^
            "let f : ∀n[n ≤ -1]. Integer n → Bool = fun x -> assert false" in
          let overflow_src =
            "datatype Weird : int\n" ^
            "datacons W : ∀n, k, m, l[k = 1000000000 * m ∧ m = 1000000000 * l ∧ l = 1000000000 * n ∧ Bool = Bool]. Integer n ⟶ Weird n\n" ^
            "external let need : ∀n[0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n" ^
            "let f = fun x -> need x" in
          List.iter (fun (label, src) ->
              let (schemes, annot), reached =
                Strategy.without [] (fun () ->
                    let res = infer_source src in
                    res, List.memq Strategy.value_patterns (Strategy.reached ())) in
              assert_bool (label ^ ": value_patterns must stay unreached without bounds")
                (not reached);
              InvarGenT.check_annotated annot;
              assert_equal ~msg:label ~printer:(fun s -> s) "∀n[0 ≤ n]. Integer n → Bool"
                (Terms.pr_to_str Terms.pr_typscheme (List.assoc "f" schemes)))
            ["on-answer concrete equality", on_answer_src;
             "overflow fallback keeps raw concrete equality", overflow_src];
          let reached =
            Strategy.without [] (fun () ->
                assert_rejected "on-failure concrete equality rejects without crashing"
                  Reachable_assert
                  (fun () -> ignore (infer_source ~check:false on_failure_src));
                List.memq Strategy.value_patterns (Strategy.reached ())) in
          assert_bool "on-failure concrete equality: value_patterns must stay unreached"
            (not reached));
        "numeric bounds alongside concrete-type equalities are still derived" >:: (fun () ->
          let check label expected source =
            let (schemes, annot), reached =
              Strategy.without [] (fun () ->
                  let res = infer_source source in
                  res, List.memq Strategy.value_patterns (Strategy.reached ())) in
            assert_bool (label ^ ": value_patterns should be reached") reached;
            InvarGenT.check_annotated annot;
            assert_bool (Printf.sprintf "%s: expected %s, got %s" label expected
                           (Terms.pr_to_str Terms.pr_typscheme (List.assoc "f" schemes)))
              (equal_signature_tokens expected
                 (Terms.pr_to_str Terms.pr_typscheme (List.assoc "f" schemes))) in
          check "explicit bound beside Bool = Bool"
            "∀n[n + 1 ≤ 0]. Weird n → Bool"
            ("datatype Weird : int\n" ^
             "datacons W : ∀n[0 ≤ n ∧ Bool = Bool]. Integer n ⟶ Weird n\n" ^
             "let f : ∀n[n ≤ -1]. Weird n → Bool = fun w -> assert false");
          check "index equality inside concrete-type equality"
            "∀n[n + 1 ≤ 0]. Weird n → Bool"
            ("datatype Weird : int\n" ^
             "datacons W : ∀n, m[Integer n = Integer m ∧ 0 ≤ m]. Integer n ⟶ Weird n\n" ^
             "let f : ∀n[n ≤ -1]. Weird n → Bool = fun w -> assert false");
          check "field type aliased by constructor guard"
            "∀n[n + 1 ≤ 0]. Outer n → Bool"
            ("datatype Box : int\n" ^
             "datacons Mk : ∀n[0 ≤ n]. Integer n ⟶ Box n\n" ^
             "datatype Outer : int\n" ^
             "datacons Wrap : ∀n, a[a = Box n]. a ⟶ Outer n\n" ^
             "let f : ∀n[n ≤ -1]. Outer n → Bool = fun o -> assert false"));
        "polynomial expansion limit in constructor bounds does not abort unrelated inference" >:: (fun () ->
          let vars = List.init 65 (fun i -> Printf.sprintf "n%d" i) in
          let binders = String.concat ", " ("n" :: "a" :: "m" :: vars) in
          let sum = String.concat " + " vars in
          let source =
            "datatype Box : int\n" ^
            "datacons Mk : ∀n[0 ≤ n]. Integer n ⟶ Box n\n" ^
            "datatype Big : int\n" ^
            Printf.sprintf
              "datacons Pack : ∀%s[a = Box (m * m) ∧ m = %s]. a ⟶ Big n\n"
              binders sum ^
            "external let need : ∀n[0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n" ^
            "let f = fun x -> need x" in
          let (schemes, annot), reached =
            Strategy.without [] (fun () ->
                let res = infer_source source in
                res, List.memq Strategy.value_patterns (Strategy.reached ())) in
          assert_bool "unrelated function must not reach value_patterns" (not reached);
          InvarGenT.check_annotated annot;
          assert_equal ~printer:(fun s -> s) "∀n[0 ≤ n]. Integer n → Bool"
            (Terms.pr_to_str Terms.pr_typscheme (List.assoc "f" schemes)));
        "#439: an identity on a product index of two sums" >:: (fun () ->
          let source ?(flex=false) n =
            let xs = List.init n (Printf.sprintf "x%d")
            and ys = List.init n (Printf.sprintf "y%d") in
            let product = Printf.sprintf "(%s) * (%s)"
                (String.concat " + " xs) (String.concat " + " ys) in
            let guard = if flex then "[_]" else "" in
            Printf.sprintf "let rec large : ∀%s%s. Num (%s) → Num (%s) = fun v -> v"
              (String.concat ", " (xs @ ys)) guard product product in
          (* 60 and 64 expand. At 65 the flexible scheme must cancel a
             factored product, while the rigid one keeps its written type. *)
          List.iter (fun n ->
              let schemes_f, annot_f = infer_source (source ~flex:true n) in
              assert_equal ~msg:(Printf.sprintf "%dx%d flex" n n)
                ~printer:(fun s -> s) "∀x. Num x → Num x"
                (Terms.pr_to_str Terms.pr_typscheme (List.assoc "large" schemes_f));
              check_and_run annot_f;
              let _, annot_r = infer_source (source n) in
              check_and_run annot_r)
            [60; 64; 65];
          (* The first factor has 63 * 64 + 1 terms. The other adds 64. *)
          let xs = List.init 63 (Printf.sprintf "x%d")
          and ys = List.init 64 (Printf.sprintf "y%d")
          and ws = List.init 64 (Printf.sprintf "w%d") in
          let sum = String.concat " + " in
          let product = Printf.sprintf "((%s) * (%s) + z) * (%s)"
              (sum xs) (sum ys) (sum ws) in
          let oversized = Printf.sprintf
              "let rec large : ∀%s[_]. Num (%s) → Num (%s) = fun v -> v"
              (String.concat ", " ("z" :: xs @ ys @ ws)) product product in
          match infer_source oversized with
          | exception Defs.Report_toplevel (msg, Some loc)
            when msg = "numerical solving exceeded its expansion limit of 4096 \
                        monomials in the definition of large" ->
            assert_equal ~printer:string_of_int 1 loc.Defs.beg_pos.Lexing.pos_lnum
          | exception Defs.Report_toplevel (msg, _) ->
            assert_failure ("expected the solver's expansion limit at the definition, got: " ^ msg)
          | _ -> assert_failure "expected the solver's expansion limit at the definition");
        "#497: monomial expansion cap reports one typed Expansion cause from NumDefs and NumLogic" >:: (fun () ->
          let xs = List.init 65 (Printf.sprintf "x%d")
          and ys = List.init 65 (Printf.sprintf "y%d") in
          let vars = String.concat ", " (xs @ ys) in
          let prod = Printf.sprintf "(%s) * (%s)"
              (String.concat " + " xs) (String.concat " + " ys) in
          let expected name =
            "numerical solving exceeded its expansion limit of 4096 \
             monomials in the definition of " ^ name in
          let check_located label name line f =
            match f () with
            | exception Defs.Report_toplevel (msg, Some loc) when msg = expected name ->
              assert_equal ~msg:label ~printer:string_of_int line loc.Defs.beg_pos.Lexing.pos_lnum
            | exception Defs.Report_toplevel (msg, _) ->
              assert_failure (label ^ ": expected the expansion limit at the definition, got: " ^ msg)
            | _ -> assert_failure (label ^ ": expected the expansion limit at the definition") in
          (* NumDefs during inference: adding one forces exact sort expansion in
             type abduction on a χ-backed [_] definition after parsing accepts
             the Num index without expanding. *)
          let sum_prod = prod ^ " + 1" in
          let numdefs_infer_src =
            Printf.sprintf "let rec large_sum : ∀%s[_]. Num (%s) → Num (%s) = fun v -> v"
              vars sum_prod sum_prod in
          check_located "NumDefs during inference" "large_sum" 1
            (fun () -> ignore (infer_source numdefs_infer_src));
          (* Constructor normalization and program_declarations locate an
             oversized constructor guard at the constructor, and -holes_json
             still reports the unsolved hole on stdout and the error on stderr. *)
          let guard_vars = List.init 13 (fun i -> Printf.sprintf "n%d" (i + 1)) in
          let binomials = String.concat " * " (List.map (Printf.sprintf "(%s + 1)") guard_vars) in
          let guard_prod = Printf.sprintf "(%s + 1) * (n + 1)" binomials in
          let pack_src =
            "datatype Box : int\n" ^
            Printf.sprintf "datacons Pack : ∀n, %s[0 ≤ %s]. Box n\n"
              (String.concat ", " guard_vars) guard_prod in
          check_located "constructor normalization" "Pack" 2
            (fun () -> ignore (infer_source pack_src));
          let parsed_pack =
            Terms.reset_state ();
            Fun.protect ~finally:Terms.reset_state (fun () ->
                InvarGenT.parse (Lexing.from_string pack_src)) in
          check_located "program_declarations" "Pack" 2
            (fun () -> ignore (Infer.program_declarations
                                 (List.map (fun item -> [], item) parsed_pack)));
          let status, out, err, _ =
            run_hole_cli ~args:["-holes_json"] (pack_src ^ "let x = ?\n") in
          assert_equal ~printer:pr_process_status (Unix.WEXITED 2) status;
          assert_bool ("expected unsolved hole JSON on stdout, got: " ^ out)
            (contains out "\"status\": \"unsolved\"" && not (contains out "expansion limit"));
          assert_bool ("expected located Pack error on stderr, got: " ^ err)
            (contains err (expected "Pack") && contains err "line 2"));
      ];
      "#243: layer 2 marks branch_packages and name_consumed_matches reached only when a rewrite applies" >::: [
        "both strategies stay unreached on retryable failure when neither rewrite applies" >:: (fun () ->
          let failing_src =
            "let f : ∀n[n ≤ -1]. Integer n → Bool = fun x -> assert false" in
          List.iter (fun (label, disabled) ->
              let reached =
                Strategy.without disabled (fun () ->
                    assert_rejected label Reachable_assert
                      (fun () -> ignore (infer_source ~check:false failing_src));
                    Strategy.reached ()) in
              assert_bool (label ^ ": branch_packages must stay unreached when no rewrite applies")
                (not (List.memq Strategy.branch_packages reached));
              assert_bool (label ^ ": name_consumed_matches must stay unreached when no rewrite applies")
                (not (List.memq Strategy.name_consumed_matches reached)))
            ["default failure", []; "all-disabled failure", ["all"]];
          let recovered_src =
            "datatype Packet : int\n" ^
            "datacons Pack : ∀n[0 ≤ n]. Integer n ⟶ Packet n\n" ^
            "let f : ∀n[n ≤ -1]. Packet n → Bool = fun p -> assert false" in
          let (_, annot), reached =
            Strategy.without [] (fun () ->
                let res = infer_source recovered_src in
                res, Strategy.reached ()) in
          InvarGenT.check_annotated annot;
          assert_bool "higher-layer recovery must still reach value_patterns"
            (List.memq Strategy.value_patterns reached);
          assert_bool "branch_packages must stay unreached when attempt 1 fails with no rewrite"
            (not (List.memq Strategy.branch_packages reached));
          assert_bool "name_consumed_matches must stay unreached when attempt 1 fails with no rewrite"
            (not (List.memq Strategy.name_consumed_matches reached)));
        "applicable rewrites still mark reached and run (or report reached when disabled)" >:: (fun () ->
          let packed_src = input_file (example_path "packed_closure" ^ ".gadt") in
          let (_, annot_packed), reached_packed =
            Strategy.without [] (fun () ->
                let res = infer_source packed_src in
                res, Strategy.reached ()) in
          InvarGenT.check_annotated annot_packed;
          assert_bool "branch_packages should be reached on packed_closure"
            (List.memq Strategy.branch_packages reached_packed);
          assert_bool "name_consumed_matches must stay unreached on packed_closure"
            (not (List.memq Strategy.name_consumed_matches reached_packed));
          let reached_packed_off =
            Strategy.without ["branch_packages"] (fun () ->
                assert_rejected "packed_closure without branch_packages" Type_mismatch
                  (fun () -> ignore (infer_source ~check:false packed_src));
                Strategy.reached ()) in
          assert_bool "disabled branch_packages should still report reached when a rewrite applies"
            (List.memq Strategy.branch_packages reached_packed_off);
          assert_bool "name_consumed_matches stays unreached on packed_closure even when branch_packages is off"
            (not (List.memq Strategy.name_consumed_matches reached_packed_off));
          let obs_src = input_file (example_path "observed_coordinate" ^ ".gadt") in
          let (_, annot_obs), reached_obs =
            Strategy.without [] (fun () ->
                let res = infer_source obs_src in
                res, Strategy.reached ()) in
          InvarGenT.check_annotated annot_obs;
          assert_bool "branch_packages should be reached on observed_coordinate"
            (List.memq Strategy.branch_packages reached_obs);
          assert_bool "name_consumed_matches should be reached on observed_coordinate"
            (List.memq Strategy.name_consumed_matches reached_obs);
          let reached_obs_off =
            Strategy.without ["name_consumed_matches"] (fun () ->
                assert_rejected "observed_coordinate without name_consumed_matches" Num_budget
                  (fun () -> ignore (infer_source ~check:false obs_src));
                Strategy.reached ()) in
          assert_bool "disabled name_consumed_matches should still report reached when a rewrite applies"
            (List.memq Strategy.name_consumed_matches reached_obs_off);
          let ncm_only_src =
            "datatype State : int\n" ^
            "datacons A : State 0\n" ^
            "datacons B : State 1\n" ^
            "external let need_neg : ∀i[i ≤ -1]. Integer i → Bool = \"fun _ -> true\"\n" ^
            "let f : ∀i[0 ≤ i]. State i → Bool = fun s -> " ^
            "let t = (match s with A -> 0 | B -> 1) in need_neg t" in
          List.iter (fun (label, disabled) ->
              let reached =
                Strategy.without disabled (fun () ->
                    assert_rejected label Num_budget
                      (fun () -> ignore (infer_source ~check:false ncm_only_src));
                    Strategy.reached ()) in
              assert_bool (label ^ ": branch_packages must stay unreached without existential packages")
                (not (List.memq Strategy.branch_packages reached));
              assert_bool (label ^ ": name_consumed_matches should be reached when a consumed GADT match rewrites")
                (List.memq Strategy.name_consumed_matches reached))
            ["ncm-only default", []; "ncm-only disabled", ["name_consumed_matches"]]);
      ];
      "#319: written_cycle_strat marks cycle_written reached only when written_cycle applies" >::: [
        "non-variable result index leaves cycle_written unreached" >:: (fun () ->
          let const_arg_src =
            "datatype Scale : num\n" ^
            "datacons Grow : ∀z[z≤0]. Scale (2 z+1) ⟶ Scale z\n" ^
            "let rec fixed : Scale (-1) = Grow fixed\n" in
          List.iter (fun (label, disabled) ->
              let (schemes, annot), reached =
                Strategy.without disabled (fun () ->
                    let res = infer_source const_arg_src in
                    res, Strategy.reached ()) in
              InvarGenT.check_annotated annot;
              assert_equal ~msg:label ~printer:(fun s -> s) "Scale -1"
                (Terms.pr_to_str Terms.pr_typscheme (List.assoc "fixed" schemes));
              assert_bool (label ^ ": cycle_written must stay unreached on non-variable index")
                (not (List.memq Strategy.cycle_written reached)))
            ["const-arg default", []; "const-arg disabled", ["cycle_written"]]);
        "repeated result parameter leaves cycle_written unreached" >:: (fun () ->
          let repeated_param_src =
            "datatype Pair : num * num\n" ^
            "datacons Mk : ∀x,y[x≤0 ∧ y≤0]. Pair (x, y) ⟶ Pair (x, y)\n" ^
            "let rec p : ∀x[x≤0]. Pair (x, x) = Mk p\n" in
          let (_, annot_pair), reached_pair =
            Strategy.without [] (fun () ->
                let res = infer_source repeated_param_src in
                res, Strategy.reached ()) in
          InvarGenT.check_annotated annot_pair;
          assert_bool "cycle_written must stay unreached on repeated result parameter"
            (not (List.memq Strategy.cycle_written reached_pair)));
        "non-inductive written domain leaves cycle_written unreached" >:: (fun () ->
          let non_inductive_src =
            "datatype Scale : num\n" ^
            "datacons Grow : ∀z[z≤0]. Scale (2 z+1) ⟶ Scale z\n" ^
            "let rec bad : ∀z[z≤0]. Scale z = Grow bad\n" in
          List.iter (fun (label, disabled) ->
              let reached =
                Strategy.without disabled (fun () ->
                    assert_rejected label Num_abduction
                      (fun () -> ignore (infer_source ~check:false non_inductive_src));
                    Strategy.reached ()) in
              assert_bool (label ^ ": cycle_written must stay unreached when written_cycle fails")
                (not (List.memq Strategy.cycle_written reached)))
            ["non-inductive default", [];
             "non-inductive disabled", ["cycle_written"];
             "non-inductive all-disabled", ["all"]]);
        "applicable written cycles mark cycle_written reached when enabled and leave it unreached when disabled" >:: (fun () ->
          let orbit_src = input_file (example_path "fixed_orbit" ^ ".gadt") in
          let (_, annot_orbit), reached_orbit =
            Strategy.without [] (fun () ->
                let res = infer_source orbit_src in
                res, Strategy.reached ()) in
          InvarGenT.check_annotated annot_orbit;
          assert_bool "cycle_written should be reached on fixed_orbit"
            (List.memq Strategy.cycle_written reached_orbit);
          let reached_orbit_off =
            Strategy.without ["cycle_written"] (fun () ->
                assert_rejected "fixed_orbit without cycle_written" Num_budget
                  (fun () -> ignore (infer_source ~check:false orbit_src));
                Strategy.reached ()) in
          assert_bool "disabled cycle_written must not mark reached on fixed_orbit"
            (not (List.memq Strategy.cycle_written reached_orbit_off));
          let small_src =
            "datatype Scale : num\n" ^
            "datacons Grow : ∀z[z≤0]. Scale (2 z+1) ⟶ Scale z\n" ^
            "let rec forever : ∀z[z≤-1]. Scale z = Grow forever\n" in
          let (_, annot_small), reached_small =
            Strategy.without [] (fun () ->
                let res = infer_source small_src in
                res, Strategy.reached ()) in
          InvarGenT.check_annotated annot_small;
          assert_bool "cycle_written should be reached on inductive written cycle"
            (List.memq Strategy.cycle_written reached_small);
          let (_, annot_small_off), reached_small_off =
            Strategy.without ["cycle_written"] (fun () ->
                let res = infer_source small_src in
                res, Strategy.reached ()) in
          InvarGenT.check_annotated annot_small_off;
          assert_bool "disabled cycle_written must stay unreached on inductive written cycle"
            (not (List.memq Strategy.cycle_written reached_small_off)));
      ];
      "#472: remaining Strategy.on and enabled sites follow the proposal rule" >::: [
        "guard_erasure stays unreached without an opened-package guard or budget stop" >:: (fun () ->
          let cyclic_src = input_file (example_path "caller_cyclic_value" ^ ".gadt") in
          let (_, annot_cyclic), reached_cyclic =
            Strategy.without [] (fun () ->
                let res = infer_source cyclic_src in
                res, Strategy.reached ()) in
          InvarGenT.check_annotated annot_cyclic;
          assert_bool "caller_cyclic_value must not reach guard_erasure"
            (not (List.memq Strategy.guard_erasure reached_cyclic));
          let refutation_unavail_src =
            "external let need : ∀n[0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n" ^
            "let rec f : ∀n[n ≤ -1]. Integer n → Bool = fun n -> need n\n" ^
            "test (f -1)\n" in
          let reached_refut =
            Strategy.without [] (fun () ->
                assert_rejected "unavailable key refutation fails in abduction" Num_abduction
                  (fun () -> ignore (infer_source ~check:false refutation_unavail_src));
                Strategy.reached ()) in
          assert_bool "guard_erasure must stay unreached when refutation is unavailable"
            (not (List.memq Strategy.guard_erasure reached_refut));
          assert_bool "exclude_bands must stay unreached when refutation is unavailable"
            (not (List.memq Strategy.exclude_bands reached_refut));
          (* If the guard budget intervenes during a solve whose candidate later
             aborts with [Proposer.Undecided] (bypassing layer 1's callbacks and
             [on_escape]), [guard_erasure] must still be marked reached. *)
          let guarded_src =
            "let rec f : ∀n[0 ≤ n]. Integer n → Bool = fun n ->\n" ^
            "  match n with\n" ^
            "  | a when a <= -1 -> assert false\n" ^
            "  | _ -> True\n" ^
            "test (f 0)\n" in
          let i_v = Defs.VNam (Defs.Int_sort, "i")
          and j_v = Defs.VNam (Defs.Int_sort, "j")
          and k_v = Defs.VNam (Defs.Int_sort, "k") in
          let vars3 = Defs.vars_of_list [i_v; j_v; k_v] in
          let parse_num s =
            match InvarGenT.parse
                    (Lexing.from_string ("external let p : ∀i,j,k[" ^ s ^ "]. Bool = \"true\"")) with
            | [Terms.PrimVal (_, _, (_, phi, _), _, _)] ->
              List.filter_map (function Terms.A (Terms.Num_atom a) -> Some a | _ -> None) phi
            | _ -> assert_failure "expected parsed numeric formula" in
          let heavy3 = [
            parse_num
              "0≤i ∧ i≤10 ∧ 0≤j ∧ j≤10 ∧ 0≤k ∧ k≤10 \
               ∧ i+j≤15 ∧ i+k≤15 ∧ j+k≤15 ∧ i+j+k≤20 \
               ∧ -1 i+j≤5 ∧ i + -1 j≤5 ∧ -1 i+k≤5 ∧ i + -1 k≤5 \
               ∧ -1 j+k≤5 ∧ j + -1 k≤5",
            Defs.dummy_loc
          ] in
          let live3 = [NumLogic.satisfiable_exn (parse_num "i= -10 ∧ j= -10 ∧ k= -10")] in
          let live_pos = [NumLogic.satisfiable_exn (parse_num "i=1")] in
          let simple = [parse_num "i≤0", Defs.dummy_loc] in
          let solver ?written ?rigid_params ~uses_pos_assertions ~new_ex_types ~preserve cn =
            for _ = 1 to 4 do
              ignore (Invargent_search.NumNeg.separating_guard (SearchWiring.num_env ()) ~variables:vars3 ~live:live3
                        ~forbidden:heavy3 ~fuel:(ref 100)
                        ~accept:(fun forms -> Some forms) Defs.dummy_loc)
            done;
            ignore (Invargent_search.NumNeg.separating_guard (SearchWiring.num_env ()) ~variables:(Defs.VarSet.singleton i_v)
                      ~live:live_pos ~forbidden:simple ~fuel:(ref 100)
                      ~accept:(fun forms -> Some forms) Defs.dummy_loc);
            selected_solve [] ?written ?rigid_params ~uses_pos_assertions ~new_ex_types ~preserve cn in
          let reached_undecided =
            Strategy.without [] (fun () ->
                Terms.reset_state ();
                Infer.reset_state ();
                let prog = Infer.normalize_program (InvarGenT.parse (Lexing.from_string guarded_src)) in
                (match Infer.infer_prog ~check:false
                         ~accept:(fun _ -> Proposer.Undecided Exit) solver prog with
                 | exception Exit -> ()
                 | _ -> assert_failure "expected Undecided Exit to abort inference");
                Strategy.reached ()) in
          assert_bool "guard_erasure must be marked before Proposer.Undecided aborts"
            (List.memq Strategy.guard_erasure reached_undecided));
        "exclude_bands stays unreached when try_keys or key_admission proposes nothing, and marks refutations" >:: (fun () ->
          let try_keys_empty_src =
            "let rec f : ∀n[0 ≤ n]. Integer n → ∃k[0 ≤ k]. Bool =\n" ^
            "  efunction\n" ^
            "  | a ->\n" ^
            "    let x = f a in\n" ^
            "    match a with\n" ^
            "    | b when 0 <= b -> assert false\n" ^
            "    | _ -> True\n" in
          let reached_try =
            Strategy.without [] (fun () ->
                assert_rejected "non-integer package cannot use exclude_bands" Reachable_assert
                  (fun () -> ignore (infer_source ~check:false try_keys_empty_src));
                Strategy.reached ()) in
          assert_bool "guard_erasure should be reached by the opened-package guard"
            (List.memq Strategy.guard_erasure reached_try);
          assert_bool "complement_proofs should be reached before try_keys"
            (List.memq Strategy.complement_proofs reached_try);
          assert_bool "boundary_probes should be reached before try_keys"
            (List.memq Strategy.boundary_probes reached_try);
          assert_bool "exclude_bands must stay unreached when interval_call_key returns []"
            (not (List.memq Strategy.exclude_bands reached_try));
          let two_input_src =
            replace_all (input_file (example_path "two_input_interval" ^ ".gadt"))
              ~sub:"4 i+4 j+1≤k+2]"
              ~by:"4 i+4 j+1≤k+2 ∧ _]" in
          let reached_two =
            Strategy.without [] (fun () ->
                assert_rejected "two_input_interval (flexible) hits guard projection budget"
                  Guard_projection_budget
                  (fun () -> ignore (infer_source ~check:false two_input_src));
                Strategy.reached ()) in
          assert_bool "guard_erasure stays reached when guard budget stops the run"
            (List.memq Strategy.guard_erasure reached_two);
          assert_bool "exclude_bands must stay unreached when key_admission returns Unavailable"
            (not (List.memq Strategy.exclude_bands reached_two));
          let reflected_src = input_file (example_path "reflected_result_key" ^ ".gadt") in
          let reached_reflected =
            Strategy.without [] (fun () ->
                assert_rejected "reflected_result_key is refuted by key_admission"
                  Unavailable_key
                  (fun () -> ignore (infer_source ~check:false reflected_src));
                Strategy.reached ()) in
          assert_bool "guard_erasure should be reached on a key refutation"
            (List.memq Strategy.guard_erasure reached_reflected);
          assert_bool "exclude_bands should be reached on a key refutation"
            (List.memq Strategy.exclude_bands reached_reflected));
        "call_inputs and guardless_callers stay unreached when no caller retry is proposed" >:: (fun () ->
          let src = input_file (example_path "non_pointwise_vary" ^ ".gadt") in
          let reached =
            Strategy.without [] (fun () ->
                assert_rejected "non_pointwise_vary fails in term abduction" Type_abduction
                  (fun () -> ignore (infer_source ~check:false src));
                Strategy.reached ()) in
          assert_bool "call_inputs must stay unreached without callers or samples"
            (not (List.memq Strategy.call_inputs reached));
          assert_bool "guardless_callers must stay unreached without guarded recursive callers"
            (not (List.memq Strategy.guardless_callers reached));
          assert_bool "guard_erasure must stay unreached on non_pointwise_vary"
            (not (List.memq Strategy.guard_erasure reached)));
        "supplier_pass stays unreached when no tighter supplier caps are proposed" >:: (fun () ->
          let src = input_file (example_path "liquid_gauss_harder" ^ ".gadt") in
          let reached =
            Strategy.without [] (fun () ->
                assert_rejected "liquid_gauss_harder fails to converge" Not_converging
                  (fun () -> ignore (infer_source ~check:false src));
                Strategy.reached ()) in
          assert_bool "supplier_pass must stay unreached when converge proposes no caps"
            (not (List.memq Strategy.supplier_pass reached));
          let enabled_peek, reached_peek =
            Strategy.without [] (fun () ->
                let settings = SearchWiring.settings_of_globals () in
                let peeked = settings.Invargent_search.Settings.supplier_pass () in
                peeked, Strategy.reached ()) in
          assert_bool "SearchWiring.settings_of_globals supplier_pass should be true by default"
            enabled_peek;
          assert_bool "SearchWiring supplier_pass hook must peek without marking reached"
            (not (List.memq Strategy.supplier_pass reached_peek));
          let disabled_peek, reached_disabled =
            Strategy.without ["supplier_pass"] (fun () ->
                let settings = SearchWiring.settings_of_globals () in
                let peeked = settings.Invargent_search.Settings.supplier_pass () in
                peeked, Strategy.reached ()) in
          assert_bool "SearchWiring supplier_pass hook should reflect -disable supplier_pass"
            (not disabled_peek);
          assert_bool "disabled SearchWiring supplier_pass hook must not mark reached"
            (not (List.memq Strategy.supplier_pass reached_disabled)));
        "recover_caller stays unreached when neither trimming nor caller recovery changes the answer" >:: (fun () ->
          let src = input_file (example_path "max_capped_climb" ^ ".gadt") in
          let (_, annot), reached =
            Strategy.without [] (fun () ->
                let res = infer_source src in
                res, Strategy.reached ()) in
          InvarGenT.check_annotated annot;
          assert_bool "recover_caller must stay unreached on max_capped_climb"
            (not (List.memq Strategy.recover_caller reached));
          assert_bool "guard_erasure must stay unreached on max_capped_climb"
            (not (List.memq Strategy.guard_erasure reached)));
        "fixed_for_retry stays unreached when no global or local constants are found" >:: (fun () ->
          List.iter (fun fixture ->
              let src = input_file (example_path fixture ^ ".gadt") in
              let (_, annot), reached =
                Strategy.without [] (fun () ->
                    let res = infer_source src in
                    res, Strategy.reached ()) in
              InvarGenT.check_annotated annot;
              assert_bool (fixture ^ ": fixed_for_retry must stay unreached")
                (not (List.memq Strategy.fixed_for_retry reached)))
            ["folded_quadratic_cycle"; "moving_floor_rising_test"]);
        "hidden_witness_bounds stays unreached when witness completion produces no premise" >:: (fun () ->
          let src = input_file (example_path "binomial_heap" ^ ".gadt") in
          let (_, annot), reached =
            Strategy.without [] (fun () ->
                let res = infer_source src in
                res, Strategy.reached ()) in
          InvarGenT.check_annotated annot;
          assert_bool "hidden_witness_bounds must stay unreached on binomial_heap"
            (not (List.memq Strategy.hidden_witness_bounds reached)));
      ];
      "#336: switched-axis rational written cycle replays inside the default row budget" >:: (fun () ->
        let header =
          "datatype Node : num * num * num * num\n" ^
          "datacons Step : ∀x,y,z,w[x+z≤1+w]. Node (3/5 x + -4/5 y,4/5 x + 3/5 y,z,2 w) * Node (x,y,-z,2 w) ⟶ Node (x,y,z,w)\n" ^
          "let rec node : ∀x,y,z,w[" ^
          "1≤w ∧ 1 x + 1 z≤1+1 w ∧ 3/5 x + -4/5 y + 1 z≤1+2 w ∧ 1 x + -1 z≤1+2 w ∧ " ^
          "-7/25 x + -24/25 y + 1 z≤1+4 w ∧ 3/5 x + -4/5 y + -1 z≤1+4 w ∧ " ^
          "-117/125 x + -44/125 y + 1 z≤1+8 w ∧ -7/25 x + -24/25 y + -1 z≤1+8 w ∧ " ^
          "-117/125 x + -44/125 y + -1 z≤1+16 w ∧ -527/625 x + 336/625 y + 1 z≤1+16 w ∧ " ^
          "-527/625 x + 336/625 y + -1 z≤1+32 w ∧ -237/3125 x + 3116/3125 y + 1 z≤1+32 w" ^
          "]. Node (x,y,z,w) = Step (node,node)\n" in
        let ((_, annot), reached), lines =
          Trace.capture (fun () ->
              Strategy.without [] (fun () ->
                  let res = infer_source (header ^ "let start : Node (1,0,1,1) = node\n") in
                  res, Strategy.reached ())) in
        InvarGenT.check_annotated annot;
        assert_bool "cycle_written should verify the switched-axis scheme"
          (List.memq Strategy.cycle_written reached);
        assert_equal ~printer:string_of_int 0
          (List.length (List.filter (starts_with "TRACE num_limit") lines));
        assert_rejected "outside caller (2,0,1,1) must be rejected" Num_abduction
          (fun () -> ignore (infer_source (header ^ "let start : Node (2,0,1,1) = node\n"))));
      run_example
        ~description:"#93: a max requirement projects onto the parameter"
        "exported_max_precondition";
      "#93: min/max requirements on a phantom index" >:: (fun () ->
        let f = "let rec f = fun a -> use a (mk 0)\ntest (f 5)" in
        assert_scheme ~check:true "∀n[n ≤ 5 ∧ 3 ≤ n]. Integer n → Bool" "f"
          (phantom_use ~mk:"k ≤ 5" ~use:"i = max (k, 3)" ^ f);
        assert_scheme ~check:true "∀n[5 ≤ n]. Integer n → Bool" "f"
          (phantom_use ~mk:"5 ≤ k" ~use:"min (k, 7) ≤ i" ^ f));
      "#93: a projection can narrow an inferred guard under a written precondition" >:: (fun () ->
        let body = "let f : ∀n[n ≤ 1 ∧ _]. Integer n → Bool = fun s -> need s\nlet good = f 0" in
        let linear = "external let need : ∀i[i ≤ 0]. Integer i → Bool = \"fun i -> assert (i <= 0); true\"\n" in
        List.iter (fun need ->
            assert_scheme ~check:true
              "∀n[n ≤ 0 ∧ n ≤ 1]. Integer n → Bool" "f" (need ^ body))
          [need_min; linear]);
      "#93: a residual projecting to separated rays is refused" >:: (fun () ->
        assert_rejects "witnesses exist for i ≤ -1 or i ≥ 1/2" Hidden_extremum
          ("external let need : ∀i,k[i ≤ k ∧ k ≤ i + 1/2 ∧ min(k,-k) ≤ -1]. " ^
           "Integer i → Bool = \"fun _ -> true\"\nlet f = fun s -> need s"));
      "#93: an annotated binding exports the surviving cell of its residual" >:: (fun () ->
        assert_scheme ~check:true "∀n[n ≤ (21/4)]. Integer n → Bool" "f"
          ("external let need : ∀i,k[i ≤ k ∧ k ≤ i + 1/2 ∧ min(k + -5,6 + -k) ≤ 0]. " ^
           "Integer i → Bool = \"fun _ -> true\"\n" ^
           "let f : ∀n[n ≤ 21/4]. Integer n → Bool = fun s -> need s\nlet good = f 5"));
      "#131: a written upper bound keeps the witness arm through zero" >:: (fun () ->
        assert_scheme ~check:true
          "∀x[x ≤ 0 ∧ x ≤ (1/4)]. Num x → Bool" "f"
          (bounded_witness "min(y,1 + -y) ≤ 0" "x ≤ 1/4 ∧ _" ^
           "\nexternal let at_zero : Num 0 = \"0.\"\nlet good = f at_zero"));
      "#131: a written upper bound keeps the witness arm through minus one" >:: (fun () ->
        let source = bounded_witness "min(y,-y) ≤ -1" "x ≤ 0 ∧ _" in
        assert_scheme ~check:true
          "∀x[x + 1 ≤ 0 ∧ x ≤ 0]. Num x → Bool" "f"
          (source ^ "\nexternal let minus_one : Num (-1) = \"-1.\"\nlet good = f minus_one");
        assert_rejects "zero is outside the projected domain"
          Num_abduction (source ^ "\nexternal let at_zero : Num 0 = \"0.\"\nlet outside = f at_zero"));
      "#131: a written domain between the witness arms still has no witness" >:: (fun () ->
        assert_rejects "neither arm has a witness under the written bounds"
          Hidden_extremum (bounded_witness "min(y,1 + -y) ≤ 0" "1/8 ≤ x ∧ x ≤ 1/4"));
      "#184: an earlier branch's source extremum keeps the witness arm through zero" >:: (fun () ->
        let source domain =
          "datatype Phantom : num\n" ^
          "external let mk : ∀y[min(y,1 + -y) ≤ 0]. Num 0 → Phantom y = \"fun _ -> Obj.magic 0\"\n" ^
          "external let rel : ∀x,y[x ≤ y ∧ y ≤ x + 1/2]. Num x → Phantom y → Bool = \"fun _ _ -> true\"\n" ^
          "external let zero : Num 0 = \"0.\"\n" ^
          "let f : ∀x[" ^ domain ^ "]. Num x → Bool = fun s -> let p = mk zero in rel s p" in
        assert_scheme ~check:true
          "∀x[x ≤ 0 ∧ x ≤ (1/4)]. Num x → Bool" "f"
          (source "x ≤ 1/4 ∧ _" ^ "\nlet good = f zero");
        assert_rejects "quarter is outside the projected domain"
          Num_abduction
          (source "x ≤ 1/4 ∧ _" ^ "\nexternal let quarter : Num (1/4) = \"0.25\"\nlet outside = f quarter");
        assert_rejects "neither arm has a witness under the written bounds"
          Hidden_extremum (source "1/8 ≤ x ∧ x ≤ 1/4"));
      "#184: an earlier branch's source extremum keeps the witness arm through minus one" >:: (fun () ->
        let source =
          "datatype Phantom : num\n" ^
          "external let mk : ∀y[min(y,-y) ≤ -1]. Num 0 → Phantom y = \"fun _ -> Obj.magic 0\"\n" ^
          "external let rel : ∀x,y[x ≤ y ∧ y ≤ x + 1/2]. Num x → Phantom y → Bool = \"fun _ _ -> true\"\n" ^
          "external let zero : Num 0 = \"0.\"\n" ^
          "let f : ∀x[x ≤ 0 ∧ _]. Num x → Bool = fun s -> let p = mk zero in rel s p" in
        assert_scheme ~check:true
          "∀x[x + 1 ≤ 0 ∧ x ≤ 0]. Num x → Bool" "f"
          (source ^ "\nexternal let minus_one : Num (-1) = \"-1.\"\nlet good = f minus_one");
        assert_rejects "zero is outside the projected domain"
          Num_abduction (source ^ "\nlet outside = f zero"));
      "#184: a later branch's source extremum keeps the witness arm across match arms" >:: (fun () ->
        let source domain =
          "datatype Phantom : num\n" ^
          "datatype Tag : int\n" ^
          "datacons A : Tag 0\n" ^
          "datacons B : ∀n[0 ≤ n ∧ n ≤ 1]. Integer n ⟶ Tag n\n" ^
          "external let mk : ∀y. Num 0 → Phantom y = \"fun _ -> Obj.magic 0\"\n" ^
          "external let rel : ∀x,y[x ≤ y ∧ y ≤ x + 1/2]. Num x → Phantom y → Bool = \"fun _ _ -> true\"\n" ^
          "external let ext : ∀y[min(y,1 + -y) ≤ 0]. Phantom y → Bool = \"fun _ -> true\"\n" ^
          "external let zero : Num 0 = \"0.\"\n" ^
          "let f : ∀n,x[" ^ domain ^ "]. Tag n → Num x → Bool = fun t s ->\n" ^
          "  let p = mk zero in\n" ^
          "  let ok = rel s p in\n" ^
          "  match t with\n" ^
          "  | A -> ok\n" ^
          "  | B k -> ext p" in
        assert_scheme ~check:true
          "∀n, x[x ≤ 0 ∧ x ≤ (1/4)]. Tag n → Num x → Bool" "f"
          (source "x ≤ 1/4 ∧ _" ^ "\nlet good = f (B 0) zero");
        assert_rejects "quarter is outside the projected domain"
          Num_abduction
          (source "x ≤ 1/4 ∧ _" ^ "\nexternal let quarter : Num (1/4) = \"0.25\"\nlet outside = f (B 0) quarter");
        assert_rejects "neither arm has a witness under the written bounds"
          Hidden_extremum (source "1/8 ≤ x ∧ x ≤ 1/4"));
      "#7: a written postcondition the body meets only at some keys" >:: (fun () ->
        with_iterations 4 (fun () ->
          assert_rejects "the result 1 exceeds max (k-1, 1-k) at k = 1"
            Hidden_extremum (written_result ~domain:"0≤k ∧ k≤2"
                               ~post:"m=max(k + -1, 1 + -k) ∧ l≤m" ~result:"1");
          assert_rejects "the result 1 fails only at the key 1/2"
            Hidden_extremum (written_result ~domain:"0≤k ∧ k≤1"
                               ~post:"m=max(2 k + -1, 1 + -2 k) ∧ 0≤l ∧ l≤1 ∧ min(l, 1 + -m)≤0"
                               ~result:"1")));
      "#7: a guard cannot open a postcondition the body breaks" >:: (fun () ->
        with_iterations 4 (fun () ->
          (* The refused residual keeps the arm, which then fails to type. *)
          assert_rejects "the erased arm is reachable at k = 1" Type_mismatch
            (nat ^ "external let observe : ∀i. Integer i → Bool = \"fun v -> v = 0\"\n" ^
             "let rec run : ∀k[0≤k ∧ k≤2]. Nat → ∃l,m[m=max(k + -1, 1 + -k) ∧ l≤m]. Integer l =\n" ^
             "  efunction\n  | Z -> 1\n" ^
             "  | S d -> let prior = run d in\n" ^
             "           (match prior with r when 1 <= r -> True | _ -> 0)\n" ^
             "test (let q = run (S (S Z)) in observe q)")));
      "#7: a residual that forces the precondition cannot erase a sibling arm" >:: (fun () ->
        (* The refused residual keeps the arm, which then fails to type. *)
        assert_rejects "the erased arm is reachable at s = 1" Type_mismatch
          ("external let need : ∀i,k[min(k, i) ≤ 0 ∧ 1 ≤ k]. Integer i → Integer i = \"fun i -> i\"\n" ^
           "let f = fun s -> let y = need s in (match y with m when 1 <= m -> 0 | _ -> True)"));
      "#7: min/max requirements that every admitted parameter meets" >:: (fun () ->
        let accepts source = ignore (infer_source source) in
        accepts (phantom_use ~mk:"k ≤ 5" ~use:"i ≤ max (k, 3)" ^
                 "let rec f : ∀n[n ≤ 3]. Integer n → Bool = fun a -> use a (mk 0)\ntest (f 2)");
        accepts (phantom_use ~mk:"5 ≤ k" ~use:"i ≤ max (k, 3)" ^
                 "let rec f = fun a -> use a (mk 0)");
        accepts ("external let cap : ∀i,k[k = max(i,3)]. Integer i → Integer k = \"fun i -> max i 3\"\n" ^
                 "let g = fun s -> cap s");
        accepts (need_min ^
                 "let f = fun s -> let y = need s in (match s with x when 1 <= x -> assert false | _ -> y)");
        with_iterations 4 (fun () ->
          accepts (written_result ~domain:"0≤k ∧ k≤2"
                     ~post:"m=max(k + -1, 1 + -k) ∧ l≤m" ~result:"0")));
      "#7: the linear controls keep their types" >:: (fun () ->
        let scheme_of name source =
          let sigs, _ = infer_source source in
          Format.asprintf "%a" Terms.pr_typscheme (List.assoc name sigs) in
        let same expected actual =
          assert_bool (Printf.sprintf "expected %s, got %s" expected actual)
            (signature_tokens expected = signature_tokens actual) in
        same "∀n[n ≤ 5]. Integer n → Bool"
          (scheme_of "f" (phantom_use ~mk:"k ≤ 5" ~use:"i ≤ k" ^ "let rec f = fun a -> use a (mk 0)"));
        with_iterations 4 (fun () ->
          same "Nat → ∃l[l ≤ 2 + -1].Integer l"
            (scheme_of "run" (nat ^ "let run : ∀k[0≤k ∧ k≤2 ∧ _]. Nat → ∃l[l≤k + -1]. Integer l =\n" ^
                              "  efunction\n  | Z -> 1\n  | S d -> 1"))));
      "#76: a min/max requirement on a pattern-bound index" >:: (fun () ->
        assert_rejects "Wrap opens an unbounded n, so need x fails at n = 1" Hidden_extremum
          (hidden_wrap ^ need_min ^ "let f = function Wrap x -> need x");
        assert_rejects "the same through an alias of the pattern index" Hidden_extremum
          (hidden_wrap ^ need_min ^
           "external let id : ∀i,j[i = j]. Integer i → Integer j = \"fun i -> i\"\n" ^
           "let f = function Wrap x -> need (id x)");
        assert_rejects "Wrap opens an unbounded n for i ≤ max(k, 3) with k ≤ 5" Hidden_extremum
          (hidden_wrap ^ phantom_max5 ^ "let f = function Wrap x -> use x (mk 0)");
        assert_rejects "n ≤ 1 does not cover need x at n = 1" Hidden_extremum
          (bounded_wrap "n ≤ 1" ^ need_min ^ "let f = function BWrap x -> need x");
        assert_rejects "n ≤ 6 does not cover i ≤ max(k, 3) with k ≤ 5 at n = 6" Hidden_extremum
          (bounded_wrap "n ≤ 6" ^ phantom_max5 ^ "let f = function BWrap x -> use x (mk 0)");
        assert_rejects "0 ≤ x admits x = 1, where need x fails" Hidden_extremum
          (hidden_wrap ^ need_min ^
           "let f = function Wrap x when 0 <= x -> need x | Wrap _ -> False");
        assert_rejects "y = x + 1 with y ≤ 6 fails at y = 6" Hidden_extremum
          (hidden_wrap ^ phantom_max5 ^
           "let f = function Wrap x -> let y = x + 1 in\n" ^
           "  match y with m when m <= 6 -> use m (mk 0) | _ -> False");
        assert_rejects "outer mk 0 with m ≤ 6 fails at m = 6" Hidden_extremum
          (hidden_wrap ^ phantom_max5 ^
           "let f = function Wrap x -> let t = mk 0 in\n" ^
           "  match x with m when m <= 6 -> use m t | _ -> False");
        assert_rejects "n ≤ m with unconstrained parameter m fails at m = n = 1" Hidden_extremum
          ("datatype Box : int\ndatacons BWrap : ∀m, n[n ≤ m]. Integer n ⟶ Box m\n" ^
           need_min ^ "let f = function BWrap x -> need x");
        assert_rejects "two sibling arms under Box (m, Integer n) with m ≤ 6 fail at m = n = 6"
          Hidden_extremum (two_sibling_box "m ≤ 6");
        assert_rejects "an unconstrained opened external existential fails need" Hidden_extremum
          ("external let mk : ∀k. Integer k → ∃n. Integer n = \"fun _ -> 1\"\n" ^
           need_min ^ "let f = fun a -> let x = mk a in need x");
        assert_rejects "an inferred existential bounded by n ≤ 6 fails at n = 6" Hidden_extremum
          (nat ^ "let rec mk_nat = efunction Z -> 6 | S n -> let r = mk_nat n in r + (-1)\n" ^
           phantom_max5 ^ "let f = fun a -> let x = mk_nat a in use x (mk 0)");
        assert_rejects "non-variable let pattern still refuses the dropped extremum" Hidden_extremum
          (hidden_wrap ^ need_min ^ "let (f, g) = ((function Wrap x -> need x), 0)");
        assert_rejects "an unsatisfied pattern extremum cannot hide assert false" Hidden_extremum
          (hidden_wrap ^ need_min ^
           "let f = function Wrap x -> let y = need x in\n" ^
           "  (match x with m when 1 <= m -> assert false | _ -> y)");
        assert_rejects "one bad arm beside a bounded arm is still refused" Hidden_extremum
          ("datatype Hidden\ndatacons Good : ∀n[n ≤ 0]. Integer n ⟶ Hidden\n" ^
           "datacons Bad : ∀n. Integer n ⟶ Hidden\n" ^ need_min ^
           "let f = function Good x -> need x | Bad x -> need x");
        assert_rejects "a witness chosen before Wrap cannot vary with n" Hidden_extremum
          (hidden_wrap ^ "datatype T : int\ndatacons MkT : ∀k. T k\n" ^
           "external let mk : ∀k. Integer 0 → T k = \"fun _ -> MkT\"\n" ^
           "external let use : ∀i,k,j[min(j, k + -i) ≤ 0 ∧ 1 ≤ j]. Integer i → T k → Bool = \"fun _ _ -> true\"\n" ^
           "let f = fun h -> let t = mk 0 in match h with Wrap x -> use x t");
        assert_rejects "one outer witness cannot satisfy incompatible nested branch bounds"
          Hidden_extremum
          (bounded_wrap "0 ≤ n ∧ n ≤ 1" ^ "datatype T : int\ndatacons MkT : ∀k. T k\n" ^
           "external let mk : ∀k. Integer 0 → T k = \"fun _ -> MkT\"\n" ^
           "external let ge : ∀i,k,j[min(j, i + -k) ≤ 0 ∧ 1 ≤ j]. Integer i → T k → Bool = \"fun _ _ -> true\"\n" ^
           "external let le : ∀i,k,j[min(j, k + -i) ≤ 0 ∧ 1 ≤ j]. Integer i → T k → Bool = \"fun _ _ -> true\"\n" ^
           "external let both : Bool → Bool → Bool = \"fun _ _ -> true\"\n" ^
           "let f = let t = mk 0 in function BWrap x ->\n" ^
           "  both (ge x t) (match x with m when m <= 0 -> le m t | _ -> True)"));
      "#76: pattern-bound min/max requirements admitted by branch premises" >:: (fun () ->
        let accepts source = ignore (infer_source source) in
        assert_scheme "Bounded → Bool" "f"
          (bounded_wrap "n ≤ 0" ^ need_min ^ "let f = function BWrap x -> need x");
        assert_scheme "Bounded → Bool" "f"
          (bounded_wrap "n ≤ 5" ^ phantom_max5 ^ "let f = function BWrap x -> use x (mk 0)");
        accepts (hidden_wrap ^ need_min ^
                 "let f = function Wrap x when x <= 0 -> need x | Wrap _ -> False");
        accepts (hidden_wrap ^ phantom_max5 ^
                 "let f = function Wrap x when x <= 5 -> use x (mk 0) | Wrap _ -> False");
        accepts (hidden_wrap ^ phantom_max5 ^
                 "let f = function Wrap x -> let y = x + 1 in\n" ^
                 "  match y with m when m <= 5 -> use m (mk 0) | _ -> False");
        accepts (hidden_wrap ^ phantom_max5 ^
                 "let f = function Wrap x -> let t = mk 0 in\n" ^
                 "  match x with m when m <= 5 -> use m t | _ -> False");
        assert_scheme "∀m[m ≤ 5]. Box m → Bool" "f"
          ("datatype Box : int\ndatacons BWrap : ∀m, n[n ≤ m]. Integer n ⟶ Box m\n" ^
           phantom_max5 ^ "let f : ∀m[m ≤ 5]. Box m → Bool = function BWrap x -> use x (mk 0)");
        assert_scheme ~check:true "∀m, a, c[m ≤ 5]. Box (m, a) → a → Flag c → Bool" "f"
          (two_sibling_box "m ≤ 5");
        assert_scheme "∀n. Box n → Bool" "f"
          ("datatype Box : int\ndatacons BWrap : ∀m[m ≤ 5]. Integer m ⟶ Box m\n" ^
           "datacons Other : ∀m. Box m\n" ^
           phantom_max5 ^ "let f = function BWrap x -> use x (mk 0) | Other -> False");
        accepts (nat ^ "let rec mk_nat = efunction Z -> 5 | S n -> let r = mk_nat n in r + (-1)\n" ^
                 phantom_max5 ^ "let f = fun a -> let x = mk_nat a in use x (mk 0)");
        accepts (hidden_wrap ^
                 "external let need0 : ∀i,k[min(k, i) ≤ 0]. Integer i → Bool = \"fun _ -> true\"\n" ^
                 "let f = function Wrap x -> need0 x");
        accepts (hidden_wrap ^
                 "external let cap : ∀i,k[k = max(i, 3)]. Integer i → Integer k = \"fun i -> max i 3\"\n" ^
                 "let f = function Wrap x -> let y = cap x in\n" ^
                 "  (match y with m when m <= 2 -> assert false | _ -> True)");
        assert_scheme "∀n. Integer n → Bool" "f"
          (need_min ^ "let f = fun s -> match s with x when x <= 0 -> need s | _ -> True");
        accepts (bounded_wrap "0 ≤ n ∧ n ≤ 2" ^
                 "datatype T : int\ndatacons MkT : ∀k. T k\n" ^
                 "external let mk : ∀k. Integer 0 → T k = \"fun _ -> MkT\"\n" ^
                 "external let use : ∀i,k,j[min(j, k + -i) ≤ 0 ∧ 1 ≤ j]. Integer i → T k → Bool = \"fun _ _ -> true\"\n" ^
                 "let f = fun h -> let t = mk 0 in match h with BWrap x -> use x t"));
      "#128: hidden witnesses between universal keys and across guarded sibling arms" >:: (fun () ->
        let shape1_decls n_guard =
          bounded_wrap n_guard ^
          "datatype T : int\ndatacons MkT : ∀k. T k\n" ^
          "external let mk : ∀k. Integer 0 → T k = \"fun _ -> MkT\"\n" ^
          "external let use : ∀m,i,k,j[min(j, m + -k) ≤ 0 ∧ min(j, k + -m + -i) ≤ 0 ∧ 1 ≤ j]. " ^
          "Integer m → Integer i → T k → Bool = \"fun _ _ _ -> true\"\n" in
        assert_scheme ~check:true "∀n. Integer n → Bounded → Bool" "f"
          (shape1_decls "0 ≤ n ∧ n ≤ 2" ^
           "let f = fun a h -> let t = mk 0 in match h with BWrap x -> use a x t");
        let shape1_mka_decls mk_guard n_guard =
          bounded_wrap n_guard ^
          "datatype T : int\ndatacons MkT : ∀k. T k\n" ^
          "external let mk : ∀m,k[" ^ mk_guard ^ "]. Integer m → T k = \"fun _ -> MkT\"\n" ^
          "external let use : ∀m,i,k,j[min(j, k + -m + -i) ≤ 0 ∧ 1 ≤ j]. " ^
          "T k → Integer m → Integer i → Bool = \"fun _ _ _ -> true\"\n" in
        assert_scheme ~check:true "∀n. Integer n → Bounded → Bool" "f"
          (shape1_mka_decls "m ≤ k" "0 ≤ n ∧ n ≤ 2" ^
           "let f = fun a -> let t = mk a in function BWrap x -> use t a x");
        assert_scheme ~check:true "Outer → Bounded → Bool" "f"
          ("datatype Outer\ndatacons OWrap : ∀m. Integer m ⟶ Outer\n" ^
           shape1_decls "0 ≤ n ∧ n ≤ 2" ^
           "let f = function OWrap a -> let t = mk 0 in function BWrap x -> use a x t");
        assert_rejects "witness lifted before OWrap cannot depend on m" Hidden_extremum
          ("datatype Outer\ndatacons OWrap : ∀m. Integer m ⟶ Outer\n" ^
           shape1_decls "0 ≤ n ∧ n ≤ 2" ^
           "let f = let t = mk 0 in function OWrap a -> function BWrap x -> use a x t");
        assert_rejects "BWrap admitting n = -1 leaves m <= k <= m - 1 empty" Hidden_extremum
          (shape1_decls "-1 ≤ n ∧ n ≤ 2" ^
           "let f = fun a h -> let t = mk 0 in match h with BWrap x -> use a x t");
        assert_rejects "BWrap with n <= 2 alone admits negative n" Hidden_extremum
          (shape1_mka_decls "m ≤ k" "n ≤ 2" ^
           "let f = fun a -> let t = mk a in function BWrap x -> use t a x");
        assert_rejects "mk requiring m + 1 <= k fails at n = 0" Hidden_extremum
          (shape1_mka_decls "m + 1 ≤ k" "0 ≤ n ∧ n ≤ 2" ^
           "let f = fun a -> let t = mk a in function BWrap x -> use t a x");
        (* Shape 2: sibling arms with distinct guards sharing an outer mk 0 witness. *)
        let shape2_use =
          "datatype Phantom : int\n" ^
          "external let mk : ∀k[k ≤ 5]. Integer 0 → Phantom k = \"fun _ -> Obj.magic 0\"\n" ^
          "external let use : ∀i,k,j[min(j, i + -k) ≤ 0 ∧ 1 ≤ j]. Integer i → Phantom k → Bool = \"fun _ _ -> true\"\n" in
        assert_scheme ~check:true "Choice → Bool" "f"
          (choice_decls "n ≤ 5" "n ≤ 5" ^ shape2_use ^
           "let f = let t = mk 0 in function A x -> use x t | B x -> use x t");
        assert_rejects "second sibling arm with n <= 6 exceeds k <= 5" Hidden_extremum
          (choice_decls "n ≤ 5" "n ≤ 6" ^ shape2_use ^
           "let f = let t = mk 0 in function A x -> use x t | B x -> use x t");
        let incompat_decls =
          choice_decls "0 ≤ n ∧ n ≤ 1" "0 ≤ n ∧ n ≤ 0" ^
          "datatype T : int\ndatacons MkT : ∀k. T k\n" ^
          "external let mk : ∀k. Integer 0 → T k = \"fun _ -> MkT\"\n" ^
          "external let ge : ∀i,k,j[min(j, i + -k) ≤ 0 ∧ 1 ≤ j]. Integer i → T k → Bool = \"fun _ _ -> true\"\n" ^
          "external let le : ∀i,k,j[min(j, k + -i) ≤ 0 ∧ 1 ≤ j]. Integer i → T k → Bool = \"fun _ _ -> true\"\n" in
        assert_scheme ~check:true "Choice → Bool" "f"
          (incompat_decls ^ "let f = let t = mk 0 in function A x -> ge x t | B _ -> True");
        assert_scheme ~check:true "Choice → Bool" "f"
          (incompat_decls ^ "let f = let t = mk 0 in function A _ -> True | B x -> le x t");
        assert_rejects "incompatible sibling arms sharing outer mk 0 must be refused" Hidden_extremum
          (incompat_decls ^ "let f = let t = mk 0 in function A x -> ge x t | B x -> le x t");
        (* Combined Shape 1 + Shape 2: ∀m. ∃k. (∀n1. A) ∧ (∀n2. B). *)
        let comb_decls b2 =
          choice_decls "0 ≤ n ∧ n ≤ 2" b2 ^
          "datatype T : int\ndatacons MkT : ∀k. T k\n" ^
          "external let mk : ∀k. Integer 0 → T k = \"fun _ -> MkT\"\n" ^
          "external let use : ∀m,i,k,j[min(j, m + -k) ≤ 0 ∧ min(j, k + -m + -i) ≤ 0 ∧ 1 ≤ j]. " ^
          "Integer m → Integer i → T k → Bool = \"fun _ _ _ -> true\"\n" in
        assert_scheme ~check:true "∀n. Integer n → Choice → Bool" "f"
          (comb_decls "0 ≤ n ∧ n ≤ 3" ^
           "let f = fun a c -> let t = mk 0 in match c with A x -> use a x t | B x -> use a x t");
        assert_rejects "negative n in second sibling arm refutes combined Shape 1 + Shape 2" Hidden_extremum
          (comb_decls "-1 ≤ n ∧ n ≤ 3" ^
           "let f = fun a c -> let t = mk 0 in match c with A x -> use a x t | B x -> use a x t"));
      "#180: GADT arms refining a shared type variable stay decoupled in check_hidden_extrema" >:: (fun () ->
        let hetero_sibling_box bound =
          "datatype Box : int * type\n" ^
          "datacons BWrap : ∀m, n[n ≤ m]. Box (m, Integer n)\n" ^
          "datacons BBool : ∀m. Box (m, Bool)\n" ^
          "datatype Flag : type\ndatacons Left : Flag Int\ndatacons Right : Flag Bool\n" ^
          "external let id_bool : Bool → Bool = \"fun x -> x\"\n" ^
          phantom_max5 ^
          "let f : ∀m, a, c[" ^ bound ^ "]. Box (m, a) → a → Flag c → Bool = fun b y fl -> match b with\n" ^
          "  | BWrap -> let t = mk 0 in (match fl with Left -> use y t | Right -> use y t)\n" ^
          "  | BBool -> id_bool y" in
        let box_bool_sig = "∀m, a, c[m ≤ 5]. Box (m, a) → a → Flag c → Bool" in
        let box_ret_sig = "∀m, a, c[m ≤ 5]. Box (m, a) → a → Flag c → a" in
        assert_scheme ~check:true box_bool_sig "f"
          (hetero_sibling_box "m ≤ 5");
        assert_rejects "heterogeneous Box with m <= 6 still refuses at m = n = 6" Hidden_extremum
          (hetero_sibling_box "m ≤ 6");
        let multi_int_box bound =
          "datatype Box : int * type\n" ^
          "datacons BWrap : ∀m, n[n ≤ m]. Box (m, Integer n)\n" ^
          "datacons BHigh : ∀m, n[10 ≤ n ∧ n ≤ 20]. Box (m, Integer n)\n" ^
          "datacons BMid : ∀m, n[30 ≤ n ∧ n ≤ 40]. Box (m, Integer n)\n" ^
          "datatype Flag : type\ndatacons Left : Flag Int\ndatacons Right : Flag Bool\n" ^
          "external let use_high : ∀j[10 ≤ j ∧ j ≤ 20]. Integer j → Bool = \"fun _ -> true\"\n" ^
          "external let use_mid : ∀j[30 ≤ j ∧ j ≤ 40]. Integer j → Bool = \"fun _ -> true\"\n" ^
          phantom_max5 ^
          "let f : ∀m, a, c[" ^ bound ^ "]. Box (m, a) → a → Flag c → Bool = fun b y fl -> match b with\n" ^
          "  | BWrap -> let t = mk 0 in (match fl with Left -> use y t | Right -> use y t)\n" ^
          "  | BHigh -> use_high y\n" ^
          "  | BMid -> use_mid y" in
        assert_scheme ~check:true box_bool_sig "f"
          (multi_int_box "m ≤ 5");
        assert_rejects "multi-arm integer Box with m <= 6 still refuses at m = n = 6" Hidden_extremum
          (multi_int_box "m ≤ 6");
        let hetero_return_a bound =
          "datatype Box : int * type\n" ^
          "datacons BWrap : ∀m, n[n ≤ m]. Box (m, Integer n)\n" ^
          "datacons BBool : ∀m. Box (m, Bool)\n" ^
          "datatype Flag : type\ndatacons Left : Flag Int\ndatacons Right : Flag Bool\n" ^
          "external let id_bool : Bool → Bool = \"fun x -> x\"\n" ^
          "external let seq : ∀a. Bool → a → a = \"fun _ x -> x\"\n" ^
          phantom_max5 ^
          "let f : ∀m, a, c[" ^ bound ^ "]. Box (m, a) → a → Flag c → a = fun b y fl -> match b with\n" ^
          "  | BWrap -> let t = mk 0 in seq (match fl with Left -> use y t | Right -> use y t) y\n" ^
          "  | BBool -> id_bool y" in
        assert_scheme ~check:true box_ret_sig "f"
          (hetero_return_a "m ≤ 5");
        assert_rejects "heterogeneous returning-a Box with m <= 6 still refuses at m = n = 6" Hidden_extremum
          (hetero_return_a "m ≤ 6"));
      "#179: outer witness k before pattern index for i <= max(k, 3)" >:: (fun () ->
        let choice5 = choice_decls "n ≤ 5" "n ≤ 5" in
        (* Both witness orders infer the same checked public scheme. *)
        assert_scheme ~check:true "Choice → Bool" "f"
          (choice5 ^ phantom_max5 ^
           "let f = fun c -> let t = mk 0 in match c with A x -> use x t | B x -> use x t");
        assert_scheme ~check:true "Choice → Bool" "f"
          (choice5 ^ phantom_max5 ^
           "let f = fun c -> match c with A x -> let t = mk 0 in use x t | B x -> let t = mk 0 in use x t");
        assert_scheme ~check:true "Choice → Bool" "f"
          (choice5 ^ phantom_max5 ^
           "let f = let t = mk 0 in function A x -> use x t | B x -> use x t");
        assert_scheme ~check:true "Choice → Bool" "f"
          (choice5 ^ phantom_max5 ^
           "let f = fun c -> let t = mk 0 in match c with A x -> use x t | B _ -> True");
        (* Argument and quantifier order variants in use keep the same answer. *)
        assert_scheme ~check:true "Choice → Bool" "f"
          (choice5 ^ phantom_use ~mk:"k ≤ 5" ~use:"i ≤ max (3, k)" ^
           "let f = fun c -> let t = mk 0 in match c with A x -> use x t | B x -> use x t");
        assert_scheme ~check:true "Choice → Bool" "f"
          (choice5 ^
           "datatype Phantom : int\n" ^
           "external let mk : ∀k[k ≤ 5]. Integer 0 → Phantom k = \"fun _ -> Obj.magic 0\"\n" ^
           "external let use : ∀k, i[i ≤ max (k, 3)]. Integer i → Phantom k → Bool = \"fun _ _ -> true\"\n" ^
           "let f = fun c -> let t = mk 0 in match c with A x -> use x t | B x -> use x t");
        (* Parameter k in bvs infers 5 <= k directly. *)
        assert_scheme ~check:true "∀n[5 ≤ n]. Choice → Phantom n → Bool" "f"
          (choice5 ^ phantom_max5 ^
           "let f = fun c t -> match c with A x -> use x t | B x -> use x t");
        (* Guarded alias and parametric Box m with outer witness k. *)
        assert_scheme ~check:true "Hidden → Bool" "f"
          (hidden_wrap ^ phantom_max5 ^
           "let f = fun h -> let t = mk 0 in match h with Wrap x -> let y = x + 1 in\n" ^
           "  match y with m when m <= 5 -> use m t | _ -> False");
        assert_scheme ~check:true "∀m[m ≤ 5]. Box m → Bool" "f"
          ("datatype Box : int\ndatacons BWrap : ∀m, n[n ≤ m]. Integer n ⟶ Box m\n" ^
           phantom_max5 ^
           "let f : ∀m[m ≤ 5]. Box m → Bool = fun b -> let t = mk 0 in match b with BWrap x -> use x t");
        (* Alternating ∀m. ∃k. ∀n without a dummy inner witness. *)
        let alt_decls n_guard =
          "datatype Outer\ndatacons OWrap : ∀m. Integer m ⟶ Outer\n" ^
          bounded_wrap n_guard ^
          "datatype T : int\ndatacons MkT : ∀k. T k\n" ^
          "external let mk : ∀k. Integer 0 → T k = \"fun _ -> MkT\"\n" ^
          "external let use : ∀m, i, k[m ≤ k ∧ k ≤ max (m + i, m + -1)]. Integer m → Integer i → T k → Bool = \"fun _ _ _ -> true\"\n" ^
          "let f = function OWrap a -> let t = mk 0 in function BWrap x -> use a x t" in
        (* Unsound outer-witness controls fail cleanly in numeric abduction
           without tripping Joint.abd's fail flag or step/candidate budgets (#244). *)
        assert_scheme ~check:true "Outer → Bounded → Bool" "f" (alt_decls "0 ≤ n ∧ n ≤ 2");
        assert_num_reject Num_abduction
          "negative n in alternating ∀m. ∃k. ∀n leaves m <= k <= m - 1 empty"
          (alt_decls "-1 ≤ n ∧ n ≤ 2");
        assert_num_reject Num_abduction
          "second sibling arm with n <= 6 exceeds k <= 5"
          (choice_decls "n ≤ 5" "n ≤ 6" ^ phantom_max5 ^
           "let f = fun c -> let t = mk 0 in match c with A x -> use x t | B x -> use x t");
        assert_num_reject Num_abduction
          "unbounded Wrap cannot satisfy i <= max(k, 3) with outer k <= 5"
          (hidden_wrap ^ phantom_max5 ^
           "let f = fun h -> let t = mk 0 in match h with Wrap x -> use x t");
        assert_num_reject Num_abduction
          "unguarded alias y = x + 1 cannot satisfy i <= max(k, 3)"
          (hidden_wrap ^ phantom_max5 ^
           "let f = fun h -> let t = mk 0 in match h with Wrap x -> let y = x + 1 in use y t");
        assert_num_reject Num_abduction
          "incompatible sibling arms sharing outer k must be refused"
          (choice_decls "n ≤ 5" "0 ≤ n ∧ n ≤ 3" ^
           "datatype Phantom : int\n" ^
           "external let mk : ∀k[k ≤ 5]. Integer 0 → Phantom k = \"fun _ -> Obj.magic 0\"\n" ^
           "external let use1 : ∀i, k[i ≤ max (k, 3)]. Integer i → Phantom k → Bool = \"fun _ _ -> true\"\n" ^
           "external let use2 : ∀i, k[k ≤ max (i, 4)]. Integer i → Phantom k → Bool = \"fun _ _ -> true\"\n" ^
           "let f = fun c -> let t = mk 0 in match c with A x -> use1 x t | B x -> use2 x t"));
      "#76: a branch-admitted extremum does not leak into sibling assert false" >:: (fun () ->
        let old_check = !SearchConfig.neg_constrns
        and old_since = !SearchConfig.num_neg_since in
        let restore () = SearchConfig.neg_constrns := old_check;
          SearchConfig.num_neg_since := old_since in
        SearchConfig.neg_constrns := false;
        SearchConfig.num_neg_since := max_int / 2;
        (try
           assert_rejects "Other x with 6 <= x is reachable despite BWrap's m <= 5"
             Reachable_assert
             ("datatype Box : int\ndatacons BWrap : ∀m[m ≤ 5]. Integer m ⟶ Box m\n" ^
              "datacons Other : ∀m. Integer m ⟶ Box m\n" ^
              phantom_use ~mk:"k ≤ 5" ~use:"i ≤ max (k, 3)" ^
              "let f = function BWrap x -> use x (mk 0) | Other x when 6 <= x -> assert false | Other _ -> False")
         with e -> restore (); raise e);
        restore ());
      "the final answer independently rules out assert false" >:: (fun () ->
        let old_check = !SearchConfig.neg_constrns
        and old_since = !SearchConfig.num_neg_since in
        let restore () = SearchConfig.neg_constrns := old_check;
          SearchConfig.num_neg_since := old_since in
        SearchConfig.neg_constrns := false;
        SearchConfig.num_neg_since := max_int / 2;
        (try
           ignore (infer_source "let f = if 1 <= 0 then assert false else 1");
           assert_rejects "the final guard admits zero" Reachable_assert
             "let f = if 0 <= 0 then assert false else 1"
         with e -> restore (); raise e);
        restore ());
      test_case
        ~description:"the restarted pair inference gets a fresh widening window"
        ~iterations_timeout:24 "capped_pair";
      "a guarded assertion constrains the matched argument" >:: (fun () ->
        let guard = "let rec f = function x when x <= 0 -> assert false | x -> x\n" in
        ignore (infer_source (guard ^ "let safe = f 1"));
        assert_rejects "reachable assertion at zero" Num_abduction
          (guard ^ "let unsafe = f 0"));
      "signed arguments and arithmetic grouping in exported OCaml" >:: (fun () ->
        Terms.reset_state (); Infer.reset_state ();
        let source = "let rec scale x = -2 * (x + -1)\nlet result = 2 * (let y = scale (-3) in y) + -8" in
        let program = Parser.program Lexer.token (Lexing.from_string source) in
        let _, annot = infer_program program in
        let script = Format.asprintf "%a@\nlet () = assert (result = 8)@\n"
            (OCaml.pr_ml ~funtys:false ~lettys:false) annot in
        let file, output = Filename.open_temp_file "invargent_arithmetic" ".ml" in
        output_string output script;
        close_out output;
        let status = Sys.command ("ocaml -noinit " ^ Filename.quote file) in
        Sys.remove file;
        assert_equal ~printer:string_of_int 0 status);
      test_case ~around:skip_debug_fixture "simple_eval";
      test_case ~around:skip_debug_fixture "eval";
      test_case ~around:skip_debug_fixture "simple_when";
      test_case ~around:skip_debug_fixture "equal1_wrong";
      test_case ~around:skip_debug_fixture "equal_test";
      test_case ~around:skip_debug_fixture "equal_assert";
      test_case "capped_climb";
      test_case
        ~description:"two admissible cap increments at the floor boundary"
        "moving_cap_interval";
      test_case
        ~description:"moving floor with an inferred cap increment"
        "unit_floor_shift";
      test_case
        ~description:"two recursive calls require a nonconvex floor guard"
        "moving_floor_calls";
      (* The rising test call alone yields the whole rising region, which
         admits the later stationary call (issue #11). *)
      test_case
        ~description:"a rising test call keeps the later stationary call"
        "moving_floor_rising_test";
      test_case
        ~description:"reversing the sign of the floor increment"
        "reflected_floor";
      test_case
        ~description:"shared floor indices survive endpoint projection"
        "skew_floor";
      test_case
        ~description:"recover a recursive payload from its affine tag"
        "tagged_floor";
      test_case
        ~description:"keep the payload index across signed tag updates"
        "signed_tag";
      test_case
        ~description:"a redundant constructor arm preserves recursive inference"
        "redundant_supplier";
      test_case
        ~description:"a supplier cap lowers with the rising floor"
        "tighter_supplier";
      test_case
        ~description:"recursive callers can use either supplier cap"
        "crossing_caps";
      "restore caller checks after inferring a recursive package" >:: (fun () ->
        let body =
          "datatype Marker\ndatacons Mark : Marker\ndatatype Cargo\ndatacons Box : Cargo\n" ^
          "datatype Tag : type * type\ndatacons Left : ∀a. a ⟶ Tag (Marker,a)\n" ^
          "datacons Right : ∀a. a ⟶ Tag (a,Marker)\n" ^
          "datatype Nat\ndatacons Z : Nat\ndatacons S : Nat ⟶ Nat\n" ^
          "external let same : ∀a. a → a → Bool = \"fun x y -> x = y\"\n" ^
          "let rec f t = efunction Z -> let z = (match t with Left x -> x | Right x -> x) in (z,z) " ^
          "| S n -> f t n\ntest (" in
        let client tag use = body ^ "let (x,y) = f (" ^ tag ^ " Box) (S Z) in " ^ use ^ ")" in
        List.iter (fun tag -> ignore (infer_source (client tag "same x Box"))) ["Left"; "Right"];
        assert_rejects "the omitted check needs Cargo = Marker" Type_mismatch
          (client "Left" "same y Mark");
        assert_rejects "one conjunctive scheme cannot serve both marked calls"
          (Quantifier_violation Defs.Type_sort)
          (client "Left" "let (a,b) = f (Right Box) Z in let ok = same a Box in same x Box"));
      test_case
        ~description:"an impossible maximum excludes a failing branch"
        "impossible_maximum";
      run_example
        ~description:"preserve guard evaluation and erase impossible payload clients"
        "unreachable_payload";
      run_example
        ~description:"an opaque guard admits a type valid on either outcome"
        ~nodeadcode:false "opaque_guard";
      run_example
        ~description:"a guard inside an opened package excludes both marked calls"
        "guard_contract";
      run_example
        ~description:"a premise-killing guard wins a negation_elim tie over a conclusion-refuting negation (#323)"
        ~nodeadcode:false "guard_kills_sibling_arm";
      "guard_kills_sibling_arm admits nonpositive calls and rejects positive calls under -allow_dead_code (#323)" >:: (fun () ->
        let source = input_file (example_path "guard_kills_sibling_arm" ^ ".gadt") in
        with_nodeadcode false (fun () ->
            let ok_source =
              source ^
              "\nexternal let check : Integer 1 → Bool = \"fun n -> assert (n = 1); true\"" ^
              "\nlet ok = check (f 0 A)" in
            let sigs, annot = infer_source ok_source in
            let actual = Format.asprintf "%a" Terms.pr_typscheme (List.assoc "f" sigs) in
            assert_bool actual
              (equal_signature_tokens "∀n[n ≤ 0]. Integer n → A → Integer 1" actual);
            check_and_run annot;
            assert_rejects "positive argument violates f's inferred precondition" Num_abduction
              (source ^ "\nlet bad = f 1 A")));
      run_example
        ~description:"arithmetic can wrap before a constructor match"
        ~nodeadcode:false "guard_overflow";
      run_example
        ~description:"a local guard helper can keep its inferred index"
        ~nodeadcode:false "local_guard_helper";
      run_example
        ~description:"a local recursive definition supplies a necessary guard contract"
        "local_guard_pair";
      run_example
        ~description:"one package relation excludes two arms and preserves the live arm"
        "local_packed_guards";
      test_case
        ~description:"an existential can hide a closure with a free argument type"
        ~test_annot:true "packed_closure";
      run_example
        ~description:"incompatible type demands reopen a provisional package"
        "observed_tag";
      run_example
        ~description:"a failed abduction can fit a scalar index from two branches"
        "scaled_coordinate";
      run_example
        ~description:"a scalar package keeps the common affine equation after an offset"
        "translated_coordinate";
      run_example
        ~description:"two excluded guards need the same interior package parameter"
        "interior_interval";
      run_example
        ~description:"two interior forbidden bands constrain one recursive call"
        "guarded_interval_bands";
      run_example
        ~description:"a recursive package chooses its key from the input state"
        "state_dependent_interval";
      run_example
        ~description:"private witnesses preserve the public interval bound"
        "public_interval_bound";
      "a public package cannot promise a negative result at state zero" >:: (fun () ->
        let source = input_file (example_path "public_interval_bound" ^ ".gadt") in
        let client = "\nexternal let negative : ∀i[i≤0]. Integer i → Bool = \"fun n -> assert (n <= 0); true\"\n" ^
          "let broken = let p = run A (-3) Z in negative p" in
        assert_rejects "the base result is one" Num_abduction (source ^ client));
      run_example
        ~description:"four states choose a recursive interval across two forbidden bands"
        "four_state_interval";
      "#69: a two-input child key checks on rigid search (two_input_interval)" >::
        (fun () ->
          let src = input_file (example_path "two_input_interval" ^ ".gadt") in
          let _, annot = infer_source src in
          check_and_run annot);
      run_example
        ~description:"a child interval chooses opposite endpoints at unbounded widths"
        "variable_width_interval";
      run_example
        ~description:"a guard can move with an observed input"
        "moving_interval_guard";
      "one recursive opening cannot take a different key for each guard (erased_interval)" >:: (fun () ->
        assert_rejects
          "at state -1 and width two no interval holding -1 avoids both 0 and -2" Unavailable_key
          (input_file (example_path "erased_interval" ^ ".gadt")));
      "an opening outside one band takes no second key for another" >:: (fun () ->
        (* Excluding the band at 1 admits a key below 2, and the band at 3
           needs one above 2. Without the fresh opening (#38) the call's own
           key excluded the second band, and the checker found both arms
           reachable at size three. Without the test, size at most two
           leaves one key for both. *)
        let body =
          "datatype Nat\ndatacons Z : Nat\ndatacons S : Nat ⟶ Nat\n" ^
          "external let observe : ∀i[0≤i]. Integer i → Bool = \"fun v -> v >= 0\"\n" ^
          "let rec run : ∀k,n[1≤k ∧ k≤n ∧ _]. Integer n → Nat →\n" ^
          "  ∃l[0≤l ∧ l≤n ∧ min(l+1 + -k,k+1 + -l)≤0]. Integer l =\n" ^
          "  fun size -> efunction\n  | Z -> 0\n" ^
          "  | S d -> let prior = run size d in\n" ^
          "           (match prior with r when 1 <= r && r <= 1 -> assert false\n" ^
          "            | q when 3 <= q && q <= 3 -> assert false | _ -> 0)\n" in
        assert_rejects
          "at size three no key keeps the result away from both 1 and 3" Unavailable_key
          (body ^ "test (let p = run 3 (S (S Z)) in observe p)");
        let _, annot = infer_source
            (body ^ "test (let p = run 2 (S (S Z)) in observe p)") in
        check_and_run annot);
      run_example
        ~description:"one fractional key excludes both possible positive results"
        "punctured_two_keys";
      "a recursive result cannot supply its own refuting key (result_dependent_key)" >:: (fun () ->
        assert_rejects
          "at size three every key admits a result between 1 and 3" Unavailable_key
          (input_file (example_path "result_dependent_key" ^ ".gadt")));
      "a test of Z cannot witness the guarded S arm (result_dependent_key)" >:: (fun () ->
        let source = input_file (example_path "result_dependent_key" ^ ".gadt")
          |> replace_all ~sub:"datatype Nat"
               ~by:"datatype Mark : int\ndatacons Present : Mark 1\n\ndatatype Nat"
          |> replace_all ~sub:"datacons S : Nat ⟶ Nat" ~by:"datacons S : Mark 0 * Nat ⟶ Nat"
          |> replace_all ~sub:"| S d ->" ~by:"| S (mark,d) ->"
          |> replace_all ~sub:"run 3 (S (S Z))" ~by:"run 3 Z" in
        assert_rejects "only S would reach the guard, and Mark 0 is empty"
          Num_budget source);
      "a refuting key cannot depend on the result (reflected_result_key)" >:: (fun () ->
        assert_rejects
          "at size three every key admits a result between 1 and 3" Unavailable_key
          (input_file (example_path "reflected_result_key" ^ ".gadt")));
      "a reachable result cannot use the missing key to exclude itself (missing_result_key)" >:: (fun () ->
        let source = input_file (example_path "missing_result_key" ^ ".gadt") in
        assert_rejects "at size three every key admits a guarded result" Unavailable_key
          source);
      "numeric conditionals preserve an unrelated guarded key refusal (missing_result_key)" >:: (fun () ->
        let source = input_file (example_path "missing_result_key" ^ ".gadt") in
        List.iter (fun keyword ->
            assert_rejects (keyword ^ " leaves the guarded opening reachable") Unavailable_key
              (source ^ "\nlet unrelated = " ^ keyword ^ " 0 <= 0 then True else False"))
          ["if"; "eif"]);
      "one result typing cannot license the next (staged_result_keys)" >:: (fun () ->
        assert_rejects
          "at size nine no single key keeps every result out of the guard" Unavailable_key
          (input_file (example_path "staged_result_keys" ^ ".gadt")));
      "no single key avoids both guards of the recursive result (unused_result_key)" >:: (fun () ->
        assert_rejects
          "at size four every key admits a guarded result" Unavailable_key
          (input_file (example_path "unused_result_key" ^ ".gadt")));
      "a refuting key cannot leave its own admitted interval (separated_result_keys)" >::
        (fun () ->
          assert_rejects
            "at size two every key admits a guarded result" Unavailable_key
            (input_file (example_path "separated_result_keys" ^ ".gadt")));
      "a written interval can contain a key removed by inference (narrowed_result_band)" >:: (fun () ->
        let source = input_file (example_path "narrowed_result_band" ^ ".gadt") in
        assert_rejects "minus two reaches the second guard" Unavailable_key
          source);
      run_example
        ~description:"a recursive key can be admitted under the consumer guard"
        "switched_result_band";
      run_example
        ~description:"a fresh admission witness can follow the recursive key"
        "private_result_key";
      run_example
        ~description:"visible package indices may have to move together"
        "tied_result_keys";
      run_example
        ~description:"only a fractional payload could reach the native guard"
        "fractional_guard_result";
      run_example
        ~description:"recursive suppliers share an allowance across three result indices"
        "shared_result_allowance";
      run_example
        ~description:"#334: shared allowance of two needs affine_retry's three-coordinate projection"
        "shared_result_allowance_2";
      (* The golden test above pins the three-coordinate face from
         [NumDisjElim.aggregate_result_caps]. *)
      "#334: shared_result_allowance_2 reaches affine_retry and fails without affine recovery" >:: (fun () ->
        let source = input_file (example_path "shared_result_allowance_2" ^ ".gadt") in
        let ((sigs, _), trace), reached =
          TestFixtures.reached_during (fun () ->
              Trace.capture (fun () -> infer_source ~check:false source)) in
        assert_bool "default run must reach affine_retry"
          (List.memq Strategy.affine_retry reached);
        assert_bool "default run must stop at affine_retry without falling through to joint_retry"
          (not (List.memq Strategy.joint_retry reached));
        assert_bool "integer entailment must not discharge the allowance-2 total bound"
          (not (List.exists (starts_with "TRACE num_proved ") trace));
        assert_bool "first attempt must fail to converge before affine_retry recovers"
          (List.exists (starts_with "TRACE solve timeout ") trace &&
           List.exists (starts_with "TRACE solve converged ") trace);
        let default_run =
          Terms.pr_to_str Terms.pr_typscheme (List.assoc "run" sigs) in
        let (sigs_no_affine, _), reached_no_affine =
          Strategy.without ["affine_retry"] (fun () ->
            let res = infer_source ~check:false source in
            res, Strategy.reached ()) in
        assert_bool "disabling affine_retry alone falls through to joint_retry"
          (List.memq Strategy.joint_retry reached_no_affine);
        let no_affine_run =
          Terms.pr_to_str Terms.pr_typscheme (List.assoc "run" sigs_no_affine) in
        assert_bool "joint_retry recovers the same affine-fit signature"
          (signature_tokens default_run = signature_tokens no_affine_run);
        Strategy.without ["affine_retry"; "joint_retry"] (fun () ->
          assert_rejected
            "without affine_retry and joint_retry the allowance-2 fixture must not converge"
            Not_converging
            (fun () -> ignore (infer_source ~check:false source))));
      run_example
        ~description:"#381: an inferred multiple of four recovers a refuted exact call"
        ~around:(fun run ->
          Strategy.without ["affine_retry"; "joint_retry"] (fun () ->
              assert_fixture_refuted "affine_quarters" "does not follow (type), in a test of run");
          Strategy.without ["joint_retry"] (fun () ->
              run ();
              assert_bool "the checked result needs the affine fit"
                (List.memq Strategy.affine_retry (Strategy.reached ()))))
        "affine_quarters";
      test_case
        ~description:"a native argument keeps a separating key available after doubling"
        ~num_abd_timeout:40 "moving_native_menu";
      "an abstract integer index keeps a separating key available" >:: (fun () ->
        let fixture = input_file (example_path "moving_native_menu" ^ ".gadt") in
        let source declarations ty index off on =
          let argument = ty ^ " " ^ index in
          fixture
          |> replace_all ~sub:"external let seed" ~by:(declarations ^ "\nexternal let seed")
          |> replace_all ~sub:"]. Integer i →" ~by:("]. " ^ argument ^ " →")
          |> replace_all ~sub:"Integer i → Nat" ~by:(argument ^ " → Nat")
          |> replace_all ~sub:"run 0 (S Z)" ~by:("run " ^ off ^ " (S Z)")
          |> replace_all ~sub:"run 1 (S Z)" ~by:("run " ^ on ^ " (S Z)")
          |> replace_all ~sub:"∀i[" ~by:("∀" ^ index ^ "[")
          |> replace_all ~sub:"∀i,x[" ~by:("∀" ^ index ^ ",x[")
          |> replace_all ~sub:"0≤i ∧ i≤2" ~by:("0≤" ^ index ^ " ∧ " ^ index ^ "≤2")
          |> replace_all ~sub:"2 i" ~by:("2 " ^ index) in
        let flag sort index =
          source ("datatype Flag : " ^ sort ^
                  "\ndatacons Off : Flag 0\ndatacons On : Flag 1\n") "Flag" index "Off" "On" in
        let integer = flag "int" "i" and rational = flag "num" "y" in
        let builtin_rational =
          source {|external let off : Num 0 = "0.0"
external let on : Num 1 = "1.0"
|} "Num" "y" "off" "on" in
        let limit = !GuardBudget.abd_timeout_count and timeout = !Checker.timeout_ms in
        GuardBudget.abd_timeout_count := 40;
        Checker.timeout_ms := 0;
        Fun.protect ~finally:(fun () ->
            GuardBudget.abd_timeout_count := limit;
            Checker.timeout_ms := timeout) @@ fun () ->
        let _, annot = infer_source integer in
        check_and_run annot;
        assert_rejects "an abstract rational index leaves no separating key"
          Num_abduction rational;
        assert_rejects "a Num argument leaves no separating key"
          Num_abduction builtin_rational;
        Strategy.without ["exclude_bands"] (fun () ->
            assert_rejects "the integer coordinate needs a call key that excludes the band"
              Num_abduction integer));
      run_example
        ~description:"the argument and recursive result are jointly integral"
        "joint_native_guard";
      "independent integer floor results agree at every input" >:: (fun () ->
        let source = {|
external let div2 : ∀n. Integer n → ∃k[2 k ≤ n ∧ n ≤ 2 k + 1]. Integer k =
  "fun n -> let q = n / 2 in if n mod 2 < 0 then q - 1 else q"
external let div4 : ∀n. Integer n → ∃k[4 k ≤ n ∧ n ≤ 4 k + 3]. Integer k =
  "fun n -> let q = n / 4 in if n mod 4 < 0 then q - 1 else q"
external let same : ∀k. Integer k → Integer k → Bool = "fun a b -> a = b"
let rec agree2 : ∀n. Integer n → Bool =
  fun n -> let k = div2 n in let j = div2 n in same k j
test (agree2 (-3))
let rec agree4 : ∀n. Integer n → Bool =
  fun n -> let k = div4 n in let j = div4 n in same k j
test (agree4 5)
|} in
        let sigs, annot = infer_source source in
        List.iter (fun name ->
            let actual = Terms.pr_to_str Terms.pr_typscheme (List.assoc name sigs) in
            assert_bool actual
              (signature_tokens actual = signature_tokens "∀n. Integer n → Bool"))
          ["agree2"; "agree4"];
        check_and_run annot);
      "the universal floor contract is checked over the integers" >:: (fun () ->
        (* The search may take the quotient index to be [n/2]. The checker
           drops that fractional witness and decides [∃k] over the integers,
           where the band has one solution. *)
        let div2 = {|
external let div2 : ∀n, k[2 k ≤ n ∧ n ≤ 2 k + 1]. Integer n → Integer k =
  "fun n -> let q = n / 2 in if n mod 2 < 0 then q - 1 else q"
external let same : ∀k. Integer k → Integer k → Bool = "fun a b -> a = b"
|} in
        (* Doubling the half gives back the argument only when it is even.
           The refutation must be definite, so the checker runs under the
           solver's resource limit alone, as for a [must_decide] fixture. *)
        let timeout = !Checker.timeout_ms in
        Checker.timeout_ms := 0;
        Fun.protect ~finally:(fun () -> Checker.timeout_ms := timeout) (fun () ->
            match infer_source (div2 ^ "let exact x = let m = div2 x in same x (m + m)\n") with
            | _ -> assert_failure "expected the checker to refute an exact quotient"
            | exception Checker.Rejected { refuted = true; msg; _ } ->
              assert_bool msg (contains msg "the definition of exact")
            | exception Checker.Rejected { refuted = false; msg; _ } ->
              assert_failure ("expected a definite refutation, got:\n" ^ msg));
        (* The half of an odd number rounds down. *)
        let sigs, annot = infer_source (div2 ^ {|
let rec odd : ∀j. Integer j → Bool =
  fun j -> let m = div2 (j + j + 1) in same m j
test (if odd 3 then odd (-2) else False)
|}) in
        let actual = Terms.pr_to_str Terms.pr_typscheme (List.assoc "odd" sigs) in
        assert_bool actual
          (signature_tokens actual = signature_tokens "∀j. Integer j → Bool");
        check_and_run annot);
      "rounded integer retry uses the shared retry candidate budget" >:: (fun () ->
        let source = {|
external let div2 : ∀n. Integer n → ∃k[2 k ≤ n ∧ n ≤ 2 k + 1]. Integer k =
  "fun n -> let q = n / 2 in if n mod 2 < 0 then q - 1 else q"
external let same : ∀k. Integer k → Integer k → Bool = "fun a b -> a = b"
let rec agree2 : ∀n. Integer n → Bool =
  fun n ->
    if n <= 0 then (let k = div2 n in let j = div2 n in same k j)
    else if n <= 5 then (let k = div2 n in let j = div2 n in same k j)
    else (let k = div2 n in let j = div2 n in same k j)
|} in
        let saved_timeout = !GuardBudget.abd_timeout_count
        and saved_cands = !SearchConfig.num_abd_candidates_count
        and saved_tflag = !Defs.num_abd_timeout_flag
        and saved_cflag = !Defs.num_abd_candidates_flag in
        let restore () =
          GuardBudget.abd_timeout_count := saved_timeout;
          SearchConfig.num_abd_candidates_count := saved_cands;
          Defs.num_abd_timeout_flag := saved_tflag;
          Defs.num_abd_candidates_flag := saved_cflag in
        (* With a retry pool of twenty candidates, the three branches exhaust
           the rounded retry instead of running unboundedly, and the original
           rational failure stands. *)
        Fun.protect ~finally:restore (fun () ->
            GuardBudget.abd_timeout_count := 20;
            let (), lines = Trace.capture (fun () ->
                assert_rejects "rounded retry stops at the retry pool" Num_budget source) in
            assert_bool "rounded retry records its budget stop"
              (List.exists (fun l ->
                   contains l "TRACE num_limit check=abd.rounded_retry used=20 limit=20")
                 lines));
        (* Exhausting the candidate budget also caps the rounded retry at zero
           without setting the step-timeout flag. *)
        Fun.protect ~finally:restore (fun () ->
            SearchConfig.num_abd_candidates_count := 0;
            let (), lines = Trace.capture (fun () ->
                assert_rejects "zero candidate budget stops the rounded retry" Num_budget source) in
            assert_bool "the candidate budget ran out" !Defs.num_abd_candidates_flag;
            assert_bool "the step budget stays separate" (not !Defs.num_abd_timeout_flag);
            assert_bool "rounded retry respects the candidate cap"
              (List.exists (fun l ->
                   contains l "TRACE num_limit check=abd.rounded_retry used=0 limit=0")
                 lines));
        let sigs, annot = infer_source source in
        let actual = Terms.pr_to_str Terms.pr_typscheme (List.assoc "agree2" sigs) in
        assert_bool actual
          (signature_tokens actual = signature_tokens "∀n. Integer n → Bool");
        check_and_run annot);
      "a guarded search reports exhaustion before exporting a typing" >::
        (fun () ->
          let source = input_file (example_path "joint_native_guard" ^ ".gadt") in
          let saved = !GuardBudget.guard_abduction_work in
          GuardBudget.guard_abduction_work := 0;
          Fun.protect ~finally:(fun () -> GuardBudget.guard_abduction_work := saved) (fun () ->
              assert_rejects "no candidate or projection work is allowed"
                Guard_budget source));
      run_example
        ~description:"one affine guard separates both live constructors"
        "oblique_guard";
      run_example
        ~description:"negative guards share their choices across the live branches"
        "coherent_negative_guards";
      (* The residual coverage cases for this guard are tracked in #193. *)
      run_example
        ~description:"an integer package excludes a fractional intersection of two bands"
        "lattice_guard";
      "bounded integer cover excludes an inequality-only lattice intersection" >:: (fun () ->
        let make_source hi_i test_i lower = Printf.sprintf {|
datatype Nat
datacons Z : Nat
datacons S : Nat ⟶ Nat

external let observe : ∀i. Integer i → Bool = "fun v -> print_endline (string_of_int v); v = 0"
external let seed : ∀i[0≤i ∧ i≤%d]. Integer i →
  ∃l[0≤l ∧ min(l,%d + -3 i + -4 l)≤0 ∧ min(l,3 i + 4 l + -10)≤0
         ∧ min(l,-5 + -4 i + 3 l)≤0 ∧ min(l,4 i + -3 l)≤0]. Integer l = "fun _ -> 0"
let rec run : ∀i,j,x[0≤i ∧ i≤%d ∧ 0≤x ∧ x≤1]. (Integer i, Integer j) → Nat →
  ∃l[0≤l ∧ min(l,%d + -3 i + -4 l)≤0 ∧ min(l,3 i + 4 l + -10)≤0
         ∧ min(l,-5 + -4 i + 3 l)≤0 ∧ min(l,4 i + -3 l)≤0 ∧ l≤x+3]. Integer l =
  fun (flag,hi) -> efunction
  | Z -> let seed_value = seed flag in seed_value
  | S d -> let prior = run (flag,hi) d in
           (match prior with r when 1 <= r && r <= hi -> assert false | _ -> 0)
test (let p = run (%d,2) (S (S Z)) in observe p)
|} hi_i lower hi_i lower test_i in
        (* With 0 <= i <= 1, bounded integer cover rules out the guard
           without implied equalities or a narrower written domain. *)
        let sigs1, annot1 = infer_source (make_source 1 1 6) in
        let actual1 = Terms.pr_to_str Terms.pr_typscheme (List.assoc "run" sigs1) in
        assert_bool actual1 (contains actual1 "0 ≤ i ∧ i ≤ 1");
        assert_bool actual1 (contains actual1 "0 ≤ x ∧ x ≤ 1");
        check_and_run annot1;
        (* With 0 <= i <= 2 and test (run (2,2)), bounded integer feasibility in
           [TermAbd.sorted_live] prevents narrowing the written domain to 8/5 <= n. *)
        let sigs2, annot2 = infer_source (make_source 2 2 6) in
        let actual2 = Terms.pr_to_str Terms.pr_typscheme (List.assoc "run" sigs2) in
        assert_bool actual2 (contains actual2 "0 ≤ i ∧ i ≤ 2");
        assert_bool ("domain narrowed unexpectedly: " ^ actual2) (not (contains actual2 "8/5"));
        check_and_run annot2;
        (* Lowering the bound from 6 to 4 admits integer (0, 1), reaching assert false. *)
        assert_rejects "admitted integer point (0, 1) reaches the guarded arm"
          Reachable_assert (make_source 1 0 4));
      test_case
        ~description:"the input admits a triangle of indices and one isolated key"
        ~num_abd_timeout:40 "limit_result_keys";
      "concrete tests choose an admitted key when zero is excluded" >:: (fun () ->
        let source = input_file (example_path "limit_result_keys" ^ ".gadt") in
        (* Translate the phantom key by one, keeping the runtime arguments. *)
        let source = source
          |> replace_all ~sub:"0≤x ∧ x≤1" ~by:"1≤x ∧ x≤2"
          |> replace_all ~sub:"i+x + -1,2 + -i + -x" ~by:"i+x + -2,3 + -i + -x"
          |> replace_all ~sub:"x+l + -1,1 + -x" ~by:"x+l + -2,2 + -x" in
        let timeout = !GuardBudget.abd_timeout_count in
        let _, annot = Fun.protect
            ~finally:(fun () -> GuardBudget.abd_timeout_count := timeout) (fun () ->
                GuardBudget.abd_timeout_count := 40;
                infer_source source) in
        let fixed = List.concat_map (function
            | Terms.ILetRecVal (_, "run", _, _, _, choices, _, _) ->
              List.filter_map (function
                  | Terms.PVar ((("p" | "q") as name),_), (Terms.WParams [_],[]) -> Some name
                  | _ -> None) choices.packages
            | _ -> []) annot in
        assert_equal ~printer:(String.concat ", ") ["p";"q"] (List.sort String.compare fixed);
        check_and_run annot);
      run_example
        ~description:"an odd width requires a fractional phantom index"
        "scaled_result_key";
      "all typings keep the actual recursive argument fixed (fixed_result_input)" >:: (fun () ->
        let source = input_file (example_path "fixed_result_input" ^ ".gadt") in
        assert_rejects "flag one fixes the result at one, inside the guard"
          Unavailable_key source);
      run_example
        ~description:"opposite keys cover the same guard in different states"
        "opposite_result_bands";
      run_example
        ~description:"a forced client key exposes the interior guard certificate"
        "interior_result_key";
      run_example
        ~description:"the second client fixes its key under the first opening"
        "guarded_client_key";
      "conditional admission must respect the exported key domain (narrowed_guard_key)" >:: (fun () ->
        let source = input_file (example_path "narrowed_guard_key" ^ ".gadt") in
        assert_rejects "the base returns one and the upper key is unavailable" Num_abduction
          source);
      "two result keys cannot license each other in a cycle (circular_result_keys)" >:: (fun () ->
        let source = input_file (example_path "circular_result_keys" ^ ".gadt") in
        assert_rejects "the base returns three and reaches the guarded arm" Unavailable_key
          source);
      "a second typing must admit the same recursive arguments (unavailable_interval_key)" >:: (fun () ->
        let source = input_file (example_path "unavailable_interval_key" ^ ".gadt") in
        assert_rejects "the negative state reaches its guarded arm" Unavailable_key
          source);
      "a tuple field can inhabit the guarded constructor arm (unavailable_interval_key)" >:: (fun () ->
        let source = input_file (example_path "unavailable_interval_key" ^ ".gadt")
          |> replace_all ~sub:"datacons S : Nat ⟶ Nat" ~by:"datacons S : (Nat, ()) * Nat ⟶ Nat"
          |> replace_all ~sub:"| S d ->" ~by:"| S (_, d) ->"
          |> replace_all ~sub:"(S Z)" ~by:"(S ((Z, ()), Z))" in
        assert_rejects "the tuple leaves the guard reachable" Unavailable_key source);
      "both endpoints miss a reachable assertion in the interior" >:: (fun () ->
        let source = "external let sample : Integer 0 → ∃j[0≤j ∧ j≤6]. Integer j = \"fun _ -> 3\"\n" ^
          "let bad = let r = sample 0 in match r with v when 2 <= v && v <= 4 -> assert false | _ -> True" in
        assert_rejects "three reaches the guard" Reachable_assert source);
      run_example
        ~description:"a local match contract carries the observed index into the package"
        "observed_coordinate";
      run_example
        ~description:"the state index reaches the package through a tail match"
        "state_coordinate";
      "the original programs of fixtures that excluded real code" >:::
        List.map (fun (name, _, expected) ->
            name >:: (fun () ->
                assert_rejects "an arm of real code is never excluded"
                  expected (real_code_original name)))
          real_code_originals;
      (* The table of the maintainer's decision on #12. *)
      "an unreachable guarded assertion narrows the domain" >:: (fun () ->
        assert_scheme "∀n[n ≤ 0]. Integer n → Bool" "f"
          "let f = fun x -> match x with m when 1 <= m -> assert false | _ -> True");
      "a reachable guarded assertion is rejected" >:: (fun () ->
        assert_rejects "f 1 reaches the assertion" Num_abduction
          "let f = fun x -> match x with m when 1 <= m -> assert false | _ -> True\nlet bad = f 1");
      "a pattern can refute the guard of an assertion" >:: (fun () ->
        assert_scheme "Seed → Bool" "f"
          (pick_seed ^ "let f = function Pick n when 1 <= n -> assert false | Pick n -> True"));
      "#590: the guard rules out one constructor of the scrutinee" >:: (fun () ->
        (* Other admits negative indices, so the else branch is live.
           Only matching the first constructor rules out the call. *)
        let check decl pat =
          let source = Printf.sprintf {gadt|datatype T : int
datacons %s
datacons Other : ∀k. Integer k ⟶ T k
order P <= Q
datatype Level : order
external let need_nonneg : ∀k[0 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
external let use_q : Level Q → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → T n → Level P → Integer 0 = fun x z l ->
  if ? then need_nonneg x else (match z with %s -> use_q l | Other _ -> 0)
|gadt} decl pat in
          let spliced = apply_guard source in
          let _, annot = infer_source spliced in
          check_and_run annot;
          assert_rejects "at zero the first constructor is possible" Order_abduction
            (replace_once ~sub:"0 <= x" ~by:"1 <= x" spliced) in
        with_nodeadcode false (fun () ->
            check "Z : T 0" "Z";
            check "Zero : ∀k[k = 0]. Integer k ⟶ T k" "Zero _";
            check "Clamped : ∀n, k[k = max (n, 0)]. Integer n ⟶ T k" "Clamped _"));
      "#590: a nested match cannot discharge its own scrutinee" >:: (fun () ->
        (* Both Boolean patterns repeat the known scrutinee type. Their
           deduplicated premises coincide with the enclosing guard. *)
        assert_cli_rejects_without_hint ~expect:"No answer in num: numerical abduction failed"
          ["-allow_dead_code"; "-no_check"]
          {gadt|external let positive : ∀k[1 ≤ k]. Integer k → Bool = "fun _ -> true"
let f = fun x -> if 0 <= 0 then (match positive 0 with True -> 0 | False -> 0) else 0
|gadt});
      "#590: only the live arm fixes the argument index" >:: (fun () ->
        with_nodeadcode false (fun () ->
            assert_scheme ~check:true "Level P → Integer 0" "f"
              {gadt|order P <= Q
datatype Level : order
external let use_p : Level P → Integer 0 = "fun _ -> 0"
external let use_q : Level Q → Integer 0 = "fun _ -> 0"
let f = fun v -> if 0 <= 0 then use_p v else use_q v
|gadt}));
      "#205: unreachable numeric real-code arm is rejected by default and accepted under -allow_dead_code" >:: (fun () ->
        let source =
          pick_seed ^ "let g = function Pick n when 1 <= n -> True | _ -> False" in
        let check_rejected ?check label =
          let saved_flag = !Defs.deadcode_flag in
          Defs.deadcode_flag := false;
          Fun.protect ~finally:(fun () -> Defs.deadcode_flag := saved_flag) (fun () ->
              match infer_source ?check source with
              | _ -> assert_failure (label ^ ": expected unreachable arm rejection")
              | exception Terms.Contradiction (Defs.Num_sort, msg, None, loc) ->
                assert_equal ~printer:(fun s -> s) Invargent_search.Problem.unreachable_arm_msg msg;
                assert_bool (label ^ ": deadcode_flag should be set") !Defs.deadcode_flag;
                assert_equal ~printer:string_of_int 3 loc.Defs.beg_pos.Lexing.pos_lnum;
                assert_equal ~printer:string_of_int 17
                  (loc.Defs.beg_pos.Lexing.pos_cnum - loc.Defs.beg_pos.Lexing.pos_bol)
              | exception exn ->
                assert_failure (label ^ ": unexpected " ^ Terms.pr_to_str Terms.pr_exception exn)) in
        check_rejected "default";
        check_rejected ~check:false "with -no_check";
        with_nodeadcode false (fun () ->
            let run_source = source ^ "\nexternal let check : Bool → Bool = \"fun b -> assert (not b); b\"\nlet ok = check (g (Pick 0))" in
            let sigs, annot = infer_source run_source in
            let actual = Format.asprintf "%a" Terms.pr_typscheme (List.assoc "g" sigs) in
            assert_bool actual (signature_tokens "Seed → Bool" = signature_tokens actual);
            check_and_run annot);
        (* Rewriting the dead arm to assert false is accepted by default and runs. *)
        let fixed =
          pick_seed ^
          "let g = function Pick n when 1 <= n -> assert false | _ -> False\n" ^
          "external let check : Bool → Bool = \"fun b -> assert (not b); b\"\n" ^
          "let ok = check (g (Pick 0))" in
        let sigs, annot = infer_source fixed in
        let actual = Format.asprintf "%a" Terms.pr_typscheme (List.assoc "g" sigs) in
        assert_bool actual (signature_tokens "Seed → Bool" = signature_tokens actual);
        check_and_run annot);
      "#205: fixtures kept under -allow_dead_code are rejected under default flags" >:::
        List.map (fun name ->
            name >:: (fun () ->
                assert_rejects "unreachable numeric real-code arm under default flags"
                  Unreachable_arm (input_file (example_path name ^ ".gadt"))))
          ["guard_kills_sibling_arm"; "guard_overflow"; "local_guard_helper";
           "only_guarded_arm"; "opaque_guard"; "separate_precondition"];
      "#205: extremum split rejects when a guard excludes the surviving case" >:: (fun () ->
        let source =
          "datatype Pair : int * int\n" ^
          "datacons P : ∀i, j, n [n = min (i, j) ∧ i + 1 ≤ j]. Integer n * Integer j ⟶ Pair (i, j)\n" ^
          "let f = function P (x, a) when a <= x -> True | _ -> False" in
        assert_rejects "guard a <= x contradicts n = min(i,j) and i + 1 <= j"
          Unreachable_arm source;
        let seen = ref [] in
        Terms.reset_state ();
        Infer.reset_state ();
        let program = InvarGenT.parse (Lexing.from_string source) in
        let solver = selected_solve
            ~on_unreachable_arm:(fun _ loc -> seen := loc :: !seen) [] in
        ignore (infer_program ~solver program);
        assert_equal ~printer:string_of_int 1 (List.length !seen));
      "#205: arm unreachable only under final precondition and nested opened package" >:: (fun () ->
        let inferred_pre =
          "external let need_nonpos : ∀i[i ≤ 0]. Integer i → Bool = \"fun _ -> true\"\n" ^
          "let f x = let _ = need_nonpos x in match x with n when 1 <= n -> True | _ -> False" in
        assert_rejects "inferred precondition i <= 0 kills 1 <= n" Unreachable_arm inferred_pre;
        let written_pre =
          "let f : ∀i[i ≤ 0]. Integer i → Bool = function x when 1 <= x -> True | _ -> False" in
        assert_rejects "written precondition i <= 0 kills 1 <= x" Unreachable_arm written_pre;
        let opened_pkg =
          "external let produce : Integer 0 → ∃i[i ≤ 0]. Integer i = \"fun _ -> 0\"\n" ^
          "let f x = let y = produce x in match y with n when 1 <= n -> True | _ -> False" in
        assert_rejects "opened package i <= 0 kills 1 <= n" Unreachable_arm opened_pkg;
        (* Reachable assert false stays rejected even under -allow_dead_code. *)
        with_nodeadcode false (fun () ->
            assert_rejects "reachable assert false under -allow_dead_code" Reachable_assert
              (pick_seed ^ "let bad = function Pick n when n <= 0 -> assert false | _ -> True")));
      "#205: two distinct dead arms with equivalent premises report two locations" >:: (fun () ->
        let source =
          pick_seed ^
          "let g = function\n" ^
          "  | Pick n when 1 <= n -> True\n" ^
          "  | Pick m when 1 <= m -> False\n" ^
          "  | _ -> False" in
        let seen = ref [] in
        Terms.reset_state ();
        Infer.reset_state ();
        let program = InvarGenT.parse (Lexing.from_string source) in
        let solver = selected_solve
            ~on_unreachable_arm:(fun _ loc -> seen := loc :: !seen) [] in
        ignore (infer_program ~solver program);
        let lines = List.sort compare
            (List.map (fun l -> l.Defs.beg_pos.Lexing.pos_lnum) !seen) in
        assert_equal ~printer:(fun xs -> String.concat "," (List.map string_of_int xs))
          [4; 5] lines);
      "#205: arm check bounds extremum search and fails open on Projection_limit" >:: (fun () ->
        let source =
          "datatype Pair : int * int\n" ^
          "datacons P : ∀i, j, n, m, k1, k2, k3 [n = min (i, j) ∧ m = max (i, j) ∧ i + 1 ≤ j ∧ k1 ≤ m ∧ k2 ≤ m ∧ k3 ≤ m ∧ n ≤ k1 ∧ n ≤ k2 ∧ n ≤ k3]. Integer n * Integer m ⟶ Pair (i, j)\n" ^
          "let f = function P (x, y) when y <= x -> True | _ -> False" in
        assert_rejects "with default row budget the dead extremum arm is rejected"
          Unreachable_arm source;
        (* Stay above the 8 arm picks abd_branches.choices needs for the two
           extrema while remaining below the rows check_arm needs. *)
        let saved = !GuardBudget.search_max_rows in
        GuardBudget.search_max_rows := 10;
        let (), lines =
          Fun.protect ~finally:(fun () -> GuardBudget.search_max_rows := saved) (fun () ->
              Trace.capture (fun () -> ignore (infer_source ~check:false source))) in
        assert_bool
          ("expected check_arm.satisfiable limit trace in:\n" ^ String.concat "\n" lines)
          (List.exists (String.starts_with ~prefix:"TRACE num_limit check=check_arm.satisfiable ") lines);
        assert_bool
          ("unexpected abd_branches.choices limit trace in:\n" ^ String.concat "\n" lines)
          (not (List.exists (String.starts_with ~prefix:"TRACE num_limit check=abd_branches.choices ") lines)));
      "#205: assert-false tail behind nonrecursive let stays exempt; redundant nested eif else is rejected" >:: (fun () ->
        assert_scheme ~check:true "Seed → Bool" "g"
          (pick_seed ^ "let g = function Pick n when 1 <= n -> let x = 0 in assert false | _ -> False");
        with_nodeadcode false (fun () ->
            assert_rejects "reachable assert false behind let under -allow_dead_code" Reachable_assert
              (pick_seed ^ "let bad = function Pick n when n <= 0 -> let x = 0 in assert false | _ -> True"));
        assert_rejects "else n after j = min(i, n) is unreachable" Unreachable_arm
          "let f n =\n  let rec loop i =\n    if 0 <= i then\n      let j = eif i <= n then i else n in\n      let k = eif j <= n then j else n in\n      loop (k - 1)\n    else () in\n  loop n";
        assert_rejects "unused lambda ending in assert false does not exempt real-code continuation"
          Unreachable_arm
          (pick_seed ^ "let g = function Pick n when 1 <= n -> let unused = fun x -> assert false in True | _ -> False");
        assert_rejects "nested let returning lambda ending in assert false does not exempt real-code continuation"
          Unreachable_arm
          (pick_seed ^ "let g = function Pick n when 1 <= n -> let unused = (let _ = 0 in fun x -> assert false) in True | _ -> False");
        assert_scheme ~check:true "Seed → Bool" "g"
          (pick_seed ^ "let g = function Pick n when 1 <= n -> assert num 0 <= 0; assert false | _ -> False");
        assert_scheme ~check:true "Seed → Bool" "g"
          (pick_seed ^ "let g = function Pick n when 1 <= n -> assert type n = n; assert false | _ -> False");
        assert_rejects "positive assertion before real code is still rejected" Unreachable_arm
          (pick_seed ^ "let g = function Pick n when 1 <= n -> assert num 0 <= 0; True | _ -> False");
        assert_scheme ~check:true "Seed → Bool" "g"
          (pick_seed ^ "let g = function Pick n when 1 <= n -> (match True with True -> assert false | False -> assert false) | _ -> False");
        assert_scheme ~check:true "Seed → Bool" "g"
          (pick_seed ^ "let g = function Pick n when 1 <= n -> let _ = (match True with True -> assert false | False -> assert false) in True | _ -> False"));
      "#263: unreachable refutable let pattern is rejected by default and accepted under -allow_dead_code" >:: (fun () ->
        let header =
          "datatype T : int\n" ^
          "datacons A : ∀k[k = 0]. Integer k ⟶ T k\n" ^
          "datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k\n" in
        let dead = header ^ "let f : T 1 → Bool = fun x ->\n  let A n = x in True" in
        let check_rejected ?check label =
          let saved_flag = !Defs.deadcode_flag in
          Defs.deadcode_flag := false;
          Fun.protect ~finally:(fun () -> Defs.deadcode_flag := saved_flag) (fun () ->
              match infer_source ?check dead with
              | _ -> assert_failure (label ^ ": expected unreachable arm rejection")
              | exception Terms.Contradiction (Defs.Num_sort, msg, None, loc) ->
                assert_equal ~printer:(fun s -> s) Invargent_search.Problem.unreachable_arm_msg msg;
                assert_bool (label ^ ": deadcode_flag should be set") !Defs.deadcode_flag;
                assert_equal ~printer:string_of_int 5 loc.Defs.beg_pos.Lexing.pos_lnum;
                assert_equal ~printer:string_of_int 6
                  (loc.Defs.beg_pos.Lexing.pos_cnum - loc.Defs.beg_pos.Lexing.pos_bol)
              | exception exn ->
                assert_failure (label ^ ": unexpected " ^ Terms.pr_to_str Terms.pr_exception exn)) in
        check_rejected "default";
        check_rejected ~check:false "with -no_check";
        with_nodeadcode false (fun () ->
            let run_source = dead ^ "\nlet ok = True" in
            let sigs, annot = infer_source run_source in
            let actual = Format.asprintf "%a" Terms.pr_typscheme (List.assoc "f" sigs) in
            assert_bool actual (signature_tokens "T 1 → Bool" = signature_tokens actual);
            check_and_run annot);
        (* A reachable refutable let pattern stays accepted and its exported OCaml runs. *)
        let reachable =
          header ^
          "let f : T 0 → Integer 0 = fun x -> let A n = x in n\n" ^
          "external let check : Integer 0 → Integer 0 = \"fun n -> assert (n = 0); n\"\n" ^
          "let ok = check (f (A 0))" in
        let sigs, annot = infer_source reachable in
        let actual = Format.asprintf "%a" Terms.pr_typscheme (List.assoc "f" sigs) in
        assert_bool actual (signature_tokens "T 0 → Integer 0" = signature_tokens actual);
        check_and_run annot;
        (* Rewriting the dead let continuation to assert false stays accepted by default. *)
        assert_scheme ~check:true "T 1 → Bool" "f"
          (header ^ "let f : T 1 → Bool = fun x -> let A n = x in assert false"));
      "#263: refutable let check covers packages, preconditions, nested patterns, and exemptions" >:: (fun () ->
        let header =
          "datatype T : int\n" ^
          "datacons A : ∀k[k = 0]. Integer k ⟶ T k\n" ^
          "datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k\n" in
        assert_rejects "opened package 1 <= k kills let A n" Unreachable_arm
          (header ^
           "external let produce : Integer 0 → ∃k[1 ≤ k]. T k = \"fun _ -> B 1\"\n" ^
           "let f x = let A n = produce x in True");
        assert_rejects "inferred precondition 1 <= k kills let A n" Unreachable_arm
          (header ^
           "external let need_pos : ∀k[1 ≤ k]. T k → Bool = \"fun _ -> true\"\n" ^
           "let f x = let _ = need_pos x in let A n = x in True");
        assert_rejects "nested constructor inside tuple let pattern is rejected" Unreachable_arm
          (header ^ "let f : T 1 → Bool → Bool = fun x b -> let (A n, y) = (x, b) in y");
        assert_rejects "constructor inside as-pattern let is rejected" Unreachable_arm
          (header ^ "let f : T 1 → Bool = fun x -> let (z as A n) = x in True");
        (* A let whose RHS unconditionally evaluates to assert false stays exempt,
           including an immediate match whose arms all evaluate to assert false. *)
        assert_scheme ~check:true "Seed → Bool" "g"
          (pick_seed ^ header ^
           "let g = function Pick n when 1 <= n -> let A m = (let _ = 0 in assert false) in True | _ -> False");
        assert_scheme ~check:true "Seed → Bool" "g"
          (pick_seed ^ header ^
           "let g = function Pick n when 1 <= n -> let A m = (match True with _ -> assert false) in True | _ -> False");
        assert_scheme ~check:true "Seed → Bool" "g"
          (pick_seed ^ header ^
           "let g = function Pick n when 1 <= n -> let _ = (let A m = (match True with _ -> assert false) in True) in assert false | _ -> False");
        assert_rejects "immediate match returning a lambda does not exempt real code" Unreachable_arm
          (pick_seed ^
           "let g = function Pick n when 1 <= n -> let unused = (match True with _ -> fun x -> assert false) in True | _ -> False");
        (* An irrefutable single-constructor let binding stays exempt, while a
           single constructor that refines an index or wraps a refutable field is checked. *)
        let box_header = "datatype Box\ndatacons Wrap : Bool ⟶ Box\n" in
        assert_scheme ~check:true "Seed → Bool" "g"
          (pick_seed ^ box_header ^
           "let g = function Pick n when 1 <= n -> let _ = (let Wrap b = Wrap True in b) in assert false | _ -> False");
        assert_rejects "single constructor with numeric refinement is still checked" Unreachable_arm
          ("datatype Only : int\n" ^
           "datacons Only : ∀k[k = 0]. Integer k ⟶ Only k\n" ^
           "let f : Only 1 → Bool = fun x -> let Only n = x in True");
        assert_rejects "single unrefined constructor wrapping a refutable field is still checked" Unreachable_arm
          (header ^
           "datatype WrapT : int\n" ^
           "datacons WrapT : ∀k. T k ⟶ WrapT k\n" ^
           "let f : WrapT 1 → Bool = fun w -> let WrapT (A n) = w in True");
        (* Irrefutable tuple and single-constructor let bindings inside a dead arm
           add no extra ArmCheck reports. *)
        let count_reports source =
          let seen = ref [] in
          Terms.reset_state ();
          Infer.reset_state ();
          let program = InvarGenT.parse (Lexing.from_string source) in
          let solver = selected_solve
              ~on_unreachable_arm:(fun _ loc -> seen := loc :: !seen) [] in
          ignore (infer_program ~solver program);
          List.length !seen in
        assert_equal ~printer:string_of_int 1
          (count_reports
             (pick_seed ^
              "let g = function Pick n when 1 <= n -> let (a, b) = (n, n) in True | _ -> False"));
        assert_equal ~printer:string_of_int 1
          (count_reports
             (pick_seed ^ box_header ^
              "let g = function Pick n when 1 <= n -> let Wrap b = Wrap True in b | _ -> False")));
      "#333: unreachable refutable toplevel let is rejected by default and accepted under -allow_dead_code" >:: (fun () ->
        let header =
          "datatype T : int\n" ^
          "datacons A : ∀k[k = 0]. Integer k ⟶ T k\n" ^
          "datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k\n" in
        let dead = header ^ "let A n = B 1" in
        let check_rejected ?check label =
          let saved_flags = Defs.save_solver_flags () in
          Defs.clear_solver_flags ();
          Fun.protect ~finally:(fun () -> Defs.restore_solver_flags saved_flags) (fun () ->
              match infer_source ?check dead with
              | _ -> assert_failure (label ^ ": expected unreachable arm rejection")
              | exception Terms.Contradiction (Defs.Num_sort, msg, None, loc) ->
                assert_equal ~printer:(fun s -> s) Invargent_search.Problem.unreachable_arm_msg msg;
                let flags = Defs.save_solver_flags () in
                assert_equal ~msg:(label ^ ": only deadcode_flag should be set")
                  { Defs.empty_solver_flags with deadcode = true } flags;
                assert_equal ~printer:string_of_int 4 loc.Defs.beg_pos.Lexing.pos_lnum;
                assert_equal ~printer:string_of_int 4
                  (loc.Defs.beg_pos.Lexing.pos_cnum - loc.Defs.beg_pos.Lexing.pos_bol)
              | exception exn ->
                assert_failure (label ^ ": unexpected " ^ Terms.pr_to_str Terms.pr_exception exn)) in
        check_rejected "default";
        check_rejected ~check:false "with -no_check";
        (* Verify CLI reports Unreachable match arm with -allow_dead_code hint and lifts it. *)
        let status_def, out_def = run_invargent_cli_on_source ["-no_ml"] dead in
        assert_equal (Unix.WEXITED 2) status_def;
        assert_bool ("expected Unreachable match arm in:\n" ^ out_def)
          (contains out_def "Unreachable match arm");
        assert_bool ("expected -allow_dead_code hint in:\n" ^ out_def)
          (contains out_def "To allow unreachable branches, try -allow_dead_code.");
        assert_bool ("unexpected budget hint in:\n" ^ out_def)
          (not (contains out_def "Perhaps increase"));
        let status_ok, out_ok = run_invargent_cli_on_source ["-allow_dead_code"] dead in
        assert_equal ~msg:out_ok (Unix.WEXITED 0) status_ok;
        (* Under -allow_dead_code, the binding is inferred, checked, usable downstream, and compiles. *)
        with_nodeadcode false (fun () ->
            let sigs, annot = infer_source (dead ^ "\nlet m = n + 1") in
            let n_sig = Format.asprintf "%a" Terms.pr_typscheme (List.assoc "n" sigs) in
            let m_sig = Format.asprintf "%a" Terms.pr_typscheme (List.assoc "m" sigs) in
            assert_bool n_sig (signature_tokens "Integer 1" = signature_tokens n_sig);
            assert_bool m_sig (signature_tokens "Integer 2" = signature_tokens m_sig);
            InvarGenT.check_annotated annot;
            ignore (compile_exported_ml annot));
        (* A reachable neighbouring toplevel binding stays accepted and runs. *)
        let reachable =
          header ^
          "let A n = A 0\n" ^
          "external let check : Integer 0 → Integer 0 = \"fun n -> assert (n = 0); n\"\n" ^
          "let ok = check n" in
        let sigs, annot = infer_source reachable in
        let actual = Format.asprintf "%a" Terms.pr_typscheme (List.assoc "n" sigs) in
        assert_bool actual (signature_tokens "Integer 0" = signature_tokens actual);
        check_and_run annot);
      "#333: toplevel refutable let check covers polymorphic RHS, non-value packing, nested patterns, order sort, and exemptions" >:: (fun () ->
        let header =
          "datatype T : int\n" ^
          "datacons A : ∀k[k = 0]. Integer k ⟶ T k\n" ^
          "datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k\n" in
        let check_lifted source =
          with_nodeadcode false (fun () ->
              let sigs, annot = infer_source source in
              InvarGenT.check_annotated annot;
              ignore (compile_exported_ml annot);
              sigs) in
        let poly_dead =
          header ^
          "external let mk_pos_val : ∀k[1 ≤ k]. T k = \"B 1\"\n" ^
          "let A n = mk_pos_val" in
        assert_rejects "polymorphic precondition 1 <= k kills toplevel let A n"
          Unreachable_arm poly_dead;
        let poly_sigs = check_lifted poly_dead in
        let poly_n = Format.asprintf "%a" Terms.pr_typscheme (List.assoc "n" poly_sigs) in
        assert_bool poly_n (signature_tokens "Integer 0" = signature_tokens poly_n);
        let tuple_dead = header ^ "let (A n, y) = (B 1, True)" in
        assert_rejects "nested constructor inside toplevel tuple let is rejected"
          Unreachable_arm tuple_dead;
        let tuple_sigs = check_lifted tuple_dead in
        let tuple_y = Format.asprintf "%a" Terms.pr_typscheme (List.assoc "y" tuple_sigs) in
        assert_bool tuple_y (signature_tokens "Bool" = signature_tokens tuple_y);
        assert_rejects "constructor inside toplevel as-pattern let is rejected"
          Unreachable_arm (header ^ "let (z as A n) = B 1");
        let wild_dead = header ^ "let A _ = B 1" in
        assert_rejects "wildcard-field refutable toplevel let is rejected"
          Unreachable_arm wild_dead;
        ignore (check_lifted wild_dead);
        let exist_nonval =
          "datatype T : int\n" ^
          "datacons A : ∀a, k[k = 0]. a * Integer k ⟶ T k\n" ^
          "datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k\n" ^
          "external let mk_b : () → T 1 = \"fun () -> B 1\"\n" ^
          "let A (x, n) = mk_b ()" in
        assert_rejects "non-value toplevel refutable let with existential field is rejected"
          Unreachable_arm exist_nonval;
        ignore (check_lifted exist_nonval);
        let order_dead =
          "order Lo <= Hi\n" ^
          "datatype O : order\n" ^
          "datacons OLo : ∀o[o = Lo]. O o\n" ^
          "datacons OHi : ∀o[o = Hi]. O o\n" ^
          "let OLo = OHi" in
        (match infer_source order_dead with
         | _ -> assert_failure "order toplevel let: expected unreachable arm rejection"
         | exception Terms.Contradiction (Defs.Order_sort, msg, None, _) ->
           assert_equal ~printer:(fun s -> s) Invargent_search.Problem.unreachable_arm_msg msg
         | exception exn ->
           assert_failure ("order toplevel let: unexpected " ^ Terms.pr_to_str Terms.pr_exception exn));
        ignore (check_lifted order_dead);
        (* Type-index clashes stay Type_mismatch under both default flags and
           -allow_dead_code because OCaml retains GADT type indices, whereas
           numeric mismatches inside a type index are erased by OCaml and
           still lift under -allow_dead_code. *)
        let type_idx_dead =
          "datatype Tag : type\n" ^
          "datacons A : Tag Bool\n" ^
          "datacons B : Tag String\n" ^
          "let A = B" in
        assert_rejects "type-index mismatch in toplevel let stays Type_mismatch by default"
          Type_mismatch type_idx_dead;
        with_nodeadcode false (fun () ->
            assert_rejects "type-index mismatch in toplevel let stays Type_mismatch under -allow_dead_code"
              Type_mismatch type_idx_dead);
        let mixed_idx_dead =
          "datatype Tag : type * int\n" ^
          "datacons A : ∀k[k = 0]. Tag (Bool, k)\n" ^
          "datacons B : ∀k[1 ≤ k]. Tag (String, k)\n" ^
          "let A = B" in
        assert_rejects "mixed type+numeric mismatch stays Type_mismatch by default"
          Type_mismatch mixed_idx_dead;
        let box_num_dead =
          "datatype Box : type\n" ^
          "datacons A : Integer 0 ⟶ Box (Integer 0)\n" ^
          "datacons B : Integer 1 ⟶ Box (Integer 1)\n" ^
          "let A n = B 1" in
        assert_rejects "numeric mismatch inside type index reports Unreachable_arm"
          Unreachable_arm box_num_dead;
        ignore (check_lifted box_num_dead);
        assert_rejects "toplevel single constructor with numeric refinement is checked"
          Unreachable_arm
          ("datatype Only : int\n" ^
           "datacons Only : ∀k[k = 0]. Integer k ⟶ Only k\n" ^
           "external let bad_only : Only 1 = \"Only 0\"\n" ^
           "let Only n = bad_only");
        assert_rejects "toplevel single unrefined constructor wrapping a refutable field is checked"
          Unreachable_arm
          (header ^
           "datatype WrapT : int\n" ^
           "datacons WrapT : ∀k. T k ⟶ WrapT k\n" ^
           "let WrapT (A n) = WrapT (B 1)");
        (* Reachable assert false stays rejected as Reachable_assert, not Unreachable_arm. *)
        assert_rejects "toplevel let whose RHS reaches assert false stays Reachable_assert"
          Reachable_assert
          (header ^ "let A n = (let _ = 0 in assert false)");
        (* Irrefutable toplevel patterns stay accepted and report zero unreachable arms,
           while on_unreachable_arm finishes cleanly on a dead toplevel refutable let. *)
        let count_reports source =
          let seen = ref [] in
          Terms.reset_state ();
          Infer.reset_state ();
          let program = InvarGenT.parse (Lexing.from_string source) in
          let solver = selected_solve
              ~on_unreachable_arm:(fun _ loc -> seen := loc :: !seen) [] in
          ignore (infer_program ~solver program);
          List.length !seen in
        assert_equal ~printer:string_of_int 1 (count_reports (header ^ "let A n = B 1"));
        let box_prog =
          "datatype Box\n" ^
          "datacons Wrap : Bool ⟶ Box\n" ^
          "let Wrap b = Wrap True\n" ^
          "let (x, y) = (1, 2)" in
        assert_equal ~printer:string_of_int 0 (count_reports box_prog);
        let _, box_annot = infer_source box_prog in
        check_and_run box_annot);
      "#389: an unconditional type mismatch gets no -allow_dead_code hint" >:: (fun () ->
        let mismatch = tag_decls ^ "let A = B" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] mismatch;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] mismatch);
      "#389: a mismatch in a reachable arm gets no -allow_dead_code hint" >:: (fun () ->
        assert_cli_rejects_without_hint ~expect:type_mismatch []
          (tag_pair_decls ^
           "external let as_string : Tag String → Bool = \"fun _ -> true\"\n" ^
           "let f = match Both (A, A) with\n" ^
           "  | Both (A, x) -> as_string x\n" ^
           "  | _ -> False"));
      "#389: a dead arm gets the -allow_dead_code hint" >:: (fun () ->
        assert_cli_dead_arm_hint
          (tag_pair_decls ^
           "let f = match Both (A, A) with\n" ^
           "  | Both (A, B) -> \"dead\"\n" ^
           "  | _ -> True"));
      "#440: existential disjunct checks do not suggest -allow_dead_code" >:: (fun () ->
        let header =
          input_file (example_path "filter" ^ ".gadt") ^
          "datatype Tag : type\n" ^
          "datacons A : Tag Bool\n" ^
          "datacons B : Tag String\n" ^
          "datatype Pair\n" ^
          "datacons Both : ∀a. Tag a * Tag a ⟶ Pair\n" ^
          "external let as_string : Tag String → Bool = \"fun _ -> true\"\n" in
        let mismatch = "Contradiction in type: Type mismatch" in
        (* A live mismatch in the body of an existential [let]. Testing the
           [let]'s candidate disjuncts refutes the wrong ones on branch
           contradictions, which used to set the flag. *)
        let body_mismatch =
          header ^
          "let bad xs = let ys = filter (fun _ -> True) xs in as_string A" in
        assert_cli_rejects_without_hint ~expect:mismatch [] body_mismatch;
        assert_cli_rejects_without_hint ~expect:mismatch ["-allow_dead_code"]
          body_mismatch;
        (* [assert false] beside the [let] makes [simplify_brs] skip the
           conjunction, so the mismatch first surfaces when [solve_dsj]
           unifies the guard of the [let]. *)
        let guard_mismatch =
          header ^
          "let bad xs = (as_string A, assert false,\n" ^
          "  let ys = filter (fun _ -> True) xs in True)" in
        assert_cli_rejects_without_hint ~expect:mismatch [] guard_mismatch;
        assert_cli_rejects_without_hint
          ~expect:"No valid disjunct, check existential type use"
          ["-allow_dead_code"] guard_mismatch;
        (* A dead arm beside an existential [let] keeps the hint, and the
           flag admits it. *)
        assert_cli_dead_arm_hint
          (header ^
           "let f xs = match Both (A, A) with\n" ^
           "  | Both (A, B) -> \"dead\"\n" ^
           "  | _ -> let ys = filter (fun _ -> True) xs in True"));
      "#475: plain dead arm on a constant scrutinee admits under -allow_dead_code" >:: (fun () ->
        let shape2 =
          tag_decls ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> False" in
        assert_cli_dead_arm_hint shape2;
        with_nodeadcode false (fun () ->
            let gamma, annot = infer_source shape2 in
            Checker.check_program annot;
            assert_equal ~printer:(fun s -> s) "Bool"
              (Terms.pr_to_str Terms.pr_typscheme (List.assoc "g" gamma));
            ignore (compile_exported_ml ~run_suffix:"let () = assert g" annot));
        assert_cli_dead_arm_hint
          (tag_decls ^
           "let g = match B with\n" ^
           "  | B -> True\n" ^
           "  | A -> \"dead\"");
        (* A dead arm with a different return type inside a constrained return
           context stays admitted, and nonconflicting tuple entry bindings stay
           usable at their real type. *)
        assert_cli_dead_arm_hint
          (tag_decls ^
           "external let id_bool : Bool → Bool = \"fun b -> b\"\n" ^
           "let g = id_bool (match B with\n" ^
           "  | B -> True\n" ^
           "  | A -> \"dead\")");
        assert_cli_dead_arm_hint
          (tag_decls ^
           "external let as_bool : Tag Bool → Bool = \"fun _ -> true\"\n" ^
           "let g = match (B, A) with\n" ^
           "  | (A, x) -> as_bool x\n" ^
           "  | _ -> True");
        (* Two dead sibling arms with different result types must not share a
           dead-arm validation group and constrain each other. *)
        let two_dead_siblings =
          "datatype Tag3 : type\n" ^
          "datacons A3 : Tag3 Bool\n" ^
          "datacons B3 : Tag3 String\n" ^
          "datacons C3 : Tag3 Bool\n" ^
          "let g = match B3 with\n" ^
          "  | B3 -> True\n" ^
          "  | A3 -> False\n" ^
          "  | C3 -> \"dead\"" in
        assert_cli_dead_arm_hint two_dead_siblings;
        assert_cli_dead_arm_hint
          (tag_pair_decls ^
           "let g = function\n" ^
           "  | Both (B, x) -> (match x with | B -> True | A -> False)\n" ^
           "  | _ -> True");
        (* Arms nested inside a dead arm inherit deadness even when the
           intermediate dead body uses the impossible refinement. *)
        let nested_in_dead =
          tag_decls ^
          "external let as_bool : Tag Bool → Bool = \"fun _ -> true\"\n" ^
          "let g = let x = B in\n" ^
          "  match x with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match as_bool x with True -> False | False -> True)" in
        assert_cli_dead_arm_hint nested_in_dead;
        (* A local [let rec] definition inside a dead arm keeps its predicate
           registration when no unresolved call depends on it. *)
        let dead_letrec =
          tag_decls ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> let rec f x = x in True" in
        assert_cli_dead_arm_hint dead_letrec;
        (* A valid dead inner arm after a local [let] inside a dead arm stays
           admitted (both with an ordinary body and using its own refinement). *)
        let dead_inner_after_let =
          tag_decls ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> let y = A in (match y with A -> True | B -> False)" in
        assert_cli_dead_arm_hint dead_inner_after_let;
        let dead_inner_refines_let =
          tag_decls ^
          "external let as_string : Tag String → Bool = \"fun _ -> true\"\n" ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> let y = A in (match y with A -> True | B -> as_string y)" in
        assert_cli_dead_arm_hint dead_inner_refines_let;
        (* Self-contradictory sibling inner arms under a live outer constructor
           arm get separate dead-arm ids so their return types do not clash. *)
        let self_contra_under_live =
          "datatype Tag3 : type\n" ^
          "datacons A3 : Tag3 Bool\n" ^
          "datacons B3 : Tag3 String\n" ^
          "datacons C3 : Tag3 Bool\n" ^
          "datatype Pair3 : type\n" ^
          "datacons Both3 : ∀a. Tag3 a * Tag3 a ⟶ Pair3 a\n" ^
          "let g = fun t p -> match t with\n" ^
          "  | A3 -> (match p with\n" ^
          "      | Both3 (A3, B3) -> False\n" ^
          "      | Both3 (C3, B3) -> \"dead\"\n" ^
          "      | _ -> True)\n" ^
          "  | _ -> True" in
        assert_cli_dead_arm_hint self_contra_under_live;
        (* Two dead inner sibling arms inside an outer dead arm also stay in
           separate nested validation groups. *)
        let two_dead_nested_siblings =
          "datatype Tag3 : type\n" ^
          "datacons A3 : Tag3 Bool\n" ^
          "datacons B3 : Tag3 String\n" ^
          "datacons C3 : Tag3 Bool\n" ^
          "let g = match B3 with\n" ^
          "  | B3 -> True\n" ^
          "  | A3 -> (match B3 with\n" ^
          "      | B3 -> True\n" ^
          "      | A3 -> False\n" ^
          "      | C3 -> \"dead\")" in
        assert_cli_dead_arm_hint two_dead_nested_siblings;
        (* A less-specific live inner arm stays admitted when all branches
           agree on the result type. *)
        let less_specific_inner_ok =
          "datatype TagAny : type\n" ^
          "datacons AAny : TagAny Bool\n" ^
          "datacons BAny : TagAny String\n" ^
          "datacons AnyTag : ∀a. TagAny a\n" ^
          "let g t = match BAny with\n" ^
          "  | BAny -> True\n" ^
          "  | AAny -> (match t with AAny -> True | AnyTag -> True | BAny -> False)" in
        assert_cli_dead_arm_hint less_specific_inner_ok;
        (* A nested dead arm inside a constrained return context keeps the same
           return-type isolation as a top-level dead arm, while captured
           enclosing variable types stay usable at their real type. *)
        let nested_dead_constrained_ret =
          tag_decls ^
          "external let id_bool : Bool → Bool = \"fun b -> b\"\n" ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> id_bool (match B with B -> True | A -> \"dead\")" in
        assert_cli_dead_arm_hint nested_dead_constrained_ret;
        let captured_var_ok =
          tag_decls ^
          "external let id_string : String → String = \"fun s -> s\"\n" ^
          "let g x = (id_string x, match B with B -> True | A -> id_string x)" in
        assert_cli_dead_arm_hint captured_var_ok;
        (* More than 16 mutually incompatible GADT inner arms stay admitted when
           the 17th refinement's branches agree. *)
        let many_disjoint_header =
          let indices = List.init 17 (fun i -> i + 1) in
          String.concat "\n"
            (List.map (fun i -> Printf.sprintf "datatype P%d" i) indices
             @ ["datatype K : type"]
             @ List.map (fun i -> Printf.sprintf "datacons K%d : K P%d" i i)
                 (List.init 16 (fun i -> i + 1))
             @ ["datacons K17a : K P17"; "datacons K17b : K P17"]) ^ "\n" in
        let many_disjoint_ok =
          tag_decls ^ many_disjoint_header ^
          "let g k = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match k with\n" ^
          String.concat "\n"
            (List.init 16 (fun i -> Printf.sprintf "      | K%d -> True" (i + 1))) ^
          "\n      | K17a -> True\n      | K17b -> False)" in
        assert_cli_dead_arm_hint many_disjoint_ok;
        (* Captured [let] bindings whose RHS matches produce [Tag Bool] stay
           admitted when used at [Tag Bool] in both top-level and nested dead
           arms. *)
        let let_match_outside_ok =
          tag_decls ^
          "external let as_bool : Tag Bool → Bool = \"fun _ -> true\"\n" ^
          "let g =\n" ^
          "  let y = (match True with True -> A | False -> A) in\n" ^
          "  match B with B -> True | A -> as_bool y" in
        assert_cli_dead_arm_hint let_match_outside_ok;
        let let_match_nested_ok =
          tag_decls ^
          "external let as_bool : Tag Bool → Bool = \"fun _ -> true\"\n" ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A ->\n" ^
          "    let y = (match True with True -> A | False -> A) in\n" ^
          "    match B with B -> True | A -> as_bool y" in
        assert_cli_dead_arm_hint let_match_nested_ok;
        (* Opaque external tuple scrutinee keeps its nonconflicting sibling
           field usable at its real type. *)
        let external_tuple_ok =
          tag_decls ^
          "external let pair : (Tag String, Tag Bool) = \"(B, A)\"\n" ^
          "external let as_bool : Tag Bool → Bool = \"fun _ -> true\"\n" ^
          "let g = match pair with (A, x) -> as_bool x | _ -> True" in
        assert_cli_dead_arm_hint external_tuple_ok;
        (* Opening an existential type package without specializing its witness
           stays admitted. *)
        let hide_open_ok =
          tag_decls ^
          input_file (example_path "packed_closure" ^ ".gadt") ^
          "\nlet g = match B with B -> True | A -> let h = hide R in True" in
        assert_cli_dead_arm_hint hide_open_ok;
        (* Unpacking existential constructor patterns without specializing or
           escaping their hidden witnesses stays admitted. *)
        let hidden_ctor_type_ok =
          tag_decls ^
          "datatype Hidden\n" ^
          "datacons Wrap : ∀a. a ⟶ Hidden\n" ^
          "let g h = match B with B -> True | A -> (match h with Wrap _ -> True)" in
        assert_cli_dead_arm_hint hidden_ctor_type_ok;
        let hidden_ctor_num_ok =
          tag_decls ^ hidden_wrap ^
          "let g h = match B with B -> True | A -> (match h with Wrap _ -> True)" in
        assert_cli_dead_arm_hint hidden_ctor_num_ok;
        (* Positive typing control for [div2 2]: valid in a live arm alongside
           a type-only dead arm. *)
        let div2_live_ok =
          tag_decls ^
          "external let div2 : ∀k. Integer (2 k) → Integer k = \"fun i -> i / 2\"\n" ^
          "let g = match B with B -> let _ = div2 2 in True | A -> False" in
        assert_cli_dead_arm_hint div2_live_ok;
        with_nodeadcode false (fun () ->
            let gamma, annot = infer_source div2_live_ok in
            Checker.check_program annot;
            assert_equal ~printer:(fun s -> s) "Bool"
              (Terms.pr_to_str Terms.pr_typscheme (List.assoc "g" gamma));
            ignore (compile_exported_ml ~run_suffix:"let () = assert g" annot)));
      "#475: dead arm opening an existential package admits type-only and numeric packages" >:: (fun () ->
        let header =
          input_file (example_path "filter" ^ ".gadt") ^
          tag_pair_decls ^
          "external let as_bool : Tag Bool → Bool = \"fun _ -> true\"\n" in
        let shape1 =
          header ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> let ys = filter (fun _ -> True) LNil in True" in
        assert_cli_dead_arm_hint shape1;
        with_nodeadcode false (fun () ->
            let gamma, annot = infer_source shape1 in
            Checker.check_program annot;
            assert_equal ~printer:(fun s -> s) "Bool"
              (Terms.pr_to_str Terms.pr_typscheme (List.assoc "g" gamma));
            ignore (compile_exported_ml ~run_suffix:"let () = assert g" annot));
        assert_cli_dead_arm_hint
          (header ^
           "let g = match Both (A, A) with\n" ^
           "  | Both (A, B) -> let ys = filter (fun _ -> True) LNil in True\n" ^
           "  | _ -> True");
        assert_cli_dead_arm_hint
          (tag_pair_decls ^
           input_file (example_path "packed_closure" ^ ".gadt") ^
           "\nlet g = match Both (A, A) with\n" ^
           "  | Both (A, B) -> let h = hide R in True\n" ^
           "  | _ -> True");
        assert_cli_dead_arm_hint
          (header ^
           "let g = function\n" ^
           "  | Both (B, x) -> (match x with\n" ^
           "      | B -> True\n" ^
           "      | A -> let ys = filter (fun _ -> True) LNil in True)\n" ^
           "  | _ -> True");
        assert_cli_dead_arm_hint
          (header ^
           "let g = match B with\n" ^
           "  | B -> True\n" ^
           "  | A ->\n" ^
           "    let ys = filter (fun _ -> True) LNil in\n" ^
           "    let zs = filter (fun _ -> True) ys in\n" ^
           "    True");
        (* Type-only existential packages and [let] bindings stay admitted. *)
        let type_pack_shape =
          tag_decls ^
          input_file (example_path "packed_closure" ^ ".gadt") ^
          "\nlet g = match B with B -> True | A -> let h = hide R in True" in
        assert_cli_dead_arm_hint type_pack_shape;
        with_nodeadcode false (fun () ->
            let gamma, annot = infer_source type_pack_shape in
            Checker.check_program annot;
            assert_equal ~printer:(fun s -> s) "Bool"
              (Terms.pr_to_str Terms.pr_typscheme (List.assoc "g" gamma));
            ignore (compile_exported_ml ~run_suffix:"let () = assert g" annot));
        assert_cli_dead_arm_hint
          (header ^
           "let g = match B with\n" ^
           "  | B -> True\n" ^
           "  | A -> let y = True in y");
        let refinement_let =
          header ^
          "let g = let x = B in\n" ^
          "  match x with\n" ^
          "  | B -> True\n" ^
          "  | A -> let y = as_bool x in y" in
        assert_cli_dead_arm_hint refinement_let;
        (* When [guard_cnj] itself clashes via a dead refinement, [let_cnj]
           still governs package opening on a valid type-only binding. *)
        assert_cli_dead_arm_hint
          (tag_decls ^
           "external let as_string : Tag String → Bool = \"fun _ -> true\"\n" ^
           "external let as_bool : Tag Bool → Bool = \"fun _ -> true\"\n" ^
           "let pack = efunction | (x, True) -> let _ = as_bool x in A | (x, False) -> let _ = as_bool x in B\n" ^
           "let f x = (as_string x, match x with\n" ^
           "  | B -> True\n" ^
           "  | A -> let y = pack (x, True) in True)");
        (* Sibling pattern bindings keep linking [p] to a type-only package
           when only the first tuple component clashes. *)
        assert_cli_dead_arm_hint
          (tag_decls ^
           input_file (example_path "packed_closure" ^ ".gadt") ^
           "\nlet g = match (B, hide R) with\n" ^
           "  | (A, p) -> let ys = p in True\n" ^
           "  | _ -> True");
        (* Nested payload pattern under a type-only existential package. *)
        let guarded_pack_ok =
          tag_decls ^
          "let pack_aux = efunction | (x, True) -> (x, A) | (x, False) -> (x, B)\n" ^
          "let pack x = pack_aux (x, True)\n" ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> let (s, _) = pack \"s\" in True" in
        assert_cli_dead_arm_hint guarded_pack_ok);
      "#475: dead-arm admission keeps live and internal mismatches rejected" >:: (fun () ->
        let header =
          input_file (example_path "filter" ^ ".gadt") ^
          tag_pair_decls ^
          "external let as_string : Tag String → Bool = \"fun _ -> true\"\n" in
        let internal_mismatch =
          tag_decls ^
          "external let as_string : Tag String → Bool = \"fun _ -> true\"\n" ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> as_string A" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] internal_mismatch;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] internal_mismatch;
        (* Type mismatches across a local [let] inside a dead arm stay rejected
           and get no [-allow_dead_code] hint. *)
        let let_mismatch_const =
          tag_decls ^
          "external let as_string : Tag String → Bool = \"fun _ -> true\"\n" ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> let y = A in as_string y" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] let_mismatch_const;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] let_mismatch_const;
        let let_mismatch_both =
          tag_pair_decls ^
          "external let as_string : Tag String → Bool = \"fun _ -> true\"\n" ^
          "let g = match Both (A, A) with\n" ^
          "  | Both (A, B) -> let y = A in as_string y\n" ^
          "  | _ -> True" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] let_mismatch_both;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] let_mismatch_both;
        let let_tuple_mismatch =
          tag_decls ^
          "external let as_string : Tag String → Bool = \"fun _ -> true\"\n" ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> let (y, z) = (A, B) in as_string y" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] let_tuple_mismatch;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] let_tuple_mismatch;
        (* A match in the RHS of a local [let] inside a dead arm must still
           reject when its branches disagree with the continuation's use. *)
        let let_rhs_match_mismatch =
          tag_decls ^
          "external let as_string : Tag String → Bool = \"fun _ -> true\"\n" ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> let y = (match True with True -> A | False -> A) in as_string y" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] let_rhs_match_mismatch;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] let_rhs_match_mismatch;
        (* A dead inner arm must keep unrelated local [let] bindings intact. *)
        let dead_inner_unrelated_let =
          tag_decls ^
          "external let as_string : Tag String → Bool = \"fun _ -> true\"\n" ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> let y = A in (match B with B -> True | A -> as_string y)" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] dead_inner_unrelated_let;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] dead_inner_unrelated_let;
        let dead_inner_nested_let =
          tag_decls ^
          "external let as_string : Tag String → Bool = \"fun _ -> true\"\n" ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> let y = A in (match B with B -> True | A -> let z = A in as_string z)" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] dead_inner_nested_let;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] dead_inner_nested_let;
        (* Compatible live inner branches inside a dead arm must agree jointly
           on their shared result type (including three-way inconsistencies
           where every pair unifies). *)
        let compat_inner_mismatch =
          "datatype Tag3 : type\n" ^
          "datacons A3 : Tag3 Bool\n" ^
          "datacons B3 : Tag3 String\n" ^
          "datacons C3 : Tag3 Bool\n" ^
          "let g t = match B3 with\n" ^
          "  | B3 -> True\n" ^
          "  | A3 -> (match t with A3 -> True | C3 -> \"bad\" | B3 -> True)\n" ^
          "  | C3 -> True" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] compat_inner_mismatch;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] compat_inner_mismatch;
        let three_way_inner_mismatch =
          "datatype Tag4 : type\n" ^
          "datacons A4 : Tag4 Bool\n" ^
          "datacons B4 : Tag4 String\n" ^
          "datacons C4 : Tag4 Bool\n" ^
          "datacons D4 : Tag4 Bool\n" ^
          "let g t x y z = match B4 with\n" ^
          "  | B4 -> (True, True)\n" ^
          "  | A4 -> (match t with\n" ^
          "      | A4 -> (True, x)\n" ^
          "      | C4 -> (y, \"s\")\n" ^
          "      | D4 -> (z, z)\n" ^
          "      | B4 -> (True, True))\n" ^
          "  | C4 -> (True, True)\n" ^
          "  | D4 -> (True, True)" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] three_way_inner_mismatch;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] three_way_inner_mismatch;
        (* A less-specific live inner branch must stay standalone so a later
           branch incompatible with earlier stronger branches still clashes. *)
        let less_specific_inner_mismatch =
          "datatype TagAny : type\n" ^
          "datacons AAny : TagAny Bool\n" ^
          "datacons BAny : TagAny String\n" ^
          "datacons AnyTag : ∀a. TagAny a\n" ^
          "let g t = match BAny with\n" ^
          "  | BAny -> True\n" ^
          "  | AAny -> (match t with AAny -> True | AnyTag -> True | BAny -> \"bad\")" in
        assert_cli_rejects_without_hint ~expect:type_mismatch []
          less_specific_inner_mismatch;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] less_specific_inner_mismatch;
        (* Compatible branches nested inside a dead inner arm must be validated
           together rather than one by one. *)
        let nested_dead_inner_mismatch =
          tag_decls ^
          "let g t = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match B with\n" ^
          "      | B -> True\n" ^
          "      | A -> (match t with True -> True | False -> \"bad\"))" in
        assert_cli_rejects_without_hint ~expect:type_mismatch []
          nested_dead_inner_mismatch;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] nested_dead_inner_mismatch;
        (* Captured enclosing variable types stay enforced inside a dead arm
           even when the variable does not occur in the arm's pattern premise. *)
        let captured_var_mismatch =
          tag_decls ^
          "external let id_string : String → String = \"fun s -> s\"\n" ^
          "external let id_bool : Bool → Bool = \"fun b -> b\"\n" ^
          "let g x = (id_string x, match B with B -> True | A -> id_bool x)" in
        assert_cli_rejects_without_hint ~expect:type_mismatch []
          captured_var_mismatch;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] captured_var_mismatch;
        (* Disjoint inner refinements must not saturate a small group limit and
           let a 17th refinement's mismatch slip past dead-arm validation. *)
        let many_disjoint_mismatch =
          let indices = List.init 17 (fun i -> i + 1) in
          tag_decls ^
          String.concat "\n"
            (List.map (fun i -> Printf.sprintf "datatype P%d" i) indices
             @ ["datatype K : type"]
             @ List.map (fun i -> Printf.sprintf "datacons K%d : K P%d" i i)
                 (List.init 16 (fun i -> i + 1))
             @ ["datacons K17a : K P17"; "datacons K17b : K P17"]) ^ "\n" ^
          "let g k = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match k with\n" ^
          String.concat "\n"
            (List.init 16 (fun i -> Printf.sprintf "      | K%d -> True" (i + 1))) ^
          "\n      | K17a -> True\n      | K17b -> \"bad\")" in
        assert_cli_rejects_without_hint ~expect:type_mismatch []
          many_disjoint_mismatch;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] many_disjoint_mismatch;
        (* Captured [let] bindings whose RHS branches produce [Tag Bool] must
           stay enforced across both top-level and nested dead-arm boundaries. *)
        let let_match_outside_mismatch =
          tag_decls ^
          "external let as_string : Tag String → Bool = \"fun _ -> true\"\n" ^
          "let g =\n" ^
          "  let y = (match True with True -> A | False -> A) in\n" ^
          "  match B with B -> True | A -> as_string y" in
        assert_cli_rejects_without_hint ~expect:type_mismatch []
          let_match_outside_mismatch;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] let_match_outside_mismatch;
        let let_match_nested_mismatch =
          tag_decls ^
          "external let as_string : Tag String → Bool = \"fun _ -> true\"\n" ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A ->\n" ^
          "    let y = (match True with True -> A | False -> A) in\n" ^
          "    match B with B -> True | A -> as_string y" in
        assert_cli_rejects_without_hint ~expect:type_mismatch []
          let_match_nested_mismatch;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] let_match_nested_mismatch;
        let assert_located_refusal = assert_cli_dead_arm_located_refusal in
        (* When dead-arm validation would need to combine multiple enclosing
           live branches together, refuse with a source location and no hint. *)
        let joint_enclosing_mismatch =
          tag_decls ^
          "external let same : ∀a. (a, a) → Bool = \"fun _ -> true\"\n" ^
          "let g t x y =\n" ^
          "  let v = (match t with True -> (True, x) | False -> (y, \"s\")) in\n" ^
          "  match B with B -> True | A -> same v" in
        assert_located_refusal ~expect:"multiple enclosing branches"
          joint_enclosing_mismatch;
        let joint_enclosing_agreeing =
          tag_decls ^
          "external let same : ∀a. (a, a) → Bool = \"fun _ -> true\"\n" ^
          "let g t x y =\n" ^
          "  let v = (match t with True -> (True, x) | False -> (y, True)) in\n" ^
          "  match B with B -> True | A -> same v" in
        assert_located_refusal ~expect:"multiple enclosing branches"
          joint_enclosing_agreeing;
        (* A dependency chain across two enclosing matches also requires
           combining enclosing branches and must get a located refusal. *)
        let chained_enclosing_mismatch =
          tag_decls ^
          "external let as_string : Tag String → Bool = \"fun _ -> true\"\n" ^
          "let g =\n" ^
          "  let x = (match True with True -> A | False -> A) in\n" ^
          "  let y = (match True with True -> x | False -> x) in\n" ^
          "  match B with B -> True | A -> as_string y" in
        assert_located_refusal ~expect:"multiple enclosing branches"
          chained_enclosing_mismatch;
        let assert_numeric_contradiction =
          assert_located_refusal ~expect:"Contradiction in num" in
        let assert_witness_refusal =
          assert_located_refusal ~expect:"cannot specialize opened existential witness" in
        let numeric_dead_body_bad =
          tag_decls ^
          "external let check : Integer 1 → Bool = \"fun _ -> true\"\n" ^
          "let g = match B with B -> True | A -> let y = 0 in check y" in
        assert_numeric_contradiction numeric_dead_body_bad;
        let numeric_dead_inner_arm_ok =
          tag_decls ^
          "datatype N : int\n" ^
          "datacons Z : N 0\n" ^
          "datacons O : N 1\n" ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match Z with Z -> True | O -> \"dead\")" in
        assert_cli_dead_arm_hint numeric_dead_inner_arm_ok;
        let numeric_captured_bad =
          tag_decls ^
          "external let check : Integer 1 → Bool = \"fun _ -> true\"\n" ^
          "let g = let y = 0 in match B with B -> True | A -> check y" in
        assert_numeric_contradiction numeric_captured_bad;
        let numeric_captured_match_bad =
          tag_decls ^
          "external let check : Integer 1 → Bool = \"fun _ -> true\"\n" ^
          "let g =\n" ^
          "  let y = (match True with True -> 0) in\n" ^
          "  match B with B -> True | A -> check y" in
        assert_numeric_contradiction numeric_captured_match_bad;
        let numeric_witness_bad =
          tag_decls ^
          "external let check : Integer 1 → Bool = \"fun _ -> true\"\n" ^
          "let pack_aux = efunction | (x, True) -> (x, 0) | (x, False) -> (x, 1)\n" ^
          "let pack x = pack_aux (x, True)\n" ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> let (_, y) = pack \"s\" in check y" in
        assert_witness_refusal numeric_witness_bad;
        let type_witness_bad =
          tag_decls ^
          input_file (example_path "packed_closure" ^ ".gadt") ^
          "\nexternal let id_string : String → String = \"fun s -> s\"\n" ^
          "let g = match B with B -> True | A -> let h = hide R in id_string h" in
        assert_located_refusal ~expect:"Quantifier violation"
          type_witness_bad;
        (* An opened witness must not escape into a captured function type,
           and constructor-pattern hidden witnesses must reject specialization
           or escape with a location and no default hint. *)
        let witness_escape_fn_bad =
          tag_decls ^
          input_file (example_path "packed_closure" ^ ".gadt") ^
          "\nlet g f = match B with B -> True | A -> let h = hide R in f h" in
        assert_located_refusal ~expect:"Quantifier violation"
          witness_escape_fn_bad;
        let hidden_ctor_type_bad =
          tag_decls ^
          "datatype Hidden\n" ^
          "datacons Wrap : ∀a. a ⟶ Hidden\n" ^
          "external let id_string : String → String = \"fun s -> s\"\n" ^
          "let g h = match B with B -> True | A -> (match h with Wrap x -> id_string x)" in
        assert_located_refusal ~expect:"Quantifier violation"
          hidden_ctor_type_bad;
        let hidden_ctor_num_bad =
          tag_decls ^ hidden_wrap ^
          "external let check : Integer 1 → Bool = \"fun _ -> true\"\n" ^
          "let g h = match B with B -> True | A -> (match h with Wrap n -> check n)" in
        assert_witness_refusal hidden_ctor_num_bad;
        (* An integer half must exist for every possible input. *)
        let div2_decl =
          "external let div2 : ∀k. Integer (2 k) → Integer k = \"fun i -> i / 2\"\n" in
        let hidden_ctor_div2_bad =
          tag_decls ^ hidden_wrap ^ div2_decl ^
          "let g h = match B with B -> True | A -> (match h with Wrap x -> let _ = div2 x in True)" in
        assert_witness_refusal hidden_ctor_div2_bad;
        let hidden_ctor_div2_chained_bad =
          tag_decls ^ hidden_wrap ^ div2_decl ^
          "external let add_zero : ∀m, n [n = m]. Integer m → Integer n = \"fun x -> x\"\n" ^
          "let g h = match B with B -> True | A -> (match h with Wrap x -> let y = add_zero x in let _ = div2 y in True)" in
        assert_witness_refusal hidden_ctor_div2_chained_bad;
        let closed_div2_odd_bad =
          tag_decls ^ div2_decl ^
          "let g = match B with B -> True | A -> let _ = div2 1 in True" in
        assert_numeric_contradiction closed_div2_odd_bad;
        let closed_div2_even_dead =
          tag_decls ^ div2_decl ^
          "let g = match B with B -> True | A -> let _ = div2 2 in True" in
        assert_cli_dead_arm_hint closed_div2_even_dead;
        let captured_div2_odd_bad =
          tag_decls ^ div2_decl ^
          "let g = let y = 1 in match B with B -> True | A -> let _ = div2 y in True" in
        assert_numeric_contradiction captured_div2_odd_bad;
        (* Unresolved local recursive calls inside a dead arm must produce a
           located refusal at the call site and no default hint. *)
        let local_rec_call_bad =
          tag_decls ^
          "external let id_string : String → String = \"fun s -> s\"\n" ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> let rec f x = True in id_string (f True)" in
        assert_located_refusal ~expect:"unresolved local recursive call"
          local_rec_call_bad;
        (* Opaque external tuple scrutinee preserves sibling field types after
           substituting before constructor decomposition. *)
        let external_tuple_mismatch =
          tag_decls ^
          "external let pair : (Tag String, Tag Bool) = \"(B, A)\"\n" ^
          "external let as_string : Tag String → Bool = \"fun _ -> true\"\n" ^
          "let g = match pair with (A, x) -> as_string x | _ -> True" in
        assert_cli_rejects_without_hint ~expect:type_mismatch []
          external_tuple_mismatch;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] external_tuple_mismatch;
        (* Nonconflicting sibling tuple entry bindings [(A, x)] stay enforced
           during dead-arm validation. *)
        let dead_tuple_entry_mismatch =
          tag_decls ^
          "external let as_string : Tag String → Bool = \"fun _ -> true\"\n" ^
          "let g = match (B, A) with\n" ^
          "  | (A, x) -> as_string x\n" ^
          "  | _ -> True" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] dead_tuple_entry_mismatch;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] dead_tuple_entry_mismatch;
        (* Deferred invalid pattern and invalid continuation in a dead arm
           neither succeed under [-allow_dead_code] nor recommend the flag. *)
        let ill_typed_package_pat =
          header ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> let True = filter (fun _ -> True) LNil in True" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] ill_typed_package_pat;
        assert_cli_rejects_without_hint
          ~expect:"No valid disjunct, check existential type use"
          ["-allow_dead_code"] ill_typed_package_pat;
        let ill_typed_package_cont =
          tag_decls ^
          input_file (example_path "packed_closure" ^ ".gadt") ^
          "\nexternal let as_string : Tag String → Bool = \"fun _ -> true\"\n" ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> let h = hide R in as_string A" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] ill_typed_package_cont;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] ill_typed_package_cont;
        let ill_typed_opened_var =
          tag_decls ^
          input_file (example_path "packed_closure" ^ ".gadt") ^
          "\nexternal let as_string : Tag String → Bool = \"fun _ -> true\"\n" ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> let h = hide R in as_string h" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] ill_typed_opened_var;
        assert_cli_rejects_without_hint ~expect:"Quantifier violation"
          ["-allow_dead_code"] ill_typed_opened_var;
        (* Nested payload pattern under a constrained existential package must
           keep the root equation linking the package parameter to [String]. *)
        let guarded_pack_bad =
          tag_decls ^
          "let pack_aux = efunction | (x, True) -> (x, 0) | (x, False) -> (x, 1)\n" ^
          "let pack x = pack_aux (x, True)\n" ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> let (True, _) = pack \"s\" in True" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] guarded_pack_bad;
        assert_cli_rejects_without_hint
          ~expect:"No valid disjunct, check existential type use"
          ["-allow_dead_code"] guarded_pack_bad;
        (* Guard clash on [x] must still check [NotEx] and the payload pattern
           against [pack]'s existential result. *)
        let guard_clash_bad_pat =
          tag_decls ^
          "external let as_string : Tag String → Bool = \"fun _ -> true\"\n" ^
          "external let as_bool : Tag Bool → Bool = \"fun _ -> true\"\n" ^
          "let pack = efunction | x -> let _ = as_bool x in 0\n" ^
          "let f x = (as_string x, match x with\n" ^
          "  | B -> True\n" ^
          "  | A -> let True = pack x in True)" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] guard_clash_bad_pat;
        assert_cli_rejects_without_hint
          ~expect:"No valid disjunct, check existential type use"
          ["-allow_dead_code"] guard_clash_bad_pat;
        (* Sibling tuple binding [(A, p)] must keep [p]'s package type so an
           invalid plain pattern still fails [NotEx] and payload checks. *)
        let sibling_tuple_bad_pat =
          header ^
          "let g = match (B, filter (fun _ -> True) LNil) with\n" ^
          "  | (A, p) -> let True = p in True\n" ^
          "  | _ -> True" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] sibling_tuple_bad_pat;
        assert_cli_rejects_without_hint
          ~expect:"No valid disjunct, check existential type use"
          ["-allow_dead_code"] sibling_tuple_bad_pat;
        let live_let_rhs_mismatch =
          header ^
          "let bad = match Both (A, A) with\n" ^
          "  | Both (A, x) ->\n" ^
          "    let _ = as_string x in\n" ^
          "    let ys = filter (fun _ -> True) LNil in\n" ^
          "    True\n" ^
          "  | _ -> True" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] live_let_rhs_mismatch;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] live_let_rhs_mismatch;
        let live_arm_mismatch =
          tag_pair_decls ^
          "external let as_string : Tag String → Bool = \"fun _ -> true\"\n" ^
          "let f = match Both (A, A) with\n" ^
          "  | Both (A, x) -> as_string x\n" ^
          "  | _ -> False" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] live_arm_mismatch;
        assert_cli_rejects_without_hint ~expect:"term abduction failed"
          ["-allow_dead_code"] live_arm_mismatch;
        let live_return_mismatch =
          tag_decls ^
          "let g = fun t -> match t with B -> True | A -> \"s\"" in
        assert_cli_rejects_without_hint ~expect:"term abduction failed"
          [] live_return_mismatch;
        assert_cli_rejects_without_hint ~expect:"term abduction failed"
          ["-allow_dead_code"] live_return_mismatch);
      "#604: dead-arm numeric obligations use the bounds of hidden indices" >:: (fun () ->
        let consume bound =
          tag_decls ^
          "datatype Hidden\n" ^
          "datacons Wrap : ∀n[0 ≤ n]. Integer n ⟶ Hidden\n" ^
          "external let check : ∀k[" ^ bound ^ " ≤ k]. Integer k → Bool = \"fun _ -> true\"\n" ^
          "let g h = match B with B -> True | A -> (match h with Wrap x -> check x)" in
        assert_cli_dead_arm_hint (consume "0");
        assert_cli_dead_arm_located_refusal
          ~expect:"cannot specialize opened existential witness" (consume "1");
        assert_cli_dead_arm_hint (tag_decls ^ "let g = match B with B -> 0 | A -> 1");
        (* Both inner branches constrain the same argument. *)
        let shared second =
          tag_decls ^
          "external let zero : Integer 0 → Bool = \"fun _ -> true\"\n" ^
          "external let one : Integer 1 → Bool = \"fun _ -> true\"\n" ^
          "let g t y = match B with B -> True | A -> " ^
          "(match t with True -> zero y | False -> " ^ second ^ " y)" in
        assert_cli_dead_arm_hint (shared "zero");
        assert_cli_dead_arm_located_refusal ~expect:"Contradiction in num" (shared "one"));
      "#604: a sum links two enclosing branches to a dead arm" >:: (fun () ->
        let header =
          tag_decls ^
          "external let add : ∀m1, m2, n [n = m1 + m2]. Integer m1 → Integer m2 → Integer n = \"fun a b -> a + b\"\n" ^
          "external let le_zero : ∀k [k ≤ 0]. Integer k → Bool = \"fun _ -> true\"\n" ^
          "external let ge_one : ∀k [1 ≤ k]. Integer k → Bool = \"fun _ -> true\"\n" ^
          "let g t x1 x2 =\n" ^
          "  let y = add x1 x2 in\n" in
        let arm = "match B with B -> True | A -> ge_one y" in
        let one = "  let _ = (match t with True -> le_zero x1) in\n" in
        let both = "  let _ = (match t with True -> le_zero x1 | False -> le_zero x2) in\n" in
        assert_cli_dead_arm_hint (header ^ one ^ arm);
        let agreeing_tf = "  let _ = (match t with True -> le_zero x1 | False -> True) in\n" in
        let agreeing_ft = "  let _ = (match t with False -> True | True -> le_zero x1) in\n" in
        assert_cli_dead_arm_hint (header ^ agreeing_tf ^ arm);
        assert_cli_dead_arm_hint (header ^ agreeing_ft ^ arm);
        assert_cli_dead_arm_hint (header ^ agreeing_tf ^ "match B with B -> True | A -> (" ^ arm ^ ")");
        with_nodeadcode false (fun () ->
            let _, annot = infer_source (header ^ agreeing_tf ^ arm) in
            Checker.check_program annot;
            ignore (compile_exported_ml ~run_suffix:"let () = assert (g true 0 1)" annot));
        let returned_agreeing =
          header ^
          "  let r = (match t with True -> le_zero x1 | False -> True) in\n" ^
          "  match B with B -> (True, True) | A -> (ge_one y, r)" in
        assert_cli_dead_arm_hint returned_agreeing;
        with_nodeadcode false (fun () ->
            let _, annot = infer_source returned_agreeing in
            Checker.check_program annot;
            ignore (compile_exported_ml ~run_suffix:"let () = assert (g true 0 1 = (true, true))" annot));
        let gadt_agreeing =
          header ^
          "  let _ = (match t with A -> le_zero x1 | B -> True) in\n" ^
          arm in
        assert_cli_dead_arm_hint gadt_agreeing;
        (* Unused enclosing [let] openings and unused local [let] bindings in
           an agreeing branch must not link independent branches into [dep_vs]. *)
        let unused_outer_let_numeric =
          tag_decls ^
          "external let le_zero : ∀k [k ≤ 0]. Integer k → Bool = \"fun _ -> true\"\n" ^
          "let g t =\n" ^
          "  let y = True in\n" ^
          "  let _ = (match t with True -> le_zero 0 | False -> le_zero 0) in\n" ^
          "  match B with B -> True | A -> y" in
        assert_cli_dead_arm_hint unused_outer_let_numeric;
        with_nodeadcode false (fun () ->
            let _, annot = infer_source unused_outer_let_numeric in
            Checker.check_program annot;
            ignore (compile_exported_ml ~run_suffix:"let () = assert (g true)" annot));
        let agreeing_unused_let =
          header ^
          "  let _ = (match t with True -> le_zero x1 | False -> (let unused = True in True)) in\n" ^
          arm in
        assert_cli_dead_arm_hint agreeing_unused_let;
        with_nodeadcode false (fun () ->
            let _, annot = infer_source agreeing_unused_let in
            Checker.check_program annot;
            ignore (compile_exported_ml ~run_suffix:"let () = assert (g true 0 1)" annot));
        let refuse = assert_cli_dead_arm_located_refusal ~expect:"multiple enclosing branches" in
        refuse (header ^ both ^ arm);
        refuse (header ^ both ^ "match B with B -> True | A -> (" ^ arm ^ ")");
        let disagreeing_result =
          tag_decls ^
          "external let add : ∀m1, m2, n [n = m1 + m2]. Integer m1 → Integer m2 → Integer n = \"fun a b -> a + b\"\n" ^
          "external let le_zero : ∀k [k ≤ 0]. Integer k → Bool = \"fun _ -> true\"\n" ^
          "external let ge_one : ∀k [1 ≤ k]. Integer k → Bool = \"fun _ -> true\"\n" ^
          "external let as_string : String → Bool = \"fun _ -> true\"\n" ^
          "let g t x1 x2 z =\n" ^
          "  let y = add x1 x2 in\n" ^
          "  let _ = (match t with True -> le_zero x1 | False -> z) in\n" ^
          "  match B with B -> True | A -> (ge_one y, as_string z)" in
        refuse disagreeing_result;
        let extra_sort_constraint =
          header ^
          "  let _ = (match t with True -> le_zero x1 | False -> let _ = le_zero x2 in True) in\n" ^
          arm in
        refuse extra_sort_constraint;
        (* A local [let] alias split across an opening premise and conclusion
           must stay visible in [live_shared_vs]/[dep_vs] so agreeing Boolean
           results cannot subsume a joint mismatch on [z]. *)
        let premise_alias_header =
          tag_decls ^
          "external let same : ∀a. (a, a) → Bool = \"fun _ -> true\"\n" ^
          "datatype Pick : type\n" ^
          "datacons L : ∀a. a ⟶ Pick a\n" ^
          "datacons R : ∀a. a ⟶ Pick a\n" in
        let premise_alias_mismatch =
          premise_alias_header ^
          "let g t x y z =\n" ^
          "  let r = (match t with\n" ^
          "    | L _ -> (let a = z in same (a, x))\n" ^
          "    | R _ -> same (z, y)) in\n" ^
          "  match B with\n" ^
          "    | B -> True\n" ^
          "    | A -> (same (r, r), same (x, True), same (y, \"s\"))" in
        refuse premise_alias_mismatch;
        let premise_alias_nested =
          premise_alias_header ^
          "let g t x y z =\n" ^
          "  let r = (match t with\n" ^
          "    | L _ -> (let a = z in let c = a in same (c, x))\n" ^
          "    | R _ -> same (z, y)) in\n" ^
          "  match B with\n" ^
          "    | B -> True\n" ^
          "    | A -> (same (r, r), same (x, True), same (y, \"s\"))" in
        refuse premise_alias_nested);
      "#604: each filter in a chain receives the preceding length" >:: (fun () ->
        let chain param input =
          input_file (example_path "filter" ^ ".gadt") ^ tag_decls ^
          "let g" ^ param ^ " = match B with B -> True | A ->\n" ^
          "  let ys = filter (fun _ -> True) " ^ input ^ " in\n" ^
          "  let zs = filter (fun _ -> True) ys in\n" ^
          "  let ws = filter (fun _ -> True) zs in True" in
        assert_cli_dead_arm_hint (chain "" "(LCons (True, LNil))");
        assert_cli_dead_arm_hint (chain " xs" "xs"));
      "#604: unrelated hidden integers do not constrain an earlier filter" >:: (fun () ->
        assert_cli_dead_arm_hint
          (input_file (example_path "filter" ^ ".gadt") ^ tag_decls ^
           "datatype Interval\n" ^
           "datacons MkInterval : ∀i, j [0 ≤ i ∧ i ≤ j]. Integer i * Integer j ⟶ Interval\n" ^
           "let g iv = match B with B -> True | A ->\n" ^
           "  let ys = filter (fun _ -> True) LNil in\n" ^
           "  let zs = filter (fun _ -> True) ys in\n" ^
           "  match iv with MkInterval (a, b) -> True"));
      "#544: dead-arm validation merges equivalent order and lattice compatibility groups" >:: (fun () ->
        let ctors_9 decl_fn =
          String.concat "\n" (List.init 9 (fun i -> decl_fn (i + 1))) ^ "\n" in
        let arms_9 last_rhs =
          String.concat "\n"
            (List.init 8 (fun i -> Printf.sprintf "      | C%d -> True" (i + 1))) ^
          Printf.sprintf "\n      | C9 -> %s" last_rhs in
        let ord_eq_ok =
          "order Low <= Mid <= High\n" ^ tag_decls ^
          "datatype L : order\n" ^
          ctors_9 (fun i -> Printf.sprintf "datacons C%d : L Low" i) ^
          "let g k = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match k with\n" ^ arms_9 "True" ^ ")" in
        assert_cli_dead_arm_hint ord_eq_ok;
        with_nodeadcode false (fun () ->
            let gamma, annot = infer_source ord_eq_ok in
            Checker.check_program annot;
            assert_equal ~printer:(fun s -> s) "∀a. a → Bool"
              (Terms.pr_to_str Terms.pr_typscheme (List.assoc "g" gamma));
            ignore (compile_exported_ml ~run_suffix:"let () = assert (g C1)" annot));
        let ord_bound_ok =
          "order Low <= Mid <= High\n" ^ tag_decls ^
          "datatype L : order\n" ^
          ctors_9 (fun i -> Printf.sprintf "datacons C%d : ∀o[o <= Mid]. L o" i) ^
          "let g k = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match k with\n" ^ arms_9 "True" ^ ")" in
        assert_cli_dead_arm_hint ord_bound_ok;
        let ord_nonlat_ok =
          "order P <= R, P <= S, Q <= R, Q <= S\n" ^ tag_decls ^
          "datatype L : order\n" ^
          ctors_9 (fun i -> Printf.sprintf "datacons C%d : ∀o[o <= R && o <= S]. L o" i) ^
          "let g k = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match k with\n" ^ arms_9 "True" ^ ")" in
        assert_cli_dead_arm_hint ord_nonlat_ok;
        let ord_nonlat_dom_ok =
          "order P <= R, P <= S, Q <= R, Q <= S\n" ^ tag_decls ^
          "datatype L : order\n" ^
          ctors_9 (fun i ->
              Printf.sprintf "datacons C%d : ∀o, p[o <= p && p <= R && p <= S]. L o" i) ^
          "let g k = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match k with\n" ^ arms_9 "True" ^ ")" in
        assert_cli_dead_arm_hint ord_nonlat_dom_ok;
        let ord_nonlat_joint_ok =
          "order P <= R, P <= S, Q <= R, Q <= S\n" ^ tag_decls ^
          "datatype L : order\n" ^
          ctors_9 (fun i ->
              Printf.sprintf
                "datacons C%d : ∀o, p, q[o <= Q && o <= p && P <= p && p <= R && p <= q && S <= q]. L o" i) ^
          "let g k = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match k with\n" ^ arms_9 "True" ^ ")" in
        assert_cli_dead_arm_hint ord_nonlat_joint_ok;
        let lat_eq_ok =
          "lattice P <= Q\n" ^ tag_decls ^
          "datatype L : lattice\n" ^
          ctors_9 (fun i -> Printf.sprintf "datacons C%d : L P" i) ^
          "let g k = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match k with\n" ^ arms_9 "True" ^ ")" in
        assert_cli_dead_arm_hint lat_eq_ok;
        with_nodeadcode false (fun () ->
            let gamma, annot = infer_source lat_eq_ok in
            Checker.check_program annot;
            assert_equal ~printer:(fun s -> s) "∀a. a → Bool"
              (Terms.pr_to_str Terms.pr_typscheme (List.assoc "g" gamma));
            ignore (compile_exported_ml ~run_suffix:"let () = assert (g C1)" annot));
        let lat_bound_ok =
          "lattice P <= Q\n" ^ tag_decls ^
          "datatype L : lattice\n" ^
          ctors_9 (fun i -> Printf.sprintf "datacons C%d : ∀e[e <= P]. L e" i) ^
          "let g k = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match k with\n" ^ arms_9 "True" ^ ")" in
        assert_cli_dead_arm_hint lat_bound_ok;
        let lat_comp_9_ok =
          "lattice P <= Q\n" ^ tag_decls ^
          "datatype L : lattice\n" ^
          ctors_9 (fun i ->
              Printf.sprintf
                "datacons C%d : ∀e, f[e /\\ f = \\bot && e \\/ f = \\top]. L e" i) ^
          "let g k = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match k with\n" ^ arms_9 "True" ^ ")" in
        assert_cli_dead_arm_hint lat_comp_9_ok;
        (* A mismatch in the 9th equivalent order or lattice arm, or behind a
           less-specific order constructor, must stay rejected without hint. *)
        let ord_9th_bad =
          "order Low <= Mid <= High\n" ^ tag_decls ^
          "datatype L : order\n" ^
          ctors_9 (fun i -> Printf.sprintf "datacons C%d : L Low" i) ^
          "let g k = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match k with\n" ^ arms_9 "\"bad\"" ^ ")" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] ord_9th_bad;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] ord_9th_bad;
        let lat_9th_bad =
          "lattice P <= Q\n" ^ tag_decls ^
          "datatype L : lattice\n" ^
          ctors_9 (fun i -> Printf.sprintf "datacons C%d : ∀e[e <= P]. L e" i) ^
          "let g k = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match k with\n" ^ arms_9 "\"bad\"" ^ ")" in
        assert_cli_rejects_without_hint ~expect:type_mismatch [] lat_9th_bad;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] lat_9th_bad;
        let ord_less_specific_bad =
          "order Low <= High\n" ^ tag_decls ^
          "datatype L : order\n" ^
          "datacons AnyL : ∀o. L o\n" ^
          "datacons LowL : L Low\n" ^
          "datacons HighL : L High\n" ^
          "let g k = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match k with LowL -> True | AnyL -> True | HighL -> \"bad\")" in
        assert_cli_rejects_without_hint ~expect:type_mismatch []
          ord_less_specific_bad;
        assert_cli_rejects_without_hint ~expect:type_mismatch
          ["-allow_dead_code"] ord_less_specific_bad);
      "#544: dead-arm validation projects fresh order and lattice application variables before witness check" >:: (fun () ->
        let ord_header =
          "order Low <= Mid <= High\n" ^ tag_decls ^
          "datatype Level : order\n" ^
          "datacons MkLow : Level Low\n" ^
          "datatype Hidden\n" ^
          "datacons Wrap : ∀o. Level o ⟶ Hidden\n" ^
          "external let consume : ∀o. Level o → Bool = \"fun _ -> true\"\n" ^
          "external let id_level : ∀o. Level o → Level o = \"fun x -> x\"\n" ^
          "external let same : ∀o. Level o → Level o → Bool = \"fun _ _ -> true\"\n" ^
          "external let consume_low : Level Low → Bool = \"fun _ -> true\"\n" in
        let ord_poly_ok =
          ord_header ^
          "let g h = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match h with Wrap x -> consume x)" in
        assert_cli_dead_arm_hint ord_poly_ok;
        with_nodeadcode false (fun () ->
            let gamma, annot = infer_source ord_poly_ok in
            Checker.check_program annot;
            assert_equal ~printer:(fun s -> s) "∀a. a → Bool"
              (Terms.pr_to_str Terms.pr_typscheme (List.assoc "g" gamma));
            ignore (compile_exported_ml
                      ~run_suffix:"let () = assert (g (Wrap MkLow))" annot));
        let ord_premise_ok =
          "order Low <= Mid <= High\n" ^ tag_decls ^
          "datatype Level : order\n" ^
          "datatype Hidden\n" ^
          "datacons Wrap : ∀o[o <= Mid]. Level o ⟶ Hidden\n" ^
          "external let consume_hi : ∀o[o <= High]. Level o → Bool = \"fun _ -> true\"\n" ^
          "let g h = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match h with Wrap x -> consume_hi x)" in
        assert_cli_dead_arm_hint ord_premise_ok;
        let ord_unrelated_param_ok =
          ord_header ^
          "let g k h = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match h with Wrap x -> let _ = consume x in consume_low k)" in
        assert_cli_dead_arm_hint ord_unrelated_param_ok;
        let ord_pkg_ok =
          "order Low <= High\n" ^ tag_decls ^
          "datatype Level : order\n" ^
          "datacons MkLow : Level Low\n" ^
          "datacons MkHigh : Level High\n" ^
          "let hide = efunction | True -> MkLow | False -> MkHigh\n" ^
          "external let consume : ∀o. Level o → Bool = \"fun _ -> true\"\n" ^
          "let g = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> let x = hide True in consume x" in
        assert_cli_dead_arm_hint ord_pkg_ok;
        let lat_header =
          "lattice P <= Q\n" ^ tag_decls ^
          "datatype Cap : lattice\n" ^
          "datacons MkP : Cap P\n" ^
          "datatype Hidden\n" ^
          "datacons Wrap : ∀e. Cap e ⟶ Hidden\n" ^
          "external let consume : ∀e. Cap e → Bool = \"fun _ -> true\"\n" ^
          "external let id_cap : ∀e. Cap e → Cap e = \"fun x -> x\"\n" ^
          "external let same : ∀e. Cap e → Cap e → Bool = \"fun _ _ -> true\"\n" ^
          "external let join_cap : ∀e, f, g[g = e \\/ f]. Cap e → Cap f → Cap g = \"fun x _ -> x\"\n" ^
          "external let consume_p : ∀e[e <= P]. Cap e → Bool = \"fun _ -> true\"\n" in
        let lat_poly_ok =
          lat_header ^
          "let g h = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match h with Wrap x -> consume x)" in
        assert_cli_dead_arm_hint lat_poly_ok;
        with_nodeadcode false (fun () ->
            let gamma, annot = infer_source lat_poly_ok in
            Checker.check_program annot;
            assert_equal ~printer:(fun s -> s) "∀a. a → Bool"
              (Terms.pr_to_str Terms.pr_typscheme (List.assoc "g" gamma));
            ignore (compile_exported_ml
                      ~run_suffix:"let () = assert (g (Wrap MkP))" annot));
        let lat_join_ok =
          lat_header ^
          "let g h1 h2 = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match (h1, h2) with (Wrap x, Wrap y) -> consume (join_cap x y))" in
        assert_cli_dead_arm_hint lat_join_ok;
        (* When the constructor premise itself supplies the witness for a crown
           or complement precondition, calling the polymorphic callee stays
           admitted (paired with the missing-witness refusals below). *)
        let ord_crown_witnessed_ok =
          "order P <= R, P <= S, Q <= R, Q <= S\n" ^ tag_decls ^
          "datatype Level : order\n" ^
          "datatype Hidden\n" ^
          "datacons Wrap : ∀o, p[o <= p && Q <= p && p <= R && p <= S]. Level o ⟶ Hidden\n" ^
          "external let crown : ∀o, p[o <= p && Q <= p && p <= R && p <= S]. Level o → Bool = \"fun _ -> true\"\n" ^
          "let g h = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match h with Wrap x -> crown x)" in
        assert_cli_dead_arm_hint ord_crown_witnessed_ok;
        let lat_comp_witnessed_ok =
          "lattice P <= Q\n" ^ tag_decls ^
          "datatype Cap : lattice\n" ^
          "datatype Hidden\n" ^
          "datacons Wrap : ∀e, f[e /\\ f = \\bot && e \\/ f = \\top]. Cap e ⟶ Hidden\n" ^
          "external let need_comp : ∀e, f[e /\\ f = \\bot && e \\/ f = \\top]. Cap e → Bool = \"fun _ -> true\"\n" ^
          "let g h = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match h with Wrap x -> need_comp x)" in
        assert_cli_dead_arm_hint lat_comp_witnessed_ok;
        (* An independent existential obligation on a visible index [y : Cap p]
           or [y : Level p] does not specialize the hidden witness [e <= p] /
           [o <= p], whereas applying the same callee to [x] stays rejected
           below. *)
        let lat_vis_comp_header =
          "lattice P <= Q\n" ^ tag_decls ^
          "datatype Cap : lattice\n" ^
          "datatype Box : lattice\n" ^
          "datacons MkBox : ∀e, f[e <= f]. Cap e * Cap f ⟶ Box f\n" ^
          "external let need_comp : ∀e, f[e /\\ f = \\bot && e \\/ f = \\top]. Cap e → Bool = \"fun _ -> true\"\n" in
        let lat_vis_comp_ok =
          lat_vis_comp_header ^
          "let g box = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match box with MkBox (x, y) -> need_comp y)" in
        assert_cli_dead_arm_hint lat_vis_comp_ok;
        let lat_vis_comp_step_ok =
          lat_vis_comp_header ^
          "external let consume : ∀e. Cap e → Bool = \"fun _ -> true\"\n" ^
          "let g box = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match box with MkBox (x, y) -> let _ = need_comp y in (match True with True -> consume x))" in
        assert_cli_dead_arm_hint lat_vis_comp_step_ok;
        let lat_shared_witness_ok =
          lat_vis_comp_header ^
          "external let use_both : ∀e, f, g[f /\\ g = \\bot && f \\/ g = \\top && e /\\ g <= P]. Cap e → Cap f → Bool = \"fun _ _ -> true\"\n" ^
          "let g box = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match box with MkBox (x, y) -> use_both x y)" in
        assert_cli_dead_arm_hint lat_shared_witness_ok;
        let lat_reuse_comp_step_ok =
          lat_vis_comp_header ^
          "external let make_comp : ∀e, f[e /\\ f = \\bot && e \\/ f = \\top]. Cap e → Cap f = \"fun x -> x\"\n" ^
          "let g box = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match box with MkBox (x, y) -> let z = make_comp y in (match True with True -> need_comp z))" in
        assert_cli_dead_arm_hint lat_reuse_comp_step_ok;
        let lat_copy_vis_step_ok =
          lat_vis_comp_header ^
          "external let copy : ∀e, g[g = e]. Cap e → Cap g = \"fun x -> x\"\n" ^
          "let g box = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match box with MkBox (x, y) -> let z = copy y in (match True with True -> need_comp z))" in
        assert_cli_dead_arm_hint lat_copy_vis_step_ok;
        let ord_vis_crown_header =
          "order P <= R, P <= S, Q <= R, Q <= S\n" ^ tag_decls ^
          "datatype Level : order\n" ^
          "datatype Box : order\n" ^
          "datacons MkBox : ∀o, p[o <= p]. Level o * Level p ⟶ Box p\n" ^
          "external let crown : ∀o, p[o <= p && Q <= p && p <= R && p <= S]. Level o → Bool = \"fun _ -> true\"\n" in
        let ord_vis_crown_ok =
          ord_vis_crown_header ^
          "let g box = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match box with MkBox (x, y) -> crown y)" in
        assert_cli_dead_arm_hint ord_vis_crown_ok;
        let ord_vis_crown_step_ok =
          ord_vis_crown_header ^
          "external let consume : ∀o. Level o → Bool = \"fun _ -> true\"\n" ^
          "let g box = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match box with MkBox (x, y) -> let _ = crown y in (match True with True -> consume x))" in
        assert_cli_dead_arm_hint ord_vis_crown_step_ok;
        let ord_shared_witness_ok =
          ord_vis_crown_header ^
          "external let use_both : ∀o, p, q[p <= q && Q <= q && q <= R && q <= S && o <= q]. Level o → Level p → Bool = \"fun _ _ -> true\"\n" ^
          "let g box = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match box with MkBox (x, y) -> use_both x y)" in
        assert_cli_dead_arm_hint ord_shared_witness_ok;
        let ord_reuse_crown_step_ok =
          ord_vis_crown_header ^
          "external let make_crown : ∀o, p[o <= p && Q <= p && p <= R && p <= S]. Level o → Level p = \"fun x -> x\"\n" ^
          "let g box = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match box with MkBox (x, y) -> let z = make_crown y in (match True with True -> crown z))" in
        assert_cli_dead_arm_hint ord_reuse_crown_step_ok;
        let ord_copy_vis_step_ok =
          ord_vis_crown_header ^
          "external let copy : ∀o, q[q = o]. Level o → Level q = \"fun x -> x\"\n" ^
          "let g box = match B with\n" ^
          "  | B -> True\n" ^
          "  | A -> (match box with MkBox (x, y) -> let z = copy y in (match True with True -> crown z))" in
        assert_cli_dead_arm_hint ord_copy_vis_step_ok;
        let ord_chain_hidden_ok =
          "order P <= Q\n" ^ tag_decls ^
          "datatype Level : order\n" ^
          "datatype Hidden\n" ^
          "datacons Wrap : ∀o, p[o <= p && o <= Q && P <= p]. Level o * Level p ⟶ Hidden\n" ^
          "external let use : ∀o, p, q[o <= q && P <= q && q <= p && q <= Q]. Level o → Level p → Bool = \"fun _ _ -> true\"\n" ^
          "let g h = match B with B -> True | A -> (match h with Wrap (x, y) -> use x y)" in
        assert_cli_dead_arm_hint ord_chain_hidden_ok;
        let ord_chain_vis_ok =
          "order P <= Q\n" ^ tag_decls ^
          "datatype Level : order\n" ^
          "datatype Box : order\n" ^
          "datacons MkBox : ∀o, p[o <= Q]. Level o * Level p ⟶ Box p\n" ^
          "external let use : ∀o, p, q[p <= q && o <= q && q <= Q]. Level o → Level p → Bool = \"fun _ _ -> true\"\n" ^
          "let g box = match B with B -> True | A -> (match box with MkBox (x, y) -> use x y)" in
        assert_cli_dead_arm_hint ord_chain_vis_ok;
        (* Rigid witness specialization, cross-witness equality, outer-scope
           escape, and uneliminable lattice/non-lattice constraints must stay
           rejected with a source location and no default hint. *)
        let assert_witness_refusal =
          assert_cli_dead_arm_located_refusal
            ~expect:"cannot specialize opened existential witness" in
        assert_witness_refusal
          (ord_header ^
           "let g h = match B with B -> True | A -> (match h with Wrap x -> consume_low x)");
        assert_witness_refusal
          ("order Low <= Mid <= High\n" ^ tag_decls ^
           "datatype Level : order\n" ^
           "datatype Hidden\n" ^
           "datacons Wrap : ∀o[o <= High]. Level o ⟶ Hidden\n" ^
           "external let consume_mid : ∀o[o <= Mid]. Level o → Bool = \"fun _ -> true\"\n" ^
           "let g h = match B with B -> True | A -> (match h with Wrap x -> consume_mid x)");
        assert_witness_refusal
          ("order Low <= Mid <= High\n" ^ tag_decls ^
           "datatype Level : order\n" ^
           "datatype Box : order\n" ^
           "datacons MkBox : ∀o, p[o = p]. Level o ⟶ Box p\n" ^
           "external let consume_mid : ∀o[o <= Mid]. Level o → Bool = \"fun _ -> true\"\n" ^
           "let g box = match B with B -> True | A -> (match box with MkBox x -> consume_mid x)");
        assert_witness_refusal
          (ord_header ^
           "let g h1 h2 = match B with B -> True | A -> (match (h1, h2) with (Wrap x, Wrap y) -> same x y)");
        assert_witness_refusal
          (ord_header ^
           "let g h = match B with B -> True | A -> (match h with Wrap x -> let y = id_level x in (match True with True -> consume_low y))");
        assert_witness_refusal
          (ord_header ^
           "let g k h = match B with B -> True | A -> (match h with Wrap x -> same x k)");
        assert_witness_refusal
          (ord_header ^
           "let g h = match B with B -> True | A -> let _ = (match h with Wrap x -> id_level x) in True");
        assert_witness_refusal
          ("order P <= R, P <= S, Q <= R, Q <= S\n" ^ tag_decls ^
           "datatype Level : order\n" ^
           "datatype Hidden\n" ^
           "datacons Wrap : ∀o[o <= R && o <= S]. Level o ⟶ Hidden\n" ^
           "external let crown : ∀o, p[o <= p && Q <= p && p <= R && p <= S]. Level o → Bool = \"fun _ -> true\"\n" ^
           "let g h = match B with B -> True | A -> (match h with Wrap x -> crown x)");
        assert_witness_refusal
          (lat_header ^
           "external let consume_mono_p : Cap P → Bool = \"fun _ -> true\"\n" ^
           "let g h = match B with B -> True | A -> (match h with Wrap x -> consume_mono_p x)");
        assert_witness_refusal
          ("lattice P <= Q\n" ^ tag_decls ^
           "datatype Cap : lattice\n" ^
           "datatype Hidden\n" ^
           "datacons Wrap : ∀e[e <= Q]. Cap e ⟶ Hidden\n" ^
           "external let consume_p : ∀e[e <= P]. Cap e → Bool = \"fun _ -> true\"\n" ^
           "let g h = match B with B -> True | A -> (match h with Wrap x -> consume_p x)");
        assert_witness_refusal
          (lat_header ^
           "let g h1 h2 = match B with B -> True | A -> (match (h1, h2) with (Wrap x, Wrap y) -> consume_p (join_cap x y))");
        assert_witness_refusal
          (lat_header ^
           "external let need_comp : ∀e, f[e /\\ f = \\bot && e \\/ f = \\top]. Cap e → Bool = \"fun _ -> true\"\n" ^
           "let g h = match B with B -> True | A -> (match h with Wrap x -> need_comp x)");
        assert_witness_refusal
          (lat_vis_comp_header ^
           "let g box = match B with B -> True | A -> (match box with MkBox (x, y) -> need_comp x)");
        assert_witness_refusal
          (lat_vis_comp_header ^
           "let g box = match B with B -> True | A -> (match box with MkBox (x, y) -> let _ = need_comp y in need_comp x)");
        assert_witness_refusal
          (lat_vis_comp_header ^
           "external let use_bad : ∀e, f, g[f /\\ g = \\bot && f \\/ g = \\top && e \\/ g = \\top]. Cap e → Cap f → Bool = \"fun _ _ -> true\"\n" ^
           "let g box = match B with B -> True | A -> (match box with MkBox (x, y) -> use_bad x y)");
        assert_witness_refusal
          (lat_vis_comp_header ^
           "external let make_comp : ∀e, f[e /\\ f = \\bot && e \\/ f = \\top]. Cap e → Cap f = \"fun x -> x\"\n" ^
           "let g box = match B with B -> True | A -> (match box with MkBox (x, y) -> let z = make_comp y in (match True with True -> need_comp x))");
        assert_witness_refusal
          (lat_vis_comp_header ^
           "external let copy : ∀e, g[g = e]. Cap e → Cap g = \"fun x -> x\"\n" ^
           "let g box = match B with B -> True | A -> (match box with MkBox (x, y) -> let z = copy x in (match True with True -> need_comp z))");
        assert_witness_refusal
          (ord_vis_crown_header ^
           "let g box = match B with B -> True | A -> (match box with MkBox (x, y) -> crown x)");
        assert_witness_refusal
          (ord_vis_crown_header ^
           "external let use_bad : ∀o, p, q[p <= q && Q <= q && q <= R && q <= S && q <= o]. Level o → Level p → Bool = \"fun _ _ -> true\"\n" ^
           "let g box = match B with B -> True | A -> (match box with MkBox (x, y) -> use_bad x y)");
        assert_witness_refusal
          (ord_vis_crown_header ^
           "external let copy : ∀o, q[q = o]. Level o → Level q = \"fun x -> x\"\n" ^
           "let g box = match B with B -> True | A -> (match box with MkBox (x, y) -> let z = copy x in (match True with True -> crown z))");
        assert_witness_refusal
          ("order P <= Q\n" ^ tag_decls ^
           "datatype Level : order\n" ^
           "datatype Hidden\n" ^
           "datacons Wrap : ∀o, p[o <= Q && P <= p]. Level o * Level p ⟶ Hidden\n" ^
           "external let use : ∀o, p, q[o <= q && P <= q && q <= p && q <= Q]. Level o → Level p → Bool = \"fun _ _ -> true\"\n" ^
           "let g h = match B with B -> True | A -> (match h with Wrap (x, y) -> use x y)");
        assert_witness_refusal
          ("order P <= Q\n" ^ tag_decls ^
           "datatype Level : order\n" ^
           "datatype Box : order\n" ^
           "datacons MkBox : ∀o, p. Level o * Level p ⟶ Box p\n" ^
           "external let use : ∀o, p, q[p <= q && o <= q && q <= Q]. Level o → Level p → Bool = \"fun _ _ -> true\"\n" ^
           "let g box = match B with B -> True | A -> (match box with MkBox (x, y) -> use x y)");
        assert_witness_refusal
          (lat_header ^
           "let g h = match B with B -> True | A -> (match h with Wrap x -> let y = id_cap x in (match True with True -> consume_p y))");
        assert_witness_refusal
          (lat_header ^
           "let g k h = match B with B -> True | A -> (match h with Wrap x -> same x k)");
        assert_witness_refusal
          (lat_header ^
           "let g h = match B with B -> True | A -> let _ = (match h with Wrap x -> id_cap x) in True"));
      "#598: dead-arm witness chains" >::: (
        let chain = "order P <= Q\n" in
        let crown = "order P <= R, P <= S, Q <= R, Q <= S\n" in
        let box order bounds =
          order ^ tag_decls ^
          "datatype Level : order\n" ^
          "datacons MkP : Level P\n" ^
          "datatype Box : order\n" ^
          "datacons MkBox : ∀o, p" ^ bounds ^ ". Level o * Level p ⟶ Box p\n" in
        let raise_level =
          "external let raise_level : ∀p, q[p <= q]. Level p → Level q = \"fun x -> x\"\n" in
        let use_p =
          "external let use_p : ∀o[o <= P]. Level o → Bool = \"fun _ -> true\"\n" in
        let levels = box chain "[o <= p]" ^ raise_level ^ use_p ^
          "external let use_q : ∀o[o <= Q]. Level o → Bool = \"fun _ -> true\"\n" in
        let crowns = box crown "[o <= p]" ^ raise_level ^ use_p ^
          "external let crown : ∀o, p[o <= p && Q <= p && p <= R && p <= S]. Level o → Bool = \"fun _ -> true\"\n" in
        let caps = "lattice P <= Q\n" ^ tag_decls ^
          "datatype Cap : lattice\n" ^
          "datacons MkP : Cap P\n" ^
          "datatype Box : lattice\n" ^
          "datacons MkBox : ∀e, f[e <= f]. Cap e * Cap f ⟶ Box f\n" ^
          "external let raise_cap : ∀f, g[f <= g]. Cap f → Cap g = \"fun x -> x\"\n" ^
          "external let use_p : ∀e[e <= P]. Cap e → Bool = \"fun _ -> true\"\n" ^
          "external let need_comp : ∀e, f[e /\\ f = \\bot && e \\/ f = \\top]. Cap e → Bool = \"fun _ -> true\"\n" in
        let shared bounds = box crown bounds ^
          "external let use : ∀o, p, q[p <= q && o <= q && q <= R]. Level o → Level p → Bool = \"fun _ _ -> true\"\n" in
        let lift bounds = box chain bounds ^ use_p ^
          "external let lift : ∀p, q[p <= q && q <= Q]. Level p → Level q = \"fun x -> x\"\n" in
        let hidden_lift = lift "[o <= p && o <= Q]" in
        let program header body =
          header ^ "let g box = match B with B -> True\n" ^
          "  | A -> (match box with MkBox (x, y) -> " ^ body ^ ")" in
        let step first second =
          "let z = " ^ first ^ " in (match True with True -> " ^ second ^ " z)" in
        (* Ordinary local [let] and [match] binders both keep a fresh result
           index local across witness checks. *)
        let local_step first second =
          "match " ^ first ^ " with z -> (match True with True -> " ^ second ^ ")" in
        let accept name header body =
          name >:: (fun () ->
            let source = program header body in
            assert_cli_dead_arm_hint source;
            with_nodeadcode false (fun () ->
                let _, annot = infer_source source in
                Checker.check_program annot;
                ignore (compile_exported_ml
                          ~run_suffix:"let () = assert (g (MkBox (MkP, MkP)))" annot))) in
        let refuse name header body =
          name >:: (fun () ->
            assert_cli_dead_arm_located_refusal
              ~expect:"cannot specialize opened existential witness" (program header body)) in
        [
          accept "visible raise" levels (step "raise_level y" "use_q");
          refuse "hidden raise" levels (step "raise_level x" "use_q");
          refuse "hidden raise below P" levels (step "raise_level x" "use_p");
          accept "visible raise into crown" crowns (step "raise_level y" "crown");
          refuse "hidden raise into crown" crowns (step "raise_level x" "crown");
          refuse "hidden crown raise below P" crowns (step "raise_level x" "use_p");
          accept "visible raise into complement" caps (step "raise_cap y" "need_comp");
          refuse "hidden raise into complement" caps (step "raise_cap x" "need_comp");
          refuse "hidden lattice raise below P" caps (step "raise_cap x" "use_p");
          accept "shared upper bound" (shared "[o <= R]") "use x y";
          refuse "missing upper bound" (shared "") "use x y";
          accept "refine visible interval" (lift "[o <= p]") (step "lift y" "use_p");
          accept "local raise" levels (local_step "raise_level y" "use_q z");
          refuse "local hidden raise" levels (local_step "raise_level x" "use_p z");
          accept "local raise into crown" crowns (local_step "raise_level y" "crown z");
          refuse "local hidden crown raise" crowns (local_step "raise_level x" "use_p z");
          accept "local raise into complement" caps (local_step "raise_cap y" "need_comp z");
          refuse "local hidden lattice raise" caps (local_step "raise_cap x" "use_p z");
          accept "refine local interval" (lift "[o <= p]") (local_step "lift y" "use_p z");
          accept "hidden interval before refinement" hidden_lift (local_step "lift x" "True");
          refuse "refine hidden interval" hidden_lift (local_step "lift x" "use_p z");
          accept "#658: let hidden interval unused" hidden_lift "let z = lift x in True";
          accept "#658: let hidden interval before refinement" hidden_lift
            "let z = lift x in (match True with True -> True)";
          refuse "#658: let refine hidden interval" hidden_lift "let z = lift x in use_p z";
          refuse "#658: let refine hidden interval in match" hidden_lift (step "lift x" "use_p");
          "#658: let hidden interval escapes match" >:: (fun () ->
            assert_cli_dead_arm_located_refusal
              ~expect:"cannot specialize opened existential witness"
              (hidden_lift ^
               "let g box = match B with B -> True\n" ^
               "  | A -> let _ = (match box with MkBox (x, y) -> let z = lift x in z) in True"));
          (let lat_hidden_lift =
             "lattice P <= Q\n" ^ tag_decls ^
             "datatype Cap : lattice\n" ^
             "datacons MkP : Cap P\n" ^
             "datatype Box : lattice\n" ^
             "datacons MkBox : ∀e, f[e <= f && e <= Q]. Cap e * Cap f ⟶ Box f\n" ^
             "external let use_p : ∀e[e <= P]. Cap e → Bool = \"fun _ -> true\"\n" ^
             "external let lift_cap : ∀e, g[e <= g && g <= Q]. Cap e → Cap g = \"fun x -> x\"\n" in
           "#658: let hidden lattice interval" >:: (fun () ->
             let ok = program lat_hidden_lift "let z = lift_cap x in True" in
             assert_cli_dead_arm_hint ok;
             with_nodeadcode false (fun () ->
                 let _, annot = infer_source ok in
                 Checker.check_program annot;
                 ignore (compile_exported_ml
                           ~run_suffix:"let () = assert (g (MkBox (MkP, MkP)))" annot));
             assert_cli_dead_arm_located_refusal
               ~expect:"cannot specialize opened existential witness"
               (program lat_hidden_lift "let z = lift_cap x in use_p z")));
          "#658: deferred escape of local let result into outer parameter" >:: (fun () ->
            let ord_copy =
              chain ^ tag_decls ^
              "datatype Level : order\n" ^
              "datatype Hidden\n" ^
              "datacons Wrap : ∀o. Level o ⟶ Hidden\n" ^
              "external let copy : ∀o, q[q = o]. Level o → Level q = \"fun x -> x\"\n" in
            let refuse_esc src =
              assert_cli_dead_arm_located_refusal
                ~expect:"cannot specialize opened existential witness" src in
            refuse_esc
              (ord_copy ^
               "let g f h = match B with B -> True\n" ^
               "  | A -> (match h with Wrap x -> let z = copy x in\n" ^
               "            match B with B -> True | A -> f z)");
            refuse_esc
              (ord_copy ^
               "let g f h = match B with B -> True\n" ^
               "  | A -> (match h with Wrap x -> let z = copy x in\n" ^
               "            match True with True -> f z)");
            let lat_copy =
              "lattice P <= Q\n" ^ tag_decls ^
              "datatype Cap : lattice\n" ^
              "datatype Hidden\n" ^
              "datacons Wrap : ∀e. Cap e ⟶ Hidden\n" ^
              "external let copy_cap : ∀e, g[g = e]. Cap e → Cap g = \"fun x -> x\"\n" in
            refuse_esc
              (lat_copy ^
               "let g f h = match B with B -> True\n" ^
               "  | A -> (match h with Wrap x -> let z = copy_cap x in\n" ^
               "            match B with B -> True | A -> f z)");
            let num_copy =
              tag_decls ^
              "datatype Hidden\n" ^
              "datacons Wrap : ∀n[0 ≤ n]. Integer n ⟶ Hidden\n" ^
              "external let add_zero : ∀m, k[k = m]. Integer m → Integer k = \"fun x -> x\"\n" in
            refuse_esc
              (num_copy ^
               "let g f h = match B with B -> True\n" ^
               "  | A -> (match h with Wrap x -> let z = add_zero x in\n" ^
               "            match B with B -> True | A -> f z)");
            (* Passing a visible index's raised result to [f] stays admitted. *)
            let visible_nested_ok =
              levels ^
              "let g f box = match B with B -> True\n" ^
              "  | A -> (match box with MkBox (x, y) -> let z = raise_level y in\n" ^
              "            match B with B -> True | A -> f z)" in
            assert_cli_dead_arm_hint visible_nested_ok;
            (* Deeper dead-arm nesting must keep inherited sort obligations
               deduplicated instead of doubling at each level. *)
            let rec nest_dead n body =
              if n <= 0 then body
              else "match B with B -> True | A -> (" ^ nest_dead (n - 1) body ^ ")" in
            let deep_esc decls call_expr =
              decls ^
              "let g f h = match B with B -> True\n" ^
              "  | A -> (match h with Wrap x -> let z = " ^ call_expr ^ " in " ^
              nest_dead 12 "f z" ^ ")" in
            let deep_ok decls call_expr =
              decls ^
              "let g h = match B with B -> True\n" ^
              "  | A -> (match h with Wrap x -> let z = " ^ call_expr ^ " in " ^
              nest_dead 12 "True" ^ ")" in
            refuse_esc (deep_esc ord_copy "copy x");
            refuse_esc (deep_esc lat_copy "copy_cap x");
            refuse_esc (deep_esc num_copy "add_zero x");
            assert_cli_dead_arm_hint (deep_ok ord_copy "copy x");
            assert_cli_dead_arm_hint (deep_ok lat_copy "copy_cap x");
            assert_cli_dead_arm_hint (deep_ok num_copy "add_zero x"));
        ]);
      floor_test
        ["liquid_bsearch.existential.tested_annotated";
         "liquid_bsearch.existential.tested"]
        "#254: bench/floor tested bsearch variants mark the dead lo <= m branch with assert false"
        (fun read_floor ->
        let tested_annotated =
          read_floor "liquid_bsearch.existential.tested_annotated" in
        let sigs, annot = infer_floor tested_annotated in
        Checker.check_program annot;
        let check_sig name expected =
          let actual = Format.asprintf "%a" Terms.pr_typscheme (List.assoc name sigs) in
          assert_bool (Printf.sprintf "%s: expected %s, got %s" name expected actual)
            (signature_tokens expected = signature_tokens actual) in
        check_sig "look"
          "∀i, k, n, a[n + 1 ≤ i ∧ 0 ≤ k]. a → Array (a, i) → Integer k → Integer n → Answer a";
        check_sig "bsearch"
          "∀n, a[0 ≤ n]. a → Array (a, n) → Answer a";
        ignore (compile_exported_ml
          ~run_suffix:(
            "let () =\n" ^
            "  assert (bsearch 3 [||] = NotFound);\n" ^
            "  assert (bsearch 3 [|3|] = Found 3);\n" ^
            "  assert (bsearch 2 [|3|] = NotFound);\n" ^
            "  assert (bsearch 4 [|1; 3; 4; 7|] = Found 4);\n" ^
            "  assert (bsearch 5 [|1; 3; 4; 7|] = NotFound)")
          annot);
        (* Reversing the repair reproduces the pre-#254 source, which #205
           rejects on the unreachable [else NotFound] arm of [if lo <= m]. *)
        let dead_arm = "      else assert false" in
        let orig_annotated =
          replace_all tested_annotated.source ~sub:dead_arm ~by:"      else NotFound" in
        let saved_flag = !Defs.deadcode_flag in
        Defs.deadcode_flag := false;
        Fun.protect ~finally:(fun () -> Defs.deadcode_flag := saved_flag) (fun () ->
            match infer_source orig_annotated with
            | _ -> assert_failure "original tested_annotated: expected unreachable arm rejection"
            | exception Terms.Contradiction (Defs.Num_sort, msg, None, loc) ->
              assert_equal ~printer:(fun s -> s) Invargent_search.Problem.unreachable_arm_msg msg;
              assert_bool "deadcode_flag should be set" !Defs.deadcode_flag;
              assert_equal ~printer:string_of_int 39 loc.Defs.beg_pos.Lexing.pos_lnum
            | exception exn ->
              assert_failure ("original tested_annotated: unexpected " ^
                              Terms.pr_to_str Terms.pr_exception exn));
        (* The unannotated twin carries [else assert false] on the same dead
           arm so the pair differs only by [look]'s type annotation. With
           #247's hidden-witness premise completion it converges to the same
           signatures, checks, and runs; its pre-#254 original reaches #205's
           post-convergence arm check on line 38. *)
        let tested =
          read_floor "liquid_bsearch.existential.tested" in
        let sigs_t, annot_t = infer_floor tested in
        Checker.check_program annot_t;
        let check_sig_t name expected =
          let actual = Format.asprintf "%a" Terms.pr_typscheme (List.assoc name sigs_t) in
          assert_bool (Printf.sprintf "tested %s: expected %s, got %s" name expected actual)
            (signature_tokens expected = signature_tokens actual) in
        check_sig_t "look"
          "∀i, k, n, a[n + 1 ≤ i ∧ 0 ≤ k]. a → Array (a, i) → Integer k → Integer n → Answer a";
        check_sig_t "bsearch"
          "∀n, a[0 ≤ n]. a → Array (a, n) → Answer a";
        ignore (compile_exported_ml
          ~run_suffix:(
            "let () =\n" ^
            "  assert (bsearch 3 [||] = NotFound);\n" ^
            "  assert (bsearch 3 [|3|] = Found 3);\n" ^
            "  assert (bsearch 2 [|3|] = NotFound);\n" ^
            "  assert (bsearch 4 [|1; 3; 4; 7|] = Found 4);\n" ^
            "  assert (bsearch 5 [|1; 3; 4; 7|] = NotFound)")
          annot_t);
        let orig_tested =
          replace_all tested.source ~sub:dead_arm ~by:"      else NotFound" in
        let saved_flag_t = !Defs.deadcode_flag in
        Defs.deadcode_flag := false;
        Fun.protect ~finally:(fun () -> Defs.deadcode_flag := saved_flag_t) (fun () ->
            match infer_source orig_tested with
            | _ -> assert_failure "original tested: expected unreachable arm rejection"
            | exception Terms.Contradiction (Defs.Num_sort, msg, None, loc) ->
              assert_equal ~printer:(fun s -> s) Invargent_search.Problem.unreachable_arm_msg msg;
              assert_bool "deadcode_flag should be set" !Defs.deadcode_flag;
              assert_equal ~printer:string_of_int 38 loc.Defs.beg_pos.Lexing.pos_lnum
            | exception exn ->
              assert_failure ("original tested: unexpected " ^
                              Terms.pr_to_str Terms.pr_exception exn)));
      floor_test ["liquid_bsearch.existential.annotated"]
        "#274: annotated existential floor bsearch proves its written precondition without a cut"
        (fun read_floor ->
        let annotated =
          read_floor "liquid_bsearch.existential.annotated" in
        let (sigs, annot), lines =
          Trace.capture (fun () -> infer_floor annotated) in
        Checker.check_program annot;
        let check_sig name expected =
          let actual = Format.asprintf "%a" Terms.pr_typscheme (List.assoc name sigs) in
          assert_bool (Printf.sprintf "%s: expected %s, got %s" name expected actual)
            (signature_tokens expected = signature_tokens actual) in
        check_sig "look"
          "∀i, k, n, a[n + 1 ≤ i ∧ 0 ≤ k]. a → Array (a, i) → Integer k → Integer n → Answer a";
        check_sig "bsearch"
          "∀n, a[0 ≤ n]. a → Array (a, n) → Answer a";
        assert_bool "expected TRACE num_proved line for 0 <= m"
          (List.exists (fun l -> contains l "TRACE num_proved ") lines);
        assert_bool "must not need rounded abduction retry"
          (not (List.exists (fun l -> contains l "round_int=true") lines));
        ignore (compile_exported_ml
          ~run_suffix:(
            "let () =\n" ^
            "  assert (bsearch 3 [||] = NotFound);\n" ^
            "  assert (bsearch 3 [|3|] = Found 3);\n" ^
            "  assert (bsearch 2 [|3|] = NotFound);\n" ^
            "  assert (bsearch 4 [|1; 3; 4; 7|] = Found 4);\n" ^
            "  assert (bsearch 5 [|1; 3; 4; 7|] = NotFound)")
          annot));
      "#274: integer entailment pre-check proves a written precondition and leaves unentailed goals rational" >:: (fun () ->
        let decls = {|
external let div2 : ∀n. Integer n → ∃k[2 k ≤ n ∧ n ≤ 2 k + 1]. Integer k =
  "fun n -> let q = n / 2 in if n mod 2 < 0 then q - 1 else q"
external let nonneg : ∀k[0 ≤ k]. Integer k → Bool = "fun k -> k >= 0"
external let leq_bound : ∀k, n[k + 1 ≤ n]. Integer k → Integer n → Bool = "fun k n -> k + 1 <= n"
|} in
        (* 1. Minimal written precondition: 0 <= k <= n entails 0 <= div2 (n + k)
           over the integers only; the written scheme is preserved without strengthening
           even with no caller test blocking [1 <= n]. *)
        let exact_src = decls ^ {|
let rec half : ∀k, n[k ≤ n ∧ 0 ≤ k]. Integer k → Integer n → Bool =
  fun lo hi -> let m = div2 (hi + lo) in nonneg m
|} in
        let (sigs, annot), lines =
          Trace.capture (fun () -> infer_source ~check:true exact_src) in
        let actual = Terms.pr_to_str Terms.pr_typscheme (List.assoc "half" sigs) in
        assert_bool ("half should keep its written precondition, got: " ^ actual)
          (signature_tokens actual =
           signature_tokens "∀k, n[k ≤ n ∧ 0 ≤ k]. Integer k → Integer n → Bool");
        assert_bool "expected TRACE num_proved on half"
          (List.exists (fun l -> contains l "TRACE num_proved ") lines);
        assert_bool "half should not use round_int=true"
          (not (List.exists (fun l -> contains l "round_int=true") lines));
        Checker.check_program annot;
        ignore (compile_exported_ml
          ~run_suffix:"let () = assert (half 0 0); assert (half 1 3)" annot);
        (* 2. Boundary neighbour: without 0 <= k, lo = hi = -1 gives m = -1, so
           0 <= m is not entailed on pass 1; num_proved does not fire on pass 1,
           abduction strengthens the precondition with 0 <= k (#247), and pass 2
           then proves 0 <= m over the integers. *)
        let weak_src = decls ^ {|
let rec half : ∀k, n[k ≤ n ∧ _]. Integer k → Integer n → Bool =
  fun lo hi -> let m = div2 (hi + lo) in nonneg m
|} in
        let (weak_sigs, weak_annot), weak_lines =
          Trace.capture (fun () -> infer_source ~check:true weak_src) in
        let weak_actual = Terms.pr_to_str Terms.pr_typscheme (List.assoc "half" weak_sigs) in
        assert_bool ("weak half must strengthen its precondition with 0 <= k, got: " ^ weak_actual)
          (signature_tokens weak_actual =
           signature_tokens "∀k, n[k ≤ n ∧ 0 ≤ k]. Integer k → Integer n → Bool");
        assert_bool "weak half must not emit TRACE num_proved on pass 1"
          (not (List.exists (fun l -> contains l "TRACE num_proved pass=1") weak_lines));
        Checker.check_program weak_annot;
        (* 3. Mixed branch: 0 <= m is proved by rounding while m + 1 <= n is
           not entailed and stays on rational abduction, adding only the upper
           bound without strengthening the written precondition on lo/hi. *)
        let mixed_src = decls ^ {|
let rec half_upper : ∀k, i, n[k ≤ i ∧ 0 ≤ k ∧ _]. Integer k → Integer i → Integer n → Bool =
  fun lo hi bound ->
    let m = div2 (hi + lo) in
    if nonneg m then leq_bound m bound else False
|} in
        let (mixed_sigs, mixed_annot), mixed_lines =
          Trace.capture (fun () -> infer_source ~check:true mixed_src) in
        let mixed_actual =
          Terms.pr_to_str Terms.pr_typscheme (List.assoc "half_upper" mixed_sigs) in
        assert_bool ("half_upper should keep 0 <= i <= k and add only k + 1 <= n, got: " ^ mixed_actual)
          (signature_tokens mixed_actual =
           signature_tokens "∀i, k, n[i ≤ k ∧ 0 ≤ i ∧ k + 1 ≤ n]. Integer i → Integer k → Integer n → Bool");
        assert_bool "mixed branch should emit TRACE num_proved for 0 <= m"
          (List.exists (fun l -> contains l "TRACE num_proved ") mixed_lines);
        assert_bool "mixed branch should not use round_int=true"
          (not (List.exists (fun l -> contains l "round_int=true") mixed_lines));
        Checker.check_program mixed_annot;
        ignore (compile_exported_ml
          ~run_suffix:"let () = assert (half_upper 0 0 1); assert (half_upper 1 3 4)"
          mixed_annot));
      "#274: fractional integer equation does not vacuously prove a contradicting inequality" >:: (fun () ->
        (* [2 m = 1] has no integer witness, so [m <= 0] must not be vacuously
           proved from its rounded negation [m >= 1], and the program must fail
           in search even with the checker off. *)
        let frac_src = {|
external let odd_half : ∀m[2 m = 1 ∧ m ≤ 0]. Integer 0 → Integer m = "fun _ -> 0"
let bad : Integer 0 → Integer 0 = fun z -> let _ = odd_half z in z
|} in
        let frac_outcome, frac_lines =
          Trace.capture (fun () ->
              try ignore (infer_source ~check:false frac_src); `Accepted
              with Terms.NoAnswer _ | Terms.Contradiction _ | Terms.Suspect _ -> `Rejected) in
        assert_equal ~msg:"fractional integer witness must be rejected in search"
          `Rejected frac_outcome;
        assert_bool "fractional integer witness must not emit TRACE num_proved"
          (not (List.exists (fun l -> contains l "TRACE num_proved ") frac_lines)));
      floor_test ["liquid_bsearch_harder.universal"]
        "#313: universal liquid_bsearch_harder is accepted with Array (a, 1)"
        (fun read_floor ->
        (* Regression fixture for the universal floor variant of
           liquid_bsearch_harder: fractional intermediate bounds such as
           [n <= 3/2] must not be rounded inside [prove_integer_goals] to
           drop the tightening goal [n <= 1]. *)
        let universal =
          read_floor "liquid_bsearch_harder.universal" in
        let (sigs, annot), lines =
          Trace.capture (fun () -> infer_floor universal) in
        Checker.check_program annot;
        let actual =
          Terms.pr_to_str Terms.pr_typscheme (List.assoc "bsearch" sigs) in
        assert_bool
          ("universal liquid_bsearch_harder: expected Array (a, 1), got: " ^ actual)
          (signature_tokens actual =
           signature_tokens "∀a. a → Array (a, 1) → Answer a");
        assert_bool "universal liquid_bsearch_harder must not emit TRACE num_proved"
          (not (List.exists (fun l -> contains l "TRACE num_proved ") lines));
        ignore (compile_exported_ml
          ~run_suffix:(
            "let () =\n" ^
            "  assert (bsearch 3 [|3|] = Found 3);\n" ^
            "  assert (bsearch 2 [|3|] = NotFound)")
          annot));
      "#313: fractional premises do not drop tightening goals in prove_integer_goals" >:: (fun () ->
        (* Fast negative control: on a 2-pass fractional-premise loop,
           [prove_integer_goals] must not round [n <= 3/2] from pass 1 to drop
           [n <= k + 1] at [k = 0] on pass 3, so rational abduction tightens
           the precondition to an integer bound instead of keeping [n <= 3/2]. *)
        let frac_loop_src = {|
external let at_most_three_halves : ∀n[2 n ≤ 3]. Integer n → Bool = "fun _ -> true"
external let at_most_succ : ∀n, k[n ≤ k + 1]. Integer n → Integer k → Bool = "fun _ _ -> true"
let f b n =
  let rec loop k =
    if b then at_most_succ n k else loop k in
  if at_most_three_halves n then loop 0 else False
|} in
        let (fl_sigs, fl_annot), fl_lines =
          Trace.capture (fun () -> infer_source ~check:true frac_loop_src) in
        let fl_actual =
          Terms.pr_to_str Terms.pr_typscheme (List.assoc "f" fl_sigs) in
        assert_bool
          ("fractional-premise loop should tighten past n <= 3/2, got: " ^ fl_actual)
          (signature_tokens fl_actual =
           signature_tokens "∀n[n ≤ 0]. Bool → Integer n → Bool");
        assert_bool "fractional-premise loop must not emit TRACE num_proved"
          (not (List.exists (fun l -> contains l "TRACE num_proved ") fl_lines));
        Checker.check_program fl_annot;
        ignore (compile_exported_ml
          ~run_suffix:"let () = assert (f true 0)" fl_annot);
        (* 3. Mixed-sort written fractional premise: an opened package with
           written [n <= 1/2] alongside a rational bound [x <= n] must still
           discharge [n <= 0] in [prove_integer_goals] even though the
           rational variable blocks [abd.rounded_retry]. *)
        let written_frac_src = {|
external let mk_half : ∀x. Num x → ∃n[n ≤ 1/2 ∧ x ≤ n]. Integer n = "fun _ -> 0"
external let nonpos : ∀n[n ≤ 0]. Integer n → Bool = "fun n -> n <= 0"
let check_half : ∀x. Num x → Bool = fun x ->
  let n = mk_half x in nonpos n
|} in
        let (wf_sigs, wf_annot), wf_lines =
          Trace.capture (fun () -> infer_source ~check:true written_frac_src) in
        let wf_actual =
          Terms.pr_to_str Terms.pr_typscheme (List.assoc "check_half" wf_sigs) in
        assert_bool
          ("written fractional premise should keep ∀x. Num x → Bool, got: " ^ wf_actual)
          (signature_tokens wf_actual =
           signature_tokens "∀x. Num x → Bool");
        assert_bool "written fractional premise should emit TRACE num_proved"
          (List.exists (fun l -> contains l "TRACE num_proved ") wf_lines);
        Checker.check_program wf_annot;
        ignore (compile_exported_ml
          ~run_suffix:"let () = assert (check_half 0.0)" wf_annot));
      "#329: every bench/floor/*.gadt variant has a pinned verdict test" >:: (fun () ->
        let on_disk =
          Sys.readdir (floor_dir ()) |> Array.to_list
          |> List.filter_map (fun file ->
              if Filename.check_suffix file ".gadt" then
                Some (Filename.chop_suffix file ".gadt")
              else None)
          |> List.sort String.compare in
        let registered =
          List.sort_uniq String.compare !floor_variants_registered in
        assert_equal
          ~msg:"bench/floor/*.gadt variants must match registered floor verdict tests"
          ~printer:(String.concat ", ")
          registered on_disk);
      floor_test ["liquid_bsearch.universal.annotated"]
        "#329: bench/floor universal annotated bsearch converges on rigid search"
        (fun read_floor ->
        let fixture = read_floor "liquid_bsearch.universal.annotated" in
        let _, annot = infer_floor fixture in
        Checker.check_program annot;
        ignore (compile_exported_ml annot));
      floor_test ["liquid_heapsort.existential.letbound"]
        "#329: bench/floor existential letbound heapsort checks and runs"
        (fun read_floor ->
        let sigs, annot = infer_floor (read_floor "liquid_heapsort.existential.letbound") in
        Checker.check_program annot;
        let check_sig name expected =
          let actual = Terms.pr_to_str Terms.pr_typscheme (List.assoc name sigs) in
          assert_bool (Printf.sprintf "%s: expected %s, got %s" name expected actual)
            (equal_signature_tokens expected actual) in
        check_sig "heapify"
          "∀i, k, n, a[i ≤ k ∧ 0 ≤ n]. Integer i → Array (a, k) → Integer n → ()";
        check_sig "buildheap"
          "∀k, n, a[k ≤ n]. Integer k → Array (a, n) → ()";
        check_sig "heapsort"
          "∀i, k, n, a[i ≤ k ∧ k ≤ n]. Integer i → Integer k → Array (a, n) → ()";
        check_sig "print_array"
          "∀i, k, n[0 ≤ n ∧ k ≤ i]. Array (String, i) → Integer n → Integer k → ()";
        ignore (compile_exported_ml
          ~run_suffix:(
            "let () =\n" ^
            "  let empty = [||] in\n" ^
            "  heapsort 0 0 empty;\n" ^
            "  assert (empty = [||]);\n" ^
            "  let single = [|7|] in\n" ^
            "  heapsort 1 1 single;\n" ^
            "  assert (single = [|7|]);\n" ^
            "  let data = [|3; 1; 4; 1; 5; 9; 2; 6|] in\n" ^
            "  heapsort 8 8 data;\n" ^
            "  assert (data = [|1; 1; 2; 3; 4; 5; 6; 9|])")
          annot));
      (* Note: the three fft floor variants below take more than a few seconds;
         keep them separate and unskipped so sharding and CI slicing distribute
         them and floor-division table regressions fail CI. *)
      floor_fft_accepts "liquid_fft.existential.letbound"
        "#329: bench/floor existential letbound fft checks"
        "∀k, n[n + 1 ≤ k ∧ 1 ≤ n]. Array (Float, n + 1) → Array (Float, k) → Integer n";
      floor_fft_accepts "liquid_fft.existential.annotated"
        "#329: bench/floor existential annotated fft checks"
        "∀k, n[n + 1 ≤ k ∧ 1 ≤ n]. Array (Float, n + 1) → Array (Float, k) → Integer n";
      floor_test ["liquid_fft.existential.hoisted"]
        "#329: bench/floor existential hoisted fft rejects with numeric quantifier violation"
        (fun read_floor ->
        let fixture = read_floor "liquid_fft.existential.hoisted" in
        assert_rejected "liquid_fft.existential.hoisted"
          (Quantifier_violation Defs.Num_sort)
          (fun () -> ignore (infer_floor fixture)));
      "#204: reachable assert false reports location and reachability in unguarded and guarded cases" >:: (fun () ->
        let check_message ?check label expected_sort expected_text source =
          let saved_file = !Defs.current_file_name
          and saved_deadcode = !Defs.deadcode_flag
          and saved_term_to = !Defs.term_abd_timeout_flag
          and saved_term_fail = !Defs.term_abd_fail_flag in
          Defs.current_file_name := "<inline source>";
          Defs.deadcode_flag := false;
          Defs.term_abd_timeout_flag := false;
          Defs.term_abd_fail_flag := false;
          Fun.protect
            ~finally:(fun () ->
                Defs.current_file_name := saved_file;
                Defs.deadcode_flag := saved_deadcode;
                Defs.term_abd_timeout_flag := saved_term_to;
                Defs.term_abd_fail_flag := saved_term_fail)
            (fun () ->
               match infer_source ?check source with
               | _ -> assert_failure (label ^ ": expected reachable assert false rejection")
               | exception (Terms.NoAnswer (sort, msg, None, _) as exn) ->
                 assert_equal ~msg:label ~printer:Defs.sort_str expected_sort sort;
                 assert_equal ~msg:label ~printer:(fun s -> s)
                   Invargent_search.Problem.reachable_assert_msg msg;
                 assert_equal ~msg:label ~printer:(fun s -> s) expected_text
                   (Terms.pr_to_str Terms.pr_exception exn);
                 assert_bool (label ^ ": term timeout flag should stay clear")
                   (not !Defs.term_abd_timeout_flag);
                 assert_bool (label ^ ": term fail flag should stay clear")
                   (not !Defs.term_abd_fail_flag);
                 assert_bool (label ^ ": deadcode flag should stay clear")
                   (not !Defs.deadcode_flag)
               | exception exn ->
                 assert_failure (label ^ ": unexpected " ^
                                 Terms.pr_to_str Terms.pr_exception exn)) in
        let unguarded = "let fail = fun x -> assert false" in
        let unguarded_expected =
          "File \"<inline source>\", line 1, characters 20-32:\n\
           No answer in type: assert false is reachable\n" in
        check_message "unguarded default" Defs.Type_sort unguarded_expected unguarded;
        check_message ~check:false "unguarded -no_check" Defs.Type_sort unguarded_expected unguarded;
        let guarded = pick_seed ^ "let f = function Pick n when n <= 0 -> assert false" in
        let guarded_expected =
          "File \"<inline source>\", line 3, characters 39-51:\n\
           No answer in num: assert false is reachable\n" in
        check_message "guarded default" Defs.Num_sort guarded_expected guarded;
        check_message ~check:false "guarded -no_check" Defs.Num_sort guarded_expected guarded;
        check_message "unguarded match keeps clean flags" Defs.Type_sort
          "File \"<inline source>\", line 1, characters 38-50:\n\
           No answer in type: assert false is reachable\n"
          "let f = fun x -> match x with True -> assert false | False -> True";
        check_message "recursive with test preserves assert false through call_inputs" Defs.Type_sort
          "File \"<inline source>\", line 1, characters 24-36:\n\
           No answer in type: assert false is reachable\n"
          "let rec fail = fun x -> assert false\ntest fail 0";
        let _, reached =
          TestFixtures.reached_during (fun () ->
              check_message "guarded external caller preserves assert false through guardless_callers"
                Defs.Type_sort
                "File \"<inline source>\", line 4, characters 24-36:\n\
                 No answer in type: assert false is reachable\n"
                ("datatype Box\n\
                  datacons B : ∀n[0 ≤ n]. Box\n\
                  external let box : Box = \"B\"\n\
                  let rec fail = fun x -> assert false\n\
                  test (match box with B -> fail True)")) in
        assert_bool "guardless_callers should be reached"
          (List.memq Strategy.guardless_callers reached);
        check_message "order sort reachable assert false" Defs.Order_sort
          "File \"<inline source>\", line 6, characters 26-38:\n\
           No answer in order: assert false is reachable\n"
          ("order Low ≤ High\n\
            datatype Level : order\n\
            datacons LLow : Level Low\n\
            datatype Box\n\
            datacons Box : ∀o[Low ≤ o]. Level o ⟶ Box\n\
            let f = function Box _ -> assert false");
        let saved_neg = !SearchConfig.neg_constrns
        and saved_file = !Defs.current_file_name in
        SearchConfig.neg_constrns := false;
        Defs.current_file_name := "<inline source>";
        Fun.protect
          ~finally:(fun () ->
              SearchConfig.neg_constrns := saved_neg;
              Defs.current_file_name := saved_file)
          (fun () ->
             match infer_source unguarded with
             | _ -> assert_failure "final check should reject reachable assert false"
             | exception (Terms.Contradiction (Defs.Type_sort, msg, None, _) as exn) ->
               assert_equal ~printer:(fun s -> s) Invargent_search.Problem.reachable_assert_msg msg;
               assert_equal ~printer:(fun s -> s)
                 "File \"<inline source>\", line 1, characters 20-32:\n\
                  Contradiction in type: assert false is reachable\n"
                 (Terms.pr_to_str Terms.pr_exception exn)
             | exception exn ->
               assert_failure ("final check: unexpected " ^
                               Terms.pr_to_str Terms.pr_exception exn));
        (* Neighbouring programs whose assert false is unreachable stay accepted and run. *)
        let guarded_ok =
          pick_seed ^
          "let f = function Pick n when 1 <= n -> assert false | Pick n -> True\n\
           external let check : Bool → Bool = \"fun b -> assert b; b\"\n\
           let ok = check (f (Pick 0))" in
        let sigs, annot = infer_source guarded_ok in
        let actual = Format.asprintf "%a" Terms.pr_typscheme (List.assoc "f" sigs) in
        assert_bool actual (signature_tokens "Seed → Bool" = signature_tokens actual);
        check_and_run annot;
        let gadt_ok =
          "datatype A\n\
           datatype B\n\
           datatype Tag : type\n\
           datacons TA : Tag A\n\
           datacons TB : Tag B\n\
           let f = function TA -> assert false | TB -> True\n\
           external let check : Bool → Bool = \"fun b -> assert b; b\"\n\
           let ok = check (f TB)" in
        let sigs, annot = infer_source gadt_ok in
        let actual = Format.asprintf "%a" Terms.pr_typscheme (List.assoc "f" sigs) in
        assert_bool actual (signature_tokens "Tag B → Bool" = signature_tokens actual);
        check_and_run annot);
      "#262: reachable assert false paired with integer-returning arm names assert false" >:: (fun () ->
        let check_message ?check label expected_sort expected_text source =
          let saved_file = !Defs.current_file_name
          and saved_deadcode = !Defs.deadcode_flag
          and saved_term_to = !Defs.term_abd_timeout_flag
          and saved_term_fail = !Defs.term_abd_fail_flag
          and saved_num_flags = Defs.save_solver_flags () in
          Defs.current_file_name := "<inline source>";
          Defs.deadcode_flag := false;
          Defs.term_abd_timeout_flag := false;
          Defs.term_abd_fail_flag := false;
          Defs.clear_num_abd_flags ();
          Fun.protect
            ~finally:(fun () ->
                Defs.current_file_name := saved_file;
                Defs.deadcode_flag := saved_deadcode;
                Defs.term_abd_timeout_flag := saved_term_to;
                Defs.term_abd_fail_flag := saved_term_fail;
                Defs.restore_solver_flags saved_num_flags)
            (fun () ->
               match infer_source ?check source with
               | _ -> assert_failure (label ^ ": expected reachable assert false rejection")
               | exception (Terms.NoAnswer (sort, msg, None, _) as exn) ->
                 assert_equal ~msg:label ~printer:Defs.sort_str expected_sort sort;
                 assert_equal ~msg:label ~printer:(fun s -> s)
                   Invargent_search.Problem.reachable_assert_msg msg;
                 assert_equal ~msg:label ~printer:(fun s -> s) expected_text
                   (Terms.pr_to_str Terms.pr_exception exn);
                 assert_bool (label ^ ": term timeout flag should stay clear")
                   (not !Defs.term_abd_timeout_flag);
                 assert_bool (label ^ ": term fail flag should stay clear")
                   (not !Defs.term_abd_fail_flag);
                 assert_bool (label ^ ": num timeout flag should stay clear")
                   (not !Defs.num_abd_timeout_flag);
                 assert_bool (label ^ ": num candidates flag should stay clear")
                   (not !Defs.num_abd_candidates_flag);
                 assert_bool (label ^ ": num fail flag should stay clear")
                   (not !Defs.num_abd_fail_flag);
                 assert_bool (label ^ ": deadcode flag should stay clear")
                   (not !Defs.deadcode_flag)
               | exception exn ->
                 assert_failure (label ^ ": unexpected " ^
                                 Terms.pr_to_str Terms.pr_exception exn)) in
        let repro1 =
          "datatype A\n\
           datacons A : A\n\
           datacons B : A\n\
           let f = function A -> assert false | B -> 1" in
        let repro1_expected =
          "File \"<inline source>\", line 4, characters 22-34:\n\
           No answer in type: assert false is reachable\n" in
        check_message "integer-returning arm default" Defs.Type_sort repro1_expected repro1;
        check_message ~check:false "integer-returning arm -no_check" Defs.Type_sort repro1_expected repro1;
        let repro2 =
          "let f = fun x -> match True with True -> assert false | False -> 1" in
        let repro2_expected =
          "File \"<inline source>\", line 1, characters 41-53:\n\
           No answer in type: assert false is reachable\n" in
        check_message "match True with integer-returning arm" Defs.Type_sort repro2_expected repro2;
        check_message "return index tied to argument" Defs.Num_sort
          "File \"<inline source>\", line 4, characters 31-43:\n\
           No answer in num: assert false is reachable\n"
          ("datatype A\n\
            datacons A : A\n\
            datacons B : A\n\
            let f = fun n -> function A -> assert false | B -> n + 1");
        check_message "mixed excludable guard and unavoidable assert false" Defs.Num_sort
          "File \"<inline source>\", line 1, characters 77-89:\n\
           No answer in num: assert false is reachable\n"
          "let f = fun n -> match True with True when n <= 0 -> assert false | False -> assert false | _ -> 1";
        check_message "exhaustive contradictory numeric guards" Defs.Num_sort
          "File \"<inline source>\", line 1, characters 32-44:\n\
           No answer in num: assert false is reachable\n"
          "let f = fun n -> if n <= 0 then assert false else if 0 <= n then assert false else True";
        (* Conflicting positive integer-returning arms still report numerical abduction failure. *)
        assert_rejects "conflicting integer arms" Num_abduction
          ("datatype A\n\
            datacons A : A\n\
            datacons B : A\n\
            datacons C : A\n\
            let f = function A -> assert false | B -> 1 | C -> 2");
        (* A numeric abduction budget stop is not converted into a false reachable assert false. *)
        let saved_to = !GuardBudget.abd_timeout_count
        and saved_cands = !SearchConfig.num_abd_candidates_count
        and saved_num_flags = Defs.save_solver_flags () in
        GuardBudget.abd_timeout_count := 1;
        SearchConfig.num_abd_candidates_count := 1;
        Defs.clear_num_abd_flags ();
        Fun.protect
          ~finally:(fun () ->
              GuardBudget.abd_timeout_count := saved_to;
              SearchConfig.num_abd_candidates_count := saved_cands;
              Defs.restore_solver_flags saved_num_flags)
          (fun () ->
             assert_rejects "budget stop on valid guarded function" Num_budget
               "let f = fun n -> match True with True when n <= 0 -> assert false | _ -> 1");
        (* Neighbouring programs with integer-returning arms whose assert false is unreachable
           stay accepted and execute cleanly. *)
        let gadt_int_ok =
          "datatype Tag : int\n\
           datacons T0 : Tag 0\n\
           datacons T1 : Tag 1\n\
           let f = function T0 -> assert false | T1 -> 1\n\
           external let check : Integer 1 → Bool = \"fun n -> assert (n = 1); true\"\n\
           let ok = check (f T1)" in
        let sigs, annot = infer_source gadt_int_ok in
        let actual = Format.asprintf "%a" Terms.pr_typscheme (List.assoc "f" sigs) in
        assert_bool actual (signature_tokens "∀n[1 ≤ n]. Tag n → Integer 1" = signature_tokens actual);
        check_and_run annot;
        let guarded_int_ok =
          "let f = fun n -> match True with True when n <= 0 -> assert false | _ -> 1\n\
           external let check : Integer 1 → Bool = \"fun n -> assert (n = 1); true\"\n\
           let ok = check (f 1)" in
        let sigs, annot = infer_source guarded_int_ok in
        let actual = Format.asprintf "%a" Terms.pr_typscheme (List.assoc "f" sigs) in
        assert_bool actual
          (signature_tokens "∀n[1 ≤ n]. Integer n → Integer 1" = signature_tokens actual);
        check_and_run annot);
      "#178: budget hints stay on the reported attempt across retries" >::: [
        "term abduction hints survive a branch_packages retry that exhausts iterations" >:: (fun () ->
          let source =
            "datatype Switch\n\
             datacons L : Switch\n\
             datacons R : Switch\n\
             datatype Tag : type\n\
             datacons TBool : Tag Bool\n\
             datacons TInt : Tag (Integer 0)\n\
             let hide : ∀a. Switch → Tag a → ∃b.b =\n\
               fun s -> efunction t ->\n\
                 (match s with\n\
                  | L -> (fun x -> x)\n\
                  | R -> (match t with TBool -> True | TInt -> 0))\n" in
          let saved_iters = !SearchConfig.iterations_timeout
          and saved_flags = Defs.save_solver_flags () in
          Fun.protect
            ~finally:(fun () ->
                SearchConfig.iterations_timeout := saved_iters;
                Defs.restore_solver_flags saved_flags)
            (fun () ->
               SearchConfig.iterations_timeout := 0;
               let has_timeout lines =
                 List.exists (starts_with "TRACE solve timeout") lines in
               let (default_flags, reached), default_trace =
                 Trace.capture (fun () ->
                     TestFixtures.reached_during (fun () ->
                         assert_rejected "attempt 1 fails in term abduction" Type_abduction
                           (fun () -> ignore (infer_source ~check:false source));
                         Defs.save_solver_flags ())) in
               assert_bool "branch_packages should be reached"
                 (List.memq Strategy.branch_packages reached);
               assert_bool "branch_packages retry should actually hit solver timeout"
                 (has_timeout default_trace);
               assert_bool "term timeout flag from attempt 1 must survive"
                 default_flags.Defs.term_timeout;
               assert_bool "term fail flag from attempt 1 must survive"
                 default_flags.Defs.term_fail;
               assert_bool "iteration timeout flag from retry must not leak"
                 (not default_flags.Defs.iter_timeout);
               let off_flags, off_trace =
                 Trace.capture (fun () ->
                     Strategy.without ["branch_packages"] (fun () ->
                         assert_rejected "without branch_packages attempt 1 fails in term abduction"
                           Type_abduction
                           (fun () -> ignore (infer_source ~check:false source));
                         Defs.save_solver_flags ())) in
               assert_bool "disabled run must not hit solver timeout"
                 (not (has_timeout off_trace));
               assert_equal ~msg:"disabling branch_packages keeps the same diagnostic flags"
                 off_flags default_flags);
          let ok_source =
            source ^
            "let left = let _ = hide L TBool in True\n\
             let right = let _ = hide R TInt in True\n" in
          let _, annot = infer_source ok_source in
          check_and_run annot);
        "value_patterns preserves attempt 1's iteration hint against a numeric retry" >:: (fun () ->
          let iter_vs_num =
            "datatype Packet : int\n\
             datacons Pack : ∀n[0 ≤ n]. Integer n ⟶ Packet n\n\
             external let need_neg : ∀n[n ≤ -1]. Packet n → Bool = \"fun _ -> true\"\n\
             let rec loop : ∀n,k[_]. Packet n → Integer k → Bool =\n\
               fun p x -> if x <= 0 then need_neg p else loop p (x - 1)\n" in
          let saved_iters = !SearchConfig.iterations_timeout
          and saved_flags = Defs.save_solver_flags () in
          Fun.protect
            ~finally:(fun () ->
                SearchConfig.iterations_timeout := saved_iters;
                Defs.restore_solver_flags saved_flags)
            (fun () ->
               SearchConfig.iterations_timeout := 1;
               let has_failed lines =
                 List.exists (starts_with "TRACE solve failed") lines in
               let (default_flags, reached), default_trace =
                 Trace.capture (fun () ->
                     TestFixtures.reached_during (fun () ->
                         assert_rejected "attempt 1 runs out of iterations" Not_converging
                           (fun () -> ignore (infer_source ~check:false iter_vs_num));
                         Defs.save_solver_flags ())) in
               assert_bool "value_patterns should be reached on iter_vs_num"
                 (List.memq Strategy.value_patterns reached);
               assert_bool "value_patterns retry should actually run and fail numerically"
                 (has_failed default_trace);
               assert_bool "iteration timeout flag from attempt 1 must survive"
                 default_flags.Defs.iter_timeout;
               assert_bool "numeric timeout flag from value_patterns retry must not leak"
                 (not default_flags.Defs.num_timeout);
               assert_bool "numeric candidate flag from value_patterns retry must not leak"
                 (not default_flags.Defs.num_candidates);
               assert_bool "numeric fail flag from value_patterns retry must not leak"
                 (not default_flags.Defs.num_fail);
               let off_flags, off_trace =
                 Trace.capture (fun () ->
                     Strategy.without ["value_patterns"] (fun () ->
                         assert_rejected "without value_patterns attempt 1 runs out of iterations"
                           Not_converging
                           (fun () -> ignore (infer_source ~check:false iter_vs_num));
                         Defs.save_solver_flags ())) in
               assert_bool "disabled run must only hit iteration timeout, not numeric failure"
                 (not (has_failed off_trace));
               assert_equal ~msg:"disabling value_patterns keeps the same iteration flags"
                 off_flags default_flags));
        "value_patterns preserves attempt 1's numeric timeout without leaking retry's deadcode hint" >:: (fun () ->
          let header =
            "datatype Packet : int\n\
             datacons Pack : ∀n[0 ≤ n]. Integer n ⟶ Packet n\n\
             external let need_neg : ∀n[n ≤ -1]. Integer n → Bool = \"fun _ -> true\"\n" in
          let num_timeout_vs_deadcode =
            header ^
            "let rec loop : ∀n[_]. Packet n → Integer n → Bool =\n\
               fun p x -> if x <= 0 then need_neg x else loop p (x - 1)\n" in
          let unpacked_retry =
            header ^
            "let rec loop : ∀n[_]. Packet n → Integer n → Bool =\n\
               fun p x -> match p with Pack _ -> if x <= 0 then need_neg x else loop p (x - 1)\n" in
          let saved_flags = Defs.save_solver_flags () in
          Fun.protect
            ~finally:(fun () -> Defs.restore_solver_flags saved_flags)
            (fun () ->
               let retry_flags =
                 Strategy.without ["value_patterns"] (fun () ->
                     assert_rejected "unpacked retry hits deadcode under Pack" Num_budget
                       (fun () -> ignore (infer_source ~check:false unpacked_retry));
                     Defs.save_solver_flags ()) in
               assert_bool "unpacked value-pattern search must actually set deadcode"
                 retry_flags.Defs.deadcode;
               let count_failed lines =
                 List.length (List.filter (starts_with "TRACE solve failed") lines) in
               let (default_flags, reached), default_trace =
                 Trace.capture (fun () ->
                     TestFixtures.reached_during (fun () ->
                         assert_rejected "attempt 1 exhausts numeric timeout" Num_budget
                           (fun () -> ignore (infer_source ~check:false num_timeout_vs_deadcode));
                         Defs.save_solver_flags ())) in
               assert_bool "value_patterns should be reached on num_timeout_vs_deadcode"
                 (List.memq Strategy.value_patterns reached);
               assert_bool "numeric timeout flag from attempt 1 must survive"
                 default_flags.Defs.num_timeout;
               assert_bool "deadcode flag from value_patterns retry must not leak"
                 (not default_flags.Defs.deadcode);
               assert_bool "numeric fail flag must stay clear"
                 (not default_flags.Defs.num_fail);
               let off_flags, off_trace =
                 Trace.capture (fun () ->
                     Strategy.without ["value_patterns"] (fun () ->
                         assert_rejected "without value_patterns attempt 1 exhausts numeric timeout"
                           Num_budget
                           (fun () -> ignore (infer_source ~check:false num_timeout_vs_deadcode));
                         Defs.save_solver_flags ())) in
               assert_bool "value_patterns retry must run additional solver attempts"
                 (count_failed default_trace > count_failed off_trace);
               assert_equal ~msg:"disabling value_patterns keeps the same numeric flags"
                 off_flags default_flags));
      ];
      "#244: ordinary refusals keep budget flags clear and search restores flags" >::: [
        "JointAbd.run sets Failed only when failing branches are individually solvable" >:: (fun () ->
          let open Invargent_search in
          let fail_timeout = ref 1 in
          (* Each branch specifies its answers on init_acc and on non-empty acc,
             plus whether attempt simulates a step timeout. *)
          let mk ?(timeout_on_empty=false) ?(timeout_on_nonempty=false)
              ?(raise_on_probe=false) id on_empty on_nonempty =
            (id, on_empty, on_nonempty, timeout_on_empty, timeout_on_nonempty,
             raise_on_probe, ref false) in
          let run brs =
            let fail_flag = ref false and timeout_flag = ref false in
            let attempt ~discard ~validation acc
                (_id, on_empty, on_nonempty, timeout_on_empty, timeout_on_nonempty,
                 raise_on_probe, seen_nonempty) =
              if acc <> [] then seen_nonempty := true;
              if acc = [] && discard = [] && raise_on_probe && !seen_nonempty then
                failwith "probe failure"
              else if acc = [] && timeout_on_empty then
                JointAbd.Out_of_budget
              else if acc <> [] && timeout_on_nonempty then
                JointAbd.Out_of_budget
              else
                let cands = if acc = [] then on_empty else on_nonempty in
                match List.find_opt (fun a ->
                    not (List.exists (fun d -> List.mem a d) discard)) cands with
                | None -> JointAbd.Unsolved
                | Some a -> JointAbd.Solved (a :: acc, validation) in
            try
              ignore (JointAbd.run ~sort:Defs.Num_sort ~limit:!fail_timeout
                        ~observe:ignore
                        ~note:(function
                            | JointAbd.Timeout -> timeout_flag := true
                            | JointAbd.Timeout_cleared -> timeout_flag := false
                            | JointAbd.Failed -> fail_flag := true)
                        ~taut:(fun ans -> ans = [])
                        ~cut:(fun ans -> ans)
                        ~attempt
                        ~refuse:(fun _ -> Terms.Suspect ([], Defs.dummy_loc))
                        ~discard:[] ~validation:() [] brs);
              assert_failure "expected JointAbd.run to raise Suspect"
            with Terms.Suspect _ -> !fail_flag, !timeout_flag in
          (* Branch 1 has many answers, branch 2 is individually unsolvable:
             JointAbd.run must not signal Failed. *)
          let f_unsolv, t_unsolv =
            run [mk 1 [1; 2; 3; 4] []; mk 2 [] []] in
          assert_bool "individually unsolvable branch leaves Failed clear"
            (not f_unsolv);
          assert_bool "individually unsolvable probe leaves Timeout clear"
            (not t_unsolv);
          (* Both branches individually solvable past fail_timeout signal Failed. *)
          let f_taut, _ =
            run [mk 1 [1] []; mk 2 [2] []] in
          assert_bool "both branches individually solvable past fail_timeout signal Failed"
            f_taut;
          fail_timeout := 0;
          let f_taut_only, _ =
            run [mk 1 [] []] in
          assert_bool "taut stop at fail_timeout=0 leaves Failed clear"
            (not f_taut_only);
          (* Timeout on a non-empty accumulator followed by a clean empty-accumulator
             stop after discard must clear the stale Timeout flag. *)
          fail_timeout := 10;
          let f_disc, t_disc =
            run [mk 1 [1] []; mk ~timeout_on_nonempty:true 2 [] []] in
          assert_bool "clean empty-acc stop after discard leaves Failed clear"
            (not f_disc);
          assert_bool "clean empty-acc stop after discard clears stale Timeout"
            (not t_disc);
          (* If the probe itself hits Out_of_budget, Failed is still signaled
             because the branch was not proven unsolvable. *)
          fail_timeout := 1;
          let f_to, t_to =
            run [mk 1 [1; 2; 3; 4] []; mk ~timeout_on_empty:true 2 [] []] in
          assert_bool "timed-out probe keeps Failed set" f_to;
          assert_bool "timed-out probe preserves outer Timeout state" t_to;
          (* An exception raised during the probe stays inconclusive:
             Failed stays set and refuse still raises Suspect. *)
          let f_exn, _ =
            run [mk 1 [1; 2; 3; 4] []; mk ~raise_on_probe:true 2 [] []] in
          assert_bool "exception inside default probe stays inconclusive and raises Suspect"
            f_exn);
        "non-split individually unsolvable numeric branch keeps num_fail clear" >:: (fun () ->
          let source =
            "datatype Hidden\n\
             datacons Wrap : ∀n. Integer n ⟶ Hidden\n\
             datatype Choice : int\n\
             datacons Many : ∀n, m1, m2, m3, m4 [0 ≤ m1 ∧ 0 ≤ m2 ∧ 0 ≤ m3 ∧ 0 ≤ m4 ∧ n ≤ m1 + m2 ∧ n ≤ m3 + m4]. Integer n ⟶ Choice n\n\
             external let use_pos : ∀i [0 ≤ i]. Integer i → Bool = \"fun _ -> true\"\n\
             external let need_le : ∀i, k [i ≤ k]. Integer i → Integer k → Bool = \"fun _ _ -> true\"\n\
             let f = fun c a b d e h ->\n\
               match c with\n\
               | Many x ->\n\
                 let _ = need_le x a in\n\
                 let _ = need_le x b in\n\
                 let _ = need_le x d in\n\
                 let _ = need_le x e in\n\
                 match h with Wrap w -> use_pos w\n" in
          let saved = Defs.save_solver_flags () in
          Fun.protect ~finally:(fun () -> Defs.restore_solver_flags saved) (fun () ->
              Strategy.without ["unsplit_retry"] (fun () ->
                  assert_rejects "non-split unbounded Wrap is plain Num_abduction"
                    Num_abduction source;
                  assert_bool "num_fail stays clear" (not !Defs.num_abd_fail_flag);
                  assert_bool "num_timeout stays clear" (not !Defs.num_abd_timeout_flag);
                  assert_bool "num_candidates stays clear" (not !Defs.num_abd_candidates_flag))));
        "term-abduction discard retries preserve Type_mismatch and clean flags" >:: (fun () ->
          let rec_timeout =
            "let rec f = fun x -> match x with True -> f 0 | False -> True" in
          let rec_fail =
            "datatype Box : type\n\
             datacons B : ∀a. a ⟶ Box a\n\
             let rec f = fun x -> match x with B True -> f (B 0) | B False -> True" in
          let rec_ok =
            "let rec f = fun x -> match x with True -> f False | False -> True\n\
             external let check : Bool → Bool = \"fun b -> assert b; b\"\n\
             let ok = check (f True)" in
          let saved = Defs.save_solver_flags () in
          Fun.protect ~finally:(fun () -> Defs.restore_solver_flags saved) (fun () ->
              assert_rejects "recursive call with 0 reports Type_mismatch, not term timeout"
                Type_mismatch rec_timeout;
              assert_bool "rec_timeout leaves term_timeout clear"
                (not !Defs.term_abd_timeout_flag);
              assert_bool "rec_timeout leaves term_fail clear"
                (not !Defs.term_abd_fail_flag);
              assert_rejects "boxed recursive call with 0 reports Type_mismatch, not term fail"
                Type_mismatch rec_fail;
              assert_bool "rec_fail leaves term_timeout clear"
                (not !Defs.term_abd_timeout_flag);
              assert_bool "rec_fail leaves term_fail clear"
                (not !Defs.term_abd_fail_flag);
              let _, annot = infer_source rec_ok in
              check_and_run annot));
        "SearchReplays call_inputs fallback restores original flags when producers fail" >:: (fun () ->
          let producers_only =
            "datatype Positive : int\n\
             datacons Pos : ∀n [0 ≤ n]. Integer n ⟶ Positive n\n\
             datatype Choice : int\n\
             datacons Low : ∀n [n ≤ 0]. Integer n ⟶ Choice n\n\
             datacons High : ∀n, m [0 ≤ m]. Integer n * Integer m ⟶ Choice n\n\
             datatype Tag : type\n\
             datacons TBool : Tag Bool\n\
             datacons TInt : Tag (Integer 0)\n\
             external let need_int : Tag (Integer 0) → Bool = \"fun _ -> true\"\n\
             let rec f = efunction\n\
               | Low _, y -> let _ = Pos y in TBool\n\
               | High (x, _), _ -> let _ = Pos (x + -1) in f (Low 0, 0)\n" in
          let with_caller =
            producers_only ^ "test (let p = f (Low 0, 0) in need_int p)\n" in
          let saved_flags = Defs.save_solver_flags () in
          with_nodeadcode true (fun () ->
             Fun.protect ~finally:(fun () -> Defs.restore_solver_flags saved_flags) @@ fun () ->
               assert_rejected "producers alone fail with numeric dead code" Num_deadcode
                 (fun () -> ignore (infer_source ~check:false producers_only));
               let prod_flags = Defs.save_solver_flags () in
               assert_bool "producers must actually set deadcode" prod_flags.Defs.deadcode;
               assert_bool "producers do not set term_timeout" (not prod_flags.Defs.term_timeout);
               let default_flags, reached =
                 TestFixtures.reached_during (fun () ->
                     assert_rejected "caller opening fails in term abduction" Type_abduction
                       (fun () -> ignore (infer_source ~check:false with_caller));
                     Defs.save_solver_flags ()) in
               assert_bool "call_inputs should be reached"
                 (List.memq Strategy.call_inputs reached);
               assert_bool "producers' deadcode must not leak past call_inputs fallback"
                 (not default_flags.Defs.deadcode);
               assert_bool "ordinary term failure keeps term_timeout clear"
                 (not default_flags.Defs.term_timeout)));
        "SearchReplays guardless_callers fallback restores original flags" >:: (fun () ->
          let source =
            "datatype Positive : int\n\
             datacons Pos : ∀n [0 ≤ n]. Integer n ⟶ Positive n\n\
             datatype Choice : int\n\
             datacons Low : ∀n [n ≤ 0]. Integer n ⟶ Choice n\n\
             datacons High : ∀n [0 ≤ n]. Integer n ⟶ Choice n\n\
             datatype Marker\n\
             datacons Mark : Marker\n\
             datatype Cargo\n\
             datacons Box : Cargo\n\
             datatype Tag : type * type * type * type\n\
             datacons First : ∀a. a ⟶ Tag (a, Marker, Marker, Marker)\n\
             datacons Second : ∀a. a ⟶ Tag (Marker, a, Marker, Marker)\n\
             datacons Third : ∀a. a ⟶ Tag (Marker, Marker, a, Marker)\n\
             datacons Fourth : ∀a. a ⟶ Tag (Marker, Marker, Marker, a)\n\
             datatype Nat\n\
             datacons Z : Nat\n\
             datacons S : Nat ⟶ Nat\n\
             external let same : ∀a. a → a → Bool = \"fun a b -> assert (a = b); true\"\n\
             datatype Seed\n\
             datacons Pick : ∀i[i≤0]. Integer i ⟶ Seed\n\
             external let observed : ∀i. Integer i → Integer i = \"fun n -> n\"\n\
             external let seed : Seed = \"Pick 0\"\n\
             let rec f t = efunction\n\
               | Z -> let z = (match t with First x -> x | Second x -> x | Third x -> x | Fourth x -> x) in (z,z)\n\
               | S n -> f t n\n\
             test (let rec relay n = function Z -> observed n | S d -> relay n d in match seed with\n\
               | Pick n when 1 <= relay n (S Z) ->\n\
                   let _ = (function\n\
                     | Low x -> let _ = Pos (0 - x) in 0\n\
                     | High x -> let _ = Pos (x + -1) in 0) in\n\
                   let (x,y) = f (Third Box) (S Z) in same x Box\n\
               | _ -> True)\n" in
          let saved_timeout = !GuardBudget.abd_timeout_count
          and saved_term_timeout = !SearchConfig.term_abd_timeout
          and saved_flags = Defs.save_solver_flags () in
          with_nodeadcode true (fun () ->
             Fun.protect
               ~finally:(fun () ->
                   GuardBudget.abd_timeout_count := saved_timeout;
                   SearchConfig.term_abd_timeout := saved_term_timeout;
                   Defs.restore_solver_flags saved_flags) @@ fun () ->
               (* The four constructors are enough to make the original call
                  fail on types before the guardless retry runs out of budget. *)
               GuardBudget.abd_timeout_count := 100;
               SearchConfig.term_abd_timeout := 150;
               let (flags, reached), trace =
                 Trace.capture (fun () ->
                     Strategy.without ["branch_packages"; "value_patterns"] (fun () ->
                         assert_rejected "original failure reports Type_mismatch"
                           Type_mismatch
                           (fun () -> ignore (infer_source ~check:false source));
                         Defs.save_solver_flags (), Strategy.reached ())) in
               assert_bool "guardless_callers should be reached"
                 (List.memq Strategy.guardless_callers reached);
               assert_bool "guardless_callers retry should actually run"
                 (List.exists (starts_with "TRACE solve retry=guardless_callers") trace);
               assert_bool "guardless_callers retry must actually hit numeric budget/deadcode"
                 (List.exists (starts_with "TRACE num_retry kind=const-retry-global") trace);
               assert_bool "guardless_callers retry's num_timeout must not leak"
                 (not flags.Defs.num_timeout);
               assert_bool "guardless_callers retry's deadcode must not leak"
                 (not flags.Defs.deadcode)));
        "SearchReplays export_precondition fallback restores flags when replay hits dead code" >:: (fun () ->
          let source =
            need_min ^
            "let rec f : ∀n[min(n, 2) ≤ 1 ∧ _]. Integer n → Bool = fun s ->\n\
               let _ = if s <= -1 then f (s + 1) else if s <= 1 then True else False in need s\n\
             let at_boundary = f -1\n" in
          let saved_flags = Defs.save_solver_flags () in
          with_nodeadcode true (fun () ->
             Fun.protect ~finally:(fun () -> Defs.restore_solver_flags saved_flags) @@ fun () ->
               let (flags, reached), trace =
                 Trace.capture (fun () ->
                     TestFixtures.reached_during (fun () ->
                         assert_rejected "failed export replay preserves Hidden_extremum"
                           Hidden_extremum
                           (fun () -> ignore (infer_source ~check:false source));
                         Defs.save_solver_flags ())) in
               assert_bool "export_precondition should be reached"
                 (List.memq Strategy.export_precondition reached);
               assert_bool "export_precondition replay should actually run"
                 (List.exists (starts_with "TRACE solve retry=export_precondition") trace);
               assert_bool "deadcode from failed export replay must not leak"
                 (not flags.Defs.deadcode);
               assert_bool "iteration timeout must stay clear"
                 (not flags.Defs.iter_timeout)));
        "cross-sort pass transition clears recovered numeric flags before term-abduction failure" >:: (fun () ->
          let source =
            "datatype Tag : type\n\
             datacons TBool : Tag Bool\n\
             datacons TInt : Tag (Integer 0)\n\
             datatype Phantom : int\n\
             external let mk : ∀k. Integer 0 → Phantom k = \"fun _ -> Obj.magic 0\"\n\
             external let need_le : ∀n, k [n ≤ k]. Integer n → Phantom k → Bool = \"fun _ _ -> true\"\n\
             datatype Chain : int\n\
             datacons Heavy : ∀n, m1, m2, m3, m4, m5, m6, m7, m8 [n ≤ m1 ∧ n ≤ m2 ∧ n ≤ m3 ∧ n ≤ m4 ∧ n ≤ m5 ∧ n ≤ m6 ∧ n ≤ m7 ∧ n ≤ m8]. Integer n ⟶ Chain n\n\
             datacons Light : ∀n, k1, k2, k3, k4, k5, k6, k7, k8, k9 [0 ≤ k1 ∧ 0 ≤ k2 ∧ 0 ≤ k3 ∧ 0 ≤ k4 ∧ 0 ≤ k5 ∧ 0 ≤ k6 ∧ 0 ≤ k7 ∧ 0 ≤ k8 ∧ 0 ≤ k9]. Integer n ⟶ Chain n\n\
             external let ch0 : Chain 0 = \"Light 0\"\n\
             let rec f = fun ch -> efunction\n\
               | x when x <= 0 ->\n\
                 let t = mk 0 in\n\
                 let _ = match ch with\n\
                   | Heavy b -> need_le b t\n\
                   | Light b -> need_le b t in\n\
                 TBool\n\
               | x -> let _ = f ch (x - 1) in TInt\n\
             test (let p = f ch0 1 in match p with True -> True | False -> False)\n" in
          let saved_cands = !SearchConfig.num_abd_candidates_count
          and saved_flags = Defs.save_solver_flags () in
          Fun.protect
            ~finally:(fun () ->
                SearchConfig.num_abd_candidates_count := saved_cands;
                Defs.restore_solver_flags saved_flags)
            (fun () ->
               SearchConfig.num_abd_candidates_count := 14;
               let flags, trace =
                 Trace.capture (fun () ->
                     assert_rejected "pass 4 fails in term abduction" Type_abduction
                       (fun () -> ignore (infer_source ~check:false source));
                     Defs.save_solver_flags ()) in
               assert_bool "earlier numeric pass must actually hit and recover from candidate limit"
                 (List.exists (starts_with "TRACE num_limit check=abd_simple.candidates") trace &&
                  List.exists (starts_with "TRACE num_abd pass=3 ") trace);
               assert_bool "pass 4 must be reached"
                 (List.exists (starts_with "TRACE pass 4 ") trace);
               assert_bool "stale num_candidates from recovered pass 3 must not leak onto pass 4 term error"
                 (not flags.Defs.num_candidates);
               assert_bool "pass 4 ordinary term failure keeps term_timeout clear"
                 (not flags.Defs.term_timeout)));
      ];
      "#315: budget hints stay clear on ordinary refusals and stay set on real exhaustion" >::: [
        "CLI refusals on subopti_bad and tuple-wrapped refutable let print no budget hint, while real exhaustion still does" >:: (fun () ->
          let assert_no_budget_flags label (flags : Defs.solver_flags) =
            assert_bool (label ^ ": term_timeout clear") (not flags.term_timeout);
            assert_bool (label ^ ": term_fail clear") (not flags.term_fail);
            assert_bool (label ^ ": num_timeout clear") (not flags.num_timeout);
            assert_bool (label ^ ": num_candidates clear") (not flags.num_candidates);
            assert_bool (label ^ ": num_fail clear") (not flags.num_fail);
            assert_bool (label ^ ": order_timeout clear") (not flags.order_timeout);
            assert_bool (label ^ ": order_fail clear") (not flags.order_fail);
            assert_bool (label ^ ": iter_timeout clear") (not flags.iter_timeout) in
          let refutable_tuple_header =
            "datatype T : int\n\
             datacons A : ∀k[k = 0]. Integer k ⟶ T k\n\
             datacons B : ∀k[k = 1]. Integer k ⟶ T k\n" in
          let refutable_tuple_bad =
            refutable_tuple_header ^
            "let f : T 1 → Bool → Bool = fun x b -> let (A n, y) = (x, b) in y\n" in
          let refutable_tuple_ok =
            refutable_tuple_header ^
            "let f : T 0 → Bool → Bool = fun x b -> let (A n, y) = (x, b) in y\n\
             external let check : Bool → Bool = \"fun b -> assert b; b\"\n\
             let ok = check (f (A 0) True)\n" in
          let subopti_header =
            "datatype Branch : int\n\
             datacons A0 : ∀i. Branch i\n\
             datacons B : ∀i [1 ≤ i]. Branch i\n\
             datacons A : ∀i, m1, m2, m3 [0 ≤ m1 ∧ 0 ≤ m2 ∧ 0 ≤ m3]. Integer m1 * Integer m2 * Integer m3 ⟶ Branch i\n\
             external let tie : ∀i. Branch i → Integer i → Branch i = \"fun b _ -> b\"\n\
             external let need_ik : ∀i, k [min(i, k) ≤ 0 ∧ 0 ≤ k]. Integer i → Integer k → Bool = \"fun _ _ -> true\"\n\
             external let need_k0 : ∀k [k = 0]. Integer k → Bool = \"fun _ -> true\"\n" in
          let subopti_bad =
            subopti_header ^
            "external let need_sub : ∀i, k [min(1 + -k, i) ≤ 0]. Integer i → Integer k → Bool = \"fun _ _ -> true\"\n\
             let f = fun br i k ->\n\
               match tie br i with\n\
               | A0 -> need_ik i k\n\
               | B -> need_k0 k\n\
               | A (_, _, _) -> need_sub i k\n" in
          let subopti_ok =
            subopti_header ^
            "external let need_sub : ∀i, k [min(-k, i) ≤ 0]. Integer i → Integer k → Bool = \"fun _ _ -> true\"\n\
             let f = fun br i k ->\n\
               match tie br i with\n\
               | A0 -> need_ik i k\n\
               | B -> need_k0 k\n\
               | A (_, _, _) -> need_sub i k\n" in
          let cands_exhaust_prog =
            "datatype Tag : int\n\
             datacons Z : Tag 0\n\
             datacons O : Tag 1\n\
             external let need_ge0 : ∀n [0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n\
             external let need_le_neg1 : ∀n [n ≤ -1]. Integer n → Bool = \"fun _ -> true\"\n\
             let f = fun t n -> match t with Z -> need_ge0 n | O -> need_le_neg1 n\n" in
          let saved_flags = Defs.save_solver_flags () in
          with_nodeadcode true (fun () ->
              Fun.protect ~finally:(fun () -> Defs.restore_solver_flags saved_flags) @@ fun () ->
              (* 1. Tuple-wrapped refutable let: rejects as Unreachable_arm with no budget hint. *)
              assert_rejects "tuple-wrapped refutable let rejects as Unreachable_arm"
                Unreachable_arm refutable_tuple_bad;
              let rt_flags = Defs.save_solver_flags () in
              assert_bool "refutable tuple sets deadcode_flag" rt_flags.Defs.deadcode;
              assert_no_budget_flags "refutable tuple" rt_flags;
              let rt_status, rt_out =
                run_invargent_cli_on_source ["-no_ml"] refutable_tuple_bad in
              assert_equal (Unix.WEXITED 2) rt_status;
              assert_bool ("expected Unreachable match arm in:\n" ^ rt_out)
                (contains rt_out "Unreachable match arm");
              assert_bool ("expected -allow_dead_code hint in:\n" ^ rt_out)
                (contains rt_out "To allow unreachable branches, try -allow_dead_code.");
              assert_bool ("unexpected budget hint in:\n" ^ rt_out)
                (not (contains rt_out "Perhaps increase"));
              let _, rt_ok_annot = infer_source refutable_tuple_ok in
              check_and_run rt_ok_annot;
              (* 2. subopti_bad: rejects as Num_deadcode with no budget hint. *)
              assert_rejects "subopti_bad rejects as Num_deadcode"
                Num_deadcode subopti_bad;
              assert_no_budget_flags "subopti_bad" (Defs.save_solver_flags ());
              let sb_status, sb_out =
                run_invargent_cli_on_source ["-no_ml"] subopti_bad in
              assert_equal (Unix.WEXITED 2) sb_status;
              assert_bool ("expected numerical abduction failure in:\n" ^ sb_out)
                (contains sb_out "No answer in num: numerical abduction failed");
              assert_bool ("expected -allow_dead_code hint in:\n" ^ sb_out)
                (contains sb_out "To allow unreachable branches, try -allow_dead_code.");
              assert_bool ("unexpected budget hint in:\n" ^ sb_out)
                (not (contains sb_out "Perhaps increase"));
              (* 3. Real budget exhaustion still prints the matching budget hint. *)
              let t_status, t_out =
                run_invargent_cli_on_source ["-term_abduction_timeout"; "1"; "-no_ml"]
                  refutable_tuple_ok in
              assert_equal (Unix.WEXITED 2) t_status;
              assert_bool ("expected -term_abduction_timeout hint in:\n" ^ t_out)
                (contains t_out "Perhaps increase the -term_abduction_timeout parameter.");
              let n_status, n_out =
                run_invargent_cli_on_source ["-num_abduction_timeout"; "1"; "-no_ml"]
                  subopti_ok in
              assert_equal (Unix.WEXITED 2) n_status;
              assert_bool ("expected -num_abduction_timeout hint in:\n" ^ n_out)
                (contains n_out "Perhaps increase the -num_abduction_timeout parameter.");
              let c_status, c_out =
                run_invargent_cli_on_source ["-num_abduction_candidates"; "1"; "-no_ml"]
                  cands_exhaust_prog in
              assert_equal (Unix.WEXITED 2) c_status;
              assert_bool ("expected -num_abduction_candidates hint in:\n" ^ c_out)
                (contains c_out "Perhaps increase the -num_abduction_candidates parameter.")));
      ];
      "a pattern does not excuse an ill-typed arm of real code" >:: (fun () ->
        assert_rejects "the arm returns a number" Type_abduction
          (pick_seed ^ "let f = function Pick n when 1 <= n -> 0 | Pick n -> True"));
      "an ill-typed guarded arm is a type error" >:: (fun () ->
        assert_rejects "the arm returns a number" Type_mismatch
          "let f = fun x -> match x with m when 1 <= m -> 0 | _ -> True");
      "an unrelated let and declaration do not excuse an ill-typed arm" >:: (fun () ->
        assert_rejects "the arm returns a number" Type_mismatch
          ("external let seal : ∀i. Integer i → ∃j[j≤i]. Integer j = \"fun n -> n\"\n" ^
           "let f = fun x -> let y = x in (match y with m when 1 <= m -> 0 | _ -> True)"));
      "#6: a call requirement does not exclude an ill-typed arm" >:: (fun () ->
        assert_rejects "the arm returns a number" Type_mismatch
          ("external let need : ∀i,k[min(k, i) ≤ 0 ∧ 1 ≤ k]. Integer i → Integer i = \"fun i -> i\"\n" ^
           "let f = fun s -> let y = need s in (match y with m when 1 <= m -> 0 | _ -> True)\n" ^
           "let bad = f 1"));
      "#6: a witnessed call requirement serves an assertion" >:: (fun () ->
        assert_scheme "∀n[n ≤ 0]. Integer n → Bool" "f"
          ("external let need : ∀i[i ≤ 0]. Integer i → Integer i = \"fun i -> i\"\n" ^
           "let f = fun s -> let y = need s in (match y with m when 1 <= m -> assert false | _ -> True)"));
      "#108: mixed impossible and live guards keep the live bound" >:: (fun () ->
        let body =
          need_min ^
          "let f = fun s x -> let y = need s in\n" ^
          "  (match s with a when 1 <= a -> assert false\n" ^
          "   | _ -> (match x with m when 1 <= m -> assert false | _ -> y))\n" in
        let _, annot = infer_source (body ^ "let ok = f 0 0") in
        InvarGenT.check_annotated annot;
        let ml = Filename.temp_file "invargent_mixed_guards_" ".ml" in
        Fun.protect ~finally:(fun () -> if Sys.file_exists ml then Sys.remove ml) (fun () ->
            let ch = open_out ml in
            Fun.protect ~finally:(fun () -> close_out_noerr ch) (fun () ->
                let ppf = Format.formatter_of_out_channel ch in
                OCaml.pr_ml ~funtys:false ~lettys:false ppf annot;
                Format.pp_print_flush ppf ());
            assert_equal ~printer:string_of_int 0
              (Sys.command ("ocaml -noinit " ^ Filename.quote ml)));
        assert_rejects "x = 1 reaches the live guard" Num_abduction
          (body ^ "let bad = f 0 1");
        assert_rejects "s = 1 violates need" Num_abduction
          (body ^ "let bad = f 1 0"));
      "#108: an impossible interval guard alongside a live guard admits both states" >:: (fun () ->
        let body =
          "datatype State : int\ndatacons A : State 0\ndatacons B : State 1\n" ^
          "datatype Nat\ndatacons Z : Nat\ndatacons S : Nat ⟶ Nat\n" ^
          "external let accept : ∀i[i≤5]. Integer i → Bool = \"fun n -> assert (n <= 5); true\"\n" ^
          "let base : ∀i. State i → Integer (4 i + 1) = function A -> 1 | B -> 5\n" ^
          "let rec run : ∀i,k,n[0≤i ∧ i≤1 ∧ min(i,1 + -i)≤0 ∧ k≤4 i+1 ∧ 4 i+1≤k+2 ∧ _].\n" ^
          "  State i → Integer n → Nat → ∃j[k≤j ∧ j≤k+2]. Integer j = fun s x -> efunction\n" ^
          "  | Z -> (match x with u when 1 <= u -> assert false | _ -> base s)\n" ^
          "  | S d -> let prior = run s x d in\n" ^
          "           (match prior with r when 2 <= r && r <= 4 -> assert false | _ -> base s)\n" ^
          "test (let a = (let p = run A 0 (S Z) in accept p) in " ^
          "let p = run B 0 (S (S Z)) in accept p)\n" in
        let _, annot = infer_source body in
        InvarGenT.check_annotated annot;
        let ml = Filename.temp_file "invargent_mixed_interval_" ".ml" in
        Fun.protect ~finally:(fun () -> if Sys.file_exists ml then Sys.remove ml) (fun () ->
            let ch = open_out ml in
            Fun.protect ~finally:(fun () -> close_out_noerr ch) (fun () ->
                let ppf = Format.formatter_of_out_channel ch in
                OCaml.pr_ml ~funtys:false ~lettys:false ppf annot;
                Format.pp_print_flush ppf ());
            assert_equal ~printer:string_of_int 0
              (Sys.command ("ocaml -noinit " ^ Filename.quote ml)));
        assert_rejects "x = 1 reaches the live guard" Num_abduction
          (body ^ "let bad = let p = run A 1 (S Z) in accept p"));
      "#6: the widened band of state_dependent_interval is reachable" >:: (fun () ->
        assert_rejects "state B returns five" Unavailable_key
          (replace_all (input_file (example_path "state_dependent_interval" ^ ".gadt"))
             ~sub:"2 <= r && r <= 4" ~by:"2 <= r && r <= 5"));
      "#69: the low widened band of state_dependent_interval is reachable" >:: (fun () ->
        assert_rejects "state A returns one" Unavailable_key
          (replace_all (input_file (example_path "state_dependent_interval" ^ ".gadt"))
             ~sub:"2 <= r && r <= 4" ~by:"1 <= r && r <= 4"));
      "#6: the widened band of four_state_interval is reachable" >:: (fun () ->
        assert_rejects "state D returns thirteen" Unavailable_key
          (replace_all (input_file (example_path "four_state_interval" ^ ".gadt"))
             ~sub:"r <= 12" ~by:"r <= 13"));
      "#69: the low widened band of four_state_interval is reachable" >:: (fun () ->
        assert_rejects "state C returns nine" Unavailable_key
          (replace_all (input_file (example_path "four_state_interval" ^ ".gadt"))
             ~sub:"10 <= r" ~by:"9 <= r"));
      "#69: a second assertion at state A is rejected" >:: (fun () ->
        assert_rejects "the guarded search rejects the reachable assertion at state A"
          Reachable_assert
          (replace_all (input_file (example_path "state_dependent_interval" ^ ".gadt"))
             ~sub:"| Z -> base s"
             ~by:"| Z -> (match s with A -> assert false | B -> base s)"));
      "#69: a recursive test reaches a sibling assertion" >:: (fun () ->
        assert_rejects "Other 6 reaches the guarded arm" Reachable_assert
          ("datatype Box : int\ndatacons BWrap : ∀m[m ≤ 5]. Integer m ⟶ Box m\n" ^
           "datacons Other : ∀m. Integer m ⟶ Box m\n" ^ phantom_max5 ^
           "let rec f = function BWrap x -> use x (mk 0) | Other x when 6 <= x -> assert false | Other _ -> False\n" ^
           "test (f (Other 6))"));
      "a reachable package result must pass the final exclusion check" >:: (fun () ->
        let source = "datatype Nat\ndatacons Z : Nat\ndatacons S : Nat ⟶ Nat\n" ^
          "external let expects_nat : Nat → Bool = \"fun _ -> true\"\n" ^
          "let bad = let rec relay n = efunction Z -> n | S d -> relay n d in " ^
          "let r = relay 1 (S Z) in (match r with k when 1 <= k -> expects_nat k | _ -> True)" in
        assert_rejects "the guarded value is a number" Type_mismatch source);
      test_case
        ~description:"a constructor index witnesses a guarded call"
        "guarded_payload";
      test_case
        ~description:"a call reached after opening an earlier return"
        "ordered_calls";
      test_case
        ~description:"a partial application through two local aliases"
        "function_alias";
      test_case
        ~description:"recover the marked input through a callback"
        "callback_input";
      test_case
        ~description:"a callback can receive a function with a written existential return"
        "written_callback";
      test_case
        ~description:"instantiate each required call separately"
        "marked_calls";
      test_case
        ~description:"empty existential binders and OCaml type names"
        "packed_payload";
      test_case
        ~description:"an affine tag survives a reflected recursive input"
        "affine_tag";
      test_case
        ~description:"written caller cap at crossing rates"
        "crossing_caps_annotated";
      test_case
        ~description:"a supplier cap depending on twice the rate"
        "double_rate_supplier";
      test_case
        ~description:"moving floor and cap"
        "moving_floor";
      test_case
        ~description:"cap across two result constructors"
        "split_shifted_climb";
      test_case
        ~description:"shifted cap with a symbolic argument"
        "shifted_capped_climb";
      test_case "max_capped_climb";
      test_case ~around:skip_debug_fixture "binary_plus";
      test_case
        ~todo_reason:"#207: no limit (cost only); unannotated passes via fixed_for_retry (see bench/results/results.csv) and is skipped for CI time; binary_plus_harder_annotated checks with the written type"
        ~around:skip_debug_fixture
        "binary_plus_harder";
      test_case ~around:skip_debug_fixture
        ~after:(compare_additional_target
                  ~transform:(fun s ->
                    (* [NumDefs.add] prepends [+ i] to [n + k], so preserving
                       the written type prints [i + n + k] where the unannotated
                       target prints [n + k + i]. *)
                    replace_all s ~sub:"Binary (i + n + k)" ~by:"Binary (n + k + i)")
                  "binary_plus_harder")
        "binary_plus_harder_annotated";
      test_case ~around:skip_debug_fixture "flatten_pairs";
      test_case ~around:skip_debug_fixture "flatten_quadrs";
      test_case ~around:skip_debug_fixture ~ty_abd_timeout:3000 ~abd_rotations:4 "flatten_septs";
      test_case ~around:skip_debug_fixture "equational_reas";
      test_case ~around:skip_debug_fixture "filter";
      test_case ~around:skip_debug_fixture "filter_map";
      test_case ~around:skip_debug_fixture "binary_upper_bound";
      test_case ~around:skip_debug_fixture "ex_config_pc";
      test_case ~around:skip_debug_fixture "mutual_simple_recursion_eval";
      test_case ~around:skip_debug_fixture "binomial_heap_nonrec";
      test_case ~around:skip_debug_fixture "mutual_recursion_eval";
      run_example
        ~description:"#40: a toplevel pattern packs the types it hides"
        "toplevel_pattern_hidden";
      "#40: a packed hidden type is neither a number nor a function" >:: (fun () ->
        let code = input_file (example_path "toplevel_pattern_hidden" ^ ".gadt") in
        List.iter (fun use ->
            match infer_source (code ^ "\nlet bad = " ^ use) with
            | _ -> assert_failure ("accepted " ^ use)
            | exception Terms.Contradiction (_, msg, Some (t1, t2), _) ->
              let packed = function
                | Terms.TCons (Terms.Extype _, _) -> true | _ -> false in
              assert_equal ~printer:(fun x -> x) "Type mismatch" msg;
              assert_bool ("the mismatch is not with the packed type of y in " ^ use)
                (packed t1 || packed t2))
          ["y + 1"; "y 3"]);
      test_case
        ~description:"annotated export"
        ~around:skip_debug_fixture
        ~test_annot:true "simple_eval";
      test_case
        ~description:"annotated export"
        ~around:skip_debug_fixture
        ~test_annot:true "eval";
      test_case
        ~description:"annotated export"
        ~around:skip_debug_fixture
        ~test_annot:true "equational_reas";
      test_case
        ~description:"annotated export"
        ~around:skip_debug_fixture
        ~test_annot:true "mutual_recursion_eval_docs";
      test_case
        ~description:"annotated export"
        ~around:skip_debug_fixture
        ~test_annot:true "concat_strings";
      test_case ~around:skip_debug_fixture "list_head";
      test_case
        ~todo_reason:"beyond current negation handling for term constraints"
        ~around:skip_debug_fixture
        "pointwise_head";
      test_case ~around:skip_debug_fixture "pointwise_refine";
      test_case ~around:skip_debug_fixture "pointwise_rbtree_rotate";
      test_case ~around:skip_debug_fixture "pointwise_zip2_simpler1";
      test_case ~around:skip_debug_fixture "pointwise_zip2_simpler2";
      test_case ~around:skip_debug_fixture "pointwise_zip2_simpler3";
      test_case ~around:skip_debug_fixture "pointwise_zip2_simpler4";
      test_case ~around:skip_debug_fixture "pointwise_zip2";
      "pointwise-zip2-harder (pointwise_zip2_harder)" >:: (fun () ->
        (* [let rec z2 = zipS f z2 n in z2] binds a call that takes [z2]
           itself as an argument: no value under call by value (#261). It
           used to get [zip2 : ∀a, b. Zip2 (a, b) → a → b]. *)
        assert_rejects "a recursive call is not a value"
          (Source "right-hand side of let rec z2 is not a value")
          (input_file (example_path "pointwise_zip2_harder" ^ ".gadt")));
      test_case ~around:skip_debug_fixture "pointwise_avl_rotl";
      test_case ~around:skip_debug_fixture "pointwise_avl_ins";
      test_case ~around:skip_debug_fixture "pointwise_extract0";
      test_case ~around:skip_debug_fixture "pointwise_extract1";
      test_case ~around:skip_debug_fixture "pointwise_extract2";
      test_case ~around:skip_debug_fixture "pointwise_extract";
      test_case ~around:skip_debug_fixture "pointwise_run_state";
      test_case ~around:skip_debug_fixture "non_outsidein_rx";
      test_case ~around:skip_debug_fixture "non_pointwise_split";
      test_case ~around:skip_debug_fixture "non_pointwise_avl_small_rec";
      test_case ~around:skip_debug_fixture "non_pointwise_avl_small";
      (* "non_pointwise-vary" >::
        (fun () ->
           (* TODO: should not pass unless in a non-default setting *)
           test_case_fail "non_pointwise_vary" ()); *)
      test_case ~around:skip_debug_fixture "non_pointwise_avl";
      test_case ~around:skip_debug_fixture "avl_delmin_simpler";
      test_case ~around:skip_debug_fixture "non_pointwise_avl_delmin_modified";
      test_case ~around:skip_debug_fixture "non_pointwise_avl_delmin";
      test_case ~around:skip_debug_fixture "non_pointwise_avl_delmin2";
      test_case ~around:skip_debug_fixture "non_pointwise_fd_comp";
      test_case ~around:skip_debug_fixture "non_pointwise_fd_comp2";
      test_case
        ~todo_reason:"#207 (search): unannotated specializes c = b without expanding fd2; non_pointwise_fd_comp_harder_annotated checks with the written type"
        ~around:skip_debug_fixture
        "non_pointwise_fd_comp_harder";
      test_case ~around:skip_debug_fixture "non_pointwise_fd_comp_harder_annotated";
      test_case ~around:skip_debug_fixture ~prefer_guess:true "non_pointwise_zip1_simpler";
      test_case ~around:skip_debug_fixture ~prefer_guess:true "non_pointwise_zip1_simpler2";
      test_case ~around:skip_debug_fixture ~prefer_guess:true "non_pointwise_zip1_modified";
      test_case ~around:skip_debug_fixture "non_pointwise_zip1";
      test_case ~around:skip_debug_fixture ~prefer_guess:true "non_pointwise_leq";
      test_case ~around:skip_debug_fixture "non_pointwise_run_state";
      test_case ~around:skip_debug_fixture "non_pointwise_run_state2";
      test_case ~around:skip_debug_fixture "avl_tree";
      test_case ~around:skip_debug_fixture "avl_tree_merge3_annotated";
      test_case ~around:skip_debug_fixture "binomial_heap";
      "binomial_heap progress prints each insert conjunct once" >:: (fun () ->
        let file = example_path "binomial_heap" in
        let source = input_file (file ^ ".gadt") in
        let insert_declaration output =
          match String.split_on_char '\n' output
                |> List.drop_while (fun line -> not (starts_with "val insert :" line)) with
          | [] -> assert_failure "missing val insert"
          | header :: lines ->
            String.concat "\n" (header :: List.take_while (fun line ->
                not (starts_with "val " line)) lines) in
        let buf = Buffer.create 1024 in
        let ppf = Format.std_formatter in
        Format.pp_print_flush ppf ();
        let out = Format.pp_get_formatter_out_functions ppf () in
        let inform = !Infer.inform_toplevel in
        Fun.protect ~finally:(fun () ->
            Infer.inform_toplevel := inform;
            Format.pp_set_formatter_out_functions ppf out) (fun () ->
            Infer.inform_toplevel := true;
            let capture = Format.formatter_of_buffer buf in
            Format.pp_set_formatter_out_functions ppf
              (Format.pp_get_formatter_out_functions capture ());
            ignore (infer_source ~check:false source));
        assert_equal ~cmp:equal_signature_tokens ~printer:Fun.id
          (insert_declaration (input_file (file ^ ".gadti.target")))
          (insert_declaration (Buffer.contents buf)));
      (* [merge] has a written type here; every other type is inferred. *)
      test_case ~around:skip_debug_fixture "binomial_heap_merge";
      (* The same program with no written type: the cost witness of #29. *)
      test_case
        ~todo_reason:"#29: no answer for merge"
        ~around:skip_debug_fixture
        "binomial_heap_merge_unannotated";
      test_case ~around:skip_debug_fixture "liquid_dotprod_simpler";
      test_case ~around:skip_debug_fixture "liquid_dotprod";
      test_case ~around:skip_debug_fixture "liquid_bcopy_simpler";
      test_case ~around:skip_debug_fixture "liquid_bcopy";
      test_case ~around:skip_debug_fixture "liquid_bsearch_simpler";
      test_case ~around:skip_debug_fixture "liquid_bsearch_simpler_exact";
      test_case ~around:skip_debug_fixture "liquid_bsearch";
      test_case ~around:skip_debug_fixture "liquid_bsearch_exact";
      test_case ~around:skip_debug_fixture "liquid_bsearch_harder";
      test_case ~around:skip_debug_fixture "liquid_bsearch_harder_exact";
      test_case ~around:skip_debug_fixture "liquid_bsearch2_simpler";
      test_case ~around:skip_debug_fixture "liquid_bsearch2_simpler_exact";
      test_case ~around:skip_debug_fixture "liquid_bsearch2_simpler2";
      test_case ~around:skip_debug_fixture "liquid_bsearch2";
      test_case ~around:skip_debug_fixture "liquid_bsearch2_exact";
      test_case ~around:skip_debug_fixture "liquid_bsearch2_harder1";
      test_case ~around:skip_debug_fixture "liquid_bsearch2_harder1_exact";
      test_case ~around:skip_debug_fixture "liquid_bsearch2_harder2";
      test_case ~around:skip_debug_fixture "liquid_bsearch2_harder2_exact";
      test_case ~around:skip_debug_fixture ~test_annot:true "liquid_bsearch2_harder3";
      test_case ~around:skip_debug_fixture ~test_annot:true "liquid_bsearch2_harder3_exact";
      (* Preserving unchanged existential parameter tuples (#652) lets
         unannotated floor division converge and pass the checker without
         [efunction] on [bsearch], and lets [_exact] converge to its #147
         checker refutation. *)
      test_case ~around:skip_debug_fixture "liquid_bsearch2_harder4";
      test_case ~around:skip_debug_fixture "liquid_bsearch2_harder4_exact";
      test_case ~around:skip_debug_fixture "liquid_bsearch2_harder4_annotated";
      test_case ~around:skip_debug_fixture "liquid_bsearch2_harder4_annotated_inplace";
      "#652: outer caller sees preserved Extype parameter sharing from local helper" >:: (fun () ->
        assert_scheme ~check:true
          "∀n. Integer n → ∃k[k=min (n, n)].(Integer k, Integer (n + n + -k))"
          "test_wrap"
          {|
let test_wrap n =
  let rec mk a b = eif a <= b then (a, b) else (b, a) in
  let rec wrap k = mk k k in
  wrap n
|});
      test_case ~around:skip_debug_fixture "liquid_queen_simpler";
      test_case ~around:skip_debug_fixture "liquid_queen";
      test_case ~around:skip_debug_fixture "liquid_isort_simpler1";
      test_case ~around:skip_debug_fixture "liquid_isort_simpler2";
      "#261: liquid_isort-simpler2 once bound a call with let rec" >:: (fun () ->
        (* The fixture's original [let rec len = array_length arr in]. *)
        let source = input_file (example_path "liquid_isort_simpler2" ^ ".gadt") in
        let sub = "  let len = array_length arr in\n" in
        let by = "  let rec len = array_length arr in\n" in
        let n = String.length sub in
        let rec find at =
          if String.sub source at n = sub then at else find (at + 1) in
        let at = find 0 in
        let original =
          String.sub source 0 at ^ by ^
          String.sub source (at + n) (String.length source - at - n) in
        assert_rejects "a call is not a value"
          (Source "right-hand side of let rec len is not a value") original);
      test_case ~around:skip_debug_fixture "liquid_isort_simpler3";
      test_case ~around:skip_debug_fixture "liquid_isort_simpler";
      test_case ~around:skip_debug_fixture "liquid_isort";
      test_case ~around:skip_debug_fixture "liquid_isort_harder";
      test_case ~around:skip_debug_fixture "liquid_vecswap_simpler";
      test_case ~around:skip_debug_fixture "liquid_vecswap";
      test_case ~around:skip_debug_fixture "liquid_isort_full";
      test_case ~around:skip_debug_fixture "liquid_tower_showposts";
      test_case ~around:skip_debug_fixture "liquid_tower_simpler";
      test_case ~around:skip_debug_fixture "liquid_tower_asserted";
      test_case ~around:skip_debug_fixture "liquid_tower";
      test_case ~around:skip_debug_fixture ~prefer_bound_to_local:true "liquid_tower_harder";
      test_case ~around:skip_debug_fixture "liquid_matmult";
      test_case ~around:skip_debug_fixture "liquid_heapsort_heapify_simpler";
      test_case ~around:skip_debug_fixture "liquid_heapsort_heapify_simpler2";
      test_case ~around:skip_debug_fixture "liquid_heapsort_heapify_simpler3";
      test_case ~around:skip_debug_fixture "liquid_heapsort_heapify";
      test_case ~around:skip_debug_fixture "liquid_heapsort_heapsort_simpler";
      test_case ~around:skip_debug_fixture "liquid_heapsort_heapsort";
      test_case ~around:skip_debug_fixture "liquid_heapsort";
      test_case ~around:skip_debug_fixture "liquid_heapsort_exact";
      test_case ~around:skip_debug_fixture "liquid_simplex_step_2";
      test_case ~around:skip_debug_fixture "liquid_simplex_step_2a";
      (* Ideally, we would like to introduce a precondition that
         j <= j' + 1, but InvarGenT only guesses required invariants. *)
      test_case
        ~todo_reason:"#207 (search): unannotated drops enter_var postcondition to ∃n. Integer n; suggested .gadti.target precondition is too weak for the base return (checking it strengthens it), while liquid_simplex_step_3_annotated checks step 4's enter_var contract as written"
        ~around:skip_debug_fixture
        "liquid_simplex_step_3";
      test_case ~around:skip_debug_fixture "liquid_simplex_step_3_annotated";
      (* Type in target is slightly less general than most general type:
         ∀k, n[1 ≤ n ∧ 3 ≤ k]. Matrix (n, k) → Float *)
      test_case
        ~around:skip_debug_fixture
        ~prefer_bound_to_local:true ~only_off_by_1:true "liquid_simplex_step_3a";
      test_case
        ~todo_reason:"#207, #249 (search): unannotated times out in search (cycling in pass 8 retry / pass 9); with typed depart_var and init_ratio, liquid_simplex_step_4_annotated (hoisted) and liquid_simplex_step_4_annotated_inplace (local) check while the same hoisted unannotated program fails"
        ~around:skip_debug_fixture
        "liquid_simplex_step_4";
      "#339: liquid_simplex_step_4 stops at -iterations_timeout across pass 8 retry" >::
        (fun () ->
           let src = input_file (example_path "liquid_simplex_step_4" ^ ".gadt") in
           let saved_flags = Defs.save_solver_flags () in
           Fun.protect ~finally:(fun () -> Defs.restore_solver_flags saved_flags) (fun () ->
               (* Each item-level replay opens a new search session. Skip
                  those replays to pin the limit within one session. *)
               Strategy.without ["affine_retry"; "joint_retry"] (fun () ->
                   let check ~limit ~expect_retry ~expect_timeout_pass =
                     let flag, trace =
                       with_iterations limit (fun () ->
                           Trace.capture (fun () ->
                               assert_rejected
                                 (Printf.sprintf
                                    "liquid_simplex_step_4 stops at -iterations_timeout %d"
                                    limit)
                                 Not_converging
                                 (fun () -> ignore (infer_source ~check:false src));
                               !Defs.iter_timeout_flag)) in
                     let passes = List.filter (starts_with "TRACE pass ") trace in
                     assert_bool "iteration timeout flag must be set" flag;
                     assert_equal ~msg:"retry presence" ~printer:string_of_bool
                       expect_retry
                       (List.exists (starts_with "TRACE pass 8 retry ") passes);
                     assert_bool
                       (Printf.sprintf "expected TRACE solve timeout pass=%d, got:\n%s"
                          expect_timeout_pass (String.concat "\n" trace))
                       (List.exists
                          (starts_with
                             (Printf.sprintf "TRACE solve timeout pass=%d "
                                expect_timeout_pass))
                          trace);
                     assert_bool
                       (Printf.sprintf "expected at most %d passes, got %d"
                          (limit + 1) (List.length passes))
                       (List.length passes <= limit + 1) in
                   check ~limit:9 ~expect_retry:false ~expect_timeout_pass:9;
                   check ~limit:10 ~expect_retry:true ~expect_timeout_pass:8)));
      test_case ~around:skip_debug_fixture "liquid_simplex_step_4_annotated";
      test_case ~around:skip_debug_fixture "liquid_simplex_step_4_annotated_inplace";
      test_case ~around:skip_debug_fixture "liquid_simplex_step_4a";
      test_case ~around:skip_debug_fixture "liquid_simplex_step_5a";
      test_case ~around:skip_debug_fixture "liquid_simplex_step_6a_1";
      test_case ~around:skip_debug_fixture "liquid_simplex_step_6_2";
      test_case ~around:skip_debug_fixture ~prefer_bound_to_local:true "liquid_simplex_step_6a_2";
      test_case ~around:skip_debug_fixture "liquid_simplex_step_6_3";
      test_case ~around:skip_debug_fixture "liquid_simplex_step_6a_3";
      test_case ~around:skip_debug_fixture "liquid_simplex_step_6a";
      test_case ~around:skip_debug_fixture "liquid_simplex_step_7a";
      test_case ~around:skip_debug_fixture ~test_annot:true "liquid_simplex";
      test_case
        ~around:(skip_long_fixture "long test: 53s")
        "liquid_simplex_harder";
      test_case ~around:skip_debug_fixture "liquid_gauss_rowSwap";
      test_case ~around:skip_debug_fixture "liquid_gauss_rowElim";
      (* The unuseful type inferred is correct, but we want better. *)
      test_case
        ~todo_reason:"#207 (search): unannotated drops rowMax postcondition to ∃n. Integer n even with efunction alone; liquid_gauss_rowMax_annotated adds efunction and the written type and checks"
        ~around:skip_debug_fixture
        "liquid_gauss_rowMax";
      test_case ~around:skip_debug_fixture "liquid_gauss_rowMax_annotated";
      test_case ~around:skip_debug_fixture "liquid_gauss_rowMax_2";
      test_case ~around:skip_debug_fixture "liquid_gauss_simpler";
      test_case ~around:skip_debug_fixture "liquid_gauss_simpler_asserted";
      test_case ~around:skip_debug_fixture "liquid_gauss";
      test_case ~around:skip_debug_fixture ~prefer_bound_to_local:true "liquid_gauss2";
      test_case ~around:skip_debug_fixture "liquid_gauss_asserted";
      test_case ~around:skip_debug_fixture "liquid_gauss_harder_asserted";
      test_case
        ~todo_reason:"#207 (search and grammar): typing gauss alone still fails to converge without a type for the local let rec rowMax; liquid_gauss_harder_annotated hoists and types rowMax, liquid_gauss_harder_annotated_inplace types it where it is defined, and both check"
        ~around:skip_debug_fixture
        "liquid_gauss_harder";
      test_case ~around:skip_debug_fixture "liquid_gauss_harder_annotated";
      test_case ~around:skip_debug_fixture "liquid_gauss_harder_annotated_inplace";
      test_case ~around:skip_debug_fixture "liquid_fft_ffor";
      test_case
        ~around:(skip_long_fixture "long test: 62s")
        ~same_with_assertions:true "liquid_fft_simpler";
      test_case
        ~around:(skip_long_fixture "long test: 62s")
        ~same_with_assertions:true "liquid_fft_simpler_existential_floor";
      test_case
        ~around:(skip_long_fixture "long test: 62s")
        ~same_with_assertions:true "liquid_fft_simpler_exact";
      test_case
        ~around:(skip_long_fixture "long test: 57s")
        "liquid_fft";
      test_case
        ~around:(skip_long_fixture "long test: 57s")
        "liquid_fft_existential_floor";
      test_case
        ~around:(skip_long_fixture "long test: 57s")
        "liquid_fft_exact";
      "#381: the refuted exact FFT call needs one search" >:: (fun () ->
        let ((), lines), reached =
          TestFixtures.reached_during (fun () ->
              Trace.capture (fun () ->
                  assert_fixture_refuted "liquid_fft_exact"
                    "does not follow (type), in the definition of fft")) in
        assert_equal ~printer:string_of_int 1
          (List.length (List.filter (starts_with "TRACE solve converged ") lines));
        assert_bool "the failed divisibility check reached affine_retry"
          (not (List.memq Strategy.affine_retry reached)));
      test_case ~around:skip_debug_fixture "liquid_fft_tests";
      test_case ~around:skip_debug_fixture "liquid_fft_tests_existential_floor";
      test_case ~around:skip_debug_fixture "liquid_fft_tests_exact";
      test_case
        ~around:(skip_long_fixture "long test: 66s")
        "liquid_fft_full";
      test_case
        ~around:(skip_long_fixture "long test: 66s")
        "liquid_fft_full_existential_floor";
      test_case
        ~around:(skip_long_fixture "long test: 66s")
        "liquid_fft_full_exact";
      test_case
        ~around:(skip_long_fixture "long test: 69s")
        ~same_with_assertions:true "liquid_fft_full_asserted";
      test_case
        ~around:(skip_long_fixture "long test: 69s")
        ~same_with_assertions:true "liquid_fft_full_asserted_existential_floor";
      test_case
        ~around:(skip_long_fixture "long test: 69s")
        ~same_with_assertions:true "liquid_fft_full_asserted_exact";
      test_case ~around:skip_debug_fixture ~test_annot:true ~drop_assert_false:false "issue2";
      test_case ~around:skip_debug_fixture ~test_annot:true "compact_array";
      test_case ~around:skip_debug_fixture "eval_alt_syntax";
      test_case ~around:skip_debug_fixture "matrix_flatten";
      run_example
        ~around:skip_non_63_bit_fixture
        "transitive_cl_bounds";
      "#325: transitive_cl min_int sign negative control" >::
        (fun () ->
           let ms = string_of_int max_int in
           let mins = string_of_int min_int in
           assert_rejects "min_sum does not imply flipped bound i <= k" Num_abduction
             (Printf.sprintf {|
datatype Triple : int * int * int
datacons Mk3 : ∀i, j, k. (Integer i, Integer j, Integer k) ⟶ Triple (i, j, k)
datatype MinSum
datacons MPos : ∀i, j, k[i ≤ j + %s ∧ j ≤ k + 1 ∧ 0 ≤ i].
  (Integer i, Integer j, Integer k) ⟶ MinSum
datacons MNeg : ∀i, j, k[i ≤ j + %s ∧ j ≤ k + 1 ∧ i ≤ 0].
  (Integer i, Integer j, Integer k) ⟶ MinSum
external let check_wrong : ∀i, j, k[i ≤ k]. Triple (i, j, k) → Bool = "fun _ -> true"
let min_sum = efunction
  | MPos (x, y, z) -> Mk3 (x, y, z)
  | MNeg (x, y, z) -> Mk3 (x, y, z)
let _ = let t = min_sum (MPos (0, 0, 0)) in check_wrong t
|} ms ms);
           assert_rejects "min_direct does not imply flipped bound i <= j" Num_abduction
             (Printf.sprintf {|
datatype Pair : int * int
datacons Mk2 : ∀i, j. (Integer i, Integer j) ⟶ Pair (i, j)
datatype MinDirect
datacons DPos : ∀i, j[i + %s ≤ j ∧ 0 ≤ i].
  (Integer i, Integer j) ⟶ MinDirect
datacons DNeg : ∀i, j[i + %s ≤ j ∧ i ≤ 0].
  (Integer i, Integer j) ⟶ MinDirect
external let check_wrong : ∀i, j[i ≤ j]. Pair (i, j) → Bool = "fun _ -> true"
let min_direct = efunction
  | DPos (x, y) -> Mk2 (x, y)
  | DNeg (x, y) -> Mk2 (x, y)
let _ = let p = min_direct (DPos (0, 0)) in check_wrong p
|} mins mins));
      run_example ~around:skip_debug_fixture "transitive_cl_tighter";
      run_example
        ~around:skip_non_63_bit_fixture
        "separate_subst_min_int";
      run_example
        ~around:skip_non_63_bit_fixture
        "disjelim_min_int_rhs";
      "#326: max_int loose path does not hide tighter i <= max(n, m)" >::
        (fun () ->
           let ms = string_of_int max_int in
           let _, annot = infer_source (Printf.sprintf {|
datatype Five : int * int * int * int * int
datacons Mk5 : ∀i, j, k, n, m.
  (Integer i, Integer j, Integer k, Integer n, Integer m) ⟶ Five (i, j, k, n, m)
datatype LooseJ
datacons LJ1 : ∀i, j, k, n, m[i ≤ j + %s ∧ j ≤ n + %s ∧ i ≤ k ∧ k ≤ n].
  (Integer i, Integer j, Integer k, Integer n, Integer m) ⟶ LooseJ
datacons LJ2 : ∀i, j, k, n, m[i ≤ m].
  (Integer i, Integer j, Integer k, Integer n, Integer m) ⟶ LooseJ
datatype LooseK
datacons LK1 : ∀i, j, k, n, m[i ≤ k + %s ∧ k ≤ n + %s ∧ i ≤ j ∧ j ≤ n].
  (Integer i, Integer j, Integer k, Integer n, Integer m) ⟶ LooseK
datacons LK2 : ∀i, j, k, n, m[i ≤ m].
  (Integer i, Integer j, Integer k, Integer n, Integer m) ⟶ LooseK
external let check_max : ∀i, j, k, n, m[i ≤ max(n, m)].
  Five (i, j, k, n, m) → Bool = "fun _ -> true"
let loose_j = efunction
  | LJ1 (a, b, c, d, e) -> Mk5 (a, b, c, d, e)
  | LJ2 (a, b, c, d, e) -> Mk5 (a, b, c, d, e)
let loose_k = efunction
  | LK1 (a, b, c, d, e) -> Mk5 (a, b, c, d, e)
  | LK2 (a, b, c, d, e) -> Mk5 (a, b, c, d, e)
let _ = let t = loose_j (LJ1 (0, 0, 0, 0, 0)) in check_max t
let _ = let t = loose_j (LJ2 (0, 0, 0, 0, 0)) in check_max t
let _ = let t = loose_k (LK1 (0, 0, 0, 0, 0)) in check_max t
let _ = let t = loose_k (LK2 (0, 0, 0, 0, 0)) in check_max t
|} ms ms ms ms) in
           check_and_run annot);
      "#149: recursive publication preserves nonlinear constraint against violating caller" >::
        (fun () ->
           let prefix =
"datatype Vec : type * int
datacons VNil : ∀a. Vec (a, 0)
datacons VCons : ∀n, a[0 ≤ n]. a * Vec (a, n) ⟶ Vec (a, n + 1)
datatype Mat : type * int * int
datacons MNil : ∀m, a[0 ≤ m]. Mat (a, 0, m)
datacons MCons : ∀n, m, a[0 ≤ n ∧ 0 ≤ m]. Vec (a, m) * Mat (a, n, m) ⟶ Mat (a, n + 1, m)
let rec append =
  function VNil -> (fun ys -> ys)
    | VCons (x, xs) -> (fun ys -> VCons (x, append xs ys))
let rec flatten : ∀n, m, a. Mat (a, n, m) → Vec (a, n * m) =
  function MNil -> VNil
    | MCons (row, rest) -> append row (flatten rest)
let row1 = VCons (True, VCons (False, VCons (True, VNil)))
let row2 = VCons (False, VCons (True, VCons (False, VNil)))
let mat2x3 = MCons (row1, MCons (row2, MNil))" in
           let bad_line = 16 in
           let bad_caller = prefix ^ "\nlet bad : Vec (Bool, 5) = flatten mat2x3\n" in
           let assert_bad_line ~check =
             Terms.reset_state ();
             Infer.reset_state ();
             let prog = Parser.program Lexer.token (Lexing.from_string bad_caller) in
             let check_loc label loc =
               let end_line = loc.Defs.end_pos.Lexing.pos_lnum in
               assert_equal ~msg:(label ^ " should reach the violating caller line")
                 ~printer:string_of_int bad_line end_line in
             match infer_program ~check prog with
             | _ -> assert_failure "expected caller violating n*m = 6 (claiming 5) to be rejected"
             | exception Terms.Contradiction (_, _, _, loc) -> check_loc "Contradiction" loc
             | exception Terms.NoAnswer (_, _, _, loc) -> check_loc "NoAnswer" loc
             | exception Checker.Rejected { loc; msg; _ } ->
               check_loc ("Checker.Rejected: " ^ msg) loc in
           (* First confirm the prefix without [bad] succeeds with the checker enabled. *)
           Terms.reset_state ();
           Infer.reset_state ();
           let ok_prog = Parser.program Lexer.token (Lexing.from_string (prefix ^ "\n")) in
           ignore (infer_program ~check:true ok_prog);
           (* Both unchecked inference (which sees flatten's published nonlinear constraint)
              and full checked inference must reject at the [let bad] line. *)
           assert_bad_line ~check:false;
           assert_bad_line ~check:true);
      run_example
        ~description:"#28: Relay non-lattice exact satisfiability example"
        "order_relay";
      "#28: Relay Shared negative twin rejected checked and with -no_check" >:: (fun () ->
        let shared_base = {|
order Dev ≤ Shared, Ops ≤ Shared, Shared ≤ Lead, Shared ≤ Sre

datatype Level : order
datacons LDev : Level Dev
datacons LOps : Level Ops
datacons LShared : Level Shared
datacons LLead : Level Lead
datacons LSre : Level Sre

datatype Relay
datacons Relay : ∀q[Dev ≤ q ∧ Ops ≤ q ∧ q ≤ Lead ∧ q ≤ Sre]. Level q ⟶ Relay

let x = Relay LShared
|} in
        let _, annot = infer_source shared_base in
        InvarGenT.check_annotated annot;
        let printed = Format.asprintf "%a" Terms.pr_signature annot in
        assert_bool printed (contains printed "val x : Relay");
        let shared = shared_base ^ "\nlet no_relay = function Relay _ -> assert false\n" in
        assert_rejects "Shared twin rejected with default checking" Reachable_assert shared;
        let saved_check = !Checker.enabled in
        Checker.enabled := false;
        Fun.protect ~finally:(fun () -> Checker.enabled := saved_check) (fun () ->
            assert_rejects "Shared twin rejected with -no_check" Reachable_assert shared));
      run_example
        ~description:"#28: security levels singleton over incomparable elements"
        "order_security";
      run_example
        ~description:"#28: existential generalization and recursive convergence over incomparable elements"
        "order_existential";
      run_example
        ~description:"#28: mixed order and integer indices with negative controls"
        ~around:(fun run ->
          run ();
          let src = input_file (example_path "order_mixed" ^ ".gadt") in
          assert_rejects "order violation rejected" Order_abduction
            (src ^ "\nlet bad_ord = forward LLow 2");
          assert_rejects "numeric violation rejected" Num_abduction
            (src ^ "\nlet bad_num = forward LHigh 0"))
        "order_mixed";
      "#28: 2014 stub crash #48 concrete singleton toplevel pattern" >:: (fun () ->
        let _, annot = infer_source {|
order Low ≤ High
datatype Order : order
datacons Zero : Order Low
datatype Rank
datacons Rank : ∀o. Order o ⟶ Rank
let Rank r = Rank Zero
|} in
        InvarGenT.check_annotated annot;
        let printed = Format.asprintf "%a" Terms.pr_signature annot in
        assert_bool printed (contains printed "val r : ∃o.Order o"));
      "#28: 2014 stub crash #119 two-arg order efunction" >:: (fun () ->
        let _, annot = infer_source {|
datatype Order : order
datatype Choice : order * order
datacons Left : ∀o1, o2. Order o1 ⟶ Choice (o1, o2)
datacons Right : ∀o1, o2. Order o2 ⟶ Choice (o1, o2)
let pick = efunction Left x -> x | Right y -> y
|} in
        InvarGenT.check_annotated annot;
        let printed = Format.asprintf "%a" Terms.pr_signature annot in
        assert_bool printed (contains printed "Choice (o, p) → ∃o.Order o"));
      "#28: order witness edge cases (normalized ctor, arg eqs, shadowing, freshening, discard, test)" >:: (fun () ->
        let _, annot = infer_source {|
order Low ≤ Mid ≤ High

datatype Level : order
datacons LBot : Level ⊥
datacons LLow : Level Low
datacons LHigh : Level High

datatype Box
datacons Pack : ∀o[o = Low]. Bool ⟶ Box

external let use_between : ∀o, p[Low ≤ p ∧ p ≤ o]. Level o → Bool = "fun _ -> true"
external let ok : ∀o[Low ≤ o]. Bool → Bool = "fun b -> b"
external let callee : ∀o, p[o ≤ p ∧ Low ≤ p ∧ p ≤ High]. Level o → Bool = "fun _ -> true"
external let make_lvl : ∀o[Low ≤ o]. Bool → Level o = "fun _ -> assert false"
external let make_between : ∀o, p[Low ≤ p ∧ p ≤ o]. Bool → Level o = "fun _ -> assert false"
external let const_between : ∀o, p[Low ≤ p ∧ p ≤ o]. Level o = "assert false"
external let id_lvl : ∀o. Level o → Level o = "fun x -> x"
external let apply_high : (Level High → Bool) → Bool = "fun _ -> true"
external let apply_poly : ∀o. Level o → (Level o → Bool) → Bool = "fun _ _ -> true"
external let drop_poly : ∀a. a → Bool = "fun _ -> true"
external let drop_lvl : ∀o. Level o → Bool = "fun _ -> true"
external let fst_pair : ∀a, b. (a, b) → a = "fst"
datacons MkBetweenLvl : ∀o, p[Low ≤ p ∧ p ≤ o]. Bool ⟶ Level o
datacons EraseBox : ∀a. a ⟶ Box
datacons HideLvl : ∀o. Level o ⟶ Box

let packed = Pack True
let arg_eq_ok = use_between LLow
let shadowed = fun ok -> ok True
let rec caller : ∀o[Low ≤ o ∧ o ≤ High]. Level o → Bool = fun _ -> callee LBot
let rec forward_high : Level High → Bool = fun x -> use_between x
let ho_high = apply_high (fun x -> use_between x)
let ho_poly = apply_poly LHigh (fun x -> use_between x)
let rec ret_app : Bool → Level High = fun b -> make_between b
let rec ret_nested : Bool → Level High = fun b -> id_lvl (make_between b)
let rec ret_var : Level High = const_between
let rec ret_cons : Bool → Level High = fun b -> MkBetweenLvl b
let dropped_arg = drop_poly (make_lvl True)
let dropped_lvl = drop_lvl (make_lvl True)
let erased_ctor = EraseBox (make_lvl True)
let hidden_ctor = HideLvl (make_lvl True)
let dropped_snd = fst_pair (LHigh, make_lvl True)
let dropped_lam = (fun _ -> True) (make_lvl True)
let dropped_lam2 = (fun _ _ -> True) (make_lvl True) (make_lvl False)
let discarded = let _ = make_lvl True in True
let discarded_tuple = let _ = (make_lvl True, True) in True
let discarded_if = fun b -> let _ = (if b then make_lvl True else make_lvl False) in True
let rec with_test = fun b -> b test (ok True)
|} in
        InvarGenT.check_annotated annot;
        let out_of_boundary_src = {|
order Low ≤ Mid ≤ High
datatype Level : order
datacons LLow : Level Low
external let use_between : ∀o, p[Low ≤ p ∧ p ≤ o]. Level o → Bool = "fun _ -> true"
external let make_lvl : ∀o[Low ≤ o]. Bool → Level o = "fun _ -> assert false"
external let drop_poly : ∀a. a → Bool = "fun _ -> true"
let out_of_boundary_let = let x = make_lvl True in drop_poly x
let out_of_boundary_arg = use_between (let y = LLow in y)
|} in
        let _, annot_oob = infer_source out_of_boundary_src in
        InvarGenT.check_annotated annot_oob;
        let sig_oob = Format.asprintf "%a" Terms.pr_signature annot_oob in
        assert_bool sig_oob
          (contains sig_oob "val out_of_boundary_let : Bool" &&
           contains sig_oob "val out_of_boundary_arg : Bool"));
      run_example
        ~description:"#26: lattice effects join postcondition and recursive traversal"
        "lattice_effects";
      run_example
        ~description:"#26: lattice security meet lower bound and negative join exclusion"
        "lattice_security";
      run_example
        ~description:"#26: mixed lattice and integer indices with independent negative controls"
        ~around:(fun run ->
          run ();
          let src = input_file (example_path "lattice_mixed" ^ ".gadt") in
          assert_rejects "lattice violation rejected" Lattice_abduction
            (src ^ "\nlet bad_lat = submit CRead 2");
          assert_rejects "numeric violation rejected" Num_abduction
            (src ^ "\nlet bad_num = submit (CBoth (CRead, CWrite)) 0"))
        "lattice_mixed";
      "#26: lattice Relay rejected checked and with -no_check, with positive neighbour (lattice_relay)" >:: (fun () ->
        let relay_src = input_file (example_path "lattice_relay" ^ ".gadt") in
        assert_rejects "lattice_relay rejected with default checking" Reachable_assert relay_src;
        let saved_check = !Checker.enabled in
        Checker.enabled := false;
        Fun.protect ~finally:(fun () -> Checker.enabled := saved_check) (fun () ->
            assert_rejects "lattice_relay rejected with -no_check" Reachable_assert relay_src);
        let pos_src = {|
lattice Dev ≤ Lead, Dev ≤ Sre, Ops ≤ Lead, Ops ≤ Sre
datatype Level : lattice
datacons LDev : Level Dev
datacons LOps : Level Ops
datacons LBoth : ∀e, f. Level e * Level f ⟶ Level (e ⊔ f)
datatype Relay
datacons Relay : ∀e[Dev ≤ e ∧ Ops ≤ e ∧ e ≤ Lead ∧ e ≤ Sre]. Level e ⟶ Relay
let ok_relay = Relay (LBoth (LDev, LOps))
|} in
        let _, annot = infer_source pos_src in
        InvarGenT.check_annotated annot;
        let printed = Format.asprintf "%a" Terms.pr_signature annot in
        assert_bool printed (contains printed "val ok_relay : Relay"));
      "#26: combined single-call order and lattice witness emission" >:: (fun () ->
        let src = {|
order Low ≤ High
lattice Dev ≤ Lead, Dev ≤ Sre, Ops ≤ Lead, Ops ≤ Sre
external let combined : ∀o, e[Low ≤ o ∧ o ≤ High ∧ Dev ≤ e ∧ Ops ≤ e ∧ e ≤ Lead ∧ e ≤ Sre]. Bool → Bool = "fun b -> b"
let rec call_combined : Bool → Bool = fun b -> combined b
|} in
        let _, annot = infer_source src in
        InvarGenT.check_annotated annot;
        let printed = Format.asprintf "%a" Terms.pr_signature annot in
        assert_bool printed (contains printed "val call_combined : Bool → Bool"));
      "#26: pure-lattice fixpoint terminates without a pass budget" >:: (fun () ->
        let src = {|
lattice A, B
datatype Cap : lattice
datacons CA : Cap A
datacons CB : Cap B
external let need_a : ∀e[A ≤ e]. Cap e → Bool = "fun _ -> true"
external let touch : ∀e, f, g, h. Cap e → Cap f → Cap g → Cap h → Bool = "fun _ _ _ _ -> true"
let rec rot = fun b c1 c2 c3 c4 ->
  let _ = touch c1 c2 c3 c4 in
  if b then need_a c1 else rot True c2 c3 c4 c1
|} in
        let old_timeout = !SearchConfig.iterations_timeout in
        let old_bypass = !SearchConfig.pure_lattice_budget_bypass in
        SearchConfig.iterations_timeout := 2;
        Fun.protect ~finally:(fun () ->
            SearchConfig.iterations_timeout := old_timeout;
            SearchConfig.pure_lattice_budget_bypass := old_bypass) (fun () ->
            (* Positive run: budget bypass lets pure-lattice fixpoint run past pass 2. *)
            SearchConfig.pure_lattice_budget_bypass := true;
            let _, annot = infer_source src in
            let pass_reached = !SearchConfig.last_solve_pass in
            InvarGenT.check_annotated annot;
            assert_bool
              (Printf.sprintf "expected rot to require > 2 passes, got %d" pass_reached)
              (pass_reached > 2);
            let rot_scheme = List.find_map (function
                | Terms.ILetRecVal (_, "rot", _, scheme, _, _, _, _) -> Some scheme
                | _ -> None) annot in
            (match rot_scheme with
             | None -> assert_failure "expected inferred scheme for rot"
             | Some (vs, phi, ty) ->
               let rec cap_vars = function
                 | Terms.Fun (Terms.TCons (Terms.CNam "Cap", [Terms.TVar v]), rest) ->
                   v :: cap_vars rest
                 | Terms.Fun (_, rest) -> cap_vars rest
                 | _ -> [] in
               let params = cap_vars ty in
               assert_equal ~printer:string_of_int 4 (List.length params);
               assert_equal ~printer:string_of_int 4
                 (Defs.VarSet.cardinal (Defs.vars_of_list params));
               let lat_atoms = List.filter_map (function
                   | Terms.A (Terms.Lattice_atom a) -> Some a
                   | _ -> None) phi in
               let expected = List.map (fun v ->
                   LatticeDefs.Leq (LatticeDefs.Const "A", LatticeDefs.LVar v, Defs.dummy_loc))
                   params in
               assert_bool
                 (Format.asprintf
                    "expected rot guard equivalent to A ≤ e on all 4 parameters (vs=%a), got:\n%a"
                    Defs.pr_vars (Defs.vars_of_list vs) Terms.pr_signature annot)
                 (LatticeLogic.equiv_formula (LatticeDefs.current_lattice ()) lat_atoms expected));
            (* Negative control: disabling pure_lattice_budget_bypass hits timeout_count=2. *)
            SearchConfig.pure_lattice_budget_bypass := false;
            match infer_source src with
            | _ ->
              assert_failure "expected NoAnswer when pure_lattice_budget_bypass is disabled at timeout_count=2"
            | exception Terms.NoAnswer (Defs.Type_sort, "Answers do not converge", _, _) -> ()
            | exception exn ->
              assert_failure ("expected NoAnswer(Type_sort, \"Answers do not converge\"), got: "
                              ^ Printexc.to_string exn)));
      "#26: ground lattice precondition preserved, ground guard abduced, and compound-index witness inferred" >:: (fun () ->
        (* 1. Written ground lattice precondition [⊤ ≤ A] is preserved on recursive def. *)
        let ground_written = {|
lattice A
external let need_top : ∀a[⊤ ≤ A]. a → Bool = "fun _ -> true"
let rec keep_ground : ∀a[⊤ ≤ A]. a → Bool = fun x -> need_top x
|} in
        let _, annot_gw = infer_source ground_written in
        InvarGenT.check_annotated annot_gw;
        let sig_gw = Format.asprintf "%a" Terms.pr_signature annot_gw in
        assert_bool ("expected ⊤ ≤ A preserved in:\n" ^ sig_gw)
          (contains sig_gw "⊤ ≤ A" || contains sig_gw "A = ⊤" || contains sig_gw "⊤ = A");

        (* 2. Unannotated call to [need_top] abduces ground lattice guard [⊤ ≤ A]. *)
        let ground_abd = {|
lattice A
external let need_top : ∀a[⊤ ≤ A]. a → Bool = "fun _ -> true"
let wrap_top = fun x -> need_top x
|} in
        let _, annot_ga = infer_source ground_abd in
        InvarGenT.check_annotated annot_ga;
        let sig_ga = Format.asprintf "%a" Terms.pr_signature annot_ga in
        assert_bool ("expected abduced ground guard in:\n" ^ sig_ga)
          (contains sig_ga "⊤ ≤ A" || contains sig_ga "A = ⊤" || contains sig_ga "⊤ = A");

        (* 3. Compound-index witness for [consume : ∀e. Cap (e ⊔ A) → Bool]. *)
        let compound_wit = {|
lattice A, B
datatype Cap : lattice
datacons CA : Cap A
datacons CB : Cap B
datacons CBoth : ∀e, f. Cap e * Cap f ⟶ Cap (e ⊔ f)
external let consume : ∀e. Cap (e ⊔ A) → Bool = "fun _ -> true"
let ok_a = consume CA
let ok_ab = consume (CBoth (CA, CB))
|} in
        let _, annot_cw = infer_source compound_wit in
        InvarGenT.check_annotated annot_cw;
        let sig_cw = Format.asprintf "%a" Terms.pr_signature annot_cw in
        assert_bool sig_cw (contains sig_cw "val ok_a : Bool" && contains sig_cw "val ok_ab : Bool"));
      "#264: rotating order parameters stay distinct and accept heterogeneous callers" >:: (fun () ->
        let src = {|
order A, B
datatype Cap : order
datacons CA : Cap A
datacons CB : Cap B
datacons CTop : Cap ⊤
external let need_a : ∀o[A ≤ o]. Cap o → Bool = "fun _ -> true"
external let touch : ∀o, p, q, o1. Cap o → Cap p → Cap q → Cap o1 → Bool = "fun _ _ _ _ -> true"
let rec rot = fun b c1 c2 c3 c4 ->
  let _ = touch c1 c2 c3 c4 in
  if b then need_a c1 else rot True c2 c3 c4 c1
let ok_rot = rot False CA CTop CA CTop
|} in
        let _, annot = infer_source src in
        InvarGenT.check_annotated annot;
        let rot_scheme = List.find_map (function
            | Terms.ILetRecVal (_, "rot", _, scheme, _, _, _, _) -> Some scheme
            | _ -> None) annot in
        (match rot_scheme with
         | None -> assert_failure "expected inferred scheme for rot"
         | Some (vs, phi, ty) ->
           let rec cap_vars = function
             | Terms.Fun (Terms.TCons (Terms.CNam "Cap", [Terms.TVar v]), rest) ->
               v :: cap_vars rest
             | Terms.Fun (_, rest) -> cap_vars rest
             | _ -> [] in
           let params = cap_vars ty in
           assert_equal ~printer:string_of_int 4 (List.length params);
           assert_equal ~printer:string_of_int 4
             (Defs.VarSet.cardinal (Defs.vars_of_list params));
           let ord_atoms = List.filter_map (function
               | Terms.A (Terms.Order_atom a) -> Some a
               | _ -> None) phi in
           let expected = List.map (fun v ->
               OrderDefs.Leq (OrderDefs.Const "A", OrderDefs.OVar v, Defs.dummy_loc))
               params in
           let ord = OrderDefs.current_order () in
           let st_got = OrderLogic.satisfiable_exn ord ord_atoms in
           let st_exp = OrderLogic.satisfiable_exn ord expected in
           assert_bool
             (Format.asprintf
                "expected rot guard equivalent to A ≤ o on all 4 parameters (vs=%a), got:\n%a"
                Defs.pr_vars (Defs.vars_of_list vs) Terms.pr_signature annot)
             (OrderLogic.implies_cnj ord st_got expected && OrderLogic.implies_cnj ord st_exp ord_atoms));
        ignore (compile_exported_ml ~run_suffix:"let () = assert ok_rot" annot);
        let bad_src = src ^ "\nlet bad_rot = rot False CA CB CA CA\n" in
        assert_rejects "order violation rejected on rotated parameter" Order_abduction bad_src);
      "#219: solved-type order witnesses across let, branches, coupling, and guarded matches" >:: (fun () ->
        let order_src = {|
order Low ≤ Mid ≤ High

datatype Level : order
datacons LBot : Level ⊥
datacons LLow : Level Low
datacons LMid : Level Mid
datacons LHigh : Level High

datatype Box : order
datacons Box : ∀o. Level o ⟶ Box o

datatype Tag : order
datacons TLow : Tag Low
datacons THigh : Tag High

external let use_between : ∀o, p[Low ≤ p ∧ p ≤ o]. Level o → Bool = "fun _ -> true"
external let make_lvl : ∀o[Low ≤ o]. Bool → Level o = "fun _ -> assert false"
external let make_mid : ∀o[Mid ≤ o]. Bool → Level o = "fun _ -> assert false"
external let make_bot : ∀o[o ≤ ⊥]. Bool → Level o = "fun _ -> assert false"
external let need_high : ∀o[High ≤ o]. Level o → Bool = "fun _ -> true"
external let use_le_mid : ∀o[o ≤ Mid]. Level o → Bool = "fun _ -> true"
external let use_low : Level Low → Bool = "fun _ -> true"
external let use_high : Level High → Bool = "fun _ -> true"
external let use_eq_high : ∀o[o = High]. Level o → Bool = "fun _ -> true"
external let use_pair : ∀o, p, q[o ≤ q ∧ q ≤ p]. Level o → Level p → Bool = "fun _ _ -> true"
external let multi_hidden : ∀p, q[p = Low ∧ Low ≤ q ∧ q ≤ High]. Bool → Bool = "fun b -> b"
external let drop_poly : ∀a. a → Bool = "fun _ -> true"

let rec forward_let : Level High → Bool = fun x -> use_between (let y = x in y)
let coupled_high = let x = make_lvl True in need_high x
let coupled_mid = use_le_mid (let x = make_mid True in x)
let dropped_bot = let x = make_bot True in drop_poly x
let if_arg = fun b -> use_between (if b then LLow else LLow)
let if_coupled = fun b -> let _ = (if b then make_lvl True else make_mid False) in True
let tuple_let = let (x, _) = (make_lvl True, True) in use_eq_high x
let gadt_let = let Box x = Box LHigh in use_between x
let rec pair_wscheme : ∀o, p[o ≤ p]. Level o → Level p → Bool =
  fun x y -> use_pair x y test (pair_wscheme LLow LHigh)
let multi_h = multi_hidden True
let rec match_tag : ∀o[Low ≤ o]. Tag o → Bool = fun tag ->
  let x = make_lvl True in
  match tag with
  | TLow -> use_low x
  | THigh -> use_high x
|} in
        let _, annot_o = infer_source order_src in
        InvarGenT.check_annotated annot_o;
        let sig_o = Format.asprintf "%a" Terms.pr_signature annot_o in
        List.iter (fun expected ->
            assert_bool ("missing " ^ expected ^ " in:\n" ^ sig_o)
              (contains sig_o expected))
          ["val forward_let : Level High → Bool";
           "val coupled_high : Bool";
           "val coupled_mid : Bool";
           "val dropped_bot : Bool";
           "val if_arg : Bool → Bool";
           "val if_coupled : Bool → Bool";
           "val tuple_let : Bool";
           "val gadt_let : Bool";
           "val pair_wscheme : ∀o, p[o ≤ p]. Level o → Level p → Bool";
           "val multi_h : Bool";
           "val match_tag : ∀o[Low ≤ o]. Tag o → Bool"]);
      "#219: solved-type lattice witnesses across Join/Meet, let, coupling, and opened packages" >:: (fun () ->
        let lattice_src = {|
lattice A, B

datatype Cap : lattice
datacons CA : Cap A
datacons CB : Cap B
datacons CBoth : ∀e, f. Cap e * Cap f ⟶ Cap (e ⊔ f)

datatype WrapJoin
datacons WrapJoin : ∀g. Cap (g ⊔ A) ⟶ WrapJoin

external let consume : ∀e. Cap (e ⊔ A) → Bool = "fun _ -> true"
external let consume_meet : ∀e. Cap (e ⊓ A) → Bool = "fun _ -> true"
external let consume_both : ∀e. Cap e → Cap (e ⊔ A) → Bool = "fun _ _ -> true"
external let consume_eq : ∀e, f[e ≤ f ∧ f ≤ e]. Cap e → Bool = "fun _ -> true"
external let use_between_b : ∀e, f[B ≤ f ∧ f ≤ e]. Cap e → Bool = "fun _ -> true"
external let make_cap : ∀e. Bool → Cap e = "fun _ -> assert false"
external let make_cap_a : ∀e[A ≤ e]. Bool → Cap e = "fun _ -> assert false"
external let drop_poly : ∀a. a → Bool = "fun _ -> true"
external let poly_cap : ∀e. Cap e → Bool = "fun _ -> true"
external let use_hidden_lat : ∀e, f[e ≤ f ∧ f ≤ A ⊔ B]. Cap e → Bool = "fun _ -> true"

let let_join_a = consume (let y = CA in y)
let let_join_ab = consume (let y = CBoth (CA, CB) in y)
let let_meet_a = consume_meet (let y = CA in y)
let let_drop_cap = let x = make_cap_a True in drop_poly x
let unknown_join = consume (make_cap True)
let coupled_join = consume_both (make_cap True) (CBoth (CA, CB))
let compound_wscheme = function WrapJoin x -> consume_eq x
let if_hidden_proj = fun b ->
  let x = make_cap_a True in
  if b then use_between_b x else True
let pick_cap = efunction True -> CA | False -> CB
let opened_rigid_lat = fun b -> let c = pick_cap b in poly_cap c
let opened_hidden_lat = fun b -> let c = pick_cap b in use_hidden_lat c
|} in
        let _, annot_l = infer_source lattice_src in
        InvarGenT.check_annotated annot_l;
        let sig_l = Format.asprintf "%a" Terms.pr_signature annot_l in
        List.iter (fun expected ->
            assert_bool ("missing " ^ expected ^ " in:\n" ^ sig_l)
              (contains sig_l expected))
          ["val let_join_a : Bool";
           "val let_join_ab : Bool";
           "val let_meet_a : Bool";
           "val let_drop_cap : Bool";
           "val unknown_join : Bool";
           "val coupled_join : Bool";
           "val compound_wscheme : WrapJoin → Bool";
           "val if_hidden_proj : Bool → Bool";
           "val opened_rigid_lat : Bool → Bool";
           "val opened_hidden_lat : Bool → Bool"];

        (* Coupled 2-variable hidden lattice witness via [LatticeLogic.find_witness]. *)
        let coupled_lat_src = {|
lattice A ≤ U, A ≤ V, B ≤ U, B ≤ V, C ≤ U, C ≤ V, D, X
external let need_mix : ∀e, f[A ≤ e ⊔ f ⊔ X ∧ B ≤ e ⊔ f ⊔ X ∧ C ≤ e ⊔ f ⊔ X ∧ D ≤ e ⊔ f ⊔ X ∧ X ⊓ e ≤ U ∧ X ⊓ e ≤ V ∧ f ≤ D]. Bool → Bool = "fun b -> b"
let coupled_lat_ok = need_mix True
|} in
        let _, annot_cl = infer_source coupled_lat_src in
        InvarGenT.check_annotated annot_cl;
        let sig_cl = Format.asprintf "%a" Terms.pr_signature annot_cl in
        assert_bool sig_cl (contains sig_cl "val coupled_lat_ok : Bool"));
      "#318: opening an order-indexed existential package infers, checks, and runs" >:: (fun () ->
        let order_pkg_src = {|
order Low ≤ Mid ≤ High

datatype Level : order
datacons LLow : Level Low
datacons LMid : Level Mid
datacons LHigh : Level High

external let poly_lvl : ∀o. Level o → Bool = "fun _ -> true"
external let use_hidden_ord : ∀o, p[o ≤ p ∧ p ≤ High]. Level o → Bool = "fun _ -> true"
external let use_between : ∀o, p[Low ≤ p ∧ p ≤ o]. Level o → Bool = "fun _ -> true"
external let use_rel : ∀o, p[o ≤ p]. Level o → Level p → Bool = "fun _ _ -> true"
external let use_rel_rev : ∀o, p[p ≤ o]. Level o → Level p → Bool = "fun _ _ -> true"

let pick_pkg = efunction True -> LLow | False -> LHigh
let opened_rigid_ord = fun b -> let x = pick_pkg b in poly_lvl x
let opened_hidden_ord = fun b -> let x = pick_pkg b in use_hidden_ord x
let opened_between_ord = fun b -> let x = pick_pkg b in use_between x
let opened_param_upper = fun b y -> let x = pick_pkg b in use_rel x y
let opened_param_lower = fun b y -> let x = pick_pkg b in use_rel_rev x y
|} in
        let _, annot = infer_source order_pkg_src in
        InvarGenT.check_annotated annot;
        let sig_s = Format.asprintf "%a" Terms.pr_signature annot in
        List.iter (fun expected ->
            assert_bool ("missing " ^ expected ^ " in:\n" ^ sig_s)
              (contains sig_s expected))
          ["val opened_rigid_ord : Bool → Bool";
           "val opened_hidden_ord : Bool → Bool";
           "val opened_between_ord : Bool → Bool";
           "val opened_param_upper : ∀o[High ≤ o]. Bool → Level o → Bool";
           "val opened_param_lower : ∀o[o ≤ Low]. Bool → Level o → Bool"];
        ignore (compile_exported_ml
                  ~run_suffix:
                    "let () = assert (opened_rigid_ord true && opened_rigid_ord false \
                     && opened_hidden_ord true && opened_between_ord false \
                     && opened_param_upper true LHigh && opened_param_lower false LLow)"
                  annot);

        (* Negative control: a consumer requiring High cannot take an opened
           package whose postcondition only guarantees Low <= o <= High. *)
        assert_rejects "opened order package rejected when consumer requires High"
          Order_abduction {|
order Low ≤ Mid ≤ High
datatype Level : order
datacons LLow : Level Low
datacons LHigh : Level High
external let need_high : ∀o[High ≤ o]. Level o → Bool = "fun _ -> true"
let pick_pkg = efunction True -> LLow | False -> LHigh
let bad_opened_ord = fun b -> let x = pick_pkg b in need_high x
|};

        (* Non-lattice poset (Relay bowtie): opening a package into a
           polymorphic consumer and a valid upper-bounded consumer succeeds,
           while an unsatisfied lower bound is rejected. *)
        let relay_pkg_src = {|
order A ≤ C, A ≤ D, B ≤ C, B ≤ D
datatype Tag : order
datacons TA : Tag A
datacons TB : Tag B
external let poly_tag : ∀o. Tag o → Bool = "fun _ -> true"
external let use_below_c : ∀o[o ≤ C]. Tag o → Bool = "fun _ -> true"
let pick_ab = efunction True -> TA | False -> TB
let opened_relay_poly = fun b -> let x = pick_ab b in poly_tag x
let opened_relay_c = fun b -> let x = pick_ab b in use_below_c x
|} in
        let _, annot_r = infer_source relay_pkg_src in
        InvarGenT.check_annotated annot_r;
        let sig_r = Format.asprintf "%a" Terms.pr_signature annot_r in
        List.iter (fun expected ->
            assert_bool ("missing " ^ expected ^ " in:\n" ^ sig_r)
              (contains sig_r expected))
          ["val opened_relay_poly : Bool → Bool";
           "val opened_relay_c : Bool → Bool"];
        assert_rejects "opened relay package rejected when consumer requires A <= o"
          Order_abduction {|
order A ≤ C, A ≤ D, B ≤ C, B ≤ D
datatype Tag : order
datacons TA : Tag A
datacons TB : Tag B
external let need_a : ∀o[A ≤ o]. Tag o → Bool = "fun _ -> true"
let pick_ab = efunction True -> TA | False -> TB
let bad_relay = fun b -> let x = pick_ab b in need_a x
|});
      "#219: solved-type witness fail-closed boundaries and negative controls" >:: (fun () ->
        (* Negative control 1: unsatisfiable order call through a let stays rejected. *)
        assert_rejects "use_between (let y = LBot in y) rejected" Order_abduction {|
order Low ≤ High
datatype Level : order
datacons LBot : Level ⊥
external let use_between : ∀o, p[Low ≤ p ∧ p ≤ o]. Level o → Bool = "fun _ -> true"
let bad_bot = use_between (let y = LBot in y)
|};

        (* Negative control 2: compound lattice index matching a non-package GADT
           pattern variable fails closed loudly in Checker (never malformed). *)
        let assert_checker_witness ~label ~substr src =
          match infer_source src with
          | _ -> assert_failure ("expected Checker.Rejected for " ^ label)
          | exception Checker.Rejected { refuted = true; msg; _ } ->
            assert_bool ("expected '" ^ substr ^ "' in " ^ label ^ ", got:\n" ^ msg)
              (contains msg substr && not (contains msg "malformed"))
          | exception exn ->
            assert_failure ("expected Checker.Rejected for " ^ label ^ ", got " ^
                            Printexc.to_string exn) in

        assert_checker_witness ~label:"unreferenceable GADT compound lattice index"
          ~substr:"lattice existential requires a term witness" {|
lattice A, B
datatype Cap : lattice
datatype WrapJoin
datacons WrapJoin : ∀e. Cap (e ⊔ A) ⟶ WrapJoin
external let consume : ∀e. Cap (e ⊔ A) → Bool = "fun _ -> true"
let bad_wrap = function WrapJoin x -> consume x
|});
      "#317: local let rec call witnesses for order and lattice schemes" >:: (fun () ->
        let local_ord_src = {|
order Low ≤ Mid ≤ High
datatype Level : order
datacons LHigh : Level High
external let make_lvl : ∀o[Low ≤ o]. Bool → Level o = "fun _ -> LHigh"
let local_rec_param =
  let rec h : ∀o[Low ≤ o]. Bool → Level o = fun b -> make_lvl b in
  let _ = h True in True
let rec outer_scope : ∀o[Low ≤ o]. Level o → Bool = fun a ->
  let rec h : ∀p[o ≤ p]. Level o → Level p = fun _ -> make_lvl True in
  let _ = h a in True
let rec outer_shadow : ∀o[Mid ≤ o]. Level o → Bool = fun a ->
  let rec h : ∀o, p[Low ≤ o ∧ o ≤ p]. Bool → Level o → Level p =
    fun flag x ->
      if flag then let _ = h False x in make_lvl True
      else make_lvl True in
  let _ = h True a in True
|} in
        let _, annot_o = infer_source local_ord_src in
        check_and_run annot_o;
        assert_equal ~msg:"expected 4 local let rec call witnesses for h"
          ~printer:string_of_int 4 (List.length (uses_for "h" annot_o));
        let sig_o = Format.asprintf "%a" Terms.pr_signature annot_o in
        List.iter (fun expected ->
            assert_bool ("missing " ^ expected ^ " in:\n" ^ sig_o)
              (contains sig_o expected))
          ["val local_rec_param : Bool";
           "val outer_scope : ∀o[Low ≤ o]. Level o → Bool";
           "val outer_shadow : ∀o[Mid ≤ o]. Level o → Bool"];
        let local_lat_src = {|
lattice A ≤ Top, B ≤ Top
datatype Cap : lattice
datacons CTop : Cap Top
external let make_cap_ab : ∀e[A ≤ e ∧ B ≤ e]. Bool → Cap e = "fun _ -> CTop"
let local_rec_lat =
  let rec h : ∀e[A ≤ e ∧ B ≤ e]. Bool → Cap e = fun b -> make_cap_ab b in
  let _ = h True in True
let rec outer_lat : ∀e[A ≤ e ∧ _]. Cap e → Bool = fun x ->
  let rec h : ∀f[e ≤ f ∧ B ≤ f]. Cap e → Cap f = fun _ -> make_cap_ab True in
  let _ = h x in True
|} in
        let _, annot_l = infer_source local_lat_src in
        check_and_run annot_l;
        assert_equal ~msg:"expected 2 local let rec lattice call witnesses for h"
          ~printer:string_of_int 2 (List.length (uses_for "h" annot_l));
        let sig_l = Format.asprintf "%a" Terms.pr_signature annot_l in
        assert_bool ("expected outer_lat at A ≤ e alone (#541), got:\n" ^ sig_l)
          (contains sig_l "val outer_lat : ∀e[A ≤ e]. Cap e → Bool");
        (* Unsatisfiable local let rec order call still fails closed. *)
        assert_rejects "unsatisfiable local let rec order call rejected" Order_abduction {|
order Low ≤ High
datatype Level : order
datacons LBot : Level ⊥
let bad_local_bot =
  let rec h : ∀o, p[Low ≤ p ∧ p ≤ o]. Level o → Bool = fun _ -> True in
  h LBot
|});
      "#541: native lattice abduction preserves local existential joins and meets" >:: (fun () ->
        let check_new_sig ~name ~expected src =
          let sigs, annot = infer_source src in
          check_and_run annot;
          let actual = Terms.pr_to_str Terms.pr_typscheme (List.assoc name sigs) in
          assert_bool
            (Printf.sprintf "#541 %s: expected %s, got %s" name expected actual)
            (equal_signature_tokens expected actual) in
        let lat_head = {|
lattice A ≤ Top, B ≤ Top
datatype Cap : lattice
datacons CTop : Cap Top
external let make_cap_ab : ∀e[A ≤ e ∧ B ≤ e]. Bool → Cap e = "fun _ -> CTop"
external let need_a : ∀e[A ≤ e]. Cap e → Bool = "fun _ -> true"
external let widen_ab : ∀e, f[e ≤ f ∧ B ≤ f]. Cap e → Cap f = "fun _ -> CTop"
external let force_top : Cap ⊤ → Bool = "fun _ -> true"
external let same_cap : ∀e. Cap e → Cap e → Bool = "fun _ _ -> true"
|} in
        (* Inhabitation alone (h never called), rigid and flexible. *)
        check_new_sig ~name:"outer_lat_nocall" ~expected:"∀e[A ≤ e]. Cap e → Bool"
          (lat_head ^ {|
let rec outer_lat_nocall : ∀e[A ≤ e]. Cap e → Bool = fun x ->
  let rec h : ∀f[e ≤ f ∧ B ≤ f]. Cap e → Cap f = fun _ -> make_cap_ab True in
  True
|});
        check_new_sig ~name:"outer_lat_nocall" ~expected:"∀e[A ≤ e]. Cap e → Bool"
          (lat_head ^ {|
let rec outer_lat_nocall : ∀e[A ≤ e ∧ _]. Cap e → Bool = fun x ->
  let rec h : ∀f[e ≤ f ∧ B ≤ f]. Cap e → Cap f = fun _ -> make_cap_ab True in
  True
|});
        (* Result forced to Cap ⊤ still leaves outer_lat at A ≤ e alone. *)
        check_new_sig ~name:"outer_lat_force_top" ~expected:"∀e[A ≤ e]. Cap e → Bool"
          (lat_head ^ {|
let rec outer_lat_force_top : ∀e[A ≤ e]. Cap e → Bool = fun x ->
  let rec h : ∀f[e ≤ f ∧ B ≤ f]. Cap e → Cap f = fun _ -> make_cap_ab True in
  force_top (h x)
|});
        check_new_sig ~name:"outer_lat_force_top" ~expected:"∀e[A ≤ e]. Cap e → Bool"
          (lat_head ^ {|
let rec outer_lat_force_top : ∀e[A ≤ e ∧ _]. Cap e → Bool = fun x ->
  let rec h : ∀f[e ≤ f ∧ B ≤ f]. Cap e → Cap f = fun _ -> make_cap_ab True in
  force_top (h x)
|});
        (* Unannotated outer definition and unannotated direct call keep minimal bounds. *)
        check_new_sig ~name:"outer_lat_unannot" ~expected:"∀e[A ≤ e]. Cap e → Bool"
          (lat_head ^ {|
let rec outer_lat_unannot = fun x ->
  let _ = need_a x in
  let rec h = fun y -> widen_ab y in
  let _ = h x in True
|});
        check_new_sig ~name:"direct_widen_bare" ~expected:"∀e. Cap e → Bool"
          (lat_head ^ {|
let rec direct_widen_bare = fun x ->
  let _ = widen_ab x in True
|});
        (* Dual meet: f <= e /\ f <= B witnessed by f = e meet B under e <= A alone. *)
        let meet_head = {|
lattice A ≤ Top, B ≤ Top
datatype Cap : lattice
datacons CBot : Cap ⊥
external let make_cap_below_ab : ∀e[e ≤ A ∧ e ≤ B]. Bool → Cap e = "fun _ -> CBot"
|} in
        check_new_sig ~name:"outer_meet" ~expected:"∀e[e ≤ A]. Cap e → Bool"
          (meet_head ^ {|
let rec outer_meet : ∀e[e ≤ A]. Cap e → Bool = fun x ->
  let rec h : ∀f[f ≤ e ∧ f ≤ B]. Cap e → Cap f = fun _ -> make_cap_below_ab True in
  let _ = h x in True
|});
        check_new_sig ~name:"outer_meet" ~expected:"∀e[e ≤ A]. Cap e → Bool"
          (meet_head ^ {|
let rec outer_meet : ∀e[e ≤ A ∧ _]. Cap e → Bool = fun x ->
  let rec h : ∀f[f ≤ e ∧ f ≤ B]. Cap e → Cap f = fun _ -> make_cap_below_ab True in
  let _ = h x in True
|});
        (* Converse control: consuming h x at Cap e legitimately requires B ≤ e. *)
        let outer_cap_e_rigid = lat_head ^ {|
let rec outer_cap_e : ∀e[A ≤ e]. Cap e → Bool = fun x ->
  let rec h : ∀f[e ≤ f ∧ B ≤ f]. Cap e → Cap f = fun _ -> make_cap_ab True in
  same_cap x (h x)
|} in
        assert_rigid_refuses
          ~expected_name:"outer_cap_e" ~expected_atom:"B ≤ e" outer_cap_e_rigid;
        check_new_sig ~name:"outer_cap_e" ~expected:"∀e[A ≤ e ∧ B ≤ e]. Cap e → Bool"
          (lat_head ^ {|
let rec outer_cap_e : ∀e[A ≤ e ∧ _]. Cap e → Bool = fun x ->
  let rec h : ∀f[e ≤ f ∧ B ≤ f]. Cap e → Cap f = fun _ -> make_cap_ab True in
  same_cap x (h x)
|});
        (* Upper-bounded join: f <= C with A <= C, B <= C requires e <= C, not B <= e. *)
        let need_c_head = {|
lattice A ≤ C, B ≤ C
datatype Cap : lattice
datacons CC : Cap C
external let make_cap_ab : ∀e[A ≤ e ∧ B ≤ e]. Bool → Cap e = "fun _ -> CC"
|} in
        assert_rigid_refuses
          ~expected_name:"outer_need_c" ~expected_atom:"e ≤ C"
          (need_c_head ^ {|
let rec outer_need_c : ∀e[A ≤ e]. Cap e → Bool = fun x ->
  let rec h : ∀f[e ≤ f ∧ B ≤ f ∧ f ≤ C]. Cap e → Cap f = fun _ -> make_cap_ab True in
  let _ = h x in True
|});
        check_new_sig ~name:"outer_need_c" ~expected:"∀e[e ≤ C ∧ A ≤ e]. Cap e → Bool"
          (need_c_head ^ {|
let rec outer_need_c : ∀e[A ≤ e ∧ _]. Cap e → Bool = fun x ->
  let rec h : ∀f[e ≤ f ∧ B ≤ f ∧ f ≤ C]. Cap e → Cap f = fun _ -> make_cap_ab True in
  let _ = h x in True
|});
        check_new_sig ~name:"outer_need_c" ~expected:"∀e[e ≤ C ∧ A ≤ e]. Cap e → Bool"
          (need_c_head ^ {|
let rec outer_need_c : ∀e[A ≤ e ∧ e ≤ C]. Cap e → Bool = fun x ->
  let rec h : ∀f[e ≤ f ∧ B ≤ f ∧ f ≤ C]. Cap e → Cap f = fun _ -> make_cap_ab True in
  let _ = h x in True
|});
        (* Unsatisfiable local scheme still fails closed. *)
        assert_rejected "unsatisfiable local lattice join rejected" Lattice_contradiction (fun () ->
            ignore (infer_source {|
lattice A, B, C
datatype Cap : lattice
external let make_cap_ab : ∀e[A ≤ e ∧ B ≤ e]. Bool → Cap e = "fun _ -> Obj.magic 0"
let rec outer_unsat : ∀e[A ≤ e]. Cap e → Bool = fun x ->
  let rec h : ∀f[e ≤ f ∧ B ≤ f ∧ f ≤ C]. Cap e → Cap f = fun _ -> make_cap_ab True in
  let _ = h x in True
|})));
      "#594: local lattice scheme keeps the outer input when returning Cap ⊤" >:: (fun () ->
        let open Terms in
        let open LatticeDefs in
        let check name binder ~same =
          let result = if same then binder else "⊤" in
          let src = Printf.sprintf {|
lattice A ≤ Top, B ≤ Top
datatype Cap : lattice
datacons CTop : Cap Top
external let make_cap_ab : ∀e[A ≤ e ∧ B ≤ e]. Bool → Cap e = "fun _ -> CTop"
let rec %s : ∀%s[A ≤ %s ∧ _]. Cap %s → Cap %s = fun x ->
  let rec h : ∀f[%s ≤ f ∧ B ≤ f]. Cap %s → Cap f = fun _ -> make_cap_ab True in
  h x
|} name binder binder binder result binder binder in
          let _, annot = infer_source src in
          check_and_run annot;
          let check_arrow ((_, phi, ty) as sch) bounds arg res =
            let leq (a, b) = Terms.A (Lattice_atom (Leq (a, b, Defs.dummy_loc))) in
            let expected = List.map leq bounds in
            assert_bool (name ^ ": unexpected scheme " ^ pr_to_str pr_typscheme sch)
              (Terms.subformula expected phi && Terms.subformula phi expected &&
               match ty with
               | Fun (TCons (CNam "Cap", [a]), TCons (CNam "Cap", [r])) ->
                 LatticeLogic.lattice_of a = arg && LatticeLogic.lattice_of r = res
               | _ -> false) in
          match List.find_map (function
              | ILetRecVal (_, x, Lam (_, [_, _, Letrec (_, (inner, _, _), "h", _, _, _)], _),
                            outer, _, _, _, _) when x = name -> Some (outer, inner)
              | _ -> None) annot with
          | Some ((([e], _, _) as outer), (([f], _, _) as inner)) ->
            let input = LVar e and output = LVar f in
            let bounds = if same then [Const "A", input; Const "B", input] else [Const "A", input] in
            check_arrow outer bounds input (if same then input else Top);
            assert_bool "h must bind its own result" (e <> f);
            check_arrow inner [input, output; Const "B", output] input output;
            let unbound, _ = letrec_scope ~in_scope:((=) e) inner in
            assert_bool "unexpected local witness" (Defs.VarSet.is_empty unbound)
          | _ -> assert_failure (name ^ ": expected one outer and one local binder") in
        check "outer_cap_e" "e" ~same:true;
        check "outer_lat_top" "g" ~same:false;
        check "outer_lat_top" "e" ~same:false);
      "#594: a lattice join leaves the local input independent of the outer result" >:: (fun () ->
        let open Terms in
        let check_outer_join e_name g_name =
          let src = Printf.sprintf {|
lattice A ≤ Top, B ≤ Top
datatype Cap : lattice
datacons CTop : Cap Top
external let make_cap_le_a : ∀e[e ≤ A]. Bool → Cap e = "fun _ -> CTop"
external let make_cap_b : ∀e[B ≤ e]. Bool → Cap e = "fun _ -> CTop"
let rec outer_join : ∀%s, %s[_]. Cap (%s ⊔ %s) → Cap ⊤ = fun _ ->
  let rec h : ∀f[%s ≤ f ∧ B ≤ f]. Cap %s → Cap f = fun _ -> make_cap_b True in
  h (make_cap_le_a True)
|} e_name g_name e_name g_name e_name e_name in
          let _, annot = infer_source src in
          check_and_run annot;
          match List.find_map (function
              | ILetRecVal (_, "outer_join", Lam (_, [_, _, Letrec (_, (inner, _, _), "h", _, _, _)], _),
                            ([arg], [], _), _, ch, _, _) -> Some (arg, inner, ch)
              | _ -> None) annot with
          | Some (arg, (([f], guard, Fun (TCons (CNam "Cap", [input]), _)) as inner), ch) ->
            let open LatticeDefs in
            let e = Defs.VNam (Defs.Lattice_sort, e_name) in
            let free, _ = letrec_scope ~in_scope:((=) arg) inner in
            assert_bool "the join operand is a local witness"
              (Defs.VarSet.equal free (Defs.VarSet.singleton e));
            assert_equal (Some e) (var_of_typ input);
            assert_bool "the guard bounds the same operand"
              (Terms.subformula [A (Lattice_atom (Leq (LVar e, LVar f, Defs.dummy_loc)))] guard);
            let h_defs = List.filter (fun ((k, _), _) -> k = "h") ch.definitions in
            assert_equal ~msg:"outer_join exports a definition witness for h"
              ~printer:string_of_int 1 (List.length h_defs);
            let _, (ws, _) = List.hd h_defs in
            assert_bool "definition witness targets the free operand"
              (List.exists (fun { wvar; _ } -> wvar = e) ws);
            let stripped = List.map (function
                | ILetRecVal (d, x, body, sch, ts, c, prov, lc) when x = "outer_join" ->
                  ILetRecVal (d, x, body, sch, ts, {c with definitions = []}, prov, lc)
                | item -> item) annot in
            (match Checker.check_program stripped with
             | () -> assert_failure "stripping outer_join definition witness must fail checker"
             | exception Checker.Rejected { refuted = true; msg; _ } ->
               assert_bool msg (contains msg "lattice existential requires a term witness")
             | exception Checker.Rejected { refuted = false; msg; _ } ->
               assert_failure ("expected refuted, got undecided:\n" ^ msg))
          | _ -> assert_failure "expected a free join operand in h" in
        check_outer_join "e" "g";
        check_outer_join "e1" "g1");
      "#594: a summand stays independent of the published sum" >:: (fun () ->
        (* With only VNil the checker can infer that every argument has
           index zero, masking capture of the summand by the sum. *)
        List.iter (fun guard ->
            let _, annot = infer_source (Printf.sprintf {|
datatype Vec : int
datacons VNil : Vec 0
datacons VOne : Vec 1
external let make_vec_le0 : ∀n[n ≤ 0]. Bool → Vec n = "fun _ -> VNil"
external let make_vec_ge0 : ∀n[0 ≤ n]. Bool → Vec n = "fun _ -> VNil"
let rec outer_sum : ∀n, n1[%s_]. Vec (n + n1) → Vec 1 = fun _ ->
  let rec h : ∀k[n ≤ k ∧ 0 ≤ k]. Vec n → Vec k = fun _ -> make_vec_ge0 True in
  h (make_vec_le0 True)
|} guard) in
            check_and_run annot) ["0 ≤ n + n1 ∧ "; ""]);
      "#657: renaming compound lattice operands keeps the inferred outer guard unchanged" >:: (fun () ->
        let open Terms in
        let open LatticeDefs in
        let check_outer_join ~label binders expr hvar =
          let src = Printf.sprintf {|
lattice A ≤ Top, B ≤ Top
datatype Cap : lattice
datacons CTop : Cap Top
external let make_cap_le_a : ∀e[e ≤ A]. Bool → Cap e = "fun _ -> CTop"
external let make_cap_b : ∀e[B ≤ e]. Bool → Cap e = "fun _ -> CTop"
let rec outer_join : ∀%s[_]. Cap (%s) → Cap ⊤ = fun _ ->
  let rec h : ∀f[%s ≤ f ∧ B ≤ f]. Cap %s → Cap f = fun _ -> make_cap_b True in
  h (make_cap_le_a True)
|} binders expr hvar hvar in
          let _, annot = infer_source ~check:false src in
          match List.find_map (function
              | ILetRecVal (_, "outer_join", Lam (_, [_, _, Letrec (_, (inner, _, _), "h", _, _, _)], _),
                            outer, _, _, _, _) -> Some (outer, inner)
              | _ -> None) annot with
          | Some ((([arg], [], Fun (TCons (CNam "Cap", [a]), TCons (CNam "Cap", [r]))) as outer),
                  (([f], guard, Fun (TCons (CNam "Cap", [input]), _)) as inner)) ->
            assert_bool (label ^ ": unexpected outer scheme " ^ pr_to_str pr_typscheme outer)
              (LatticeLogic.lattice_of a = LVar arg && LatticeLogic.lattice_of r = Top);
            let hv = Defs.VNam (Defs.Lattice_sort, hvar) in
            assert_bool (label ^ ": local operand stays distinct from outer input") (hv <> arg);
            let free, _ = letrec_scope ~in_scope:((=) arg) inner in
            assert_bool (label ^ ": the join operand is the sole free local witness")
              (Defs.VarSet.equal free (Defs.VarSet.singleton hv));
            assert_equal ~msg:(label ^ ": h input") (Some hv) (var_of_typ input);
            assert_bool (label ^ ": h guard bounds the operand")
              (Terms.subformula [A (Lattice_atom (Leq (LVar hv, LVar f, Defs.dummy_loc)))] guard)
          | Some (outer, _) ->
            assert_failure (label ^ ": expected unrestricted Cap f -> Cap Top, got " ^
                            pr_to_str pr_typscheme outer)
          | None -> assert_failure (label ^ ": missing outer_join") in
        check_outer_join ~label:"e,g" "e, g" "e ⊔ g" "e";
        check_outer_join ~label:"e1,g1" "e1, g1" "e1 ⊔ g1" "e1";
        check_outer_join ~label:"h1,g1" "h1, g1" "h1 ⊔ g1" "h1";
        check_outer_join ~label:"g1,e1" "g1, e1" "g1 ⊔ e1" "g1";
        check_outer_join ~label:"h1,g1 rev" "h1, g1" "g1 ⊔ h1" "h1";
        check_outer_join ~label:"3-way e1" "e1, f1, g1" "e1 ⊔ f1 ⊔ g1" "e1";
        check_outer_join ~label:"3-way f1" "e1, f1, g1" "e1 ⊔ f1 ⊔ g1" "f1";
        check_outer_join ~label:"3-way g1" "e1, f1, g1" "e1 ⊔ f1 ⊔ g1" "g1";
        let lat_atoms phi =
          List.filter_map (function A (Lattice_atom a) -> Some a | _ -> None) phi in
        let poset = match build_poset [["A"; "Top"]; ["B"; "Top"]] with
          | Ok p -> p | Error m -> assert_failure m in
        List.iter (fun (v1, v2) ->
            let src = Printf.sprintf {|
lattice A ≤ Top, B ≤ Top
datatype Cap : lattice
datacons CTop : Cap Top
external let make_cap_le_a : ∀e[e ≤ A]. Bool → Cap e = "fun _ -> CTop"
external let make_cap_le_b : ∀e[e ≤ B]. Bool → Cap e = "fun _ -> CTop"
external let make_cap_b : ∀e[B ≤ e]. Bool → Cap e = "fun _ -> CTop"
let rec outer_join_both : ∀%s, %s[_]. Cap (%s ⊔ %s) → Bool = fun _ ->
  let rec h1 : ∀f[%s ≤ f ∧ B ≤ f]. Cap %s → Cap f = fun _ -> make_cap_b True in
  let rec h2 : ∀f[%s ≤ f ∧ B ≤ f]. Cap %s → Cap f = fun _ -> make_cap_b True in
  let _ = h1 (make_cap_le_a True) in
  let _ = h2 (make_cap_le_b True) in True
|} v1 v2 v1 v2 v1 v1 v2 v2 in
            let _, annot = infer_source ~check:false src in
            match List.find_map (function
                | ILetRecVal (_, "outer_join_both", _, sch, _, _, _, _) -> Some sch
                | _ -> None) annot with
            | Some (([arg], phi, Fun (TCons (CNam "Cap", [a]), TCons (CNam "Bool", []))) as sch)
              when LatticeLogic.lattice_of a = LVar arg ->
              let expected = [Leq (LVar arg, Join (Const "A", Const "B"), Defs.dummy_loc)] in
              assert_bool
                (Printf.sprintf "outer_join_both (%s,%s): expected e <= A join B, got %s"
                   v1 v2 (pr_to_str pr_typscheme sch))
                (LatticeLogic.equiv_formula poset (lat_atoms phi) expected)
            | Some sch ->
              assert_failure (Printf.sprintf "outer_join_both (%s,%s): unexpected %s"
                                v1 v2 (pr_to_str pr_typscheme sch))
            | None -> assert_failure "missing outer_join_both")
          [("e1", "g1"); ("h1", "g1")];
        let _, annot_const = infer_source ~check:false {|
lattice A ≤ Top, B ≤ Top
datatype Cap : lattice
datacons CTop : Cap Top
external let make_cap_le_b : ∀e[e ≤ B]. Bool → Cap e = "fun _ -> CTop"
external let make_cap_b : ∀e[B ≤ e]. Bool → Cap e = "fun _ -> CTop"
let rec outer_join_const : ∀e[_]. Cap (e ⊔ A) → Bool = fun _ ->
  let rec h : ∀f[e ≤ f ∧ B ≤ f]. Cap e → Cap f = fun _ -> make_cap_b True in
  let _ = h (make_cap_le_b True) in True
|} in
        (match List.find_map (function
             | ILetRecVal (_, "outer_join_const", _, sch, _, _, _, _) -> Some sch
             | _ -> None) annot_const with
         | Some (([arg], phi, Fun (TCons (CNam "Cap", [a]), TCons (CNam "Bool", []))) as sch)
           when LatticeLogic.lattice_of a = LVar arg ->
           let expected = [
             Leq (Const "A", LVar arg, Defs.dummy_loc);
             Leq (LVar arg, Join (Const "A", Const "B"), Defs.dummy_loc);
           ] in
           assert_bool ("outer_join_const: got " ^ pr_to_str pr_typscheme sch)
             (LatticeLogic.equiv_formula poset (lat_atoms phi) expected)
         | Some sch -> assert_failure ("outer_join_const: unexpected " ^ pr_to_str pr_typscheme sch)
         | None -> assert_failure "missing outer_join_const");
        List.iter (fun (v1, v2, ret_top) ->
            let ret, body =
              if ret_top then "Cap ⊤", "h (make_cap_ge_a True)"
              else "Bool", "let _ = h (make_cap_ge_a True) in True" in
            let src = Printf.sprintf {|
lattice A ≤ Top, B ≤ Top
datatype Cap : lattice
datacons CTop : Cap Top
external let make_cap_ge_a : ∀e[A ≤ e]. Bool → Cap e = "fun _ -> CTop"
external let make_cap_b : ∀e[B ≤ e]. Bool → Cap e = "fun _ -> CTop"
let rec outer_meet : ∀%s, %s[_]. Cap (%s ⊓ %s) → %s = fun _ ->
  let rec h : ∀f[%s ≤ f ∧ B ≤ f]. Cap %s → Cap f = fun _ -> make_cap_b True in
  %s
|} v1 v2 v1 v2 ret v1 v1 body in
            let _, annot = infer_source ~check:false src in
            match List.find_map (function
                | ILetRecVal (_, "outer_meet", _, sch, _, _, _, _) -> Some sch
                | _ -> None) annot with
            | Some ([arg], [], Fun (TCons (CNam "Cap", [a]), r))
              when LatticeLogic.lattice_of a = LVar arg ->
              if ret_top then
                assert_bool "outer_meet returns Cap Top"
                  (match r with
                   | TCons (CNam "Cap", [rt]) -> LatticeLogic.lattice_of rt = Top
                   | _ -> false)
            | Some sch ->
              assert_failure
                (Printf.sprintf "outer_meet (%s,%s,top=%b): expected unrestricted, got %s"
                   v1 v2 ret_top (pr_to_str pr_typscheme sch))
            | None -> assert_failure "missing outer_meet")
          [("e1", "g1", false); ("h1", "g1", false);
           ("e1", "g1", true); ("h1", "g1", true)]);
      "#468: rigid written schemes, flexible _ marker, reports, scoping, and CLI" >:::
      (let id_src = "let id : ∀a. a → a = fun x -> True\n" in
       let id_flex = "let id : ∀a[_]. a → a = fun x -> True\n" in
       let unbox_src =
         "datatype Box : type\ndatacons B : ∀a. a ⟶ Box a\n\
          let unbox : ∀a, b. Box a → b = fun x -> match x with B y -> y\n" in
       let unbox_flex =
         "datatype Box : type\ndatacons B : ∀a. a ⟶ Box a\n\
          let unbox : ∀a, b[_]. Box a → b = fun x -> match x with B y -> y\n" in
       let zero_src = "let rec zero : ∀n. Integer n → Integer n = fun x -> 0\n" in
       let zero_flex = "let rec zero : ∀n[_]. Integer n → Integer n = fun x -> 0\n" in
       let bad_src =
         "let bad : ∀m, n, k[k = max (m, n)]. Integer m → Integer n → Integer k = fun a b -> a\n" in
       let bad_flex =
         "let bad : ∀m, n, k[k = max (m, n) ∧ _]. Integer m → Integer n → Integer k = fun a b -> a\n" in
       let bad_guarded =
         "let bad : ∀m, n, k[k = max (m, n)]. Integer m → Integer n → Integer k =\n\
         \  fun a b -> if b <= a then a else b\n" in
       let g_src =
         "datatype Phantom : int\n\
          external let mk : ∀k[k ≤ 5]. Integer 0 → Phantom k = \"fun _ -> Obj.magic 0\"\n\
          external let use : ∀i,k[i ≤ max(k, 3)]. Integer i → Phantom k → Bool = \"fun a _ -> true\"\n\
          let g : ∀n. Integer n → Bool = fun x ->\n\
         \  let rec loop : ∀i. Integer i → Bool = fun i -> use i (mk 0) in\n\
         \  loop x\n" in
       let g_flex_loop_only =
         "datatype Phantom : int\n\
          external let mk : ∀k[k ≤ 5]. Integer 0 → Phantom k = \"fun _ -> Obj.magic 0\"\n\
          external let use : ∀i,k[i ≤ max(k, 3)]. Integer i → Phantom k → Bool = \"fun a _ -> true\"\n\
          let g : ∀n. Integer n → Bool = fun x ->\n\
         \  let rec loop : ∀i[_]. Integer i → Bool = fun i -> use i (mk 0) in\n\
         \  loop x\n" in
       let g_flex_both =
         "datatype Phantom : int\n\
          external let mk : ∀k[k ≤ 5]. Integer 0 → Phantom k = \"fun _ -> Obj.magic 0\"\n\
          external let use : ∀i,k[i ≤ max(k, 3)]. Integer i → Phantom k → Bool = \"fun a _ -> true\"\n\
          let g : ∀n[_]. Integer n → Bool = fun x ->\n\
         \  let rec loop : ∀i[_]. Integer i → Bool = fun i -> use i (mk 0) in\n\
         \  loop x\n" in
       let pat_preamble =
         "datatype T : int\n\
          datacons A : ∀k[k = 0]. Integer k ⟶ T k\n\
          external let mk_zero_val : ∀k[k = 0]. T k = \"A 0\"\n" in
       let ord_preamble =
         "order Low ≤ High\n\
          datatype Lvl : order\n\
          external let need_high : ∀o[High ≤ o]. Lvl o → Bool = \"fun _ -> true\"\n" in
       let lat_preamble =
         "lattice A ≤ Top\n\
          datatype Cap : lattice\n\
          external let need_a : ∀e[A ≤ e]. Cap e → Bool = \"fun _ -> true\"\n" in
       let cap_var = function
         | Terms.TCons (Terms.CNam "Cap", [arg]) -> Terms.var_of_typ arg
         | _ -> None in
       let check_cap_leq_scheme ~label ~enclosing ~in_scope ((i_vs, i_phi, i_ty) as sch) =
         let g_in = match i_vs with
           | [g] -> g
           | _ -> assert_failure (label ^ ": expected single binder in "
                                  ^ Terms.pr_to_str Terms.pr_typscheme sch) in
         assert_bool (label ^ ": binder must differ from enclosing " ^ Defs.var_str enclosing)
           (g_in <> enclosing);
         (match i_ty with
          | Terms.Fun (a, r) when cap_var a = Some g_in && cap_var r = Some g_in -> ()
          | _ -> assert_failure (label ^ ": unexpected arrow "
                                 ^ Terms.pr_to_str Terms.pr_typscheme sch));
         let has_leq = List.exists (function
             | Terms.A (Terms.Lattice_atom (LatticeDefs.Leq (LatticeDefs.LVar l, LatticeDefs.LVar r, _))) ->
               l = g_in && r = enclosing
             | _ -> false) i_phi in
         assert_bool (label ^ ": expected guard " ^ Defs.var_str g_in ^ " ≤ " ^ Defs.var_str enclosing
                      ^ " in " ^ Terms.pr_to_str Terms.pr_typscheme sch) has_leq;
         let unbound, _ = Terms.letrec_scope ~in_scope sch in
         assert_bool (label ^ ": expected zero lr_witnesses") (Defs.VarSet.is_empty unbound);
         g_in in
       let check_542_outer_inner ~guard_suffix =
         let src =
           Printf.sprintf
             "lattice A, B\n\
              datatype Cap : lattice\n\
              let rec outer : ∀e[e <= A]. Cap e → Cap e =\n\
             \  fun x -> let rec inner : ∀f[f <= e%s]. Cap f → Cap f = fun y -> y in x\n"
             guard_suffix in
         let _, annot = infer_source src in
         InvarGenT.check_annotated annot;
         let e_out, g_in = match List.find_map (function
             | Terms.ILetRecVal (_, "outer",
                                 Terms.Lam (_, [(_, _, Terms.Letrec (_, (inner_sch, _, _),
                                                                     "inner", _, _, _))], _),
                                 ([e_out], _, _), _, _, _, _) ->
               Some (e_out, inner_sch)
             | _ -> None) annot with
           | Some (e_out, inner_sch) ->
             let g_in = check_cap_leq_scheme ~label:"inner" ~enclosing:e_out
                 ~in_scope:(fun v -> v = e_out) inner_sch in
             e_out, g_in
           | None -> assert_failure "unexpected AST shape for outer/inner" in
         let rendered =
           compile_exported_ml ~funtys:true ~lettys:true ~ocamlc_flags:"-w -25-26" annot in
         let expected_guard =
           Printf.sprintf "type %s [%s ≤ %s]."
             (Defs.var_str g_in) (Defs.var_str g_in) (Defs.var_str e_out) in
         assert_bool ("missing well-scoped inner guard " ^ expected_guard ^ " in:\n" ^ rendered)
           (contains rendered expected_guard);
         assert_bool ("_ leaked into .ml:\n" ^ rendered) (not (contains rendered "∧ _")) in
       [
         "on_written_schemes:ignore still refuses invalid rigid schemes" >:: (fun () ->
           List.iter (fun (name, src) ->
               match infer_source ~check:false
                       ~on_written_schemes:ignore src with
               | _ ->
                 assert_failure ("expected rigid refusal for " ^ name ^
                                 " even with ~on_written_schemes:ignore and ~check:false")
               | exception (Terms.NoAnswer _ | Terms.Contradiction _) -> ())
             [
               "id", id_src;
               "unbox", unbox_src;
               "zero", zero_src;
               "bad", bad_src;
               "g", g_src;
             ]);
         "rigid by default on InvarGenT.infer, Infer.infer_prog, and process_file" >:: (fun () ->
           let check_default_refuses label fn =
             match fn () with
             | _ -> assert_failure ("expected " ^ label ^ " to refuse zero_src by default")
             | exception Defs.Report_toplevel (msg, Some _) ->
               assert_bool msg (contains msg "n = 0")
             | exception Defs.Report_toplevel (msg, None) ->
               assert_failure ("expected located refusal for " ^ label ^ ":\n" ^ msg) in
           check_default_refuses "InvarGenT.infer" (fun () ->
               Terms.reset_state ();
               Infer.reset_state ();
               let prog = InvarGenT.parse (Lexing.from_string zero_src) in
               InvarGenT.infer (Infer.normalize_program prog));
           check_default_refuses "Infer.infer_prog" (fun () ->
               Terms.reset_state ();
               Infer.reset_state ();
               let prog = InvarGenT.parse (Lexing.from_string zero_src) in
               Infer.infer_prog InvarGenT.solver (Infer.normalize_program prog));
           let cli_src = Filename.temp_file "invargent_rigid_default_" ".gadt" in
           let cli_base = Filename.chop_suffix cli_src ".gadt" in
           Fun.protect ~finally:(fun () ->
               List.iter (fun ext -> remove_if_exists (cli_base ^ ext))
                 [".gadt"; ".gadti"; ".ml"; ".cmi"; ".cmo"]) (fun () ->
               write_text_file cli_src zero_src;
               check_default_refuses "InvarGenT.process_file" (fun () ->
                   Terms.reset_state ();
                   Infer.reset_state ();
                   InvarGenT.process_file ~do_sig:false ~do_ml:false ~verif_ml:false cli_src)));
         "refuses id" >:: (fun () ->
           assert_rigid_refuses ~expected_name:"id" ~expected_atom:"a = Bool" id_src);
         "refuses implicit toplevel binder keeping written name" >:: (fun () ->
           assert_rigid_refuses ~expected_name:"id" ~expected_atom:"b = Bool"
             "let id : b → b = fun x -> True\n");
         "refuses unbox" >:: (fun () ->
           assert_rigid_refuses ~expected_name:"unbox" ~expected_atom:"a = b" unbox_src);
         "refuses zero" >:: (fun () ->
           assert_rigid_refuses ~expected_name:"zero" ~expected_atom:"n = 0" zero_src);
         "refuses bad" >:: (fun () ->
           assert_rigid_refuses ~expected_name:"bad" ~expected_atom:"n ≤ m" bad_src);
         "refuses g at inner loop" >:: (fun () ->
           assert_rigid_refuses ~line:5 ~expected_name:"loop" ~expected_atom:"i ≤ 5" g_src);
         "refuses g when only loop is flexible" >:: (fun () ->
           assert_rigid_refuses ~line:4 ~expected_name:"g" ~expected_atom:"n ≤ 5" g_flex_loop_only);
         "refuses type specialization exposing bounded index with explicit binder" >:: (fun () ->
           let src =
             "external let need : ∀y[0 ≤ y]. Num y → Bool = \"fun _ -> true\"\n\
              let f : ∀a. a → Bool = fun x -> need x\n" in
           let seen = ref [] in
           (match infer_source
                    ~on_written_schemes:(fun vs -> seen := !seen @ vs) src with
            | _ ->
              assert_failure "expected rigid refusal for f even when callback returns unit"
            | exception (Terms.NoAnswer _ | Terms.Contradiction _) -> ());
           (match !seen with
            | [{ Contract.name = "f"; outcome = Contract.Strengthened ([w], atoms); _ }] ->
              let formatted = Contract.format_strengthened [w] atoms in
              let wn = Defs.var_str w in
              assert_equal ~msg:("expected 2 linked atoms in " ^ formatted)
                ~printer:string_of_int 2 (List.length atoms);
              assert_bool ("expected explicit binder in " ^ formatted)
                (contains formatted ("∃" ^ wn ^ "."));
              assert_bool ("expected a = (Num " ^ wn ^ ") in " ^ formatted)
                (contains formatted ("a = (Num " ^ wn ^ ")"));
              assert_bool ("expected 0 ≤ " ^ wn ^ " in " ^ formatted)
                (contains formatted ("0 ≤ " ^ wn))
            | _ -> assert_failure "expected single Strengthened verdict with linked witness for f");
           match infer_source src with
           | _ -> assert_failure "expected rigid-scheme refusal for f"
           | exception Defs.Report_toplevel (msg, Some _) ->
             assert_bool ("expected explicit binder in:\n" ^ msg) (contains msg "∃")
           | exception Defs.Report_toplevel (msg, None) ->
             assert_failure ("expected located error for f:\n" ^ msg));
         "flexible twins pass by default and leak no _" >:: (fun () ->
           List.iter (fun (name, expected, src) ->
               let sigs, annot = infer_source src in
               let actual = Terms.pr_to_str Terms.pr_typscheme (List.assoc name sigs) in
               assert_bool (Printf.sprintf "flex %s: expected %s, got %s" name expected actual)
                 (equal_signature_tokens expected actual);
               let sig_text = Terms.pr_to_str Terms.pr_signature annot in
               assert_bool ("_ leaked into .gadti for " ^ name ^ ":\n" ^ sig_text)
                 (not (contains sig_text "_"));
               let ml_text = Terms.pr_to_str (OCaml.pr_ml ~funtys:false ~lettys:false) annot in
               assert_bool ("_ leaked into .ml for " ^ name ^ ":\n" ^ ml_text)
                 (not (contains ml_text "∧ _"));
               check_and_run annot)
             [
               "id", "Bool → Bool", id_flex;
               "unbox", "∀a. Box a → a", unbox_flex;
               "zero", "Integer 0 → Integer 0", zero_flex;
               "bad", "∀k, n[k ≤ n]. Integer n → Integer k → Integer n", bad_flex;
               "g", "∀n[n ≤ 5]. Integer n → Bool", g_flex_both;
             ]);
         "callback ordering is innermost first" >:: (fun () ->
           let recorded = ref [] in
           (match infer_source
                    ~on_written_schemes:(fun vs -> recorded := !recorded @ vs) g_src with
            | _ ->
              assert_failure "expected rigid refusal for g even when callback returns unit"
            | exception (Terms.NoAnswer _ | Terms.Contradiction _) -> ());
           match !recorded with
           | [v_loop; v_g] ->
             assert_equal ~printer:Fun.id "loop" v_loop.Contract.name;
             assert_bool "loop should be local" v_loop.Contract.local;
             assert_equal ~printer:Fun.id "g" v_g.Contract.name;
             assert_bool "g should be toplevel" (not v_g.Contract.local)
           | vs ->
             assert_failure (Printf.sprintf "expected 2 verdicts for g, got %d" (List.length vs)));
         "positive neighbours and output invariance" >:: (fun () ->
           assert_rigid_refuses ~expected_name:"bad" ~expected_atom:"n ≤ m" bad_src;
           let _, annot_ok = infer_source bad_guarded in
           check_and_run annot_ok;
           let eq_neighbours = {|
let eq_zero : ∀n[n = 0]. Integer n → Integer n = fun x -> 0
let eq_ty : ∀a, b[a = b]. a → b = fun x -> x
let eq_shift : ∀m, n[m = n + 1]. Integer m → Integer n = fun x -> x + (-1)
|} in
           let _, annot_plain = infer_source ~on_written_schemes:ignore eq_neighbours in
           let _, annot_obs = infer_source eq_neighbours in
           assert_equal ~printer:Fun.id
             (Terms.pr_to_str Terms.pr_signature annot_plain)
             (Terms.pr_to_str Terms.pr_signature annot_obs);
           assert_equal ~printer:Fun.id
             (Terms.pr_to_str (OCaml.pr_ml ~funtys:false ~lettys:false) annot_plain)
             (Terms.pr_to_str (OCaml.pr_ml ~funtys:false ~lettys:false) annot_obs));
         "#129 guard-only k preserved under rigid check" >:: (fun () ->
           let src_129 =
             "external let need : ∀n[n ≤ 0]. Integer n → Bool = \"fun _ -> true\"\n\
              let rec f : ∀n,k[n ≤ k ∧ k ≤ 0]. Integer n → Bool = fun s -> need s\n\
              let at_boundary = f 0\n" in
           let v_129 = ref [] in
           let _, annot_129 =
             infer_source
               ~on_written_schemes:(fun vs -> v_129 := !v_129 @ vs; Contract.refuse vs)
               src_129 in
           InvarGenT.check_annotated annot_129;
           assert_bool "expected Satisfied verdict for #129 f"
             (List.exists (fun v ->
                  v.Contract.name = "f" && v.Contract.outcome = Contract.Satisfied) !v_129));
         "refuses same-name local shadowing" >:: (fun () ->
           let shadow_src =
             "external let need_nonneg : ∀n[0 ≤ n]. Integer n → Integer n = \"fun x -> x\"\n\
              let f : ∀n[0 ≤ n]. Integer n → Integer n = fun x ->\n\
             \  let rec g : ∀n. Integer n → Integer n = fun y -> need_nonneg y in\n\
             \  let _ = g x in x\n" in
           assert_rigid_refuses ~line:3 ~expected_name:"g" ~expected_atom:"0 ≤ n" shadow_src);
         "refuses test-scope leakage from outer definition" >:: (fun () ->
           let test_scope_src =
             "external let need_nonneg : ∀n[0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n\
              let rec f : ∀n[0 ≤ n]. Integer n → Bool = fun x -> need_nonneg x\n\
              test (let rec h : ∀n. Integer n → Bool = fun y -> need_nonneg y in h 0)\n" in
           assert_rigid_refuses ~line:3 ~expected_name:"h" ~expected_atom:"0 ≤ n" test_scope_src);
         "local branch facts discharge outer variable and still refuse inner binder" >:: (fun () ->
           let branch_ok =
             "external let need_nonneg : ∀n[0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n\
              let f : ∀n. Integer n → Bool = fun x ->\n\
             \  if 0 <= x then\n\
             \    let rec h : ∀i. Integer i → Bool = fun _ -> need_nonneg x in\n\
             \    h 0\n\
             \  else False\n" in
           let _, annot_br = infer_source branch_ok in
           check_and_run annot_br;
           let branch_bad =
             "external let need_nonneg : ∀n[0 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n\
              let f : ∀n. Integer n → Bool = fun x ->\n\
             \  if 0 <= x then\n\
             \    let rec h : ∀i. Integer i → Bool = fun y -> need_nonneg y in\n\
             \    h x\n\
             \  else False\n" in
           assert_rigid_refuses ~line:4 ~expected_name:"h" ~expected_atom:"0 ≤ i" branch_bad);
         "nested local shadowing preserves guard-only binder images and GADT refinement" >:: (fun () ->
           let nested_shadow_src =
             "external let need : ∀n[n ≤ 0]. Integer n → Bool = \"fun _ -> true\"\n\
              let f = fun x ->\n\
             \  let rec g : ∀n, k[n ≤ k ∧ k ≤ 0]. Integer n → Bool = fun a ->\n\
             \    let rec h : ∀n, k[n ≤ k ∧ k ≤ 0]. Integer n → Bool = fun b -> need b in\n\
             \    h a\n\
             \  in g x\n" in
           let _, annot_nested_shadow = infer_source nested_shadow_src in
           check_and_run annot_nested_shadow;
           let gadt_local_src =
             "datatype Tag : type\n\
              datacons BoolTag : Tag Bool\n\
              let f : ∀a. Tag a → a → a = fun t x ->\n\
             \  match t with\n\
             \  | BoolTag ->\n\
             \    let rec h : a → a = fun y -> if y then False else True in\n\
             \    h x\n" in
           let _, annot_gadt_local = infer_source gadt_local_src in
           check_and_run annot_gadt_local;
           (* Flexible outer scheme exposing a fresh index witness passes the
              renamed witness into nested rigid local checks (#468 round 2). *)
           let flex_outer_local_src =
             "external let need : ∀y[0 ≤ y]. Num y → Bool = \"fun _ -> true\"\n\
              let f : ∀a[_]. a → Bool = fun x ->\n\
             \  let rec g : a → a = fun y -> y in\n\
             \  need (g x)\n" in
           let _, annot_flex_outer = infer_source flex_outer_local_src in
           check_and_run annot_flex_outer);
         "refuses pattern let narrowing and accepts flexible, exact, and packed twins" >:: (fun () ->
           assert_rigid_refuses ~expected_name:"n" ~expected_atom:"k = 0"
             (pat_preamble ^ "let A n : ∀k[k ≤ 0]. T k = mk_zero_val\n");
           let _, annot_pat_flex =
             infer_source (pat_preamble ^ "let A n : ∀k[k ≤ 0 ∧ _]. T k = mk_zero_val\n") in
           check_and_run annot_pat_flex;
           let _, annot_pat_exact =
             infer_source (pat_preamble ^ "let A n : ∀k[k = 0]. T k = mk_zero_val\n") in
           check_and_run annot_pat_exact;
           let pat_packed =
             "datatype Pack\n\
              datacons Mk : ∀n[0 ≤ n]. Integer n ⟶ Pack\n\
              let Mk x : Pack = Mk 1\n" in
           let _, annot_packed = infer_source pat_packed in
           check_and_run annot_packed);
         "refuses order strengthening and accepts flexible/exact twins" >:: (fun () ->
           assert_rigid_refuses ~expected_name:"f" ~expected_atom:"High ≤ o"
             (ord_preamble ^ "let f : ∀o. Lvl o → Bool = fun x -> need_high x\n");
           ignore (infer_source
                     (ord_preamble ^ "let f : ∀o[_]. Lvl o → Bool = fun x -> need_high x\n"));
           ignore (infer_source
                     (ord_preamble ^ "let f : ∀o[High ≤ o]. Lvl o → Bool = fun x -> need_high x\n")));
         "refuses lattice strengthening and accepts flexible/exact twins" >:: (fun () ->
           assert_rigid_refuses ~expected_name:"f" ~expected_atom:"A ≤ e"
             (lat_preamble ^ "let f : ∀e. Cap e → Bool = fun x -> need_a x\n");
           ignore (infer_source
                     (lat_preamble ^ "let f : ∀e[_]. Cap e → Bool = fun x -> need_a x\n"));
           ignore (infer_source
                     (lat_preamble ^ "let f : ∀e[A ≤ e]. Cap e → Bool = fun x -> need_a x\n")));
         "#542: rigid local let rec keeps enclosing lattice binder" >:: (fun () ->
           check_542_outer_inner ~guard_suffix:"");
         "#542: flexible local let rec exports well-scoped enclosing lattice binder" >:: (fun () ->
           check_542_outer_inner ~guard_suffix:" ∧ _");
         "#542: called local let rec checks without unwitnessed lr_witnesses" >:: (fun () ->
           let called_src =
             "lattice A, B\n\
              datatype Cap : lattice\n\
              let rec outer : ∀e[e <= A]. Cap e → Cap e =\n\
             \  fun x -> let rec inner : ∀f[f <= e]. Cap f → Cap f = fun y -> y in inner x\n" in
           let _, annot = infer_source called_src in
           check_and_run annot;
           match List.find_map (function
               | Terms.ILetRecVal (_, "outer",
                                   Terms.Lam (_, [(_, _, Terms.Letrec (_, (in_sch, _, _), "inner", _, _, _))], _),
                                   ([e_out], _, _), _, _, _, _) ->
                 Some (e_out, in_sch)
               | _ -> None) annot with
           | Some (e_out, in_sch) ->
             ignore (check_cap_leq_scheme ~label:"called inner" ~enclosing:e_out
                       ~in_scope:(fun v -> v = e_out) in_sch)
           | None -> assert_failure "unexpected AST shape for called outer/inner");
         "#542: three-level nested local let rec links mid to outer and inner to mid" >:: (fun () ->
           let nested3_src =
             "lattice A, B\n\
              datatype Cap : lattice\n\
              let rec outer : ∀e[e <= A]. Cap e → Cap e =\n\
             \  fun x ->\n\
             \    let rec mid : ∀f[f <= e]. Cap f → Cap f =\n\
             \      fun y ->\n\
             \        let rec inner : ∀g[g <= f]. Cap g → Cap g = fun z -> z in y in\n\
             \    x\n" in
           let _, annot = infer_source nested3_src in
           check_and_run annot;
           match List.find_map (function
               | Terms.ILetRecVal (_, "outer",
                                   Terms.Lam (_, [(_, _, Terms.Letrec (_, (mid_sch, _, _), "mid",
                                     Terms.Lam (_, [(_, _, Terms.Letrec (_, (in_sch, _, _), "inner", _, _, _))], _),
                                     _, _))], _),
                                   ([e_out], _, _), _, _, _, _) ->
                 Some (e_out, mid_sch, in_sch)
               | _ -> None) annot with
           | Some (e_out, mid_sch, in_sch) ->
             let g_mid = check_cap_leq_scheme ~label:"mid" ~enclosing:e_out
                 ~in_scope:(fun v -> v = e_out) mid_sch in
             let h_in = check_cap_leq_scheme ~label:"inner" ~enclosing:g_mid
                 ~in_scope:(fun v -> v = e_out || v = g_mid) in_sch in
             assert_bool "inner binder must differ from outer binder" (h_in <> e_out)
           | None -> assert_failure "unexpected AST shape for 3-level nesting");
         "#542: non-recursive toplevel let keeps enclosing lattice binder" >:: (fun () ->
           let nonrec_src =
             "lattice A, B\n\
              datatype Cap : lattice\n\
              let outer : ∀e[e <= A]. Cap e → Cap e =\n\
             \  fun x -> let rec inner : ∀f[f <= e]. Cap f → Cap f = fun y -> y in x\n" in
           check_and_run (snd (infer_source nonrec_src)));
         "#542: order local let rec keeps enclosing variable bound" >:: (fun () ->
           let ord_var_src =
             "order Low <= High\n\
              datatype Lvl : order\n\
              let rec outer_o : ∀o[o <= High]. Lvl o → Lvl o =\n\
             \  fun x -> let rec inner_o : ∀p[p <= o]. Lvl p → Lvl p = fun y -> y in x\n" in
           let _, annot_o = infer_source ord_var_src in
           check_and_run annot_o;
           match List.find_map (function
               | Terms.ILetRecVal (_, "outer_o",
                                   Terms.Lam (_, [(_, _, Terms.Letrec (_, ((io_vs, io_phi, _) as io_sch, _, _),
                                                                       "inner_o", _, _, _))], _),
                                   ([o_out], _, _), _, _, _, _) ->
                 Some (o_out, io_vs, io_phi, io_sch)
               | _ -> None) annot_o with
           | Some (o_out, [p_in], io_phi, io_sch) when p_in <> o_out ->
             let has_ord_leq = List.exists (function
                 | Terms.A (Terms.Order_atom (OrderDefs.Leq (OrderDefs.OVar l, OrderDefs.OVar r, _))) ->
                   l = p_in && r = o_out
                 | _ -> false) io_phi in
             assert_bool ("expected inner_o guard " ^ Defs.var_str p_in ^ " ≤ " ^ Defs.var_str o_out
                          ^ " in " ^ Terms.pr_to_str Terms.pr_typscheme io_sch) has_ord_leq;
             let unbound, _ = Terms.letrec_scope ~in_scope:(fun v -> v = o_out) io_sch in
             assert_bool "expected zero lr_witnesses for inner_o" (Defs.VarSet.is_empty unbound)
           | _ -> assert_failure "unexpected AST shape for outer_o/inner_o");
         "#542: order local let rec substitutes constant equality bound" >:: (fun () ->
           let ord_const_src =
             "order Low <= High\n\
              datatype Lvl : order\n\
              let rec outer_c : ∀o[o = High]. Lvl o → Lvl o =\n\
             \  fun x -> let rec inner_c : ∀p[p <= o]. Lvl p → Lvl p = fun y -> y in x\n" in
           let _, annot_c = infer_source ord_const_src in
           check_and_run annot_c;
           let rendered_c =
             compile_exported_ml ~funtys:true ~lettys:true ~ocamlc_flags:"-w -25-26" annot_c in
           match List.find_map (function
               | Terms.ILetRecVal (_, "outer_c",
                                   Terms.Lam (_, [(_, _, Terms.Letrec (_, ((ic_vs, ic_phi, _) as ic_sch, _, _),
                                                                       "inner_c", _, _, _))], _),
                                   ([], _, _), _, _, _, _) ->
                 Some (ic_vs, ic_phi, ic_sch)
               | _ -> None) annot_c with
           | Some ([p_in], ic_phi, ic_sch) ->
             let has_const_bound = List.exists (function
                 | Terms.A (Terms.Order_atom (OrderDefs.Leq (OrderDefs.OVar v, OrderDefs.Const "High", _))) ->
                   v = p_in
                 | _ -> false) ic_phi in
             assert_bool ("expected inner_c guard " ^ Defs.var_str p_in ^ " ≤ High in "
                          ^ Terms.pr_to_str Terms.pr_typscheme ic_sch) has_const_bound;
             let unbound, _ = Terms.letrec_scope ~in_scope:(fun _ -> false) ic_sch in
             assert_bool "expected zero lr_witnesses for inner_c" (Defs.VarSet.is_empty unbound);
             let expected_ic =
               Printf.sprintf "let rec inner_c : (*type %s [%s ≤ High].*)"
                 (Defs.var_str p_in) (Defs.var_str p_in) in
             assert_bool ("missing inner_c annotation " ^ expected_ic ^ " in:\n" ^ rendered_c)
               (contains rendered_c expected_ic)
           | _ -> assert_failure "unexpected AST shape for outer_c/inner_c");
         "#542: multi-variable equality with shadowed local binder" >:: (fun () ->
           let shadow_eq_src =
             "lattice A, B\n\
              datatype Cap : lattice\n\
              let rec outer : ∀e, f[e = f ∧ e <= A]. Cap e → Cap f → Cap e =\n\
             \  fun x y -> let rec inner : ∀f[f <= e]. Cap f → Cap f = fun z -> z in x\n" in
           check_and_run (snd (infer_source shadow_eq_src)));
         "#542: inferred local let rec preserves outer lattice variable" >:: (fun () ->
           let inferred_local_src =
             "lattice A, B\n\
              datatype Cap : lattice\n\
              let rec outer : ∀e[e <= A]. Cap e → Cap e =\n\
             \  fun x -> let rec inner = fun y -> let _ = y in x in inner True\n" in
           check_and_run (snd (infer_source inferred_local_src)));
         "#542: rigid refusal preservation on genuinely too-weak local scheme" >:: (fun () ->
           let neg_rigid_src =
             "lattice A ≤ Top, B ≤ Top\n\
              datatype Cap : lattice\n\
              external let need_a : ∀e[A <= e]. Cap e → Cap e = \"fun x -> x\"\n\
              let rec outer : ∀e[e <= Top]. Cap e → Cap e =\n\
             \  fun x -> let rec inner : ∀f[f <= e]. Cap f → Cap f = fun y -> need_a y in x\n" in
           assert_rigid_refuses ~line:5 ~expected_name:"inner" ~expected_atom:"A ≤ f" neg_rigid_src;
           let seen = ref [] in
           (match infer_source ~on_written_schemes:(fun vs -> seen := !seen @ vs) neg_rigid_src with
            | _ ->
              assert_failure "expected refusal for invalid local rigid scheme even when observer returns ()"
            | exception (Terms.NoAnswer _ | Terms.Contradiction _) -> ());
           match List.find_opt (fun v -> v.Contract.name = "inner") !seen with
           | Some { Contract.outcome = Contract.Strengthened (_, [Terms.A (Terms.Lattice_atom
               (LatticeDefs.Leq (LatticeDefs.Const "A", LatticeDefs.LVar v, _)))]); _ }
             when Defs.var_str v = "f" -> ()
           | _ -> assert_failure "expected inner to report only missing atom A ≤ f");
         "#595: constant equality across a local call" >:::
         (let lattice outer inner =
            Printf.sprintf
              "lattice A, B\n\
               datatype Cap : lattice\n\
               external let need_a : ∀e[A ≤ e]. Cap e → Bool = \"fun _ -> true\"\n\
               let rec outer : ∀e[%s]. Cap e → Cap e = fun x ->\n\
              \  let rec inner : ∀f[%s]. Cap f → Cap f = fun y -> let _ = need_a y in y in x\n"
              outer inner in
          let refuses inner outer src =
            let missing = ref [] in
            let on_written_schemes vs =
              missing := List.filter_map (fun v ->
                  match v.Contract.outcome with
                  | Contract.Strengthened (ws, atoms) ->
                    Some (v.name, Contract.format_strengthened ws atoms)
                  | _ -> None) vs;
              Contract.refuse vs in
            match infer_source ~on_written_schemes src with
            | _ -> assert_failure "expected rigid contract refusal"
            | exception Defs.Report_toplevel (msg, _) ->
              assert_equal ~msg ["inner", inner; "outer", outer] !missing;
              List.iter (fun (_, atom) -> assert_bool msg (contains msg atom)) !missing in
          let accepts src =
            let sigs, annot = infer_source src in
            let actual = Terms.pr_to_str Terms.pr_typscheme (List.assoc "outer" sigs) in
            assert_bool actual (equal_signature_tokens "Cap A → Cap A" actual);
            check_and_run annot in
          [
            "rigid lattice reports both missing equalities" >:: (fun () ->
              refuses "f = A" "e = A" (lattice "e ≤ A" "f ≤ e"));
            "rigid order reports both missing equalities" >:: (fun () ->
              refuses "p = High" "o = High"
                (ord_preamble ^
                 "let rec outer : ∀o[o ≤ High]. Lvl o → Lvl o = fun x ->\n\
                 \  let rec inner : ∀p[p ≤ o]. Lvl p → Lvl p = fun y -> let _ = need_high y in y in x\n"));
            "flexible lattice specializes" >:: (fun () ->
              accepts (lattice "e ≤ A ∧ _" "f ≤ e ∧ _"));
            "exact rigid lattice checks" >:: (fun () ->
              accepts (lattice "e = A" "f = e"));
          ]);
         "source printer round-trip preserves flexible bit" >:: (fun () ->
           let roundtrip_src =
             "let f : ∀a[_]. a → a = fun x -> x\n\
              let rec g : ∀n[0 ≤ n ∧ _]. Integer n → Integer n = fun x ->\n\
             \  let rec h : ∀[_]. Integer n → Integer n = fun y -> y in\n\
             \  h x\n" in
           let print_prog s =
             Terms.reset_state ();
             Format.asprintf "%a" Terms.pr_program (InvarGenT.parse (Lexing.from_string s)) in
           let printed = print_prog roundtrip_src in
           assert_bool printed (contains printed "∀a[_]");
           assert_bool printed (contains printed "0 ≤ n ∧ _");
           assert_bool printed (contains printed "∀[_]");
           assert_equal ~printer:Fun.id printed (print_prog printed);
           Terms.reset_state ();
           match InvarGenT.parse (Lexing.from_string printed) with
           | [Terms.LetVal (_, _, _, Some { flexible = true; _ }, _);
              Terms.LetRecVal (_, _, Terms.Lam (_, [(_, _, Terms.Letrec (_, Some { flexible = true; _ }, "h", _, _, _))], _),
                               Some { flexible = true; _ }, _, _)] -> ()
           | _ -> assert_failure ("round-trip lost flexible bit:\n" ^ printed));
         "gauss refused without _ and matches .gadti.target with _" >:: (fun () ->
           let gauss_base = example_path "liquid_gauss_harder_annotated_inplace" in
           let gauss_src = input_file (gauss_base ^ ".gadt") in
           let gauss_target = input_file (gauss_base ^ ".gadti.target") in
           let gauss_rigid = replace_all gauss_src
               ~sub:"let gauss : ∀n1, n2[_]. Matrix (n1, n2) → ()"
               ~by:"let gauss : ∀n1, n2. Matrix (n1, n2) → ()" in
           assert_bool "expected flexible gauss signature in fixture" (gauss_rigid <> gauss_src);
           assert_rigid_refuses ~expected_name:"gauss" ~expected_atom:"1 ≤ n1" gauss_rigid;
           let tmp_gadt = Filename.temp_file "invargent_gauss_flex_" ".gadt" in
           let tmp_base = Filename.chop_suffix tmp_gadt ".gadt" in
           Fun.protect ~finally:(fun () ->
               List.iter (fun ext -> remove_if_exists (tmp_base ^ ext))
                 [".gadt"; ".gadti"; ".ml"; ".cmi"; ".cmo"]) (fun () ->
               write_text_file tmp_gadt gauss_src;
               Terms.reset_state ();
               Infer.reset_state ();
               ignore (InvarGenT.process_file
                         ~do_sig:true ~do_ml:false ~verif_ml:false tmp_gadt);
               assert_equal ~printer:Fun.id gauss_target (input_file (tmp_base ^ ".gadti"))));
         "symbolic_floor_hint refused without _ and matches .gadti.target with _" >:: (fun () ->
           let climb_base = example_path "symbolic_floor_hint" in
           let climb_src = input_file (climb_base ^ ".gadt") in
           let climb_target = input_file (climb_base ^ ".gadti.target") in
           let climb_rigid = replace_all climb_src
               ~sub:"∀i,k,j,m [k≤1 ∧ i≤max(0,k) ∧ i≤max(0,-j+m+20) ∧ _]."
               ~by:"∀i,k,j,m [k≤1 ∧ i≤max(0,k) ∧ i≤max(0,-j+m+20)]." in
           assert_bool "expected flexible climb signature in fixture" (climb_rigid <> climb_src);
           assert_rigid_refuses ~expected_name:"climb" ~expected_atom:"0 ≤ i" climb_rigid;
           let tmp_gadt = Filename.temp_file "invargent_climb_flex_" ".gadt" in
           let tmp_base = Filename.chop_suffix tmp_gadt ".gadt" in
           Fun.protect ~finally:(fun () ->
               List.iter (fun ext -> remove_if_exists (tmp_base ^ ext))
                 [".gadt"; ".gadti"; ".ml"; ".cmi"; ".cmo"]) (fun () ->
               write_text_file tmp_gadt climb_src;
               Terms.reset_state ();
               Infer.reset_state ();
               ignore (InvarGenT.process_file
                         ~do_sig:true ~do_ml:false ~verif_ml:false tmp_gadt);
               let flex_sig = input_file (tmp_base ^ ".gadti") in
               assert_equal ~cmp:equal_signature_tokens ~printer:Fun.id climb_target flex_sig;
               write_text_file tmp_gadt climb_rigid;
               Terms.reset_state ();
               Infer.reset_state ();
               match InvarGenT.process_file
                       ~do_sig:false ~do_ml:false ~verif_ml:false
                       ~on_written_schemes:ignore tmp_gadt with
               | _ -> assert_failure "expected refusal for rigid climb even with ignore"
               | exception (Terms.NoAnswer _ | Terms.Contradiction _) -> ()));
         "rigid solving without χ accepts outer_lat and global_const_rigid and pins ablation refusals (#349)" >:: (fun () ->
           let outer_lat_rigid = {|
lattice A ≤ Top, B ≤ Top
datatype Cap : lattice
datacons CTop : Cap Top
external let make_cap_ab : ∀e[A ≤ e ∧ B ≤ e]. Bool → Cap e = "fun _ -> CTop"
let rec outer_lat : ∀e[A ≤ e]. Cap e → Bool = fun x ->
  let rec h : ∀f[e ≤ f ∧ B ≤ f]. Cap e → Cap f = fun _ -> make_cap_ab True in
  let _ = h x in True
|} in
           let poset =
             match LatticeDefs.build_poset [["A"; "Top"]; ["B"; "Top"]] with
             | Ok p -> p
             | Error msg -> assert_failure msg in
           let loc = Defs.dummy_loc in
           let ve = Defs.VNam (Defs.Lattice_sort, "e") in
           let vf = Defs.VNam (Defs.Lattice_sort, "f") in
           (* #541: native lattice abduction keeps local existential bounds
              instead of over-strengthening outer_lat with B ≤ e. *)
           let sigs_ol, annot_ol = infer_source outer_lat_rigid in
           check_and_run annot_ol;
           let actual_ol =
             Terms.pr_to_str Terms.pr_typscheme (List.assoc "outer_lat" sigs_ol) in
           assert_bool
             ("expected outer_lat at ∀e[A ≤ e]. Cap e → Bool, got: " ^ actual_ol)
             (equal_signature_tokens "∀e[A ≤ e]. Cap e → Bool" actual_ol);
           (match uses_for "h" annot_ol with
            | [(_, ([{ Terms.wdef = Terms.WEq (Terms.Alien (Terms.Lattice_term wt)); _ }], refs))] ->
              let sb =
                List.fold_left (fun acc (ph, r) ->
                    match r with
                    | Terms.WScope _ -> Defs.VarMap.add ph (LatticeDefs.LVar ve, loc) acc
                    | Terms.WScheme _ | Terms.WOpened _ -> acc)
                  Defs.VarMap.empty refs in
              let wt = LatticeDefs.lsubst_term sb wt in
              let expected_join = LatticeDefs.Join (LatticeDefs.LVar ve, LatticeDefs.Const "B") in
              assert_bool
                (Format.asprintf "expected h witness equivalent to e ⊔ B, got %a"
                   LatticeDefs.pr_term wt)
                (LatticeLogic.equiv_formula poset
                   [LatticeDefs.Eq (LatticeDefs.LVar vf, wt, loc)]
                   [LatticeDefs.Eq (LatticeDefs.LVar vf, expected_join, loc)])
            | _ -> assert_failure "expected single lattice call witness for h in outer_lat");
           (* Certify in-tree that [h]'s precondition has a single-term lattice
              witness [f] under [A ≤ e] alone (no [B ≤ e] needed). *)
           let lleq a b = LatticeDefs.Leq (a, b, loc) in
           let prem = [lleq (LatticeDefs.Const "A") (LatticeDefs.LVar ve)] in
           let req = [
             lleq (LatticeDefs.LVar ve) (LatticeDefs.LVar vf);
             lleq (LatticeDefs.Const "B") (LatticeDefs.LVar vf);
           ] in
           (match SearchConfig.find_lattice_witness ~poset ~premise:prem
                    ~scope:(Defs.VarSet.singleton ve) ~hidden:[vf] req with
            | Some [(_, w)] ->
              let sb = Defs.VarMap.singleton vf (w, loc) in
              let inst = List.map (LatticeDefs.lsubst_atom sb) req in
              let st =
                match LatticeLogic.satisfiable poset prem with
                | Aux.Right st -> st
                | Aux.Left _ -> assert_failure "expected satisfiable premise A ≤ e" in
              assert_bool "lattice witness for f must satisfy e ≤ f ∧ B ≤ f under A ≤ e"
                (LatticeLogic.implies_cnj poset st inst)
            | _ -> assert_failure "expected single lattice witness for f under A ≤ e");
           let global_const_rigid =
             "datatype Nat\n\
              datacons Z : Nat\n\
              datacons S : Nat ⟶ Nat\n\
              external let observe : ∀i. Integer i → Bool = \"fun v -> v = 0\"\n\
              let rec run : ∀i,n,k[0≤i ∧ i≤1 ∧ 2≤n ∧ 0≤k ∧ k≤n ∧ min(k,1 + -i)≤0].\n\
                Integer i → Integer n → Nat → ∃l[0≤l ∧ l≤i ∧ min(k+l + -n,n + -k)≤0]. Integer l =\n\
                fun flag width -> efunction\n\
                | Z -> 0\n\
                | S d -> 0\n\
              test (let q = run 0 4 (S (S Z)) in let ok = observe q in\n\
                    let p = run 1 4 (S (S Z)) in observe p)\n" in
           let sigs_gc, annot_gc =
             infer_source global_const_rigid in
           let gc_shown = Terms.pr_to_str Terms.pr_typscheme (List.assoc "run" sigs_gc) in
           assert_bool ("global_const_rigid must not add k = 0:\n" ^ gc_shown)
             (not (contains gc_shown "k = 0") && not (contains gc_shown "0 = k"));
           check_and_run annot_gc;
           let ccv_src = input_file (example_path "caller_cyclic_value" ^ ".gadt") in
           ignore (infer_source ccv_src);
           Strategy.without ["cycle_caller"] (fun () ->
               assert_rigid_refuses ~check:false ~expected_name:"starts"
                 ~expected_atom:"(4/5) ≤ w" ccv_src;
               match infer_source ~check:false
                       ~on_written_schemes:ignore ccv_src with
               | _ -> assert_failure "expected solver refusal on starts without cycle_caller"
               | exception (Terms.NoAnswer _ | Terms.Contradiction _) -> ()));
         "folded_cyclic_value passes rigid check without projection limit" >:: (fun () ->
           let folded_src = input_file (example_path "folded_cyclic_value" ^ ".gadt") in
           ignore (infer_source folded_src));
         "holed definition reports both solved hole goals and deferred rigid refusal" >:: (fun () ->
           let check_g_goal_json out =
             let marker = "\"item\": \"g\"" in
             let idx =
               let mlen = String.length marker and olen = String.length out in
               let rec find i =
                 if i + mlen > olen then assert_failure ("missing g entry in JSON:\n" ^ out)
                 else if String.sub out i mlen = marker then i
                 else find (i + 1) in
               find 0 in
             let tail = String.sub out idx (String.length out - idx) in
             assert_bool ("expected g to have status goal in JSON:\n" ^ tail)
               (contains tail "\"status\": \"goal\"");
             assert_bool ("g must not be unsolved or unreached in JSON:\n" ^ tail)
               (not (contains tail "\"unsolved\"") && not (contains tail "\"unreached\"")) in
           let holed_src =
             "let f : ∀a. a → a = fun x -> let _ = ? in True\n\
              let g = fun y -> ?\n" in
           let status, out, err, produced = run_hole_cli holed_src in
           assert_equal ~msg:(out ^ err) ~printer:pr_process_status (Unix.WEXITED 2) status;
           assert_equal ~printer:(String.concat ", ") [] produced;
           assert_equal ~printer:Fun.id "" err;
           assert_bool ("expected hole report for f in:\n" ^ out) (contains out "Hole in f");
           assert_bool ("expected hole report for g in:\n" ^ out) (contains out "Hole in g");
           assert_bool ("expected rigid-scheme refusal for f after hole reports:\n" ^ out)
             (contains out "The written type of f is a contract");
           assert_bool ("expected missing equation a = Bool for f:\n" ^ out)
             (contains out "a = Bool");
           let status_json, out_json, err_json, produced_json =
             run_hole_cli ~args:["-holes_json"] holed_src in
           assert_equal ~msg:(out_json ^ err_json) ~printer:pr_process_status
             (Unix.WEXITED 2) status_json;
           assert_equal ~printer:(String.concat ", ") [] produced_json;
           check_g_goal_json out_json;
           assert_bool ("stdout JSON must stay clean of refusal text:\n" ^ out_json)
             (not (contains out_json "a = Bool"));
           assert_bool ("expected rigid refusal on stderr after JSON holes:\n" ^ err_json)
             (contains err_json "The written type of f is a contract"
              && contains err_json "a = Bool");
           (* A later inference error must keep both g's solved hole goal and f's refusal. *)
           let holed_then_fail = holed_src ^ "let h = missing\n" in
           let status_f, out_f, err_f, produced_f =
             run_hole_cli holed_then_fail in
           assert_equal ~msg:(out_f ^ err_f) ~printer:pr_process_status (Unix.WEXITED 2) status_f;
           assert_equal ~printer:(String.concat ", ") [] produced_f;
           assert_equal ~printer:Fun.id "" err_f;
           assert_bool ("expected Hole in g in:\n" ^ out_f) (contains out_f "Hole in g");
           assert_bool ("expected f's refusal in:\n" ^ out_f) (contains out_f "a = Bool");
           assert_bool ("expected h's inference error in:\n" ^ out_f)
             (contains out_f "Undefined variable missing");
           let status_fj, out_fj, err_fj, produced_fj =
             run_hole_cli ~args:["-holes_json"] holed_then_fail in
           assert_equal ~msg:(out_fj ^ err_fj) ~printer:pr_process_status
             (Unix.WEXITED 2) status_fj;
           assert_equal ~printer:(String.concat ", ") [] produced_fj;
           check_g_goal_json out_fj;
           assert_bool ("stdout JSON must stay clean of errors:\n" ^ out_fj)
             (not (contains out_fj "a = Bool") && not (contains out_fj "Undefined variable missing"));
           assert_bool ("expected both f's refusal and h's error on stderr:\n" ^ err_fj)
             (contains err_fj "a = Bool" && contains err_fj "Undefined variable missing"));
         "CLI enforces rigid schemes by default, rejects deleted -rigid_schemes, and accepts _" >:: (fun () ->
           let cli_options, _ = InvarGenT.cli_options () in
           assert_bool "deleted -rigid_schemes must not appear in cli_options"
             (not (List.exists (fun ((flag, _, _), _) -> flag = "-rigid_schemes") cli_options));
           let cli_src = Filename.temp_file "invargent_rigid_cli_" ".gadt" in
           let cli_base = Filename.chop_suffix cli_src ".gadt" in
           Fun.protect ~finally:(fun () ->
               List.iter (fun ext -> remove_if_exists (cli_base ^ ext))
                 [".gadt"; ".gadti"; ".ml"; ".cmi"; ".cmo"]) (fun () ->
               write_text_file cli_src zero_src;
               let status_flag, out_flag = run_invargent_cli ["-rigid_schemes"; cli_src] in
               assert_equal ~msg:out_flag ~printer:pr_process_status (Unix.WEXITED 2) status_flag;
               assert_bool out_flag (contains out_flag "unknown option '-rigid_schemes'");
               let status, out = run_invargent_cli [cli_src] in
               assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 2) status;
               assert_bool out (contains out "n = 0");
               assert_bool out (contains out "The search chose this answer");
               assert_bool "refused rigid CLI run must not write .gadti"
                 (not (Sys.file_exists (cli_base ^ ".gadti")));
               assert_bool "refused rigid CLI run must not write .ml"
                 (not (Sys.file_exists (cli_base ^ ".ml")));
               write_text_file cli_src zero_flex;
               let status_ok, out_ok = run_invargent_cli [cli_src] in
               assert_equal ~msg:out_ok ~printer:pr_process_status (Unix.WEXITED 0) status_ok;
               assert_bool "accepted flexible CLI run must write .gadti"
                 (Sys.file_exists (cli_base ^ ".gadti"));
               assert_bool "flexible .gadti must not contain _"
                 (not (contains (input_file (cli_base ^ ".gadti")) "_"))));
       ]);
      "#349: rigid definitions solved without χ (constraint structure, residual discharge, scoped inhabitation, mixed scopes)" >::: [
          "captured constraint structure separates rigid without χ from flexible and mixed scopes" >:: (fun () ->
            let rec collect_pred_ids acc = function
              | Infer.A phi ->
                List.fold_left (fun acc -> function
                    | Terms.PredVarU (i, _, _) | Terms.PredVarB (i, _, _, _) ->
                      if List.mem i acc then acc else i :: acc
                    | _ -> acc) acc phi
              | Infer.Impl (phi, c) ->
                let acc = List.fold_left (fun acc -> function
                    | Terms.PredVarU (i, _, _) | Terms.PredVarB (i, _, _, _) ->
                      if List.mem i acc then acc else i :: acc
                    | _ -> acc) acc phi in
                collect_pred_ids acc c
              | Infer.And cs -> List.fold_left collect_pred_ids acc cs
              | Infer.Or (_, arms, c2) ->
                List.fold_left (fun acc (_, c, _, _) -> collect_pred_ids acc c)
                  (collect_pred_ids acc c2) arms
              | Infer.Ex (_, c) | Infer.All (_, c) -> collect_pred_ids acc c
              | Infer.ArmCheck _ | Infer.RigidInhab _ -> acc in
            let rec count_preds = function
              | Infer.A phi ->
                List.length (List.filter (function Terms.PredVarU _ | Terms.PredVarB _ -> true | _ -> false) phi)
              | Infer.Impl (phi, c) ->
                List.length (List.filter (function Terms.PredVarU _ | Terms.PredVarB _ -> true | _ -> false) phi)
                + count_preds c
              | Infer.And cs ->
                List.fold_left (fun acc c -> acc + count_preds c) 0 cs
              | Infer.Or (_, arms, c2) ->
                List.fold_left (fun acc (_, c, _, _) -> acc + count_preds c)
                  (count_preds c2) arms
              | Infer.Ex (_, c) | Infer.All (_, c) -> count_preds c
              | Infer.ArmCheck _ | Infer.RigidInhab _ -> 0 in
            (* Match the exact written [∀n[0 ≤ n]] universal binder and guard atom,
               returning its body constraint so callers can inspect inner scopes. *)
            let has_zero_leq_var vs phi =
              List.exists (function
                  | Terms.A (Terms.Num_atom (NumDefs.Leq (NumDefs.Cst (0, 1), NumDefs.Lin (1, 1, v), _))) ->
                    Defs.VarSet.mem v vs && Defs.var_sort v = Defs.Int_sort
                  | _ -> false) phi in
            let rec find_written_all = function
              | Infer.All (vs, Infer.Impl (phi, body))
                when has_zero_leq_var vs phi -> Some body
              | Infer.And cs -> List.find_map find_written_all cs
              | Infer.Or (_, arms, c2) ->
                (match find_written_all c2 with
                 | Some _ as hit -> hit
                 | None -> List.find_map (fun (_, c, _, _) -> find_written_all c) arms)
              | Infer.All (_, c) | Infer.Ex (_, c) | Infer.Impl (_, c) -> find_written_all c
              | Infer.A _ | Infer.ArmCheck _ | Infer.RigidInhab _ -> None in
            let capture src =
              Terms.reset_state ();
              Infer.reset_state ();
              let prog = Infer.normalize_program (InvarGenT.parse (Lexing.from_string src)) in
              let captured = ref [] in
              let solver ?written ?rigid_params ~uses_pos_assertions ~new_ex_types ~preserve cn =
                captured := cn :: !captured;
                InvarGenT.solve_checked [] ?written ?rigid_params
                  ~uses_pos_assertions ~new_ex_types ~preserve cn in
              ignore (Infer.infer_prog solver prog);
              List.rev !captured in
            let rigid_src = "let rec f : ∀n[0 ≤ n]. Integer n → Integer n = fun x -> x\n" in
            let flex_src = "let rec f : ∀n[0 ≤ n ∧ _]. Integer n → Integer n = fun x -> x\n" in
            let mixed_src =
              "let f : ∀n[0 ≤ n]. Integer n → Integer n = fun x ->\n\
               \  let rec helper = fun y -> if y <= 0 then x else helper (y - 1) in\n\
               \  helper x\n" in
            (match capture rigid_src with
             | [cn] ->
               assert_equal ~msg:"rigid must emit zero PredVarU occurrences"
                 ~printer:string_of_int 0 (count_preds cn);
               assert_bool "rigid must quantify written Int binder n under 0 ≤ n"
                 (Option.is_some (find_written_all cn))
             | _ -> assert_failure "expected single constraint for rigid_src");
            (match capture flex_src with
             | [cn] ->
               assert_bool "flexible _ must still allocate owner PredVarU"
                 (count_preds cn > 0)
             | _ -> assert_failure "expected single constraint for flex_src");
            (match capture mixed_src with
             | [cn] ->
               let total_ids = collect_pred_ids [] cn in
               assert_equal ~msg:"mixed nested case must allocate exactly one predicate (for helper only)"
                 ~printer:string_of_int 1 (List.length total_ids);
               (match find_written_all cn with
                | None -> assert_failure "mixed nested case must keep outer ∀n[0 ≤ n]"
                | Some body ->
                  let body_ids = collect_pred_ids [] body in
                  assert_equal ~msg:"the sole predicate must live inside the outer rigid body"
                    ~printer:string_of_int 1 (List.length body_ids);
                  assert_equal ~msg:"no extra owner predicate may occur outside the outer rigid body"
                    ~printer:string_of_int (count_preds body) (count_preds cn))
             | _ -> assert_failure "expected single constraint for mixed_src"));
          "residual discharge refuses unproved lattice, order, and integer witness obligations with checking disabled" >:: (fun () ->
            let preamble =
              "lattice A\n\
               external let need_top : ∀a[⊤ ≤ A]. a → Bool = \"fun _ -> true\"\n" in
            let keep_ground =
              preamble ^ "let keep : ∀a[⊤ ≤ A]. a → Bool = fun x -> need_top x\n" in
            let bad_ground =
              preamble ^ "let bad : ∀a. a → Bool = fun x -> need_top x\n" in
            let bad_chain =
              "lattice A\n\
               datatype Cap : lattice\n\
               external let need_le : ∀e, f[⊤ ≤ f ∧ f ≤ A]. Cap e → Bool = \"fun _ -> true\"\n\
               let bad : ∀e. Cap e → Bool = fun x -> need_le x\n" in
            let bad_comp =
              "lattice A ≤ B\n\
               datatype Cap : lattice\n\
               external let need_comp : ∀e, f[e /\\ f = \\bot && e \\/ f = \\top]. Cap e → Bool = \"fun _ -> true\"\n\
               let bad : ∀e. Cap e → Bool = fun x -> need_comp x\n" in
            let ok_comp =
              "lattice A ≤ B\n\
               datatype Cap : lattice\n\
               external let need_comp : ∀e, f[e /\\ f = \\bot && e \\/ f = \\top]. Cap e → Bool = \"fun _ -> true\"\n\
               let ok : ∀e[e = \\bot]. Cap e → Bool = fun x -> need_comp x\n" in
            let bad_crown =
              "order P ≤ R, P ≤ S, Q ≤ R, Q ≤ S\n\
               datatype Level : order\n\
               external let crown : ∀o, p[o ≤ p ∧ Q ≤ p ∧ p ≤ R ∧ p ≤ S]. Level o → Bool = \"fun _ -> true\"\n\
               let bad : ∀o[o ≤ R ∧ o ≤ S]. Level o → Bool = fun x -> crown x\n" in
            let ok_crown =
              "order P ≤ R, P ≤ S, Q ≤ R, Q ≤ S\n\
               datatype Level : order\n\
               external let crown : ∀o, p[o ≤ p ∧ Q ≤ p ∧ p ≤ R ∧ p ≤ S]. Level o → Bool = \"fun _ -> true\"\n\
               let ok : ∀o[o ≤ Q]. Level o → Bool = fun x -> crown x\n" in
            let bad_even_eq =
              "external let need_even : ∀k. Integer (2 * k) → Bool = \"fun _ -> true\"\n\
               let bad : ∀n. Integer n → Bool = fun x -> need_even x\n" in
            let bad_even_ineq =
              "external let need_even : ∀n, k[2 * k ≤ n ∧ n ≤ 2 * k]. Integer n → Bool = \"fun _ -> true\"\n\
               let bad : ∀n. Integer n → Bool = fun x -> need_even x\n" in
            let bad_nonparallel =
              "external let need_band : ∀n, k[n ≤ 2 * k ∧ 3 * k ≤ n]. Integer n → Bool = \"fun _ -> true\"\n\
               let bad : ∀n[n ≤ 0]. Integer n → Bool = fun x -> need_band x\n" in
            let loud_nonparallel =
              "external let need_band : ∀n, k[n ≤ 2 * k ∧ 3 * k ≤ n]. Integer n → Bool = \"fun _ -> true\"\n\
               let ok : ∀n[n ≤ -2]. Integer n → Bool = fun x -> need_band x\n" in
            let ok_even =
              "external let need_even : ∀k. Integer (2 * k) → Bool = \"fun _ -> true\"\n\
               let ok : ∀n. Integer (2 * n) → Bool = fun x -> need_even x\n" in
            let ok_parallel_half =
              "external let need_ceil : ∀n, k[n ≤ 2 * k ∧ 2 * k ≤ n + 1]. Integer n → Bool = \"fun _ -> true\"\n\
               let ok : ∀n. Integer n → Bool = fun x -> need_ceil x\n" in
            let bad_num_eq =
              "external let need_int : ∀x, k[k = x]. Num x → Bool = \"fun _ -> true\"\n\
               let bad : ∀x[1/5 ≤ x ∧ x ≤ 2/5]. Num x → Bool = fun v -> need_int v\n" in
            let bad_num_band =
              "external let need_band : ∀x, k[x ≤ k ∧ k ≤ 2 * x]. Num x → Bool = \"fun _ -> true\"\n\
               let bad : ∀x[1/1000 ≤ x ∧ x ≤ 2/1000]. Num x → Bool = fun v -> need_band v\n" in
            let bad_num_shift =
              "external let need_shift : ∀x, k[x ≤ k ∧ k ≤ x + 1/2]. Num x → Bool = \"fun _ -> true\"\n\
               let bad : ∀x[0 ≤ x ∧ x ≤ 1]. Num x → Bool = fun v -> need_shift v\n" in
            let bad_num_ex_bounded =
              "external let need_ex : ∀x, k, y[k = y + x ∧ 0 ≤ y ∧ y ≤ 1/10]. Num x → Bool = \"fun _ -> true\"\n\
               let bad : ∀x[1/5 ≤ x ∧ x ≤ 2/5]. Num x → Bool = fun v -> need_ex v\n" in
            let bad_num_ex_ineq =
              "external let need_ex : ∀x, k, y[y ≤ k ∧ k ≤ y + 1/10 ∧ x ≤ y ∧ y ≤ x + 1/10]. Num x → Bool = \"fun _ -> true\"\n\
               let bad : ∀x[1/5 ≤ x ∧ x ≤ 2/5]. Num x → Bool = fun v -> need_ex v\n" in
            let bad_coupled_int =
              "external let need_pair : ∀n, k, j[2 * k + 1/2 ≤ j ∧ j ≤ 2 * k + 2/3]. Integer n → Bool = \"fun _ -> true\"\n\
               let bad : ∀n. Integer n → Bool = fun v -> need_pair v\n" in
            let bad_coupled_cong =
              "external let need_cong : ∀n, k, j, l[2 * k = l + n ∧ 2 * j = l + n + 1]. Integer n → Bool = \"fun _ -> true\"\n\
               let bad : ∀n. Integer n → Bool = fun v -> need_cong v\n" in
            let loud_coupled_cong =
              "external let need_cong : ∀n, k, j, l[2 * k = l + n ∧ 2 * j = l + n + 2]. Integer n → Bool = \"fun _ -> true\"\n\
               let ok : ∀n. Integer n → Bool = fun v -> need_cong v\n" in
            let bad_eq_bounded_ex =
              "external let need_mod3 : ∀n, k, l[3 * k = l + n ∧ 0 ≤ l ∧ l ≤ 1]. Integer n → Bool = \"fun _ -> true\"\n\
               let bad : ∀n. Integer n → Bool = fun v -> need_mod3 v\n" in
            let loud_eq_bounded_ex =
              "external let need_mod2 : ∀n, k, l[2 * k = l + n ∧ 0 ≤ l ∧ l ≤ 1]. Integer n → Bool = \"fun _ -> true\"\n\
               let ok : ∀n. Integer n → Bool = fun v -> need_mod2 v\n" in
            let loud_opti_prem_even =
              "external let need_even : ∀k. Integer (2 * k) → Bool = \"fun _ -> true\"\n\
               let ok : ∀n[0 = min(n, 2 - n)]. Integer n → Bool = fun v -> need_even v\n" in
            let bad_opti_prem_odd =
              "external let need_even : ∀k. Integer (2 * k) → Bool = \"fun _ -> true\"\n\
               let bad : ∀n[0 = min(n, 3 - n)]. Integer n → Bool = fun v -> need_even v\n" in
            let bad_coupled_bounded =
              "external let need_cb : ∀n, k, j, l[2 * k = l ∧ 3 * j = l + n ∧ 0 ≤ l ∧ l ≤ 1]. Integer n → Bool = \"fun _ -> true\"\n\
               let bad : ∀n[2 ≤ n ∧ n ≤ 3]. Integer n → Bool = fun v -> need_cb v\n" in
            let bad_concl_extremum =
              "external let need_ext : ∀n, k[n = min(2 * k, 4 * k)]. Integer n → Bool = \"fun _ -> true\"\n\
               let bad : ∀n[0 ≤ n]. Integer n → Bool = fun v -> need_ext v\n" in
            let bad_two_witness_extremum =
              "external let need_pair : ∀n, k, j[0 = min(k + j, k - j) ∧ n = max(k + j, k - j)]. Integer n → Bool = \"fun _ -> true\"\n\
               let bad : ∀n[0 ≤ n]. Integer n → Bool = fun v -> need_pair v\n" in
            let bad_coupled_unit_extremum =
              "external let need_cext : ∀n, k, j[k = 2 * j + n ∧ 0 = min(k, 2 - k)]. Integer n → Bool = \"fun _ -> true\"\n\
               let bad : ∀n. Integer n → Bool = fun v -> need_cext v\n" in
            let bad_ineq_coupled_extremum =
              "external let need_iext : ∀n, k, j[0 = min(k, 3 - k) ∧ 3 * j ≤ k + n ∧ k + n ≤ 3 * j + 1]. Integer n → Bool = \"fun _ -> true\"\n\
               let bad : ∀n. Integer n → Bool = fun v -> need_iext v\n" in
            let bad_real_eq_extremum =
              "external let need_rext : ∀n, x, j[x = 2 * j + n ∧ 0 = min(x, 2 - x)]. Integer n → Bool = \"fun _ -> true\"\n\
               let bad : ∀n. Integer n → Bool = fun v -> need_rext v\n" in
            let bad_real_ineq_extremum =
              "external let need_riext : ∀n, x, j[0 = min(x, 3 - x) ∧ 3 * j ≤ x + n ∧ x + n ≤ 3 * j + 1]. Integer n → Bool = \"fun _ -> true\"\n\
               let bad : ∀n. Integer n → Bool = fun v -> need_riext v\n" in
            let loud_concl_extremum =
              "external let need_ext : ∀n, k[n = min(2 * k, 4 * k)]. Integer n → Bool = \"fun _ -> true\"\n\
               let ok : ∀n, m[0 ≤ m ∧ n = 2 * m]. Integer n → Bool = fun v -> need_ext v\n" in
            let ok_num_pinned =
              "external let need_int : ∀x, k[k = x]. Num x → Bool = \"fun _ -> true\"\n\
               let ok : ∀x, n[x = n]. Num x → Bool = fun v -> need_int v\n" in
            let loud_num_unit_band =
              "external let need_band : ∀x, k[x ≤ k ∧ k ≤ x + 1]. Num x → Bool = \"fun _ -> true\"\n\
               let ok : ∀x[0 ≤ x ∧ x ≤ 1]. Num x → Bool = fun v -> need_band v\n" in
            let ok_num_int_bound =
              "external let need_band : ∀x, k[0 ≤ k ∧ k ≤ x]. Num x → Bool = \"fun _ -> true\"\n\
               let ok : ∀x[0 ≤ x ∧ x ≤ 1/2]. Num x → Bool = fun v -> need_band v\n" in
            let ok_num_ex_absorb =
              "external let need_absorb : ∀x, k, y[k = y + x]. Num x → Bool = \"fun _ -> true\"\n\
               let ok : ∀x[0 ≤ x ∧ x ≤ 1/2]. Num x → Bool = fun v -> need_absorb v\n" in
            List.iter (fun (_, src) ->
                let _, annot = infer_source ~check:false src in
                InvarGenT.check_annotated annot)
              [
                "keep_ground", keep_ground;
                "ok_comp", ok_comp;
                "ok_crown", ok_crown;
                "ok_even", ok_even;
                "ok_parallel_half", ok_parallel_half;
                "ok_num_pinned", ok_num_pinned;
                "ok_num_int_bound", ok_num_int_bound;
                "ok_num_ex_absorb", ok_num_ex_absorb;
              ];
            List.iter (fun (label, src) ->
                match infer_source ~check:false
                        ~on_written_schemes:ignore src with
                | _ -> assert_failure (label ^ ": expected refusal under ~check:false ~on_written_schemes:ignore")
                | exception (Terms.NoAnswer _ | Terms.Contradiction _) -> ())
              [
                "bad_ground", bad_ground;
                "bad_chain", bad_chain;
                "bad_comp", bad_comp;
                "bad_crown", bad_crown;
                "bad_even_eq", bad_even_eq;
                "bad_even_ineq", bad_even_ineq;
                "bad_nonparallel", bad_nonparallel;
                "bad_num_eq", bad_num_eq;
                "bad_num_band", bad_num_band;
                "bad_num_shift", bad_num_shift;
                "bad_num_ex_bounded", bad_num_ex_bounded;
                "bad_num_ex_ineq", bad_num_ex_ineq;
                "bad_coupled_int", bad_coupled_int;
                "bad_coupled_cong", bad_coupled_cong;
                "bad_eq_bounded_ex", bad_eq_bounded_ex;
                "bad_opti_prem_odd", bad_opti_prem_odd;
                "bad_coupled_bounded", bad_coupled_bounded;
                "bad_concl_extremum", bad_concl_extremum;
                "bad_two_witness_extremum", bad_two_witness_extremum;
                "bad_coupled_unit_extremum", bad_coupled_unit_extremum;
                "bad_ineq_coupled_extremum", bad_ineq_coupled_extremum;
                "bad_real_eq_extremum", bad_real_eq_extremum;
                "bad_real_ineq_extremum", bad_real_ineq_extremum;
                (* Loud out-of-boundary cases pinned as fail-closed refusals;
                   deferred to a follow-up issue. *)
                "loud_nonparallel", loud_nonparallel;
                "loud_coupled_cong", loud_coupled_cong;
                "loud_eq_bounded_ex", loud_eq_bounded_ex;
                "loud_opti_prem_even", loud_opti_prem_even;
                "loud_num_unit_band", loud_num_unit_band;
                "loud_concl_extremum", loud_concl_extremum;
              ]);
          "scoped inhabitation refuses uninhabited cycles, aliases, nonlinear guards, and live-arm locals while allowing dead-arm locals" >:: (fun () ->
            let assert_refused_without_satisfied label src =
              let seen = ref [] in
              match infer_source ~check:false
                      ~on_written_schemes:(fun vs -> seen := vs @ !seen) src with
              | _ -> assert_failure (label ^ ": expected refusal under ~check:false")
              | exception (Terms.NoAnswer _ | Terms.Contradiction _) ->
                assert_equal ~msg:(label ^ ": must not emit Satisfied verdict")
                  ~printer:string_of_int 0 (List.length !seen) in
            let int_empty =
              "let bad : ∀i[2 * i = 1]. Integer i → Bool = fun _ -> True\n" in
            let bad_cycle =
              "datatype T : int\n\
               datacons Step : ∀i. T i ⟶ T i\n\
               let rec knot : ∀i[2 * i = 1]. T i = Step knot\n" in
            let bad_alias =
              "external let source : ∀k[0 ≤ k]. Integer 0 = \"0\"\n\
               let a : ∀i[2 * i = 1]. Integer 0 = source\n" in
            let bad_nonlinear =
              "let f : ∀i[i * i = 2]. Integer i → Bool = fun _ -> True\n" in
            let bad_real_nonlinear =
              "let f : ∀x[x * x = -1]. Num x → Bool = fun _ -> True\n" in
            let bad_mixed_ivt =
              "let f : ∀x, i[x * x = 2 ∧ x = i]. Num x → Bool = fun _ -> True\n" in
            let bad_cover_exhaust =
              "let f : ∀i, j[0 ≤ i ∧ 0 ≤ j ∧ 101 * i + 103 * j = 10199]. Integer i → Bool = fun _ -> True\n" in
            let bad_unbounded_cover =
              "let f : ∀i, j, k[0 ≤ i - k ∧ 0 ≤ j - k ∧ 101 * (i - k) + 103 * (j - k) = 10199]. Integer i → Bool = fun _ -> True\n" in
            assert_refused_without_satisfied "int_empty" int_empty;
            assert_refused_without_satisfied "written_cycle" bad_cycle;
            assert_refused_without_satisfied "written_alias" bad_alias;
            assert_refused_without_satisfied "nonlinear_guard" bad_nonlinear;
            assert_refused_without_satisfied "real_nonlinear_guard" bad_real_nonlinear;
            assert_refused_without_satisfied "mixed_sort_ivt_guard" bad_mixed_ivt;
            assert_refused_without_satisfied "integer_cover_exhaustion" bad_cover_exhaust;
            assert_refused_without_satisfied "unbounded_integer_cover" bad_unbounded_cover;
            let lat_t2 = {|
lattice A, B
datatype Cap : lattice
let rec outer : ∀e[e <= A]. Cap e → Cap e = fun x ->
  let rec inner : ∀b[A /\ B = \bot]. b → b = fun y -> y in
  x
|} in
            let lat_t2b = {|
lattice A, B
datatype Cap : lattice
let rec outer : ∀e[e <= A]. Cap e → Cap e = fun x ->
  let rec inner : ∀f[f <= e && A /\ B = \bot]. Cap f → Cap f = fun y -> y in
  x
|} in
            let lat_t3 = {|
lattice A, B
lattice Sub <= A, Sub <= B
datatype Cap : lattice
let rec outer : ∀e[e <= A]. Cap e → Cap e = fun x ->
  let rec inner : ∀f[f <= e && A /\ B = \bot]. Cap f → Cap f = fun y -> y in
  x
|} in
            List.iter (fun (label, src) ->
                let _, annot = infer_source ~check:false src in
                InvarGenT.check_annotated annot;
                ignore label)
              ["T2 open-world local SatEx", lat_t2; "T2b open-world local SatEx with outer e", lat_t2b];
            assert_refused_without_satisfied "T3 after Sub <= A, Sub <= B" lat_t3;
            let truly_empty =
              "lattice A ≤ Top, B ≤ Top\n\
               datatype Cap : lattice\n\
               let bad : ∀e[⊤ ≤ e ∧ e ≤ A]. Cap e → Bool = fun _ -> assert false\n" in
            assert_refused_without_satisfied "truly_empty lattice" truly_empty;
            (* Unreachable arm allowed under [-allow_dead_code] must not refuse
               the definition on a local rigid helper's guard, while the same
               helper in the live arm still refuses. *)
            let dead_arm_local =
              "datatype Pick : int\n\
               datacons Pick : ∀n[n ≤ 0]. Integer n ⟶ Pick n\n\
               let f = function\n\
               \  | Pick n when 1 <= n ->\n\
               \      let rec h : ∀i[2 * i = 1]. Integer i → Bool = fun _ -> True in\n\
               \      True\n\
               \  | Pick n -> True\n" in
            let live_arm_local =
              "datatype Pick : int\n\
               datacons Pick : ∀n[n ≤ 0]. Integer n ⟶ Pick n\n\
               let f = function\n\
               \  | Pick n when 1 <= n -> True\n\
               \  | Pick n ->\n\
               \      let rec h : ∀i[2 * i = 1]. Integer i → Bool = fun _ -> True in\n\
               \      True\n" in
            let saved_nodeadcode = !Defs.nodeadcode in
            Fun.protect ~finally:(fun () -> Defs.nodeadcode := saved_nodeadcode) (fun () ->
                Defs.nodeadcode := false;
                let _, annot_dead =
                  infer_source ~check:false dead_arm_local in
                InvarGenT.check_annotated annot_dead;
                match infer_source ~check:false
                        ~on_written_schemes:ignore live_arm_local with
                | _ -> assert_failure "live-arm uninhabited local rigid helper must refuse"
                | exception (Terms.NoAnswer _ | Terms.Contradiction _) -> ()));
          "#588: a skipped rigid definition leaves dependent items unsolved" >:: (fun () ->
            let goals = goals_after_skip (skipped_rigid_f ^ {hole|let use = fun x -> f x
let (a, b) = (use, use)
let via_a = a ?
let via_b = b ?
let rec tested = fun x -> x test f ?
let g = fun y -> ?
let local = fun f -> (f, ?)
let f = f ?
let rec use = fun x -> x test use ?
let f = True
let ok = fun y -> (f, ?)
external let a : Bool → Bool = "fun x -> x"
let restored = fun y -> (a, ?)
|hole}) in
            assert_equal ~printer:(String.concat ", ") ["g"; "local"; "use"; "ok"; "restored"]
              (List.map (fun r -> r.Holes.item) goals));
          "#588: a skipped rigid binding hides an earlier external" >:: (fun () ->
            let goals = goals_after_skip
                ("external let f : Bool → Bool = \"fun x -> x\"\n" ^ skipped_rigid_f ^
                 "let use = f ?\nlet g = fun y -> ?\n") in
            assert_equal ~printer:(String.concat ", ") ["g"]
              (List.map (fun r -> r.Holes.item) goals);
            assert_equal ~msg:"g sees only its local parameter" ~printer:(String.concat ", ")
              ["y"] (List.map (fun b -> b.Holes.name) (List.hd goals).Holes.bindings));
          "#588: an independent lookup error still stops inference" >:: (fun () ->
            match goals_after_skip (skipped_rigid_f ^ "let h = missing\n") with
            | exception Defs.Report_toplevel (msg, _) ->
              assert_equal ~printer:Fun.id "Undefined variable missing" msg
            | _ -> assert_failure "expected an independent lookup error");
          "#655: discarded continuations in body and test clauses drop unavailable dependencies" >:: (fun () ->
            let goals = goals_after_skip (skipped_rigid_f ^ {hole|let g_rf = fun x -> let _ = runtime_failure ? in f ?
let h_rf = fun y -> let _ = g_rf y in ?
let g_arg = fun x -> let _ = runtime_failure (f ?) in ?
let h_arg = fun y -> let _ = g_arg y in ?
let g_af = fun x -> if x <= 0 then (let _ = assert false in f ?) else ?
let h_af = fun y -> g_af ?
let rec g_test = fun x -> x test (let _ = runtime_failure ? in f ?)
let h_test = fun y -> let _ = g_test y in ?
let g_shadow = fun x -> let _ = runtime_failure (let f = ? in f) in f ?
|hole}) in
            assert_equal ~printer:(String.concat ", ")
              ["g_rf"; "h_rf"; "g_af"; "h_af"; "g_test"; "h_test"; "g_shadow"]
              (List.map (fun r -> r.Holes.item) goals);
            assert_equal ~printer:Fun.id "String" (Holes.goal_str (List.hd goals)));
          "hole observer and diagnostic retry preserve refusal and sigma package entries" >:: (fun () ->
            (* Finding 4: non-raising [on_holes] + [on_written_schemes] must
               never turn a rigid refusal into a successful inference result,
               with or without holes, while still reporting later hole goals. *)
            let run_with_holes ~on_holes src =
              Terms.reset_state ();
              Infer.reset_state ();
              let prog =
                Infer.normalize_program (InvarGenT.parse (Lexing.from_string src)) in
              InvarGenT.infer ~check:false
                ~on_holes ~on_written_schemes:ignore prog in
            let id_src = "let id : ∀a. a → a = fun x -> True\n" in
            (match run_with_holes ~on_holes:ignore id_src with
             | _ -> assert_failure "hole observer must not accept invalid rigid id_src"
             | exception (Terms.NoAnswer _ | Terms.Contradiction _) -> ());
            let holed_src =
              "let f : ∀a. a → a = fun x -> let _ = ? in True\n\
               let g = fun y -> ?\n" in
            let seen_items = ref [] in
            (match run_with_holes
                     ~on_holes:(fun rs ->
                         seen_items := List.map (fun r -> r.Holes.item) rs @ !seen_items)
                     holed_src with
             | _ -> assert_failure "hole observer must still raise native rigid failure on holed_src"
             | exception (Terms.NoAnswer _ | Terms.Contradiction _) ->
               assert_bool "g's hole must still be reported before refusal"
                 (List.mem "g" !seen_items));
            (* Finding 5: diagnostic retry must restore pre-existing [sigma]
               entries installed by [normalize_program] for [efunction]. *)
            let efun_bad_src =
              "let id : ∀a. a → a = fun x ->\n\
               \  let pack = efunction y -> y in\n\
               \  let _ = pack x in True\n" in
            Terms.reset_state ();
            Infer.reset_state ();
            let prog =
              Infer.normalize_program (InvarGenT.parse (Lexing.from_string efun_bad_src)) in
            let ex_ids = List.concat_map fst prog in
            assert_bool "expected efunction package from normalize_program" (ex_ids <> []);
            let snap_sigma () =
              List.map (fun (id, _) -> id, Hashtbl.find_opt Terms.sigma (Terms.Extype id)) ex_ids in
            let before = snap_sigma () in
            (match InvarGenT.infer ~check:false
                     ~on_written_schemes:ignore prog with
             | _ -> assert_failure "expected refusal for rigid id with efunction"
             | exception (Terms.NoAnswer _ | Terms.Contradiction _) -> ());
            let after = snap_sigma () in
            assert_equal ~msg:"diagnostic retry must not mutate pre-existing sigma Extype entries"
              before after;
            (* Confirm Finding 5: hole-report continuation past a failing rigid
               item must restore complete stacked [Extype] bindings (preserving
               duplicate-key stack order) and any constructor [CNam] bindings
               installed during the continuation, while still reporting the
               later item's hole goal. *)
            let efun_bad_holed_src =
              efun_bad_src
              ^ "datatype Marker\n\
                 datacons Mark : Marker\n\
                 let g = fun y -> ?\n\
                 let probe = if (let pack = efunction y -> y in 0) <= 0 then True else False\n" in
            Terms.reset_state ();
            Infer.reset_state ();
            let prog_h =
              Infer.normalize_program
                (InvarGenT.parse (Lexing.from_string efun_bad_holed_src)) in
            let ex_ids_h = List.concat_map fst prog_h in
            assert_bool "expected efunction packages from holed normalize_program"
              (ex_ids_h <> []);
            let snap_sigma_all () =
              List.map (fun (id, _) -> id, Hashtbl.find_all Terms.sigma (Terms.Extype id))
                ex_ids_h in
            let before_h = snap_sigma_all () in
            assert_bool "expected stacked duplicate Extype bindings from expanded if-guard"
              (List.exists (fun (_, bs) -> List.length bs >= 2) before_h);
            let before_mark = Hashtbl.find_all Terms.sigma (Terms.CNam "Mark") in
            let seen_h = ref [] in
            (match InvarGenT.infer ~check:false
                     ~on_holes:(fun rs ->
                         seen_h := List.map (fun r -> r.Holes.item) rs @ !seen_h)
                     ~on_written_schemes:ignore prog_h with
             | _ -> assert_failure "expected refusal for holed rigid id with efunction"
             | exception (Terms.NoAnswer _ | Terms.Contradiction _) ->
               assert_bool "g's hole must still be reported in isolated continuation"
                 (List.mem "g" !seen_h));
            let after_h = snap_sigma_all () in
            let after_mark = Hashtbl.find_all Terms.sigma (Terms.CNam "Mark") in
            assert_equal ~msg:"hole-report continuation must restore full stacked Extype bindings in order"
              before_h after_h;
            assert_equal ~msg:"hole-report continuation must restore constructor CNam bindings in sigma"
              before_mark after_mark;
            (* Confirm Finding 7: an inconclusive rigid precondition in a holed
               program skips the flexible retry for that item, still reports
               later independent items' hole goals, and still raises the
               original inconclusive-precondition refusal. *)
            let inconcl_holed_src = skipped_rigid_f ^ "let g = fun y -> ?\n" in
            let seen_inc = ref [] in
            let verdicts_inc = ref [] in
            Terms.reset_state ();
            Infer.reset_state ();
            let prog_inc =
              Infer.normalize_program
                (InvarGenT.parse (Lexing.from_string inconcl_holed_src)) in
            (match InvarGenT.infer ~check:false
                     ~on_holes:(fun rs ->
                         seen_inc := List.map (fun r -> r.Holes.item) rs @ !seen_inc)
                     ~on_written_schemes:(fun vs -> verdicts_inc := vs @ !verdicts_inc)
                     prog_inc with
             | _ -> assert_failure "expected inconclusive-precondition refusal on inconcl_holed_src"
             | exception Terms.NoAnswer (Defs.Num_sort, msg, _, _) ->
               assert_bool ("expected inconclusive-precondition message, got: " ^ msg)
                 (contains msg "Could not witness satisfiability");
               assert_equal ~msg:"inconclusive rigid item must not emit Satisfied verdicts"
                 ~printer:string_of_int 0 (List.length !verdicts_inc);
               assert_bool "independent g's hole must still be reported after inconclusive f"
                 (List.mem "g" !seen_inc)));
          "rigid outer definition enclosing unannotated local let rec with mixed guard and ExLam" >:: (fun () ->
            let mixed_guard_src =
              "let f : ∀n[1 ≤ n]. Integer n → Integer n = fun x ->\n\
               \  let rec loop = fun k ->\n\
               \    if k <= 0 then (if x <= 0 then assert false else x)\n\
               \    else loop (k - 1) in\n\
               \  loop x\n\
               let ok = f 3\n" in
            let _, annot_mg = infer_source mixed_guard_src in
            check_and_run annot_mg;
            let exlam_src =
              "datatype Box\n\
               datacons Mk : ∀n[0 ≤ n]. Integer n ⟶ Box\n\
               let f : ∀n[0 ≤ n]. Integer n → Box = fun x ->\n\
               \  let pack = efunction y -> y in\n\
               \  let _ = pack x in Mk x\n\
               let ok = f 2\n" in
            let _, annot_ex = infer_source exlam_src in
            check_and_run annot_ex);
        ];
    ]

let () =
  let executable = Filename.basename Sys.executable_name in
  let chop f =
    try Filename.chop_extension f with Invalid_argument _ -> f in
  let executable = chop (chop executable) in
  if executable = "InvarGenTTest"
  then ignore (OUnit.run_test_tt ~verbose:true tests)
