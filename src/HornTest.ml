(** Tests of the Horn clause export.

    The solver tests run z3's Spacer, which the checker's solver already
    requires.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2026
*)
open OUnit

let contains = Aux.contains

let infer source =
  Terms.reset_state ();
  Infer.reset_state ();
  let program = Parser.program Lexer.token (Lexing.from_string source) in
  let _, annot = InvarGenTTest.infer_program program in
  annot

let with_settings ?(entry = Horn.Entry_inferred) ?(int = false) ?(output = "")
    ?(model = "") k =
  let saved = !Horn.entry, !Horn.int_sort, !Horn.output_file, !Horn.model_file in
  Horn.entry := entry;
  Horn.int_sort := int;
  Horn.output_file := output;
  Horn.model_file := model;
  Fun.protect k ~finally:(fun () ->
      let e, i, o, m = saved in
      Horn.entry := e; Horn.int_sort := i; Horn.output_file := o; Horn.model_file := m)

let assert_header text line =
  assert_bool (Printf.sprintf "the header has %S:\n%s" line text) (contains text line)

let assert_header_commented text =
  let lines = String.split_on_char '\n' text in
  let rec check saw_header = function
    | [] -> assert_failure ("missing (set-logic HORN) in export:\n" ^ text)
    | "(set-logic HORN)" :: _ ->
      assert_bool "expected at least one header comment line" saw_header
    | line :: rest ->
      assert_bool (Printf.sprintf "uncommented header line %S in:\n%s" line text)
        (String.starts_with ~prefix:";" line);
      check true rest in
  check false lines

let with_temp_file ?(prefix="invargent") suffix k =
  let file = Filename.temp_file prefix suffix in
  Fun.protect ~finally:(fun () -> if Sys.file_exists file then Sys.remove file)
    (fun () -> k file)

(* Export [annot] to a temporary SMT-LIB file, passing its path and text to [k]
   and removing the file when [k] exits. *)
let with_export_annot ?entry ?int annot k =
  with_temp_file ".smt2" (fun file ->
      with_settings ?entry ?int ~output:file (fun () ->
          Horn.export ~source:"test" annot);
      let text = InvarGenTTest.input_file file in
      assert_header_commented text;
      k file text)

let export_annot ?entry ?int annot =
  with_export_annot ?entry ?int annot (fun _ text -> text)

(* Infer and export [source] to a temporary SMT-LIB file removed when [k] exits. *)
let with_export ?entry ?int source k =
  let annot = infer source in
  with_export_annot ?entry ?int annot (fun file text -> k annot file text)

let export ?entry ?int source =
  with_export ?entry ?int source (fun annot _ text -> annot, text)

(* Run Spacer on [file], passing its verdict and temporary model path to [k]
   and removing the model file when [k] exits. *)
let with_spacer file k =
  with_temp_file ".model" (fun model ->
      let cmd = Printf.sprintf "(cat %s; echo '(get-model)') | z3 -in -T:60 fp.engine=spacer > %s"
          (Filename.quote file) (Filename.quote model) in
      ignore (Sys.command cmd);
      let text = InvarGenTTest.input_file model in
      let verdict = String.trim (List.hd (String.split_on_char '\n' text)) in
      k verdict model)

let spacer_verdict file =
  with_spacer file (fun verdict _ -> verdict)

let check_model ?full ?entry ?int annot model =
  with_settings ?entry ?int ~model (fun () -> Horn.check_model ?full annot)

let check_answer ?int annot =
  with_settings ?int (fun () -> Horn.check_answer annot)

let export_and_check_annot ?entry ?(headers = []) ?ex_heads
    ?(expected_verdict = "sat") ?(validate_model = false) annot =
  if validate_model && expected_verdict <> "sat" then
    invalid_arg
      "export_and_check_annot: validate_model requires expected_verdict = \"sat\"";
  Checker.check_program annot;
  with_export_annot ?entry annot (fun file text ->
      List.iter (assert_header text) headers;
      Option.iter (fun n ->
          assert_header text (Printf.sprintf "; Existential heads: %d." n))
        ex_heads;
      check_answer annot;
      with_spacer file (fun verdict model ->
          assert_equal ~printer:Fun.id expected_verdict verdict;
          if validate_model then check_model ?entry annot model))

(* Program with a shadowed [h] surviving abstraction inside an unrewritten
   existential parameter [Ex1 ex_param] under constraint [1 <= h]. *)
let surviving_ex_shadow ~h ex_param =
  let open Terms in
  let loc = Defs.dummy_loc in
  let m = Defs.VNam (Defs.Int_sort, "m") in
  let num_v v = TCons (integertype, [TVar v]) in
  let unit_t = TCons (tuple, []) in
  let leq a b = a_num (NumDefs.Leq (a, b, loc)) in
  let lin v = NumDefs.Lin (1, 1, v) in
  let cst i = NumDefs.Cst (i, 1) in
  let ex1 = Extype 1 in
  let ex1_t t = TCons (ex1, [t]) in
  let need_pos_sch = [m], [leq (cst 2) (lin m)], Fun (ex1_t (TVar m), unit_t) in
  let local_sch = [h], [leq (cst 1) (lin h)], Fun (ex1_t ex_param, unit_t) in
  let loop_body =
    Lam (None,
         [PVar ("p", loc), [],
          App (Var ("need_pos", loc), Var ("p", loc), loc)], loc) in
  let f_body =
    Lam (None,
         [PVar ("y", loc), [],
          Letrec (None, (local_sch, false, Inferred), "loop", loop_body,
                  App (Var ("loop", loc), Cons (ex1, [Arith (Num 2, loc)], loc), loc), loc)],
         loc) in
  let f_sch = [h], [], Fun (num_v h, unit_t) in
  [ITypConstr (None, ex1, [Defs.Int_sort], None, loc);
   IValConstr (None, ex1, [m], [], [num_v m], ex1, [TVar m], Written, loc);
   IPrimVal (None, "need_pos", need_pos_sch, Aux.Left "ignore", loc);
   ILetRecVal (None, "f", f_body, f_sch, [], no_choices, Inferred, loc)]

let bsearch () =
  (* A lower-end probe keeps the recursive entry and array requirements
     without an exact-halving call in the ordinary Horn tests. *)
  CheckerTest.replace_once (CheckerTest.fixture_source "liquid_bsearch")
    ~sub:"let m = div2 (hi + lo) in" ~by:"let m = lo in"

let solver_log_lines = CheckerTest.solver_log_lines

(* Pair each pushed obligation scope in [lines] with whether its assertions
   satisfy [over_pred] and the first solver check it sends. *)
let check_scopes ~over_pred lines =
  let is_check = String.starts_with ~prefix:"(check-sat" in
  let rec scopes acc = function
    | [] -> List.rev acc
    | l :: rest when String.starts_with ~prefix:"(push" l ->
      let rec scope over = function
        | l :: rest when is_check l -> Some (over, l), rest
        | l :: rest when String.starts_with ~prefix:"(pop" l -> None, rest
        | l :: rest -> scope (over || over_pred l) rest
        | [] -> None, [] in
      (match scope false rest with
       | Some s, rest -> scopes (s :: acc) rest
       | None, rest -> scopes acc rest)
    | _ :: rest -> scopes acc rest in
  scopes [] lines

(* Check InvarGenT's answer for [source]. Return the answer's quantified
   predicates and, for each obligation's scope, whether its assertions
   reference one of them and the first solver check it sends. Building the
   clauses runs its own entailment checks first; only the session that
   defines the answer's predicates counts. *)
let answer_check_routes source =
  let annot, _ = export source in
  let lines = solver_log_lines (fun () -> check_answer annot) in
  let rec from_answer = function
    | [] -> assert_failure "the answer check defines no predicate"
    | l :: _ as lines when String.starts_with ~prefix:"(define-fun |" l -> lines
    | _ :: rest -> from_answer rest in
  let lines = from_answer lines in
  let quantified = List.filter_map (fun l ->
      if String.starts_with ~prefix:"(define-fun |" l
      && (contains l "(exists" || contains l "(forall")
      then Some (List.nth (String.split_on_char ' ' l) 1) else None) lines in
  let over_quantified l = List.exists (fun p -> contains l p) quantified in
  quantified, check_scopes ~over_pred:over_quantified lines

(* Every obligation over a quantified answer starts the quantified portfolio
   with the default tactic, and no other obligation does. *)
let assert_answer_routes scopes =
  assert_bool "the answer check sends obligations" (scopes <> []);
  List.iter (fun (over, check) ->
      if over then
        assert_bool ("an obligation over a quantified answer sent " ^ check)
          (String.starts_with ~prefix:"(check-sat-using " check && contains check "default")
      else
        assert_bool ("an obligation over quantifier-free answers sent " ^ check)
          (not (contains check "default"))) scopes;
  assert_bool "some obligation must use plain check-sat"
    (List.exists (fun (_, check) -> check = "(check-sat)") scopes)

let assert_bsearch_model_checks_with_plain_check_sat rewrite =
  with_export (bsearch ()) (fun annot file _ ->
      with_spacer file (fun answer model ->
          assert_equal ~printer:Fun.id "sat" answer;
          let text = rewrite (InvarGenTTest.input_file model) in
          Out_channel.with_open_text model (fun ch -> output_string ch text);
          let lines = solver_log_lines (fun () -> check_model annot model) in
          assert_bool "model check must use plain check-sat"
            (List.mem "(check-sat)" lines);
          assert_bool "model check must avoid the quantified portfolio"
            (not (List.exists (String.starts_with ~prefix:"(check-sat-using ") lines))))

let tests = "Horn" >::: [
    "bsearch: two predicates, ordinary CHC" >:: (fun () ->
        let _, text = export (bsearch ()) in
        assert_header text "; pre_look: look : a → Array (a, i) → Integer k → Integer n → Answer a, over i, k, n";
        assert_header text "; pre_bsearch: bsearch : a → Array (a, n) → Answer a, over n";
        assert_header text "; Entries (-horn_entry inferred): bsearch";
        assert_header text "; Existential heads: 0.";
        assert_header text "; Quantified bodies: 0.";
        (* The non-recursive bsearch publishes the scheme it is checked
           with; that tautology is not a clause. *)
        assert_bool "no rule concludes what it assumes"
          (not (contains text "(=> (|pre_bsearch| |i_n")));

    "bsearch: Spacer's solution passes the checker" >:: (fun () ->
        with_export (bsearch ()) (fun annot file _ ->
            with_spacer file (fun answer model ->
                assert_equal ~printer:Fun.id "sat" answer;
                check_model annot model;
                (* Before the export's own eliminations as well. *)
                check_model ~full:true annot model)));

    "the integer reading: integer coefficients, solved and checked" >:: (fun () ->
        with_export ~int:true (bsearch ()) (fun annot file text ->
            assert_header text "; Numbers: Int (-horn_int).";
            assert_header text "(declare-fun |pre_look| (Int Int Int) Bool)";
            assert_bool "no division" (not (contains text "(/ "));
            assert_bool "no is_int" (not (contains text "is_int"));
            check_answer ~int:true annot;
            with_spacer file (fun answer model ->
                assert_equal ~printer:Fun.id "sat" answer;
                check_model ~int:true annot model)));

    "a parameter or local named like a definition is not a use of it" >:: (fun () ->
        (* bsearch stays a root: g's parameter and h's local shadow it. *)
        let source = bsearch () ^ "\nlet g bsearch = bsearch\n\
                                   let h x = let bsearch = x in bsearch\n" in
        let _, text = export source in
        assert_header text "; Entries (-horn_entry inferred): bsearch");

    "an annotation belongs to its definition, not to its name" >:: (fun () ->
        (* Only the first f is annotated; the second is inferred. *)
        let _, text = export "let f : Integer 0 = 0\nlet f x = x + 1\n" in
        assert_header text "; pre_f: f : Integer n → Integer %";
        assert_header text "; Entries (-horn_entry inferred): f");

    "a pattern binding's names are inferred, and get entries" >:: (fun () ->
        (* f's assertion holds only for n <= 0: safe from its inferred
           precondition, unsafe on every input. *)
        let source = "let f, g = (fun x -> assert num x <= 0; x), (fun x -> x)\n" in
        with_export source (fun annot file text ->
            assert_header text "; pre_f: f : Integer n → Integer n, over n";
            assert_header text "; Entries (-horn_entry inferred): f";
            assert_header text "; Existential heads: 0.";
            check_answer annot;
            assert_equal ~printer:Fun.id "sat" (spacer_verdict file));
        with_export ~entry:Horn.Entry_any source (fun _ file _ ->
            assert_equal ~printer:Fun.id "unsat" (spacer_verdict file)));

    "the datatypes are declared for whatever the clauses print" >:: (fun () ->
        (* A ground order atom prints with oleq, O_Bot and O_Top. *)
        let loc = Defs.dummy_loc in
        let order = Terms.A (Terms.Order_atom (OrderDefs.Leq (OrderDefs.Bot, OrderDefs.Top, loc))) in
        let bool = Terms.Eqty (Terms.TCons (Terms.booltype, []), Terms.TCons (Terms.booltype, []), loc) in
        let x = Defs.VNam (Defs.Num_sort, "x") in
        let num = Terms.A (Terms.Num_atom (NumDefs.Leq (NumDefs.Lin (1, 1, x), NumDefs.Cst (0, 1), loc))) in
        assert_bool "a ground order atom" (Smt.mentions_datatypes (Smt.atom order));
        assert_bool "a type constant" (Smt.mentions_datatypes (Smt.atom bool));
        assert_bool "not a numeric atom" (not (Smt.mentions_datatypes (Smt.atom num))));

    "integer mode scales coefficients exactly" >:: (fun () ->
        (* 3e18 fits an int; doubled, it does not. *)
        let x = Defs.VNam (Defs.Num_sort, "x") in
        let atom = Terms.A (Terms.Num_atom (NumDefs.Leq (
            NumDefs.Lin (3_000_000_000_000_000_000, 1, x), NumDefs.Cst (1, 2), Defs.dummy_loc))) in
        let saved = !Smt.int_mode in
        Smt.int_mode := true;
        let text = Fun.protect ~finally:(fun () -> Smt.int_mode := saved)
            (fun () -> Smt.atom atom) in
        assert_equal ~printer:Fun.id "(<= (* 6000000000000000000 |n_x|) 1)" text);

    "-no_check still exports integer indices" >:: (fun () ->
        with_temp_file ".gadt" (fun file ->
            Out_channel.with_open_text file (fun ch -> output_string ch (bsearch ()));
            with_temp_file ".smt2" (fun out ->
                with_settings ~output:out (fun () ->
                    ignore (InvarGenT.process_file ~check:(fun _ -> ()) file));
                let text = InvarGenTTest.input_file out in
                assert_bool ("indices are integers:\n" ^ text) (contains text "(Int Int Int) Bool"))));

    "a model is read whatever its layout" >:: (fun () ->
        (* A newline after a predicate's name, and a define-fun-rec beside
           the definitions, which is not one of them. *)
        with_export (bsearch ()) (fun annot file _ ->
            with_spacer file (fun answer model ->
                assert_equal ~printer:Fun.id "sat" answer;
                let text = InvarGenTTest.input_file model in
                let replace sub by text = CheckerTest.replace_once text ~sub ~by in
                let text = replace "(define-fun pre_look " "(define-fun pre_look\n    " text in
                let text = replace "(define-fun pre_bsearch " "(define-fun pre_bsearch\t" text in
                let text = "(define-fun-rec unused ((x Real)) Bool true)\n" ^ text in
                Out_channel.with_open_text model (fun ch -> output_string ch text);
                check_model annot model)));

    "#330: Horn.definitions and defined_name ignore SMT-LIB comments and strings" >:: (fun () ->
        (* Constructed regressions: no solver output is known to emit these. *)
        let d_comment =
          "(define-fun ; comment with ) ( \" |\n  |pre_a| ; another )\n  ((x Int)) Bool ; body )\n  (<= 0 x))" in
        let d_tight =
          "( ; comment )\n define-fun;comment )\n pre_b ((x Int)) Bool true)" in
        let d_str =
          "(define-fun str_helper () String \"close ) open ( quote \"\")\"\" semi ; bar |\")" in
        let d_quoted =
          "(define-fun |sym)with(bar| () Bool true)" in
        let model_text =
          "sat\n; (define-fun fake ((x Int)) Bool true) unmatched ( \" |\n(\n"
          ^ "  (define-fun-rec skip_me ((x Int)) Bool (define-fun inner () Bool true))\n"
          ^ "  " ^ d_comment ^ "\n"
          ^ "  " ^ d_tight ^ "\n"
          ^ "  " ^ d_str ^ "\n"
          ^ "  " ^ d_quoted ^ "\n"
          ^ ")\n; trailing comment with (\n" in
        let defs = Horn.definitions model_text in
        assert_equal [d_comment; d_tight; d_str; d_quoted] defs;
        assert_equal
          [Some "pre_a"; Some "pre_b"; Some "str_helper"; Some "sym)with(bar"]
          (List.map SmtDecls.defined_name defs);
        (* Pre-2.6 (model ...) container and bare top-level define-fun. *)
        assert_equal [d_str]
          (Horn.definitions ("sat\n(model\n  " ^ d_str ^ "\n)\n"));
        assert_equal [d_comment] (Horn.definitions d_comment);
        (* Fail-closed on unbalanced parentheses and lexical errors. *)
        let assert_definitions_fail expected_msg input =
          match Horn.definitions input with
          | _ -> assert_failure ("expected failure on: " ^ input)
          | exception Failure msg ->
            assert_equal ~printer:Fun.id expected_msg msg in
        assert_definitions_fail "Horn: unbalanced parentheses in the model"
          "(define-fun p () Bool true";
        assert_definitions_fail "Horn: unbalanced parentheses in the model"
          "sat\n(\n  (define-fun p () Bool true)\n";
        assert_definitions_fail "Horn: unbalanced parentheses in the model"
          "(define-fun p () Bool true))";
        assert_definitions_fail "Horn: unterminated string literal in the model"
          "(define-fun p () String \"unclosed )";
        assert_definitions_fail "Horn: malformed quoted symbol in the model"
          "(define-fun |unclosed () Bool true)";
        assert_definitions_fail "Horn: malformed quoted symbol in the model"
          "(define-fun |bad\\sym| () Bool true)";
        List.iter (fun bad ->
            assert_equal ~msg:bad None (SmtDecls.defined_name bad))
          ["(define-fun-rec p () Bool true)";
           "(|define-fun| p () Bool true)";
           "(define-fun :kw () Bool true)";
           "(define-fun p () Bool true";
           "(define-fun p () Bool true) (define-fun q () Bool true)"]);

    "#330: check_model accepts comments and strings with parentheses" >:: (fun () ->
        (* Constructed end-to-end regression: comments and string literals
           containing parentheses, plus a commented datatype-symbol definition
           that check_model must recognise and drop. *)
        with_export (bsearch ()) (fun annot file _ ->
            with_spacer file (fun answer model ->
                assert_equal ~printer:Fun.id "sat" answer;
                let base_text = InvarGenTTest.input_file model in
                let replace sub by text = CheckerTest.replace_once text ~sub ~by in
                let text =
                  replace "(define-fun pre_look "
                    "(define-fun ; comment with ) ( \" |\n  pre_look " base_text in
                let text =
                  replace "(define-fun pre_bsearch "
                    "(define-fun ; comment )\n  Fun () Int unknown_if_not_filtered)\n\
                    \  (define-fun unused_str () String \"a)b\"\"c(d;e|f\")\n\
                    \  (define-fun unused_open () String \"open(\")\n\
                    \  (define-fun pre_bsearch ; body comment )\n  " text in
                let text = "; header (define-fun fake ( \" |\n" ^ text in
                Out_channel.with_open_text model (fun ch -> output_string ch text);
                check_model annot model;
                (* A string literal with ')' inside a referenced predicate is
                   kept intact and rejected by SmtDecls as undecided, not
                   truncated or flagged as unbalanced parentheses. *)
                let str_in_pred =
                  "sat\n(\n\
                  \  (define-fun pre_look ((x!0 Int) (x!1 Int) (x!2 Int)) Bool (= \"a)\" \"a)\"))\n\
                  \  (define-fun pre_bsearch ((x!0 Int)) Bool (<= 0 x!0))\n)\n" in
                Out_channel.with_open_text model (fun ch -> output_string ch str_in_pred);
                match check_model annot model with
                | () -> assert_failure "string literal in predicate must fail closed"
                | exception Checker.Rejected { refuted = false; msg; _ } ->
                  assert_bool ("expected fail-closed declaration rejection, got:\n" ^ msg)
                    (contains msg "nonlinear rational quantifier in declarations")
                | exception Checker.Rejected { refuted = true; msg; _ } ->
                  assert_failure ("expected undecided, got refuted:\n" ^ msg))));

    "#387: a model comment mentioning forall keeps quantifier-free checks" >:: (fun () ->
        assert_bsearch_model_checks_with_plain_check_sat (fun text ->
            CheckerTest.replace_once text ~sub:"(define-fun pre_look "
              ~by:"(define-fun pre_look ; (forall in a comment\n  "));

    "#387: an unused quantified helper keeps quantifier-free checks" >:: (fun () ->
        assert_bsearch_model_checks_with_plain_check_sat (fun text ->
            text ^ "\n(define-fun unused_q ((x Int)) Bool (forall ((y Int)) (>= (+ x y) y)))\n"));

    "#387: a referenced quantified helper routes to check-sat-using" >:: (fun () ->
        with_export (bsearch ()) (fun annot file _ ->
            with_spacer file (fun answer model ->
                assert_equal ~printer:Fun.id "sat" answer;
                let text = InvarGenTTest.input_file model in
                let pre_look_def =
                  match List.assoc_opt (Some "pre_look") (Horn.definitions_named text) with
                  | Some d -> d
                  | None -> assert_failure ("missing pre_look in model:\n" ^ text) in
                let helper =
                  "(define-fun q_helper ((x Int)) Bool (forall ((y Int)) (>= (+ x y) y)))" in
                let wrapped =
                  CheckerTest.replace_once pre_look_def ~sub:") Bool"
                    ~by:") Bool (and (q_helper 0) " ^ ")" in
                let text =
                  CheckerTest.replace_once text ~sub:pre_look_def
                    ~by:(helper ^ "\n  " ^ wrapped) in
                Out_channel.with_open_text model (fun ch -> output_string ch text);
                let lines = solver_log_lines (fun () -> check_model annot model) in
                let rec from_model = function
                  | [] -> assert_failure "the model check defines no helper"
                  | l :: _ as rest when String.starts_with ~prefix:"(define-fun q_helper" l -> rest
                  | _ :: rest -> from_model rest in
                let scopes =
                  check_scopes ~over_pred:(fun l -> contains l "|pre_look|") (from_model lines) in
                assert_bool "some obligation must reference pre_look"
                  (List.exists fst scopes);
                assert_bool "some obligation must not reference pre_look"
                  (List.exists (fun (over, _) -> not over) scopes);
                List.iter (fun (over, check) ->
                    if over then
                      assert_bool ("an obligation over pre_look sent " ^ check)
                        (String.starts_with ~prefix:"(check-sat-using " check
                         && contains check "default")
                    else
                      assert_equal ~printer:Fun.id "(check-sat)" check)
                  scopes)));

    "the solver log records each answer and replays to the same answers" >:: (fun () ->
        with_export (bsearch ()) (fun annot file _ ->
            with_spacer file (fun answer model ->
                assert_equal ~printer:Fun.id "sat" answer;
                (* The version query is sent unrecorded, so its reply must
                   stay out of the log too. *)
                let lines = solver_log_lines (fun () ->
                    ignore (InvarGenTTest.solver_version ());
                    check_model annot model) in
                let text = String.concat "\n" lines in
                let rec answered_unsat = function
                  | "(check-sat)" :: "; -> unsat" :: _ -> true
                  | _ :: rest -> answered_unsat rest
                  | [] -> false in
                assert_bool ("a valid obligation must be logged as unsat:\n" ^ text)
                  (answered_unsat lines);
                (* The answers are comments, so z3 replays the log and gives
                   back exactly the answers it records. *)
                let prefix = "; -> " in
                let logged = List.filter_map (fun l ->
                    if String.starts_with ~prefix l then
                      let n = String.length prefix in
                      Some (String.sub l n (String.length l - n))
                    else None) lines in
                let replayed = with_temp_file ".smt2" (fun log ->
                    Out_channel.with_open_text log (fun ch -> output_string ch text);
                    let ic = Unix.open_process_args_in "z3" [|"z3"; "-smt2"; log|] in
                    let out = In_channel.input_all ic in
                    assert_equal ~msg:"z3 must replay the log through EOF"
                      (Unix.WEXITED 0) (Unix.close_process_in ic);
                    List.filter (( <> ) "")
                      (List.map String.trim (String.split_on_char '\n' out))) in
                assert_equal ~printer:(String.concat " | ") logged replayed)));

    "the solver log marks an error as a diagnostic, not an answer" >:: (fun () ->
        let logged_as_diagnostic run =
          let lines = solver_log_lines run in
          let text = String.concat "\n" lines in
          assert_bool ("the error must be logged as a diagnostic:\n" ^ text)
            (List.exists (String.starts_with ~prefix:"; diagnostic: (error") lines);
          assert_bool ("the error must not be logged as an answer:\n" ^ text)
            (not (List.exists (String.starts_with ~prefix:"; -> (error") lines));
          lines in
        ignore (logged_as_diagnostic (fun () ->
            let solver = Smt.start "z3 -in" ~rlimit:10_000
                ~timeout_ms:!Checker.timeout_ms in
            Fun.protect ~finally:(fun () -> Smt.close solver) (fun () ->
                Smt.assert_ solver "undeclared_x";
                match Smt.check solver with
                | _ -> assert_failure "an undeclared constant must stop the solver"
                | exception Smt.Solver_failure _ -> ())));
        (* Without a query, the exchange that confirms the solver reads the
           error. The log keeps the error and leaves the exchange out. *)
        let lines = logged_as_diagnostic (fun () ->
            match Checker.check_items
                    ~declarations:["(define-fun bad () Bool undeclared_x)"] [] with
            | () -> assert_failure "an undeclared constant must stop the check"
            | exception Defs.Report_toplevel (msg, _) ->
              assert_bool msg (contains msg "undeclared_x")) in
        assert_equal ~printer:string_of_int 1
          (List.length (List.filter (( = ) "(echo \"ready\")") lines)));

    "a written existential type stays given, nested ones too" >:: (fun () ->
        let source = "external let make : ∃a.(a, ∃n[0≤n]. Integer n) = \"fun () -> assert false\"\n\
                      let use = let x, y = make in y\n" in
        let _, text = export source in
        assert_bool ("no predicate replaces a written bound:\n" ^ text)
          (not (contains text "; post_"));
        (* The same inside a datatype constructor's field. *)
        let source = "datatype Box\n\
                      datacons Pack : (∃n[0≤n]. Integer n) ⟶ Box\n\
                      let open_box = function Pack p -> p\n" in
        let _, text = export source in
        assert_bool ("no predicate replaces a constructor's written bound:\n" ^ text)
          (not (contains text "; post_"));
        (* And inside a signature's constraint formula. *)
        let source = "external let make : ∀a[a = (∃n[0≤n]. Integer n)]. a = \"fun () -> assert false\"\n\
                      let use = make\n" in
        let _, text = export source in
        assert_bool ("no predicate replaces a formula's written bound:\n" ^ text)
          (not (contains text "; post_")));

    "provenance marks distinguish written and inferred items without locations" >:: (fun () ->
        let source = "datatype Box\n\
                      datacons Pack : (∃n[0≤n]. Integer n) ⟶ Box\n\
                      let f : Integer 0 = 0\n\
                      let f x = eif x <= 0 then 0 else x\n" in
        let annot = infer source in
        let item_provs = List.filter_map (function
            | Terms.IValConstr (_, Terms.Extype _, _, _, _, _, _, prov, _) -> Some ("ex", prov)
            | Terms.IValConstr (_, Terms.CNam c, _, _, _, _, _, prov, _) -> Some (c, prov)
            | Terms.ILetVal (_, Terms.PVar (x, _), _, _, _, _, prov, _) -> Some (x, prov)
            | _ -> None) annot in
        assert_equal
          [("ex", Terms.Written); ("Pack", Terms.Written);
           ("f", Terms.Written); ("ex", Terms.Inferred); ("f", Terms.Inferred)]
          item_provs;
        (* Collapse all locations to dummy_loc: the export still reads provenance. *)
        let no_locs = List.map (function
            | Terms.ILetVal (d, p, e, s, ss, ch, prov, _) ->
              Terms.ILetVal (d, p, e, s, ss, ch, prov, Defs.dummy_loc)
            | Terms.ILetRecVal (d, x, e, s, ts, ch, prov, _) ->
              Terms.ILetRecVal (d, x, e, s, ts, ch, prov, Defs.dummy_loc)
            | item -> item) annot in
        let text = export_annot no_locs in
        assert_header text "; pre_f: f : Integer n → Ex2 n, over n";
        assert_header text "; post_2: Ex2 : Integer";
        assert_bool ("written existential stays given:\n" ^ text)
          (not (contains text "; post_1:")));

    "a non-recursive let rewrites its existential parameter" >:: (fun () ->
        (* Ex1 depends on m + 1. Using m as its parameter lets the head
           refer to the input index directly. *)
        let open Terms in
        let loc = Defs.dummy_loc in
        let m = Defs.VNam (Defs.Int_sort, "m") in
        let n = Defs.VNam (Defs.Int_sort, "n") in
        let k = Defs.VNam (Defs.Int_sort, "k") in
        let m_plus_1 = num (NumDefs.Add [NumDefs.Lin (1, 1, m); NumDefs.Cst (1, 1)]) in
        let num_t t = TCons (integertype, [t]) in
        let sch = [m], [], Fun (num_t (TVar m), TCons (Extype 1, [m_plus_1])) in
        let payload = Arith (NumAdd (Var ("x", loc), Arith (Num 1, loc)), loc) in
        let body = Lam (None, [PVar ("x", loc), [], Cons (Extype 1, [payload], loc)], loc) in
        let annot = [
          ITypConstr (None, Extype 1, [Defs.Int_sort], None, loc);
          IValConstr (None, Extype 1, [n; k],
                      [a_num (NumDefs.Leq (NumDefs.Lin (1, 1, n), NumDefs.Lin (1, 1, k), loc))],
                      [num_t (TVar k)], Extype 1, [TVar n], Inferred, loc);
          ILetVal (None, PVar ("f", loc), body, sch, ["f", sch], no_choices, Inferred, loc);
        ] in
        let text = export_annot annot in
        assert_header text "; Existential heads: 0.";
        assert_header text "; pre_f: f : Integer m → Ex1 m, over m";
        check_answer annot);

    "equal existential indices stay equal when a parameter is a sum" >:: (fun () ->
        (* Both calls return Ex1 1. The sum cannot be replaced by the
           pair of summands without changing that equality. *)
        let open Terms in
        let loc = Defs.dummy_loc in
        let m = Defs.VNam (Defs.Int_sort, "m") in
        let n = Defs.VNam (Defs.Int_sort, "n") in
        let k = Defs.VNam (Defs.Int_sort, "k") in
        let sum = num (NumDefs.Add [NumDefs.Lin (1, 1, m); NumDefs.Lin (1, 1, n)]) in
        let num_v v = TCons (integertype, [TVar v]) in
        let f_sch = [m; n], [], Fun (num_v m, Fun (num_v n, TCons (Extype 1, [sum]))) in
        let payload = Arith (NumAdd (Var ("x", loc), Var ("y", loc)), loc) in
        let inner = Lam (None, [PVar ("y", loc), [], Cons (Extype 1, [payload], loc)], loc) in
        let body = Lam (None, [PVar ("x", loc), [], inner], loc) in
        let call a b = App (App (Var ("f", loc), Arith (Num a, loc), loc), Arith (Num b, loc), loc) in
        let assertion = AssertEqty (call 0 1, call 1 0, Cons (CNam "True", [], loc), loc) in
        let check_sch = [], [], TCons (booltype, []) in
        let annot = [
          ITypConstr (None, Extype 1, [Defs.Int_sort], None, loc);
          IValConstr (None, Extype 1, [k], [], [num_v k], Extype 1, [TVar k], Inferred, loc);
          ILetVal (None, PVar ("f", loc), body, f_sch, ["f", f_sch], no_choices, Inferred, loc);
          ILetVal (None, PVar ("check", loc), assertion, check_sch,
                   ["check", check_sch], no_choices, Inferred, loc);
        ] in
        Checker.check_program annot;
        check_answer annot);

    "an inferred existential inside another package payload is not rewritten" >:: (fun () ->
        (* Ex1 is used once in an inferred scheme with a term parameter
           [m + 1] and also in Ex2's payload, which [rewrite_ex] does not
           rewrite. Leaving Ex1's parameter alone keeps both uses aligned. *)
        let open Terms in
        let loc = Defs.dummy_loc in
        let m = Defs.VNam (Defs.Int_sort, "m") in
        let n = Defs.VNam (Defs.Int_sort, "n") in
        let k = Defs.VNam (Defs.Int_sort, "k") in
        let m_plus_1 = num (NumDefs.Add [NumDefs.Lin (1, 1, m); NumDefs.Cst (1, 1)]) in
        let num_t t = TCons (integertype, [t]) in
        let ex1 t = TCons (Extype 1, [t]) in
        let ex2 t = TCons (Extype 2, [t]) in
        let x_var = Var ("x", loc) in
        let x_pat = PVar ("x", loc) in
        let f_sch = [m], [], Fun (num_t (TVar m), ex1 m_plus_1) in
        let g_sch = [m], [], Fun (num_t (TVar m), ex2 (TVar m)) in
        let payload = Arith (NumAdd (x_var, Arith (Num 1, loc)), loc) in
        let f_body = Lam (None, [x_pat, [], Cons (Extype 1, [payload], loc)], loc) in
        let g_body = Lam (None, [x_pat, [], Cons (Extype 2, [App (Var ("f", loc), x_var, loc)], loc)], loc) in
        let annot = [
          ITypConstr (None, Extype 1, [Defs.Int_sort], None, loc);
          IValConstr (None, Extype 1, [n; k],
                      [a_num (NumDefs.Leq (NumDefs.Lin (1, 1, n), NumDefs.Lin (1, 1, k), loc))],
                      [num_t (TVar k)], Extype 1, [TVar n], Inferred, loc);
          ILetRecVal (None, "f", f_body, f_sch, [], no_choices, Inferred, loc);
          ITypConstr (None, Extype 2, [Defs.Int_sort], None, loc);
          IValConstr (None, Extype 2, [m], [], [ex1 m_plus_1], Extype 2, [TVar m], Inferred, loc);
          ILetVal (None, PVar ("g", loc), g_body, g_sch, ["g", g_sch], no_choices, Inferred, loc);
        ] in
        check_answer annot);

    "a wrong solution is refuted" >:: (fun () ->
        let annot = infer (bsearch ()) in
        with_temp_file ".model" (fun model ->
            Out_channel.with_open_text model (fun ch ->
                output_string ch
                  "sat\n(\n  (define-fun pre_look ((x!0 Int) (x!1 Int) (x!2 Int)) Bool true)\n\
                  \  (define-fun pre_bsearch ((x!0 Int)) Bool (<= 0 x!0))\n)\n");
            match check_model annot model with
            | () -> assert_failure "the checker accepted pre_look = true"
            | exception Checker.Rejected {refuted; msg; _} ->
              assert_bool ("a counterexample, not an undecided obligation:\n" ^ msg) refuted;
              assert_bool ("the message names array_get:\n" ^ msg)
                (contains msg "requirement of array_get")));

    "entries: bsearch needs its inferred precondition" >:: (fun () ->
        (* On every input, array_length's 0 ≤ n fails. *)
        with_export ~entry:Horn.Entry_any (bsearch ()) (fun _ file text ->
            assert_header text "; Entries (-horn_entry any): bsearch";
            assert_equal ~printer:Fun.id "unsat" (spacer_verdict file));
        (* With no entry nothing calls bsearch, and false solves it. *)
        with_export ~entry:Horn.Entry_none (bsearch ()) (fun _ file text ->
            assert_header text "; Entries (-horn_entry none): none";
            assert_equal ~printer:Fun.id "sat" (spacer_verdict file)));

    "nested predicates range over the indices of enclosing definitions" >:: (fun () ->
        with_export (CheckerTest.fixture_source "liquid_isort_harder") (fun _ file text ->
            assert_header text "; inv_insertSort_outer: insertSort_outer : Integer n1 → (), over n1, i, k, n";
            assert_header text
              "; inv_insertSort_outer_inner: insertSort_outer_inner : Integer k1 → (), over k1, i, k, n, n1";
            assert_equal ~printer:Fun.id "sat" (spacer_verdict file)));

    "an annotated definition keeps its scheme" >:: (fun () ->
        let _, text = export (CheckerTest.fixture_source "four_state_interval") in
        assert_bool "no predicate for run" (not (contains text "pre_run")));

    "#248: a written local scheme stays as written" >:: (fun () ->
        (* [rowMax] is typed in place. The loops, the one inside [rowMax]
           included, are not. *)
        with_export (CheckerTest.fixture_source "liquid_gauss_harder_annotated_inplace")
          (fun annot file text ->
              assert_bool "no predicate for rowMax" (not (contains text "; inv_gauss_rowMax:"));
              assert_header text "; inv_gauss_loop1:";
              assert_header text "; inv_gauss_rowMax_loop:";
              check_answer annot;
              assert_equal ~printer:Fun.id "sat" (spacer_verdict file)));

    "the inferred answer solves the clauses" >:: (fun () ->
        (* Spacer does not solve avl_tree within a minute; InvarGenT's answer
           shows that the clauses are solvable. *)
        let annot, text = export (CheckerTest.fixture_source "avl_tree") in
        assert_header text "; Existential heads: 0.";
        check_answer annot);

    "#438: the answer check routes quantifier-free answers to plain check-sat" >:: (fun () ->
        (* The answer's definitions pass through the same parsed facts as a
           solver's model, so no clause over these answers needs the default
           tactic that the quantified portfolio starts with. *)
        let quantified, scopes = answer_check_routes (bsearch ()) in
        assert_bool "the answer is quantifier-free" (quantified = []);
        assert_answer_routes scopes;
        (* bsearch has no existential head and no quantified body. *)
        List.iter (fun (_, check) ->
            assert_equal ~printer:Fun.id "(check-sat)" check) scopes);

    "#438: a quantified answer still starts the quantified portfolio" >:: (fun () ->
        (* The types of [lo] and [hi] keep the index [k], since not every two
           neighbours have a multiple of 3 between them. The obligations that
           reference them take the portfolio; the rest take plain check-sat,
           or qsat for a quantified goal. *)
        let quantified, scopes =
          answer_check_routes
            (CheckerTest.replace_once (CheckerTest.fixture_source "toplevel_pattern_hidden")
               ~sub:"V : ∀i, j[i ≤ j]" ~by:"V : ∀i, j, k[i ≤ 3 k ∧ 3 k ≤ j ∧ j ≤ i + 1]") in
        assert_bool "the answer is quantified" (quantified <> []);
        assert_bool "some obligation references a quantified answer"
          (List.exists fst scopes);
        assert_answer_routes scopes);

    "#438: a closed existential over lattice constants takes the validity check" >:: (fun () ->
        (* [∃n. 0 ≤ n ∧ (0 ≤ n ⇒ A ⊓ B ≤ ⊥)] has no premise and no free
           variable, and its body is satisfiable. It does not hold: the
           symbolic coordinates of A and B can both be set, and the
           obligation ranges over them. The existential needs a use of [n],
           or the checker drops it. *)
        let lat = match LatticeDefs.build_poset [["A"]; ["B"]] with
          | Ok p -> p | Error m -> assert_failure m in
        let lc = Defs.dummy_loc in
        let meet_bot = Terms.A (Terms.Lattice_atom (
            LatticeDefs.Leq (LatticeDefs.Meet (LatticeDefs.Const "A", LatticeDefs.Const "B"),
                             LatticeDefs.Bot, lc))) in
        let n = Defs.VNam (Defs.Int_sort, "n") in
        let nonneg = Terms.a_num (NumDefs.Leq (NumDefs.Cst (0, 1), NumDefs.Lin (1, 1, n), lc)) in
        let leaf = Checker.mk_leaf ~ctx:{ item = "closed"; arm = None } ~what:"closed" in
        let goal = Checker.Ex ([n], Checker.Conj [
            Checker.Atoms [leaf nonneg];
            Checker.Imp ([nonneg], Checker.Atoms [leaf meet_bot])]) in
        match Checker.check_items_by_lattice ["closed", goal, lat] with
        | () -> assert_failure "a closed existential over lattice constants must be refuted"
        | exception Checker.Rejected { refuted = true; _ } -> ()
        | exception Checker.Rejected { refuted = false; msg; _ } ->
          assert_failure ("expected refuted, got undecided:\n" ^ msg));

    "the default tactic decides a quantified definition in a pushed scope" >:: (fun () ->
        let lines = solver_log_lines (fun () ->
            let solver = Smt.start "z3 -in" ~rlimit:10_000
                ~timeout_ms:!Checker.timeout_ms in
            Fun.protect ~finally:(fun () -> Smt.close solver) (fun () ->
                Smt.declare solver
                  "(define-fun p () Bool (forall ((x Real)) (exists ((y Real)) (> y x))))";
                Smt.push solver;
                Smt.assert_ solver "p";
                assert_equal Smt.Sat (Smt.check ~quantified:true ~default_first:true solver);
                Smt.pop solver)) in
        let text = String.concat "\n" lines in
        assert_bool text (not (contains text "(get-info :reason-unknown)")));

    "nested local packages use the earlier opening's index" >:: (fun () ->
        let source = CheckerTest.fixture_source "liquid_heapsort_heapify_simpler2" in
        let with_local = CheckerTest.replace_once source ~sub:"let left ="
            ~by:"let rec identity x = x in\n  let left =" in
        List.iter (fun source ->
            let annot, text = export source in
            assert_header text "; Existential heads: 0.";
            check_answer annot) [source; with_local]);

    "packages opened inside a local let rec body export without existential heads" >:: (fun () ->
        let nested = {|
let f n =
  let a = eif 0 <= n then 0 else n in
  let rec outer i =
    let rec inner j =
      if 0 <= j then
        let b = eif i <= j then i else j in
        let c = eif b <= a then b else a in
        inner (c - 1)
      else () in
    if 0 <= i then (inner n; outer (i - 1)) else () in
  outer n
|} in
        let pattern_top = {|
let () =
  let rec loop i =
    if 0 <= i then
      let j = eif i <= 10 then i else 10 in
      loop (j - 1)
    else () in
  loop 5
|} in
        List.iter (fun source ->
            with_export source (fun annot file text ->
                assert_header text "; Existential heads: 0.";
                check_answer annot;
                assert_equal ~printer:Fun.id "sat" (spacer_verdict file)))
          [nested; pattern_top]);

    "Horn drops a local package witness whose local scheme variable is abstracted away" >:: (fun () ->
        (* [h] appears only in [loop]'s numeric constraint, so [abstract_scheme]
           drops it. [abstract_choices] must drop a witness referencing [h] so
           the checker does not reject it as malformed, while keeping a witness
           referencing [k], which survives abstraction. *)
        let open Terms in
        let loc = Defs.dummy_loc in
        let k = Defs.VNam (Defs.Int_sort, "k") in
        let h = Defs.VNam (Defs.Int_sort, "h") in
        let m = Defs.VNam (Defs.Int_sort, "m") in
        let u = Defs.VNam (Defs.Int_sort, "u") in
        let num_v v = TCons (integertype, [TVar v]) in
        let ex1 = Extype 1 in
        let leq a b = a_num (NumDefs.Leq (a, b, loc)) in
        let lin v = NumDefs.Lin (1, 1, v) in
        let p = PVar ("y", loc) in
        let run ~shadow_outer witness_var expect_ex_heads =
          let local_sch =
            [k; h],
            [leq (NumDefs.Add [lin h; NumDefs.Cst (1, 1)]) (lin k)],
            Fun (num_v k, TCons (tuple, [])) in
          let loop_body =
            Lam (None,
                 [PVar ("x", loc), [],
                  Letin (None, p, Cons (ex1, [Var ("x", loc)], loc),
                         Cons (tuple, [], loc), loc)],
                 loc) in
          let f_body =
            Letrec (None, (local_sch, false, Inferred), "loop", loop_body,
                    App (Var ("loop", loc), Arith (Num 0, loc), loc), loc) in
          (* With [shadow_outer], the written toplevel scheme keeps [h] in
             [st.ren] without passing it in [scheme_indices], while [loop]
             shadows [h] in its own constraint. When abstraction drops
             [loop]'s [h], [abstract_choices] must drop [WScope h] rather
             than letting it resolve to the outer [h] (where [h <= k]
             does not hold). *)
          let f_sch, prov =
            if shadow_outer then
              ([h], [leq (NumDefs.Cst (1, 1)) (lin h)], TCons (tuple, [])), Written
            else ([], [], TCons (tuple, [])), Inferred in
          let choices = {
            no_choices with
            opened = [p, Some 1];
            packages = [p, (WParams [TVar u], [u, WScope witness_var])];
          } in
          let annot = [
            ITypConstr (None, ex1, [Defs.Int_sort], None, loc);
            IValConstr (None, ex1, [m; k], [leq (lin m) (lin k)],
                        [num_v k], ex1, [TVar m], Inferred, loc);
            (* [f_body] ends in a call, so it is no value for [let rec]. *)
            ILetVal (None, PVar ("f", loc), f_body, f_sch, ["f", f_sch], choices, prov, loc);
          ] in
          let text = export_annot annot in
          assert_header text (Printf.sprintf "; Existential heads: %d." expect_ex_heads);
          check_answer annot in
        run ~shadow_outer:false h 1;
        run ~shadow_outer:true h 1;
        run ~shadow_outer:false k 0);

    "a local let rec's shadowed index variable is not captured by outer" >:: (fun () ->
        let open Terms in
        let loc = Defs.dummy_loc in
        let h = Defs.VNam (Defs.Int_sort, "h") in
        let k = Defs.VNam (Defs.Int_sort, "k") in
        let n = Defs.VNam (Defs.Int_sort, "n") in
        let num_t t = TCons (integertype, [t]) in
        let num_v v = num_t (TVar v) in
        let unit_t = TCons (tuple, []) in
        let unit_e = Cons (tuple, [], loc) in
        let leq a b = a_num (NumDefs.Leq (a, b, loc)) in
        let lin v = NumDefs.Lin (1, 1, v) in
        let cst i = NumDefs.Cst (i, 1) in
        let export_and_check ?header annot =
          export_and_check_annot ~headers:(Option.to_list header) annot in
        (* Reproducer from #186: [loop] shadows [f]'s [h] in its constraint. *)
        let reproducer =
          let local_sch = [k; h], [leq (cst 0) (lin h); leq (lin k) (lin h)],
                          Fun (num_v k, unit_t) in
          let loop_body = Lam (None, [PVar ("x", loc), [], unit_e], loc) in
          let f_body =
            Lam (None,
                 [PVar ("y", loc), [],
                  Letrec (None, (local_sch, false, Inferred), "loop", loop_body,
                          App (Var ("loop", loc), Arith (Num 0, loc), loc), loc)], loc) in
          let f_sch = [h], [], Fun (num_v h, unit_t) in
          [ILetRecVal (None, "f", f_body, f_sch, [], no_choices, Inferred, loc)] in
        export_and_check
          ~header:"; inv_f_loop: f_loop : Integer k → (), over k\n"
          reproducer;
        (* A shadowed [h] stays existential while a non-shadowed outer [n] stays a
           parameter, and [loop]'s body relies on the implied bound [0 <= k]. *)
        let with_non_shadowed_outer =
          let local_sch = [k; h], [leq (cst 0) (lin h); leq (lin h) (lin k)],
                          Fun (num_v k, unit_t) in
          let loop_body =
            Lam (None,
                 [PVar ("x", loc), [],
                  AssertLeq (Arith (Num 0, loc), Var ("x", loc), unit_e, loc)], loc) in
          let f_body =
            Lam (None,
                 [PVar ("z", loc), [],
                  Lam (None,
                       [PVar ("y", loc), [],
                        Letrec (None, (local_sch, false, Inferred), "loop", loop_body,
                                App (Var ("loop", loc), Arith (Num 0, loc), loc), loc)], loc)], loc) in
          let f_sch = [n; h], [], Fun (num_v n, Fun (num_v h, unit_t)) in
          [ILetRecVal (None, "f", f_body, f_sch, [], no_choices, Inferred, loc)] in
        export_and_check
          ~header:"; inv_f_loop: f_loop : Integer k → (), over k, n\n"
          with_non_shadowed_outer;
        (* Shadowed [h] inside a generalized index term [h + 1] in [loop]'s type. *)
        let generalized_shadow =
          let h_plus_1 = num (NumDefs.Add [lin h; cst 1]) in
          let local_sch = [h], [leq (cst 0) (lin h)], Fun (num_t h_plus_1, unit_t) in
          let loop_body =
            Lam (None,
                 [PVar ("x", loc), [],
                  AssertLeq (Arith (Num 1, loc), Var ("x", loc), unit_e, loc)], loc) in
          let f_body =
            Lam (None,
                 [PVar ("y", loc), [],
                  Letrec (None, (local_sch, false, Inferred), "loop", loop_body,
                          App (Var ("loop", loc), Arith (Num 1, loc), loc), loc)], loc) in
          let f_sch = [h], [], Fun (num_v h, unit_t) in
          [ILetRecVal (None, "f", f_body, f_sch, [], no_choices, Inferred, loc)] in
        export_and_check generalized_shadow;
        (* Shadowed [h] that survives abstraction inside an unrewritten
           existential parameter [Ex1 (2 h)] keeps its constraint [1 <= h]. *)
        let two_h = num (NumDefs.Lin (2, 1, h)) in
        export_and_check
          ~header:"; inv_f_loop: f_loop : Ex1 (2 h) → (), over h\n"
          (surviving_ex_shadow ~h two_h);
        (* Neighbouring program without shadowing: [loop] refers to [f]'s [h],
           so [h] must stay in [inv_f_loop]'s parameters. *)
        let without_shadowing =
          let local_sch = [k], [leq (cst 0) (lin k); leq (lin k) (lin h)],
                          Fun (num_v k, unit_t) in
          let loop_body =
            Lam (None,
                 [PVar ("x", loc), [],
                  AssertLeq (Var ("x", loc), Var ("y", loc), unit_e, loc)], loc) in
          let f_body =
            Lam (None,
                 [PVar ("y", loc), [],
                  Letrec (None, (local_sch, false, Inferred), "loop", loop_body,
                          App (Var ("loop", loc), Var ("y", loc), loc), loc)], loc) in
          let f_sch = [h], [leq (cst 0) (lin h)], Fun (num_v h, unit_t) in
          [ILetRecVal (None, "f", f_body, f_sch, [], no_choices, Inferred, loc)] in
        export_and_check
          ~header:"; inv_f_loop: f_loop : Integer k → (), over k, h\n"
          without_shadowing);

    "#256: a binder referenced free by a nested let rec scheme is kept" >:: (fun () ->
        let open Terms in
        let loc = Defs.dummy_loc in
        let h = Defs.VNam (Defs.Int_sort, "h") in
        let j = Defs.VNam (Defs.Int_sort, "j") in
        let k = Defs.VNam (Defs.Int_sort, "k") in
        let m = Defs.VNam (Defs.Int_sort, "m") in
        let n = Defs.VNam (Defs.Int_sort, "n") in
        let num_v v = TCons (integertype, [TVar v]) in
        let unit_t = TCons (tuple, []) in
        let unit_e = Cons (tuple, [], loc) in
        let leq a b = a_num (NumDefs.Leq (a, b, loc)) in
        let lin v = NumDefs.Lin (1, 1, v) in
        let cst i = NumDefs.Cst (i, 1) in
        let eq a b = Eqty (num a, num b, loc) in
        let g_sch = [j], [leq (lin h) (lin j)], Fun (num_v j, unit_t) in
        let g_body =
          Lam (None,
               [PVar ("z", loc), [],
                AssertLeq (Arith (Num 0, loc), Var ("z", loc), unit_e, loc)], loc) in
        let loop_sch = [k; h], [leq (cst 0) (lin h); leq (lin h) (lin k)],
                       Fun (num_v k, unit_t) in
        let check_case ?entry ~headers ~ex_heads ~expected_verdict annot =
          export_and_check_annot ?entry ~headers ~ex_heads ~expected_verdict
            ~validate_model:(expected_verdict = "sat") annot in
        let mk_nested ~outer_f ~g_prov ~call_loop =
          let loop_body =
            Lam (None,
                 [PVar ("x", loc), [],
                  Letrec (None, (g_sch, false, g_prov), "g", g_body,
                          App (Var ("g", loc), Var ("x", loc), loc), loc)], loc) in
          let cont = if call_loop then App (Var ("loop", loc), Arith (Num 0, loc), loc) else unit_e in
          let f_body =
            Lam (None,
                 [PVar ("y", loc), [],
                  Letrec (None, (loop_sch, false, Inferred), "loop", loop_body, cont, loc)],
                 loc) in
          let f_sch =
            if outer_f then [h], [leq (lin h) (cst (-1))], Fun (num_v h, unit_t)
            else [n], [], Fun (num_v n, unit_t) in
          [ILetRecVal (None, "f", f_body, f_sch, [], no_choices, Inferred, loc)] in
        (* Outer [f] binds [h <= -1], [loop] shadows [h] only in its numeric
           constraint, and [g] references [h] free. When [loop] is called,
           keeping [h] in [loop] prevents capture by [f]'s [h] (which would
           refute [check_answer] and make Spacer return unsat for written [g]);
           the call [loop 0] then chooses [h] via one existential head, so
           Spacer returns unknown and [check_answer] verifies the clauses. *)
        check_case
          ~headers:["; inv_f_loop: f_loop : Integer k → (), over k, h\n"]
          ~ex_heads:1 ~expected_verdict:"unknown"
          (mk_nested ~outer_f:true ~g_prov:Written ~call_loop:true);
        check_case
          ~headers:["; inv_f_loop: f_loop : Integer k → (), over k, h\n";
                    "; inv_f_loop_g: f_loop_g : Integer j → (), over j, h, k\n"]
          ~ex_heads:1 ~expected_verdict:"unknown"
          (mk_nested ~outer_f:true ~g_prov:Inferred ~call_loop:true);
        (* Without a call to [loop], the exported clauses have no existential
           head and Spacer solves them as sat. *)
        check_case
          ~headers:["; inv_f_loop: f_loop : Integer k → (), over k, h\n";
                    "; inv_f_loop_g: f_loop_g : Integer j → (), over j, h, k\n"]
          ~ex_heads:0 ~expected_verdict:"sat"
          (mk_nested ~outer_f:true ~g_prov:Inferred ~call_loop:false);
        (* Without an outer [h], dropping [h] would leave [g]'s [h] unbound and
           introduce an existential witness around [g]; keeping [h] leaves 0
           existential heads and Spacer solves the clauses as sat. *)
        check_case
          ~headers:["; inv_f_loop: f_loop : Integer k → (), over k, h, n\n";
                    "; inv_f_loop_g: f_loop_g : Integer j → (), over j, n, k, h\n"]
          ~ex_heads:0 ~expected_verdict:"sat"
          (mk_nested ~outer_f:false ~g_prov:Inferred ~call_loop:false);
        (* Transitive free reference through an intermediate [let rec mid] that
           neither binds nor mentions [h]. *)
        let transitive =
          let mid_sch = [m], [eq (lin m) (lin k)], Fun (num_v m, unit_t) in
          let mid_body =
            Lam (None,
                 [PVar ("w", loc), [],
                  Letrec (None, (g_sch, false, Written), "g", g_body,
                          App (Var ("g", loc), Var ("w", loc), loc), loc)], loc) in
          let loop_body =
            Lam (None,
                 [PVar ("x", loc), [],
                  Letrec (None, (mid_sch, false, Inferred), "mid", mid_body,
                          App (Var ("mid", loc), Var ("x", loc), loc), loc)], loc) in
          let f_body =
            Lam (None,
                 [PVar ("y", loc), [],
                  Letrec (None, (loop_sch, false, Inferred), "loop", loop_body, unit_e, loc)],
                 loc) in
          let f_sch = [h], [leq (lin h) (cst (-1))], Fun (num_v h, unit_t) in
          [ILetRecVal (None, "f", f_body, f_sch, [], no_choices, Inferred, loc)] in
        check_case
          ~headers:["; inv_f_loop: f_loop : Integer k → (), over k, h\n"]
          ~ex_heads:0 ~expected_verdict:"sat"
          transitive;
        (* When [mid] binds its own [h] shadowing [loop]'s [h], [loop] drops its
           unused [h] (keeping [loop 0] free of existential heads) while [mid]
           keeps its [h] for [g]. *)
        let shadowed_by_mid =
          let mid_sch = [m; h], [leq (cst 0) (lin h); leq (lin h) (lin m)],
                        Fun (num_v m, unit_t) in
          let mid_body =
            Lam (None,
                 [PVar ("w", loc), [],
                  Letrec (None, (g_sch, false, Inferred), "g", g_body,
                          App (Var ("g", loc), Var ("w", loc), loc), loc)], loc) in
          let loop_body =
            Lam (None,
                 [PVar ("x", loc), [],
                  Letrec (None, (mid_sch, false, Inferred), "mid", mid_body, unit_e, loc)], loc) in
          let f_body =
            Lam (None,
                 [PVar ("y", loc), [],
                  Letrec (None, (loop_sch, false, Inferred), "loop", loop_body,
                          App (Var ("loop", loc), Arith (Num 0, loc), loc), loc)], loc) in
          let f_sch = [n], [], Fun (num_v n, unit_t) in
          [ILetRecVal (None, "f", f_body, f_sch, [], no_choices, Inferred, loc)] in
        check_case
          ~headers:["; inv_f_loop: f_loop : Integer k → (), over k, n\n";
                    "; inv_f_loop_mid: f_loop_mid : Integer m → (), over m, h, n, k\n"]
          ~ex_heads:0 ~expected_verdict:"sat"
          shadowed_by_mid;
        (* [mid]'s [h] shadows only [mid]'s body, not its continuation [e2]: a
           sibling [g] in [mid]'s continuation still references [loop]'s [h]. *)
        let continuation_ref =
          let mid_sch = [m; h], [leq (cst 0) (lin h); leq (lin h) (lin m)],
                        Fun (num_v m, unit_t) in
          let mid_body = Lam (None, [PVar ("w", loc), [], unit_e], loc) in
          let loop_body =
            Lam (None,
                 [PVar ("x", loc), [],
                  Letrec (None, (mid_sch, false, Inferred), "mid", mid_body,
                          Letrec (None, (g_sch, false, Written), "g", g_body,
                                  App (Var ("g", loc), Var ("x", loc), loc), loc), loc)], loc) in
          let f_body =
            Lam (None,
                 [PVar ("y", loc), [],
                  Letrec (None, (loop_sch, false, Inferred), "loop", loop_body, unit_e, loc)],
                 loc) in
          let f_sch = [h], [leq (lin h) (cst (-1))], Fun (num_v h, unit_t) in
          [ILetRecVal (None, "f", f_body, f_sch, [], no_choices, Inferred, loc)] in
        check_case
          ~headers:["; inv_f_loop: f_loop : Integer k → (), over k, h\n";
                    "; inv_f_loop_mid: f_loop_mid : Integer m → (), over m, k\n"]
          ~ex_heads:0 ~expected_verdict:"sat"
          continuation_ref;
        (* Toplevel [ILetRecVal] whose numeric-only binder [h] is referenced
           free by a nested [let rec g]. Under the default [Entry_inferred],
           reusing [h] in the entry rule avoids a spurious existential head so
           Spacer solves the clauses as sat. *)
        let toplevel_ref =
          let f_body =
            Lam (None,
                 [PVar ("x", loc), [],
                  Letrec (None, (g_sch, false, Inferred), "g", g_body,
                          App (Var ("g", loc), Var ("x", loc), loc), loc)], loc) in
          [ILetRecVal (None, "f", f_body, loop_sch, [], no_choices, Inferred, loc)] in
        check_case
          ~headers:["; pre_f: f : Integer k → (), over k, h\n";
                    "; inv_f_g: f_g : Integer j → (), over j, k, h\n"]
          ~ex_heads:0 ~expected_verdict:"sat"
          toplevel_ref;
        (* A called local function whose predicate takes only a retained hidden
           binder [h] generates [∃h. inv_f_loop(h)] at the call site; the
           [inhabitation] filter must keep that real call obligation. *)
        let hidden_only_called =
          let hidden_sch = [h], [leq (cst 0) (lin h); leq (lin h) (cst 0)],
                           Fun (unit_t, unit_t) in
          let loop_body =
            Lam (None,
                 [PCons (tuple, [], loc), [],
                  Letrec (None, (g_sch, false, Written), "g", g_body,
                          App (Var ("g", loc), Arith (Num 0, loc), loc), loc)], loc) in
          let f_body =
            Lam (None,
                 [PCons (tuple, [], loc), [],
                  Letrec (None, (hidden_sch, false, Inferred), "loop", loop_body,
                          App (Var ("loop", loc), unit_e, loc), loc)], loc) in
          let f_sch = [], [], Fun (unit_t, unit_t) in
          [ILetRecVal (None, "f", f_body, f_sch, [], no_choices, Inferred, loc)] in
        check_case
          ~headers:["; inv_f_loop: f_loop : () → (), over h\n"]
          ~ex_heads:1 ~expected_verdict:"unknown"
          hidden_only_called);

    "#255: Horn.typ_str keeps Alien sums and long lattice terms on one header line" >:: (fun () ->
        let open Terms in
        let loc = Defs.dummy_loc in
        let h = Defs.VNam (Defs.Int_sort, "h") in
        let num_v v = TCons (integertype, [TVar v]) in
        let unit_t = TCons (tuple, []) in
        let unit_e = Cons (tuple, [], loc) in
        let leq a b = a_num (NumDefs.Leq (a, b, loc)) in
        let lin v = NumDefs.Lin (1, 1, v) in
        let cst i = NumDefs.Cst (i, 1) in
        (* An unrewritten existential parameter [Ex1 (h + 1)] contains an [Alien]
           numeric sum whose break hint must not split the SMT-LIB header comment. *)
        let h_plus_1 = num (NumDefs.Add [lin h; cst 1]) in
        export_and_check_annot ~validate_model:true
          ~headers:["; inv_f_loop: f_loop : Ex1 (h + 1) → (), over h\n"]
          (surviving_ex_shadow ~h h_plus_1);
        assert_equal ~printer:Fun.id "Ex1 (h + 1)"
          (Horn.typ_str (TCons (Extype 1, [h_plus_1])));
        (* A lattice term longer than [Format.str_formatter]'s 78-column margin also
           stays on a single header line instead of wrapping at its hov-box breaks. *)
        let cap_names = [
          "CapabilityAlpha1"; "CapabilityBeta2"; "CapabilityGamma3";
          "CapabilityDelta4"; "CapabilityEpsilon5";
        ] in
        let long_join =
          let open LatticeDefs in
          List.fold_right (fun name acc ->
              match acc with
              | None -> Some (Const name)
              | Some rhs -> Some (Join (Const name, rhs)))
            cap_names None
          |> Option.get in
        let expected_join = String.concat " ⊔ " cap_names in
        let long_join_ty = Alien (Lattice_term long_join) in
        assert_bool "expected join string to exceed 78-column default margin"
          (String.length expected_join > 78);
        let long_lat_annot =
          let cap_ty = TCons (CNam "Cap", [long_join_ty]) in
          let f_sch = [h], [leq (cst 1) (lin h)], Fun (cap_ty, Fun (num_v h, unit_t)) in
          let f_body =
            Lam (None,
                 [PVar ("c", loc), [],
                  Lam (None, [PVar ("x", loc), [], unit_e], loc)], loc) in
          [ILatticeDecl (None, List.map (fun s -> [s]) cap_names, loc);
           ITypConstr (None, CNam "Cap", [Defs.Lattice_sort], None, loc);
           ILetVal (None, PVar ("f", loc), f_body, f_sch, ["f", f_sch], no_choices, Inferred, loc)] in
        export_and_check_annot ~validate_model:true
          ~headers:["; pre_f: f : Cap (" ^ expected_join ^ ") → Integer h → (), over h\n"]
          long_lat_annot;
        assert_equal ~printer:Fun.id expected_join (Horn.typ_str long_join_ty));

    "the clauses assume the derived bounds of datatype arguments" >:: (fun () ->
        let source = CheckerTest.fixture_source "constructor_value_bounds" in
        let annot, _ = export source in
        check_answer annot);

    "a missing solver names the datatype bounds needed by the export" >:: (fun () ->
        let annot = infer "datatype Packet : int\n\
                           datacons Pack : ∀n[0≤n]. Integer n ⟶ Packet n\n" in
        let saved = !Checker.solver_command in
        Checker.solver_command := "invargent-no-such-solver -in";
        Fun.protect ~finally:(fun () -> Checker.solver_command := saved) (fun () ->
            match Horn.export ~source:"test" annot with
            | () -> assert_failure "the export ran without a solver"
            | exception Defs.Report_toplevel (msg, _) ->
              assert_bool msg (contains msg "Horn clauses need a solver to derive datatype bounds")));

    "#1311: the export ends when its solver goes silent" >:: (fun () ->
        let annot = infer "datatype Packet : int\n\
                           datacons Pack : ∀n[0≤n]. Integer n ⟶ Packet n\n" in
        InvarGenTTest.with_export_dir ~prefix:"invargent_silent_" (fun dir ->
            let solver = InvarGenTTest.write_silent_solver ~name:"z3" dir ~answers:1 in
            (* The export sets no time limit, whatever the user's is. *)
            List.iter (fun rlimit ->
                InvarGenTTest.with_checker_settings ~rlimit ~timeout_ms:1000 solver (fun () ->
                    match Horn.export ~source:"test" annot with
                    | () -> assert_failure "a silent solver derived bounds"
                    | exception Defs.Report_toplevel (msg, _) ->
                      assert_bool msg (contains msg "Checker: z3 has not answered for ")))
              [10; 0]));

    "a local package takes the indices of the enclosing definition" >:: (fun () ->
        (* heapify opens packages for largest1 and largest2 with let ... in;
           their parameters are heapify's indices and largest1's index. *)
        let source = CheckerTest.fixture_source "liquid_heapsort" in
        let annot, text = export source in
        assert_header text "; post_3: Ex3 : Integer j → Ex3 (n, k, i), over j, n, k, i";
        assert_header text "; post_5: Ex5 : Integer j → Ex5 (n, k, i, m), over j, n, k, i, m";
        assert_header text "; Existential heads: 0.";
        check_answer annot);

    "an index chosen at a call without an equation is an existential head" >:: (fun () ->
        (* keep PairLive chooses i and j with i + j = 0 and nothing else. *)
        let _, text = export (CheckerTest.fixture_source "coherent_negative_guards") in
        assert_header text "; Existential heads: 1.";
        assert_bool "the head chooses a rational index"
          (contains text "(exists ((|n_"));

    "#149: integer-only nonlinear programs export with nonlinear header and check" >:: (fun () ->
        let source = CheckerTest.fixture_source "matrix_flatten" in
        let annot, text = export source in
        assert_header text "; Arithmetic: nonlinear.";
        check_answer annot;
        (* A non-recursive integer-only nonlinear CHC program exports without
           existential heads, Spacer solves it as sat, and the checker validates the model. *)
        let core = {|
datatype Box : int
datacons Mk : ∀n[0 ≤ n]. Box n
let id = function Mk -> Mk
let make : ∀n, m[0 ≤ n * m]. Box (n * m) → Box (n * m) = fun b -> id b
|} in
        with_export core (fun core_annot core_file core_text ->
            assert_header core_text "; Arithmetic: nonlinear.";
            assert_header core_text "; Existential heads: 0.";
            check_answer core_annot;
            with_spacer core_file (fun verdict model ->
                assert_equal ~printer:Fun.id "sat" verdict;
                check_model core_annot model));
        (* Products that cancel to an affine form stay linear in the header. *)
        let cancelled = {|
datatype Box : int
datacons Mk : ∀n, m[0 ≤ n]. Box (n * m + -n * m + n)
let rec id = function Mk -> Mk
|} in
        let _, lin_text = export cancelled in
        assert_bool ("cancelled product should not mark nonlinear:\n" ^ lin_text)
          (not (contains lin_text "; Arithmetic: nonlinear.")));

    "#149: Horn refuses nonlinear rational programs before touching output file" >:: (fun () ->
        let src = {|
datatype R : num
datacons Mk : ∀x[x * x = 2]. R x
let id : ∀x[x * x = 2]. R x → R x = fun r -> r
|} in
        Terms.reset_state ();
        Infer.reset_state ();
        let program = Parser.program Lexer.token (Lexing.from_string src) in
        let _, annot = InvarGenTTest.infer_program ~check:false program in
        with_temp_file ~prefix:"invargent_sentinel_" ".smt2" (fun sentinel ->
            with_temp_file ~prefix:"invargent_empty_" ".model" (fun model ->
              List.iter (fun int ->
                  let mode = if int then "-horn_int" else "default" in
                  Out_channel.with_open_text sentinel (fun ch -> output_string ch "UNTOUCHED");
                  (match with_settings ~int ~output:sentinel (fun () -> Horn.export ~source:"test" annot) with
                   | () -> assert_failure ("expected Horn.export to refuse nonlinear rational program in " ^ mode)
                   | exception Defs.Report_toplevel (msg, Some _) ->
                     assert_bool msg (contains msg "nonlinear rational")
                   | exception Defs.Report_toplevel (msg, None) ->
                     assert_failure ("expected located error, got: " ^ msg));
                  assert_equal ~printer:Fun.id "UNTOUCHED" (InvarGenTTest.input_file sentinel);
                  (match check_answer ~int annot with
                   | () -> assert_failure ("expected Horn.check_answer to refuse nonlinear rational program in " ^ mode)
                   | exception Defs.Report_toplevel (msg, Some _) ->
                     assert_bool msg (contains msg "nonlinear rational")
                   | exception Defs.Report_toplevel (msg, None) ->
                     assert_failure ("expected located error, got: " ^ msg));
                  (match check_model ~int annot model with
                   | () -> assert_failure ("expected Horn.check_model to refuse nonlinear rational program in " ^ mode)
                   | exception Defs.Report_toplevel (msg, Some _) ->
                     assert_bool msg (contains msg "nonlinear rational")
                   | exception Defs.Report_toplevel (msg, None) ->
                     assert_failure ("expected located error, got: " ^ msg)))
                [false; true])));

    "#257: -horn_model rejects planted nonlinear Real define-fun and accepts linear models" >:: (fun () ->
        (* Integer-only nonlinear program (; Arithmetic: nonlinear.) that also
           carries a [num] predicate with an existential head. *)
        let src = {|
datatype Box : int
datacons Mk : ∀n[0 ≤ n]. Integer n ⟶ Box n
datatype PairGate : num * num
datacons PairLive : ∀x, y[x + y = 0]. PairGate (x, y)
datacons Zero : PairGate (0, 0)
let id = function Mk v -> Mk v
let make : ∀n, m[0 ≤ n * m]. Box (n * m) → Box (n * m) = fun b -> id b
let keep = function PairLive -> True | Zero -> assert false
let pair = keep PairLive
|} in
        let annot, text = export src in
        assert_header text "; Arithmetic: nonlinear.";
        assert_header text "; Existential heads: 1.";
        check_answer annot;
        let with_model content k =
          with_temp_file ~prefix:"invargent_m257_" ".model" (fun file ->
              Out_channel.with_open_text file (fun ch -> output_string ch content);
              k file) in
        (* 1. Valid linear Real + integer model (with a nullary Real constant helper
           and an unused nonlinear helper) is accepted. *)
        with_model
          "sat\n(\n\
          \  (define-fun unused_sq ((x!0 Real)) Real (* x!0 x!0))\n\
          \  (define-fun coeff () Real 2.0)\n\
          \  (define-fun pre_id ((x!0 Int)) Bool (<= 0 x!0))\n\
          \  (define-fun pre_keep ((x!0 Real) (x!1 Real)) Bool (<= 1.0 (* coeff x!0)))\n\
          )\n"
          (fun m -> check_model annot m);
        (* 2. Bogus linear Real model is still definitely refuted, not undecided. *)
        with_model
          "sat\n(\n\
          \  (define-fun pre_id ((x!0 Int)) Bool (<= 0 x!0))\n\
          \  (define-fun pre_keep ((x!0 Real) (x!1 Real)) Bool true)\n\
          )\n"
          (fun m ->
              match check_model annot m with
              | () -> assert_failure "bogus linear model must be rejected"
              | exception Checker.Rejected { refuted = true; _ } -> ()
              | exception Checker.Rejected { refuted = false; msg; _ } ->
                assert_failure ("expected refuted for bogus linear model, got undecided:\n" ^ msg));
        (* 3. Planted quantifier-free nonlinear Real define-fun (x*x = 2 has only
           irrational roots) must be rejected as undecided, not accepted. *)
        with_model
          "sat\n(\n\
          \  (define-fun pre_id ((x!0 Int)) Bool (<= 0 x!0))\n\
          \  (define-fun pre_keep ((x!0 Real) (x!1 Real)) Bool (= (* x!0 x!0) 2.0))\n\
          )\n"
          (fun m ->
              match check_model annot m with
              | () -> assert_failure "planted nonlinear Real model must not be accepted"
              | exception Checker.Rejected { refuted = false; msg; _ } ->
                assert_bool ("expected nonlinear rational witness reason, got:\n" ^ msg)
                  (contains msg "nonlinear rational witness")
              | exception Checker.Rejected { refuted = true; msg; _ } ->
                assert_failure ("expected undecided, got refuted:\n" ^ msg)));

    "#257: -horn_model rejects quantified nonlinear Real define-fun on Int-only program" >:: (fun () ->
        let int_only_src = {|
datatype Box : int
datacons Mk : ∀n[0 ≤ n]. Integer n ⟶ Box n
let id = function Mk v -> Mk v
let make : ∀n, m[0 ≤ n * m]. Box (n * m) → Box (n * m) = fun b -> id b
|} in
        let int_annot, int_text = export int_only_src in
        assert_header int_text "; Arithmetic: nonlinear.";
        assert_header int_text "; Existential heads: 0.";
        with_temp_file ~prefix:"invargent_m257q_" ".model" (fun file ->
          Out_channel.with_open_text file (fun ch ->
              output_string ch
                "sat\n(\n\
                \  (define-fun pre_id ((x!0 Int)) Bool \
                     (and (<= 0 x!0) (exists ((y Real)) (= (* y y) 2.0))))\n\
                )\n");
          match check_model int_annot file with
          | () -> assert_failure "planted quantified nonlinear Real model must not be accepted"
          | exception Checker.Rejected { refuted = false; msg; _ } ->
            assert_bool ("expected nonlinear rational quantifier reason, got:\n" ^ msg)
              (contains msg "nonlinear rational quantifier in declarations")
          | exception Checker.Rejected { refuted = true; msg; _ } ->
            assert_failure ("expected undecided, got refuted:\n" ^ msg)));
    "order sort ground elements and Bot/Top user names export and validate" >:: (fun () ->
        let loc = Defs.dummy_loc in
        let ground = Terms.A (Terms.Order_atom (OrderDefs.Leq (OrderDefs.Const "Public", OrderDefs.Const "Secret", loc))) in
        assert_bool "ground declared order constant triggers datatype decl"
          (Smt.mentions_datatypes (Smt.atom ground));
        let source = {|
order Bot <= Top
datatype L : order
datacons LBot : L Bot
datacons LTop : L Top
datatype Gate
datacons MkGate : ∀o, p[o <= p]. L o * L p ⟶ Gate
let gate = fun x y -> MkGate (x, y)
let ok = gate LBot LTop
|} in
        let annot, text = export source in
        assert_bool "disjoint OC_Bot prefix in SMT" (contains text "|OC_Bot|");
        assert_bool "disjoint OC_Top prefix in SMT" (contains text "|OC_Top|");
        assert_bool "O_Bot extremum preserved" (contains text "O_Bot");
        check_answer annot;
        (* Hidden order witness survives Horn abstraction and validates cleanly. *)
        let box_src = {|
order Public <= Secret
datatype Box
datacons MkBox : ∀o[Secret <= o]. Bool ⟶ Box
let rec make_box : Bool → Box = fun b -> MkBox b
|} in
        let box_annot, box_text = export box_src in
        assert_header box_text "; Existential heads: 0.";
        check_answer box_annot);

    "#26: lattice+numeric Horn export/replay across extension and universal cex polarity" >:: (fun () ->
        let source = {|
lattice Read, Write
datatype Cap : lattice
datacons CRead : Cap Read
datacons CWrite : Cap Write
datacons CBoth : ∀e, f. Cap e * Cap f ⟶ Cap (e ⊔ f)
datatype Request : lattice * int
datacons Req : ∀e, n[0 ≤ n]. Cap e * Integer n ⟶ Request (e, n)
external let dispatch : ∀e, n[Read ⊔ Write ≤ e ∧ 1 ≤ n]. Request (e, n) → Bool = "fun _ -> true"
let submit = fun cap count -> dispatch (Req (cap, count))
lattice Admin
let ok = submit (CBoth (CRead, CWrite)) 2
|} in
        let annot, text = export source in
        assert_bool "Horn uses LC_fn_Read" (contains text "|LC_fn_Read|");
        assert_bool "Horn uses universal LC_cex_Read" (contains text "(|LC_cex_Read| Bool)");
        assert_bool "Horn does not emit global declare-const LC_cex"
          (not (contains text "(declare-const |LC_cex_"));
        check_answer annot;
        (* Verify Z3 Spacer solves the exported Horn file and the model passes Checker. *)
        with_temp_file ~prefix:"invargent_lat_horn_" ".smt2" (fun smt_file ->
            with_temp_file ~prefix:"invargent_lat_horn_" ".model" (fun model_file ->
              with_settings ~output:smt_file (fun () -> Horn.export ~source:"lat_test" annot);
              let cmd = Printf.sprintf "z3 %s -model > %s"
                  (Filename.quote smt_file) (Filename.quote model_file) in
              assert_equal 0 (Sys.command cmd);
              let out = InvarGenTTest.input_file model_file in
              assert_bool ("expected sat from z3 Spacer, got:\n" ^ out)
                (String.starts_with ~prefix:"sat" (String.trim out));
              check_model annot model_file));
        (* Verify Z3 Spacer rejects a bogus [A meet B <= Bot] Horn query under universal LC_cex. *)
        let lat = match LatticeDefs.build_poset [["A"]; ["B"]] with
          | Ok p -> p | Error m -> assert_failure m in
        let lc = Defs.dummy_loc in
        let bogus_atom = Terms.A (Terms.Lattice_atom (
            LatticeDefs.Leq (LatticeDefs.Meet (LatticeDefs.Const "A", LatticeDefs.Const "B"),
                             LatticeDefs.Bot, lc))) in
        let bogus_ob = {
          Checker.univ = [];
          prems = [];
          goal = Checker.Atoms [
              Checker.mk_leaf ~ctx:{ item = "bogus"; arm = None } ~what:"bogus" bogus_atom
            ];
        } in
        let bogus_cls = Smt.with_horn_lattice (fun () ->
            Horn.clauses_of_obligation ~lattice:lat bogus_ob) in
        with_temp_file ~prefix:"invargent_lat_bogus_" ".smt2" (fun bogus_smt ->
            with_temp_file ~prefix:"invargent_lat_bogus_" ".out" (fun bogus_out ->
              Out_channel.with_open_text bogus_smt (fun ch ->
                  Printf.fprintf ch "(set-logic HORN)\n%s\n"
                    (Smt.declare_types ~lattice:lat ~horn:true [Terms.tuple, []]);
                  List.iter (fun c -> Printf.fprintf ch "(assert %s)\n" c.Horn.text) bogus_cls;
                  Printf.fprintf ch "(check-sat)\n");
              let cmd = Printf.sprintf "z3 %s > %s"
                  (Filename.quote bogus_smt) (Filename.quote bogus_out) in
              assert_equal 0 (Sys.command cmd);
              let verdict = String.trim (InvarGenTTest.input_file bogus_out) in
              assert_equal ~printer:Fun.id "unsat" verdict));
        (* Verify declaration scope is preserved in Horn export and model replay when a
           later [lattice Sub <= A, Sub <= B] makes an earlier [A meet B = Bot] impossible. *)
        let scoped_src = {|
lattice A, B
datatype Disj
datacons MkDisj : ∀a[A ⊓ B = ⊥]. a ⟶ Disj
external let need_pos : ∀n[1 ≤ n]. Integer n → Bool = "fun _ -> true"
let check_early = fun d n -> match d with MkDisj _ -> need_pos n
lattice Sub ≤ A, Sub ≤ B
let later_ok = need_pos 2
|} in
        let sc_annot, sc_text = export scoped_src in
        assert_bool ("expected masked leq_k2 in Horn export:\n" ^ sc_text)
          (contains sc_text "leq_k2");
        check_answer sc_annot;
        (* A bogus model [pre_check_early(n) = true] must be rejected by BOTH Z3 Spacer
           (on the exported Horn file) and [Horn.check_model] (even though A meet B = Bot
           is impossible in the final lattice with Sub). *)
        with_temp_file ~prefix:"invargent_lat_scoped_" ".model" (fun bogus_model ->
          Out_channel.with_open_text bogus_model (fun ch ->
              Printf.fprintf ch "(define-fun |pre_check_early| ((x!0 Int)) Bool true)\n");
          (match check_model sc_annot bogus_model with
           | () -> assert_failure "Horn.check_model must reject bogus model on earlier A meet B = Bot branch"
           | exception Checker.Rejected { refuted = true; _ } -> ()
           | exception Checker.Rejected { refuted = false; msg; _ } ->
             assert_failure ("expected refuted, got undecided:\n" ^ msg))));
    "Horn.clauses_of_obligation filters inhabitation by leaf.kind, not leaf.what" >:: (fun () ->
        let saved_preds = Hashtbl.fold (fun k v acc -> (k, v) :: acc) Smt.predicates [] in
        Fun.protect
          ~finally:(fun () ->
              Hashtbl.reset Smt.predicates;
              List.iter (fun (k, v) -> Hashtbl.replace Smt.predicates k v) saved_preds)
          (fun () ->
              Hashtbl.reset Smt.predicates;
              Hashtbl.replace Smt.predicates 0 ("p_test", [Defs.Int_sort]);
              let n = Defs.VNam (Defs.Int_sort, "n") in
              let atom = Smt.pred_atom 0 [Terms.TVar n] Defs.dummy_loc in
              let ctx = { Checker.item = "test"; arm = None } in
              let mk_ob ~sat kind what =
                let leaf = Checker.mk_leaf ~ctx ~kind ~what atom in
                let goal = if sat then Checker.SatEx ([n], Checker.Atoms [leaf])
                  else Checker.Ex ([n], Checker.Atoms [leaf]) in
                { Checker.univ = []; prems = []; goal } in
              List.iter (fun sat ->
                  List.iter (fun kind ->
                      assert_equal []
                        (Horn.clauses_of_obligation (mk_ob ~sat kind "requirement of foo")))
                    [Checker.Inhabitation; Checker.Bound_scheme];
                  List.iter (fun what ->
                      match Horn.clauses_of_obligation (mk_ob ~sat Checker.Other what) with
                      | [{ Horn.kind = Horn.Existential; _ }] -> ()
                      | cls ->
                        assert_failure
                          (Printf.sprintf
                             "expected 1 Existential clause for Other leaf (%s), got %d"
                             what (List.length cls)))
                    ["requirement"; "satisfiability of the type of foo"])
                [false; true]));
    "#480: Horn.export publishes atomically via a temporary sibling" >:: (fun () ->
        InvarGenTTest.with_export_dir ~prefix:"invargent_horn_" (fun dir ->
            let annot = infer "let x = 1\n" in
            let out = Filename.concat dir "out.smt2" in
            let old = Filename.concat dir "old.smt2" in
            Out_channel.with_open_text out (fun ch -> output_string ch "previous export\n");
            Unix.chmod out 0o600;
            Unix.link out old;
            with_settings ~output:out (fun () -> Horn.export ~source:"test" annot);
            let text = InvarGenTTest.input_file out in
            assert_header_commented text;
            assert_bool ("exported file ends with single newline after (check-sat):\n" ^ text)
              (String.ends_with ~suffix:"\n(check-sat)\n" text
               && not (String.ends_with ~suffix:"\n\n" text));
            assert_equal ~msg:"hard link keeps the previous inode's text"
              ~printer:Fun.id "previous export\n" (InvarGenTTest.input_file old);
            assert_bool "replacement is a new inode"
              ((Unix.stat out).Unix.st_ino <> (Unix.stat old).Unix.st_ino);
            assert_equal ~msg:"replaced export keeps its 0600 mode"
              ~printer:(Printf.sprintf "%o") 0o600 (Unix.stat out).Unix.st_perm;
            assert_equal ~msg:"no temporary sibling remains"
              ~printer:InvarGenTTest.pr_listing ["old.smt2"; "out.smt2"]
              (InvarGenTTest.listing dir);
            (* Symlink to a regular file is refused before opening, leaving prior bytes intact. *)
            let target = Filename.concat dir "target.smt2" in
            let link = Filename.concat dir "link.smt2" in
            Out_channel.with_open_text target (fun ch -> output_string ch "prior target\n");
            Unix.symlink "target.smt2" link;
            assert_raises
              (Sys_error (link ^ ": refusing non-atomic export through symbolic link"))
              (fun () ->
                 with_settings ~output:link (fun () -> Horn.export ~source:"test" annot));
            assert_equal ~msg:"symlink stays a symlink"
              Unix.S_LNK (Unix.lstat link).Unix.st_kind;
            assert_equal ~msg:"prior target bytes survive refused symlink export"
              ~printer:Fun.id "prior target\n" (InvarGenTTest.input_file target);
            (* Dangling symlink is also refused without creating its target. *)
            let dangling = Filename.concat dir "dangling.smt2" in
            let missing_target = Filename.concat dir "absent.smt2" in
            Unix.symlink "absent.smt2" dangling;
            assert_raises
              (Sys_error (dangling ^ ": refusing non-atomic export through symbolic link"))
              (fun () ->
                 with_settings ~output:dangling (fun () -> Horn.export ~source:"test" annot));
            assert_bool "dangling symlink target is not created"
              (not (Sys.file_exists missing_target));
            (* Writable regular file in a 0555 directory is refused before opening,
               leaving prior bytes intact (root bypasses 0555). *)
            if Unix.geteuid () <> 0 then (
              let locked = Filename.concat dir "locked" in
              Unix.mkdir locked 0o755;
              let inside = Filename.concat locked "out.smt2" in
              Out_channel.with_open_text inside (fun ch -> output_string ch "prior locked\n");
              Unix.chmod locked 0o555;
              assert_raises
                (Sys_error (inside ^ ": " ^ Unix.error_message Unix.EACCES))
                (fun () ->
                   with_settings ~output:inside (fun () -> Horn.export ~source:"test" annot));
              assert_equal ~msg:"prior bytes survive refused export in read-only directory"
                ~printer:Fun.id "prior locked\n" (InvarGenTTest.input_file inside));
            (* Genuine stream destinations still stream in place. *)
            with_settings ~output:"/dev/null" (fun () -> Horn.export ~source:"test" annot);
            let fifo = Filename.concat dir "stream.smt2" in
            Unix.mkfifo fifo 0o644;
            let reader = Unix.openfile fifo [Unix.O_RDONLY; Unix.O_NONBLOCK] 0 in
            Fun.protect ~finally:(fun () -> Unix.close reader) (fun () ->
                with_settings ~output:fifo (fun () -> Horn.export ~source:"test" annot);
                let buf = Bytes.create 4096 in
                let n = Unix.read reader buf 0 4096 in
                let streamed = Bytes.sub_string buf 0 n in
                assert_bool "FIFO receives the Horn export"
                  (String.ends_with ~suffix:"\n(check-sat)\n" streamed));
            assert_equal ~msg:"FIFO stays a FIFO"
              Unix.S_FIFO (Unix.lstat fifo).Unix.st_kind;
            let fifo_link = Filename.concat dir "stream_link.smt2" in
            Unix.symlink "stream.smt2" fifo_link;
            let reader2 = Unix.openfile fifo [Unix.O_RDONLY; Unix.O_NONBLOCK] 0 in
            Fun.protect ~finally:(fun () -> Unix.close reader2) (fun () ->
                with_settings ~output:fifo_link (fun () -> Horn.export ~source:"test" annot);
                let buf = Bytes.create 4096 in
                let n = Unix.read reader2 buf 0 4096 in
                assert_bool "symlink to FIFO receives the Horn export"
                  (String.ends_with ~suffix:"\n(check-sat)\n" (Bytes.sub_string buf 0 n)));
            (* Strict stream open neither creates an absent path nor truncates a
               regular file if a pathname changes after lstat/stat. *)
            let vanished = Filename.concat dir "vanished.smt2" in
            assert_raises
              (Sys_error (vanished ^ ": " ^ Unix.error_message Unix.ENOENT))
              (fun () -> ignore (Aux.open_stream_for_write vanished));
            assert_bool "strict stream open does not create an absent file"
              (not (Sys.file_exists vanished));
            assert_raises
              (Sys_error (target ^ ": destination changed to non-stream file"))
              (fun () -> ignore (Aux.open_stream_for_write target));
            assert_equal ~msg:"strict stream open does not truncate a regular file"
              ~printer:Fun.id "prior target\n" (InvarGenTTest.input_file target);
            assert_raises
              (Sys_error (link ^ ": destination changed to non-stream file"))
              (fun () -> ignore (Aux.open_stream_for_write link));
            assert_equal ~msg:"strict stream open through symlink keeps target bytes"
              ~printer:Fun.id "prior target\n" (InvarGenTTest.input_file target);
            (* A 255-byte filename still publishes through the short fallback prefix. *)
            let long_out = Filename.concat dir (String.make 250 'h' ^ ".smt2") in
            with_settings ~output:long_out (fun () -> Horn.export ~source:"test" annot);
            assert_bool "255-byte export succeeds"
              (String.ends_with ~suffix:"\n(check-sat)\n" (InvarGenTTest.input_file long_out))));
    "#468: rigid and flexible _ written schemes export exact guards to Horn clauses" >:: (fun () ->
        let assert_exact_lb label lb (vs, phi, _ty) =
          match vs with
          | [v] ->
            let loc = Defs.dummy_loc in
            let expected = [Terms.a_num (NumDefs.Leq (NumDefs.Cst (lb, 1), NumDefs.Lin (1, 1, v), loc))] in
            let ty = Terms.TCons (Terms.integertype, [Terms.TVar v]) in
            assert_bool (label ^ ": exported guard must be entailed by exact bound " ^ string_of_int lb)
              (Contract.covers_written_domain ([v], expected, ty) ([v], phi, ty));
            assert_bool (label ^ ": exported guard must entail exact bound " ^ string_of_int lb)
              (Contract.covers_written_domain ([v], phi, ty) ([v], expected, ty))
          | _ -> assert_failure (label ^ ": expected single index binder") in
        (* Single walker for the local [loop] binding inside [f]; fails
           explicitly if the expected AST shape changes. *)
        let map_local_letrec ~target ~f expr =
          let found = ref false in
          let rec walk = function
            | Terms.Letrec (docu, info, x, e1, e2, loc) when x = target ->
              found := true;
              Terms.Letrec (docu, f info loc, x, e1, e2, loc)
            | Terms.Letrec (docu, info, x, e1, e2, loc) ->
              Terms.Letrec (docu, info, x, walk e1, walk e2, loc)
            | Terms.Lam (docu, cls, loc) ->
              Terms.Lam (docu, List.map (fun (p, gs, b) -> p, gs, walk b) cls, loc)
            | Terms.ExLam (docu, cls, loc) ->
              Terms.ExLam (docu, List.map (fun (p, gs, b) -> p, gs, walk b) cls, loc)
            | Terms.Letin (docu, p, e1, e2, loc) ->
              Terms.Letin (docu, p, walk e1, walk e2, loc)
            | Terms.App (e1, e2, loc) ->
              Terms.App (walk e1, walk e2, loc)
            | Terms.Arith (op, loc) ->
              Terms.Arith (Terms.map_arith walk op, loc)
            | Terms.Cons (c, es, loc) ->
              Terms.Cons (c, List.map walk es, loc)
            | Terms.RuntimeFailure (e, loc) ->
              Terms.RuntimeFailure (walk e, loc)
            | Terms.AssertLeq (t1, t2, e, loc) ->
              Terms.AssertLeq (t1, t2, walk e, loc)
            | Terms.AssertEqty (t1, t2, e, loc) ->
              Terms.AssertEqty (t1, t2, walk e, loc)
            | (Terms.Var _ | Terms.String _
              | Terms.AssertFalse _ | Terms.Hole _) as e -> e in
          let expr' = walk expr in
          if not !found then
            assert_failure ("local let rec " ^ target ^ " not found in expression");
          expr' in
        let find_local_letrec target expr =
          let hit = ref None in
          ignore (map_local_letrec ~target
                    ~f:(fun ((sch, _, prov) as info) _loc -> hit := Some (sch, prov); info)
                    expr);
          match !hit with
          | Some res -> res
          | None -> assert_failure ("local let rec " ^ target ^ " missing after match") in
        let strengthen_f_guard lb annot =
          List.map (function
              | Terms.ILetRecVal (docu, "f", e, (([v] as vs), _, ty), tests, elim, prov, loc) ->
                let phi' = [Terms.a_num (NumDefs.Leq (NumDefs.Cst (lb, 1), NumDefs.Lin (1, 1, v), loc))] in
                Terms.ILetRecVal (docu, "f", e, (vs, phi', ty), tests, elim, prov, loc)
              | item -> item) annot in
        let strengthen_loop_guard lb annot =
          let found_f = ref false in
          let annot' =
            List.map (function
                | Terms.ILetRecVal (docu, "f", e, sch, tests, elim, prov, loc) ->
                  found_f := true;
                  let e' = map_local_letrec ~target:"loop"
                      ~f:(fun (sch, flag, prov) loc ->
                          match sch with
                          | ([v] as vs), _, ty ->
                            let phi' = [Terms.a_num (NumDefs.Leq (NumDefs.Cst (lb, 1), NumDefs.Lin (1, 1, v), loc))] in
                            (vs, phi', ty), flag, prov
                          | _ -> assert_failure "local let rec loop: expected single index binder")
                      e in
                  Terms.ILetRecVal (docu, "f", e', sch, tests, elim, prov, loc)
                | item -> item) annot in
          if not !found_f then
            assert_failure "toplevel let rec f not found when strengthening local loop";
          annot' in
        let assert_answer_fails label annot =
          match check_answer annot with
          | () -> assert_failure (label ^ ": expected check_answer to fail")
          | exception Checker.Rejected { refuted = true; _ } -> ()
          | exception exn ->
            assert_failure (label ^ ": expected Checker.Rejected (refuted), got " ^ Printexc.to_string exn) in
        (* Rigid toplevel f (0 <= n) and rigid local loop (-2 <= i) have distinct
           bounds and boundary calls f 0 and loop (-2). *)
        let rigid_src = {|
external let need_neg2 : ∀k[-2 ≤ k]. Integer k → Bool = "fun _ -> true"
let rec f : ∀n[0 ≤ n]. Integer n → Bool = fun x ->
  let rec loop : ∀i[-2 ≤ i]. Integer i → Bool = fun y -> need_neg2 y in
  let _ = loop (-2) in
  loop x
let at_zero = f 0
|} in
        let rigid_annot, rigid_text = export rigid_src in
        Checker.check_program rigid_annot;
        assert_bool ("expected no unknown predicate pre_f for rigid scheme:\n" ^ rigid_text)
          (not (contains rigid_text "pre_f"));
        assert_bool ("expected no unknown predicate inv_f_loop for rigid local scheme:\n" ^ rigid_text)
          (not (contains rigid_text "inv_f_loop"));
        let abs_rigid, _ = Horn.abstract_program rigid_annot in
        (match List.find_map (function
             | Terms.ILetRecVal (_, "f", e, sch, _, _, prov, _) -> Some (e, sch, prov)
             | _ -> None) abs_rigid with
         | Some (e, f_sch, Terms.Written) ->
           assert_exact_lb "rigid f exported guard" 0 f_sch;
           (match find_local_letrec "loop" e with
            | loop_sch, Terms.Written ->
              assert_exact_lb "rigid local loop exported guard" (-2) loop_sch
            | _, Terms.Inferred ->
              assert_failure "expected Written local loop after Horn.abstract_program")
         | _ -> assert_failure "expected Written toplevel f after Horn.abstract_program");
        check_answer rigid_annot;
        assert_answer_fails "strengthened rigid f (1 <= n)" (strengthen_f_guard 1 rigid_annot);
        assert_answer_fails "strengthened rigid local loop (-1 <= i)"
          (strengthen_loop_guard (-1) rigid_annot);
        (* Flexible _ toplevel f calling need_nonneg (0 <= k) with boundary call f 0:
           exports the solved precondition 0 <= n as Written without pre_f. *)
        let flex_src = {|
external let need_nonneg : ∀k[0 ≤ k]. Integer k → Bool = "fun _ -> true"
let rec f : ∀n[_]. Integer n → Bool = fun x -> need_nonneg x
let at_zero = f 0
|} in
        let flex_annot, flex_text = export flex_src in
        Checker.check_program flex_annot;
        assert_bool ("expected no unknown predicate pre_f for written flexible scheme:\n" ^ flex_text)
          (not (contains flex_text "pre_f"));
        let abs_flex, _ = Horn.abstract_program flex_annot in
        (match List.find_map (function
             | Terms.ILetRecVal (_, "f", _, sch, _, _, prov, _) -> Some (sch, prov)
             | _ -> None) abs_flex with
         | Some (f_sch, Terms.Written) ->
           assert_exact_lb "flexible f exported solved guard" 0 f_sch
         | _ -> assert_failure "expected Written flexible f after Horn.abstract_program");
        check_answer flex_annot;
        assert_answer_fails "strengthened flexible f (1 <= n)" (strengthen_f_guard 1 flex_annot));

    "#767: Horn exports a 65x65 integer product in a type" >:: (fun () ->
        let _, _, vars, prod = TestFixtures.make_prod_source "n" "m" 65 in
        let annot = CheckerTest.annotated (Printf.sprintf
            "let rec large_int : ∀%s. Integer (%s) → Integer (%s) = fun v -> v"
            vars prod prod) in
        List.iter (fun int ->
            ignore (export_annot ~int annot);
            check_answer ~int annot)
          [false; true]);

    "#767: Horn keeps a 65x65 integer product factored in a precondition" >:: (fun () ->
        let _, _, vars, prod = TestFixtures.make_prod_source "n" "m" 65 in
        (* The identity leaves no clauses. Here the two bounds must survive
           in the query that proves the branch unreachable. *)
        let annot = CheckerTest.annotated (Printf.sprintf
            "let rec large_guard : ∀%s[0 ≤ %s ∧ %s ≤ -1]. () → () = fun () -> assert false"
            vars prod prod) in
        List.iter (fun int ->
            let text = export_annot ~int annot in
            assert_header text "; Arithmetic: nonlinear.";
            assert_bool "expected a product of sums" (contains text "(* (+ ");
            check_answer ~int annot)
          [false; true]);

    "#957: oversized integer equalities" >::: (
      let open TestFixtures.Oversized_guard in
      let check_invalid label src () =
        let bad_annot = CheckerTest.annotated src in
        List.iter (fun int ->
            let mode = if int then "-horn_int" else "default" in
            with_export_annot ~int bad_annot (fun file text ->
                assert_header text "; Clauses: 0 rules, 1 queries.";
                assert_header text "; Arithmetic: nonlinear.";
                if int then assert_header text "; Numbers: Int (-horn_int).";
                assert_bool (label ^ " (" ^ mode ^ "): expected a product of sums")
                  (contains text "(* (+ ");
                (match check_answer ~int bad_annot with
                 | () -> assert_failure (label ^ " (" ^ mode ^ "): expected check_answer to refute")
                 | exception Checker.Rejected { refuted = true; msg; _ } ->
                   assert_bool (label ^ " (" ^ mode ^ "): " ^ msg)
                     (contains msg "does not follow (type)" && contains msg "large_guard")
                 | exception Checker.Rejected { refuted = false; msg; _ } ->
                   assert_failure (label ^ " (" ^ mode ^ "): expected refuted, got undecided:\n" ^ msg));
                assert_equal ~printer:Fun.id "unsat" (spacer_verdict file)))
          [false; true] in
      [
        "guarded identity" >:: (fun () ->
            let valid_annot = infer (identity guard 0) in
            List.iter (fun int ->
                let mode = if int then "-horn_int" else "default" in
                with_export_annot ~int valid_annot (fun file text ->
                    assert_header text "; Clauses: 0 rules, 1 queries.";
                    assert_header text "; Arithmetic: nonlinear.";
                    if int then assert_header text "; Numbers: Int (-horn_int).";
                    assert_bool (mode ^ ": expected a product of sums") (contains text "(* (+ ");
                    assert_bool (mode ^ ": no type datatype needed")
                      (not (contains text "declare-datatypes"));
                    check_answer ~int valid_annot;
                    assert_equal ~printer:Fun.id "sat" (spacer_verdict file)))
              [false; true]);
        "wrong result" >:: check_invalid "wrong result" (identity guard 1);
        "missing guard" >:: check_invalid "missing guard" (identity "" 0);
        "guarded call through inferred predicate" >:: (fun () ->
            let with_pred = infer (Printf.sprintf
                "let rec id x = assert num 0 <= x; x\n\
                 let rec large_guard : ∀%s%s. Integer (%s) → Integer 0 = fun v -> id v"
                vars guard prod) in
            List.iter (fun int ->
                let mode = if int then "-horn_int" else "default" in
                with_export_annot ~int with_pred (fun file text ->
                    assert_header text "; Clauses: 1 rules, 2 queries.";
                    assert_header text "; Arithmetic: nonlinear.";
                    if int then assert_header text "; Numbers: Int (-horn_int).";
                    assert_bool (mode ^ ": expected a product of sums") (contains text "(* (+ ");
                    check_answer ~int with_pred;
                    with_spacer file (fun verdict model ->
                        assert_equal ~printer:Fun.id "sat" verdict;
                        check_model ~int with_pred model)))
              [false; true]);
        "decompose keeps oversized integer products and rejects oversized rationals" >:: (fun () ->
            let open Terms in
            let loc = Defs.dummy_loc in
            let int_t t = TCons (integertype, [Alien (Num_term t)]) in
            let num_t t = TCons (numtype, [Alien (Num_term t)]) in
            let _, _, int_prod = TestFixtures.make_int_prod_term "n" "m" 65 in
            let zero = NumDefs.Cst (0, 1) in
            assert_equal [Eqty (Alien (Num_term int_prod), Alien (Num_term zero), loc)]
              (Horn.decompose (Eqty (int_t int_prod, int_t zero, loc)));
            let n = Defs.VNam (Defs.Int_sort, "n") and m = Defs.VNam (Defs.Int_sort, "m") in
            let ln = NumDefs.Lin (1, 1, n) and lm = NumDefs.Lin (1, 1, m) in
            assert_equal []
              (Horn.decompose (Eqty (int_t (NumDefs.Add [ln; NumDefs.Cst (-1, 1); NumDefs.Cst (1, 1)]),
                                     int_t ln, loc)));
            assert_equal []
              (Horn.decompose (Eqty (int_t (NumDefs.Mul [ln; lm]),
                                     int_t (NumDefs.Mul [lm; ln]), loc)));
            let rat_sum p =
              NumDefs.Add (List.init 65 (fun i ->
                  NumDefs.Lin (1, 1, Defs.VNam (Defs.Num_sort, Printf.sprintf "%s%d" p i)))) in
            let rat_prod = NumDefs.Mul [rat_sum "x"; rat_sum "y"] in
            assert_raises (NumDefs.Projection_limit NumDefs.Expansion) (fun () ->
                ignore (Horn.decompose (Eqty (num_t rat_prod, num_t zero, loc)))));
      ]);

    "#545: Horn locates NumDefs.Projection_limit Expansion at the item without touching output file" >:: (fun () ->
        let _, _, rat_vars, rat_prod = TestFixtures.make_prod_source "x" "y" 65 in
        let ns, ms, int_vars, _ = TestFixtures.make_prod_source "n" "m" 65 in
        let expected name =
          NumDefs.solver_size_limit_msg NumDefs.Expansion ^ " in the definition of " ^ name in
        let assert_located label name line f =
          match f () with
          | () -> assert_failure (label ^ ": expected located Report_toplevel")
          | exception Defs.Report_toplevel (msg, Some loc) when msg = expected name ->
            assert_equal ~msg:(label ^ ": line") ~printer:string_of_int
              line loc.Defs.beg_pos.Lexing.pos_lnum
          | exception Defs.Report_toplevel (msg, loc_opt) ->
            assert_failure (Printf.sprintf "%s: expected %S (located), got %S (%s)"
                              label (expected name) msg
                              (if loc_opt = None then "unlocated" else "located"))
          | exception exn ->
            assert_failure (label ^ ": expected Report_toplevel, got " ^ Printexc.to_string exn) in
        (* 1. A rational product requires expansion both in a type (#439)
              and opposite an integer in a guard. *)
        let rat_annot = CheckerTest.annotated (Printf.sprintf
            "\nlet rec large : ∀%s. Num (%s) → Num (%s) = fun v -> v"
            rat_vars rat_prod rat_prod) in
        let rat_guard = CheckerTest.annotated (Printf.sprintf
            "\nlet rec rat_guard : ∀%s[0 ≤ %s]. () → () = fun () -> ()"
            rat_vars rat_prod) in
        (* 2. Post-reject_nonlinear_rational path: each written atom has <= 66
              monomials and simplifies to an integer polynomial, so
              reject_nonlinear_rational passes; Checker.one_point then
              substitutes n and m into 0 <= (1/2) * (n * m + n * m) during
              Horn.clauses before SMT exact scaling expands the 65x65 product. *)
        let late_annot = CheckerTest.annotated (Printf.sprintf
            "\nlet rec late_expand : ∀n, m, %s[n = %s ∧ m = %s ∧ 0 ≤ (1/2) * (n * m + n * m)]. Integer n → Integer m → () = fun _ _ -> assert false"
            int_vars (String.concat " + " ns) (String.concat " + " ms)) in
        (* 3. Invariant-derivation path: two disjoint 46x46 (= 2,116-monomial)
              integer products in IValConstr result indices each fit the cap in
              reject_nonlinear_rational, then exceed 4,096 monomials when
              derive_invariants compares them (#0 <= #1) in atom_has_nonlinear. *)
        let lc2 = { Defs.dummy_loc with beg_pos = { Defs.dummy_loc.beg_pos with pos_lnum = 2 } } in
        let inv_annot = TestFixtures.oversized_invariant_pair lc2 in
        with_temp_file ~prefix:"invargent_545_" ".smt2" (fun sentinel ->
            with_temp_file ~prefix:"invargent_545_" ".model" (fun model ->
                List.iter (fun (label, name, line, annot) ->
                    List.iter (fun int ->
                        let tag = Printf.sprintf "%s (%s)" label (if int then "-horn_int" else "default") in
                        Out_channel.with_open_text sentinel (fun ch -> output_string ch "UNTOUCHED");
                        assert_located (tag ^ " export") name line (fun () ->
                            with_settings ~int ~output:sentinel (fun () ->
                                Horn.export ~source:"test" annot));
                        assert_equal ~msg:(tag ^ " sentinel") ~printer:Fun.id
                          "UNTOUCHED" (InvarGenTTest.input_file sentinel);
                        assert_located (tag ^ " clauses") name line (fun () ->
                            with_settings ~int (fun () -> ignore (Horn.clauses annot)));
                        assert_located (tag ^ " check_answer") name line (fun () ->
                            check_answer ~int annot);
                        assert_located (tag ^ " check_model") name line (fun () ->
                            check_model ~int annot model))
                      [false; true])
                  [ "65x65 rational identity", "large", 2, rat_annot;
                    "65x65 rational guard", "rat_guard", 2, rat_guard;
                    "late one_point expansion", "late_expand", 2, late_annot;
                    "derive_invariants pair bound", "MkPair", 2, inv_annot ])));

    "#656: Horn.abstract_choices preserves local let rec definition witnesses" >:: (fun () ->
        let src = {|
lattice A ≤ Top, B ≤ Top
datatype Cap : lattice
datacons CTop : Cap Top
external let make_cap_le_a : ∀e[e ≤ A]. Bool → Cap e = "fun _ -> CTop"
external let make_cap_b : ∀e[B ≤ e]. Bool → Cap e = "fun _ -> CTop"
let rec outer_join : ∀e, g[_]. Cap (e ⊔ g) → Cap ⊤ = fun _ ->
  let rec h : ∀f[e ≤ f ∧ B ≤ f]. Cap e → Cap f = fun _ -> make_cap_b True in
  h (make_cap_le_a True)
|} in
        let _, annot = InvarGenTTest.infer_source src in
        let abs, _ = Horn.abstract_program annot in
        let abs_defs = List.concat_map (function
            | Terms.ILetRecVal (_, "outer_join", _, _, _, ch, _, _) -> ch.Terms.definitions
            | _ -> []) abs in
        assert_equal ~msg:"Horn.abstract_program keeps outer_join definition witness"
          ~printer:string_of_int 1 (List.length abs_defs);
        check_answer annot);
  ]
