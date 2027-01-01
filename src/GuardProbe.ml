(* One fresh compiler process per source. For bench/guard_holes.py only
   numeric if/eif and clauses guarded by comparisons alone count, in parsed
   bodies and tests.
   Boolean conditions, assertions, comments and embedded OCaml do not.
   The parser keeps the entire numeric condition on the synthetic unit
   argument. For when, recover the surrounding delimiters from lexer tokens
   since the outer operands alone can omit parentheses.

   For bench/mutation_study.py take individual numeric comparisons and
   written integers in definitions, plus explicit constructor premises and
   integers in constructor results. Skip tests, static assertion predicates,
   schemes, primitives, strings, comments and parser-generated terms. *)
open Defs
open Terms

let parse source =
  let tokens = ref [] in
  let token buf =
    let t = Lexer.token buf in
    (match t with
     | Parser.OPTIONS (_ :: _) ->
       failwith "the probe does not apply #options. Pass them on its command line"
     | _ -> ());
    tokens := (t, Lexing.lexeme_start_p buf, Lexing.lexeme_end_p buf) :: !tokens;
    t in
  let items = Parser.program token (Lexing.from_string source) in
  items, !tokens

let sites ~mutations items tokens =
  let open Lexing in
  let forward = List.rev tokens in
  let found = ref [] in
  let record kind a b =
    found := (a.pos_cnum, b.pos_cnum, kind) :: !found in
  let add kind a b =
    if not mutations then record (Holes.guard_kind_str kind) a b in
  let within loc (_, a, b) =
    loc.beg_pos.pos_cnum <= a.pos_cnum && b.pos_cnum <= loc.end_pos.pos_cnum in
  let constructor loc atom =
    let span = atom_loc atom in
    (* extract_datatyp gives each implicit equality the range of the
       entire result type. Only explicit premises can be dropped whole. *)
    if span.end_pos = loc.end_pos then
      List.iter (function
        | (Parser.INT _, a, b) as t when within span t -> record "index" a b
        | _ -> ()) forward
    else record "premise" span.beg_pos span.end_pos in
  let rec adjacent delimiter edge = function
    | next :: t :: _ when delimiter t -> edge next
    | _ :: tail -> adjacent delimiter edge tail
    | [] -> failwith "missing clause guard delimiter" in
  let rec visit = function
    (* Only a desugared conditional shares its range with the applied
       lambda. In [match () with ...] the lambda starts at [with]. *)
    | App (((Lam (_, clauses, loc) | ExLam (_, clauses, loc)) as fn),
           Cons (CNam "Tuple", [], cond), whole)
      when loc = whole ->
      (match clauses with
       | [One _, (_ :: _ as gs), yes; One _, _, no] ->
         add (match fn with Lam _ -> Guard_if | _ -> Guard_eif)
           cond.beg_pos cond.end_pos;
         (* The complement repeats both operands, including nested guards. *)
         operands gs; visit yes; visit no
       | _ -> visit fn)
    | Lam (_, clauses, _) | ExLam (_, clauses, _) ->
      List.iter (fun (_, gs, body) ->
          (match gs with
           | [] -> ()
           | _ when mutations -> operands gs
           (* No report for a guard hole could restore a Boolean guard. *)
           | _ when List.exists (function Guard_bool _ -> true | Guard_leq _ -> false) gs ->
             operands gs
           | _ ->
             let es = guard_operands gs in
             let lhs = List.hd es and rhs = List.hd (List.rev es) in
             let before = (expr_loc lhs).beg_pos.pos_cnum in
             let after = (expr_loc rhs).end_pos.pos_cnum in
             let start = adjacent (fun (t, _, p) ->
                 t = Parser.WHEN && p.pos_cnum <= before)
                 (fun (_, p, _) -> p) tokens in
             let stop = adjacent (fun (t, p, _) ->
                 t = Parser.ARROW && p.pos_cnum >= after)
                 (fun (_, _, p) -> p) forward in
             add Guard_when start stop;
             operands gs);
          visit body) clauses
    | App (a, b, _) | Arith (NumAdd (a, b), _) | Letin (_, _, a, b, _)
    | Letrec (_, _, _, a, b, _) -> visit a; visit b
    | AssertEqty (a, b, c, _) | AssertLeq (a, b, c, _) ->
      if not mutations then (visit a; visit b);
      visit c
    | Cons (_, args, _) -> List.iter visit args
    | Arith (Num _, loc) ->
      if mutations then record "literal" loc.beg_pos loc.end_pos
    | Arith (NumCoef (_, a), loc) ->
      (* Subtraction also desugars to NumCoef, but starts with MINUS. *)
      if mutations then (
        match List.find (fun ((t, _, _) as token) ->
            t <> Parser.LPAREN && within loc token) forward with
        | Parser.INT _, p, q -> record "literal" p q
        | Parser.MINUS, _, _ -> ()
        | _ -> failwith "missing coefficient");
      visit a
    | RuntimeFailure (a, _) -> visit a
    | Var _ | String _ | AssertFalse _ -> ()
    | Hole _ -> failwith "fixture already contains a hole"
  and operands gs = List.iter (function
    | Guard_bool a -> visit a
    | Guard_leq (a, b) ->
      if mutations then (
        let _, p, q = List.find (fun (t, p, q) ->
            t = Parser.LESSEQUAL &&
            (expr_loc a).end_pos.pos_cnum <= p.pos_cnum &&
            q.pos_cnum <= (expr_loc b).beg_pos.pos_cnum) forward in
        record "guard" p q);
      visit a; visit b) gs in
  let test_count = ref 0 in
  List.iter (function
      | LetVal (_, _, e, _, _) -> visit e
      | LetRecVal (_, _, e, _, tests, _) ->
        visit e;
        test_count := !test_count + List.length tests;
        if not mutations then List.iter visit tests
      | ValConstr (_, (CNam _ | Record _), _, phi, _, _, _, loc) when mutations ->
        List.iter (constructor loc) phi
      | OrderDecl _ | LatticeDecl _ | TypConstr _ | PrimTyp _
      | ValConstr _ | PrimVal _ -> ()) items;
  let ranges = List.sort_uniq compare !found
  |> List.map (fun (a, b, kind) -> Printf.sprintf "[%d,%d,\"%s\"]" a b kind)
  |> Holes.json_list in
  if mutations then Printf.sprintf "[%d,%s]" !test_count ranges else ranges

(* The options whose readers lie in the inference, the checker or the hole
   report, which the probe calls itself. [InvarGenT.process_file] reads the
   others, or they print to standard output, where a caller expects one JSON
   value. An option of the compiler missing here is refused, and
   bench/test_guard_holes.py fails until it is classified. The [mutations]
   mode only parses: it takes the same options so that a manifest row's flags
   can be passed unchanged. *)
let honoured = [
  "-full_annot"; "-not_annotating_fun"; "-annotating_letin"; "-show_extypes";
  "-keep_assert_false"; "-allow_dead_code"; "-force_no_dead_code";
  "-term_abduction_timeout"; "-term_abduction_fail";
  "-convergence_step"; "-iterations_timeout";
  "-num_abduction_rotations"; "-num_prune_at"; "-num_abduction_timeout";
  "-num_abduction_candidates"; "-num_abduction_fail"; "-num_search_rows";
  "-guard_abduction_work"; "-no_num_abduction"; "-more_general_num";
  "-affine_penalty"; "-reward_constrn";
  "-complexity_penalty"; "-concl_abd_penalty"; "-abd_lin_thres_scaling";
  "-abd_pow_scaling"; "-prefer_bound_to_local"; "-prefer_bound_to_outer";
  "-only_off_by_1"; "-same_with_assertions"; "-stronger_pruning";
  "-richer_answers"; "-prefer_guess"; "-more_existential";
  "-postcond_rotations"; "-postcond_opti_limit"; "-postcond_subopti_limit";
  "-disable"; "-no_cycles";
  "-check_solver"; "-check_log"; "-check_rlimit"; "-check_timeout";
  "-reached"; "-reducer_counts"; "-trace"; "-trace_answers";
]

let refusal = function
  | "-auto" ->
    "the probe runs one search. \
     Pass the winning settings in bench/auto_settings.tsv instead"
  | "-inform" | "-time" | "-check_verbose" | "-list_strategies"
  | "-build_profile" ->
    "the probe's standard output is one JSON value"
  | _ -> "the probe takes only options of the inference and the checker it calls"

let () =
  let options, _ = InvarGenT.cli_options () in
  let options = List.map (fun (((name, _, _) as option), _) ->
      if List.mem name honoured then option
      else
        let doc = "not supported: " ^ refusal name in
        name, Arg.Unit (fun () -> raise (Arg.Bad (name ^ " is " ^ doc))), " Is " ^ doc)
      options in
  let args = ref [] in
  Arg.parse options (fun s -> args := s :: !args)
    "GuardProbe (baseline|report|check|mutations) NAME [fixture flags]";
  let name, mode = match !args with
    | [name; mode] -> name, mode
    | _ -> invalid_arg "expected mode and fixture name" in
  current_file_name := name;
  let source = In_channel.input_all stdin in
  try
    let items, tokens = parse source in
    match mode with
    | "mutations" -> print_endline (sites ~mutations:true items tokens)
    | "report" -> InvarGenT.report_holes ~json:true ~source name items
    | "baseline" | "check" ->
      (* Like process_file, apply the CLI's file-local annotation option
         only to complete programs. *)
      if Array.mem "-full_annot" Sys.argv then (
        Infer.annotating_fun := true;
        Infer.annotating_letin := true);
      let _, annot = InvarGenT.infer ~check:true items in
      Checker.check_program annot;
      print_endline (if mode = "baseline" then sites ~mutations:false items tokens else "\"accepted\"")
    | _ -> invalid_arg mode
  with
  | InvarGenT.Incomplete_program _ | InvarGenT.Incomplete_program_failed _ -> ()
  | Parsing.Parse_error when mode = "baseline" && ProgramManifest.is_untranslated name ->
    print_endline "\"untranslated\""
  | Checker.Rejected {refuted; _} ->
    print_endline (if refuted then "\"refuted\"" else "\"undecided\"")
  (* report_holes already emits JSON for unfinished definitions. An error
     escaping that path (including a malformed mask) invalidates the run.
     Solver errors on complete programs carry no source location. *)
  | (Report_toplevel (_, loc) as exn) when mode = "report" || loc = None ->
    Format.eprintf "%a@." pr_exception exn;
    exit 2
  | (Report_toplevel _ | Contradiction _ | NoAnswer _) as exn when mode <> "report" ->
    Format.eprintf "%a@." pr_exception exn;
    print_endline "\"inference_failed\""
