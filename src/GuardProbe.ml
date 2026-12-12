(* One fresh compiler process per source for bench/guard_holes.py. Only
   numeric if/eif and guarded clauses in parsed bodies and tests count.
   Boolean conditions, assertions, comments and embedded OCaml do not.
   The parser keeps the entire numeric condition on the synthetic unit
   argument. For when, recover the surrounding delimiters from lexer tokens
   since the outer operands alone can omit parentheses. *)
open Defs
open Terms

let parse source =
  let tokens = ref [] in
  let token buf =
    let t = Lexer.token buf in
    tokens := (t, Lexing.lexeme_start_p buf, Lexing.lexeme_end_p buf) :: !tokens;
    t in
  let items = Parser.program token (Lexing.from_string source) in
  items, !tokens

let sites items tokens =
  let open Lexing in
  let forward = List.rev tokens in
  let found = ref [] in
  let add kind a b =
    found := (a.pos_cnum, b.pos_cnum, Holes.guard_kind_str kind) :: !found in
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
           | (lhs, _) :: _ ->
             let rhs = snd (List.hd (List.rev gs)) in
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
    | App (a, b, _) | NumAdd (a, b, _) | Letin (_, _, a, b, _)
    | Letrec (_, _, _, a, b, _) -> visit a; visit b
    | AssertEqty (a, b, c, _) | AssertLeq (a, b, c, _) -> visit a; visit b; visit c
    | Cons (_, args, _) -> List.iter visit args
    | RuntimeFailure (a, _) | NumCoef (_, a, _) -> visit a
    | Var _ | Num _ | String _ | AssertFalse _ -> ()
    | Hole _ -> failwith "fixture already contains a hole"
  and operands gs = List.iter (fun (a, b) -> visit a; visit b) gs in
  List.iter (function
      | LetVal (_, _, e, _, _) -> visit e
      | LetRecVal (_, _, e, _, tests, _) -> visit e; List.iter visit tests
      | OrderDecl _ | LatticeDecl _ | TypConstr _ | PrimTyp _
      | ValConstr _ | PrimVal _ -> ()) items;
  List.sort_uniq compare !found
  |> List.map (fun (a, b, kind) -> Printf.sprintf "[%d,%d,\"%s\"]" a b kind)
  |> Holes.json_list

let () =
  let options, _ = InvarGenT.cli_options () in
  let args = ref [] in
  Arg.parse (List.map fst options) (fun s -> args := s :: !args)
    "GuardProbe (baseline|report|check) NAME [fixture flags]";
  let name, mode = match !args with
    | [name; mode] -> name, mode
    | _ -> invalid_arg "expected mode and fixture name" in
  current_file_name := name;
  let source = In_channel.input_all stdin in
  try
    let items, tokens = parse source in
    match mode with
    | "report" -> InvarGenT.report_holes ~json:true ~source name items
    | "baseline" | "check" ->
      (* Like process_file, apply the CLI's file-local annotation option
         only to complete programs. *)
      if Array.mem "-full_annot" Sys.argv then (
        Infer.annotating_fun := true;
        Infer.annotating_letin := true);
      let _, annot = InvarGenT.infer ~check:true (Infer.normalize_program items) in
      Checker.check_program annot;
      print_endline (if mode = "baseline" then sites items tokens else "\"accepted\"")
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
