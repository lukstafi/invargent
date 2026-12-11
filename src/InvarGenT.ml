(** Main executable for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)
let version = "1.2"

(** Annotate [let-in] nodes in fallback mode of .ml generation. *)
let let_in_fallback = ref false

open Defs
open Terms
open Aux

type search =
  | Old_search
  | New_search

let solve_checked_with ?(search = Old_search) ?settings ?on_unreachable_arm
    check_only ?written ~uses_pos_assertions ~new_ex_types ~preserve cn =
  let q_ops, cn = Infer.prenexize cn in
  (*[* Format.printf "solver: cn=@\n%a@\n%!" Infer.pr_cnstrnt cn; *]*)
  let exty_res_of_chi, brs, arms = Infer.normalize_with_arms q_ops cn in
  (*[* Format.printf "solver: normalized=@\n%a@\n%!" Infer.pr_brs brs; *]*)
  let brs = Infer.simplify preserve q_ops brs in
  match search with
  | Old_search ->
    Invariants.solve ~check_only ~arms ?on_unreachable_arm ?written ~uses_pos_assertions q_ops new_ex_types exty_res_of_chi brs
  | New_search ->
    SearchAdapters.solve ?settings ~check_only ~arms ?on_unreachable_arm ?written ~uses_pos_assertions q_ops new_ex_types exty_res_of_chi brs

let solve_checked ?search check_only =
  solve_checked_with ?search check_only

let default_check_excluded check_only = solve_checked check_only

let solver = default_check_excluded []

(** Single composition root for inference: wires {!Cycles} as an outer
    {!Proposer} plugin when {!Cycles.enabled} is set, and checks every
    candidate inside the driver when [check] is true. *)
let infer ?(check_excluded = default_check_excluded) ?(solver = solver)
    ?(enabled = Strategy.default_enabled) ?(check = !Checker.enabled)
    ?accept ?on_commit ?on_holes ?(extra_layers = []) prog =
  let extra_layers =
    if !Cycles.enabled then Cycles.layers () @ extra_layers else extra_layers in
  Infer.infer_prog ~check_excluded ~enabled ~check ?accept ?on_commit ?on_holes
    ~extra_layers solver prog

(** Parses a program, reporting a parse error at the token where the
    parser stopped. *)
let parse lexbuf =
  try Parser.program Lexer.token lexbuf
  with Parsing.Parse_error ->
    raise (Report_toplevel
             ("Syntax error",
              Some (make_loc (Lexing.lexeme_start_p lexbuf)
                      (Lexing.lexeme_end_p lexbuf))))

(** Runs the independent checker of [Checker] on the annotated program,
    unless [-no_check] turned it off. Raises [Checker.Rejected] on a
    failing obligation. *)
let check_annotated annot =
  if !Checker.enabled then (
    Checker.check_program annot;
    if !Infer.time_toplevel then
      Format.printf "Checker: %d obligations, %d solver queries, %.3fs@\n%!"
        Checker.stats.obligations Checker.stats.queries Checker.stats.time)

(** Creates a new file [<prefix><random>.tmp] in [dir] with permissions
    [perms] under the umask. Returns [None] when [dir] refuses a new entry
    ([EACCES], [EROFS], [EPERM], or [ENOENT], which macOS's [/dev/fd] gives);
    any other failure raises [Unix.Unix_error]. *)
let create_sibling dir prefix perms =
  let rng = Random.State.make_self_init () in
  let rec attempt n =
    let name = Filename.concat dir
        (Printf.sprintf "%s%06x.tmp" prefix (Random.State.bits rng land 0xFFFFFF)) in
    match Unix.openfile name Unix.[O_WRONLY; O_CREAT; O_EXCL; O_CLOEXEC] perms with
    | fd -> Some (name, Unix.out_channel_of_descr fd)
    | exception Unix.Unix_error (Unix.EEXIST, _, _) when n < 1000 -> attempt (n + 1)
    | exception Unix.Unix_error ((Unix.EACCES | Unix.EROFS | Unix.EPERM | Unix.ENOENT), _, _) ->
      None in
  attempt 0

(** Prints [x] with [printer] to [path] so that a reader of a regular file
    never finds partial text there. Recognised destinations (closed):
    - [path] absent, or a regular file that is not a symbolic link: the text
      goes into a temporary sibling in the same directory, which is renamed
      onto [path] after it closes. A write that raises removes the sibling
      and leaves [path] as it was; a killed process leaves at most a stray
      sibling, [<name>.<random>.tmp] ([invargent-export.<random>.tmp] beside
      a name longer than 240 bytes). A failure to create the sibling raises
      before [path] is opened. A new file gets [open_out]'s permissions. A
      replaced file must be writable, and keeps its permission bits (0o777);
      its sibling is created with none beyond the file's. The replacement is
      a new file, so it may change owner, group, ACLs and the setuid, setgid
      and sticky bits, and hard links or open descriptors to the old file
      keep the old text.
    - anything else (a symbolic link, a FIFO, a device, [/dev/stdout], a
      descriptor under [/dev/fd] or [/proc]), and a regular file whose
      directory refuses the sibling: written in place through [path], as
      [open_out] would.
    Errors are raised as [Sys_error]. *)
let write_file_atomically path printer x =
  let print channel =
    let output = Format.formatter_of_out_channel channel in
    Format.fprintf output "%a@\n%!" printer x in
  let fail err = raise (Sys_error (path ^ ": " ^ Unix.error_message err)) in
  let existing =
    try Some (Unix.lstat path) with Unix.Unix_error (Unix.ENOENT, _, _) -> None
                                  | Unix.Unix_error (err, _, _) -> fail err in
  let in_place () =
    let channel = open_out path in
    (try print channel with exn -> close_out_noerr channel; raise exn);
    close_out channel in
  match existing with
  | Some st when st.Unix.st_kind <> Unix.S_REG -> in_place ()
  | _ ->
    Option.iter (fun _ ->
        try Unix.access path [Unix.W_OK]
        with Unix.Unix_error (err, _, _) -> fail err) existing;
    let old_perms = Option.map (fun st -> st.Unix.st_perm land 0o777) existing in
    let name = Filename.basename path in
    let sibling =
      try
        create_sibling (Filename.dirname path)
          (if String.length name <= 240 then name ^ "." else "invargent-export.")
          (Option.value old_perms ~default:0o666)
      with Unix.Unix_error (err, _, _) -> fail err in
    match sibling with
    | None -> in_place ()
    | Some (tmp, channel) ->
    try
      Option.iter (Unix.fchmod (Unix.descr_of_out_channel channel)) old_perms;
      print channel;
      close_out channel;
      Sys.rename tmp path
    with exn ->
      close_out_noerr channel;
      (try Sys.remove tmp with Sys_error _ -> ());
      (match exn with
       | Unix.Unix_error (err, _, _) -> fail err
       | exn -> raise exn)

(** A program with holes was reported and nothing was written (#432). The
    argument counts the holes. *)
exception Incomplete_program of int

(** As [Incomplete_program], when inference of a later definition failed
    and its error went to standard error after a JSON report. *)
exception Incomplete_program_failed of int

(** Infers a program that holds holes, with the checker off, and prints a
    report for each hole: as text, or with [json] as one JSON document
    alone on standard output. Writes no file. A hole that typing skipped
    gets an entry that says so. *)
let report_holes ~search ~json fname parsed =
  (* The definitions that hold holes, in the order inference meets them;
     each one whose answer is committed reports once, perhaps nothing. *)
  let holed = List.filter_map (fun item ->
      let name = match item with
        | LetRecVal (_, x, _, _, _, _) | LetVal (_, PVar (x, _), _, _, _) -> x
        | _ -> "let" in
      match List.sort_uniq compare (struct_item_holes item) with
      | [] -> None
      | locs -> Some (name, locs)) parsed in
  let item_holes = List.concat_map (fun (name, locs) ->
      List.map (fun loc -> name, loc) locs) holed in
  let committed = ref 0 in
  let check_excluded check_only = solve_checked ~search check_only in
  let reports = ref [] in
  (* Progress lines would break the JSON document on standard output. *)
  let inform = !Infer.inform_toplevel and time = !Infer.time_toplevel in
  if json then (Infer.inform_toplevel := false; Infer.time_toplevel := false);
  let failure =
    Fun.protect ~finally:(fun () ->
        Infer.inform_toplevel := inform; Infer.time_toplevel := time) (fun () ->
        try
          ignore (infer ~check_excluded ~solver:(check_excluded []) ~check:false
                    ~on_holes:(fun rs -> incr committed; reports := rs @ !reports)
                    (Infer.normalize_program parsed));
          None
        with (Report_toplevel _ | Contradiction _ | NoAnswer _
             | Internal_inference_error _) as exn -> Some exn) in
  (* A hole of a committed definition that has no report is one typing
     skipped. A hole of a definition inference did not finish is unsolved. *)
  let reached = List.map (fun r -> r.Holes.loc) !reports in
  let unreached = List.concat (List.mapi (fun i (item, locs) ->
      let status = if i < !committed then Holes.Unreached else Holes.Unsolved in
      List.filter_map (fun loc ->
          if List.mem loc reached then None
          else Some {Holes.loc; item; item_scheme = None; status;
                     goal = None; any_type = false; given = []; requires = [];
                     bindings = []}) locs) holed) in
  let reports = !reports @ unreached in
  let count = List.length (List.sort_uniq compare (List.map snd item_holes)) in
  let note = Printf.sprintf
      "InvarGenT: %d typed hole%s; the program is incomplete, so it was not \
       checked and no file was written." count (if count = 1 then "" else "s") in
  if json then (
    print_string (Holes.to_json ~file:fname reports);
    print_newline ();
    prerr_endline note)
  else (
    Format.printf "%a%s@\n%!" Holes.pr_text reports note);
  match failure with
  | None -> raise (Incomplete_program count)
  | Some exn when json ->
    (* The error goes to standard error, after the reports. *)
    Format.eprintf "%a@\n%!" pr_exception exn;
    raise (Incomplete_program_failed count)
  | Some exn -> raise exn

let process_file ?(search = Old_search) ?(do_sig=false) ?(do_ml=false)
    ?(overwrite_ml=true) ?ml_fname
    ?(verif_ml=true) ?(full_annot=false) ?(holes_json=false) ?check fname =
  current_file_name := fname;
  let infer_annot_fun = !Infer.annotating_fun in
  let infer_annot_letin = !Infer.annotating_letin in
  let file = try open_in fname
    with Sys_error msg -> raise (Report_toplevel (msg, None)) in
  let parsed =
    try parse (Lexing.from_channel file)
    with exn -> close_in_noerr file; raise exn in
  close_in file;
  let restore_annotations () =
    Infer.annotating_fun := infer_annot_fun;
    Infer.annotating_letin := infer_annot_letin in
  Infer.annotating_fun := infer_annot_fun || full_annot;
  Infer.annotating_letin := infer_annot_letin || full_annot;
  if List.exists (fun item -> struct_item_holes item <> []) parsed then (
    restore_annotations ();
    report_holes ~search ~json:holes_json fname parsed);
  let check_in_driver = match check with
    | None -> !Checker.enabled
    | Some _ -> false in
  let check_excluded check_only = solve_checked ~search check_only in
  let solver = check_excluded [] in
  let _, annot =
    try infer ~check_excluded ~solver ~check:check_in_driver (Infer.normalize_program parsed)
    with exn -> restore_annotations (); raise exn in
  restore_annotations ();
  (match check with
   | Some check_fn -> check_fn annot
   | None ->
     if !Checker.enabled && !Infer.time_toplevel then
       Format.printf "Checker: %d obligations, %d solver queries, %.3fs@\n%!"
         Checker.stats.obligations Checker.stats.queries Checker.stats.time);
  if !Horn.output_file <> "" then Horn.export ~source:fname annot;
  if !Horn.model_file <> "" then Horn.check_model annot;
  if !Horn.answer_check then Horn.check_answer annot;
  let write_file path printer = write_file_atomically path printer annot in
  let base = Filename.chop_extension fname in
  let sig_fname = base ^ ".gadti" in
  if do_sig then (
    write_file sig_fname pr_signature;
    Format.printf "InvarGenT: Generated file %s@\n%!" sig_fname);
  let ml_fname =
    match ml_fname with
    | None -> base^".ml"
    | Some fname -> fname in
  let generate_ml =
    do_ml && (overwrite_ml || not (Sys.file_exists ml_fname)) in
  let write_ml ~funtys ~lettys = write_file ml_fname (OCaml.pr_ml ~funtys ~lettys) in
  if generate_ml then (
    write_ml ~funtys:full_annot ~lettys:full_annot;
    Format.printf "InvarGenT: Generated file %s@\n%!" ml_fname)
  else if do_ml then
    Format.printf
      "InvarGenT: File %s not generated or verified, use option -overwrite_ml@\n%!"
      ml_fname;
  (* An .ml file this run did not write may be stale: verifying it would
     say nothing about the current program. *)
  if generate_ml && verif_ml then (
    let cmd = "ocamlc -w -25 -c " ^ Filename.quote ml_fname in
    let res = Sys.command cmd in
    Format.printf "InvarGenT: Command \"%s\" exited with code %d@\n%!"
      cmd res;
    let res =
      if res = 0 || full_annot || not infer_annot_fun then res
      else (
        write_ml ~funtys:true ~lettys:!let_in_fallback;
        Format.printf "InvarGenT: Regenerated file %s@\n%!" ml_fname;
        let res = Sys.command cmd in
        Format.printf "InvarGenT: Command \"%s\" exited with code %d@\n%!"
          cmd res;
        res) in
    if res <> 0 then (
      (* Move a failing export aside (or remove it if the rename fails) so a
         rerun without -overwrite_ml regenerates and rechecks it instead of
         treating it as a user's .ml. *)
      let failed_ml_fname = ml_fname ^ ".failed" in
      let move_outcome =
        try Sys.rename ml_fname failed_ml_fname; `Moved
        with Sys_error msg ->
          (try Sys.remove ml_fname; `Removed msg
           with Sys_error _ -> `Left msg) in
      if do_sig then
        Format.printf
          "InvarGenT: Wrote interface %s, but OCaml export %s did not compile."
          sig_fname ml_fname
      else
        Format.printf
          "InvarGenT: OCaml export %s did not compile." ml_fname;
      match move_outcome with
      | `Moved ->
        Format.printf " Moved the failed export to %s.@\n%!" failed_ml_fname
      | `Removed msg ->
        Format.printf
          " Could not move %s to %s (%s). Removed %s so a rerun regenerates it.@\n%!"
          ml_fname failed_ml_fname msg ml_fname
      | `Left msg ->
        Format.printf
          " Could not move %s to %s (%s) and left %s in place. Rerun with -overwrite_ml.@\n%!"
          ml_fname failed_ml_fname msg ml_fname);
    Some res)
  else None

let set_pow_scaling v =
  NumS.complexity_scale := `Pow v

let set_lin_thres_scaling v =
  NumS.complexity_scale := `LinThres (2.0, v)

let cli_options () =
  let do_ml = ref true
  and overwrite_ml = ref false
  and ml_fname = ref ""
  and do_sig = ref true
  and verif_ml = ref true
  and full_annot = ref false
  and holes_json = ref false
  and search = ref Old_search in
  let set_convergence_step i =
    Invariants.disj_step.(5) <- i in
  let with_integer_ref ((_, spec, _) as option) =
    option, (match spec with Arg.Set_int target -> Some target | _ -> None) in
  let nonnegative_int name target error help =
    let set n =
      if n < 0 then raise (Arg.Bad error);
      target := n in
    (name, Arg.Int set, help), Some target in
  let cli = List.map with_integer_ref [
    "-inform", Arg.Set Infer.inform_toplevel,
    " Print type schemes of toplevel definitions as they are inferred";
    "-time", Arg.Set Infer.time_toplevel,
    " Print the time it took to infer type schemes of toplevel definitions";
    "-no_sig", Arg.Clear do_sig,
    " Do not generate the `.gadti` file";
    "-no_ml", Arg.Clear do_ml,
    " Do not generate the `.ml` file";
    "-overwrite_ml", Arg.Set overwrite_ml,
    " Overwrite the `.ml` file if it already exists";
    "-ml_file", Arg.Set_string ml_fname,
    "<file> Generate the exported OCaml file under the provided name";
    "-no_verif", Arg.Clear verif_ml,
    " Do not call `ocamlc -c` on the generated `.ml` file";
    "-holes_json", Arg.Set holes_json,
    " Report the holes (?) of an incomplete program as one JSON document on \
     standard output";
    "-full_annot", Arg.Set full_annot,
    " Annotate the `function` and `let..in` nodes in generated OCaml code";
    "-keep_assert_false", Arg.Clear OCaml.drop_assert_false,
    " Keep `assert false` clauses in exported code";
    "-allow_dead_code", Arg.Clear Defs.nodeadcode,
    " Allow more programs with dead code";
    "-force_no_dead_code", Arg.Set Defs.force_nodeadcode,
    " Forbid programs with dead code (can discard some good programs with \
     `min` or `max` in invariants)";
    "-term_abduction_timeout", Arg.Set_int Abduction.timeout_count,
    "<steps> Limit on term simple abduction steps (default 700)";
    "-term_abduction_fail", Arg.Set_int Abduction.fail_timeout_count,
    "<steps> Limit on backtracking steps in term joint abduction (default 10)";
    "-no_alien_prem", Arg.Set Abduction.no_alien_prem,
    " Do not include alien (e.g. numerical) premise info in term abduction";
    "-convergence_step", Arg.Int set_convergence_step,
    "<iteration> First iteration for widening numeric postconditions. After a postcondition \
     restart past this threshold, allow a longer window before widening. Keep \
     common atoms and old inequalities implied by the new numeric constraints \
     (default 8)";
    "-early_postcond_abd", Arg.Set Invariants.early_postcond_abd,
    " Include postconditions from recursive calls in abduction from the start";
    "-num_abduction_rotations", Arg.Set_int NumS.abd_rotations,
    "<N> Numerical abduction: enumerate coefficients from +/- 1/N to +/- N before fitting branch samples (default 3)";
    "-num_prune_at", Arg.Set_int NumS.abd_prune_at,
    "<N> Keep less than N elements in abduction sums (default 6)";
    "-num_abduction_timeout", Arg.Set_int NumS.abd_timeout_count,
    "<steps> Limit on numerical simple abduction steps (default 1000)";
  ] @ [
    nonnegative_int "-num_abduction_candidates" NumS.abd_candidates_count
    "Expected a nonnegative candidate limit"
    "<count> Limit on candidate work in a first numerical simple abduction search (default 100000)";
    nonnegative_int "-guard_abduction_work" NumS.guard_abduction_work
    "Expected a nonnegative work limit"
    "<count> Limit on cumulative candidate and projection work in a guarded search (default 8000000)";
    nonnegative_int "-num_search_rows" NumS.search_max_rows
    "Expected a nonnegative row limit"
    "<rows> Limit on rows in one abduction projection or cyclic replay implication (default 8192)";
  ] @ List.map with_integer_ref [
    "-num_abduction_fail", Arg.Set_int NumS.abd_fail_timeout_count,
    "<steps> Limit on backtracking steps in numerical joint abduction (default 20)";
    "-affine_penalty", Arg.Set_int NumS.affine_penalty,
    "<penalty> How much to penalize an abduction candidate inequality for \
     containing a constant term (default 3)";
    "-reward_constrn", Arg.Set_int NumS.reward_constrn,
    "<reward> How much to reward introducing a constraint on so-far \
     unconstrained varialbe, or penalize if negative (default 2)";
    "-complexity_penalty", Arg.Set_float NumS.complexity_penalty,
    (Printf.sprintf
       "<coefficient> How much to penalize for complexity; the coefficient of either \
        the linear (default) or power scaling (default %g)"
       !NumS.complexity_penalty);
    "-abd_lin_thres_scaling", Arg.Float set_lin_thres_scaling,
    "<height> Scale the complexity cost of coefficients linearly with a jump of \
     the given height after coefficient 1 (default 2.0)";
    "-abd_pow_scaling", Arg.Float set_pow_scaling,
    "<power> Scale the complexity cost of coefficients according to the given power";
    "-prefer_bound_to_local", Arg.Set NumS.prefer_bound_to_local,
    " Prefer a bound coming from outer scope, to inequality between \
     two local parameters";
    "-prefer_bound_to_outer", Arg.Set NumS.prefer_bound_to_outer,
    " Prefer a bound coming from outer scope, to inequality between \
     two outer scope parameters";
    "-only_off_by_1", Arg.Set NumS.only_off_by_1,
    " Limit the effect of -prefer_bound_to_local and \
     -prefer_bound_to_outer to inequalities with a constant 1";
    "-same_with_assertions", Arg.Set Invariants.same_with_assertions,
    " Do not treat definitions with positive assertions (assert num, \
     assert type) specially";
    "-concl_abd_penalty", Arg.Set_int NumS.concl_abd_penalty,
    "<penalty> Penalize abductive guess when the supporting argument comes from \
     the partial answer, instead of from the current premise (default 4)";
    "-more_general_num", Arg.Set NumS.more_general,
    " Filter out less general numerical abduction candidate atoms";
    "-no_num_abduction", Arg.Set Abduction.no_num_abduction,
    " Turn off numerical abduction; will not ensure correctness";
    "-postcond_rotations", Arg.Set_int NumS.disjelim_rotations,
    "<N> In postconditions, check coefficients from 1/N to N (default 3)";
    "-postcond_opti_limit", Arg.Set_int NumS.max_opti_postcond,
    "<count> Limit the number of atoms x = min(a, b), x = max(a, b) \
     in (intermediate and final) postconditions (default 5)";
    "-postcond_subopti_limit", Arg.Set_int NumS.max_subopti_postcond,
    "<count> Limit the number of atoms min(a, b) <= x, x <= max(a, b) \
     in (intermediate and final) postconditions (default 5)";
    "-iterations_timeout", Arg.Set_int Invariants.timeout_count,
    (Printf.sprintf
       "<iteration> Last main algorithm iteration, counting from zero; retries count toward it (default %d)"
       !Invariants.timeout_count);
    "-stronger_pruning", Arg.Set NumS.strong_int_pruning,
    " Allow weaker answers by pruning integer inequalities whose violations \
     cannot exceed a unit margin.";
    "-richer_answers", Arg.Set Abduction.richer_answers,
    " Keep some equations in term abduction answers even if redundant.";
    "-prefer_guess", Arg.Set Abduction.prefer_guess,
    " Try to guess equality-between-parameters before considering other \
     possibilities. Implied by -richer_answers.";
    "-more_existential", Arg.Set DisjElim.more_existential,
    " More general invariant at expense of more existential postcondition.";
    "-show_extypes", Arg.Set Terms.show_extypes,
    " Show datatypes encoding existential types, and their identifiers \
     with uses of existential types.";
    "-passing_ineq_trs", Arg.Set NumS.passing_ineq_trs,
    " Include inequalities in conclusion when solving numerical abduction";
    "-not_annotating_fun", Arg.Clear Infer.annotating_fun,
    " Do not keep information for annotating `function` nodes";
    "-annotating_letin", Arg.Set Infer.annotating_letin,
    " Keep information for annotating `let..in` nodes";
    "-let_in_fallback", Arg.Set let_in_fallback,
    " Annotate `let..in` nodes in fallback mode of .ml generation";
    "-no_check", Arg.Clear Checker.enabled,
    " Do not check the inferred types with an external SMT solver";
    "-check_solver", Arg.Set_string Checker.solver_command,
    (Printf.sprintf
       "<command> The SMT solver command for the checker, reading SMT-LIB 2 from its \
        standard input (default `%s`; also `cvc5 --incremental`)"
       !Checker.solver_command);
    "-check_log", Arg.Set_string Checker.log_file,
    "<file> Write the commands sent to the checker's SMT solver to this file, \
     each answer following its command as a comment line";
    "-check_verbose", Arg.Set Checker.verbose,
    " Print the checker's constraints and obligations";
    "-check_rlimit", Arg.Set_int Checker.rlimit,
    "<limit> Base SMT resource limit per query (default 1000000). Z3 uses 10× for \
     plain queries, default, and qsat, and 100× for qe. With -check_timeout 0 \
     and the same solver version, verdicts are reproducible across machines.";
    "-check_timeout", Arg.Set_int Checker.timeout_ms,
    "<ms> Time limit per solver query (each tactic of a quantified z3 portfolio) \
     and shared across diagnosis queries, in milliseconds (default 10000, \
     0 uses only the solver's resource limit)";
    "-horn", Arg.Set_string Horn.output_file,
    "<file> Write the typing constraint as constrained Horn clauses (SMT-LIB 2) to \
     this file: the type shapes of the inferred answer, with its numeric \
     constraints as unknown predicates";
    "-horn_entry", Arg.String Horn.set_entry,
    "<mode> What the predicate of a definition no later definition uses starts \
     from: `inferred` (its inferred precondition, the default), `any` (every \
     input) or `none` (only its tests)";
    "-horn_int", Arg.Set Horn.int_sort,
    " Export, and check solutions of, the integer reading of the Horn \
     clauses: Int indices, integer coefficients (for solvers without \
     reliable rational arithmetic, such as Eldarica)";
    "-horn_check_answer", Arg.Set Horn.answer_check,
    " Check that the inferred answer solves the exported Horn clauses";
    "-horn_model", Arg.Set_string Horn.model_file,
    "<file> Check a solution of the exported Horn clauses, the `define-fun` \
     commands of a solver's model in this file, with the checker";
    "-disable", Arg.String Strategy.disable,
    "<strategies> Switch off these proposal strategies of the search, a comma-separated \
     list of names (see -list_strategies), or the groups `cycles` and `all`";
    "-no_cycles", Arg.Clear Cycles.enabled,
    " Do not run cyclic-value proposal strategies";
    "-list_strategies", Arg.Unit (fun () ->
        List.iter (fun s -> Printf.printf "%-22s %s\n" s.Strategy.name s.Strategy.doc)
          (Strategy.all ());
        exit 0),
    " Print the names of the proposal strategies that -disable takes";
    "-reached", Arg.Unit (fun () -> at_exit (fun () ->
        Printf.eprintf "Strategies reached: %s\n%!"
          (String.concat "," (List.map (fun s -> s.Strategy.name) (Strategy.reached ()))))),
    " On exit, print the proposal strategies this run consulted";
    "-trace", Arg.Unit Trace.to_stderr,
    " Print each search pass and which numeric abduction attempt answered, to stderr";
    "-trace_answers", Arg.Unit Trace.answers_to_stderr,
    " Print each search pass's proposed predicate answers, to stderr";
    "-new_search", Arg.Unit (fun () -> search := New_search),
    " Use the rewritten phase-driven search loop (#349)";
  ] in
  let run fname =
    let ml_fname = if !ml_fname = "" then None else Some !ml_fname in
    process_file ~search:!search fname ~do_sig:!do_sig ~do_ml:!do_ml
      ~overwrite_ml:!overwrite_ml ?ml_fname ~verif_ml:!verif_ml
      ~full_annot:!full_annot ~holes_json:!holes_json in
  cli, run

let main () =
  let cli, run = cli_options () in
  let fname = ref "" in
  let anon_fun f = fname := f in
  let msg = "InvarGenT version "^version^
              ". Usage: "^Sys.argv.(0)^"[OPTIONS] source.gadt" in
  Arg.parse (Arg.align (List.map fst cli)) anon_fun msg;
  try
    match run !fname with
    | Some status when status <> 0 ->
      Format.printf
        "To skip OCaml export, use -no_ml; to skip compilation, use -no_verif.@\n%!";
      exit (if status > 0 && status < 256 then status else 2)
    | _ -> ()
  with
  | Incomplete_program _ -> exit 1
  | Incomplete_program_failed _ -> exit 2
  | Checker.Rejected {msg; loc; _} ->
    Format.printf "%a@\n%s@\n%!" pr_loc_long loc msg;
    Format.printf "To skip this check, use -no_check.@\n%!";
    exit 2
  | Sys_error msg ->
    Format.printf "%s@\n%!" msg;
    exit 2
  | Internal_inference_error _ as exn ->
    Format.printf "%a@\n%!" pr_exception exn;
    exit 2
  | (Report_toplevel _ | Contradiction _ | NoAnswer _) as exn ->
    Format.printf "%a@\n%!" pr_exception exn;
    if !Defs.deadcode_flag && !Defs.nodeadcode then Format.printf
        "To allow unreachable branches, try -allow_dead_code.@\n%!";
    if !Abduction.abd_timeout_flag then Format.printf
        "Perhaps increase the -term_abduction_timeout parameter.@\n%!";
    if !Abduction.abd_fail_flag then Format.printf
        "Perhaps increase the -term_abduction_fail parameter.@\n%!";
    if !NumS.abd_timeout_flag then Format.printf
        "Perhaps increase the -num_abduction_timeout parameter.@\n%!";
    if !NumS.abd_candidates_flag then Format.printf
        "Perhaps increase the -num_abduction_candidates parameter.@\n%!";
    (match exn with
     | NoAnswer (Num_sort, msg, _, _)
       when msg = NumS.abd_projection_limit_msg
            || msg = NumS.case_split_limit_msg
            || msg = NumS.guard_projection_limit_msg ->
       Format.printf "Perhaps increase the -num_search_rows parameter.@\n%!"
     | NoAnswer (Num_sort, msg, _, _) when msg = NumS.guard_search_limit_msg ->
       Format.printf "Perhaps increase the -guard_abduction_work parameter.@\n%!"
     | _ -> ());
    if !NumS.abd_fail_flag then Format.printf
        "Perhaps increase the -num_abduction_fail parameter.@\n%!";
    if !Invariants.timeout_flag then Format.printf
        "Perhaps increase the -iterations_timeout parameter or try one \
         of the options: \
         -more_existential, -prefer_guess, -prefer_bound_to_local.@\n%!";
    if !Invariants.unfinished_postcond_flag then Format.printf
        "Perhaps some definition is used with requirements on@ its \
         inferred postcondition not warranted by the definition.@\n%!";
    exit 2
