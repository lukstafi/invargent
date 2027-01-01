(** CLI, file processing, and inference driver for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)
let version = "1.2"

(** Annotate [let-in] nodes in fallback mode of .ml generation. *)
let let_in_fallback = ref false

(** Per-attempt OCaml CPU time limit in seconds under [-auto] (0 disables). *)
let auto_timeout = ref 60

open Defs
open Terms
open Aux

type normalized_constraint = {
  nc_q_ops : Defs.quant_ops;
  nc_prefix : NumQuery.quant_block list;
  nc_written : (int * Terms.typ * Terms.formula) option;
  nc_rigid_params : Defs.VarSet.t option;
  nc_new_ex_types : (int * Defs.loc) list;
  nc_exty_res_of_chi : (int, int) Hashtbl.t option;
  nc_pre_simplify : Infer.branch list option;
  nc_post_simplify : Infer.branch list option;
  nc_normalize_error : string option;
  nc_allow_dead : bool;
  nc_check_only : Defs.loc list;
}

let solve_checked_with ?settings ?on_unreachable_arm ?on_normalized
    check_only ?written ?rigid_params ~uses_pos_assertions ~new_ex_types ~preserve cn =
  let q_ops, prefix, cn = Infer.prenexize_with_prefix cn in
  (*[* Format.printf "solver: cn=@\n%a@\n%!" Infer.pr_cnstrnt cn; *]*)
  let rigid_inhabs = ref [] in
  let allow_dead =
    Option.map (fun s -> not s.Invargent_search.Settings.nodeadcode) settings in
  let allow_dead_eff = Option.value allow_dead ~default:(not !Defs.nodeadcode) in
  let exty_res_of_chi, pre_brs, arms =
    try Infer.normalize_with_arms ?allow_dead ~rigid_inhabs q_ops cn
    with exn ->
      Option.iter (fun obs ->
          obs {
            nc_q_ops = q_ops;
            nc_prefix = prefix;
            nc_written = written;
            nc_rigid_params = rigid_params;
            nc_new_ex_types = new_ex_types;
            nc_exty_res_of_chi = None;
            nc_pre_simplify = None;
            nc_post_simplify = None;
            nc_normalize_error = Some (Printexc.to_string exn);
            nc_allow_dead = allow_dead_eff;
            nc_check_only = check_only;
          }) on_normalized;
      raise exn in
  (*[* Format.printf "solver: normalized=@\n%a@\n%!" Infer.pr_brs pre_brs; *]*)
  let brs = Infer.simplify preserve q_ops pre_brs in
  Option.iter (fun obs ->
      obs {
        nc_q_ops = q_ops;
        nc_prefix = prefix;
        nc_written = written;
        nc_rigid_params = rigid_params;
        nc_new_ex_types = new_ex_types;
        nc_exty_res_of_chi = Some exty_res_of_chi;
        nc_pre_simplify = Some pre_brs;
        nc_post_simplify = Some brs;
        nc_normalize_error = None;
        nc_allow_dead = allow_dead_eff;
        nc_check_only = check_only;
      }) on_normalized;
  SearchReplays.solve ?settings ~check_only ~arms ?on_unreachable_arm ?written
    ?rigid_params ~rigid_inhabs:!rigid_inhabs ~uses_pos_assertions
    q_ops new_ex_types exty_res_of_chi brs

let solve_checked check_only =
  solve_checked_with check_only

let default_check_excluded check_only = solve_checked check_only

let solver = default_check_excluded []

let infer_without_comparison ?check_excluded ?solver
    ?(enabled = Strategy.default_enabled) ?(check = !Checker.enabled)
    ?accept ?on_commit ?on_holes ?on_hole_commit ?on_item_event ?drop_written ?on_normalized
    ?(on_written_schemes = fun vs -> Contract.refuse vs)
    ?(extra_layers = []) prog =
  let check_excluded = match check_excluded, on_normalized with
    | Some f, _ -> f
    | None, None -> default_check_excluded
    | None, Some obs -> fun check_only -> solve_checked_with ~on_normalized:obs check_only in
  let solver = match solver with
    | Some s -> s
    | None -> check_excluded [] in
  let extra_layers =
    if !Cycles.enabled then Cycles.layers () @ extra_layers else extra_layers in
  Infer.infer_prog ~check_excluded ~enabled ~check ?accept ?on_commit ?on_holes ?on_hole_commit
    ?on_item_event ?drop_written
    ~guard_solver:SearchReplays.guard_solver
    ~on_written_schemes ~extra_layers solver prog

let infer ?check_excluded ?solver ?enabled ?check ?accept ?on_commit ?on_holes
    ?on_hole_commit ?on_item_event ?drop_written ?on_normalized ?on_written_schemes
    ?extra_layers parsed =
  let on_item_event event =
    (match event with
     | Infer.Item_declarations items -> SameProgram.check_declarations parsed items
     | Infer.Item_enter _ | Infer.Item_done _ -> ());
    Option.iter (fun f -> f event) on_item_event in
  let _, annot as result =
    infer_without_comparison ?check_excluded ?solver ?enabled ?check ?accept ?on_commit
      ?on_holes ?on_hole_commit ~on_item_event ?drop_written ?on_normalized
      ?on_written_schemes ?extra_layers (Infer.normalize_program parsed) in
  if List.for_all (fun item -> struct_item_holes item = []) parsed then
    ignore (SameProgram.check parsed annot);
  result

let parse lexbuf =
  (* Without positions every location is [dummy_loc], which marks what the
     parser adds to the source. *)
  if not (Lexing.with_positions lexbuf) then
    invalid_arg "InvarGenT.parse: the lexing buffer does not track positions";
  try Parser.program Lexer.token lexbuf
  with Parsing.Parse_error ->
    raise (Report_toplevel
             ("Syntax error",
              Some (make_loc (Lexing.lexeme_start_p lexbuf)
                      (Lexing.lexeme_end_p lexbuf))))

(* The words after [#options] at the head of the source, and none without the
   item. The parser refuses the item anywhere else. *)
let source_options source =
  match Lexer.token (Lexing.from_string source) with
  | Parser.OPTIONS words -> words
  | _ -> []

let parse_signature lexbuf =
  try Parser.signature Lexer.token lexbuf
  with Parsing.Parse_error ->
    raise (Report_toplevel
             ("Syntax error",
              Some (make_loc (Lexing.lexeme_start_p lexbuf)
                      (Lexing.lexeme_end_p lexbuf))))

let print_checker_time () =
  if !Infer.time_toplevel then
    Format.printf "Checker: %d obligations, %d solver queries (%d quantified), %.3fs@\n%!"
      Checker.stats.obligations Checker.stats.queries Checker.stats.quantified
      Checker.stats.time

let check_annotated annot =
  if !Checker.enabled then (
    Checker.check_program annot;
    print_checker_time ())

exception Incomplete_program of int

exception Incomplete_program_failed of int

type interface_mode =
  | Infer_default
  | Verify
  | Update

let report_holes ~json ~source ?on_commit ?(on_written_schemes = fun vs -> Contract.refuse vs)
    ?on_item_event fname parsed =
  (* Normalization preserves the item's location, even when names repeat. *)
  let holed = List.filter_map (fun item ->
      let name = match item with
        | LetRecVal (_, x, _, _, _, _) | LetVal (_, PVar (x, _), _, _, _) -> x
        | _ -> "let" in
      match List.sort_uniq compare (struct_item_holes item) with
      | [] -> None
      | locs -> Some (snd (struct_item_name_loc item), name, locs)) parsed in
  let committed = Hashtbl.create 16 in
  let reports = ref [] in
  (* Progress lines would break the JSON document on standard output. *)
  let inform = !Infer.inform_toplevel and time = !Infer.time_toplevel in
  if json then (Infer.inform_toplevel := false; Infer.time_toplevel := false);
  let collected_verdicts = ref [] in
  let deferred_written vs = collected_verdicts := !collected_verdicts @ vs in
  (* A refusal from [on_commit] waits, like the written-scheme verdicts,
     until every hole has been visited. *)
  let commit_failure = ref None in
  let deferred_commit = Option.map (fun f items ->
      if !commit_failure = None then
        try f items
        with (Report_toplevel _ | Contradiction _ | NoAnswer _) as exn ->
          commit_failure := Some exn) on_commit in
  let infer_failure =
    Fun.protect ~finally:(fun () ->
        Infer.inform_toplevel := inform; Infer.time_toplevel := time) (fun () ->
        try
          ignore (infer ~check:false ?on_commit:deferred_commit ?on_item_event
                    ~on_holes:(fun rs -> reports := rs @ !reports)
                    ~on_hole_commit:(fun loc -> Hashtbl.replace committed loc ())
                    ~on_written_schemes:deferred_written parsed);
          None
        with (Report_toplevel _ | Contradiction _ | NoAnswer _
             | Internal_inference_error _) as exn -> Some exn) in
  (* Deliver accumulated rigid-scheme verdicts even when a later definition
     failed inference so earlier contract diagnostics are not lost. *)
  let contract_failure =
    if !collected_verdicts = [] then !commit_failure
    else
      (try on_written_schemes !collected_verdicts; !commit_failure
       with (Report_toplevel _ | Contradiction _ | NoAnswer _
            | Internal_inference_error _) as exn -> Some exn) in
  (* A hole of a committed definition that has no report is one typing
     skipped. A hole of a definition inference did not finish is unsolved. *)
  let reached = List.map (fun r -> r.Holes.loc) !reports in
  let missing = List.concat_map (fun (item_loc, item, locs) ->
      let status = if Hashtbl.mem committed item_loc then Holes.Unreached else Holes.Unsolved in
      List.filter_map (fun loc ->
          if List.mem loc reached then None
          else Some {Holes.loc; item; item_scheme = None; status;
                     goal = None; any_type = false; given = []; requires = []; conditional = [];
                     incomplete = None; bindings = []; split = None; guard = None; proposals = lazy []}) locs) holed in
  let reports = !reports @ missing in
  let locs = List.concat_map (fun (_, _, locs) -> locs) holed in
  let count = List.length (List.sort_uniq compare (List.map Defs.written_loc locs)) in
  let note = Printf.sprintf
      "InvarGenT: %d typed hole%s; the program is incomplete, so it was not \
       checked and no file was written." count (if count = 1 then "" else "s") in
  if json then (
    print_string (Holes.to_json ~source ~file:fname reports);
    print_newline ();
    prerr_endline note)
  else (
    Format.printf "%a%s@\n%!" (Holes.pr_text ~source) reports note);
  match contract_failure, infer_failure with
  | None, None -> raise (Incomplete_program count)
  | _, _ when json ->
    (* The errors go to standard error, after the reports. *)
    Option.iter (fun exn -> Format.eprintf "%a@\n%!" pr_exception exn) contract_failure;
    Option.iter (fun exn -> Format.eprintf "%a@\n%!" pr_exception exn) infer_failure;
    raise (Incomplete_program_failed count)
  | Some exn, None | None, Some exn -> raise exn
  | Some c_exn, Some i_exn ->
    Format.printf "%a@\n%!" pr_exception c_exn;
    raise i_exn

type auto_config = {
  same_with_assertions : bool;
  prefer_bound_to_local : bool;
  only_off_by_1 : bool;
  prefer_guess : bool;
  iterations_timeout : int;
  term_abd_timeout : int;
  num_abd_rotations : int;
  abd_timeout_count : int;
}

type auto_attempt_status =
  | Auto_ok
  | Auto_failed
  | Auto_timeout

type auto_attempt = {
  attempt_index : int;
  attempt_flags : string list;
  attempt_status : auto_attempt_status;
  attempt_wall_time : float;
}

type auto_outcome = {
  winning_flags : string list option;
  winning_attempt : int option;
  attempts : auto_attempt list;
}

let rec expr_has_pos_assertions = function
  | AssertLeq _ | AssertEqty _ -> true
  | Var _ | String _ | AssertFalse _ | Hole _ -> false
  | Arith (op, _) -> List.exists expr_has_pos_assertions (arith_operands op)
  | RuntimeFailure (e, _) -> expr_has_pos_assertions e
  | App (a, b, _)
  | Letrec (_, _, _, a, b, _) | Letin (_, _, a, b, _) ->
    expr_has_pos_assertions a || expr_has_pos_assertions b
  | Cons (_, es, _) -> List.exists expr_has_pos_assertions es
  | Lam (_, cls, _) | ExLam (_, cls, _) ->
    List.exists (fun (_, guards, body) ->
        List.exists expr_has_pos_assertions (guard_operands guards)
        || expr_has_pos_assertions body) cls

let program_has_pos_assertions items =
  List.exists (function
      | LetRecVal (_, _, e, _, tests, _) ->
        expr_has_pos_assertions e || List.exists expr_has_pos_assertions tests
      | LetVal (_, _, e, _, _) -> expr_has_pos_assertions e
      | OrderDecl _ | LatticeDecl _ | TypConstr _ | PrimTyp _
      | ValConstr _ | PrimVal _ -> false) items

let snapshot_auto_config () = {
  same_with_assertions = !SearchConfig.same_with_assertions;
  prefer_bound_to_local = !SearchConfig.prefer_bound_to_local;
  only_off_by_1 = !SearchConfig.only_off_by_1;
  prefer_guess = !SearchConfig.prefer_guess;
  iterations_timeout = !SearchConfig.iterations_timeout;
  term_abd_timeout = !SearchConfig.term_abd_timeout;
  num_abd_rotations = !SearchConfig.num_abd_rotations;
  abd_timeout_count = !GuardBudget.abd_timeout_count;
}

let apply_auto_config ~reward_constrn cfg =
  SearchConfig.same_with_assertions := cfg.same_with_assertions;
  SearchConfig.prefer_bound_to_local := cfg.prefer_bound_to_local;
  SearchConfig.only_off_by_1 := cfg.only_off_by_1;
  SearchConfig.prefer_guess := cfg.prefer_guess;
  SearchConfig.iterations_timeout := cfg.iterations_timeout;
  SearchConfig.term_abd_timeout := cfg.term_abd_timeout;
  SearchConfig.num_abd_rotations := cfg.num_abd_rotations;
  GuardBudget.abd_timeout_count := cfg.abd_timeout_count;
  (* [SearchConfig.with_assertion_settings] mutates [reward_constrn] before
     entering [Fun.protect]; restoring it here closes that async-timeout gap. *)
  SearchConfig.reward_constrn := reward_constrn

let diff_auto_flags ~baseline cfg =
  let add_bool flag b0 b1 acc =
    if b1 && not b0 then flag :: acc else acc in
  let add_int flag n0 n1 acc =
    if n1 <> n0 then flag :: string_of_int n1 :: acc else acc in
  []
  |> add_int "-num_abduction_timeout" baseline.abd_timeout_count cfg.abd_timeout_count
  |> add_int "-num_abduction_rotations" baseline.num_abd_rotations cfg.num_abd_rotations
  |> add_int "-term_abduction_timeout" baseline.term_abd_timeout cfg.term_abd_timeout
  |> add_int "-iterations_timeout" baseline.iterations_timeout cfg.iterations_timeout
  |> add_bool "-prefer_guess" baseline.prefer_guess cfg.prefer_guess
  |> add_bool "-only_off_by_1" baseline.only_off_by_1 cfg.only_off_by_1
  |> add_bool "-prefer_bound_to_local" baseline.prefer_bound_to_local cfg.prefer_bound_to_local
  |> add_bool "-same_with_assertions" baseline.same_with_assertions cfg.same_with_assertions

let auto_schedule ~has_pos_assertions ?(richer_answers = false)
    ?(reward_constrn = !SearchConfig.reward_constrn) baseline =
  (* Without [-same_with_assertions], [SearchConfig.with_assertion_settings]
     searches an assertion program under [-prefer_bound_to_local
     -reward_constrn -1]; a baseline that already has both makes the
     assertion step repeat attempt 1. *)
  let assertion_step_differs =
    not (baseline.prefer_bound_to_local && reward_constrn = -1) in
  let candidates =
    (if has_pos_assertions && assertion_step_differs then
       [{ baseline with same_with_assertions = true }]
     else [])
    @ [
      { baseline with prefer_bound_to_local = true; only_off_by_1 = true };
      { baseline with prefer_bound_to_local = true };
    ]
    (* [-richer_answers] already enables parameter-equality guessing in
       [TermAbd], so [-prefer_guess] would repeat the baseline search. *)
    @ (if richer_answers then [] else [{ baseline with prefer_guess = true }])
    @ [
      { baseline with iterations_timeout = max baseline.iterations_timeout 24 };
      { baseline with
        term_abd_timeout = max baseline.term_abd_timeout 3000;
        num_abd_rotations = max baseline.num_abd_rotations 4 };
      { baseline with abd_timeout_count = min baseline.abd_timeout_count 40 };
    ] in
  let rec dedup seen acc = function
    | [] -> List.rev acc
    | cfg :: rest ->
      if List.mem cfg seen then dedup seen acc rest
      else dedup (cfg :: seen) ((cfg, diff_auto_flags ~baseline cfg) :: acc) rest in
  dedup [baseline] [baseline, []] candidates

let format_auto_flags = function
  | [] -> "initial"
  | flags -> String.concat " " flags

let auto_status_str = function
  | Auto_ok -> "ok"
  | Auto_failed -> "failed"
  | Auto_timeout -> "timeout"

let print_auto_attempts attempts =
  if !Infer.time_toplevel then
    List.iter (fun a ->
        Format.printf "InvarGenT: Auto attempt %d (%s): %s (%.3fs)@\n%!"
          a.attempt_index (format_auto_flags a.attempt_flags)
          (auto_status_str a.attempt_status) a.attempt_wall_time)
      attempts

let with_attempt_timeout seconds f =
  if seconds <= 0 then f ()
  else
    let prev_handler =
      Sys.signal Sys.sigvtalrm
        (Sys.Signal_handle (fun _ -> raise Defs.Attempt_timeout)) in
    let prev_timer =
      try
        Unix.setitimer Unix.ITIMER_VIRTUAL
          Unix.{ it_interval = 0.; it_value = float_of_int seconds }
      with exn ->
        Sys.set_signal Sys.sigvtalrm prev_handler;
        raise exn in
    let restore () =
      (* Ignore a late tick during teardown so it cannot raise inside [finally]. *)
      Sys.set_signal Sys.sigvtalrm Sys.Signal_ignore;
      ignore (Unix.setitimer Unix.ITIMER_VIRTUAL prev_timer);
      Sys.set_signal Sys.sigvtalrm prev_handler in
    Fun.protect ~finally:restore f

let with_buffered_stdout f =
  Format.pp_print_flush Format.std_formatter ();
  let saved_funs = Format.pp_get_formatter_out_functions Format.std_formatter () in
  let buf = Buffer.create 256 in
  let buf_funs = {
    saved_funs with
    Format.out_string = (fun s ofs len -> Buffer.add_substring buf s ofs len);
    out_flush = ignore;
    out_newline = (fun () -> Buffer.add_char buf '\n');
    out_spaces = (fun n -> Buffer.add_string buf (String.make n ' '));
    out_indent = (fun n -> Buffer.add_string buf (String.make n ' '));
  } in
  Format.pp_set_formatter_out_functions Format.std_formatter buf_funs;
  let res =
    Fun.protect
      ~finally:(fun () ->
          Format.pp_print_flush Format.std_formatter ();
          Format.pp_set_formatter_out_functions Format.std_formatter saved_funs)
      f in
  res, Buffer.contents buf

(* The checker counters and fresh-name supply an attempt advances; the
   snapshot lives here so the checker's own source stays the trusted part. *)
type checker_state = {
  queries : int;
  obligations : int;
  time : float;
  quantified : int;
  fresh_id : int;
}

let save_checker_state () =
  let s = Checker.stats in
  { queries = s.queries; obligations = s.obligations; time = s.time;
    quantified = s.quantified; fresh_id = !Checker.fresh_id }

let restore_checker_state c =
  let s = Checker.stats in
  s.queries <- c.queries;
  s.obligations <- c.obligations;
  s.time <- c.time;
  s.quantified <- c.quantified;
  Checker.fresh_id := c.fresh_id

let is_auto_timeout = function
  | Defs.Attempt_timeout | Fun.Finally_raised Defs.Attempt_timeout -> true
  | _ -> false

let is_auto_retryable ~timeout_active = function
  | NoAnswer _ | Contradiction _
  | NumDefs.Projection_limit _ | NumDefs.Guard_search_limit _
  | Checker.Rejected { refuted = true; _ } -> true
  | NumDefs.Coefficient_overflow _ -> true
  | exn when timeout_active && is_auto_timeout exn -> true
  | _ -> false

(* Closed destination-kind boundary for staged [-check_log] publication:
   - Absent path: creates a regular file (mode 0o666 masked by umask).
   - Regular file: truncates and overwrites in place.
   - Symlink: follows the symlink to its target.
   - FIFO, device (e.g. /dev/null, /dev/full), or descriptor path: opens and
     writes directly through OS semantics; write/flush/close errors propagate
     as [Sys_error].
   - Directory or other non-writable path: fails with [Sys_error].
   A relative path resolves at publication, against the working directory
   then. A solver log already open in [Smt.log] when the run starts
   receives the transcript in place of the path, as a direct run's sessions
   would append to it.
   Each attempt writes to a private staging file, unlinked as soon as it is
   created, held open in [Smt.log]. Failed, timed-out, exhausted and
   solver-less runs leave the destination untouched. A winning attempt's
   staging file stays open across post-inference Horn sessions and is copied
   to the destination once they finish. *)

let sys_error_of_unix f x =
  try f x with Unix.Unix_error (e, fn, arg) ->
    raise (Sys_error (Printf.sprintf "%s: %s%s" fn (Unix.error_message e)
                        (if arg = "" then "" else " (" ^ arg ^ ")")))

(* Unlinking the file at once leaves no path to clean up: closing the
   descriptor frees it on every exit, whatever the working or temporary
   directory does later (POSIX semantics, as on macOS and Linux). *)
let open_staging_log =
  let rng = lazy (Random.State.make_self_init ()) in
  fun () ->
    let rec attempt tries =
      let path = Filename.concat (Filename.get_temp_dir_name ())
          (Printf.sprintf "invargent_auto_check_%d_%08x.smt2" (Unix.getpid ())
             (Random.State.bits (Lazy.force rng))) in
      match Unix.openfile path [Unix.O_RDWR; Unix.O_CREAT; Unix.O_EXCL;
                                Unix.O_CLOEXEC] 0o600 with
      | fd ->
        (try Unix.unlink path with exn -> Unix.close fd; raise exn);
        fd
      | exception Unix.Unix_error (Unix.EEXIST, _, _) when tries < 100 ->
        attempt (tries + 1) in
    let fd = sys_error_of_unix attempt 0 in
    let ch = Unix.out_channel_of_descr fd in
    set_binary_mode_out ch true;
    fd, ch

let publish_staged_log ?into ~target staged_fd staged_ch =
  Smt.log := None;
  flush staged_ch;
  if pos_out staged_ch > 0 then (
    let copy oc =
      let buf = Bytes.create 65536 in
      sys_error_of_unix (fun () ->
          ignore (Unix.lseek staged_fd 0 Unix.SEEK_SET);
          let rec loop () =
            let n = Unix.read staged_fd buf 0 (Bytes.length buf) in
            if n > 0 then (output oc buf 0 n; loop ()) in
          loop ()) ();
      flush oc in
    match into with
    | Some oc -> copy oc
    | None ->
      let oc = open_out_bin target in
      try copy oc; close_out oc
      with exn -> close_out_noerr oc; raise exn)

let read_text_file ~what path =
  let file = try open_in_bin path
    with Sys_error msg ->
      let full = match what with
        | None -> msg
        | Some label -> label ^ " " ^ path ^ ": " ^ msg in
      raise (Report_toplevel (full, None)) in
  let text =
    try In_channel.input_all file
    with exn -> close_in_noerr file; raise exn in
  close_in file;
  text

type binding_site =
  | Named_site of int * string * bool * Defs.loc
  | Pat_site of int * string * Defs.loc

(** Why update mode infers a definition without its [val]. *)
type disabled_reason =
  | Unconfirmed  (** inference fails with it *)
  | Unfinished  (** inference fails later, with it or another one left *)
  | Unreadable of string  (** its new entry does not read back, and why *)
  | Unreadable_file
      (** the new file does not read back, and no entry alone is the cause *)

(** An interface entry whose definition does not take it as a contract, because
    it has a written type or binds by a pattern. *)
type published_check = {
  entry : Interface.val_entry;
  rigid : bool;  (** a rigid source annotation fixes the scheme *)
  source_scheme : Terms.typ_scheme option;
  (** that annotation, unless it is the type of a pattern *)
}

type prepared_interface = {
  interface : Interface.t;
  annotated : Terms.struct_item list;
  active_imported : ((string * Defs.loc), Interface.val_entry) Hashtbl.t;
  published_checks : (Defs.loc, published_check list) Hashtbl.t;
  (** What to compare with the committed schemes of a definition (verify mode),
      or with the regenerated file (update mode). *)
  dropped : Interface.disagreement list;
  (** Each [val] that update mode drops before inference, and why. *)
  refused : (Interface.val_entry * Defs.loc * disabled_reason) list;
  (** Each [val] that its definition, at this place, is inferred without. The
      new file can have the same type all the same. *)
}

let written_declarations items =
  preserving_fresh_ids @@ fun () ->
  OrderDefs.with_order (order_of_struct_items items) @@ fun () ->
  Infer.program_declarations (List.map (fun item -> [], item) items)

let prepare_with_interface ~mode ~fname ~sig_fname ~disabled parsed iface =
  let dropped = ref [] and refused = ref [] in
  let drop dis_loc dis_message =
    dropped := Interface.{ dis_loc; dis_program_loc = None; dis_message; dis_repair = None }
               :: !dropped in
  let sites_by_name = Hashtbl.create 32 in
  let add_site name site =
    let prev = Option.value (Hashtbl.find_opt sites_by_name name) ~default:[] in
    Hashtbl.replace sites_by_name name (site :: prev) in
  List.iteri (fun idx item ->
      match item with
      | LetRecVal (_, x, _, w_opt, _, loc) ->
        add_site x (Named_site (idx, x, w_opt <> None, loc))
      | LetVal (_, PVar (x, _), _, w_opt, loc) ->
        add_site x (Named_site (idx, x, w_opt <> None, loc))
      | LetVal (_, p, _, _, loc) ->
        List.iter (fun x -> add_site x (Pat_site (idx, x, loc)))
          (List.rev (pat_vars [] p))
      | OrderDecl _ | LatticeDecl _ | TypConstr _ | PrimTyp _
      | ValConstr _ | PrimVal _ -> ()) parsed;
  let entries_by_name = Hashtbl.create 32 in
  let name_order = ref [] in
  List.iter (fun (entry : Interface.val_entry) ->
      if entry.ve_kind = Sig_val then (
        if not (Hashtbl.mem entries_by_name entry.ve_name) then
          name_order := entry.ve_name :: !name_order;
        let prev = Option.value (Hashtbl.find_opt entries_by_name entry.ve_name) ~default:[] in
        Hashtbl.replace entries_by_name entry.ve_name (entry :: prev)))
    iface.Interface.values;
  let named_matches : (int, Interface.val_entry) Hashtbl.t = Hashtbl.create 32 in
  let pat_matches : (int, (string * Interface.val_entry) list) Hashtbl.t = Hashtbl.create 16 in
  List.iter (fun name ->
      let entries = List.rev (Hashtbl.find entries_by_name name) in
      let sites = List.rev (Option.value (Hashtbl.find_opt sites_by_name name) ~default:[]) in
      let surplus, pairs = Interface.pair_last entries sites in
      List.iter (fun { Interface.ve_loc; _ } ->
          let msg = Interface.surplus_message ~file:sig_fname ~program_file:fname
              ~what:"val" name ~entries:(List.length entries) ~sites:(List.length sites) in
          match mode with
          | Verify -> raise (Report_toplevel (msg, Some ve_loc))
          | Update | Infer_default -> drop ve_loc msg)
        surplus;
      List.iter (fun (entry, site) ->
          match site with
          | Named_site (idx, _, _, _) ->
            Hashtbl.replace named_matches idx entry
          | Pat_site (idx, x, _) ->
            let prev = Option.value (Hashtbl.find_opt pat_matches idx) ~default:[] in
            Hashtbl.replace pat_matches idx (prev @ [x, entry]))
        pairs)
    (List.rev !name_order);
  let cur_lattice = ref LatticeDefs.empty_poset in
  let active_imported = Hashtbl.create 32 in
  let published_checks = Hashtbl.create 16 in
  let add_published_check ~pattern loc annot entry =
    let source_scheme = match annot with
      | Some { flexible = false; scheme } -> Some scheme
      | Some { flexible = true; _ } | None -> None in
    let check = { entry; rigid = source_scheme <> None;
                  source_scheme = if pattern then None else source_scheme } in
    let prev = Option.value (Hashtbl.find_opt published_checks loc) ~default:[] in
    Hashtbl.replace published_checks loc (prev @ [check]) in
  (* Every scheme is checked against the whole program's declarations:
     a built-in such as [Array] passes the site check before its own
     declaration, so only the whole program fixes its arity and sorts.
     Verify mode also checks the declarations before the definition, for a
     sharper refusal; whether update mode's regenerated file reads back is
     checked on the printed text instead. *)
  let validate_against ~whole items entry =
    let lookup = index_sorts (List.filter_map (function
        | TypConstr (_, name, sorts, _, _) | PrimTyp (_, name, sorts, _, _) ->
          Some (name, sorts)
        | _ -> None) items) in
    let order = order_of_struct_items items in
    Interface.validate_scheme_in_program ~whole ~lookup ~order ~lattice:!cur_lattice entry in
  let validate_or_fail idx x (entry : Interface.val_entry) =
    let at_site () = match mode with
      | Verify -> validate_against ~whole:false (List.filteri (fun i _ -> i < idx) parsed) entry
      | Update | Infer_default -> Ok () in
    match Result.bind (at_site ()) (fun () -> validate_against ~whole:true parsed entry) with
    | Ok () -> true
    | Error msg ->
      let msg = Printf.sprintf "Interface %s is incompatible with %s for %s: %s"
          sig_fname fname x msg in
      match mode with
      | Verify -> raise (Report_toplevel (msg, Some entry.ve_loc))
      | Update | Infer_default -> drop entry.ve_loc msg; false in
  (* [disabled] gives each definition whose contract is not to be used the
     reason for it. *)
  let refuse idx (x, loc) entry =
    if validate_or_fail idx x entry then
      refused := (entry, loc, List.assoc (x, loc) disabled) :: !refused in
  let annotated =
    List.concat (List.mapi (fun idx item ->
        match item with
        | LatticeDecl (_, chains, lc) ->
          (match LatticeDefs.extend_poset !cur_lattice chains with
           | Ok p -> cur_lattice := p
           | Error msg -> raise (Report_toplevel (msg, Some lc)));
          [item]
        | LetRecVal (doc, x, e, None, tests, loc) ->
          (match Hashtbl.find_opt named_matches idx with
           | Some entry when not (List.mem_assoc (x, loc) disabled) ->
             if validate_or_fail idx x entry then (
               let ex_items = Interface.activate_entry entry in
               Hashtbl.replace active_imported (x, loc) entry;
               ex_items @ [LetRecVal (doc, x, e,
                                      Some { scheme = entry.ve_scheme; flexible = false },
                                      tests, loc)])
             else [item]
           | Some entry ->
             refuse idx (x, loc) entry; [item]
           | None -> [item])
        | LetVal (doc, (PVar (x, _) as p), e, None, loc) ->
          (match Hashtbl.find_opt named_matches idx with
           | Some entry when not (List.mem_assoc (x, loc) disabled) ->
             if validate_or_fail idx x entry then (
               let ex_items = Interface.activate_entry entry in
               Hashtbl.replace active_imported (x, loc) entry;
               ex_items @ [LetVal (doc, p, e,
                                   Some { scheme = entry.ve_scheme; flexible = false },
                                   loc)])
             else [item]
           | Some entry ->
             refuse idx (x, loc) entry; [item]
           | None -> [item])
        | LetRecVal (_, x, _, (Some _ as annot), _, loc)
        | LetVal (_, PVar (x, _), _, (Some _ as annot), loc) ->
          (match Hashtbl.find_opt named_matches idx with
           | Some entry ->
             if validate_or_fail idx x entry then
               add_published_check ~pattern:false loc annot entry
           | None -> ());
          [item]
        | LetVal (_, _, _, annot, loc) ->
          (match Hashtbl.find_opt pat_matches idx with
           | Some pairs ->
             List.iter (fun (x, entry) ->
                 if validate_or_fail idx x entry then
                   add_published_check ~pattern:true loc annot entry) pairs
           | None -> ());
          [item]
        | OrderDecl _ | TypConstr _ | PrimTyp _ | ValConstr _ | PrimVal _ ->
          [item]) parsed) in
  { interface = iface; annotated; active_imported; published_checks;
    dropped = !dropped; refused = !refused }

let check_published_commit ~sig_fname ~published_checks ~on_verdicts items =
  (* An unannotated definition takes the interface scheme as its rigid
     contract, which inference refuses when uninhabited; a published scheme
     entails any vacuous precondition, so check the same refusal here. *)
  let check_inhabited (entry : Interface.val_entry) =
    let _, phi, _ = entry.ve_scheme in
    ignore (Infer.check_rigid_inhabited entry.ve_loc phi) in
  let check_binding ~loc ~annotated ~choices name (entry : Interface.val_entry) published =
    check_inhabited entry;
    let views = Option.value (List.assoc_opt name choices.views) ~default:[] in
    let written_packages = Interface.packages_of_entry entry in
    let outcome =
      Contract.check_interface_scheme ~views ~written_packages
        ~written:entry.ve_scheme ~published () in
    if outcome <> Contract.Satisfied then
      on_verdicts ~extra_packages:written_packages
        [Contract.{ name; loc; local = false; written = entry.ve_scheme;
                    published; flexible = false;
                    origin = Interface { file = sig_fname; annotated }; outcome }] in
  let checks_at loc = Option.value (Hashtbl.find_opt published_checks loc) ~default:[] in
  List.iter (function
      | ILetRecVal (_, x, _, sch, _, choices, _, loc) ->
        List.iter (fun { entry; rigid; _ } ->
            if entry.ve_name = x then
              check_binding ~loc ~annotated:rigid ~choices x entry sch)
          (checks_at loc)
      | ILetVal (_, _, _, _, typ_schs, choices, _, loc) ->
        List.iter (fun { entry; rigid; _ } ->
            let name = entry.ve_name in
            match List.assoc_opt name typ_schs with
            | None ->
              raise (Report_toplevel
                       (Printf.sprintf "Interface %s declares val %s, which produced no binding"
                          sig_fname name, Some entry.ve_loc))
            | Some pub_sch ->
              check_binding ~loc ~annotated:rigid ~choices name entry pub_sch)
          (checks_at loc)
      | _ -> ()) items

let same_existing_path p1 p2 =
  p1 = p2 ||
  match Unix.stat p1, Unix.stat p2 with
  | s1, s2 -> s1.Unix.st_dev = s2.Unix.st_dev && s1.Unix.st_ino = s2.Unix.st_ino
  | exception Unix.Unix_error _ -> false

let ml_file ?ml_fname fname =
  match ml_fname with
  | None -> Filename.remove_extension fname ^ ".ml"
  | Some f -> f

(* The texts come before the interface and the export. Under the name of one of
   these, or of the source, they would replace a file that the run reads, or
   keep it from writing the other. *)
let is_other_file ?ml_fname ~fname path =
  List.exists (same_existing_path path)
    [fname; Filename.remove_extension fname ^ ".gadti"; ml_file ?ml_fname fname]

let refuse_ml_texts () =
  raise (Report_toplevel
           ("Option -ml_texts cannot name the source, its interface or its export", None))

(* The refusals that do not depend on the text of the source, so that they
   come before it is read. *)
let refuse_modes ~auto ~do_ml ?ml_fname ?ml_texts interface_mode fname =
  if interface_mode = Update && !Terms.show_extypes then
    raise (Report_toplevel
             ("Options -update and -show_extypes cannot be used together", None));
  (* Update mode retries with imported schemes disabled. Nesting that loop
     inside the settings schedule would leave no single replayable setting
     to report. Verify mode only passes its refusal on, but -auto is kept to
     plain inference. *)
  if auto && interface_mode <> Infer_default then
    raise (Report_toplevel
             ("Option -auto cannot be used with -verify or -update", None));
  let sig_fname = Filename.remove_extension fname ^ ".gadti" in
  Option.iter (fun path ->
      if is_other_file ?ml_fname ~fname path then refuse_ml_texts ()) ml_texts;
  (* Every file the run may write, so that none of them replaces the
     interface it reads. *)
  if interface_mode <> Infer_default then
    List.iter (fun (what, enabled, path) ->
        if enabled && path <> "" && same_existing_path path sig_fname then
          raise (Report_toplevel
                   (Printf.sprintf "Refusing to write %s over the input interface %s"
                      what sig_fname, None)))
      ["OCaml export", do_ml, ml_file ?ml_fname fname;
       "checker log", true, !Checker.log_file;
       "Horn clauses", true, !Horn.output_file]

(* The places of the values that lack the type of their signature in the export
   [text], and those whose signature [ocamlc] rejects, with its error. The result
   is an error if [ocamlc] stops for another reason. It stops at the first such
   value, so each one costs another run while signatures are left. The module
   has the export's name, but none of its files. *)
let compare_with_signatures ~ml_fname signatures text annot =
  (* The first compared value that the output places an error at. *)
  let find_error signatures output =
    let error file =
      List.find_map (fun (index, _) ->
          List.find_opt (fun (part, index) -> file = OCaml.comparison_file part index)
            [`Value, index; `Signature, index]) signatures in
    List.find_map (fun line ->
        Option.bind (Scanf.sscanf_opt line "File %S" Filename.basename) error)
      (String.split_on_char '\n' output) in
  if signatures = [] then Ok ([], []) else
  try
    let dir = Filename.temp_dir "invargent_compare_" "" in
    let ml = Filename.concat dir (Filename.basename ml_fname) in
    let errors = Filename.concat dir "ocamlc.errors" in
    Fun.protect
      ~finally:(fun () ->
          Array.iter (fun file -> Sys.remove (Filename.concat dir file)) (Sys.readdir dir);
          Sys.rmdir dir)
      (fun () ->
         let cmd = Filename.quote_command "ocamlc" ~stderr:errors
             ["-w"; "-a"; "-alert"; "-all"; "-color"; "never"; "-c"; ml] in
         let rec search signatures narrow rejected =
           if signatures = [] then Ok (narrow, rejected) else begin
             write_file_atomically ml
               (text ~compared:(fun index -> List.assoc_opt index signatures)) annot;
             if Sys.command cmd = 0 then Ok (narrow, rejected)
             else
               let output = read_text_file ~what:None errors in
               match find_error signatures output with
               | Some (part, index) ->
                 let signatures = List.remove_assoc index signatures in
                 (match part with
                  | `Value -> search signatures (index :: narrow) rejected
                  | `Signature -> search signatures narrow ((index, output) :: rejected))
               | None -> Error output
           end in
         search signatures [] [])
  with Sys_error message -> Error message

let process_file ?(do_sig=false) ?(do_ml=false)
    ?(overwrite_ml=true) ?ml_fname ?ml_texts
    ?(verif_ml=true) ?(full_annot=false) ?(holes_json=false)
    ?(interface_mode=Infer_default)
    ?(auto=false) ?(auto_timeout = !auto_timeout) ?on_auto_result
    ?on_item_event ?on_normalized
    ?on_written_schemes ?check ?extra_layers ?(read = read_text_file)
    ?(options_applied=false) fname =
  refuse_modes ~auto ~do_ml ?ml_fname ?ml_texts interface_mode fname;
  current_file_name := fname;
  let sig_fname = Filename.remove_extension fname ^ ".gadti" in
  let ml_fname = ml_file ?ml_fname fname in
  let infer_annot_fun = !Infer.annotating_fun in
  let infer_annot_letin = !Infer.annotating_letin in
  let source = read ~what:None fname in
  let sig_source = match interface_mode with
    | Infer_default -> None
    | Verify | Update -> Some (read ~what:(Some "Cannot read interface") sig_fname) in
  (* A caller that knows nothing of the item would infer under other settings
     than the source asks for. *)
  (if not options_applied then match source_options source with
      | [] -> ()
      | (_, loc) :: _ ->
        raise (Report_toplevel ("This run does not apply the #options of a source", Some loc)));
  let disagreements = ref None in
  (* The definitions that update mode infers without their [val], and why. *)
  let disabled = ref [] in
  (* What the last pass did not keep of the interface, and what it still has to
     compare with the new file. *)
  let dropped = ref [] and refused = ref [] in
  let parse_pass () =
    current_file_name := fname;
    let parsed = parse (Lexing.from_string source) in
    match sig_source with
    | None -> parsed, None
    | Some s_src ->
      let iface = Interface.parse_string ~file:sig_fname ~context:parsed s_src in
      let declarations = match !disagreements with
        | Some found -> found
        | None ->
          let found = Interface.disagreements ~declarations:written_declarations
              ~source:s_src ~program_file:fname ~program:parsed iface in
          disagreements := Some found;
          found in
      (match interface_mode, declarations with
       | Verify, { dis_loc; dis_message; dis_repair; _ } :: _ ->
         let repair = match dis_repair with
           | Some repair -> "\nTo repair the interface, " ^ repair ^ "."
           | None -> "" in
         raise (Report_toplevel (dis_message ^ repair, Some dis_loc))
       | _ -> ());
      let prep = prepare_with_interface ~mode:interface_mode ~fname ~sig_fname
          ~disabled:!disabled parsed iface in
      dropped := declarations @ prep.dropped;
      refused := prep.refused;
      prep.annotated, Some prep in
  let report_dropped () =
    if interface_mode = Update then
      List.iter (fun Interface.{ dis_loc; dis_message; _ } ->
          Format.printf "InvarGenT: -update does not keep this item of the interface:@\n\
                         %a@\n%s@\n%!" pr_loc_long dis_loc dis_message)
        (Interface.in_file_order !dropped) in
  let parsed, prep_opt = parse_pass () in
  let restore_annotations () =
    Infer.annotating_fun := infer_annot_fun;
    Infer.annotating_letin := infer_annot_letin in
  Infer.annotating_fun := infer_annot_fun || full_annot;
  Infer.annotating_letin := infer_annot_letin || full_annot;
  (* An imported scheme annotates a definition that the source leaves
     unannotated, so the refusal reports what the search inferred. *)
  let imported_origin = Contract.Interface { file = sig_fname; annotated = false } in
  let make_written_handler ~mode prep_opt source_refused =
    let default_source vs =
      match on_written_schemes with
      | Some f -> f vs
      | None -> Contract.refuse vs in
    match mode, prep_opt with
    | Infer_default, _ | _, None -> default_source
    | Verify, Some prep ->
      (fun vs ->
         let is_imported (v : Contract.verdict) =
           not v.local && Hashtbl.mem prep.active_imported (v.name, v.loc) in
         let vs = List.map (fun v ->
             if is_imported v then { v with Contract.origin = imported_origin } else v) vs in
         default_source vs;
         (* A caller's callback decides about source contracts only; it
            cannot waive the interface being verified. *)
         Contract.refuse (List.filter is_imported vs))
    | Update, Some prep ->
      (fun vs ->
         let failing = List.filter (fun (v : Contract.verdict) ->
             not v.flexible && v.outcome <> Contract.Satisfied) vs in
         let non_imported = List.filter (fun (v : Contract.verdict) ->
             v.local || not (Hashtbl.mem prep.active_imported (v.name, v.loc))) failing in
         if non_imported <> [] then (
           source_refused := true;
           default_source non_imported)) in
  let make_commit_handler prep_opt =
    match interface_mode, prep_opt with
    | Verify, Some prep ->
      Some (check_published_commit ~sig_fname ~published_checks:prep.published_checks
              ~on_verdicts:(fun ~extra_packages vs ->
                  Option.iter (fun f -> f vs) on_written_schemes;
                  Contract.refuse ~extra_packages vs))
    | _ -> None in
  if List.exists (fun item -> struct_item_holes item <> []) parsed then (
    restore_annotations ();
    let source_refused = ref false in
    let hole_written = make_written_handler ~mode:interface_mode prep_opt source_refused in
    report_holes ~json:holes_json ~source ?on_commit:(make_commit_handler prep_opt)
      ~on_written_schemes:hole_written ?on_item_event fname parsed);
  let check_in_driver = match check with
    | None -> !Checker.enabled
    | Some _ -> false in
  let initial_solver_flags = Defs.save_solver_flags () in
  let initial_deadcode = !Defs.deadcode_flag in
  let is_retryable_exn ~source_refused = function
    | _ when source_refused -> false
    | NoAnswer _ | Contradiction _ | NumDefs.Projection_limit _
    | NumDefs.Guard_search_limit _ -> true
    | Checker.Rejected { refuted = true; _ } -> true
    | Checker.Rejected { refuted = false; _ } -> false
    | Report_toplevel (msg, _) ->
      not (String.starts_with ~prefix:"Checker: " msg)
    | _ -> false in
  let find_failed_by_loc prep = function
    | Report_toplevel (_, Some lc)
    | Contradiction (_, _, _, lc)
    | NoAnswer (_, _, _, lc)
    | Checker.Rejected { loc = lc; _ } ->
      Hashtbl.fold (fun (x, item_loc) (entry : Interface.val_entry) acc ->
          match acc with
          | Some _ -> acc
          | None when same_loc item_loc lc || same_loc entry.ve_loc lc -> Some (x, item_loc)
          | None -> None) prep.active_imported None
    | _ -> None in
  let run_single_pass pass_parsed pass_prep_opt =
    let source_refused = ref false in
    let eff_written = make_written_handler ~mode:interface_mode pass_prep_opt source_refused in
    let eff_commit = make_commit_handler pass_prep_opt in
    let current_item = ref None in
    let failed_item = ref None in
    let eff_item_event = match interface_mode, on_item_event with
      | Update, _ ->
        Some (fun ev ->
            (match ev with
             | Infer.Item_enter { name; loc; diagnostic_retry = false; _ } ->
               current_item := Some (name, loc);
               failed_item := None
             | Infer.Item_done { name; diagnostic_retry = false; committed = true; _ } ->
               (match !current_item with
                | Some (n, _) when n = name -> current_item := None; failed_item := None
                | _ -> ())
             | Infer.Item_done { name; diagnostic_retry = false; committed = false; _ } ->
               (match !current_item with
                | Some (n, loc) when n = name -> failed_item := Some (n, loc)
                | _ -> ())
             | _ -> ());
            Option.iter (fun f -> f ev) on_item_event)
      | (Infer_default | Verify), cb -> cb in
    (* Whether to go on without the contract of a definition that fails with
       it. Where [Infer.infer_prog] cannot, the handler below starts again. *)
    let drop_written = match interface_mode, pass_prep_opt with
      | Update, Some prep ->
        Some (fun item exn ->
            let _, loc as key = struct_item_name_loc item in
            match Hashtbl.find_opt prep.active_imported key with
            | Some entry when is_retryable_exn ~source_refused:!source_refused exn ->
              Hashtbl.remove prep.active_imported key;
              disabled := (key, Unconfirmed) :: !disabled;
              refused := (entry, loc, Unconfirmed) :: !refused;
              true
            | _ -> false)
      | _ -> None in
    try
      Ok (infer ~check:check_in_driver ?on_commit:eff_commit
            ?on_item_event:eff_item_event ?drop_written ?on_normalized
            ~on_written_schemes:eff_written ?extra_layers pass_parsed)
    with exn ->
      match interface_mode, pass_prep_opt with
      | Update, Some prep when is_retryable_exn ~source_refused:!source_refused exn ->
        let target = match !failed_item with
          | Some key when Hashtbl.mem prep.active_imported key -> Some key
          | _ -> find_failed_by_loc prep exn in
        (match target with
         | Some key -> Error key
         | None -> raise exn)
      | _ -> raise exn in
  let reset_for_replay () =
    Terms.reset_state ();
    Infer.reset_state ();
    Defs.restore_solver_flags initial_solver_flags;
    Defs.deadcode_flag := initial_deadcode;
    Infer.uses_pos_assertions := false in
  let rec run_passes pass_parsed pass_prep_opt =
    match run_single_pass pass_parsed pass_prep_opt with
    | Ok (_, annot) -> pass_parsed, pass_prep_opt, annot
    | Error failed_key -> infer_without [failed_key, Unconfirmed]
  and infer_without keys =
    reset_for_replay ();
    disabled := keys @ !disabled;
    let pass_parsed, pass_prep_opt = parse_pass () in
    run_passes pass_parsed pass_prep_opt in
  (* [Aux.write_file_atomically] adds the final newline. *)
  let sig_body annot = Format.asprintf "%a" pr_signature annot in
  let read_back body =
    match Interface.parse_string ~file:sig_fname (body ^ "\n") with
    | written -> Ok written
    | exception ((Report_toplevel (msg, _) | Contradiction (_, msg, _, _)
                 | NoAnswer (_, msg, _, _)) as exn) -> Error (msg, exn) in
  (* The kept contracts that do not read back among the declarations of the new
     file. A [val] does not use another one, so each is tried by itself. *)
  let unreadable_contracts prep annot =
    let reads item =
      read_back (sig_body (List.filter (function
          | ILetRecVal _ | ILetVal _ | IPrimVal _ as other -> other == item
          | _ -> true) annot)) in
    List.filter_map (function
        | ILetRecVal (_, x, _, _, _, _, _, loc)
        | ILetVal (_, PVar (x, _), _, _, _, _, _, loc) as item
          when Hashtbl.mem prep.active_imported (x, loc) ->
          (match reads item with
           | Ok _ -> None
           | Error (msg, _) -> Some ((x, loc), Unreadable msg))
        | _ -> None) annot in
  (* A kept contract can print ahead of a declaration that it needs. Without
     any contract the types print in the order of the source. *)
  let rec readable (pass_parsed, pass_prep_opt, annot) =
    let body = sig_body annot in
    match read_back body with
    | Ok written -> pass_parsed, pass_prep_opt, annot, body, written
    | Error (_, exn) ->
      let reason = String.trim (Format.asprintf "%a" pr_exception exn) in
      let without = match pass_prep_opt with
        | None -> []
        | Some prep ->
          match unreadable_contracts prep annot with
          | [] -> Hashtbl.fold (fun key _ keys -> (key, Unreadable_file) :: keys)
                    prep.active_imported []
          | found -> found in
      if without = [] then
        raise (Report_toplevel
                 (Printf.sprintf
                    "Refusing to write %s: even the interface inferred without it \
                     does not read back:\n%s" sig_fname reason, None));
      Format.printf
        "InvarGenT: The regenerated %s does not read back, inferring again \
         without %s:@\n%s@\n%!" sig_fname
        (String.concat ", " (List.map (fun ((x, _), _) -> "val " ^ x) without)) reason;
      (* Inference can have refused a contract only because of one of these, so
         the refused ones get another try. But a contract can also make a later
         definition fail, one that the last pass typed. So this ends, at the
         latest, with no contract at all. *)
      let kept = match pass_prep_opt with
        | None -> []
        | Some prep ->
          Hashtbl.fold (fun key _ keys ->
              if List.mem_assoc key without then keys else key :: keys)
            prep.active_imported [] in
      let refused, unreadable =
        List.partition (fun (_, why) -> why = Unconfirmed) !disabled in
      let unreadable = without @ unreadable in
      let rec first_to_finish keys = function
        | [] -> disabled := []; infer_without keys
        | more :: rest ->
          disabled := [];
          match infer_without keys with
          | pass -> pass
          | exception exn when is_retryable_exn ~source_refused:false exn ->
            (* This pass can have refused some of them by themselves again. *)
            let refused_again = !disabled in
            let more = List.map (fun key ->
                key, Option.value (List.assoc_opt key refused_again) ~default:Unfinished)
                more in
            first_to_finish (more @ keys) rest in
      readable (first_to_finish unreadable
                  (List.filter (( <> ) []) [List.map fst refused; kept])) in
  (* Report the [val]s that the new file, if there is one, does not have. A
     definition can get the type of the [val] that inference refused. *)
  let drop_changed_vals (pass_parsed, pass_prep_opt) new_file =
    let changed prep unused = match new_file, sig_source with
      | Some (written_source, written), Some source ->
        Interface.changed_vals ~source ~program_file:fname ~program:pass_parsed
          ~written_source ~written prep.interface unused
      | _ -> [] in
    Option.iter (fun prep ->
        let unused = Hashtbl.fold (fun loc checks unused ->
            List.map (fun { entry; source_scheme; _ } -> entry, loc, source_scheme) checks
            @ unused) prep.published_checks [] in
        let lost = List.filter_map (fun ((entry : Interface.val_entry), loc, reason) ->
            if new_file <> None && changed prep [entry, loc, None] = [] then None
            else Some Interface.{
                dis_loc = entry.ve_loc; dis_program_loc = Some loc; dis_repair = None;
                dis_message =
                  Printf.sprintf "Interface %s gives val %s a type that %s"
                    sig_fname entry.ve_name
                    (match reason with
                     | Unconfirmed -> "inference does not confirm in " ^ fname
                     | Unfinished ->
                       "is among those that remained, with which inference fails in " ^ fname
                     | Unreadable msg -> "does not read back from the new file: " ^ msg
                     | Unreadable_file ->
                       "goes with every other: the new file does not read back with them") })
            !refused in
        dropped := !dropped @ changed prep unused @ lost) pass_prep_opt in
  let infer_annot attempt_parsed =
    let _, _, annot = run_passes attempt_parsed None in
    annot in
  let run_once attempt_parsed =
    let annot = infer_annot attempt_parsed in
    Option.iter (fun check_fn -> check_fn annot) check;
    annot in
  let target_log = !Checker.log_file in
  let saved_smt_log = !Smt.log in
  (* Under [-auto], the staging file of the attempt in flight, and after a
     win the winning one, which post-inference Horn sessions append to. Only
     the [Fun.protect] around the whole auto run closes it, so reporting, a
     raising [on_auto_result] callback, Horn and publication all leave
     through the same cleanup. *)
  let staged_log : (Unix.file_descr * out_channel) option ref = ref None in
  let discard_staged () =
    Option.iter (fun (_, staged_ch) ->
        staged_log := None;
        Smt.log := None;
        close_out_noerr staged_ch)
      !staged_log in
  let run_horn annot =
    if !Horn.output_file <> "" then Horn.export ~source:fname annot;
    if !Horn.model_file <> "" then Horn.check_model annot;
    if !Horn.answer_check then Horn.check_answer annot in
  let annot, update_body =
    if not auto then (
      let annot, update_body =
        try
          let (pass_parsed, pass_prep_opt, annot) as last = run_passes parsed prep_opt in
          match interface_mode with
          | Update when do_sig ->
            let pass_parsed, pass_prep_opt, annot, body, written = readable last in
            drop_changed_vals (pass_parsed, pass_prep_opt) (Some (body, written));
            annot, Some body
          | Update -> drop_changed_vals (pass_parsed, pass_prep_opt) None; annot, None
          | Infer_default | Verify -> annot, None
        with exn -> restore_annotations (); raise exn in
      report_dropped ();
      restore_annotations ();
      (match check with
       | Some check_fn -> check_fn annot
       | None -> if !Checker.enabled then print_checker_time ());
      run_horn annot;
      annot, update_body)
    else (
      let baseline = snapshot_auto_config () in
      let baseline_reward = !SearchConfig.reward_constrn in
      let initial_checker = save_checker_state () in
      let has_pos_assertions = program_has_pos_assertions parsed in
      let schedule =
        auto_schedule ~has_pos_assertions ~richer_answers:!SearchConfig.richer_answers
          ~reward_constrn:baseline_reward baseline in
      let timeout_active = auto_timeout > 0 in
      let flush_buffered s =
        if s <> "" then (output_string stdout s; flush stdout) in
      let run_schedule () =
        (* [-reached] reports the strategies of the attempt whose outcome
           the run reports, or of every attempt when all of them timed out. *)
        let rec loop idx rev_attempts first_concrete timed_out_reached = function
          | [] ->
            let attempts = List.rev rev_attempts in
            print_auto_attempts attempts;
            Option.iter (fun cb ->
                cb { winning_flags = None; winning_attempt = None; attempts })
              on_auto_result;
            (match first_concrete with
             | Some (exn, flags, pkg_snap, reached) ->
               List.iter Strategy.mark reached;
               Proposer.restore pkg_snap;
               Defs.restore_solver_flags flags;
               raise exn
             | None ->
               List.iter Strategy.mark timed_out_reached;
               Defs.clear_solver_flags ();
               raise (Report_toplevel
                        (Printf.sprintf
                           "Auto mode: every scheduled attempt exceeded the \
                            -auto_timeout limit (%d s CPU)"
                           auto_timeout,
                         None)))
          | (cfg, flags) :: rest ->
            if idx > 1 then (
              reset_for_replay ();
              restore_checker_state initial_checker);
            apply_auto_config ~reward_constrn:baseline_reward cfg;
            (* Holding the staging file open in [Smt.log] keeps
               [Checker.start_solver] from opening the target path. *)
            if target_log <> "" || saved_smt_log <> None then (
              let fd, ch = open_staging_log () in
              staged_log := Some (fd, ch);
              Smt.log := Some ch);
            let t0 = Unix.gettimeofday () in
            let failed_reached = ref [] in
            let outcome, buffered =
              with_buffered_stdout (fun () ->
                  try
                    let annot, reached =
                      Strategy.preserving_reached (fun () ->
                          (* Entered outside the timer, so a tick that lands
                             while a search installs its guard budget cannot
                             leave that budget to the next attempt. *)
                          GuardBudget.without_guard_search_budget (fun () ->
                              try
                                with_attempt_timeout auto_timeout (fun () ->
                                    let attempt_parsed =
                                      if idx = 1 then parsed
                                      else fst (parse_pass ()) in
                                    run_once attempt_parsed)
                              with exn ->
                                let bt = Printexc.get_raw_backtrace () in
                                failed_reached := Strategy.reached ();
                                Printexc.raise_with_backtrace exn bt)) in
                    Ok (annot, reached)
                  with exn ->
                    let bt = Printexc.get_raw_backtrace () in
                    Error (exn, bt, Defs.save_solver_flags (),
                           Proposer.save ~include_constructors:true (),
                           !failed_reached)) in
            let dt = Unix.gettimeofday () -. t0 in
            match outcome with
            | Ok (annot, reached) ->
              List.iter Strategy.mark reached;
              let attempt = {
                attempt_index = idx;
                attempt_flags = flags;
                attempt_status = Auto_ok;
                attempt_wall_time = dt;
              } in
              let attempts = List.rev (attempt :: rev_attempts) in
              print_auto_attempts attempts;
              flush_buffered buffered;
              Format.printf "InvarGenT: Auto settings: %s (attempt %d)@\n%!"
                (format_auto_flags flags) idx;
              Option.iter (fun cb ->
                  cb { winning_flags = Some flags;
                       winning_attempt = Some idx;
                       attempts })
                on_auto_result;
              annot
            | Error (exn, bt, flags_snap, pkg_snap, reached) ->
              discard_staged ();
              if is_auto_retryable ~timeout_active exn then (
                let timed_out = timeout_active && is_auto_timeout exn in
                let attempt = {
                  attempt_index = idx;
                  attempt_flags = flags;
                  attempt_status = if timed_out then Auto_timeout else Auto_failed;
                  attempt_wall_time = dt;
                } in
                let first_concrete =
                  if timed_out || first_concrete <> None then first_concrete
                  else Some (exn, flags_snap, pkg_snap, reached) in
                let timed_out_reached =
                  if timed_out then reached @ timed_out_reached
                  else timed_out_reached in
                loop (idx + 1) (attempt :: rev_attempts) first_concrete
                  timed_out_reached rest)
              else (
                let attempt = {
                  attempt_index = idx;
                  attempt_flags = flags;
                  attempt_status = Auto_failed;
                  attempt_wall_time = dt;
                } in
                let attempts = List.rev (attempt :: rev_attempts) in
                print_auto_attempts attempts;
                flush_buffered buffered;
                Option.iter (fun cb ->
                    cb { winning_flags = None; winning_attempt = None; attempts })
                  on_auto_result;
                List.iter Strategy.mark reached;
                Printexc.raise_with_backtrace exn bt) in
        loop 1 [] None [] schedule in
      let publish () =
        Option.iter (fun (staged_fd, staged_ch) ->
            publish_staged_log ?into:saved_smt_log ~target:target_log
              staged_fd staged_ch)
          !staged_log in
      Fun.protect
        ~finally:(fun () ->
            discard_staged ();
            Smt.log := saved_smt_log)
        (fun () ->
           let annot =
             Fun.protect
               ~finally:(fun () ->
                   apply_auto_config ~reward_constrn:baseline_reward baseline;
                   restore_annotations ())
               run_schedule in
           if check = None && !Checker.enabled then print_checker_time ();
           (try run_horn annot
            with exn ->
              let bt = Printexc.get_raw_backtrace () in
              (* The transcript that led to a Horn or checker error is still
                 published; a publication error yields to the original one. *)
              (try publish () with Sys_error _ -> ());
              Printexc.raise_with_backtrace exn bt);
           publish ();
           annot), None) in
  let write_file path printer = write_file_atomically path printer annot in
  let writes_ml () =
    do_ml && (overwrite_ml || not (Sys.file_exists ml_fname)) in
  (* Each text says more than the one before, and the second group has every
     or-pattern written out. An export gets the next only if it fails, or if
     OCaml gives a value a less general type than the interface does, so that
     any other export keeps its text. [tools/compare_exports.py] finds the same
     text in two versions by its name. *)
  let exports =
    let funtys = full_annot || infer_annot_fun
    and lettys = full_annot || (infer_annot_fun && !let_in_fallback) in
    List.concat_map (fun (or_patterns, suffix) ->
        let text name ~bind_types ~name_hidden ~funtys ~lettys =
          name ^ suffix, fun ~compared ->
            OCaml.pr_ml_comparing ~compared ~or_patterns ~bind_types ~name_hidden
              ~funtys ~lettys in
        [text "plain" ~bind_types:false ~name_hidden:false ~funtys:full_annot ~lettys:full_annot;
         text "annotated" ~bind_types:false ~name_hidden:false ~funtys ~lettys;
         text "binding" ~bind_types:true ~name_hidden:false ~funtys ~lettys;
         text "naming" ~bind_types:true ~name_hidden:true ~funtys ~lettys])
      [true, ""; false, "-split"] in
  let export_text pr_ml = Terms.pr_to_str (pr_ml ~compared:(fun _ -> None)) annot in
  Option.iter (fun path ->
      let entry (name, pr_ml) =
        Holes.json_object
          ["name", Holes.json_string name;
           match export_text pr_ml with
           | text -> "text", Holes.json_string text
           | exception Report_toplevel (reason, _) -> "refused", Holes.json_string reason] in
      write_file_atomically ~allow_in_place_regular:false path Format.pp_print_string
        (Holes.json_list (List.map entry exports));
      (* Before a file exists, only its name can be compared. Two names can still
         be one file, by another spelling, a link, or letters of another case. *)
      if is_other_file ~ml_fname ~fname path then (
        Sys.remove path;
        refuse_ml_texts ()))
    ml_texts;
  (* The texts can drop different clauses, so one can have a pattern that OCaml
     cannot write where the next has not. *)
  let refusal = ref None in
  let rec next_export tried = function
    | [] -> None
    | (_, pr_ml) :: rest ->
      match export_text pr_ml with
      | text when List.mem text tried -> next_export tried rest
      | text -> Some ((text, pr_ml), rest)
      | exception (Report_toplevel _ as exn) ->
        if Option.is_none !refusal then refusal := Some exn;
        next_export tried rest in
  (* A program that has no export gets no interface either. *)
  let first_export =
    if not (writes_ml ()) then None
    else match next_export [] exports with
      | None -> raise (Option.get !refusal)
      | first -> first in
  let write_sig = match interface_mode with
    | Verify -> false
    | Infer_default | Update -> do_sig in
  if write_sig then (
    (match interface_mode with
     | Update ->
       let body = Option.get update_body in
       write_file_atomically ~allow_in_place_regular:false sig_fname
         Format.pp_print_string body
     | Infer_default | Verify ->
       write_file sig_fname pr_signature);
    Format.printf "InvarGenT: Generated file %s@\n%!" sig_fname);
  let write_ml = write_file_atomically ml_fname Format.pp_print_string in
  match first_export with
  (* The interface may have been written under the same name. *)
  | Some ((text, _ as export), rest) when writes_ml () ->
    write_ml text;
    Format.printf "InvarGenT: Generated file %s@\n%!" ml_fname;
    if not verif_ml then None else
    let cmd = "ocamlc -w -25 -c " ^ Filename.quote ml_fname in
    let compile () =
      let res = Sys.command cmd in
      Format.printf "InvarGenT: Command \"%s\" exited with code %d@\n%!"
        cmd res;
      res in
    let rewrite (text, _) =
      write_ml text;
      Format.printf "InvarGenT: Regenerated file %s@\n%!" ml_fname;
      compile () in
    let rec verify export tried rest res =
      if res = 0 then res, export, tried, rest
      else match next_export tried rest with
        | None -> res, export, tried, rest
        | Some ((text, _ as next), rest) ->
          verify next (text :: tried) rest (rewrite next) in
    let res, (_, pr_ml as export), tried, rest = verify export [text] rest (compile ()) in
    let res =
      if res <> 0 then res
      else
        let values = Array.of_list (OCaml.compared_values annot) in
        let signatures, unsolved =
          List.partition_map (fun (index, value) ->
              match OCaml.promised_type value.OCaml.scheme with
              | Ok promised -> Left (index, promised)
              | Error reason -> Right (index, reason))
            (List.of_seq (Array.to_seqi values)) in
        let not_compared what reason =
          Format.printf
            "InvarGenT: Could not compare the %s OCaml export %s with its interface:@\n%s@\n%!"
            what ml_fname reason in
        match compare_with_signatures ~ml_fname signatures pr_ml annot with
        | Error output -> not_compared "types of" output; res
        | Ok (narrow, rejected) ->
          List.iter (fun (index, reason) ->
              not_compared ("type of " ^ values.(index).OCaml.value ^ " in") reason)
            (List.sort compare (unsolved @ rejected));
          let signatures =
            List.filter (fun (index, _) -> not (List.mem_assoc index rejected)) signatures in
          let improvable =
            List.exists (fun index -> not values.(index).OCaml.written_in_ocaml) in
          (* The text with the fewest narrow values, and the first of those. *)
          let rec best export narrow tried rest =
            if not (improvable narrow) then export, narrow
            else match next_export tried rest with
              | None -> export, narrow
              | Some ((text, pr_ml as next), rest) ->
                match compare_with_signatures ~ml_fname signatures pr_ml annot with
                | Ok (fewer, _) when List.compare_lengths fewer narrow < 0 ->
                  best next fewer (text :: tried) rest
                | Ok _ | Error _ -> best export narrow (text :: tried) rest in
          let chosen, fewer = best export narrow tried rest in
          (* An [.mli] beside the export can refuse the types of [chosen]. *)
          let res, narrow =
            if chosen == export then res, narrow
            else match rewrite chosen with
              | 0 -> 0, fewer
              | _ -> rewrite export, narrow in
          if narrow <> [] then
            Format.printf
              "InvarGenT: OCaml export %s is less general than its interface. \
               OCaml gives a narrower type to %s.@\n%!"
              ml_fname
              (String.concat ", "
                 (List.map (fun index -> values.(index).OCaml.value)
                    (List.sort compare narrow)));
          res in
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
      if write_sig then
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
    if res <> 0 then
      Option.iter (Format.printf "%a@\n%!" pr_exception) !refusal;
    Some res
  (* An .ml file this run did not write may be stale: verifying it would
     say nothing about the current program. *)
  | _ ->
    if do_ml then
      Format.printf
        "InvarGenT: File %s not generated or verified, use option -overwrite_ml@\n%!"
        ml_fname;
    None

let set_pow_scaling v =
  SearchConfig.complexity_scale := `Pow v

let format_help_float x =
  let ensure_decimal s =
    if String.contains s '.' || String.contains s 'e' || String.contains s 'E'
    then s else s ^ ".0" in
  let rec try_prec = function
    | [] -> ensure_decimal (Printf.sprintf "%.17g" x)
    | prec :: rest ->
      let s = Printf.sprintf "%.*g" prec x in
      if float_of_string_opt s = Some x then ensure_decimal s
      else try_prec rest in
  if Float.is_finite x then try_prec [15; 16; 17]
  else string_of_float x

let set_lin_thres_scaling v =
  SearchConfig.complexity_scale := `LinThres (2.0, v)

type cli_run = {
  run : string -> int option;
  dead_code_helps : string -> bool;
  full_annot : unit -> bool;
}

(* Counts the definitions that inference has typed, and keeps the most that one
   pass over the program reached. *)
let count_typed () =
  let pass = ref 0 and most = ref 0 in
  most, function
    | Infer.Item_declarations _ -> pass := 0
    | Infer.Item_done {committed = true; diagnostic_retry = false; _} ->
      incr pass;
      most := max !most !pass
    | Infer.Item_done _ | Infer.Item_enter _ -> ()

(* The processor time, in seconds, that a refused run may itself spend on finding
   out whether [-allow_dead_code] helps. An external solver's time is not counted. *)
let dead_code_retry_seconds = 10

(* Disjunction elimination builds about N² candidates for each pair of sides it
   combines, all at once. On a small program 1000 already takes gigabytes. *)
let max_postcond_rotations = 1000

(* [Unix.setitimer] takes no longer time on macOS. *)
let max_auto_timeout = 100_000_000

(* The options that a source may hold in [#options]: they say how to search for
   the types and how the exported OCaml is annotated. Whoever sends a source
   must not decide what is checked, written, run or printed, so an option that
   is not listed here is refused. *)
let source_options_allowed = [
  "-full_annot"; "-not_annotating_fun"; "-annotating_letin"; "-let_in_fallback";
  "-keep_assert_false";
  "-term_abduction_timeout"; "-term_abduction_fail";
  "-convergence_step"; "-iterations_timeout";
  "-num_abduction_rotations"; "-num_prune_at"; "-num_abduction_timeout";
  "-num_abduction_candidates"; "-num_abduction_fail"; "-num_search_rows";
  "-guard_abduction_work"; "-more_general_num";
  "-affine_penalty"; "-reward_constrn"; "-complexity_penalty";
  "-concl_abd_penalty"; "-abd_lin_thres_scaling"; "-abd_pow_scaling";
  "-prefer_bound_to_local"; "-prefer_bound_to_outer"; "-only_off_by_1";
  "-same_with_assertions"; "-stronger_pruning"; "-richer_answers";
  "-prefer_guess"; "-more_existential";
  "-postcond_rotations"; "-postcond_opti_limit"; "-postcond_subopti_limit";
  "-disable"; "-no_cycles";
]

(* The other options, by the reason that the refusal gives. A test fails on an
   option that is in neither list. *)
let command_line_only = [
  "it weakens the check", ["-no_check"; "-no_verif"];
  (* They set different references, so that neither could undo the other's
     effect if one came from the source. *)
  "it changes the check for dead code", ["-allow_dead_code"; "-force_no_dead_code"];
  "it sets the limits of the check", ["-check_rlimit"; "-check_timeout"];
  "it does not ensure correct answers", ["-no_num_abduction"];
  "it names a command to run", ["-check_solver"];
  "it names a file", ["-ml_file"; "-ml_texts"; "-check_log"; "-horn"; "-horn_model"];
  "it chooses the files that a run reads or writes",
  ["-no_sig"; "-no_ml"; "-overwrite_ml"; "-verify"; "-update"];
  "it belongs to the export of Horn clauses",
  ["-horn_entry"; "-horn_int"; "-horn_check_answer"];
  "it chooses what a run prints",
  ["-inform"; "-time"; "-show_extypes"; "-holes_json"; "-check_verbose";
   "-reached"; "-reducer_counts"; "-trace"; "-trace_answers";
   "-list_strategies"; "-build_profile"];
  "it tries settings that the source does not state", ["-auto"; "-auto_timeout"];
  "it says whether to read the options of a source", ["-no_source_options"];
]

(* Applies the words of [#options] as [Arg] would apply them on the command
   line, each option on its own so that an error has its place. *)
let apply_source_options specs words =
  let refuse loc msg = raise (Report_toplevel (msg, Some loc)) in
  let known name = List.exists (fun (name', _, _) -> name' = name) specs in
  let rec apply = function
    | [] -> ()
    | (word, loc) :: rest ->
      if not (String.starts_with ~prefix:"-" word) then
        refuse loc ("Expected an option of the command line, found " ^ word);
      let name, joined = match String.index_opt word '=' with
        | Some i when not (known word) -> String.sub word 0 i, true
        | _ -> word, false in
      if not (List.mem name source_options_allowed) then
        refuse loc (match List.find_opt (fun (_, names) -> List.mem name names)
                            command_line_only with
          | Some (reason, _) ->
            Printf.sprintf "Option %s can be given only on the command line: %s" name reason
          | None -> "Unknown option " ^ name);
      let (_, spec, _) as option =
        List.find (fun (name', _, _) -> name' = name) specs in
      let takes_value = match spec with
        | Arg.Unit _ | Arg.Set _ | Arg.Clear _ -> false
        | _ -> true in
      let args, loc, rest = match rest with
        | (value, value_loc) :: rest when takes_value && not joined ->
          [word; value], loc_union loc value_loc, rest
        | _ -> [word], loc, rest in
      (try Arg.parse_argv ~current:(ref 0) (Array.of_list ("#options" :: args))
             [option] (fun _ -> assert false) ""
       with Arg.Bad msg ->
         (* The usage follows on the next lines. *)
         refuse loc (List.hd (String.split_on_char '\n' msg)));
      apply rest in
  apply words

let cli_options ?on_item_event ?on_normalized ?check () =
  let do_ml = ref true
  and overwrite_ml = ref false
  and ml_fname = ref ""
  and ml_texts = ref None
  and do_sig = ref true
  and verif_ml = ref true
  and full_annot = ref false
  and holes_json = ref false
  and auto = ref false
  and verify_mode = ref false
  and update_mode = ref false
  and read_source_options = ref true in
  let with_integer_ref ((_, spec, _) as option) =
    option, (match spec with Arg.Set_int target -> Some target | _ -> None) in
  (* A value the search or the solver cannot use must not reach it: the failure
     would read as a verdict on the program (#1244, #1288). *)
  let checked_int ~least ?(most=max_int) name set limit help =
    let kind = if least > 0 then "positive" else "nonnegative" in
    let set n =
      if n < least then
        raise (Arg.Bad (Printf.sprintf "%s: expected a %s %s" name kind limit));
      if n > most then
        raise (Arg.Bad (Printf.sprintf "%s: expected a %s of at most %d" name limit most));
      set n in
    name, Arg.Int set, help in
  let nonnegative_int ?most name target limit help =
    checked_int ~least:0 ?most name ((:=) target) limit help, Some target in
  let positive_int name target limit help =
    checked_int ~least:1 name ((:=) target) limit help, Some target in
  let cli = List.map with_integer_ref [
    "-inform", Arg.Set Infer.inform_toplevel,
    " Print type schemes of toplevel definitions as they are inferred";
    "-time", Arg.Set Infer.time_toplevel,
    " Print inference time per toplevel definition and checker time, obligations, \
      solver queries and how many queries have quantified goals";
    "-no_sig", Arg.Clear do_sig,
    " Do not generate the `.gadti` file";
    "-verify", Arg.Set verify_mode,
    " Verify toplevel definitions against the existing `.gadti` file without rewriting it";
    "-update", Arg.Set update_mode,
    " Infer toplevel definitions using the existing `.gadti` file, retrying failing \
      definitions without their interface annotations, and regenerate `.gadti`";
    "-no_ml", Arg.Clear do_ml,
    " Do not generate the `.ml` file";
    "-overwrite_ml", Arg.Set overwrite_ml,
    " Overwrite the `.ml` file if it already exists";
    "-ml_file", Arg.Set_string ml_fname,
    "<file> Generate the exported OCaml file under the provided name";
    "-ml_texts", Arg.String (fun path -> ml_texts := Some path),
    "<file> For debugging, write every text that the OCaml export can have to this file, \
     as JSON, in the order in which they are tried";
    "-no_verif", Arg.Clear verif_ml,
    " Do not call `ocamlc -c` on the generated `.ml` file";
    "-holes_json", Arg.Set holes_json,
    " Report the holes (?) of an incomplete program as one JSON document on \
     standard output";
    "-auto", Arg.Set auto,
    " Retry a failed inference over a fixed schedule of search settings and \
     report the settings that succeeded";
    "-full_annot", Arg.Set full_annot,
    " Annotate the `function` and `let..in` nodes in generated OCaml code";
    "-keep_assert_false", Arg.Clear OCaml.drop_assert_false,
    " Keep `assert false` clauses in exported code and delay negative guards by one search pass, retrying the earlier schedule if an assertion stays reachable. This can change the inferred type";
    "-allow_dead_code", Arg.Clear Defs.nodeadcode,
    " Allow more programs with dead code";
    "-force_no_dead_code", Arg.Set Defs.force_nodeadcode,
    " Forbid programs with dead code (can discard some good programs with \
     `min` or `max` in invariants)";
  ] @ [
    nonnegative_int "-term_abduction_timeout" SearchConfig.term_abd_timeout
    "step limit"
    (Printf.sprintf
       "<steps> Limit on term simple abduction steps (default %d). \
        A branch whose search runs out while it varies parts of types \
        gets one more pass with the same limit"
       !SearchConfig.term_abd_timeout);
    nonnegative_int "-term_abduction_fail" SearchConfig.term_abd_fail
    "step limit"
    (Printf.sprintf
       "<steps> Limit on backtracking steps in term joint abduction (default %d)"
       !SearchConfig.term_abd_fail);
    (checked_int ~least:0 "-convergence_step"
       (fun n -> SearchConfig.convergence_step := Some n)
    "iteration"
    (Printf.sprintf
       "<iteration> Fix the widening schedule. By default the search can jump to \
        iteration %d when the same answers leave a caller demand open. \
        Skipped rounds count toward the budget. \
        A restart past the threshold gives strengthening a longer window"
       SearchConfig.disj_step.(Array.length SearchConfig.disj_step - 1)), None);
    (* Zero would leave out even the coefficients +/- 1, and then almost no
       numeric constraint has an answer. *)
    positive_int "-num_abduction_rotations" SearchConfig.num_abd_rotations
    "coefficient bound"
    (Printf.sprintf
       "<N> Numerical abduction: enumerate coefficients from +/- 1/N to +/- N before fitting branch samples (default %d)"
       !SearchConfig.num_abd_rotations);
    nonnegative_int "-num_prune_at" SearchConfig.num_abd_prune_at
    "element count"
    (Printf.sprintf
       "<N> Keep less than N elements in abduction sums (default %d)"
       !SearchConfig.num_abd_prune_at);
    nonnegative_int "-num_abduction_timeout" GuardBudget.abd_timeout_count
    "step limit"
    (Printf.sprintf
       "<steps> Limit on numerical simple abduction steps (default %d)"
       !GuardBudget.abd_timeout_count);
    nonnegative_int "-num_abduction_candidates" SearchConfig.num_abd_candidates_count
    "candidate limit"
    (Printf.sprintf
       "<count> Limit on candidate work in a first numerical simple abduction search (default %d)"
       !SearchConfig.num_abd_candidates_count);
    nonnegative_int "-guard_abduction_work" GuardBudget.guard_abduction_work
    "work limit"
    (Printf.sprintf
       "<count> Limit on cumulative candidate and projection work in a guarded search (default %d)"
       !GuardBudget.guard_abduction_work);
    nonnegative_int "-num_search_rows" GuardBudget.search_max_rows
    "row limit"
    (Printf.sprintf
       "<rows> Limit on rows per abduction projection, extremum split, disjunction arm projection or cyclic replay implication (default %d)"
       !GuardBudget.search_max_rows);
    nonnegative_int ~most:max_auto_timeout "-auto_timeout" auto_timeout
    "auto timeout in seconds"
    (Printf.sprintf
       "<seconds> Per-attempt OCaml CPU time limit in seconds under -auto \
        (default %d, 0 disables; does not cap external SMT solver time)"
       !auto_timeout);
    nonnegative_int "-num_abduction_fail" SearchConfig.num_abd_fail_timeout_count
    "step limit"
    (Printf.sprintf
       "<steps> Limit on backtracking steps in numerical joint abduction (default %d)"
       !SearchConfig.num_abd_fail_timeout_count);
  ] @ List.map with_integer_ref [
    "-affine_penalty", Arg.Set_int SearchConfig.affine_penalty,
    (Printf.sprintf
       "<penalty> How much to penalize an abduction candidate inequality for \
        containing a constant term (default %d)"
       !SearchConfig.affine_penalty);
    "-reward_constrn", Arg.Set_int SearchConfig.reward_constrn,
    (Printf.sprintf
       "<reward> How much to reward introducing a constraint on a so-far \
        unconstrained variable, or penalize if negative (default %d)"
       !SearchConfig.reward_constrn);
    "-complexity_penalty", Arg.Set_float SearchConfig.complexity_penalty,
    (let scaling_desc =
       match !SearchConfig.complexity_scale with
       | `LinThres _ -> "the linear (default) or power scaling"
       | `Pow _ -> "the linear or power (default) scaling" in
     Printf.sprintf
       "<coefficient> How much to penalize for complexity; the coefficient of either \
        %s (default %s)"
       scaling_desc (format_help_float !SearchConfig.complexity_penalty));
    "-abd_lin_thres_scaling", Arg.Float set_lin_thres_scaling,
    (let base =
       "<height> Scale the complexity cost of coefficients linearly with a jump of \
        the given height after coefficient 1" in
     match !SearchConfig.complexity_scale with
     | `LinThres (_, h) -> Printf.sprintf "%s (default %s)" base (format_help_float h)
     | `Pow _ -> base);
    "-abd_pow_scaling", Arg.Float set_pow_scaling,
    (let base =
       "<power> Scale the complexity cost of coefficients according to the given power" in
     match !SearchConfig.complexity_scale with
     | `LinThres _ -> base
     | `Pow p -> Printf.sprintf "%s (default %s)" base (format_help_float p));
    "-prefer_bound_to_local", Arg.Set SearchConfig.prefer_bound_to_local,
    " Prefer a bound coming from outer scope, to inequality between \
     two local parameters";
    "-prefer_bound_to_outer", Arg.Set SearchConfig.prefer_bound_to_outer,
    " Prefer a bound coming from outer scope, to inequality between \
     two outer scope parameters";
    "-only_off_by_1", Arg.Set SearchConfig.only_off_by_1,
    " Limit the effect of -prefer_bound_to_local and \
     -prefer_bound_to_outer to inequalities with a constant 1";
    "-same_with_assertions", Arg.Set SearchConfig.same_with_assertions,
    " Do not treat definitions with positive assertions (assert num, \
     assert type) specially";
  ] @ [
    (* The search looks for guesses to penalize only when this is above zero, so
       a negative value would not act as a reward. *)
    nonnegative_int "-concl_abd_penalty" SearchConfig.concl_abd_penalty
    "penalty"
    (Printf.sprintf
       "<penalty> Penalize abductive guess when the supporting argument comes from \
        the partial answer, instead of from the current premise (default %d)"
       !SearchConfig.concl_abd_penalty);
  ] @ List.map with_integer_ref [
    "-more_general_num", Arg.Set SearchConfig.num_more_general,
    " Filter out less general numerical abduction candidate atoms";
    "-no_num_abduction", Arg.Set SearchConfig.no_num_abduction,
    " Turn off numerical abduction; will not ensure correctness";
  ] @ [
    nonnegative_int ~most:max_postcond_rotations "-postcond_rotations"
    SearchConfig.disjelim_rotations
    "coefficient bound"
    (Printf.sprintf
       "<N> In postconditions, check coefficients from 1/N to N (default %d)"
       !SearchConfig.disjelim_rotations);
    nonnegative_int "-postcond_opti_limit" SearchConfig.max_opti_postcond
    "atom limit"
    (Printf.sprintf
       "<count> Limit the number of atoms x = min(a, b), x = max(a, b) \
        in (intermediate and final) postconditions (default %d)"
       !SearchConfig.max_opti_postcond);
    nonnegative_int "-postcond_subopti_limit" SearchConfig.max_subopti_postcond
    "atom limit"
    (Printf.sprintf
       "<count> Limit the number of atoms min(a, b) <= x, x <= max(a, b) \
        in (intermediate and final) postconditions (default %d)"
       !SearchConfig.max_subopti_postcond);
    nonnegative_int "-iterations_timeout" SearchConfig.iterations_timeout
    "round limit"
    (Printf.sprintf
       "<rounds> Initial search budget including retries (default %d). A new low in \
        postcondition atoms during widening restores the budget minus -convergence_step \
        before charging the next round"
       !SearchConfig.iterations_timeout);
  ] @ List.map with_integer_ref [
    "-stronger_pruning", Arg.Set SearchConfig.strong_int_pruning,
    " Allow weaker answers by pruning integer inequalities whose violations \
     cannot exceed a unit margin.";
    "-richer_answers", Arg.Set SearchConfig.richer_answers,
    " Keep some equations in term abduction answers even if redundant.";
    "-prefer_guess", Arg.Set SearchConfig.prefer_guess,
    " Try to guess equality-between-parameters before considering other \
     possibilities. Implied by -richer_answers.";
    "-more_existential", Arg.Set SearchConfig.more_existential,
    " More general invariant at expense of more existential postcondition.";
    "-show_extypes", Arg.Set Terms.show_extypes,
    " Show datatypes encoding existential types, and their identifiers \
     with uses of existential types.";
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
  ] @ [
    nonnegative_int ~most:Smt.max_rlimit "-check_rlimit" Checker.rlimit
    "solver resource limit"
    (Printf.sprintf
       "<limit> Base SMT resource limit per query (default %d). Z3 uses 10× for \
        plain queries, default, and qsat, and 100× for qe. With -check_timeout 0 \
        and the same solver version, verdicts are reproducible across machines."
       !Checker.rlimit);
    nonnegative_int ~most:Smt.max_timeout_ms "-check_timeout" Checker.timeout_ms
    "time limit in milliseconds"
    (Printf.sprintf
       "<ms> Time limit per solver query (each tactic of a quantified z3 portfolio) \
        and shared across diagnosis queries, in milliseconds (default %d, \
        0 uses only the solver's resource limit)"
       !Checker.timeout_ms);
  ] @ List.map with_integer_ref [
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
    "-build_profile", Arg.Unit (fun () -> print_endline BuildProfile.name; exit 0),
    " Print the Dune profile this compiler was built with";
    "-reached", Arg.Unit (fun () -> at_exit (fun () ->
        Printf.eprintf "Strategies reached: %s\n%!"
          (String.concat "," (List.map (fun s -> s.Strategy.name) (Strategy.reached ()))))),
    " On exit, print the proposal strategies this run consulted";
    "-reducer_counts", Arg.Unit (fun () ->
        if !SearchConfig.reducer_stats = None then begin
          let stats = NumLinear.make_lp_reduce_stats () in
          SearchConfig.reducer_stats := Some stats;
          at_exit (fun () ->
              Printf.eprintf
                "Pending-row reducer: regions=%d infeasible_stops=%d work=%d out_of_fuel=%d\n%!"
                stats.regions stats.infeasible_stops stats.pivots stats.budget_exhausted)
        end),
    " On exit, print to stderr how much work the pending-row reducer did in this run";
    "-trace", Arg.Unit Trace.to_stderr,
    " Print each search pass and which numeric abduction attempt answered, to stderr";
    "-trace_answers", Arg.Unit Trace.answers_to_stderr,
    " Print each search pass's proposed predicate answers, to stderr";
    "-no_source_options", Arg.Clear read_source_options,
    " Ignore the options that the source gives in its `#options` item";
  ] in
  let specs = List.map fst cli in
  (* The source is known only after the command line has been parsed. To let the
     command line win, the options that a source may also hold are applied a
     second time, after those of the source. *)
  let given = ref [] in
  let note_given ((name, spec, help), target) =
    let noting act = fun x ->
      act x;
      given := (name, fun () -> act x) :: !given in
    let spec = match spec with
      | _ when not (List.mem name source_options_allowed) -> spec
      | Arg.Unit act -> Arg.Unit (noting act)
      | Arg.Set r -> Arg.Unit (noting (fun () -> r := true))
      | Arg.Clear r -> Arg.Unit (noting (fun () -> r := false))
      | Arg.Int act -> Arg.Int (noting act)
      | Arg.Set_int r -> Arg.Int (noting ((:=) r))
      | Arg.Float act -> Arg.Float (noting act)
      | Arg.Set_float r -> Arg.Float (noting ((:=) r))
      | Arg.String act -> Arg.String (noting act)
      | _ -> invalid_arg ("InvarGenT.cli_options: " ^ name) in
    (name, spec, help), target in
  let cli = List.map note_given cli in
  let interface_mode () =
    if !verify_mode then Verify
    else if !update_mode then Update
    else Infer_default in
  let typed, note_typed = count_typed () in
  (* A pipe can be read only once. *)
  let texts = Hashtbl.create 2 in
  let read ~what path =
    match Hashtbl.find_opt texts path with
    | Some text -> text
    | None ->
      let text = read_text_file ~what path in
      Hashtbl.add texts path text;
      text in
  let run fname =
    if !verify_mode && !update_mode then
      raise (Report_toplevel ("Options -verify and -update cannot be used together", None));
    if !update_mode && not !do_sig then
      raise (Report_toplevel ("Options -update and -no_sig cannot be used together", None));
    let ml_fname = if !ml_fname = "" then None else Some !ml_fname in
    refuse_modes ~auto:!auto ~do_ml:!do_ml ?ml_fname ?ml_texts:!ml_texts (interface_mode ()) fname;
    if !read_source_options then (
      current_file_name := fname;
      apply_source_options specs (source_options (read ~what:None fname));
      (* On the command line [-full_annot] overrides [-not_annotating_fun]
         wherever they stand, so replaying the options is not enough here. *)
      if List.mem_assoc "-not_annotating_fun" !given then full_annot := false;
      List.iter (fun (_, again) -> again ()) (List.rev !given));
    let on_item_event ev =
      note_typed ev;
      Option.iter (fun f -> f ev) on_item_event in
    process_file fname ~do_sig:!do_sig ~do_ml:!do_ml
      ~overwrite_ml:!overwrite_ml ?ml_fname ?ml_texts:!ml_texts ~verif_ml:!verif_ml
      ~full_annot:!full_annot ~holes_json:!holes_json ~interface_mode:(interface_mode ())
      ~auto:!auto ~on_item_event ?on_normalized ?check ~read ~options_applied:true in
  let dead_code_helps fname =
    let exception Got_further in
    let now_typed, note_typed = count_typed () in
    let on_item_event ev =
      note_typed ev;
      if !now_typed > !typed then raise Got_further in
    (* The retry writes no file and prints nothing, also at exit. *)
    let holding r v f =
      let saved = !r in
      r := v;
      Fun.protect ~finally:(fun () -> r := saved) f in
    let infer_again () =
      Terms.reset_state ();
      Infer.reset_state ();
      Infer.uses_pos_assertions := false;
      Defs.clear_solver_flags ();
      GuardBudget.without_guard_search_budget @@ fun () ->
      with_attempt_timeout dead_code_retry_seconds @@ fun () ->
      process_file fname ~full_annot:!full_annot ~interface_mode:(interface_mode ())
        ~on_item_event ?check:(Option.map (fun _ -> ignore) check) ~read
        ~options_applied:true in
    let flags = Defs.save_solver_flags () and checker = save_checker_state () in
    Fun.protect ~finally:(fun () ->
        Defs.restore_solver_flags flags;
        restore_checker_state checker) @@ fun () ->
    holding Defs.nodeadcode false @@ fun () ->
    holding Checker.verbose false @@ fun () ->
    holding Checker.log_file "" @@ fun () ->
    holding Smt.log None @@ fun () ->
    holding Horn.output_file "" @@ fun () ->
    holding Horn.model_file "" @@ fun () ->
    holding Horn.answer_check false @@ fun () ->
    holding SearchConfig.reducer_stats None @@ fun () ->
    match
      with_buffered_stdout (fun () ->
          Trace.capture ~search:false (fun () ->
              Strategy.preserving_reached infer_again))
    with
    | _ | exception (Got_further | Incomplete_program _) -> true
    (* Whatever else ends the retry, it has not shown that the flag helps. *)
    | exception _ -> false in
  cli, {run; dead_code_helps; full_annot = (fun () -> !full_annot)}

let run_cli (cli, {run; dead_code_helps; _}) =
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
    Records.pr_notes Format.std_formatter loc;
    Format.printf "To skip this check, use -no_check.@\n%!";
    exit 2
  | Sys_error msg ->
    Format.printf "%s@\n%!" msg;
    exit 2
  | (Internal_inference_error _ | Changed_program _) as exn ->
    Format.printf "%a@\n%!" pr_exception exn;
    exit 2
  | (Report_toplevel _ | NumDefs.Projection_limit _
    | Contradiction _ | NoAnswer _) as exn ->
    Format.printf "%a@\n%!" pr_exception exn;
    (match exn with
     | Contradiction (sort, _, _, loc) | NoAnswer (sort, _, _, loc) ->
       Records.pr_notes Format.std_formatter (error_span sort loc)
     (* The value of a field is refused if its type has no such field. *)
     | Report_toplevel (_, Some loc) -> Records.pr_notes Format.std_formatter loc
     | _ -> ());
    if !Defs.deadcode_flag && !Defs.nodeadcode && dead_code_helps !fname then Format.printf
        "To allow unreachable branches, try -allow_dead_code.@\n%!";
    if !Defs.term_abd_timeout_flag then Format.printf
        "Perhaps increase the -term_abduction_timeout parameter.@\n%!";
    if !Defs.term_abd_fail_flag then Format.printf
        "Perhaps increase the -term_abduction_fail parameter.@\n%!";
    if !Defs.num_abd_timeout_flag then Format.printf
        "Perhaps increase the -num_abduction_timeout parameter.@\n%!";
    if !Defs.num_abd_candidates_flag then Format.printf
        "Perhaps increase the -num_abduction_candidates parameter.@\n%!";
    (match exn with
     | NoAnswer (Num_sort, msg, _, _)
       when msg = NumLogic.abd_projection_limit_msg
            || msg = NumLogic.case_split_limit_msg
            || msg = NumDefs.guard_projection_limit_msg ->
       Format.printf "Perhaps increase the -num_search_rows parameter.@\n%!"
     | NoAnswer (Num_sort, msg, _, _) when msg = NumDefs.guard_search_limit_msg ->
       Format.printf "Perhaps increase the -guard_abduction_work parameter.@\n%!"
     | _ -> ());
    if !Defs.num_abd_fail_flag then Format.printf
        "Perhaps increase the -num_abduction_fail parameter.@\n%!";
    let unmet = !Defs.unmet_postcond_flag in
    if !Defs.iter_timeout_flag && unmet = [] then Format.printf
        "Perhaps increase the -iterations_timeout parameter or try one \
         of the options: \
         -more_existential, -prefer_guess, -prefer_bound_to_local.@\n%!";
    List.iter (Format.printf "Perhaps some definition does not ensure %s.@\n%!") unmet;
    if !Defs.unfinished_postcond_flag && unmet = [] then Format.printf
        "Perhaps some definition is used with requirements on@ its \
         inferred postcondition not warranted by the definition.@\n%!";
    exit 2

let main () = run_cli (cli_options ())
