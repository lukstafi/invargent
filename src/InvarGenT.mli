(** CLI, file processing, and inference driver for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

val version : string

(** Annotate [let-in] nodes in fallback mode of .ml generation. *)
val let_in_fallback : bool ref

(** Per-attempt OCaml CPU time limit in seconds under [-auto] (0 disables). *)
val auto_timeout : int ref

(** The eight user-level search parameters varied by [-auto]. *)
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

(** Runs the function and raises [Defs.Attempt_timeout] once it has taken
    that many seconds of OCaml CPU time (0 disables the limit). Inside a
    [Fun.protect] finalizer the exception arrives wrapped in
    [Fun.Finally_raised]. *)
val with_attempt_timeout : int -> (unit -> 'a) -> 'a

val snapshot_auto_config : unit -> auto_config
val auto_schedule :
  has_pos_assertions:bool ->
  ?richer_answers:bool ->
  ?reward_constrn:int ->
  auto_config ->
  (auto_config * string list) list
(** Whether [-auto] goes on to other settings after this exception. *)
val is_auto_retryable : timeout_active:bool -> exn -> bool

val program_has_pos_assertions : Terms.struct_item list -> bool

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

val solve_checked_with :
  ?settings:Invargent_search.Settings.t ->
  ?on_unreachable_arm:(Defs.sort -> Defs.loc -> unit) ->
  ?on_normalized:(normalized_constraint -> unit) ->
  Defs.loc list ->
  ?written:(int * Terms.typ * Terms.formula) ->
  ?rigid_params:Defs.VarSet.t ->
  uses_pos_assertions:bool ->
  new_ex_types:(int * Defs.loc) list ->
  preserve:Defs.VarSet.t ->
  Infer.cnstrnt ->
  Infer.solution

val solve_checked :
  Defs.loc list ->
  Infer.solver

val default_check_excluded : Defs.loc list -> Infer.solver

val solver : Infer.solver

(** Single composition root for inference: wires {!Cycles} as an outer
    {!Proposer} plugin when {!Cycles.enabled} is set, derives an omitted
    [solver] from [check_excluded []], and checks every candidate inside
    the driver when [check] is true. With [on_holes], [on_hole_commit]
    receives the source location of each committed definition with holes,
    including private diagnostic commits. [drop_written] is that of
    {!Infer.infer_prog}.

    The program is the parsed one. It is normalized here. Its declarations are
    compared with those that the checker gets, before inference starts, and the
    whole program with the result: see {!SameProgram}. The result for a program with a hole is not
    compared: such a program is typed only for its reports, and inference puts
    one hole in the place of an [if ?] with its branches.
    @raise Defs.Changed_program if inference changed the program. *)
val infer :
  ?check_excluded:(Defs.loc list -> Infer.solver) ->
  ?solver:Infer.solver ->
  ?enabled:(Strategy.t -> bool) ->
  ?check:bool ->
  ?accept:(Terms.annot_item list -> Proposer.verdict) ->
  ?on_commit:(Terms.annot_item list -> unit) ->
  ?on_holes:(Holes.report list -> unit) ->
  ?on_hole_commit:(Defs.loc -> unit) ->
  ?on_item_event:(Infer.item_event -> unit) ->
  ?drop_written:(Terms.struct_item -> exn -> bool) ->
  ?on_normalized:(normalized_constraint -> unit) ->
  ?on_written_schemes:(Contract.verdict list -> unit) ->
  ?extra_layers:(Infer.problem, Infer.answer) Proposer.layer list ->
  Terms.struct_item list ->
  (string * Terms.typ_scheme) list * Terms.annot_item list

(** The same for a normalized program, whose result nothing compares with the
    source. It is for items that no parser made, and for a test that needs the
    normalized program. *)
val infer_without_comparison :
  ?check_excluded:(Defs.loc list -> Infer.solver) ->
  ?solver:Infer.solver ->
  ?enabled:(Strategy.t -> bool) ->
  ?check:bool ->
  ?accept:(Terms.annot_item list -> Proposer.verdict) ->
  ?on_commit:(Terms.annot_item list -> unit) ->
  ?on_holes:(Holes.report list -> unit) ->
  ?on_hole_commit:(Defs.loc -> unit) ->
  ?on_item_event:(Infer.item_event -> unit) ->
  ?drop_written:(Terms.struct_item -> exn -> bool) ->
  ?on_normalized:(normalized_constraint -> unit) ->
  ?on_written_schemes:(Contract.verdict list -> unit) ->
  ?extra_layers:(Infer.problem, Infer.answer) Proposer.layer list ->
  Infer.program ->
  (string * Terms.typ_scheme) list * Terms.annot_item list

(** Parses a program, reporting a parse error at the token where the
    parser stopped. Raises [Invalid_argument] on a buffer that does not track
    positions: later stages tell parts of the source by their locations. *)
val parse : Lexing.lexbuf -> Terms.struct_item list

(** Parses a default printed [.gadti] signature (without [-show_extypes]),
    reporting a parse error at the token where the parser stopped. Call
    {!Terms.reset_state} before parsing an independent signature, as for
    {!parse}. *)
val parse_signature : Lexing.lexbuf -> Terms.struct_item list

(** Runs the independent checker of {!Checker} on the annotated program,
    unless [-no_check] turned it off. Raises {!Checker.Rejected} on a
    failing obligation. *)
val check_annotated : Terms.annot_item list -> unit

(** A program with holes was reported and nothing was written (#432). The
    argument counts the holes. *)
exception Incomplete_program of int

(** As {!Incomplete_program}, when inference of a later definition failed
    and its error went to standard error after a JSON report. *)
exception Incomplete_program_failed of int

(** How an existing [.gadti] file beside the source is used (#989). *)
type interface_mode =
  | Infer_default
  | Verify
  | Update

(** The declarations of a program as its interface has them, for
    {!Interface.disagreements}. Inference converts them by the same function
    before it types any definition. So a constructor that makes this one fail
    makes inference refuse the program. *)
val written_declarations : Terms.struct_item list -> Terms.annot_item list

(** Infers a program that holds holes, with the checker off, and prints a
    report for each hole: as text, or with [json] as one JSON document
    alone on standard output. Writes no file. A hole that typing skipped
    in a committed definition is unreached. Holes of unfinished definitions,
    including those skipped because a binding was unavailable, are unsolved.
    A refusal raised by [on_commit] or [on_written_schemes] is raised after
    the reports, so it does not cut later holes short. *)
val report_holes :
  json:bool ->
  source:string ->
  ?on_commit:(Terms.annot_item list -> unit) ->
  ?on_written_schemes:(Contract.verdict list -> unit) ->
  ?on_item_event:(Infer.item_event -> unit) ->
  string ->
  Terms.struct_item list ->
  unit

(** Infers, checks and exports the program in the named file.

    With [auto], a failed inference is retried over {!auto_schedule}, and
    [on_auto_result] receives the attempts and the winning settings. Each
    attempt's [-check_log] transcript goes to a private file that is
    unlinked as soon as it is created, so no exit leaves one behind. The
    winner's transcript is copied to [!Checker.log_file] after the Horn
    sessions. A relative log path resolves at that point, against the
    working directory then, so an [on_auto_result] callback that changes
    directory moves where the log lands. [auto] refuses an [interface_mode]
    other than [Infer_default].

    [ml_texts] is a file that gets every text that the export can have, in
    the order in which they are tried. It is a JSON list of objects with the
    [name] of a text and the [text], or the reason why it is [refused]. Bytes
    of a text that are not UTF-8 stay as they are. The file is written without
    [do_ml] too, and with an export that is left alone. It can be an absent
    path, a regular file, which is replaced, or a stream, also through a
    symbolic link. Any other link, and any other kind that
    {!Aux.write_file_atomically} refuses without [allow_in_place_regular], is
    an error. So is the source, its interface or its export, under any name.
    The files that other options name are not compared with it.

    [read] gives the text of the source and of the interface file.
    [extra_layers] are those of {!infer}.

    The options of a source's [#options] item are applied by
    {!cli_run.run}, which then passes [options_applied]. Without it, a source
    with options is refused. *)
val process_file :
  ?do_sig:bool ->
  ?do_ml:bool ->
  ?overwrite_ml:bool ->
  ?ml_fname:string ->
  ?ml_texts:string ->
  ?verif_ml:bool ->
  ?full_annot:bool ->
  ?holes_json:bool ->
  ?interface_mode:interface_mode ->
  ?auto:bool ->
  ?auto_timeout:int ->
  ?on_auto_result:(auto_outcome -> unit) ->
  ?on_item_event:(Infer.item_event -> unit) ->
  ?on_normalized:(normalized_constraint -> unit) ->
  ?on_written_schemes:(Contract.verdict list -> unit) ->
  ?check:(Terms.annot_item list -> unit) ->
  ?extra_layers:(Infer.problem, Infer.answer) Proposer.layer list ->
  ?read:(what:string option -> string -> string) ->
  ?options_applied:bool ->
  string ->
  int option

val set_pow_scaling : float -> unit
val set_lin_thres_scaling : float -> unit

type cli_run = {
  run : string -> int option;
  (** Processes the named file as its [#options] item says, and then as the
      parsed options say. The options of the file stay set afterwards. *)
  dead_code_helps : string -> bool;
  (** Whether inference under [-allow_dead_code] types more definitions of the
      file than the [run] that has just refused it, or all of them. The retry
      keeps the other options, except that it does not repeat the attempts of
      [-auto]. It writes no file. It stops after ten seconds of this process's
      processor time, and the answer is then [false]. The time that the checker
      spends in an external solver is not counted. *)
  full_annot : unit -> bool;
  (** Whether [-full_annot] is in force. A [check] that {!run} calls sees the
      options of the source too. *)
}

(** The options that a source may hold in its [#options] item. *)
val source_options_allowed : string list

(** The options that only the command line may hold, by the reason that a
    refusal gives. *)
val command_line_only : (string * string list) list

val cli_options :
  ?on_item_event:(Infer.item_event -> unit) ->
  ?on_normalized:(normalized_constraint -> unit) ->
  ?check:(Terms.annot_item list -> unit) ->
  unit ->
  ((Arg.key * Arg.spec * Arg.doc) * int ref option) list * cli_run

val run_cli :
  ((Arg.key * Arg.spec * Arg.doc) * int ref option) list * cli_run ->
  unit

val main : unit -> unit
