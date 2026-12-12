(** Native CLI, file processing, and inference driver (#349).

    Lives in [invargent_native], below the temporary dual-search composition
    root [InvarGenT], so callers that only need the default native search can
    parse, infer, check, and export without linking [invargent_old_search].

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

val version : string

(** Annotate [let-in] nodes in fallback mode of .ml generation. *)
val let_in_fallback : bool ref

(** Branch solver invoked after prenexization, normalization, and
    simplification. *)
type branch_solver =
  ?settings:Invargent_search.Settings.t ->
  ?check_only:Defs.loc list ->
  ?arms:Infer.arm_premise list ->
  ?on_unreachable_arm:(Defs.sort -> Defs.loc -> unit) ->
  ?written:(int * Terms.typ * Terms.formula) ->
  ?rigid_params:Defs.VarSet.t ->
  ?rigid_inhabs:Infer.rigid_inhab list ->
  uses_pos_assertions:bool ->
  Defs.quant_ops -> (int * Defs.loc) list -> (int, int) Hashtbl.t ->
  (Terms.formula * Terms.formula) list ->
  Defs.quant_ops * Terms.formula * (int * Terms.answer) list

val solve_checked_with :
  ?solve_branches:branch_solver ->
  ?settings:Invargent_search.Settings.t ->
  ?on_unreachable_arm:(Defs.sort -> Defs.loc -> unit) ->
  Defs.loc list ->
  ?written:(int * Terms.typ * Terms.formula) ->
  ?rigid_params:Defs.VarSet.t ->
  uses_pos_assertions:bool ->
  new_ex_types:(int * Defs.loc) list ->
  preserve:Defs.VarSet.t ->
  Infer.cnstrnt ->
  Infer.solution

val solve_checked :
  ?solve_branches:branch_solver ->
  Defs.loc list ->
  Infer.solver

val default_check_excluded : Defs.loc list -> Infer.solver

val solver : Infer.solver

(** Single composition root for inference: wires {!Cycles} as an outer
    {!Proposer} plugin when {!Cycles.enabled} is set, and checks every
    candidate inside the driver when [check] is true. *)
val infer :
  ?check_excluded:(Defs.loc list -> Infer.solver) ->
  ?solver:Infer.solver ->
  ?enabled:(Strategy.t -> bool) ->
  ?check:bool ->
  ?accept:(Terms.annot_item list -> Proposer.verdict) ->
  ?on_commit:(Terms.annot_item list -> unit) ->
  ?on_holes:(Holes.report list -> unit) ->
  ?on_written_schemes:(Contract.verdict list -> unit) ->
  ?rigid_without_chi:bool ->
  ?extra_layers:(Infer.problem, Infer.answer) Proposer.layer list ->
  Infer.program ->
  (string * Terms.typ_scheme) list * Terms.annot_item list

(** Parses a program, reporting a parse error at the token where the
    parser stopped. *)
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

(** Infers a program that holds holes, with the checker off, and prints a
    report for each hole: as text, or with [json] as one JSON document
    alone on standard output. Writes no file. A hole that typing skipped
    gets an entry that says so. *)
val report_holes :
  ?solve_branches:branch_solver ->
  ?rigid_without_chi:bool ->
  json:bool ->
  source:string ->
  ?on_written_schemes:(Contract.verdict list -> unit) ->
  string ->
  Terms.struct_item list ->
  unit

val process_file :
  ?solve_branches:branch_solver ->
  ?rigid_without_chi:bool ->
  ?do_sig:bool ->
  ?do_ml:bool ->
  ?overwrite_ml:bool ->
  ?ml_fname:string ->
  ?verif_ml:bool ->
  ?full_annot:bool ->
  ?holes_json:bool ->
  ?on_written_schemes:(Contract.verdict list -> unit) ->
  ?check:(Terms.annot_item list -> unit) ->
  string ->
  int option

val set_pow_scaling : float -> unit
val set_lin_thres_scaling : float -> unit

val cli_options :
  ?extra_cli:(Arg.key * Arg.spec * Arg.doc) list ->
  ?solve_branches:(unit -> branch_solver) ->
  ?rigid_without_chi:(unit -> bool) ->
  unit ->
  ((Arg.key * Arg.spec * Arg.doc) * int ref option) list * (string -> int option)

val run_cli :
  ((Arg.key * Arg.spec * Arg.doc) * int ref option) list * (string -> int option) ->
  unit

val main : unit -> unit
