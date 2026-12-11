(** Checking that inference honors written type schemes as rigid contracts (#468).

    A written type scheme without [_] in its precondition is a contract:
    inference must neither add atoms to its precondition nor equate or
    instantiate its variables. This module compares each written scheme of
    a selected candidate against the published scheme it produced, using the
    in-tree sort solvers and carrying binder images from candidate finishing
    so guard-only binders are distinguished from newly introduced variables. *)

(** Result of comparing one written scheme against its published scheme. *)
type outcome =
  | Satisfied
  | Strengthened of Terms.formula
    (** Atoms in the written variables that the written precondition does not
        entail. Never contains private inference variables. *)
  | Undetermined of string
    (** A solver, projection, or witness limit prevented deciding entailment. *)

type verdict = {
  name : string;
  loc : Defs.loc;
  local : bool;
  written : Terms.typ_scheme;
  published : Terms.typ_scheme;
  flexible : bool;
  outcome : outcome;
}

(** Per-local-definition data carried from candidate finishing:
    - [ls_binder_images]: solved images of the local scheme's written binders
      in its published scheme's variable names, keyed by binder position in the
      source scheme so nested shadowing cannot drop an image;
    - [ls_branch_facts]: resolved pattern, guard, and [let] facts (including
      GADT type refinements) in force where the local [let rec] is defined
      (in the enclosing published variables). *)
type local_solved = {
  ls_binder_images : (int * Terms.typ) list;
  ls_branch_facts : Terms.formula;
}

(** Candidate-finishing data passed to {!check_item}:
    - [published_scheme]: overrides [ILetVal]'s post-packing scheme when
      pattern packing replaced it;
    - [binder_images]: solved images of the top-level written binders in the
      published scheme's variable names;
    - [locals]: per-local {!local_solved} keyed by [(loc, name)]. *)
type item_solved = {
  published_scheme : Terms.typ_scheme option;
  binder_images : (Defs.var_name * Terms.typ) list;
  locals : ((Defs.loc * string) * local_solved) list;
}

val empty_item_solved : item_solved

(** Result of checking which atoms of a goal are unimplied by a premise. *)
type entailment =
  | Unsat_premise
  | Unimplied of Terms.formula
  | Limit of string

(** Check which index-sort atoms of [goal] are not entailed by [premise].
    Checks syntactic equality before invoking [NumS], [OrderS], and [LatticeS]. *)
val unimplied_checked :
  ?max_rows:int -> ?round_int:bool ->
  Terms.formula -> Terms.formula -> entailment

(** Compare [written] against [published] under enclosing facts [ambient].
    Returns [(outcome, sigma, goal)] where [sigma] maps original binders of
    [published] to terms in [written]'s variables and [goal] holds the
    public translated constraints for extending [ambient] into inner scopes. *)
val lacks :
  ?binder_images:(Defs.var_name * Terms.typ) list ->
  ambient:Terms.formula ->
  written:Terms.typ_scheme ->
  published:Terms.typ_scheme ->
  unit ->
  outcome * Terms.subst * Terms.formula

(** Check every written scheme of [source] (top-level and local, including
    [LetRecVal] tests in an empty outer scope) against [items]. Verdicts are
    returned innermost first. *)
val check_item :
  ?solved:item_solved ->
  Terms.struct_item -> Terms.annot_item list -> verdict list

(** Render a failing refusal message for non-satisfied rigid verdicts
    (innermost first). *)
val format_refusal : verdict list -> string

(** Raise [Defs.Report_toplevel] at the innermost rigid verdict whose outcome
    is [Strengthened] or [Undetermined]. *)
val refuse : verdict list -> unit
