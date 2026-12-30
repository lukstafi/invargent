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
  | Strengthened of Defs.var_name list * Terms.formula
    (** [(witnesses, atoms)] where [atoms] are the missing requirements (in the
        written variables plus any [witnesses] freshly exposed by type
        specialization, e.g. [∃y. a = Num y ∧ 0 ≤ y]). *)
  | Undetermined of string
    (** A solver, projection, or witness limit prevented deciding entailment. *)

(** Where a verdict's [written] scheme comes from: a source annotation or a
    [.gadti] interface file (#989). An interface refusal is [annotated] when a
    rigid source annotation fixes the published scheme. Otherwise the search
    chose that scheme, also under an annotation with [_] (#1057). *)
type refusal_origin =
  | Source
  | Interface of { file : string; annotated : bool }

type verdict = {
  name : string;
  loc : Defs.loc;
  local : bool;
  written : Terms.typ_scheme;
  published : Terms.typ_scheme;
  flexible : bool;
  origin : refusal_origin;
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

(** Shared linear numeric normalization helpers (used by both [Contract] and [Infer]). *)
val linear_of_term : NumDefs.term -> ((Defs.var_name * Num.num) list * Num.num) option

(** Raises [NumDefs.Coefficient_overflow] for a coefficient that no source term
    can spell. *)
val term_of_linear : (Defs.var_name * Num.num) list * Num.num -> NumDefs.term
val norm_num_term : NumDefs.term -> NumDefs.term
val norm_num_typ : Terms.typ -> Terms.typ

(** Repeatedly eliminate private numeric variables with unit-coefficient linear
    equalities from [atoms]. Returns [(remaining_private, rewritten_atoms)]. *)
val elim_linear_private :
  private_set:Defs.VarSet.t -> Terms.formula -> Defs.VarSet.t * Terms.formula

(** Format a [Strengthened (witnesses, atoms)] payload with an explicit [∃]
    binder when [witnesses] is non-empty. *)
val format_strengthened : Defs.var_name list -> Terms.formula -> string

(** Check which index-sort atoms of [goal] are not entailed by [premise].
    Checks syntactic equality before invoking [NumLogic], [OrderLogic], and [LatticeLogic]. *)
val unimplied_checked :
  ?max_rows:int -> ?round_int:bool ->
  Terms.formula -> Terms.formula -> entailment

(** Whether the variables [chosen] and [inner] have integer (or rational, order
    or lattice) values that meet every clause, a premise with its atom, for all
    values of the other variables that meet [facts]. The value of a [chosen]
    variable cannot depend on the variables [later]. [false] also covers every
    case that the elimination does not decide. [entails premise goal] shows a
    clause, by default with {!unimplied_checked} over integers. A test gives one
    that fails, because no formula makes a lookup fail. *)
val has_witnesses :
  ?entails:(Terms.formula -> Terms.formula -> entailment) ->
  facts:Terms.formula -> chosen:Defs.VarSet.t -> inner:Defs.VarSet.t ->
  later:Defs.VarSet.t -> (Terms.formula * Terms.atom) list -> bool

(** What the other variables have to meet for [inner] to have values that meet
    the atoms: [Some phi] is equivalent to the atoms with [inner] quantified
    existentially, and [Some []] says that such values always exist. [None]
    covers every case that the elimination does not decide. *)
val project : inner:Defs.VarSet.t -> Terms.formula -> Terms.formula option

(** Whether integer values for [inner] that meet the atoms exist wherever
    rational ones do, at integer values of the other variables. [false] also
    covers every form of atom that this test does not know. *)
val integral_bounds : inner:Defs.VarSet.t -> Terms.formula -> bool

(** Suggest an equivalent guard for one instantiated linear numeric package.
    The checker proves both implications before export. *)
val simplify_package : premise:Terms.formula -> Terms.typ_scheme -> Terms.typ_scheme option

(** Whether an existential package occurs anywhere in the scheme. *)
val scheme_has_extype : Terms.typ_scheme -> bool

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

(** Compare an interface scheme [written] against a committed [published]
    scheme, unfolding distinct [Extype] packages via bidirectional package
    equivalence (#989). [written_packages] supplies package definitions for
    unactivated interface entries without mutating [Terms.sigma]. *)
val check_interface_scheme :
  ?views:(Terms.typ * Terms.typ_scheme) list ->
  ?written_packages:
    (Terms.cns_name *
     (Defs.var_name list * Terms.formula * Terms.typ list * Terms.cns_name * Terms.typ list)) list ->
  written:Terms.typ_scheme ->
  published:Terms.typ_scheme ->
  unit ->
  outcome

type equivalence =
  | Equivalent
  | Distinct
  | Undecided_equivalence of string  (** the reason *)

(** Compare the closed schemes of two declarations of the same item. They are
    equivalent if they differ only in the names of variables, the order of
    constraints and the like, or if each covers the other. Coverage does not
    count where a constraint, of the scheme or of a package in it, has no
    solution: such a constraint covers every type. *)
val same_declaration : Terms.typ_scheme -> Terms.typ_scheme -> equivalence

(** True when every instance admitted by [written] is already an instance of
    [published] (i.e. {!lacks} returns [Satisfied]). Used by [value_patterns]
    to skip retries that cannot broaden the published guard; fails closed
    ([false]) on any [Strengthened] or [Undetermined] outcome. *)
val covers_written_domain : Terms.typ_scheme -> Terms.typ_scheme -> bool

(** Check every written scheme of [source] (top-level and local, including
    [LetRecVal] tests in an empty outer scope) against [items]. Verdicts are
    returned innermost first, with the origin [Source]. *)
val check_item :
  ?solved:item_solved ->
  Terms.struct_item -> Terms.annot_item list -> verdict list

(** Render a failing refusal message for non-satisfied rigid verdicts
    (innermost first). Each verdict is worded for its own origin and followed
    by the advice for that origin; neighbours with the same advice print it
    once, after the last of them (#1112). [extra_packages] gives package
    definitions for printing unactivated interface existentials. *)
val format_refusal :
  ?extra_packages:
    (Terms.cns_name *
     (Defs.var_name list * Terms.formula * Terms.typ list * Terms.cns_name * Terms.typ list)) list ->
  verdict list -> string

(** Raise [Defs.Report_toplevel] at the innermost rigid verdict whose outcome
    is [Strengthened] or [Undetermined], with the message of
    {!format_refusal}. *)
val refuse :
  ?extra_packages:
    (Terms.cns_name *
     (Defs.var_name list * Terms.formula * Terms.typ list * Terms.cns_name * Terms.typ list)) list ->
  verdict list -> unit
