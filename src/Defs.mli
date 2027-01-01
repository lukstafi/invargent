(** Definitions indispensable in every sort for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)
(** If [nodeadcode=true], fail on implication branches with
    contradictory premises, which are not negation branches. "False
    positives" are possible in complex programs using [min] or [max]
    atoms, especially if [force_nodeadcode=true]. False negatives are
    possible only if [force_nodeadcode=false]. Default [true]. *)
val nodeadcode : bool ref
(** If [force_nodeadcode=false], let through some cases indicative of
    dead code when a possible alternative explanation is that the
    contradiction is due to a combination of min, max predicates. The
    min, max predicates are treated as disjunctions, and are expanded
    to DNF in premises. Default [false]. *)
val force_nodeadcode : bool ref
(** If [guess_from_postcond=false], do not perform abductive guessing
    during constraint generalization. Default [true]. *)
val guess_from_postcond : bool ref
val deadcode_flag : bool ref
val term_abd_timeout_flag : bool ref
val term_abd_fail_flag : bool ref
val num_abd_timeout_flag : bool ref
val num_abd_candidates_flag : bool ref
val num_abd_fail_flag : bool ref
val order_abd_timeout_flag : bool ref
val order_abd_fail_flag : bool ref
val iter_timeout_flag : bool ref
val unfinished_postcond_flag : bool ref
val unmet_postcond_flag : string list ref

(** Diagnostic flags set by abduction and invariant search, read by the CLI
    after a failure unwinds. Kept in {!Defs} so [Proposer], [SearchReplays],
    and every sort share one snapshot without module cycles. *)
type solver_flags = {
  deadcode : bool;
  term_timeout : bool;
  term_fail : bool;
  num_timeout : bool;
  num_candidates : bool;
  num_fail : bool;
  order_timeout : bool;
  order_fail : bool;
  iter_timeout : bool;
  unfinished_postcond : bool;
  unmet_postcond : string list;
  (** What the search stopped on when a higher iteration limit cannot help:
      each requirement on an inferred result that no later pass would meet, as
      text. Empty when the limit can be to blame. *)
}
val empty_solver_flags : solver_flags
val save_solver_flags : unit -> solver_flags
val restore_solver_flags : solver_flags -> unit
val clear_solver_flags : unit -> unit
val clear_abduction_flags : unit -> unit
val clear_num_abd_flags : unit -> unit

(** Source location for reporting parsing and inference problems. *)
type span = Lexing.position * Lexing.position
(** What wrote the constraint: a function's type asks it of the caller, while a
    constraint of a constructor or of an existential type can also define an
    index of the result. A constructor has the invariant of its datatype too. *)
type guard_kind =
  | Callee_guard | Constructor_constraint | Record_constraint | Existential_constraint
  | Datatype_invariant
(** One of the clauses that a source clause with an or-pattern stands for. *)
type alternative = {
  clause : span;  (** The source clause. *)
  index : int;  (** From 1, in the order of matching. *)
  chosen : span list;  (** The side taken at each or-pattern. *)
}
(** Which types of an equation the code at its location gives. An expression or
    a pattern gives its own type, and the context asks for the other one. *)
type given = First | Second | Both | Neither
(** Numeric requirements that no answer can meet together. *)
type clash = {
  needed : span list;
  (** The places of those that the contradiction needs, without the calls that
      [call_guards] names. It is empty when they were not worked out. *)
  bound : span list;
  (** The places of equations that give a type a number that one of [needed]
      compares with. That one can come from an equation for another type. *)
}
(** [beg_pos] and [end_pos] retain the full joined span used by the solver. *)
type loc = {
  beg_pos : Lexing.position;
  end_pos : Lexing.position;
  call_guards : (span * span option * guard_kind) list;
  (** The call span, the guard's source span, if known, and its kind. *)
  shown : loc option;
  (** What an error displays instead of this location. The search compares the
      location of an error with those of expressions, so a better account of
      the error goes here, where it cannot move an answer. *)
  stated_by : loc option;
  (** The pattern that brings a fact of its constructor's declaration into an
      arm, or the expression whose package a [let] opens. This location is that
      of the declaration. *)
  generated : bool;
  (** Whether the compiler made this equation, for an index of a constructor's
      result. No note shows it, because the program does not write it. *)
  invariant_of : (string * span) option;
  (** The datatype whose invariant gives a constructor this constraint, and the
      place where the datatype states it. *)
  gives : given;
  (** [First] unless the maker of the equation says otherwise. A constraint that
      a declaration states gives both types. *)
  alternatives : alternative list;
  (** The parser copies a clause for each alternative of its or-patterns. The
      copies share their positions, and this path tells them apart, from the
      outermost copied clause inwards. It is empty outside such clauses. *)
  reasons : (span * string) list;
  (** Notes on other places that the error is about, printed after it. With
      them, the error is shown at this location, and not at its guarded calls. *)
  clash : clash option;
  (** Given where the search proves that no answer exists. *)
}
val make_loc : Lexing.position -> Lexing.position -> loc
val dummy_loc : loc
(** Equality of what the search compares, without [shown], [stated_by],
    [generated], [invariant_of], [gives], [reasons] and [clash]. *)
val same_loc : loc -> loc -> bool
(** The location without its alternatives: where the code is written. *)
val written_loc : loc -> loc
(** The location in the copy of an enclosing clause for this alternative. *)
val in_alternative : alternative -> loc -> loc
(** The alternative that a clause of the function located at [within] stands
    for, if the clause has an or-pattern of its own. A clause inside a copied
    body inherits the path of the function, which says nothing about it. *)
val own_alternative : within:loc -> loc -> alternative option
(** [at_guard_use call guard] records where a guard was instantiated. *)
val at_guard_use : ?kind:guard_kind -> loc -> loc -> loc
val guard_calls : loc -> span list

exception Report_toplevel of string * loc option
exception Internal_inference_error of string * loc * Printexc.raw_backtrace
(** Inference changed the program: the definition, what differs, and where in
    the source. A fault of the tool, so no other attempt may hide it. *)
exception Changed_program of string * string * loc
(** Raised by [-auto_timeout] to cancel a single meta-automatic attempt;
    catch-all probe handlers must propagate it rather than treating it as
    an ordinary search failure. *)
exception Attempt_timeout

val min_pos : Lexing.position -> Lexing.position -> Lexing.position
val max_pos : Lexing.position -> Lexing.position -> Lexing.position

(** The span containing the provided locations, or the optional [loc]
    if given. *)
val loc_union : ?loc:loc -> loc -> loc -> loc
(** The location with smaller span. *)
val loc_tighter : loc -> loc -> loc
(** The locations have nonempty intersection. *)
val interloc : loc -> loc -> bool

type sort = Int_sort | Num_sort | Type_sort | Order_sort | Lattice_sort
val sort_str : sort -> string
val is_numeric_sort : sort -> bool
val subsort : sort -> sort -> bool
val all_sorts : sort list

(** The parser's alphabet for the sort, in the order used to pick fresh names. *)
val var_letters : sort -> string

(** Type variables remember the sort selected by their first letter. *)
type var_name =
| VNam of sort * string
| VId of sort * int

val delta : var_name
val delta' : var_name

val var_sort : var_name -> sort
val var_str : var_name -> string

module VarSet : (Set.S with type elt = var_name)
val vars_of_list : var_name list -> VarSet.t
val add_vars : var_name list -> VarSet.t -> VarSet.t
val no_vs : VarSet.t
val vars_of_map : ('a -> VarSet.t) -> 'a list -> VarSet.t
val var_subset : VarSet.t -> VarSet.t -> bool

module VarMap : (Map.S with type key = var_name)
val varmap_of_assoc : (var_name * 'a) list -> 'a VarMap.t
val varmap_to_assoc : 'a VarMap.t -> (var_name * 'a) list
val add_to_varmap : (var_name * 'a) list -> 'a VarMap.t -> 'a VarMap.t
val add_map_to_varmap :
  ((var_name * 'a) -> (var_name * 'a)) ->
  (var_name * 'a) list -> 'a VarMap.t -> 'a VarMap.t
val empty_vmap : 'a VarMap.t
val concat_varmap : (var_name -> 'a -> 'b list) -> 'a VarMap.t -> 'b list
val varmap_merge : 'a VarMap.t -> 'a VarMap.t -> 'a VarMap.t
val varmap_concat : 'a VarMap.t list -> 'a VarMap.t
val varmap_domain : 'a VarMap.t -> VarSet.t
val varmap_codom : 'a VarMap.t -> 'a list

(** {2 Quantification} *)

type var_scope =
| Left_of | Same_params | Same_quant | Right_of

val var_scope_str : var_scope -> string

type quant_ops = {
  cmp_v : var_name -> var_name -> var_scope;
  uni_v : var_name -> bool;
  same_as : var_name -> var_name -> unit;
  checkpoint : unit -> unit -> unit;
  (** [checkpoint ()] is the function that undoes the later calls of
      [same_as]. It can be called more than once. *)
  upward_of : var_name -> var_name -> bool;
  b_renaming : var_name -> var_name VarMap.t;
  (** The copies of a predicate solution's variables made for the
      predicate's instance at a variable: empty unless the solver made
      some. *)
}
val empty_q : quant_ops

val crosses_xparams :
  cmp_v : (var_name -> var_name -> var_scope) ->
  bvs:VarSet.t -> VarSet.t -> bool


(** {2 Printing} *)
val current_file_name : string ref

val pr_loc_span : Format.formatter -> loc -> unit
val pr_loc_long : Format.formatter -> loc -> unit
(** The span that {!pr_error_loc} prints for an error of this sort. It covers
    the calls whose guards the error is about, and not the declarations of
    those guards. An error about types that has several calls keeps its span. *)
val error_span : sort -> loc -> loc
val pr_error_loc : sort -> Format.formatter -> loc -> unit
(** A note for each call whose guard the error is about, unless
    {!pr_error_loc} has printed just that call, and for each such guard. Of
    nested calls with the same guard only the outermost has a note. *)
val pr_guard_notes : sort -> Format.formatter -> loc -> unit
val pr_loc : Format.formatter -> loc -> unit
(** The places of the alternatives, each printed by the argument. *)
val pr_alternatives :
  (Format.formatter -> loc -> unit) -> Format.formatter -> loc -> unit
(** The results for the copies of one written place, each result once: those with
    equal keys are merged into the first. The locations are the copies that it
    is for, or none if it is for every copy or its place was not copied. *)
val merge_copies : loc:('a -> loc) -> key:('a -> 'b) -> 'a list -> ('a * loc list) list
(** A line that names the alternatives, or nothing outside or-patterns. *)
val pr_alternative_note : Format.formatter -> loc -> unit
val pr_tyvar : Format.formatter -> var_name -> unit
val pr_vars : Format.formatter -> VarSet.t -> unit
