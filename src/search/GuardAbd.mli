(** Pure, explicitly budgeted guard-hole abduction and scoped branch
    verification for [if ?], [eif ?], and [when ?] (#432).

    Lives in [invargent_search] and takes an explicit {!NumEnv.t} budget,
    never touching global solver flags or [Trace].

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** Certified sorted-feasibility verdict for a numeric conjunction. *)
type feasibility =
  | Feas_sat
  | Feas_unsat
  | Feas_unknown of string

(** Three-valued verdict for checking a branch under a scoped prefix. *)
type check_verdict =
  | Checks
  | Fails of string option
  | Undecided of string
  | No_shared_index
  (** An integer existential needs one index for clauses with different
      premises, and the search found none. There may be one. *)

(** The reason that reports give for {!No_shared_index}. *)
val no_shared_index : string

(** Outcome of abducing a conjunction of integer comparisons for a guard hole. *)
type abduce_result =
  | Abduced of NumDefs.atom list
  | No_guard_needed
  | Failed of string
  | Undecided_abd of string

(** Step IDs identify enclosing scopes. The formulas are in premise order,
    which can differ from nesting order for deferred let openings. *)
type guard_premise = (int * Terms.formula) list

(** Scoped obligation for one branch ([then], [else], or [when] body) in the
    raw inference namespace. *)
type scoped_problem = {
  q : Defs.quant_ops;
  prefix : NumQuery.quant_block list;
  branches : (guard_premise * Terms.formula) list;
  arms : (guard_premise * Terms.formula * Defs.loc) list list;
  (** One list for the copies of each arm, which is dead only if all of them are. *)
  nodeadcode : bool;
  has_unresolved_local_pred : bool;
  notex_violation : string option;
}

module Make (L : sig val sorts : Sort.packed list end) : sig
  (** Certify whether [atoms] admits a sorted valuation under [max_rows].
      Returns {!Feas_sat} only when {!NumQuery.constant_witness} constructs a
      concrete sorted witness, never treating a budget-exhausted [true] from
      {!NumLogic.satisfiable_sorted} as proof of feasibility. *)
  val check_feasible : max_rows:int -> NumDefs.formula -> feasibility

  (** Check whether [prob] holds with [extra_guard] conjoined to every branch
      premise, checking clauses that share an outer witness jointly via
      {!NumQuery.quantified_clauses_valid} and requiring sort-correct integer
      witnesses in scope before returning {!Checks}. Live clauses that bind
      the same existential to a type must agree on one type whose variables
      are in scope at that existential. An integer existential that clauses
      with different premises constrain needs one answer that serves them
      all, as inference does (#1154). The search for it is incomplete, so a
      miss gives {!No_shared_index}. *)
  val check_branches :
    env:NumEnv.t ->
    extra_guard:NumDefs.formula ->
    scoped_problem ->
    check_verdict

  (** Check whether [else_prob] holds under the negation of [comparisons].
      All negated conjuncts are combined under [else_prob.prefix] so existential
      witnesses shared across complements are checked jointly; under
      [nodeadcode], each source arm must be reachable in at least one
      complement. *)
  val check_else_negation :
    env:NumEnv.t ->
    comparisons:NumDefs.formula ->
    scoped_problem ->
    check_verdict

  (** Abduce a minimal satisfiable conjunction of linear integer [Leq]
      comparisons over [guard_vars] under which [then_prob] checks, using
      {!NumQuery.project_single_cell} where preconditions hold and
      violation projection plus {!NumNeg.sparse_separating_guard} otherwise.
      When [else_prob] is given, ties among equal-length valid candidates
      prefer one whose negation passes [else_prob]. *)
  val abduce :
    env:NumEnv.t ->
    guard_vars:Defs.VarSet.t ->
    entry_prem:Terms.formula ->
    ?else_prob:scoped_problem ->
    scoped_problem ->
    abduce_result
end
