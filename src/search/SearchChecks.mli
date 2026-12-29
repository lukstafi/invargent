(** Native post-convergence and recursive-guard numeric checks (#349).

    Lives inside [invargent_search] and operates directly on {!Quantifier.t},
    {!Problem.raw_branch}, [Problem.Pred.Map.t], {!Sorts.Make}, {!NumLogic},
    and {!NumQuery} with no top-level mutable state.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** Error message raised when a hidden-extremum check exceeds its atom or
    row budget. *)
val hidden_extremum_budget_msg : string

(** Default row budget for hidden-extremum verification when the caller does
    not override it through {!Settings.t.hidden_extremum_rows}. *)
val default_hidden_extremum_rows : int

(** Whether [exn] under [flags] is an explicit iteration or numeric solver
    budget stop rather than a semantic failure. *)
val is_solver_limit : Defs.solver_flags -> exn -> bool

(** Predicate whitelisting linear numeric atoms written with non-integral
    coefficients in [brs] so R6's normalized integrality check keeps them
    eligible during abduction. *)
val allow_fractional : Problem.raw_branch list -> NumDefs.atom -> bool

(** Precondition guard proposed when a hidden-extremum group fails on a
    single owning predicate. *)
type export = {
  owner : Defs.var_name;
  guard : NumDefs.formula;
  instantiated : NumDefs.formula;
  refusal : exn;
}

(** Reject a recursive predicate whose unconditionally reached self-calls
    leave the recession cone of its unconditional linear guards. Only
    equations forced by the original branches are used. *)
val check_recursive_guards :
  Quantifier.t ->
  (int, unit) Hashtbl.t ->
  Problem.raw_branch list ->
  Problem.Pred.t list ->
  unit

(** Verify that a rigid written precondition is inhabited across all sorts,
    distinguishing a definite contradiction from an unwitnessed nonlinear or
    budget-limited numeric guard. *)
val check_rigid_inhabited :
  max_rows:int ->
  Defs.loc ->
  Terms.formula ->
  Terms.sep_formula

(** Verify per-branch existential witness obligations (order, lattice, and
    integer divisibility) over each live branch's originating premise when
    rigid written parameters are in scope. [integer_witnesses] is
    {!Settings.t.integer_witnesses}, asked where the check does not know the
    shape of an integer constraint. *)
val check_rigid_branches :
  Quantifier.t ->
  max_rows:int ->
  integer_witnesses:
    (facts:NumDefs.formula -> inner:Defs.VarSet.t ->
     (NumDefs.formula * NumDefs.atom) list -> bool) ->
  brs:Problem.raw_branch list ->
  rol:Terms.answer Problem.Pred.Map.t ->
  sol:Terms.answer Problem.Pred.Map.t ->
  Terms.formula ->
  unit

(** The rational indices of the invariants and postconditions to read as
    integers so that every integer that a branch needs is one. Written
    parameters keep their sort. Empty when no branch needs an integer where the
    answer allows a fraction, and when no choice of indices meets all needs.
    Only linear equations count: a need that the test cannot decide leaves the
    answer as it is. Raises the exceptions of the numeric solver at a limit. *)
val integer_indices :
  Quantifier.t ->
  max_rows:int ->
  rigid_params:Defs.VarSet.t ->
  brs:Problem.raw_branch list ->
  rol:Terms.answer Problem.Pred.Map.t ->
  sol:Terms.answer Problem.Pred.Map.t ->
  Terms.formula ->
  Defs.VarSet.t

module Make (L : sig val sorts : Sort.packed list end) : sig
  (** Verify that every residual hidden-extremum group admits witnesses at
      every admitted key tuple. [row_budget] caps written-precondition
      satisfiability and multi-clause / alternating-quantifier
      {!NumQuery.quantified_clauses_valid} calls (leaving the single-clause
      non-alternating {!NumQuery.common_result_possible} fast path unbounded
      for parity). Evaluates [allow_export ()] lazily only when a failed group
      has a single owning predicate and [can_export] holds. Returns [Ok None]
      when the residual is unchanged, [Ok (Some num_formula)] when layer 2 or
      3 replaces the numeric residual, or [Error proposal] when an export guard
      is proposed for driver replay. *)
  val check_hidden_extrema :
    Quantifier.t ->
    ?row_budget:int ->
    ?allow_export:(unit -> bool) ->
    can_export:bool ->
    ?rigid_params:Defs.VarSet.t ->
    ?rigid_precond:Terms.formula ->
    written:Problem.written_contract option ->
    brs:Problem.raw_branch list ->
    rol:Terms.answer Problem.Pred.Map.t ->
    sol:Terms.answer Problem.Pred.Map.t ->
    Terms.formula ->
    (Terms.formula option, export) result

  (** Direct clause-level entry point for testing {!check_hidden_extrema}
      against hand-constructed predicate owners and branch lists. Raises
      [Invalid_argument] if any branch still contains an uninstantiated
      predicate variable. *)
  val check_hidden_extrema_clauses :
    ?row_budget:int ->
    Defs.quant_ops ->
    owners:(int * Defs.var_name * Defs.var_name list) list ->
    brs:(Terms.formula * Terms.formula) list ->
    Terms.answer Problem.Pred.Map.t ->
    Terms.formula ->
    NumDefs.formula option
end
