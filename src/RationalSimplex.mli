(** Bounded exact rational simplex prototype for LP pending-row reduction
    (#953, #29).

    Test-only module: linked into [Tests.exe] and kept out of the production
    libraries and compiler binary while the backend decision on #29 remains
    open. Uses OCaml arbitrary-precision rationals ({!Num.num}) and pure
    Bland's rule so every bounded query is exact and terminates without
    cycling. Every entry point allocates only per-call state.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

(** Raised when a simplex pivot would exceed the remaining pivot-work
    budget. *)
exception Budget_exhausted

(** Counters collected across a simplex reducer or standalone query.
    [dense_pivot_work] charges [max 1 m] per pivot (every constraint row of
    the current tableau) and is the unit charged against [pivot_budget],
    matching {!NumLinear.Linear.cycle_point}'s dense row-count accounting.
    [pivot_row_ops] records the sparser count of rows actually updated per
    pivot (the pivot row plus each row with a nonzero entering-column entry).
    [max_num_bits] and [max_den_bits] track peak numerator and denominator
    bit lengths across constraints, right-hand sides, and objectives.
    [infeasible_runs] counts the Phase I runs that proved their premises
    infeasible, and [repeated_infeasible_work] the dense work of all but the
    first. Within one reducer the first already decides the solver call,
    whose rows imply every premise. *)
type stats = {
  mutable calls : int;
  mutable lp_queries : int;
  mutable phase1_runs : int;
  mutable phase1_pivots : int;
  mutable infeasible_runs : int;
  mutable repeated_infeasible_work : int;
  mutable phase2_pivots : int;
  mutable pivot_row_ops : int;
  mutable dense_pivot_work : int;
  mutable scale_dropped : int;
  mutable witness_hits : int;
  mutable lp_dropped_new : int;
  mutable lp_dropped_old : int;
  mutable budget_exhausted : int;
  mutable max_active_vars : int;
  mutable max_active_rows : int;
  mutable max_num_bits : int;
  mutable max_den_bits : int;
}

val make_stats : unit -> stats

(** A primal-feasible rational simplex dictionary for a linear polyhedron
    [{ x | A x + c <= 0 }] with unrestricted variables represented as
    [x_j = u_j - x_neg] ([u_j, x_neg >= 0]). *)
type dict

(** Solve Phase I to build a primal-feasible dictionary for the given linear
    half-spaces. Returns [None] when the system is infeasible. Raises
    {!Budget_exhausted} if a pivot would exceed [!budget]. *)
val feasible_dict :
  ?budget:int ref -> ?stats:stats -> NumLinear.Linear.w list -> dict option

(** Extract the current basic feasible point from [dict]. *)
val point_of_dict : dict -> Num.num Defs.VarMap.t

(** Test feasibility of linear half-spaces [a . x + c <= 0] and return a
    satisfying rational point when one exists. *)
val feasible :
  ?budget:int ref -> ?stats:stats -> NumLinear.Linear.w list ->
  Num.num Defs.VarMap.t option

(** Test whether the nonempty polyhedron represented by [dict] entails
    [row] ([a . x + c <= 0]) by maximizing [a . x + c] in Phase II from the
    current basis, exiting as soon as the objective becomes strictly positive
    or an improving unbounded ray appears. Mutates [dict] only through
    primal-feasible basis exchanges. Returns [None] on entailment or
    [Some pt] where [pt] satisfies the polyhedron and [eval_w pt row > 0]. *)
val entails_counterexample_dict :
  ?budget:int ref -> ?stats:stats -> dict -> NumLinear.Linear.w ->
  Num.num Defs.VarMap.t option

(** Test whether [premises] entail [row]. An infeasible [premises] entails
    every row vacuously. *)
val entails :
  ?budget:int ref -> ?stats:stats -> NumLinear.Linear.w list ->
  NumLinear.Linear.w -> bool

(** Evaluate an affine row [a . x + c] at [point] (missing coordinates default
    to zero). *)
val eval_w : Num.num Defs.VarMap.t -> NumLinear.Linear.w -> Num.num

(** Build a pure per-region pending-row reducer for {!NumLogic.solve} matching
    {!NumLinear.make_pending_reducer}'s stratification, premise-eligibility
    rules ([can_expand_w] and [allow_premise_row]), and fallback semantics,
    using bounded exact rational simplex in place of Seidel recursion. *)
val make_pending_reducer :
  mode:NumLinear.lp_reduce_mode ->
  pivot_budget:int ->
  ?min_batch:int ->
  ?allow_premise_row:(NumLogic.w -> bool) ->
  ?stats:stats ->
  unit ->
  NumLogic.proj_reducer
