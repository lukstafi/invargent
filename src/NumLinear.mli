(** Stateless linear polytope and opening helpers over {!NumLogic} (#349).

    Shared by [Cycles], [Infer], and [Contract] inside
    [invargent_shared]. Every entry point takes its budget explicitly and
    allocates no top-level mutable state.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

(** A definition of a hidden index: a linear term, or the absolute value
    of one. *)
type opening_def = Opening_eq of NumDefs.term | Opening_abs of NumDefs.term

(** The tight opening of the [hidden] indices of a formula under [premise],
    in dependency order, when it satisfies every row on the whole premise.
    Validation settles signs entailed by the premise and caps the number of
    feasible sign cells explored. When [lp_count] is given, each rational LP
    solved increments it. *)
val instance_opening :
  ?lp_count:int ref -> premise:NumDefs.formula -> hidden:Defs.VarSet.t ->
  NumDefs.formula -> Defs.loc -> (Defs.var_name * opening_def) list option

(** Check a numeric value alias after identifying the requested public tuple.
    A premise that does not entail a row without hidden indices is refused
    before the hidden indices are projected. [pivot] is charged as in
    {!Linear.cycle_point}, for the feasibility of the premise, for the rows it
    must entail and for the projection. *)
val cycle_alias :
  ?pivot:(int -> unit) -> budget:int -> premise:NumDefs.formula -> hidden:Defs.VarSet.t ->
  NumDefs.formula -> Defs.loc -> bool

(** Linear-form and polytope helpers exported for [Cycles]. *)
module Linear : sig
  type w = (Defs.var_name * Num.num) list * Num.num * Defs.loc
  type w_subst = w Defs.VarMap.t
  type w_atom =
    | Eq_w of w | Leq_w of w | Opti_w of (w * w) | Subopti_w of (w * w)
  module CombMap : Map.S with type key = (Defs.var_name * Num.num) list
  val state_cmp_v : Defs.var_name -> Defs.var_name -> int
  val compare_comb : (Defs.var_name * Num.num) list -> (Defs.var_name * Num.num) list -> int
  val compare_w : cmp_v:(Defs.var_name -> Defs.var_name -> int) -> w -> w -> int
  val equal_w : cmp_v:(Defs.var_name -> Defs.var_name -> int) -> w -> w -> bool
  val zero_p : w -> bool
  val fvs_w : w -> Defs.VarSet.t
  val norm_w : cmp_v:(Defs.var_name -> Defs.var_name -> int) -> w -> w
  val mult : Num.num -> w -> w
  val sum_w : cmp_v:(Defs.var_name -> Defs.var_name -> int) -> w -> w -> w
  val diff : cmp_v:(Defs.var_name -> Defs.var_name -> int) -> w -> w -> w
  val subst_w : cmp_v:(Defs.var_name -> Defs.var_name -> int) -> w_subst -> w -> w
  val flatten : cmp_v:(Defs.var_name -> Defs.var_name -> int) -> NumDefs.atom -> w_atom
  val split_flatten :
    cmp_v:(Defs.var_name -> Defs.var_name -> int) -> NumDefs.formula ->
    w list * w list * (w * w) list * (w * w) list
  val expand_cst : Num.num -> NumDefs.term
  val expand_w : w -> NumDefs.term
  val expand_atom : bool -> w -> NumDefs.atom
  val implies_cnj_charged :
    charge:(int -> unit) -> ?round_int:bool -> NumLogic.state -> NumDefs.formula -> bool
  val cycle_rows : NumDefs.formula -> w list

  (** Before each substitution, [pivot] receives the number of previously
      accepted rows, with a minimum charge of one for an empty prefix. *)
  val cycle_point : ?pivot:(int -> unit) -> w list -> Num.num Defs.VarMap.t option

  val normalize_cycle_row : w -> w
  val cycle_entails : ?pivot:(int -> unit) -> w list -> Defs.loc -> w -> bool
  val cycle_bound : Defs.var_name -> w -> Num.num * w
  val cycle_abs : Defs.var_name -> Defs.VarSet.t -> w list -> w * w list
  val cycle_coefficient : Defs.var_name -> (Defs.var_name * Num.num) list -> Num.num
  val cycle_fibres :
    budget:int -> w list -> Defs.VarSet.t -> w list -> w list -> Defs.loc -> bool
  val expand_opening_defs :
    (Defs.var_name * [`Eq of w | `Abs of w]) list -> (Defs.var_name * opening_def) list
  val project_cycle_rows : ?reduce:bool -> Defs.var_name list -> w list -> Defs.loc -> w list
  val project_cycle_domain : ?preserve_int:bool -> Defs.VarSet.t -> NumDefs.formula -> Defs.loc -> w list
end

(** Prototype LP redundancy reduction modes for {!NumLogic.solve} pending rows (#29). *)
type lp_reduce_mode =
  | Scale_only
  | Lp_pending
  | Lp_with_ineqs

(** What reducers did. Reducers can share one record, which then holds their
    totals. *)
type lp_reduce_stats = {
  mutable regions : int;
    (** Reducers that examined at least one batch. The search makes one for
        each region it solves. *)
  mutable calls : int;
  mutable lp_queries : int;
  mutable pivots : int;
    (** Pivot work charged: one unit for each constraint row a pivot meets, at
        least one. Methods charge a pivot before making it. *)
  mutable scale_dropped : int;
  mutable witness_hits : int;
  mutable lp_dropped_new : int;
  mutable lp_dropped_old : int;
  mutable budget_exhausted : int;
  mutable infeasible_stops : int;
    (** Batches with infeasible premises, at most one in a solver call. *)
}

val make_lp_reduce_stats : unit -> lp_reduce_stats

(** What a reducer returns for infeasible premises: the row [1 <= 0] alone. *)
val refuted_batch : NumLogic.w list * NumLogic.w list

(** An {!lp_method} raises this when its fuel runs out. *)
exception Lp_budget_exhausted

(** An {!lp_method} raises this when it finds its premises infeasible. *)
exception Infeasible_premises

(** The linear-programming queries of a pending-row reducer. Every row is a
    half-space [a . x + c <= 0]. The reducer has already checked that no single
    premise implies the row it asks about. [avoid] holds the variables of the
    whole batch, for a method that needs a fresh one. *)
type lp_method = {
  find_point :
    avoid:Defs.VarSet.t -> Linear.w list ->
    Num.num Defs.VarMap.t * (Linear.w -> Num.num Defs.VarMap.t Lazy.t option);
    (** A point of the premises, and a query that returns a point of them
        violating a row, or [None] when they entail it. *)
  entails : avoid:Defs.VarSet.t -> Linear.w list -> Linear.w -> bool;
    (** Whether the premises entail a row. A method that does not test their
        feasibility may answer either way when they have no point. *)
}

(** Seidel's incremental algorithm, which the search uses. It charges the pivot
    that exhausts [budget] in full, then stops without making it, so
    [stats.pivots] can exceed the budget. Its [entails] works
    in the homogenized cone and does not test feasibility, since a test there
    doubles the work on satisfiable regions (#29). *)
val seidel : budget:int ref -> stats:lp_reduce_stats -> lp_method

(** Build a pure per-region pending-row reducer for {!NumLogic.solve}.
    Rows for which [allow_premise_row] returns [false], or rows that fail
    {!NumLogic.can_expand_w}, are never used as premises to drop another
    row (preserving bounds that must survive post-projection key filtering
    and integer-coefficient export).

    When the premises are infeasible, the reducer returns {!refuted_batch}.
    The solver finishes the transitive bounds of its current row, which can
    still charge rows, and then fails without pairing another pending row. So
    it needs no more rows than it would without the early stop.

    [lp] answers the linear-programming queries. It charges its work to
    [stats.pivots] and to [budget], which starts at [pivot_budget]. The reducer
    does everything else, so two methods can be compared under the same
    protocol. *)
val make_pending_reducer :
  ?lp:(budget:int ref -> stats:lp_reduce_stats -> lp_method) ->
  mode:lp_reduce_mode ->
  pivot_budget:int ->
  ?min_batch:int ->
  ?allow_premise_row:(NumLogic.w -> bool) ->
  ?stats:lp_reduce_stats ->
  unit ->
  NumLogic.proj_reducer
