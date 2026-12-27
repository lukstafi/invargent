(** Runtime ownership for guarded-search work budgets and row/fuel limits (#349).

    One active budget spans the guarded replays of an item, shared across
    [Infer], [Cycles], and the native numeric sort (through {!active_guard_hooks}).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

(** Cumulative work limit for a guarded item ([-guard_abduction_work]). *)
val guard_abduction_work : int ref

(** Row limit for one abduction projection or cyclic replay implication
    ([-num_search_rows]). *)
val search_max_rows : int ref

(** Step/fuel limit for numeric simple abduction and cyclic guard searches
    ([-num_abduction_timeout]). *)
val abd_timeout_count : int ref

(** Limit on the rows of one inference that tests whether a guard is needed
    (#1249). The claims recorded in [bench/results/guard_holes.tsv] take at
    most 415,197 rows. The tests that the limit stops there would take from 1.9
    to 45 million, and none of them would end in a claim. *)
val confirmation_rows : int ref

(** Runs one inference and counts the rows of all its searches against
    [limit]. [None] when they exceed it. Unlike the limits above, this one
    leaves the inference at once, without a try at another strategy. *)
val counting_rows : ?limit:int -> (unit -> 'a) -> 'a option

(** Counts rows for the enclosing {!counting_rows}, if any. The projections of
    the numeric search and the cyclic replays report theirs. A query that takes
    a [max_rows] of its own, such as a check of a finished answer, does not. *)
val spend_rows : int -> unit

type guard_search_budget

type guard_hooks = {
  spend_work : NumDefs.guard_work_kind -> int -> unit;
  separator_limit : unit -> unit;
  separator_skip : unit -> bool;
  projection_exhausted : unit -> unit;
  push_probe : Strategy.t -> unit;
  pop_probe : unit -> unit;
}

val make_guard_search_budget : unit -> guard_search_budget
val with_guard_search_budget : guard_search_budget -> (unit -> 'a) -> 'a
(** Suspend any active guarded-search budget for the duration of a diagnostic
    probe (restoring the previous binding on return or exception). *)
val without_guard_search_budget : (unit -> 'a) -> 'a
val with_guard_probe : Strategy.t -> (unit -> 'a) -> 'a
val guard_budget_intervened : guard_search_budget -> bool
val trace_guard_search_budget : guard_search_budget -> unit
val active_guard_hooks : unit -> guard_hooks option

(** The work charged so far to the active budget, or [None] when no budget is
    in force. *)
val active_guard_work : unit -> int option

val charge_guard_rows : ?kind:NumDefs.guard_work_kind -> (int -> unit) -> int -> unit
val traced_row_charge : string -> int -> unit
val search_row_charge : string -> int -> unit
