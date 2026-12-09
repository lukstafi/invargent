(** Named search phases and their single transition function.

    The loop tests only the boolean predicates of {!val-facts} and never compares a
    pass number against a threshold. Every phase transition goes through
    {!next}.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** Lifecycle of the one-shot widening pass with tighter supplier caps.
    The state outlives a postcondition restart. *)
type supplier_state =
  | Untried
  | Now
  | Tried

(** Remaining heuristic schedule counters during and after strengthening. *)
type heuristics = {
  guessing_left : int;
  before_forcing : int;
  drop_crossparams : bool;
}

(** Named stage of the fixpoint loop. *)
type stage =
  | No_postconditions
  (** Prologue pass 1: infer initial invariants without generalizing postconditions. *)
  | Nonrecursive_branches
  (** Prologue pass 2: generalize postconditions over non-recursive branches only. *)
  | Strengthening of {
      slack : int;
      (** Rounds remaining until widening starts (may be [<= 0] on the single
          settling pass immediately following a base-only pass). *)
      after_initial : bool;
      (** True on the single pass right after [Nonrecursive_branches] or
          [Restart_base]; keeps widening and caller recovery off for one pass. *)
    }
  | Restart_base of {
      slack : int;
    }
  (** Single restart pass after postcondition-forced abduction fails:
      generalizes over non-recursive branches only, then enters a settling
      [Strengthening] pass. *)
  | Widening of {
      slack : int;
    }
  (** Convergence stage: widens postconditions and enables caller recovery. *)

(** Complete phase control state carried by the loop. *)
type t = {
  stage : stage;
  heuristics : heuristics;
  supplier : supplier_state;
  rounds_left : int;
  (** Budget remaining before giving up (starts at {!Settings.t.budget} and
      decrements by 1 on every non-converged pass, with no refill). *)
  elapsed : int;
  (** Passes completed so far; used solely inside {!next} to size a doubled
      restart window and never tested by the loop. *)
}

(** What the current pass does, derived solely from {!t}. *)
type facts = {
  postconditions : bool;
  num_postconditions : bool;
  initial : bool;
  after_initial : bool;
  drop_crossparams : bool;
  check_negatives : bool;
  forcing : bool;
  guess : bool;
  widen : bool;
  recover_caps : bool;
  can_try_supplier : bool;
  check_recursive_guards : bool;
  is_prologue_keep_sol : bool;
  is_restart : bool;
}

(** Events observed at the end of a pass that steer the next transition. *)
type events = {
  postcond_restarted : bool;
  request_supplier : bool;
  pure_finite_progress : bool;
  prologue_finished : bool;
}

val initial : Settings.t -> t

val facts : t -> facts

(** Single transition function for the phase state machine. Returns [None] when
    [rounds_left <= 0] and [events.pure_finite_progress] is [false]. *)
val next : Settings.t -> t -> events -> t option
