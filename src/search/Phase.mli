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
      (** Scheduled rounds until widening (may be [<= 0] on the single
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

(** The least count across widening inputs and outputs, then the remaining
    transitions. [None] precedes the first observation. A restart keeps both
    components subject to the same charge as any other advance. *)
type measure = {
  least_atoms : int option;
  rounds_left : int;
}

(** Complete phase control state carried by the loop. *)
type t = {
  before_sort_negatives : int;
  (** Passes until index sorts receive negative guards. Like the heuristic
      countdowns, this exposes eligibility at zero. It also ticks during both
      prologue passes and keeps its value on a retry. *)
  stage : stage;
  heuristics : heuristics;
  supplier : supplier_state;
  measure : measure;
  elapsed : int;
  (** Scheduled pass index of the current stage (0 for [No_postconditions], incrementing
      on each advance via {!next} and preserved on {!retry}). Used inside
      {!next} to size a doubled restart window and by the loop for tracing and
      the legacy abduction adapter; never compared against a threshold by the
      loop. *)
  entries : int;
  (** Total pass entries (initial entry plus every advance and retry), starting
      at 1. Enforces the prologue advance guard ([entries <= 2]) so an
      over-budget initialization retry cannot advance past budget. *)
}

(** What the current pass does, derived solely from {!t}. *)
type facts = {
  sort_negatives : bool;
  dissociate : bool;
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
  input_atoms : int;
  output_atoms : int;
  (** Total postcondition atoms before and after the pass. Only widening
      observes these counts. *)
  ready_to_widen : bool;
  (** The same answers leave a caller demand open. *)
  postcond_restarted : bool;
  request_supplier : bool;
  pure_finite_progress : bool;
  prologue_finished : bool;
}

val initial : Settings.t -> t

val facts : t -> facts

(** Record a widening input without granting credit. [next] does this for
    advances. Passes that fail or converge can return before [next]. *)
val observe_input : t -> int -> t

type transition = {
  next_phase : t;
  retry_phase : t;
  refilled : bool;
}

(** A widening output below the prior minimum and the current input restores
    the widening allowance ([budget - widen_after], floored at zero) before
    spending one round. At exhaustion only fresh finite progress or a finished
    unretried [Nonrecursive_branches] pass can advance without credit.
    [refilled] reports a refill even when the advance spent its last round.
    Before the first widening observation, [ready_to_widen] can skip the
    remaining strengthening passes with unchanged heuristics. Charge the
    omitted rounds and leave [retry_phase] at the last of them. *)
val next : Settings.t -> t -> events -> transition option

(** Whether every later pass has the {!type-facts} of this one for as long as
    each ends with the same events. *)
val settled : t -> events -> bool

(** Transition for retrying the current stage after a deeper pass failed with
    [after_failure]. Spends one round from [after_failure.measure], keeping
    its minimum. Increments [after_failure.entries], preserving the retried
    stage, heuristics, supplier state, and [elapsed] pass index. Returns [None] when
    [after_failure.measure.rounds_left <= 0] and [allow_finite_retry] is [false]. *)
val retry : allow_finite_retry:bool -> t -> after_failure:t -> t option

(** [set_aside n st] is [st] without [n] of the rounds left. *)
val set_aside : int -> t -> t

(** [give_back n st] adds [n] rounds that {!set_aside} took. *)
val give_back : int -> t -> t

(** The phase [st] with the measure and the entries of [after], a later one. *)
val charge : t -> after:t -> t

(** Resume a converged pass from a seed. [resume] returns [None] when
    [measure.rounds_left <= 0]. Otherwise it keeps the minimum and spends
    one round. It advances [elapsed], [entries], [before_sort_negatives]
    and heuristics. It resets [supplier] to [Untried] and the widening
    window to [settings.widen_after - (elapsed + 1)].
    Raises [Invalid_argument] on prologue or restart stages, which cannot converge. *)
val resume : Settings.t -> t -> t option
