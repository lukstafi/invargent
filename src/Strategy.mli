(** The proposal strategies and internal retries of the search (#17, #88).

    A strategy is a fallback the search tries when its first attempt fails or
    leaves room to generalize: a mode retry, a source rewrite, a proposed call
    typing, a cyclic-value guard, an abduction-internal retry, or a
    solver-iteration pass. When a strategy is disabled, its site behaves as if
    the alternative had no answer, and the search moves on.

    {1 The proposal rule}

    A switch is marked reached when its strategy produces a concrete proposal
    or refutation, not when an eligibility check runs and finds nothing to
    propose, and not only when the proposed candidate succeeds or is adopted
    (#406, #472). Because the ablation reruns a program only with the
    strategies its default run reached, a switch whose disabling could change
    the outcome must still be marked reached.

    To follow the rule, a site peeks at the switch before running its
    applicability check (using {!is_enabled}, [Proposer.peek_enabled], or
    [Infer.problem_peek_enabled]) so [-disable] still skips the work. If the
    check yields no proposal, the site returns without marking the switch.
    Once a proposal or refutation is ready (a rewritten problem, candidate
    answer, exported guard, narrowed cap, recovered bound, input sample,
    constant assignment, completed premise, call key, rigid successor
    counterexample, guard observation,
    [Empty_cycle], or [Key_refuted]), the site marks the switch via {!on},
    [Proposer.is_enabled], [Infer.problem_enabled], or returning [Some thunk]
    to [Proposer], even if the subsequent retry fails or its candidate is
    discarded. Use {!mark} at a site that only records reach. Pure AST rewrites
    in [Proposer] may compute the rewrite before [Proposer] consults the switch.

    {1 Sites that cannot follow the proposal rule}

    Ten mode-retry sites cannot separate a proposal check from running the
    retry itself, because re-running inference or abduction in the recovery
    mode is the only way to discover whether it changes the answer. Each marks
    its switch when its gated retry begins:

    - {!affine_retry} ([Infer.solve_item_layers], layer 3): replays the failed
      item with [fits.affine = NumDefs.Recover] after [Observe] recorded an
      affine-fit opportunity. No separate proposal exists before the replay.
    - {!joint_retry} ([Infer.solve_item_layers], layer 5): replays the failed
      item with [fits.joint = NumDefs.Recover] and [fits.affine = NumDefs.Recover]
      after [Observe] recorded a joint-fit opportunity. No separate proposal
      exists before the replay.
    - {!combined_guards} ([Infer.infer_prog], layer 7): replays an accepted
      item tentatively with [fits.guard = NumDefs.Recover] after [Observe]
      recorded a combined-guard opportunity. Whether a strictly broader guard
      exists is known only after the replay runs.
    - {!plain_lets} ([Infer.infer_prog], last layer but two): replays the failed
      item with [lets = NumDefs.Recover] after [Observe] recorded a forced
      [let] that this reads in another way. No separate proposal exists before
      the replay.
    - {!unguarded_functions} ([Infer.infer_prog], last layer but one): replays
      the item with [functions = NumDefs.Recover] after [Observe] recorded a local
      function: a failed item, or tentatively an accepted one with a guard. Whether
      a type or a broader guard exists is known only after the replay runs.
    - {!complement_proofs} ([Infer.solve_item_layers], layer 4): replays the
      failed item under [Prove_complements] after [Observe_comparisons]
      recorded a guarded assertion over an opened package. No separate
      proposal exists before the replay runs.
    - {!boundary_probes} ([Infer.solve_item_layers], layer 4): replays the
      failed item under [Probe_boundaries] after [Prove_complements] recorded
      an ambiguous comparison. [remaining_comparison] needs the
      constraint-generation context built during that replay.
    - {!unsplit_retry} ([NumSort.Make.run_abd_core]): replays a failed split
      abduction ([!split = true]) from the original unsplit branches. The
      unsplit search is itself the retry, with no pre-retry proposal.
    - {!keep_discarded_retry} ([NumAbdBranches.abd_branches]): replays abduction with
      [discard_dead = false] when [check_discarded] raises [Contradiction].
      The retry search is itself the proposal.
    - {!linked_packages} ([SearchReplays.solve]): replays a failed search in
      which a pass missed the parameters of a package that an arm opens. No
      separate proposal exists before the replay.

    Four sites also mark reach on resource-limit paths that can fire before any
    proposal or refutation, because disabling the switch skips the budget or
    the probe charges that triggered the limit:

    - {!guard_erasure} ([Infer.solve_item_layers], layer 1; [Infer.infer_prog],
      [run_solver]): marks reach as a budgeted solve exits whenever the shared
      guard budget installed by [Collect_assertion_goals] or
      [Check_assertion_goals]
      intervened (a work charge was refused, a required-projection stop fired,
      or a subsequent separator check was skipped), including when
      [strict_deadcode_unsat] in [NumAbdBranches.abd_branches] catches
      [Guard_search_limit] locally or when candidate checking later aborts with
      [Undecided]. A fourth separator row-cap hit with no subsequent skipped
      check does not count as an intervention.
    - {!hidden_witness_bounds} ([NumAbdSimple.abd_simple]): marks reach if its
      monotonic probe has a work charge refused (including its first positive
      charge, with no prior successful debit) or debits the active guard budget
      and a later charge is refused ([Guard_search_limit]), even when witness
      completion itself returned [None].
    - {!fixed_for_retry} ([NumSort.Make.run_abd_core]): marks reach if constant
      discovery has a work charge refused (including its first positive charge,
      with no prior successful debit) or debits the active guard budget and a
      later charge is refused ([Guard_search_limit]), even when no global or
      local constants were found.
    - {!recover_caller} ([NumAbdBranches.abd_branches];
      [NumSort.Make.run_abd_core]): in [NumAbdBranches.abd_branches], marks
      reach if [recover_caller_bound] raises [Projection_limit], has a work
      charge refused (including its first positive charge, with no prior
      successful debit), or debits the active guard budget and a later charge
      is refused ([Guard_search_limit]), even when no replacement candidate
      was returned. In [NumSort.Make.run_abd_core]'s [sufficient] loop, marks
      reach when a caller obligation vetoes dropping an atom whose branch
      conclusions would otherwise still hold.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

type t = private {
  name : string;
  doc : string;
  mutable reached : bool;
}

(** Whether [s] is enabled under the global [-disable] list, without marking
    it reached. *)
val default_enabled : t -> bool

(** Query the active selection for [s] without marking it reached. Use before
    an applicability check so [-disable] skips the work while a no-proposal
    outcome leaves [s] unreached. *)
val is_enabled : t -> bool

(** Record that [s] was reached unconditionally. *)
val mark : t -> unit

(** Mark [s] reached and consult [enabled s]. Used by [Proposer] for
    item-level switches. *)
val consult : enabled:(t -> bool) -> t -> bool

(** Mark [s] reached and query the active selection. Call only once a
    proposal or refutation is ready, or at one of the listed mode-retry
    sites. *)
val on : t -> bool

(** Run [f] with [enabled] as the active selection queried by {!is_enabled}
    and {!on}, restoring the previous selection on return or exception. *)
val with_selection : (t -> bool) -> (unit -> 'a) -> 'a

(** {1 Numeric search modes and item retries} *)

val affine_retry : t
val joint_retry : t
val combined_guards : t
val plain_lets : t
val unguarded_functions : t
val integer_parameters : t

(** {1 Source rewrites} *)

val branch_packages : t
val name_consumed_matches : t

(** {1 Guards, comparisons, and call proposals} *)

val guard_erasure : t
val complement_proofs : t
val boundary_probes : t
val value_patterns : t
val exclude_bands : t

(** {1 Whole-search retries in [SearchReplays] and passes of [Search.Make.run]} *)

val call_inputs : t
val guardless_callers : t
val export_precondition : t
val linked_packages : t
val supplier_pass : t
val recover_caller : t

(** {1 Numeric abduction retries} *)

val unsplit_retry : t
val fixed_for_retry : t
val keep_discarded_retry : t
val hidden_witness_bounds : t

(** {1 Cyclic-value cascade and alias reuse} *)

val cycle_written : t
val cycle_affine : t
val cycle_planar : t
val cycle_word : t
val cycle_spectral : t
val cycle_caller : t
val cycle_folded : t
val alias_reuse : t

(** {1 Registry inspection and control} *)

val all : unit -> t list
val groups : unit -> (string * t list) list
val names : unit -> string list
val disable : string -> unit
val reached : unit -> t list

(** Run [f] with the named strategies disabled and all reach marks cleared,
    restoring the selection and marks on return or exception. *)
val without : string list -> (unit -> 'a) -> 'a

(** Run [f] with all reach marks temporarily cleared while preserving the active
    selection and disabled list; returns [f]'s result and the strategies marked
    reached during [f], then restores the prior reach marks. *)
val preserving_reached : (unit -> 'a) -> 'a * t list
