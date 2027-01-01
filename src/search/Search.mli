(** Main fixpoint search loop over {!Sort.S} and {!Sort.HOST} (#349).

    The loop tests only {!Phase.val-facts} and never compares a pass number against
    a threshold. All phase transitions go through {!Phase.next} and
    {!Phase.retry}. A jump to widening advances the scheduled pass number
    while the entry count records only passes executed. No top-level
    reference or mutable state exists in this module.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** Whether two solutions agree up to the names of the witnesses in their
    postconditions. A changed parameter is a difference. *)
val same_solution : Problem.solution -> Problem.solution -> bool

(** Which arguments of a solved package are its parameters, in their order, and
    the equations that define those that are not variables. [None] marks an
    argument that the variables among the others determine. *)
val package_parameters :
  Terms.typ list -> Defs.var_name option list * Terms.formula

(** The type equations among the given atoms, with parameters from [params] in
    place of the indices that the other atoms compare with them. The sequence
    has every combination of such parameters (#1520). *)
val parameter_types :
  params:Defs.VarSet.t -> Terms.formula -> Terms.formula Seq.t

module Make
    (L : sig val sorts : Sort.packed list end)
    (Host : Sort.HOST) : sig
  (** Whether an arm that an answer typed takes the index of another arm
      instead (#1472). A search tries it once, so that a refusal can still name
      the demand that no arm meets. [Borrowing types] gives some of the arms
      these types, with an outer parameter for index (#1520). *)
  type borrow = Untried | Borrowing of Terms.formula | Gave_up

  (** Complete immutable state of one pass of the fixpoint loop. *)
  type state = {
    phase : Phase.t;
    discard : Host.discard;
    solution : Problem.solution;
    residual : Terms.formula;
    retry_proposal : Terms.answer Problem.Pred.Map.t option;
    flags : Defs.solver_flags;
    seen_finite_states : Sorts.finite_history;
    call_inputs : Terms.sep_formula list;
    keep_indices : bool;
    (** Whether only dissociated indices, which nothing constrains, kept an
        earlier pass from converging on the present postconditions.
        {!Sort.HOST.disjelim} then keeps the indices it can. While an arm
        borrows an index it does so too. *)
    borrow : borrow;
    arm_types : Terms.formula;
    (** What the last answer says of the types of [efunction] arms that looked
        open, though the answers constrained their indices. The arms take it as
        given. A cut and a resumed run treat it like [places]. *)
    join_recursive : bool;
    (** Whether the answers repeated in an earlier pass while an arm that
        returns the result of a recursive call waited for them to say
        something of its type. Such an arm then joins as it is. *)
    places : Quantifier.places;
    (** The places that the answers of the earlier passes gave. A cut returns
        to a state with its own places, and a resumed run starts from those of
        the converged one. *)
  }

  (** Prepared per-solve environment holding the shared {!Quantifier.t},
      classified clauses, negative checks, and per-session last round. *)
  type session

  (** Abstract result of a converged loop run prior to post-convergence checks.
      Carries its originating {!type-session} so {!resume_seed}, {!check},
      {!finalize}, and {!merge_num_abd_flags} preserve provenance and round
      budget without allowing callers to forge or tamper with either. *)
  type converged

  val converged_solution : converged -> Problem.solution
  val converged_phase : converged -> Phase.t
  val converged_flags : converged -> Defs.solver_flags
  val converged_round : converged -> int

  (** Merge saved numeric abduction flags from a reachable-assert failure into
      a retry's converged flags, preserving all other flags of [converged]. *)
  val merge_num_abd_flags : Defs.solver_flags -> converged -> converged

  (** Strengthen [owner]'s invariant in [converged] by conjoining [guard]
      (extending its witness binder list with any free variables of [guard]
      not already bound). Preserves [converged]'s originating session and
      phase so export replays cannot mix solutions across runs. *)
  val add_owner_guard :
    owner:Defs.var_name -> guard:Terms.formula -> converged -> converged

  (** {!SearchChecks.integer_indices} of the answer, or none at a limit. *)
  val integer_indices : converged -> Defs.VarSet.t

  (** The answer with these indices as integers. The rest of it was found with
      the rational indices, so the search has to resume from it. *)
  val with_integers : Defs.VarSet.t -> converged -> converged

  (** Budget and finite-domain history carried back from a failed descent so
      retries never restore spent rounds or forget visited finite states. *)
  type descent = {
    d_phase : Phase.t;
    d_seen_finite_states : Sorts.finite_history;
  }

  (** [Backtrack (f, d)] lets the caller cut a discard and retry with
      [d]'s remaining budget. Only [Backtrack] triggers driver replays.
      [Abort (f, d)] bypasses these retries. Only the reachable-assert
      and term-abduction retry guards intercept it, and the fresh attempts for a
      session that {!misses_parameters} (#1355) or {!tried_parameters}
      (#1520). *)
  type run_outcome =
    | Run_ok of converged
    | Backtrack of Problem.failure * descent
    | Abort of Problem.failure * descent

  (** Opaque seed derived from a converged run through {!resume_seed}. Binds
      both the originating {!type-session} and the round-charged {!Phase.t}. *)
  type seed

  (** Derive a resume seed from [converged] by advancing its phase through
      {!Phase.resume}. Returns [None] when no round budget remains. Optional
      [flags] overrides the converged flags (for example, clearing flags before
      an export replay). The solution always comes from [converged] itself so a
      seed can never pair one run's solution with another run's session or
      budget. *)
  val resume_seed :
    ?flags:Defs.solver_flags ->
    converged ->
    seed option

  val seed_phase : seed -> Phase.t

  (** Post-convergence validated state prior to arm reporting and package
      construction. *)
  type checked

  (** Outcome when {!check} rejects a converged answer: either a refusal
      failure or an export proposal from {!SearchChecks.Make.check_hidden_extrema}. *)
  type refusal =
    | Refused of Problem.failure
    | Proposed of SearchChecks.export * converged
    (** The answer to strengthen with the proposed guard: the checked one, with
        the tables that the guard is stated in. *)

  val prepare :
    settings:Settings.t ->
    check_only:Defs.loc list ->
    arms:Problem.arm_premise list ->
    ?on_unreachable_arm:(Defs.sort -> Defs.loc -> unit) ->
    ?written:Problem.written_contract ->
    ?rigid_params:Defs.VarSet.t ->
    ?rigid_inhabs:(Terms.formula * Terms.formula * Terms.formula * Defs.loc) list ->
    Defs.quant_ops ->
    (int * Defs.loc) list ->
    (int, int) Hashtbl.t ->
    (Terms.formula * Terms.formula) list ->
    session

  val quantifier : session -> Quantifier.t
  val branches : session -> Problem.raw_branch list
  val has_search_negatives : session -> bool

  (** Whether a pass of the session computed the postcondition of a package
      from an arm that opens another one, without [Settings.link_packages].
      Until such a pass the setting changes nothing. *)
  val misses_parameters : session -> bool

  (** Whether the session spent rounds on giving an arm the index of a
      parameter (#1520). Until then [Settings.arm_parameters] changes nothing. *)
  val tried_parameters : session -> bool

  val is_rec_exchi : session -> int -> bool
  val last_round : session -> int
  val set_last_round : session -> int -> unit

  (** Run the fixpoint loop from pass 0 on [session]. [branches] defaults to
      the session's full positive branches (and must not contain [CFalse]
      negative checks, which belong to {!prepare}); [call_inputs] applies to
      the starting pass and its backtracking retries only. The run starts from
      the quantifier tables that {!prepare} made, whatever ran before it. When
      it fails, it leaves the tables as it found them, and so does {!resume}.
      A {!converged} or {!checked} answer keeps the tables that it was found
      with, so a later run does not change how it is read. *)
  val run :
    session ->
    ?branches:Problem.raw_branch list ->
    ?call_inputs:Terms.sep_formula list ->
    unit ->
    run_outcome

  (** Resume the fixpoint loop on [seed]'s originating session from its
      solution, phase, and flags. [branches] defaults to the session's full
      positive branches and must not contain [CFalse] negative checks. *)
  val resume :
    seed ->
    ?branches:Problem.raw_branch list ->
    ?call_inputs:Terms.sep_formula list ->
    unit ->
    run_outcome

  (** Run post-convergence residual, hidden-extrema, negative-clause, and
      dead-arm checks on [converged]'s originating session without firing
      [on_unreachable_arm] or building packages. [allow_export] is evaluated
      lazily only at the single-owner export branch. *)
  val check :
    ?allow_export:(unit -> bool) ->
    can_export:bool -> converged -> (checked, refusal) result

  (** Predicate solution of a validated {!checked} result. *)
  val solution : checked -> Problem.solution

  (** Check whether [owner]'s instantiated invariant in [solution] is
      satisfiable across all installed sorts and implies [formula]. *)
  val owner_implies :
    session ->
    owner:Defs.var_name ->
    solution:Problem.solution ->
    Terms.formula ->
    bool

  (** Report unreachable arms (if an observer is installed) and build
      existential packages for a validated {!checked} result on its originating
      session. Catches [NoAnswer] and [Contradiction] into a typed settlement
      failure with empty flags. *)
  val finish : checked -> (Problem.solve_result, Problem.failure) result

  (** Run post-convergence settlement ([check], defaulting to
      {!val-check}[ ~can_export:false], followed by {!finish}) on [converged]'s
      originating session with uniform failure and end-observer handling.
      Invokes [before_end flags_opt round] before [on_solve_end] on every
      outcome ([Some result.flags] on convergence, [Some failure.flags] on
      typed failure, [None] on unexpected exception) so callers publish the
      round and restored flags through one path before a possibly raising
      observer runs while still committing packages only after [finalize]
      returns [Ok result]. *)
  val finalize :
    ?check:(converged -> (checked, Problem.failure) result) ->
    ?before_end:(Defs.solver_flags option -> int -> unit) ->
    converged ->
    (Problem.solve_result, Problem.failure * int) result

  (** Run (or resume from [seed]) and settle on a prepared [session].
      [session] encodes the settings, negative ([CFalse]) checks, arms,
      unreachable-arm observer, and written contract; callers vary only the
      optional [seed], positive [branches] selection (defaulting to
      [branches session]), and starting-pass [call_inputs]. Raises
      [Invalid_argument] if [seed] belongs to a different session or if
      [branches] contains a [CFalse] check. *)
  val solve :
    session ->
    ?seed:seed ->
    ?branches:Problem.raw_branch list ->
    ?call_inputs:Terms.sep_formula list ->
    unit ->
    (Problem.solve_result, Problem.failure * int) result

  (** Solve a fresh normalized constraint system using the phase-driven loop.
      Convenience wrapper over {!prepare} and {!solve}. Returns [Ok result] on
      convergence and settlement, or [Error (failure, last_round)] on
      failure. *)
  val solve_clauses :
    settings:Settings.t ->
    ?call_inputs:Terms.sep_formula list ->
    check_only:Defs.loc list ->
    arms:Problem.arm_premise list ->
    ?on_unreachable_arm:(Defs.sort -> Defs.loc -> unit) ->
    ?written:Problem.written_contract ->
    ?rigid_params:Defs.VarSet.t ->
    ?rigid_inhabs:(Terms.formula * Terms.formula * Terms.formula * Defs.loc) list ->
    Defs.quant_ops ->
    (int * Defs.loc) list ->
    (int, int) Hashtbl.t ->
    (Terms.formula * Terms.formula) list ->
    (Problem.solve_result, Problem.failure * int) result
end
