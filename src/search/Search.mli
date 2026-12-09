(** Main fixpoint search loop over {!Sort.S}, {!Sort.NUM}, {!Sort.HOST}, and
    {!Sort.LEGACY} (#349).

    The loop tests only {!Phase.val-facts} and never compares a pass number against
    a threshold. All phase transitions go through {!Phase.next} and
    {!Phase.retry}. No top-level reference or mutable state exists in this
    module.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

module Make
    (L : sig val sorts : Sort.packed list end)
    (_ : Sort.NUM)
    (Host : Sort.HOST)
    (Legacy : Sort.LEGACY) : sig
  (** Complete immutable state of one pass of the fixpoint loop. *)
  type state = {
    phase : Phase.t;
    discard : Host.discard;
    solution : Problem.solution;
    residual : Terms.formula;
    retry_proposal : Terms.answer Problem.Pred.Map.t option;
    flags : Defs.solver_flags;
    seen_finite_states : Sorts.finite_history;
  }

  (** Result of a converged loop run prior to post-convergence settlement. *)
  type converged = {
    final_round : int;
    residual : Terms.formula;
    solution : Problem.solution;
  }

  (** Budget and finite-domain history carried back from a failed descent so
      retries never restore spent rounds or forget visited finite states. *)
  type descent = {
    d_phase : Phase.t;
    d_seen_finite_states : Sorts.finite_history;
  }

  (** Two distinct failure outcomes matching [Invariants.ml]:
      - [Backtrack (f, d)]: the caller's [finish] frame may cut a discard and
        retry against [d]'s remaining budget;
      - [Abort (f, d)]: skips enclosing [finish] frames (mirroring an uncaught
        [raise] inside [finish]), intercepted only by the reachable-assert and
        term-abduction retry guards. *)
  type run_outcome =
    | Run_ok of converged
    | Backtrack of Problem.failure * descent
    | Abort of Problem.failure * descent

  (** Solve a normalized constraint system using the phase-driven loop.
      Returns [Ok result] on convergence and post-convergence settlement, or
      [Error (failure, last_round)] on failure so the adapter can restore
      diagnostic flags and re-raise [failure.exn]. *)
  val solve :
    settings:Settings.t ->
    check_only:Defs.loc list ->
    arms:Problem.arm_premise list ->
    ?on_unreachable_arm:(Defs.sort -> Defs.loc -> unit) ->
    ?written:Problem.written_contract ->
    Defs.quant_ops ->
    (int * Defs.loc) list ->
    (int, int) Hashtbl.t ->
    (Terms.formula * Terms.formula) list ->
    (Problem.solve_result, Problem.failure * int) result
end
