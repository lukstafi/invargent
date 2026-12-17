(** The open-world distributive lattice sort over {!Sort.S} (#349).

    Satisfiability, entailment, semantic equivalence, and projection delegate
    to the shared stateless decision kernel {!LatticeLogic}. Search-level
    operations (quantifier checks, substitution separation, simplification,
    negation elimination, abduction, generalization, and widening) live here.

    Termination argument (no pass or step budget): over [v] lattice
    parameters and [k] declared constants, the free bounded distributive
    lattice [FDL(P ⊔ V)] is finite and every formula denotes a subset of the
    finite model space [U(P) × 2^v]. {!Make.converge} returns [[]]
    immediately when [old_cnj] is empty; for a non-empty [old_cnj], when both
    guarded inputs ([guard @ old_cnj] and [guard @ new_cnj]) are satisfiable,
    it preserves every model of both inputs and strictly enlarges the model
    set at every non-fixpoint step, and if either guarded input is
    unsatisfiable it falls back to {!Make.prune_redundant} on [new_cnj].
    {!Make.abd} runs {!JointAbd.run} with [limit = max_int] over semantic
    discards and per-attempt [local_visited] deduplication modulo
    {!LatticeLogic.equiv_formula}.

    Two differences from the old search are intended:
    - A derived consequence is checked against every maximal universal among its
      variables via {!QuantScope.val-ownership}, so a tie under [Same_quant] or
      [Same_params] is decided the same way whatever the names (#385).
    - During abduction, when a goal is a pure lower or upper bound on a local
      existential whose pure join or meet witness stays in scope (#541), or a
      compound join or meet bound with an in-scope local existential witness
      whose connected locals do not occur in the branch premise (#657),
      equality-preserving candidates without new extrema (or, for a compound
      goal, the exact goal itself) are tried before strict jumps onto enclosing
      parameters or single operands, so local existential joins and meets are
      neither over-strengthened nor collapsed by variable order. For atomic
      witnesses linked to the premise, a separate branch requires the outer
      consequences of the connected goals under the projected premise (#760).
      This keeps the guard when the joint solver trims the answer. If no
      answer in scope supplies the guard, abduction fails at the goals
      that require it.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

module Make (P : sig
    (** The declared generator poset. Called on every use, so it reflects the
        program being solved. *)
    val poset : unit -> LatticeDefs.poset
  end) : sig
  include Sort.S with type atom = LatticeDefs.atom

  (** Convert a formula whose atoms all have the lattice sort: boxed lattice
      atoms and lattice-sorted [Eqty]. Fails on any other atom. Distinct from
      filtering {!sort_formula} and mixed-input {!project}. *)
  val of_homogeneous : Terms.formula -> formula

  (** Check one abduction candidate as the joint search does: it implies no
      discarded answer, it is satisfiable, no consequence of its state has a
      maximal universal outside [bvs], and it keeps every state in
      [verif_cns] and [validation] satisfiable. Returns the extended
      validation states. *)
  val validate_candidate :
    Defs.quant_ops -> bvs:Defs.VarSet.t ->
    ?discard:formula list -> ?verif_cns:state list ->
    ?validation:(Defs.VarSet.t * state) list ->
    formula -> (Defs.VarSet.t * state) list option
end
