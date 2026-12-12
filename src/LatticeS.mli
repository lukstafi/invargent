(** Open-world distributive lattice sort operations for InvarGenT.

    The five domain operations (satisfiability, implication, projection,
    abduction, and generalization) plus substitution separation,
    quantifier-aware checking, convergence, and lattice-term witness search.

    Satisfiability decides exact existence in a non-trivial bounded
    distributive lattice satisfying the declared generator order [D] and the
    two negative facts [N] ([a ≰ b] unless declared, [a ≰ b ⊔ c] unless
    [a ≤ b] or [a ≤ c]). Implication decides exact propositional entailment
    under [D]. Exact projection ({!project_exists}, {!simplify}) preserves
    any hidden variable that cannot be eliminated into an equivalent
    quantifier-free conjunction; {!project_consequences} provides explicit
    quantifier-free consequence extraction.

    Termination argument (no pass budget): over [v] lattice parameters and
    [k] declared constants, the free bounded distributive lattice
    [FDL(P ⊔ V)] is finite and every formula denotes a subset of the finite
    model space [U(P) × 2^v]. {!converge} strictly enlarges this model set
    at every non-fixpoint step, and {!abd} tracks semantic discards and
    visited states modulo {!equiv_formula} with no step or fail cap.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

val lattice_of : Terms.typ -> LatticeDefs.term
val typ_of_lattice : LatticeDefs.term -> Terms.typ
val sort_formula : Terms.formula -> LatticeDefs.formula
val formula_of_sort : LatticeDefs.formula -> Terms.formula
val sort_of_assoc :
  (Defs.var_name * (Terms.typ * Defs.loc)) list -> LatticeDefs.formula
val sort_of_subst : Terms.subst -> LatticeDefs.formula

type state
val empty_state : state

(** Required by [Joint.AbductionParams]. Because {!abd} sets its failure
    limit to [max_int] over the finite lattice state space, this flag is
    unreachable in practice and stays [false] after {!abd}. *)
val abd_fail_flag : bool ref

(** {2 Satisfiability, implication, and semantic equivalence} *)

(** Exact [D + N] satisfiability: closure fast path followed by propositional
    world checking over all declared constants [a ∈ C] (or the non-trivial
    world [⊥ < ⊤] when [C = ∅]). *)
val satisfiable :
  ?poset:LatticeDefs.poset -> ?state:state ->
  LatticeDefs.formula -> (exn, state) Aux.choice

val satisfiable_exn :
  ?poset:LatticeDefs.poset -> ?state:state ->
  LatticeDefs.formula -> state

(** Exact propositional entailment under the declared generator order [D]
    (and vacuous implication when [state] is unsatisfiable). *)
val implies_atom : ?poset:LatticeDefs.poset -> state -> LatticeDefs.atom -> bool
val implies_cnj : ?poset:LatticeDefs.poset -> state -> LatticeDefs.formula -> bool

(** Underlying inequalities and free variables stored in a state. *)
val state_formula : state -> LatticeDefs.formula
val state_vars : state -> Defs.VarSet.t

(** Whether [st1] implies [st2] after exact existential projection onto
    [keep_vars], falling back to {!find_witness} over [keep_vars] and
    [state_vars st1] for any surviving hidden variables. *)
val implies_projected :
  ?poset:LatticeDefs.poset -> keep_vars:Defs.VarSet.t ->
  state -> state -> bool

(** Whether extending [st1] with [cnj] to [st2] adds a constraint on a
    variable [r] satisfying [is_rigid] after exact existential projection of
    variables [w] admitted by [can_elim r w]. Resolves prior [st1] local
    aliases (preferring rigid representatives over visible ones), checks
    whether [st1] alone witnesses the new obligations, and otherwise partitions
    out atoms free of rigid and unaliased prior local variables before
    verifying the remainder by implication or {!find_witness}. *)
val specializes_rigid :
  ?poset:LatticeDefs.poset ->
  is_rigid:(Defs.var_name -> bool) ->
  can_elim:(Defs.var_name -> Defs.var_name -> bool) ->
  state -> LatticeDefs.formula -> state -> bool

(** Semantic equivalence of two lattice formulas under [poset] and optional
    [guard]. *)
val equiv_formula :
  ?poset:LatticeDefs.poset -> ?guard:LatticeDefs.formula ->
  LatticeDefs.formula -> LatticeDefs.formula -> bool

(** {2 Quantifier-scoped checks for [Invariants.split]} *)

val holds :
  Defs.quant_ops -> Defs.VarSet.t -> state -> LatticeDefs.formula -> state

val abductive_holds :
  Defs.quant_ops -> bvs:Defs.VarSet.t ->
  state -> LatticeDefs.formula -> state * LatticeDefs.formula

(** {2 Projection, simplification, and substitution separation} *)

(** Extract legal variable substitutions (atomic or compound) from proved
    equalities in [cnj], keeping forbidden equalities in the residual. *)
val separate_subst :
  Defs.quant_ops ->
  ?avoid:Defs.VarSet.t ->
  ?keep_uni:bool ->
  ?no_csts:bool ->
  ?keep:Defs.VarSet.t ->
  ?bvs:Defs.VarSet.t ->
  apply:bool ->
  LatticeDefs.formula ->
  Terms.subst * LatticeDefs.term Defs.VarMap.t * LatticeDefs.formula

(** Exact existential projection: eliminates every variable in [vars] whose
    constraints admit an equivalent quantifier-free lattice conjunction
    (explicit equality, pure lower bounds [a_i ≤ z], or pure upper bounds
    [z ≤ d_j]), and returns [(surviving_vars, formula)] retaining any
    variable that cannot be eliminated exactly (such as a complement
    constraint [e ⊓ h = ⊥ ∧ e ⊔ h = ⊤]). *)
val project_exists :
  ?poset:LatticeDefs.poset ->
  vars:Defs.VarSet.t -> LatticeDefs.formula ->
  Defs.var_name list * LatticeDefs.formula

(** Explicit quantifier-free consequence extraction: runs full propositional
    resolution to eliminate all variables in [vars], over-approximating only
    on mixed complement-like constraints. *)
val project_consequences :
  ?poset:LatticeDefs.poset ->
  vars:Defs.VarSet.t -> LatticeDefs.formula -> LatticeDefs.formula

(** Exact simplification eliminating [elimvs] where exact and pruning
    redundancies under optional [guard]. Returns any surviving variables
    from [elimvs] alongside the simplified formula. *)
val simplify :
  Defs.quant_ops ->
  ?keepvs:Defs.VarSet.t -> ?localvs:Defs.VarSet.t ->
  ?guard:LatticeDefs.formula ->
  Defs.VarSet.t -> LatticeDefs.formula ->
  Defs.var_name list * LatticeDefs.formula

val prune_redundant :
  Defs.quant_ops ->
  ?localvs:Defs.VarSet.t -> ?guard:LatticeDefs.formula ->
  initstep:bool ->
  LatticeDefs.formula -> LatticeDefs.formula

(** {2 Abduction and negative-clause elimination} *)

val negation_elim :
  Defs.quant_ops ->
  bvs:Defs.VarSet.t ->
  upward_of:(Defs.var_name -> Defs.var_name -> bool) ->
  verif_cns:state list ->
  ?base_ans:LatticeDefs.formula ->
  (LatticeDefs.formula * Defs.loc) list ->
  LatticeDefs.formula

(** Joint abduction over the finite lattice answer space with semantic
    visited-state and discard deduplication and no pass/step budget.

    Entry clears [abd_fail_flag], so a flag left by an earlier call never
    reaches the caller, even when no branch has a goal. Only the current
    call can set it, and it stays set when the call returns or raises. *)
val abd :
  Defs.quant_ops ->
  bvs:Defs.VarSet.t ->
  xbvs:(int * Defs.VarSet.t) list ->
  upward_of:(Defs.var_name -> Defs.var_name -> bool) ->
  nonparam_vars:Defs.VarSet.t ->
  discard:LatticeDefs.formula list ->
  ?verif_cns:state list ->
  (bool * (int * Terms.hvsubst) list *
     LatticeDefs.formula * LatticeDefs.formula) list ->
  Defs.var_name list * LatticeDefs.formula

(** Diagnostic count of distinct semantic states explored during the most
    recent {!abd} call (for unit testing semantic deduplication). *)
val last_abd_semantic_states : int ref

(** {2 Generalization and convergence} *)

(** Disjunction elimination producing join upper bounds ([r ≤ u1 ⊔ ... ⊔ um])
    and meet lower bounds ([l1 ⊓ ... ⊓ lm ≤ r]) together with common
    consequences and per-branch projections. *)
val disjelim :
  Defs.quant_ops ->
  target_vs:Defs.VarSet.t ->
  preserve:Defs.VarSet.t ->
  initstep:bool ->
  (LatticeDefs.formula * LatticeDefs.formula) list ->
  Defs.var_name list * LatticeDefs.formula * LatticeDefs.formula *
    LatticeDefs.formula option list

(** Monotone widening of an old postcondition against a new one: computes
    common consequences plus joined upper bounds and met lower bounds,
    returning [old_cnj] unchanged once semantically equivalent. *)
val converge :
  Defs.quant_ops ->
  ?localvs:Defs.VarSet.t -> ?guard:LatticeDefs.formula ->
  initstep:bool ->
  LatticeDefs.formula -> LatticeDefs.formula -> LatticeDefs.formula

(** {2 Lattice-term witness search} *)

(** Maximum number of semantically distinct pool terms built across closure
    expansion in a single {!find_witness} call (default 256). When the cap is
    reached without finding a witness, {!find_witness} returns [None] so the
    checker rejects the unwitnessed obligation loudly. *)
val witness_pool_limit : int ref

(** Maximum number of backtracking assignments tried per pool layer in
    {!find_witness} (default 4096). *)
val witness_search_steps : int ref

(** Number of distinct pool terms built during the most recent {!find_witness}
    call ([0] when answered by the early satisfiability exit or the direct
    bound fast path). *)
val last_witness_pool_size : int ref

(** Find a lattice term (built from variables in [scope], declared constants,
    [⊥], [⊤], [⊔], and [⊓]) for each variable in [hidden] such that [premise]
    propositional-entails [req] after substituting the witnesses.

    The search first checks whether [premise ∧ req] is satisfiable with
    [hidden] free (returning [None] immediately when unsatisfiable), then tries
    direct join-of-lowers / meet-of-uppers witnesses, and finally runs bounded
    two-phase distributive closure capped at {!witness_pool_limit} pool terms
    and {!witness_search_steps} backtracking steps per layer. *)
val find_witness :
  ?poset:LatticeDefs.poset ->
  premise:LatticeDefs.formula ->
  scope:Defs.VarSet.t ->
  hidden:Defs.var_name list ->
  LatticeDefs.formula ->
  (Defs.var_name * LatticeDefs.term) list option
