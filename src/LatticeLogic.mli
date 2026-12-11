(** Stateless decision kernel and equality-orientation helper for the
    open-world distributive lattice sort (#349).

    Shared by [LatticeS], [LatticeSort], and [Infer] inside [invargent_shared].
    Every entry point takes the declared generator poset explicitly and
    allocates no top-level mutable state.

    Satisfiability decides exact existence in a non-trivial bounded
    distributive lattice satisfying the declared generator order [D] and the
    two negative facts [N] ([a ≰ b] unless declared, [a ≰ b ⊔ c] unless
    [a ≤ b] or [a ≤ c]). Implication decides exact propositional entailment
    under [D]. {!collapse_atoms} additionally accepts [?bvs] and [?q] as a
    shared equality-orientation output policy.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

type state
val empty_state : state

(** The generator poset recorded in a non-empty state, if any. *)
val state_poset : state -> LatticeDefs.poset option

val formula_loc : LatticeDefs.formula -> Defs.loc
val dedup_formula : LatticeDefs.formula -> LatticeDefs.formula

(** Structurally decompose [s1 ⊔ s2 ≤ t] and [s ≤ t1 ⊓ t2] (and [=] into
    mutual [≤]), normalizing subterms and dropping syntactic tautologies. *)
val decompose_leq :
  LatticeDefs.poset -> Defs.loc -> LatticeDefs.term -> LatticeDefs.term ->
  (LatticeDefs.term * LatticeDefs.term * Defs.loc) list

val decompose_formula :
  LatticeDefs.poset -> LatticeDefs.formula ->
  (LatticeDefs.term * LatticeDefs.term * Defs.loc) list

(** Exact [D + N] satisfiability: closure fast path followed by propositional
    world checking over all declared constants [a ∈ C] (or the non-trivial
    world [⊥ < ⊤] when [C = ∅]). *)
val satisfiable :
  LatticeDefs.poset -> ?state:state ->
  LatticeDefs.formula -> (exn, state) Aux.choice

val satisfiable_exn :
  LatticeDefs.poset -> ?state:state ->
  LatticeDefs.formula -> state

(** Exact propositional entailment under [D]. *)
val implies_leq :
  LatticeDefs.poset -> state -> LatticeDefs.term -> LatticeDefs.term -> bool

val implies_atom :
  LatticeDefs.poset -> state -> LatticeDefs.atom -> bool

val implies_cnj :
  LatticeDefs.poset -> state -> LatticeDefs.formula -> bool

(** Semantic equivalence of two lattice formulas under [poset] and optional
    [guard]. *)
val equiv_formula :
  LatticeDefs.poset -> ?guard:LatticeDefs.formula ->
  LatticeDefs.formula -> LatticeDefs.formula -> bool

(** Underlying inequalities stored in a state. *)
val state_formula : state -> LatticeDefs.formula

(** Merge mutual inequalities into equalities (oriented by [?bvs] and [?q])
    and prune redundant atoms under optional [guard]. *)
val collapse_atoms :
  ?bvs:Defs.VarSet.t -> ?q:Defs.quant_ops ->
  LatticeDefs.poset -> ?guard:LatticeDefs.formula ->
  LatticeDefs.formula -> LatticeDefs.formula

(** Split [edges] around variable [z] using the distributive-lattice identity
    [s(z) ≤ t(z) ⇔ s(⊥) ≤ t(⊤) ∧ s(⊥) ≤ t(⊥) ⊔ z ∧ s(⊤) ⊓ z ≤ t(⊤)]. *)
val split_edges_on_var :
  LatticeDefs.poset -> Defs.var_name ->
  (LatticeDefs.term * LatticeDefs.term * Defs.loc) list ->
  (LatticeDefs.term * LatticeDefs.term * Defs.loc) list
  * (LatticeDefs.term * LatticeDefs.term * Defs.loc) list
  * (LatticeDefs.term * LatticeDefs.term * Defs.loc) list

(** Equivalence-preserving existential projection: returns
    [(surviving_vars, formula)] equivalent to [∃vars. cnj]. Eliminates each
    variable in [vars] whenever an explicit definition [z = r] ([z ∉ fvs(r)])
    is found or its split bounds are pure lowers ([a ≤ z]) or pure uppers
    ([z ≤ d]), iterating to a fixpoint and retaining any variable whose bounds
    remain mixed. *)
val project_exists :
  LatticeDefs.poset -> vars:Defs.VarSet.t -> LatticeDefs.formula ->
  Defs.var_name list * LatticeDefs.formula

(** Explicit quantifier-free consequence extraction: runs full propositional
    resolution to eliminate all variables in [vars]. *)
val project_consequences :
  LatticeDefs.poset -> vars:Defs.VarSet.t -> LatticeDefs.formula ->
  LatticeDefs.formula
