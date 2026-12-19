(** Stateless decision kernel and equality-orientation helper for the
    open-world distributive lattice sort (#349).

    Shared by [LatticeSort] and [Infer] inside [invargent_shared].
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

(** Return the decomposed input edges stored in the state as inequalities. *)
val state_formula : state -> LatticeDefs.formula

(** Merge mutual inequalities into equalities (oriented by [?bvs] and [?q])
    and prune redundant atoms under optional [guard]. With [canonical_eqs],
    link each class of mutually reachable atomic terms to one representative
    before pruning. Equalities to extrema use the nontrivial inequality.
    Leave this off when individual links determine scope or ownership. *)
val collapse_atoms :
  ?bvs:Defs.VarSet.t -> ?q:Defs.quant_ops -> ?canonical_eqs:bool ->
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

(** Resolve the lower and upper bounds from {!split_edges_on_var} and
    include the edges that do not mention the variable. Each directed
    pair occurs once with the union of its source locations. *)
val resolve_var_edges :
  LatticeDefs.poset ->
  (LatticeDefs.term * LatticeDefs.term * Defs.loc) list ->
  (LatticeDefs.term * LatticeDefs.term * Defs.loc) list ->
  (LatticeDefs.term * LatticeDefs.term * Defs.loc) list ->
  (LatticeDefs.term * LatticeDefs.term * Defs.loc) list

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

val lattice_of : Terms.typ -> LatticeDefs.term
val typ_of_lattice : LatticeDefs.term -> Terms.typ
val sort_formula : Terms.formula -> LatticeDefs.formula
val formula_of_sort : LatticeDefs.formula -> Terms.formula
val sort_of_assoc :
  (Defs.var_name * (Terms.typ * Defs.loc)) list -> LatticeDefs.formula
val sort_of_subst : Terms.subst -> LatticeDefs.formula

(** Extract legal variable substitutions (atomic or compound) from proved
    equalities in [cnj], keeping forbidden equalities in the residual. *)
val separate_subst :
  LatticeDefs.poset ->
  Defs.quant_ops ->
  ?avoid:Defs.VarSet.t ->
  ?keep_uni:bool ->
  ?no_csts:bool ->
  ?keep:Defs.VarSet.t ->
  ?bvs:Defs.VarSet.t ->
  apply:bool ->
  LatticeDefs.formula ->
  Terms.subst * LatticeDefs.term Defs.VarMap.t * LatticeDefs.formula

(** Sorted, duplicate-free list of all lattice subterms occurring in [phi]. *)
val subterms_of_formula : LatticeDefs.formula -> LatticeDefs.term list

val default_witness_pool_limit : int
val default_witness_search_steps : int

(** Find a lattice term (built from variables in [scope], declared constants,
    [⊥], [⊤], [⊔], and [⊓]) for each variable in [hidden] such that [premise]
    propositionally entails [req] after substituting the witnesses.
    With [hidden = []], returns [Some []] without checking implication. Calls
    [on_pool_size 0] at entry and [on_pool_size n] as closure expands. *)
val find_witness :
  ?pool_limit:int ->
  ?search_steps:int ->
  ?on_pool_size:(int -> unit) ->
  LatticeDefs.poset ->
  premise:LatticeDefs.formula ->
  scope:Defs.VarSet.t ->
  hidden:Defs.var_name list ->
  LatticeDefs.formula ->
  (Defs.var_name * LatticeDefs.term) list option

val state_vars : state -> Defs.VarSet.t

val implies_projected :
  ?find_witness:(LatticeDefs.poset ->
    premise:LatticeDefs.formula ->
    scope:Defs.VarSet.t ->
    hidden:Defs.var_name list ->
    LatticeDefs.formula ->
    (Defs.var_name * LatticeDefs.term) list option) ->
  LatticeDefs.poset -> keep_vars:Defs.VarSet.t ->
  state -> state -> bool

(** Return whether the body step constrains an opened rigid witness beyond
    the incoming state and the body's visible obligations.

    For each rigid, [can_elim] identifies its local variables. Substitute
    incoming equal aliases, then walk the decomposed incoming edges from the
    rigids and their visible aliases to find restricted locals. An obligation
    on a visible alias itself stays visible. Replace fresh locals that the
    body equates to restricted variables before projecting the fresh locals.

    First check for witnesses under the incoming facts alone. If that fails,
    add the body's visible obligations and check the remaining obligations.
    Fresh locals shared with the visible obligations are kept in the second
    check. With no hidden locals left, a witness check is entailment. *)
val specializes_rigid :
  ?find_witness:(LatticeDefs.poset ->
    premise:LatticeDefs.formula ->
    scope:Defs.VarSet.t ->
    hidden:Defs.var_name list ->
    LatticeDefs.formula ->
    (Defs.var_name * LatticeDefs.term) list option) ->
  LatticeDefs.poset ->
  is_rigid:(Defs.var_name -> bool) ->
  can_elim:(Defs.var_name -> Defs.var_name -> bool) ->
  state -> LatticeDefs.formula -> state -> bool
