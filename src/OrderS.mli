(** Closed-world order sort operations for InvarGenT.

    The five domain operations (satisfiability, implication, projection,
    abduction, and generalization) plus substitution separation,
    quantifier-aware checking, convergence, and single-term witness search.

    Satisfiability combines {!OrderClosure} with a total finite-domain
    search over the declared poset (plus implicit [⊥] and [⊤]).
    Implication stays with closure alone.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

val order_of : Terms.typ -> OrderDefs.term
val sort_formula : Terms.formula -> OrderDefs.formula
val formula_of_sort : OrderDefs.formula -> Terms.formula
val sort_of_assoc :
  (Defs.var_name * (Terms.typ * Defs.loc)) list -> OrderDefs.formula
val sort_of_subst : Terms.subst -> OrderDefs.formula

type state
val empty_state : state

val abd_timeout_count : int ref
val abd_fail_timeout_count : int ref
val abd_fail_flag : bool ref
val abd_timeout_flag : bool ref

(** {2 Satisfiability and implication} *)

(** Exact satisfiability: closure followed by finite-domain search over the
    declared poset (plus [⊥] and [⊤]). Passing [~search:false] runs closure
    only (used as a negative control in tests). *)
val satisfiable :
  ?poset:OrderDefs.poset -> ?search:bool -> ?state:state ->
  OrderDefs.formula -> (exn, state) Aux.choice

val satisfiable_exn :
  ?poset:OrderDefs.poset -> ?search:bool -> ?state:state ->
  OrderDefs.formula -> state

(** Pure closure implication (never invokes finite-domain search). *)
val implies_atom : ?poset:OrderDefs.poset -> state -> OrderDefs.atom -> bool
val implies_cnj : ?poset:OrderDefs.poset -> state -> OrderDefs.formula -> bool

(** Underlying closure inequalities and free variables stored in a state. *)
val state_formula : state -> OrderDefs.formula
val state_vars : state -> Defs.VarSet.t

(** Whether [st1] implies [st2] projected onto [keep_vars] (and constants).
    On a non-lattice poset, verifies hidden variables jointly via
    {!find_witness} over [keep_vars] and [state_vars st1]. *)
val implies_projected :
  ?poset:OrderDefs.poset -> keep_vars:Defs.VarSet.t ->
  state -> state -> bool

(** Whether extending [st1] with [cnj] to [st2] adds a constraint on a
    variable [r] satisfying [is_rigid] after existentially projecting
    variables [w] admitted by [can_elim r w]. Resolves prior [st1] local
    aliases (preferring rigid representatives over visible ones), projects
    fresh variables via closure edges between kept terms on lattice posets (or
    fresh-equality substitution on non-lattice posets), checks whether [st1]
    alone witnesses the new obligations, and otherwise partitions out atoms
    free of rigid and unaliased prior local variables before verifying the
    remainder by implication or {!find_witness}. *)
val specializes_rigid :
  ?poset:OrderDefs.poset ->
  is_rigid:(Defs.var_name -> bool) ->
  can_elim:(Defs.var_name -> Defs.var_name -> bool) ->
  state -> OrderDefs.formula -> state -> bool

(** Direct finite-domain search on a closed state (ignores the lattice fast
    path when [~force_search:true], for unit testing against brute force). *)
val has_finite_model :
  ?force_search:bool -> OrderDefs.poset -> OrderDefs.formula -> bool

(** {2 Quantifier-scoped checks for [Invariants.split]} *)

(** Incremental check whether [|= Q.A]. Raises [Terms.Contradiction]. *)
val holds :
  Defs.quant_ops -> Defs.VarSet.t -> state -> OrderDefs.formula -> state

(** Incremental check whether [|= Q.A], collecting derived atoms that
    constrain parameters in [bvs]. Raises [Terms.Contradiction] on hard
    quantifier violations outside [bvs]. *)
val abductive_holds :
  Defs.quant_ops -> bvs:Defs.VarSet.t ->
  state -> OrderDefs.formula -> state * OrderDefs.formula

(** {2 Projection, simplification, and substitution separation} *)

(** Extract legal variable substitutions from proved equalities in [cnj].
    Legality ([avoid], [keep], [keep_uni], [no_csts], quantifier order) is
    checked before orienting any equality so forbidden equalities remain in
    the returned residual formula. *)
val separate_subst :
  Defs.quant_ops ->
  ?avoid:Defs.VarSet.t ->
  ?keep_uni:bool ->
  ?no_csts:bool ->
  ?keep:Defs.VarSet.t ->
  ?bvs:Defs.VarSet.t ->
  apply:bool ->
  OrderDefs.formula ->
  Terms.subst * OrderDefs.term Defs.VarMap.t * OrderDefs.formula

(** Project out [vars] by closure followed by transitive reduction. *)
val project_exists :
  ?poset:OrderDefs.poset ->
  vars:Defs.VarSet.t -> OrderDefs.formula -> OrderDefs.formula

(** Eliminate [elimvs] and simplify [cnj] under optional [guard]. *)
val simplify :
  Defs.quant_ops ->
  ?keepvs:Defs.VarSet.t -> ?localvs:Defs.VarSet.t ->
  ?guard:OrderDefs.formula ->
  Defs.VarSet.t -> OrderDefs.formula ->
  Defs.var_name list * OrderDefs.formula

(** Remove tautologies and atoms entailed by [guard] plus the remaining
    atoms. *)
val prune_redundant :
  Defs.quant_ops ->
  ?localvs:Defs.VarSet.t -> ?guard:OrderDefs.formula ->
  initstep:bool ->
  OrderDefs.formula -> OrderDefs.formula

(** {2 Abduction and negative-clause elimination} *)

(** Infer weakest order atoms excluding live [assert false] guards while
    keeping every verification state in [verif_cns] satisfiable. *)
val negation_elim :
  Defs.quant_ops ->
  bvs:Defs.VarSet.t ->
  upward_of:(Defs.var_name -> Defs.var_name -> bool) ->
  verif_cns:state list ->
  ?base_ans:OrderDefs.formula ->
  (OrderDefs.formula * Defs.loc) list ->
  OrderDefs.formula

(** Joint abduction for order constraints across branches. Raises
    [Terms.Contradiction] on dead code or [Terms.Suspect] if no answer is
    found.

    Entry clears [abd_timeout_flag] and [abd_fail_flag], so flags left by an
    earlier call never reach the caller, even when no branch has a goal.
    A budget stop in the current call can set them: [abd_timeout_flag] when
    a branch's candidate search runs past [abd_timeout_count] steps, and
    [abd_fail_flag] when the search stops after [abd_fail_timeout_count]
    failed branches. When [Joint]'s failure probe finds no answer for a
    branch without reaching a budget, it restores [abd_timeout_flag] to its
    entry value, which is clear. Every other probe outcome restores the
    flags as they stood before the probe, so a timeout raised only inside a
    probe never reaches the caller. *)
val abd :
  Defs.quant_ops ->
  bvs:Defs.VarSet.t ->
  xbvs:(int * Defs.VarSet.t) list ->
  upward_of:(Defs.var_name -> Defs.var_name -> bool) ->
  nonparam_vars:Defs.VarSet.t ->
  discard:OrderDefs.formula list ->
  ?verif_cns:state list ->
  (bool * (int * Terms.hvsubst) list *
     OrderDefs.formula * OrderDefs.formula) list ->
  Defs.var_name list * OrderDefs.formula

(** {2 Generalization and convergence} *)

(** Intersect closure consequences across live branches over [preserve] and
    declared constants. Also returns one projected order formula per input
    branch (preserving branch order for pairing with numeric regions). *)
val disjelim :
  Defs.quant_ops ->
  target_vs:Defs.VarSet.t ->
  preserve:Defs.VarSet.t ->
  initstep:bool ->
  (OrderDefs.formula * OrderDefs.formula) list ->
  Defs.var_name list * OrderDefs.formula * OrderDefs.formula *
    OrderDefs.formula option list

(** Widen an old postcondition against a new one by retaining old atoms
    entailed by [guard @ new_cnj] under closure. *)
val converge :
  Defs.quant_ops ->
  ?localvs:Defs.VarSet.t -> ?guard:OrderDefs.formula ->
  initstep:bool ->
  OrderDefs.formula -> OrderDefs.formula -> OrderDefs.formula

(** {2 Single-term witness search} *)

(** Find a single legal order term (variable in [scope], declared constant,
    [⊥], or [⊤]) for each variable in [hidden] such that [premise] entails
    [req] under closure after substituting the witnesses. *)
val find_witness :
  ?poset:OrderDefs.poset ->
  premise:OrderDefs.formula ->
  scope:Defs.VarSet.t ->
  hidden:Defs.var_name list ->
  OrderDefs.formula ->
  (Defs.var_name * OrderDefs.term) list option
