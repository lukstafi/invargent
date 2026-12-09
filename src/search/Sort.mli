(** Module signatures for non-term sorts, kept numeric primitives, the term
    host, and legacy numeric checks (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** Raised or returned in [Aux.Left] by {!S.satisfiable} when a charged
    row-budget check exhausts its limit (distinct from [Terms.Contradiction]
    and unexpected runtime failures). *)
exception Charge_limit

(** Uniform interface for a non-term constraint sort ([OrderS], [LatticeS],
    [NumS]).

    Declares the twelve canonical operations decided in #349
    ([state], [satisfiable], [implies_cnj], [holds], [abductive_holds],
    [separate_subst], [simplify], [prune_redundant], [negation_elim],
    [abd], [disjelim], [converge]) plus conversion glue for folding over a
    list of sorts.

    Notes:
    - [negation_elim], [abd], and [disjelim] are checked against the three
      sort adapters now and have no caller in the loop until the term host
      is ported.
    - [?recover_caps] and [?suppliers] on [converge] are computed per pass and
      per postcondition inside the loop rather than static settings; order and
      lattice ignore them.
    - [?charge_label] on [satisfiable] lets arm reachability checks pass a
      traced row-cap budget through the fold; order and lattice ignore it. *)
module type S = sig
  val sort : Defs.sort
  val handles_sort : Defs.sort -> bool

  type atom
  type formula = atom list
  type state

  val empty_state : state
  val part : Terms.sep_formula -> formula
  val sort_formula : Terms.formula -> formula
  val formula_of_sort : formula -> Terms.formula
  val hvsubst_formula : Terms.hvsubst -> formula -> formula

  (** Exact sorted-domain satisfiability used when checking [assert false]
      clauses (adds the integer-domain check for the numeric sort; equals
      [Aux.is_right (satisfiable f)] for exact sorts). *)
  val satisfiable_sorted : formula -> bool

  (** Semantic equivalence for finite-domain sorts that support bounded-free
      fixpoint progress past [Settings.t.budget]. *)
  val finite_equiv : (formula -> formula -> bool) option

  (** Optional per-pass variable comparator cached across one [split] pass
      (used by the numeric sort to avoid re-ranking on every atom). *)
  val make_cmp : Defs.quant_ops -> (Defs.var_name -> Defs.var_name -> int) option

  val satisfiable :
    ?charge_label:string -> ?state:state -> formula -> (exn, state) Aux.choice

  val implies_cnj : state -> formula -> bool

  val holds :
    ?cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
    Defs.quant_ops -> Defs.VarSet.t -> state -> formula -> state

  val abductive_holds :
    ?cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
    Defs.quant_ops -> bvs:Defs.VarSet.t -> state -> formula -> state * formula

  val separate_subst :
    Defs.quant_ops ->
    ?avoid:Defs.VarSet.t ->
    ?keep_uni:bool ->
    ?no_csts:bool ->
    ?keep:Defs.VarSet.t ->
    ?bvs:Defs.VarSet.t ->
    apply:bool ->
    formula ->
    Terms.subst * formula

  val simplify :
    Defs.quant_ops ->
    ?keepvs:Defs.VarSet.t -> ?localvs:Defs.VarSet.t ->
    ?guard:formula ->
    Defs.VarSet.t -> formula ->
    Defs.var_name list * formula

  val prune_redundant :
    Defs.quant_ops ->
    ?localvs:Defs.VarSet.t -> ?guard:formula ->
    initstep:bool ->
    formula -> formula

  val negation_elim :
    Defs.quant_ops ->
    bvs:Defs.VarSet.t ->
    upward_of:(Defs.var_name -> Defs.var_name -> bool) ->
    verif_cns:state list ->
    (formula * Defs.loc) list ->
    formula

  val abd :
    Defs.quant_ops ->
    bvs:Defs.VarSet.t ->
    xbvs:(Problem.Pred.t * Defs.VarSet.t) list ->
    upward_of:(Defs.var_name -> Defs.var_name -> bool) ->
    nonparam_vars:Defs.VarSet.t ->
    discard:formula list ->
    verif_cns:state list ->
    (bool * (Problem.Pred.t * Terms.hvsubst) list * formula * formula) list ->
    ((Defs.var_name list * formula) * Defs.solver_flags,
     exn * Defs.solver_flags) result

  val disjelim :
    Defs.quant_ops ->
    ?previous:formula ->
    target_vs:Defs.VarSet.t ->
    preserve:Defs.VarSet.t ->
    bvs:Defs.VarSet.t ->
    param_bvs:Defs.VarSet.t ->
    guess:bool ->
    initstep:bool ->
    (formula * formula) list ->
    Defs.var_name list * formula * formula * (int * formula) list

  val converge :
    Defs.quant_ops ->
    ?recover_caps:bool ->
    ?localvs:Defs.VarSet.t -> ?guard:formula ->
    ?suppliers:(Defs.VarSet.t * formula list) ->
    initstep:bool ->
    formula -> formula -> formula
end

(** Existentially packed sort module for folding over a list of sorts. *)
type packed =
  | Sort : (module S with type state = 's) -> packed

(** One sort paired with its current solver state. *)
type sort_state =
  | State : (module S with type state = 's) * 's -> sort_state

(** Combined multi-sort solver state replacing the old 4-tuple
    [(subst * NumS.state * OrderS.state * LatticeS.state)]. *)
type solver_state = {
  typ : Terms.subst;
  sorts : sort_state list;
}

(** Signature for the three kept numeric primitives, matched directly by [NumS]
    as it stands with no wrapper. *)
module type NUM = sig
  type state
  val empty_state : state
  exception Projection_limit
  exception Nonlinear_elimination

  val satisfiable :
    ?max_rows:int -> ?round_int:bool -> ?state:state ->
    NumDefs.formula -> (exn, state) Aux.choice

  val implies_cnj :
    ?max_rows:int -> ?round_int:bool ->
    state -> NumDefs.formula -> bool

  val project_exists :
    ?max_rows:int -> ?round_int:bool -> ?exact:bool ->
    vars:Defs.VarSet.t -> NumDefs.formula -> NumDefs.formula list
end

(** Term-sort host interface used by the main loop. *)
module type HOST = sig
  type discard

  val no_discard : discard
  val is_empty_discard : discard -> bool

  (** Partition [more_discard] for [sort] and add it to [discard]. Returns
      [None] when nothing can be cut. *)
  val cut : Defs.sort -> Terms.formula -> discard -> (Defs.sort * discard) option

  (** Discards recorded for [sort], projected to {!Terms.formula} for generic
      finite-domain progress checks. *)
  val sort_discards : Defs.sort -> discard -> Terms.formula list

  (** Whether [exn] with diagnostic [flags] is an explicit solver budget stop. *)
  val is_solver_limit : Defs.solver_flags -> exn -> bool

  (** Build the allowlist of written fractional numeric atoms from the original
      branches (#313) so inferred fractional bounds are not rounded by the
      integer pre-check. *)
  val allow_fractional : Problem.raw_branch list -> (NumDefs.atom -> bool)

  (** Multi-sort abduction. [round] is passed solely for the legacy [Abduction]
      adapter; both [Ok] and [Error] return explicit {!Defs.solver_flags}. *)
  val abd :
    Defs.quant_ops ->
    bvs:Defs.VarSet.t ->
    xbvs:(Problem.Pred.t * Defs.VarSet.t) list ->
    orig_ren:(Defs.var_name, Defs.var_name) Hashtbl.t ->
    b_of_v:(Defs.var_name -> Defs.var_name) ->
    upward_of:(Defs.var_name -> Defs.var_name -> bool) ->
    nonparam_vars:Defs.VarSet.t ->
    allow_fractional:(NumDefs.atom -> bool) ->
    round:int ->
    trace_site:string ->
    recover_caller:bool ->
    discard:discard ->
    Problem.abd_branch list ->
    (Terms.formula * Defs.loc) list ->
    ((Defs.VarSet.t * Terms.subst * Terms.answer) * Defs.solver_flags,
     Problem.failure) result

  (** Multi-sort disjunction elimination for one postcondition predicate. *)
  val disjelim :
    Defs.quant_ops ->
    ?previous_type:Terms.typ ->
    previous:Terms.formula ->
    bvs:Defs.VarSet.t ->
    param_bvs:Defs.VarSet.t ->
    up_of_anchor:(Defs.var_name -> bool) ->
    do_num:bool ->
    guess:bool ->
    initstep:bool ->
    residuum:Terms.formula ->
    (Terms.formula * Terms.formula) list ->
    (bool * Terms.formula * Terms.answer * Terms.formula list,
     Problem.failure) result
end

(** Legacy numeric checks kept outside {!HOST} so {!HOST} outlives them once
    the numeric sort is rewritten. Both receive the live {!Quantifier.t} so
    updates to [b_vs] and [b_renaming] stay visible to post-convergence checks. *)
module type LEGACY = sig
  val check_recursive_guards :
    Quantifier.t -> (int, unit) Hashtbl.t ->
    Problem.raw_branch list -> Problem.Pred.t list -> unit

  val check_hidden_extrema :
    Quantifier.t ->
    written:Problem.written_contract option ->
    brs:Problem.raw_branch list ->
    rol:Terms.answer Problem.Pred.Map.t ->
    sol:Terms.answer Problem.Pred.Map.t ->
    residual:Terms.formula ->
    Terms.formula option
end
