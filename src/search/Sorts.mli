(** Cross-sort operations implemented as folds over a list of {!Sort.packed}
    modules (#349).

    The sort list order matters: [Num; Order; Lattice] matches the blamed-sort
    priority in [check_neg_clause] and the atom ordering in [simplify],
    [converge], and [separate_subst].

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

exception Inconsistent_proposal of Defs.sort * exn

(** Immutable snapshot of visited semantic states for finite-domain sorts
    (used by [pure_finite_progress]). *)
type finite_history

val empty_finite_history : finite_history

module Make (L : sig val sorts : Sort.packed list end) : sig
  val empty_state : Sort.solver_state

  val holds :
    ?cmps:(Defs.var_name -> Defs.var_name -> int) option list ->
    Quantifier.t -> avs:Defs.VarSet.t ->
    Sort.solver_state -> Terms.formula -> Sort.solver_state

  val extend : ?charge_label:string -> Sort.solver_state -> Terms.sep_formula -> Sort.solver_state

  (** Reject false premises and solve type equations under the state's substitution. *)
  val solve_premise : Quantifier.t -> Sort.solver_state -> Terms.formula -> Terms.sep_formula

  (** Check the remaining sorts of a solved premise. A bounded integer
      check that runs out of work leaves the premise potentially live. *)
  val satisfiable_sorted : Terms.sep_formula -> bool

  val satisfiable :
    ?charge_label:string ->
    Quantifier.t -> Sort.solver_state -> Terms.formula -> Sort.solver_state

  (** Replace the state of the sort matching [sort] with the state solved from
      [formula] (used when hidden-extrema checking replaces the numeric
      residual). *)
  val replace_sort :
    sort:Defs.sort -> Sort.solver_state -> Terms.formula -> Sort.solver_state

  val implies :
    Quantifier.t -> Sort.solver_state -> Terms.formula -> bool

  val abductive_holds :
    ?cmps:(Defs.var_name -> Defs.var_name -> int) option list ->
    Quantifier.t -> avs:Defs.VarSet.t -> bvs:Defs.VarSet.t ->
    Sort.solver_state -> Terms.formula ->
    Sort.solver_state * Terms.formula * Terms.formula

  val check_neg_clause :
    Quantifier.t -> Terms.formula -> Terms.formula * Defs.loc -> unit

  val separate_sep_subst :
    ?avoid:Defs.VarSet.t -> ?keep:Defs.VarSet.t -> ?bvs:Defs.VarSet.t ->
    ?keep_uni:bool -> ?keep_on_overflow:bool -> apply:bool ->
    Defs.quant_ops -> Terms.sep_formula ->
    Terms.subst * Terms.formula

  val separate_subst :
    ?avoid:Defs.VarSet.t -> ?keep:Defs.VarSet.t -> ?bvs:Defs.VarSet.t ->
    ?keep_uni:bool -> ?keep_on_overflow:bool -> apply:bool ->
    Defs.quant_ops -> Terms.formula ->
    Terms.subst * Terms.formula

  val split :
    ?rigid_params:Defs.VarSet.t ->
    bool -> avs:Defs.var_name list -> Terms.formula ->
    bvs:Defs.VarSet.t -> Quantifier.t ->
    Terms.formula * Terms.formula * (Defs.var_name * Terms.answer) list

  val simplify :
    Defs.quant_ops -> bvs:Defs.VarSet.t ->
    ?keepvs:Defs.VarSet.t -> ?guard:Terms.formula -> ?initstep:bool ->
    Terms.answer -> Terms.subst * (Defs.VarSet.t * Terms.formula)

  val converge :
    Defs.quant_ops ->
    occupied:Defs.VarSet.t -> fresh:Defs.VarSet.t -> initstep:bool ->
    ?guard:Terms.formula -> branches:Terms.formula list ->
    check_only:bool -> recover_caps:bool ->
    Terms.answer -> Terms.answer ->
    Terms.hvsubst * Terms.typ * Terms.answer

  (** Whether only finite-domain sorts ([S.finite_equiv = Some _]) still
      carry non-trivial work after non-finite sorts stabilized on this step. *)
  val is_pure_finite_step :
    enabled:bool ->
    dissoc_abdsj:bool ->
    dropped_from_sol:bool ->
    rol1:Terms.answer Problem.Pred.Map.t ->
    rol2:Terms.answer Problem.Pred.Map.t ->
    sol1:Terms.answer Problem.Pred.Map.t ->
    sol2:Terms.answer Problem.Pred.Map.t ->
    bool

  (** Whether [sort] is a finite-domain sort ([S.finite_equiv = Some _]) and
      [next] adds a discard formula not semantically equivalent to any element
      of [prev]. *)
  val has_new_finite_discard :
    sort:Defs.sort ->
    prev:Terms.formula list ->
    next:Terms.formula list ->
    bool

  (** Check whether finite-domain sorts (those with [S.finite_equiv = Some _])
      reached a semantically new state after non-finite sorts stabilized.
      Returns [(true, updated_history)] to continue past [Settings.t.budget],
      or [(false, history)] to stop. *)
  val pure_finite_progress :
    enabled:bool ->
    history:finite_history ->
    dissoc_abdsj:bool ->
    dropped_from_sol:bool ->
    rol1:Terms.answer Problem.Pred.Map.t ->
    rol2:Terms.answer Problem.Pred.Map.t ->
    sol1:Terms.answer Problem.Pred.Map.t ->
    sol2:Terms.answer Problem.Pred.Map.t ->
    sort_discards:(Defs.sort -> Terms.formula list) ->
    bool * finite_history
end
