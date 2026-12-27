(** Term-equality candidates and the branch checks that admit them. *)

module Make (L : sig val sorts : Sort.packed list end) : sig
  val validate :
    Defs.quant_ops -> (Defs.VarSet.t * Sort.solver_state) list ->
    Defs.VarSet.t -> Defs.var_name -> Terms.typ -> Defs.loc ->
    (Defs.VarSet.t * Sort.solver_state) list

  val abd_typ :
    ?settle_types:(Terms.subst -> Terms.subst) ->
    Settings.t -> Defs.quant_ops -> bvs:Defs.VarSet.t -> dissociate:bool ->
    validation:(Defs.VarSet.t * Sort.solver_state) list ->
    neg_validate:(Defs.var_name list * Terms.subst -> int) ->
    discard:(Defs.var_name list * Terms.subst) list -> flags:Defs.solver_flags ref ->
    (Terms.sep_formula * Terms.subst) list ->
    Defs.VarSet.t * Terms.subst * Defs.var_name list * Terms.subst *
    (Terms.sep_formula * Terms.sep_formula) list
end
