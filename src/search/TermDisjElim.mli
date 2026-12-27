(** Term anti-unification and index-sort generalization across live branches. *)

(** Each first-sort region keeps its original branch index through later splits. *)
val join_regions : int -> (int * 'a list) list list -> 'a list list

module Make (L : sig val sorts : Sort.packed list end) : sig
  val disjelim :
    settings:Settings.t -> Defs.quant_ops ->
    ?previous_type:Terms.typ ->
    previous:Terms.formula ->
    bvs:Defs.VarSet.t ->
    param_bvs:Defs.VarSet.t ->
    up_of_anchor:(Defs.var_name -> bool) ->
    do_num:bool ->
    guess:bool ->
    initstep:bool ->
    ?keep_indices:bool ->
    residuum:Terms.formula ->
    (Terms.formula * Terms.formula) list ->
    (bool * Terms.formula * Terms.answer * Terms.formula list,
     exn * Defs.solver_flags) result
end
