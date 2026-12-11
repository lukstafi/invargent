(** Disjunction elimination and convex-hull generalization for the native
    numeric sort ({!NumSort}, #349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

val w_complexity2 : Defs.VarSet.t -> NumLogic.w -> Big_int.big_int

val intersect_equations :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  NumLogic.w list -> NumLogic.w_subst -> NumLogic.w list

val disjelim_indexed :
  NumEnv.t ->
  Defs.quant_ops ->
  ?previous:NumDefs.formula ->
  target_vs:Defs.VarSet.t ->
  preserve:Defs.VarSet.t ->
  bvs:Defs.VarSet.t ->
  param_bvs:Defs.VarSet.t ->
  guess:bool ->
  initstep:bool ->
  (NumDefs.formula * NumDefs.formula) list ->
  Defs.var_name list * NumDefs.formula * NumDefs.formula * (int * NumDefs.formula) list
