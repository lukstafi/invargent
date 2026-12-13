(** Redundancy pruning, simplification, and widening for the native numeric
    sort ({!NumSort}, #349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

val atomic_impl :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  NumLogic.w_atom -> NumLogic.w_atom -> bool

val project :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  cmp_w:(NumLogic.w -> NumLogic.w -> int) ->
  NumLogic.ineqs -> NumLogic.w list -> NumLogic.ineqs

val strict_sat :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  cmp_w:(NumLogic.w -> NumLogic.w -> int) ->
  NumLogic.ineqs -> strict:NumLogic.w -> NumLogic.w list -> bool

val sorted_strict_sat :
  NumEnv.t ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  cmp_w:(NumLogic.w -> NumLogic.w -> int) ->
  NumLogic.ineqs -> strict:NumLogic.w -> NumLogic.w list -> bool

val keep_nonredund :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  cmp_w:(NumLogic.w -> NumLogic.w -> int) ->
  check:(NumLogic.ineqs -> strict:NumLogic.w -> NumLogic.w list -> bool) ->
  NumLogic.ineqs -> NumLogic.w list ->
  NumLogic.ineqs * NumLogic.w list * NumLogic.w list

val prune_redund :
  NumEnv.t ->
  ?allow_weakening:bool ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  cmp_w:(NumLogic.w -> NumLogic.w -> int) ->
  NumDefs.formula -> NumDefs.formula -> NumDefs.formula

val prune_redundant :
  NumEnv.t ->
  Defs.quant_ops ->
  ?allow_weakening:bool ->
  ?localvs:Defs.VarSet.t ->
  ?guard:NumDefs.formula ->
  initstep:bool ->
  NumDefs.formula -> NumDefs.formula

(** Variables in [last] pivot only after the other variables. [keepvs]
    controls which equations survive after the pivots have been chosen. *)
val simplify :
  NumEnv.t ->
  Defs.quant_ops ->
  ?keepvs:Defs.VarSet.t ->
  ?localvs:Defs.VarSet.t ->
  ?guard:NumDefs.formula ->
  ?last:Defs.VarSet.t ->
  Defs.VarSet.t -> NumDefs.formula ->
  Defs.var_name list * NumDefs.formula

val converge :
  NumEnv.t ->
  Defs.quant_ops ->
  ?recover_caps:bool ->
  ?localvs:Defs.VarSet.t ->
  ?guard:NumDefs.formula ->
  ?suppliers:(Defs.VarSet.t * NumDefs.formula list) ->
  initstep:bool ->
  NumDefs.formula -> NumDefs.formula -> NumDefs.formula
