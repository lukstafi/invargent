(** Multi-branch numeric abduction, branch validation, caller-bound recovery,
    and discarded-case verification for the native numeric sort
    ({!NumSort}, #349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

val abd_branches :
  NumEnv.ctx ->
  on_joint_stop:(JointAbd.stop -> unit) ->
  ?discard_dead:bool ->
  round_int:bool ->
  kept_dead:bool ref ->
  kept_dead_budget:(int * int) option ref ->
  split:bool ref ->
  (NumDefs.formula -> NumLogic.w_subst) ->
  Defs.quant_ops ->
  bvs:Defs.VarSet.t ->
  ?rigid_params:Defs.VarSet.t ->
  ?rigid_implied:(NumLogic.w_atom -> bool) ->
  xbvs:(int * Defs.VarSet.t) list ->
  orig_ren:(Defs.var_name, Defs.var_name) Hashtbl.t ->
  upward_of:(Defs.var_name -> Defs.var_name -> bool) ->
  nonparam_vars:Defs.VarSet.t ->
  discard:NumDefs.formula list ->
  ?caller_checks:(NumDefs.formula * NumDefs.formula) list ->
  (bool * (int * Terms.hvsubst) list * NumDefs.formula * NumDefs.formula) list ->
  Defs.var_name list * NumDefs.formula
