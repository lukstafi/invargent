(** Single-branch numeric abduction search and hidden-witness completion for
    the native numeric sort ({!NumSort}, #349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

type accu =
  NumLogic.state * NumLogic.optis * NumLogic.suboptis * Aux.Ints.t

type branch =
  int *
  (NumLogic.suboptis *
   (NumLogic.w list * NumLogic.w list) *
   (NumLogic.w list * NumLogic.w list * NumLogic.optis * NumLogic.suboptis))

val abd_simple :
  NumEnv.ctx ->
  deadcode_unsat:(branch -> bool) ->
  round_int:bool ->
  samples:NumLogic.w_subst list ->
  shared_br_vars:Defs.VarSet.t ->
  qcmp_v:(Defs.var_name -> Defs.var_name -> Defs.var_scope) ->
  cmp_w:(NumLogic.w -> NumLogic.w -> int) ->
  orig_ren:(Defs.var_name, Defs.var_name) Hashtbl.t ->
  upward_of:(Defs.var_name -> Defs.var_name -> bool) ->
  (Defs.var_name -> Defs.var_name -> int) ->
  (Defs.var_name -> bool) ->
  bvs:Defs.VarSet.t ->
  ?rigid_params:Defs.VarSet.t ->
  ?rigid_implied:(NumLogic.w_atom -> bool) ->
  xbvs:(int * Defs.VarSet.t) list ->
  nonparam_vars:Defs.VarSet.t ->
  branch_source_extrema:(int * NumLogic.w list * NumLogic.w_subst * (NumLogic.w * NumLogic.w) list) list ->
  discard:(NumLogic.w list * NumLogic.w list * NumLogic.optis * NumLogic.suboptis) list ->
  validation:NumCands.t_validation ->
  validate:(Defs.VarSet.t -> NumLogic.state -> unit) ->
  int ->
  accu ->
  branch ->
  (accu, NumCands.t_validation) JointAbd.attempt
