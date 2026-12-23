(** Candidate generation, scoring, rotation, and projection helpers for the
    native numeric abduction search ({!NumSort}, #349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

type t_br_state =
  (int ref * int) * (int * Terms.hvsubst) list * NumLogic.state * NumLogic.state

type t_validation = (Defs.VarSet.t * t_br_state) list

exception Omit_trans

val implies_discard :
  NumEnv.t ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  cmp_w:(NumLogic.w -> NumLogic.w -> int) ->
  (Defs.var_name -> bool) ->
  bvs:Defs.VarSet.t ->
  NumLogic.state ->
  NumLogic.w list * NumLogic.w list * NumLogic.optis * NumLogic.suboptis ->
  bool

val taut : NumLogic.w_atom -> bool

val fvs_sep_w_formula :
  NumLogic.w list * NumLogic.w list * NumLogic.optis * NumLogic.suboptis ->
  Defs.VarSet.t

val split_w_atom :
  NumLogic.w_atom ->
  NumLogic.w list * NumLogic.w list * NumLogic.optis * NumLogic.suboptis

val trans_w_atom :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  NumLogic.w -> NumLogic.w_atom -> NumLogic.w_atom

val complete_ineqs :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  NumLogic.ineqs ->
  (NumLogic.mon, NumLogic.affine * NumLogic.affine) Hashtbl.t

val revert_uni :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  cmp_w:(NumLogic.w -> NumLogic.w -> int) ->
  uni_v:(Defs.var_name -> bool) ->
  bvs:Defs.VarSet.t ->
  ?rigid_params:Defs.VarSet.t ->
  nonparam_vars:Defs.VarSet.t ->
  NumLogic.w list -> NumLogic.w_subst

val revert_cst :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  (Defs.var_name -> Defs.var_name -> Defs.var_scope) ->
  (Defs.var_name -> bool) ->
  NumLogic.w list -> NumLogic.w list

val abd_cands :
  NumEnv.t ->
  spend_first:(unit -> unit) ->
  spend_candidate:(unit -> unit) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  qcmp_v:(Defs.var_name -> Defs.var_name -> Defs.var_scope) ->
  cmp_w:(NumLogic.w -> NumLogic.w -> int) ->
  uni_v:(Defs.var_name -> bool) ->
  orig_ren:(Defs.var_name, Defs.var_name) Hashtbl.t ->
  upward_of:(Defs.var_name -> Defs.var_name -> bool) ->
  bvs:Defs.VarSet.t ->
  ?rigid_params:Defs.VarSet.t ->
  ?rigid_implied:(NumLogic.w_atom -> bool) ->
  nonparam_vars:Defs.VarSet.t ->
  discard_ineqs:NumLogic.WSet.t ->
  eqs_acc0:NumLogic.w_subst ->
  ineqs_acc0:NumLogic.ineqs ->
  optis_acc:NumLogic.optis ->
  suboptis_acc:NumLogic.suboptis ->
  b_ineqs:NumLogic.ineqs ->
  bh_ineqs:(NumLogic.mon, NumLogic.affine * NumLogic.affine) Hashtbl.t ->
  d_ineqn:NumLogic.w list ->
  d_ineqs:(NumLogic.mon, NumLogic.affine * NumLogic.affine) Hashtbl.t ->
  NumLogic.w ->
  (bool *
   (NumLogic.state * NumLogic.w list * NumLogic.w list * NumLogic.w list *
    NumLogic.w_atom list) *
   NumLogic.w) list

val rename_w :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  Terms.hvsubst -> NumLogic.w -> NumLogic.w

val rename_w_atom :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  Terms.hvsubst -> NumLogic.w_atom -> NumLogic.w_atom

val local_split :
  cmp_v:(Defs.var_name -> Defs.var_name -> Defs.var_scope) ->
  bvs:Defs.VarSet.t ->
  xbvs:(int * Defs.VarSet.t) list ->
  NumLogic.w list -> NumLogic.w list -> NumLogic.optis -> NumLogic.suboptis ->
  (int * (NumLogic.w list * NumLogic.w list * NumLogic.optis * NumLogic.suboptis)) list

val subst_chi :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  (int * (NumLogic.w list * NumLogic.w list * NumLogic.optis * NumLogic.suboptis)) list ->
  (int * Terms.hvsubst) list ->
  NumLogic.w list * NumLogic.w list * NumLogic.optis * NumLogic.suboptis

val validate_incr :
  NumEnv.ctx ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  cmp_w:(NumLogic.w -> NumLogic.w -> int) ->
  (Defs.var_name -> bool) ->
  bvs:Defs.VarSet.t ->
  xbvs:(int * Defs.VarSet.t) list ->
  t_validation -> NumLogic.w_atom -> t_validation

val sample_rotations :
  spend_first:(unit -> unit) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  NumLogic.w_subst list -> NumLogic.w_subst -> NumLogic.w list -> NumLogic.WSet.t

val projected_goal_bounds :
  NumEnv.t ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  hidden:(Defs.var_name -> bool) ->
  eqn:NumLogic.w list -> ineqn:NumLogic.w list ->
  NumLogic.w -> NumLogic.w list

val try_projected_subopti :
  NumEnv.t ->
  spend_first:(unit -> unit) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  qcmp_v:(Defs.var_name -> Defs.var_name -> Defs.var_scope) ->
  uni_v:(Defs.var_name -> bool) ->
  bvs:Defs.VarSet.t ->
  eqs_acc0:NumLogic.w_subst ->
  d_eqn':NumLogic.w list ->
  d_ineqn':NumLogic.w list ->
  try_trans_a:(NumLogic.w_atom -> unit) ->
  NumLogic.w * NumLogic.w -> bool

(** Additional linear bounds obtained by rounding scaled hidden witnesses
    and eliminating visible variables using the index from {!complete_ineqs}. *)
val complete_hidden_witness_bounds :
  spend_first:(unit -> unit) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  hidden_witness:(Defs.var_name -> bool) ->
  d_ineqs:(NumLogic.mon, NumLogic.affine * NumLogic.affine) Hashtbl.t ->
  NumLogic.ineqs -> NumLogic.w list

val joint_sample_rotations :
  NumEnv.t ->
  spend_first:(unit -> unit) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  NumLogic.w_subst list -> NumLogic.w_subst -> NumLogic.w list -> NumLogic.WSet.t
