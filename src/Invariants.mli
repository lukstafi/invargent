(** Solving second-order i.e. formula variables for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)
val early_postcond_abd : bool ref
val timeout_count : int ref
val timeout_flag : bool ref
(** Allow pure-lattice fixpoint passes to continue past {!timeout_count}
    while visiting semantically new lattice states. Exposed for negative-control
    tests. *)
val pure_lattice_budget_bypass : bool ref
(** Iteration number reached by the most recent {!solve} call (0-based). *)
val last_solve_pass : int ref
val unfinished_postcond_flag : bool ref
val use_prior_discards : bool ref
(** If [true], do not use specific heuristic settings for definitions
    with assertions. Currently, when [false], {!NumS.reward_constrn}
    is set to [-1] for definitions with assertions. *)
val same_with_assertions : bool ref
(** Breakdown of steps through the main iteration to achieve
    convergence, counting from 0. The iteration:

    * [disj_step.(0)] is when inferring any postconditions starts,
    * [disj_step.(1)] is when inferring numerical postconditions starts,
    * [disj_step.(2)] is when using only non-rec branches ends,
    * [disj_step.(3)] is when second-phase abduction starts,
    * [disj_step.(4)] is when guessing in constraint generation ends,
    * [disj_step.(5)] is the first widening pass. A postcondition restart after
      that pass gets a longer window before widening resumes.
 *)
val disj_step : int array

type chi_subst = (int * (Defs.var_name list * Terms.formula)) list
val neg_constrns : bool ref
(** Sufficient test that every strategy satisfying the supplied clauses
    reaches the guard on some play of the prefix. *)
val forced_call_guard : Defs.quant_ops -> (Terms.formula * Terms.formula) list ->
  Terms.formula -> bool

val solve :
  ?check_only:Defs.loc list ->
  ?arms:Infer.arm_premise list ->
  ?on_unreachable_arm:(Defs.sort -> Defs.loc -> unit) ->
  ?written:(int * Terms.typ * Terms.formula) ->
  uses_pos_assertions:bool ->
  Defs.quant_ops -> (int * Defs.loc) list -> (int, int) Hashtbl.t ->
  (Terms.formula * Terms.formula) list ->
  Defs.quant_ops * Terms.formula * chi_subst

(** The message of the rejection when an [assert false] branch can be
    reached (#204). *)
val reachable_assert_msg : string

(** The message of the rejection when a real-code source arm's premise
    is unsatisfiable under the final answer (#205). *)
val unreachable_arm_msg : string

(** The message of the rejection when the final residual relates an
    index (a scheme parameter, a pattern-bound index, or an opened
    existential witness) to a hidden index by a min/max requirement that
    the current precondition and branch premises cannot cover. The
    search also tries an exact linear precondition when it can express
    the requirement in one owner's parameters (#7, #76, #93). *)
val hidden_extremum_msg : string
(** The message when a residual group holds more min/max atoms than the
    check enumerates: a budget stop, not a counterexample. *)
val hidden_extremum_budget_msg : string

(** Check hidden-index extrema in [residual] against the owning predicates'
    invariants in [sol] and already-instantiated positive branch clauses [brs]
    (containing no predicate variables [PredVarU] or [PredVarB]), as at the
    end of {!solve}. Each owner entry [(chi, b, params)] binds predicate
    identifier [chi] to anchor variable [b] and its owned parameters [params].
    Returns [None] when no group was replaced, or [Some replaced] when a
    fallback replacement succeeded and passed the joint recheck. *)
val check_hidden_extrema_clauses :
  Defs.quant_ops ->
  owners:(int * Defs.var_name * Defs.var_name list) list ->
  brs:(Terms.formula * Terms.formula) list ->
  chi_subst -> Terms.formula -> NumDefs.formula option

(** {2 Helpers shared with the rewritten-search adapters (#349)} *)

val is_solver_limit : exn -> bool
val is_solver_limit_with : Defs.solver_flags -> exn -> bool
val with_assertion_settings : uses_pos_assertions:bool -> (unit -> 'a) -> 'a

type discard_entry =
  (Defs.var_name list * Terms.subst,
   NumDefs.formula, OrderDefs.formula, LatticeDefs.formula, unit) Terms.sep_sorts

val empty_disc : discard_entry
val empty_dl : Abduction.discarded
val discard_of_sep :
  empty_disc:discard_entry -> Defs.sort -> Terms.sep_formula ->
  Defs.sort * discard_entry
val add_discard :
  Defs.sort -> discard_entry -> Abduction.discarded -> Abduction.discarded

type q_view

val make_q_view :
  op:Defs.quant_ops ->
  positive_b:(Defs.var_name -> bool) ->
  is_chiK:(int -> bool) ->
  add_b_vs_of:(Defs.var_name -> Terms.hvsubst -> unit) ->
  b_vs:(Defs.var_name, Defs.VarSet.t) Hashtbl.t ->
  b_qvs:(Defs.var_name, Defs.var_name list) Hashtbl.t ->
  b_renaming:(Defs.var_name, Terms.hvsubst) Hashtbl.t ->
  add_bchi:(Defs.var_name -> int -> posi:bool -> chiK:bool -> unit) ->
  chiK_anchor:(int, Defs.var_name) Hashtbl.t ->
  get_recbvs:(unit -> Defs.VarSet.t) ->
  param_renaming:(Defs.var_name -> bool) ->
  find_b:(int -> Defs.var_name list) ->
  find_b_of_v:(Defs.var_name -> Defs.var_name) ->
  find_chi:(Defs.var_name -> int) ->
  allbvs:Defs.VarSet.t ->
  allchi:Aux.Ints.t ->
  negbs:Defs.var_name list ->
  recover_escaping:(int, Terms.subst) Hashtbl.t ->
  q_view

type export = {
  owner : Defs.var_name;
  guard : NumDefs.formula;
  instantiated : NumDefs.formula;
  refusal : exn;
}

type extremum_check =
  | Covered of NumDefs.formula option
  | Export of export

val check_hidden_extrema_live :
  q_view ->
  can_export:bool ->
  written:(int * Terms.typ * Terms.formula) option ->
  brs:(bool * Terms.formula * Terms.formula) list ->
  rol:chi_subst -> sol:chi_subst ->
  Terms.formula -> extremum_check

val call_input_samples :
  q_view ->
  (bool * Terms.formula * Terms.formula) list ->
  (bool * Terms.formula * Terms.formula) list ->
  Terms.sep_formula list

val opens_result_at_caller :
  is_rec_exchi:(int -> bool) -> Terms.formula -> bool

val strengthen_guarded_callers :
  is_chiK:(int -> bool) ->
  (bool * Terms.formula * Terms.formula) list ->
  (bool * Terms.formula * Terms.formula) list option

val check_recursive_guards :
  q_view -> (int, unit) Hashtbl.t ->
  (bool * Terms.formula * Terms.formula) list -> int list -> unit

module For_tests : sig
  (** Register one negative invariant and expose its parameters and the
      legacy Split pass over a supplied abduction answer. *)
  val split_invariant :
    Defs.quant_ops -> owner:Defs.var_name -> params:Terms.hvsubst ->
    Defs.VarSet.t * (Terms.formula -> unit)
end
