(** Native numeric sort over {!Sort.S} and {!Sort.NUM} (#349).

    Every search-level numeric operation runs inside [invargent_search] over
    the stateless {!NumLogic} kernel, with formula-level satisfiability and
    implication routed through [Prim : Sort.NUM], an explicit {!NumEnv.t}
    environment thunk, and per-invocation {!NumEnv.ctx} flag ownership (R7).

    Two differences from the legacy numeric sort are intended:
    - Joint abduction stops report [sort = Num_sort] through
      [settings.on_joint_stop] (R1).
    - Integer-entailment hypotheses check normalized integrality via
      {!NumDefs.is_integral_atom} (R6).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** The message of the [NoAnswer] for a failed numeric abduction.
    {!SearchChecks.is_solver_limit} recognizes the failures that recorded an
    explicit budget stop. *)
val abduction_failed_msg : string

module type ENV = sig
  val env : unit -> NumEnv.t
end

module Make
    (Prim : Sort.NUM
       with type state = NumLogic.state
        and type size_limit = NumDefs.size_limit)
    (E : ENV) : sig
  include Sort.S
    with type atom = NumDefs.atom
     and type state = NumLogic.state

  (** Homogeneity-asserting conversion of numeric atoms and numeric [Eqty]
      equalities. Asserts every input atom has a numeric sort. *)
  val of_homogeneous : Terms.formula -> formula

  (** Transitive closure over numeric inequalities (used by solved-form tests). *)
  val transitive_cl : Defs.quant_ops -> formula -> formula

  (** Where the branches, given as premise and conclusion, contradict each
      other whatever the answer is, or [None] when that is not shown. An answer
      implies every conclusion that has no premise. It then implies each
      conclusion whose premise follows from those, and so on.

      With [arms_live], the contradiction is shown only for an answer that keeps
      reachable each branch that the search does not set aside. It can then use
      the premise of one such branch.

      A premise also holds when choosing the variables that only its branch
      binds makes it hold. These are universal variables of [q], other than the
      [params] that an answer can restrict. By default there are none.

      The location names exactly the calls that one contradiction needs. After
      [checks] satisfiability and implication checks the work stops. A
      contradiction found by then is still reported, but the location names no
      call unless each one was shown to be needed. Its [clash] has the places
      of the other requirements that the contradiction needs, and none when the
      work stopped before that was shown. The result is [dummy_loc] when the
      contradiction has no place in the program. *)
  val forced_clash :
    ?checks:int -> ?arms_live:bool -> ?q:Defs.quant_ops -> ?params:Defs.VarSet.t ->
    (formula * formula) list -> Defs.loc option

  (** Core branch-abduction engine (split, unsplit fallback, constant retry,
      kept-dead retry) returning the raw answer or [Terms.Suspect] alongside
      the invocation's diagnostic flags (used by numeric unit tests). *)
  val abd_core :
    settings:Settings.t ->
    Defs.quant_ops ->
    bvs:Defs.VarSet.t ->
    ?rigid_params:Defs.VarSet.t ->
    xbvs:(Problem.Pred.t * Defs.VarSet.t) list ->
    ?orig_ren:(Defs.var_name, Defs.var_name) Hashtbl.t ->
    upward_of:(Defs.var_name -> Defs.var_name -> bool) ->
    nonparam_vars:Defs.VarSet.t ->
    ?required:bool ->
    discard:formula list ->
    ?iter_no:int ->
    ?site:string ->
    ?round_int:bool ->
    (bool * (Problem.Pred.t * Terms.hvsubst) list * formula * formula) list ->
    ((Defs.var_name list * formula) * Defs.solver_flags, exn * Defs.solver_flags) result
end
