(** Driver-level replays ([call_inputs], [guardless_callers],
    [export_precondition], [integer_parameters], [plain_arms],
    [linked_packages], and the
    [-keep_assert_false] earlier-guard-schedule retry) over the rewritten search loop (#349, #963).

    Lives outside [invargent_search], keeping solver diagnostic flags as data
    until the final exit write.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** Native replay solve over {!SearchWiring.Native_sorts} and
    {!SearchWiring.Host}. When [settings] is omitted, snapshots current globals
    via {!SearchWiring.settings_of_globals} and enables one fallback retry with
    {!SearchWiring.earlier_guard_schedule} if a reachable-assertion refusal
    occurs with active search negatives, and another with
    {!SearchWiring.linked_packages} if a pass missed the parameters of a
    package that an arm opens. A search that failed after it tried parameters
    for the indices of arms, or whose answer could not be resumed, is repeated
    without them first. An explicit [settings] is authoritative with no
    fallback. Wraps the full replay sequence in
    {!SearchConfig.with_assertion_settings}, invokes the selected settings'
    begin/end observers once, commits existential packages to
    {!Terms.val-sigma} on success, and syncs {!Defs.solver_flags} and
    {!SearchConfig.last_solve_pass} once on exit. *)
val solve :
  ?settings:Invargent_search.Settings.t ->
  ?check_only:Defs.loc list ->
  ?arms:Infer.arm_premise list ->
  ?on_unreachable_arm:(Defs.sort -> Defs.loc -> unit) ->
  ?written:(int * Terms.typ * Terms.formula) ->
  ?rigid_params:Defs.VarSet.t ->
  ?rigid_inhabs:(Terms.formula * Terms.formula * Terms.formula * Defs.loc) list ->
  uses_pos_assertions:bool ->
  Defs.quant_ops -> (int * Defs.loc) list -> (int, int) Hashtbl.t ->
  (Terms.formula * Terms.formula) list ->
  Defs.quant_ops * Terms.formula * (int * Terms.answer) list

(** Guard-hole abduction and complement-checking callback backed by
    {!Invargent_search.GuardAbd} and {!SearchWiring.num_env} (#432). *)
val guard_solver : Infer.guard_solver

module For_tests : sig
  module Search_impl : sig
    type session
    type state
    type converged
    type descent = {
      d_phase : Invargent_search.Phase.t;
      d_seen_finite_states : Invargent_search.Sorts.finite_history;
    }
    type run_outcome =
      | Run_ok of converged
      | Backtrack of Invargent_search.Problem.failure * descent
      | Abort of Invargent_search.Problem.failure * descent

    val converged_flags : converged -> Defs.solver_flags

    val prepare :
      settings:Invargent_search.Settings.t ->
      check_only:Defs.loc list ->
      arms:Invargent_search.Problem.arm_premise list ->
      ?on_unreachable_arm:(Defs.sort -> Defs.loc -> unit) ->
      ?written:Invargent_search.Problem.written_contract ->
      ?rigid_params:Defs.VarSet.t ->
      ?rigid_inhabs:(Terms.formula * Terms.formula * Terms.formula * Defs.loc) list ->
      Defs.quant_ops ->
      (int * Defs.loc) list ->
      (int, int) Hashtbl.t ->
      (Terms.formula * Terms.formula) list ->
      session

    val run :
      session ->
      ?branches:Invargent_search.Problem.raw_branch list ->
      ?call_inputs:Terms.sep_formula list ->
      unit ->
      run_outcome
  end

  val preserving_reachable_assert :
    get_round:(unit -> int) ->
    set_round:(int -> unit) ->
    is_limit:(exn -> bool) ->
    Search_impl.run_outcome ->
    (unit -> Search_impl.run_outcome) ->
    Search_impl.run_outcome

  val keeping :
    orig:Search_impl.run_outcome ->
    (unit -> Search_impl.run_outcome) ->
    Search_impl.run_outcome

  val route_call_inputs :
    Search_impl.run_outcome ->
    on_replay:(Invargent_search.Problem.failure -> 'a) ->
    on_passthrough:(Search_impl.run_outcome -> 'a) ->
    'a

  val solve_with_earlier_guard :
    settings:Invargent_search.Settings.t ->
    earlier_guard_settings:Invargent_search.Settings.t option ->
    ?plain_arms_settings:Invargent_search.Settings.t ->
    ?linked_packages_settings:Invargent_search.Settings.t ->
    ?check_only:Defs.loc list ->
    ?arms:Infer.arm_premise list ->
    ?on_unreachable_arm:(Defs.sort -> Defs.loc -> unit) ->
    ?written:(int * Terms.typ * Terms.formula) ->
    ?rigid_params:Defs.VarSet.t ->
    ?rigid_inhabs:(Terms.formula * Terms.formula * Terms.formula * Defs.loc) list ->
    uses_pos_assertions:bool ->
    Defs.quant_ops -> (int * Defs.loc) list -> (int, int) Hashtbl.t ->
    (Terms.formula * Terms.formula) list ->
    Defs.quant_ops * Terms.formula * (int * Terms.answer) list
end
