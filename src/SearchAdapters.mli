(** Adapters plugging the existing index sort solvers and legacy numeric
    checks into {!Invargent_search} (#349).

    Lives outside [invargent_search] (in [invargent_driver]) so the new search
    library stays independent of [invargent_old_search] and its global flags.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

module Num_sort : Invargent_search.Sort.S
  with type atom = NumDefs.atom
   and type state = NumS.state

(** Snapshot live numeric settings, fit modes, guard budget hooks, strategy
    switches, and trace observers into {!Invargent_search.NumEnv.t}. *)
val num_env : unit -> Invargent_search.NumEnv.t

(** The native numeric core, disjunction elimination, and negative-synthesis
    operations installed in {!Sort_list} (PRs c1–c2). *)
module Native_num_core : module type of
  Invargent_search.NumSort.Make_core (NumLogic) (struct let env = num_env end)

(** The hybrid numeric sort installed in {!Sort_list} until c3: native core,
    [disjelim], and [negation_elim] wrapped by the [INVARGENT_NUM_SHADOW=1]
    comparator, with [abd] still delegating to {!Num_sort}. *)
module Hybrid_num_sort : Invargent_search.Sort.S
  with type atom = NumDefs.atom
   and type state = NumLogic.state

(** Compare two solver states or residual formulas using the shadow comparator's
    exact structural equality, raising [Failure] on any difference. *)
val check_shadow_state : NumLogic.state -> NumLogic.state -> unit
val check_shadow_formula : NumDefs.formula -> NumDefs.formula -> unit

(** The old order sort behind {!Invargent_search.Sort.S}. Not installed:
    the tests compare the new library's order sort with it. *)
module Order_sort : Invargent_search.Sort.S
  with type atom = OrderDefs.atom
   and type state = OrderS.state

(** The old lattice sort behind {!Invargent_search.Sort.S}. Not installed:
    the tests compare the new library's lattice sort with it. *)
module Lattice_sort : Invargent_search.Sort.S
  with type atom = LatticeDefs.atom
   and type state = LatticeS.state

(** The sorts the new search runs, in the order [Num; Order; Lattice]. The
    numeric entry runs {!Invargent_search.NumSort.Make_core} for the core
    operations, [disjelim], and [negation_elim] (with [abd] still delegating to
    {!Num_sort} until c3); the order and lattice entries are
    {!Invargent_search.OrderSort} and {!Invargent_search.LatticeSort} over
    their declared posets. *)
module Sort_list : sig
  val sorts : Invargent_search.Sort.packed list
end

val sorts : Invargent_search.Sort.packed list

module Host : Invargent_search.Sort.HOST

module Legacy : Invargent_search.Sort.LEGACY
  with type proposal = Invariants.export

val live_view : Invargent_search.Quantifier.t -> Invariants.q_view
val raw_branches :
  Invargent_search.Problem.raw_branch list ->
  (bool * Terms.formula * Terms.formula) list
val chi_subst_of_map :
  Terms.answer Invargent_search.Problem.Pred.Map.t -> Invariants.chi_subst

(** Snapshot existing CLI and test references into an immutable
    {!Invargent_search.Settings.t} record. *)
val settings_of_globals : unit -> Invargent_search.Settings.t
