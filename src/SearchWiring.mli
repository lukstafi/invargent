(** Native runtime wiring for {!Invargent_search} (#349).

    Lives in [invargent_driver] above [invargent_search], connecting runtime
    configuration, guard budgets, and trace observers to the pure search.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** Snapshot live numeric settings, fit modes, guard budget hooks, strategy
    switches, and trace observers into {!Invargent_search.NumEnv.t}. *)
val num_env : unit -> Invargent_search.NumEnv.t

(** Native numeric sort over {!NumLogic} and {!num_env}. *)
module Native_num_sort : module type of
  Invargent_search.NumSort.Make (NumLogic) (struct let env = num_env end)

(** Native order sort over {!OrderDefs.current_order}. *)
module Native_order_sort : module type of
  Invargent_search.OrderSort.Make (struct let poset = OrderDefs.current_order end)

(** Native lattice sort over {!LatticeDefs.current_lattice}. *)
module Native_lattice_sort : module type of
  Invargent_search.LatticeSort.Make (struct let poset = LatticeDefs.current_lattice end)

(** The native sorts in the load-bearing order [Num; Order; Lattice]. *)
module Native_sorts : sig
  val sorts : Invargent_search.Sort.packed list
end

val native_sorts : Invargent_search.Sort.packed list

module Phantom_family : sig
  val phantom_family : Terms.cns_name -> Terms.cns_name list
end

module Host : Invargent_search.Sort.HOST

(** Snapshot existing CLI and test references into an immutable
    {!Invargent_search.Settings.t} record. *)
val settings_of_globals : unit -> Invargent_search.Settings.t

(** When [-keep_assert_false] delayed [sort_negatives_after] by one pass,
    return the settings with the undelayed schedule
    ([!SearchConfig.num_neg_since]) for retrying after a reachable-assertion
    refusal. Returns [None] when the delay is inactive or
    [settings.sort_negatives_after] does not match it. *)
val earlier_guard_schedule :
  Invargent_search.Settings.t -> Invargent_search.Settings.t option

(** The settings for retrying after a pass missed the parameters of a package
    that an arm opens (#1355). *)
val linked_packages : Invargent_search.Settings.t -> Invargent_search.Settings.t
