(** Adapters plugging the existing index sort solvers and legacy numeric
    checks into {!Invargent_search} (#349).

    Lives outside [invargent_search] (in [invargent_driver]) so the new search
    library stays independent of [invargent_old_search] and its global flags.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

module Num_sort : Invargent_search.Sort.S
  with type atom = NumDefs.atom
   and type state = NumS.state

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
    order and lattice entries are {!Invargent_search.OrderSort} and
    {!Invargent_search.LatticeSort} over their declared posets. *)
val sorts : Invargent_search.Sort.packed list

module Host : Invargent_search.Sort.HOST

module Legacy : Invargent_search.Sort.LEGACY

(** Snapshot existing CLI and test references into an immutable
    {!Invargent_search.Settings.t} record. *)
val settings_of_globals : unit -> Invargent_search.Settings.t

(** Entry point matching {!Invariants.solve}, using the rewritten search loop.
    When [settings] is omitted, reads current settings via
    {!settings_of_globals}. Commits existential packages to {!Terms.val-sigma} on
    success and syncs {!Defs.solver_flags} and {!Invariants.last_solve_pass}
    on both success and failure. *)
val solve :
  ?settings:Invargent_search.Settings.t ->
  ?check_only:Defs.loc list ->
  ?arms:Infer.arm_premise list ->
  ?on_unreachable_arm:(Defs.sort -> Defs.loc -> unit) ->
  ?written:(int * Terms.typ * Terms.formula) ->
  uses_pos_assertions:bool ->
  Defs.quant_ops -> (int * Defs.loc) list -> (int, int) Hashtbl.t ->
  (Terms.formula * Terms.formula) list ->
  Defs.quant_ops * Terms.formula * Invariants.chi_subst
