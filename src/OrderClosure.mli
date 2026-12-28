(** Located transitive-closure kernel and reusable [≤]/[=] closure engine.

    This module sits below [Terms] in the dependency graph and has no
    dependency on [Terms], so both the closed-world order sort (#28) and
    the distributive lattice sort (#26) can build on it directly.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

(** Located Floyd-Warshall reachability closure: combines source locations
    along derived paths with {!Defs.loc_union}. *)
val transitive_cl : ('a * 'a * Defs.loc) list -> ('a * 'a, Defs.loc) Hashtbl.t

(** Shared declared-poset core (name interning, reflexive-transitive closure,
    and cycle detection) reused by {!OrderDefs} and {!LatticeDefs}. *)
module StrMap : Map.S with type key = string

type poset_core = {
  elements : string array;
  index : int StrMap.t;
  leq : bool array array;
  (** Dense matrix of size [k + 2]: [0] is bottom, [1..k] are declared
      elements in declaration order, and [k + 1] is top. *)
  chains : string list list;
}

(** Build or extend a declared poset from comma-separated chains of element
    names. Preserves IDs [1..k_old] from [prev] when extending. Returns
    [Error msg] if distinct declared elements form a cycle. *)
val build_poset_core :
  ?prev:poset_core -> kind:string -> string list list ->
  (poset_core, string) result

(** Term signature required by the generic [≤]/[=] closure engine. *)
module type TERM = sig
  type t
  type poset

  val compare : t -> t -> int
  val bot : t
  val top : t
  val is_const : poset -> t -> int option
  val const_leq : poset -> int -> int -> bool
  val const_of_id : poset -> int -> t
  val const_count : poset -> int
  val describe : t -> string
end

module Make (T : TERM) : sig
  (** An immutable closed [≤] relation over terms and declared constants. *)
  type state

  val empty : T.poset -> state
  val poset : state -> T.poset
  val nodes : state -> T.t list
  val edges : state -> (T.t * T.t * Defs.loc) list

  (** Extend [state] (default [empty poset]) with directed [≤] edges and
      close under reflexivity, transitivity, extrema, and the declared
      constant order. Returns [Error (msg, loc)] if closure derives
      [c1 ≤ c2] for constants with [not (const_leq poset c1 c2)]. *)
  val close :
    ?state:state -> T.poset -> (T.t * T.t * Defs.loc) list ->
    (state, string * Defs.loc) result

  (** Whether [state] entails [u ≤ v] under closure (including reflexivity,
      [⊥ ≤ _], [_ ≤ ⊤], constant order, and constants not mentioned in
      [state]). *)
  val implies_leq : state -> T.t -> T.t -> bool

  (** Whether [state] entails [u = v] (mutual [≤]) under closure. *)
  val implies_eq : state -> T.t -> T.t -> bool

  (** Source location justifying [u ≤ v] in [state], or [Defs.dummy_loc]. *)
  val edge_loc : state -> T.t -> T.t -> Defs.loc

  (** Partition the nodes of [state] into mutual-[≤] equivalence classes,
      deterministically sorted by [T.compare]. *)
  val equiv_classes : state -> T.t list list

  (** Project [state] onto the terms satisfying [keep] (plus declared
      constants and extrema). Returns [(eqs, leqs)] where [eqs] gives
      representative equalities within each kept class and [leqs] is a
      transitively reduced set of non-tautological inequalities over the
      representatives and constants, optionally simplified under [guard]. *)
  val project :
    keep:(T.t -> bool) ->
    ?guard:state ->
    ?choose_rep:(T.t list -> T.t) ->
    state ->
    (T.t * T.t * Defs.loc) list * (T.t * T.t * Defs.loc) list

  (** Prune any edge [(u, v, loc)] from [edges] that is already entailed
      by [guard] together with the remaining edges. *)
  val prune_edges :
    ?guard:state -> T.poset ->
    (T.t * T.t * Defs.loc) list ->
    (T.t * T.t * Defs.loc) list
end

(** Rigid variables and locals connected to them through shared atoms.
    A kept visible variable may constrain both sides independently, so it
    stops a path. Supply the dependencies without transitive shortcuts. *)
val restricted_vars :
  rigid:Defs.VarSet.t ->
  is_local:(Defs.var_name -> bool) ->
  fvs:('a -> Defs.VarSet.t) -> 'a list -> Defs.VarSet.t

(** Generate and rank single-atom candidate inequalities [(u, v)] for an
    unentailed goal [(a, b)] under an entailment relation [implies_leq].

    A candidate [(u, v)] derives [a ≤ b] under the premise when
    [implies_leq a u] and [implies_leq v b]. Candidates are ranked by:
    avoiding new extrema, minimizing existentials outside [bvs], avoiding
    [nonparam_vars], preferring equality-preserving goal rewrites
    ([strict_jumps = 0]) over strict inequality jumps ([a < u] or [v < b]),
    minimizing universals ([uni_v]) outside [bvs], exact matches, extrema
    count, term kind, weakness ([consts_above]/[consts_below] with
    [exact_weak_bonus] for exact non-constant goal endpoints), term size, and
    term comparison.

    Shared by [OrderSort] and [LatticeSort] so both sorts apply one ranking. *)
val rank_goal_candidates :
  ?normalize:('t -> 't) ->
  uni_v:(Defs.var_name -> bool) ->
  bvs:Defs.VarSet.t ->
  nonparam_vars:Defs.VarSet.t ->
  fvs:('t -> Defs.VarSet.t) ->
  is_ext:('t -> bool) ->
  term_size:('t -> int) ->
  consts_above:('t -> int) ->
  consts_below:('t -> int) ->
  exact_weak_bonus:int ->
  implies_leq:('t -> 't -> bool) ->
  scope_ok:('t -> 't -> bool) ->
  is_taut:('t -> 't -> bool) ->
  pool:'t list ->
  't * 't ->
  ('t * 't) list
