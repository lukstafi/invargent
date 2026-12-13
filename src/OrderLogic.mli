(** Stateless closed-world finite partial-order decision kernel (#349).

    Shared by [OrderSort], [Infer], and [Contract] inside
    [invargent_shared]. Every entry point takes the declared poset explicitly
    and allocates no top-level mutable state.

    Satisfiability combines {!OrderClosure} with a total finite-domain
    search over the declared poset (plus implicit [⊥] and [⊤]).
    Implication and single-term witness search stay with closure alone.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

val order_of : Terms.typ -> OrderDefs.term
val typ_of_order : OrderDefs.term -> Terms.typ
val sort_formula : Terms.formula -> OrderDefs.formula
val formula_of_sort : OrderDefs.formula -> Terms.formula
val sort_of_assoc :
  (Defs.var_name * (Terms.typ * Defs.loc)) list -> OrderDefs.formula
val sort_of_subst : Terms.subst -> OrderDefs.formula

module Cl : module type of OrderClosure.Make (struct
    type t = OrderDefs.term
    type poset = OrderDefs.poset

    let compare = Stdlib.compare
    let bot = OrderDefs.Bot
    let top = OrderDefs.Top
    let is_const = OrderDefs.poset_term_const_id
    let const_leq = OrderDefs.poset_leq_id
    let const_of_id = OrderDefs.poset_term_of_id
    let const_count = OrderDefs.poset_size
    let describe t = Format.asprintf "%a" OrderDefs.pr_term t
  end)

type state =
  | Empty
  | Closed of Cl.state

val empty_state : state

val edges_of_formula :
  OrderDefs.formula -> (OrderDefs.term * OrderDefs.term * Defs.loc) list
val atoms_of_eqs_leqs :
  (OrderDefs.term * OrderDefs.term * Defs.loc) list ->
  (OrderDefs.term * OrderDefs.term * Defs.loc) list ->
  OrderDefs.formula
val formula_loc : OrderDefs.formula -> Defs.loc
val dedup_formula : OrderDefs.formula -> OrderDefs.formula

val model_exists : ?force_search:bool -> OrderDefs.poset -> Cl.state -> bool

val has_finite_model :
  ?force_search:bool -> OrderDefs.poset -> OrderDefs.formula -> bool

val satisfiable :
  OrderDefs.poset -> ?search:bool -> ?state:state ->
  OrderDefs.formula -> (exn, state) Aux.choice

val satisfiable_exn :
  OrderDefs.poset -> ?search:bool -> ?state:state ->
  OrderDefs.formula -> state

val implies_atom : OrderDefs.poset -> state -> OrderDefs.atom -> bool
val implies_cnj : OrderDefs.poset -> state -> OrderDefs.formula -> bool

val separate_subst :
  OrderDefs.poset ->
  Defs.quant_ops ->
  ?avoid:Defs.VarSet.t ->
  ?keep_uni:bool ->
  ?no_csts:bool ->
  ?keep:Defs.VarSet.t ->
  ?bvs:Defs.VarSet.t ->
  apply:bool ->
  OrderDefs.formula ->
  Terms.subst * OrderDefs.term Defs.VarMap.t * OrderDefs.formula

val project_exists :
  OrderDefs.poset ->
  vars:Defs.VarSet.t -> OrderDefs.formula -> OrderDefs.formula

(** Find an order term for each variable in [hidden] so that [premise]
    implies the requirement after substitution. With [hidden = []],
    returns [Some []] without checking implication. *)
val find_witness :
  OrderDefs.poset ->
  premise:OrderDefs.formula ->
  scope:Defs.VarSet.t ->
  hidden:Defs.var_name list ->
  OrderDefs.formula ->
  (Defs.var_name * OrderDefs.term) list option

(** Return the state's closure edges as inequalities, including derived edges. *)
val state_formula : state -> OrderDefs.formula
val state_vars : state -> Defs.VarSet.t

val implies_projected :
  ?poset:OrderDefs.poset -> keep_vars:Defs.VarSet.t ->
  state -> state -> bool

(** Return whether the body step constrains an opened rigid witness beyond
    the incoming state and the body's visible obligations.

    For each rigid, [can_elim] identifies its local variables. Substitute
    incoming equal aliases, then walk the incoming links from the rigids to
    find restricted locals. Ignore closure shortcuts through a kept visible
    variable unless it aliases a rigid. Replace fresh locals that the body
    equates to restricted variables before projecting the fresh locals.

    First check for witnesses under the incoming facts alone. If that fails,
    add the body's visible obligations and check again. On a poset that is
    a lattice, projection reduces these checks to entailment. Otherwise a
    witness shared by visible and restricted obligations may need to be
    chosen again under the visible consequences. *)
val specializes_rigid :
  ?poset:OrderDefs.poset ->
  is_rigid:(Defs.var_name -> bool) ->
  can_elim:(Defs.var_name -> Defs.var_name -> bool) ->
  state -> OrderDefs.formula -> state -> bool
