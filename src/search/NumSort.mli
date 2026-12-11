(** Native numeric sort over {!Sort.S} and {!Sort.NUM} (#349).

    PR c1 delivers the core operations ([satisfiable], [satisfiable_sorted],
    [implies_cnj], [holds], [abductive_holds], [separate_subst],
    [solved_form], [simplify], [prune_redundant], [converge]) in {!Make_core},
    routing formula-level satisfiability and implication through [Prim :
    Sort.NUM]. Disjunction elimination, negative synthesis, and abduction
    follow in c2 and c3.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

module type ENV = sig
  val env : unit -> NumEnv.t
end

module Make_core
    (Prim : Sort.NUM
       with type state = NumLogic.state
        and type size_limit = NumDefs.size_limit)
    (E : ENV) : sig
  val sort : Defs.sort
  val check_premise : bool
  val handles_sort : Defs.sort -> bool

  type atom = NumDefs.atom
  type formula = atom list
  type state = NumLogic.state

  val empty_state : state
  val part : Terms.sep_formula -> formula

  (** Filter boxed numeric atoms from a mixed formula. *)
  val sort_formula : Terms.formula -> formula

  (** Homogeneity-asserting conversion of numeric atoms and numeric [Eqty]
      equalities. Asserts every input atom has a numeric sort. *)
  val of_homogeneous : Terms.formula -> formula

  (** Filter a mixed formula by {!handles_sort} and convert both boxed atoms
      and numeric [Eqty] equalities via {!of_homogeneous}. *)
  val project : Terms.formula -> formula

  val formula_of_sort : formula -> Terms.formula
  val hvsubst_formula : Terms.hvsubst -> formula -> formula
  val satisfiable_sorted : formula -> bool
  val finite_equiv : (formula -> formula -> bool) option
  val make_cmp : Defs.quant_ops -> (Defs.var_name -> Defs.var_name -> int) option

  val satisfiable :
    ?charge_label:string -> ?state:state -> formula -> (exn, state) Aux.choice
  val implies_cnj : state -> formula -> bool

  val holds :
    ?cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
    Defs.quant_ops -> Defs.VarSet.t -> state -> formula -> state

  val abductive_holds :
    ?cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
    Defs.quant_ops -> bvs:Defs.VarSet.t -> state -> formula -> state * formula

  val separate_subst :
    Defs.quant_ops ->
    ?avoid:Defs.VarSet.t ->
    ?keep_uni:bool ->
    ?no_csts:bool ->
    ?keep:Defs.VarSet.t ->
    ?bvs:Defs.VarSet.t ->
    apply:bool ->
    formula ->
    Terms.subst * formula

  val transitive_cl : Defs.quant_ops -> formula -> formula

  val solved_form :
    Defs.quant_ops -> keep:Defs.VarSet.t -> bvs:Defs.VarSet.t ->
    formula -> Terms.subst * formula

  val simplify :
    Defs.quant_ops ->
    ?keepvs:Defs.VarSet.t -> ?localvs:Defs.VarSet.t ->
    ?guard:formula ->
    Defs.VarSet.t -> formula ->
    Defs.var_name list * formula

  val prune_redundant :
    Defs.quant_ops ->
    ?localvs:Defs.VarSet.t -> ?guard:formula ->
    initstep:bool ->
    formula -> formula

  val converge :
    Defs.quant_ops ->
    ?recover_caps:bool ->
    ?localvs:Defs.VarSet.t -> ?guard:formula ->
    ?suppliers:(Defs.VarSet.t * formula list) ->
    initstep:bool ->
    formula -> formula -> formula
end
