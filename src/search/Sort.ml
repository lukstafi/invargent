(** Module signatures for non-term sorts, numeric primitives, and the term
    host (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

exception Charge_limit

type 'f negative = {
  cell : 'f;
  premise : 'f;
  loc : Defs.loc;
}

type abd_call = {
  bvs : Defs.VarSet.t;
  rigid_params : Defs.VarSet.t;
  under_contract : bool;
  (** A written type is rigid. It can be so without [rigid_params]. *)
  xbvs : (Problem.Pred.t * Defs.VarSet.t) list;
  orig_ren : (Defs.var_name, Defs.var_name) Hashtbl.t;
  b_of_v : Defs.var_name -> Defs.var_name;
  upward_of : Defs.var_name -> Defs.var_name -> bool;
  nonparam_vars : Defs.VarSet.t;
  allow_fractional : NumDefs.atom -> bool;
  round : int;
  trace_site : string;
  recover_caller : bool;
  dissociate : bool;
  any_negatives : bool;
  neg_before_abd : bool;
  settle_types : Terms.subst -> Terms.subst;
}

module type S = sig
  val sort : Defs.sort
  (** Check premises before solving the conclusion and report dead source branches. *)
  val check_premise : bool
  val handles_sort : Defs.sort -> bool

  type atom
  type formula = atom list
  type state

  val empty_state : state
  val part : Terms.sep_formula -> formula
  val sort_formula : Terms.formula -> formula
  (** Project a mixed formula, converting both boxed atoms and same-sort equalities. *)
  val project : Terms.formula -> formula
  val solved_form : Defs.quant_ops -> keep:Defs.VarSet.t -> bvs:Defs.VarSet.t ->
    formula -> Terms.subst * formula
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

  val negation_elim :
    Defs.quant_ops ->
    bvs:Defs.VarSet.t ->
    upward_of:(Defs.var_name -> Defs.var_name -> bool) ->
    verif_cns:state list ->
    (formula * Defs.loc) list ->
    formula

  val abd :
    settings:Settings.t ->
    Defs.quant_ops -> abd_call -> discard:formula list ->
    negatives:formula negative list ->
    (bool * (Problem.Pred.t * Terms.hvsubst) list * formula * formula) list ->
    ((Defs.var_name list * formula) * Defs.solver_flags,
     exn * Defs.solver_flags) result

  val disjelim :
    Defs.quant_ops ->
    ?previous:formula ->
    target_vs:Defs.VarSet.t ->
    preserve:Defs.VarSet.t ->
    bvs:Defs.VarSet.t ->
    param_bvs:Defs.VarSet.t ->
    guess:bool ->
    initstep:bool ->
    (formula * formula) list ->
    (Defs.var_name list * formula * formula * (int * formula) list,
     exn * Defs.solver_flags) result

  val converge :
    Defs.quant_ops ->
    ?recover_caps:bool ->
    ?localvs:Defs.VarSet.t -> ?guard:formula ->
    ?suppliers:(Defs.VarSet.t * formula list) ->
    initstep:bool ->
    formula -> formula -> formula
end

type packed =
  | Sort : (module S with type state = 's) -> packed

type sort_state =
  | State : (module S with type state = 's) * 's -> sort_state

type solver_state = {
  typ : Terms.subst;
  sorts : sort_state list;
}

module type NUM = sig
  type state
  val empty_state : state
  type size_limit
  exception Projection_limit of size_limit
  exception Nonlinear_elimination

  val satisfiable :
    ?max_rows:int -> ?round_int:bool -> ?state:state ->
    NumDefs.formula -> (exn, state) Aux.choice

  val implies_cnj :
    ?max_rows:int -> ?round_int:bool ->
    state -> NumDefs.formula -> bool

  val project_exists :
    ?max_rows:int -> ?round_int:bool -> ?exact:bool ->
    vars:Defs.VarSet.t -> NumDefs.formula -> NumDefs.formula list
end

module type HOST = sig
  type discard

  val no_discard : discard
  val is_empty_discard : discard -> bool
  val cut : Defs.sort -> Terms.formula -> discard -> (Defs.sort * discard) option
  val sort_discards : Defs.sort -> discard -> Terms.formula list
  val abd :
    settings:Settings.t -> sort_negatives:bool ->
    call_inputs:Terms.sep_formula list ->
    Defs.quant_ops -> abd_call ->
    discard:discard ->
    Problem.abd_branch list ->
    Terms.formula negative list ->
    ((Defs.VarSet.t * Terms.subst * Terms.answer) * Defs.solver_flags,
     exn * Defs.solver_flags) result

  val disjelim :
    settings:Settings.t -> Defs.quant_ops ->
    ?previous_type:Terms.typ ->
    previous:Terms.formula ->
    bvs:Defs.VarSet.t ->
    param_bvs:Defs.VarSet.t ->
    up_of_anchor:(Defs.var_name -> bool) ->
    do_num:bool ->
    guess:bool ->
    initstep:bool ->
    ?keep_indices:bool ->
    residuum:Terms.formula ->
    (Terms.formula * Terms.formula) list ->
    (bool * Terms.formula * Terms.answer * Terms.formula list,
     exn * Defs.solver_flags) result
end
