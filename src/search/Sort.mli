(** Module signatures for non-term sorts, numeric primitives, and the term
    host (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** Raised or returned in [Aux.Left] by {!S.satisfiable} when a charged
    row-budget check exhausts its limit (distinct from [Terms.Contradiction]
    and unexpected runtime failures). *)
exception Charge_limit

(** [cell] includes the conclusions available under [premise]. Keep
    [premise] separate so simplification can preserve its guard. *)
type 'f negative = {
  cell : 'f;
  premise : 'f;
  loc : Defs.loc;
}

(** Context shared by sort stages in one host call. [any_negatives] includes
    original guards that another sort can already exclude. *)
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
  (** Applied to the type answer before the residuals of the branches are
      computed: {!Quantifier.t.settle_types}. *)
}

(** Uniform interface for a non-term constraint sort ([OrderSort],
    [LatticeSort], [NumSort]).

    Declares the twelve canonical operations decided in #349
    ([state], [satisfiable], [implies_cnj], [holds], [abductive_holds],
    [separate_subst], [simplify], [prune_redundant], [negation_elim],
    [abd], [disjelim], [converge]) plus conversion glue for folding over a
    list of sorts.

    Notes:
    - [abd] includes negative obligations. The standalone [negation_elim]
      operation is available to sorts that compute their separator separately.
    - [abd] takes the search settings because a sort's own abduction budgets
      (such as [Settings.t.order_abd_steps]) are settings, not facts about
      one call.
    - [?recover_caps] and [?suppliers] on [converge] are computed per pass and
      per postcondition inside the loop rather than static settings; order and
      lattice ignore them.
    - [?charge_label] on [satisfiable] lets arm reachability checks pass a
      traced row-cap budget through the fold; order and lattice ignore it. *)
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

  (** Sorted-domain satisfiability used when checking [assert false] clauses.
      For exact finite-domain sorts this equals
      [Aux.is_right (satisfiable f)]. For the numeric sort it adds a bounded
      integer-domain feasibility check and returns [true] conservatively on
      nonlinear constraints or row/point budget exhaustion. *)
  val satisfiable_sorted : formula -> bool

  (** Semantic equivalence for finite-domain sorts that support bounded-free
      fixpoint progress past [Settings.t.budget]. *)
  val finite_equiv : (formula -> formula -> bool) option

  (** Optional per-pass variable comparator cached across one [split] pass
      (used by the numeric sort to avoid re-ranking on every atom). *)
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

  (** Disjunction elimination over live source branches [(premise, conclusion)]
      indexed from [0]. Each region in the fourth result component is paired
      with its source branch index. One source branch may return several
      indexed regions, and the host forms the Cartesian product of regions
      with the same branch index across sorts in each sort's order; when the
      first sort's list is empty, the host seeds one empty formula per live
      branch before taking that product with each later sort. *)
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

(** Existentially packed sort module for folding over a list of sorts. *)
type packed =
  | Sort : (module S with type state = 's) -> packed

(** One sort paired with its current solver state. *)
type sort_state =
  | State : (module S with type state = 's) * 's -> sort_state

(** Combined multi-sort solver state replacing the old 4-tuple
    [(subst * NumS.state * OrderS.state * LatticeS.state)]. *)
type solver_state = {
  typ : Terms.subst;
  sorts : sort_state list;
}

(** Signature for the numeric primitives [NumSort.Make] takes from [NumLogic]. *)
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

(** Term-sort host interface used by the main loop. *)
module type HOST = sig
  type discard

  val no_discard : discard
  val is_empty_discard : discard -> bool

  (** Partition [more_discard] for [sort] and add it to [discard]. Returns
      [None] when nothing can be cut. *)
  val cut : Defs.sort -> Terms.formula -> discard -> (Defs.sort * discard) option

  (** Discards recorded for [sort], projected to {!Terms.formula} for generic
      finite-domain progress checks. *)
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

  (** Multi-sort disjunction elimination for one postcondition predicate.

      A branch whose result has an open type takes the type of the others. Its
      indices are dissociated: each becomes a fresh variable, for the next pass
      to relate to the answer. The first component of the result says whether
      any were. With [keep_indices], an index stays when all its variables are
      in scope at the predicate, and the first component is [false]. *)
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
