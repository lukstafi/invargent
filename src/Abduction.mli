(** Abduction for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)

(** [more_general=true] might produce a more general answer but is too
    costly; default [false]. *)
val more_general : bool ref
(** [richer_answers=true] produces answers in more cases because it tries
    answers with redundant atoms first, but can produce answers that
    are not most general. Default [false]. *)
val richer_answers : bool ref
(** [revert_cst=true] tries replacing constants by variables in the
    initial candidates for abduction answer, given corresponding
    equations in the premise. Default [true]. *)
val revert_cst : bool ref
val timeout_count : int ref
val fail_timeout_count : int ref
val no_alien_prem : bool ref
(** [no_num_abduction=true] does not perform numerical
    abduction. Default [false]. *)
val no_num_abduction : bool ref
(** [guess_eqs_nonvar=true] means the only guess equations [x=y] tried
    are for [x=s], [y=t] in either the premise or conclusion of
    abduction problem where neither [s] nor [t] are variables.
    Default [true]. *)
val guess_eqs_nonvar : bool ref
(** [prefer_guess=true] tries to guess equality-between-parameters
    before considering other candidate abduction answer atoms.
    Default [false]. *)
val prefer_guess : bool ref
(** [neg_before_abd=false] moves numerical negation elimination till
    after numerical abduction, with possibly better determination of
    negative facts, but worse availability of the negative
    facts. Default [true]. *)
val neg_before_abd : bool ref
(** When to start running negation elimination. Default [1] --
    coinciding with the start of numerical abduction. *)
val num_neg_since : int ref

val abd_fail_flag : bool ref
val abd_timeout_flag : bool ref

type t_validation =
  (Defs.VarSet.t * (Terms.subst * NumS.state * OrderS.state * LatticeS.state)) list

val abd_simple :
  Defs.quant_ops ->
  ?without_quant:unit ->
  obvs:Defs.VarSet.t ->
  bvs:Defs.VarSet.t ->
  dissociate:bool ->
  validation:t_validation ->
  neg_validate:((Defs.var_name list * Terms.subst) -> int) ->
  discard:((Defs.var_name list * Terms.subst) list) ->
  int ->
  Defs.var_name list * Terms.subst ->
  Terms.sep_formula * Terms.subst ->
  ((Defs.VarSet.t * (Defs.var_name list * Terms.subst)) * t_validation) option
val abd_typ :
  Defs.quant_ops ->
  bvs:Defs.VarSet.t ->
  ?dissociate:bool ->
  validation:t_validation ->
  neg_validate:((Defs.var_name list * Terms.subst) -> int) ->
  discard:((Defs.var_name list * Terms.subst) list) ->
  (Terms.sep_formula * Terms.subst) list ->
  Defs.VarSet.t * Terms.subst *        (* alien_eqs *)
  Defs.var_name list * Terms.subst *
    (Terms.sep_formula * Terms.sep_formula) list

type discarded =
  ((Defs.var_name list * Terms.subst) list,
   NumDefs.formula list, OrderDefs.formula list, LatticeDefs.formula list, unit) Terms.sep_sorts
(** Whether a numeric equality or inequality atom uses only integral
    coefficients and constants. *)
val is_integral_num_atom : NumDefs.atom -> bool
(** Solve the numeric obligations after term abduction has exposed alien equations. *)
val abd_num :
  Defs.quant_ops -> bvs:Defs.VarSet.t -> xbvs:(int * Defs.VarSet.t) list ->
  ?orig_ren:(Defs.var_name, Defs.var_name) Hashtbl.t ->
  ?b_of_v:(Defs.var_name -> Defs.var_name) ->
  upward_of:(Defs.var_name -> Defs.var_name -> bool) -> nonparam_vars:Defs.VarSet.t ->
  iter_no:int -> ?trace_site:string -> recover_caller:bool ->
  allow_fractional:(NumDefs.atom -> bool) -> dissociate:bool -> neg_before_abd:bool -> any_negatives:bool ->
  discard:NumDefs.formula list -> negatives:(NumDefs.formula * Defs.loc) list ->
  (bool * (int * Terms.hvsubst) list * NumDefs.formula * NumDefs.formula) list ->
  Defs.var_name list * NumDefs.formula

(** Raises [Contradiction] if constraints are contradictory and
    [NoAnswer] when no answer can be found. Returns candidate
    parameters [cand_bvs], alien subterm substitution [alien_eqs] and
    the answer. When [allow_fractional] is provided, pre-abduction integer
    entailment admits non-integral hypothesis atoms only when it holds. *)
val abd :
  Defs.quant_ops ->
  bvs:Defs.VarSet.t ->
  xbvs:(int * Defs.VarSet.t) list ->
  ?orig_ren:((Defs.var_name, Defs.var_name) Hashtbl.t) ->
  ?b_of_v:(Defs.var_name -> Defs.var_name) ->
  upward_of:(Defs.var_name -> Defs.var_name -> bool) ->
  nonparam_vars:Defs.VarSet.t ->
  ?iter_no:int ->
  ?trace_site:string ->
  ?recover_caller:bool ->
  ?call_inputs:Terms.sep_formula list ->
  ?allow_fractional:(NumDefs.atom -> bool) ->
  discard:discarded ->
  (bool * (int * Terms.hvsubst) list *
     Terms.formula * Terms.formula) list ->
  (Terms.formula * Defs.loc) list ->
  Defs.VarSet.t * Terms.subst *
  (Defs.var_name list * Terms.formula)
