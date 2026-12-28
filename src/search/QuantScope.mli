(** Quantifier-prefix ownership and scope checks shared by the finite sorts
    ({!OrderSort} and {!LatticeSort}) (#349, #385).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** The three outcomes of the quantifier check for one derived consequence. *)
type ownership =
  | Unchecked  (** No maximal variable is universal. *)
  | Permitted  (** Every maximal universal belongs to the permitted set. *)
  | Refused    (** At least one maximal universal lies outside the permitted set. *)

(** [later q v w]: [w] lies [Right_of] [v] in the prefix, or it ties with [v]
    and [v] encloses it. A match arm can open an index in the same block as the
    parameter that the index bounds (#1356). *)
val later : Defs.quant_ops -> Defs.var_name -> Defs.var_name -> bool

(** Classify the free variables [vs] of a derived consequence against
    [permitted].

    A variable of [vs] is maximal when no other variable of [vs] is {!later}.
    Maximality is decided over all variables before universals are selected, so
    a later existential shields an earlier universal. Every maximal universal
    must belong to [permitted]: a tie under [Same_quant] or [Same_params] that
    enclosure does not break gets the same decision in either name order
    (#385). *)
val ownership :
  Defs.quant_ops -> permitted:Defs.VarSet.t -> Defs.VarSet.t -> ownership

(** Whether one variable may appear in an abduction candidate for [bvs]. *)
val var_ok : Defs.quant_ops -> bvs:Defs.VarSet.t -> Defs.var_name -> bool

(** Whether a pair of distinct variables may appear together in an abduction
    candidate for [bvs]. A universal outside [bvs] has to enclose the other
    variable, as [upward_of] tells. The prefix does not show that: it also puts
    the universals of siblings first, and an enclosing one can share the block of
    the other variable (#1356). *)
val pair_ok :
  Defs.quant_ops -> bvs:Defs.VarSet.t ->
  upward_of:(Defs.var_name -> Defs.var_name -> bool) ->
  Defs.var_name -> Defs.var_name -> bool

(** Whether every variable (or every pair of variables) in [vs] may appear in
    one abduction candidate atom. *)
val vars_ok :
  Defs.quant_ops -> bvs:Defs.VarSet.t ->
  upward_of:(Defs.var_name -> Defs.var_name -> bool) ->
  Defs.VarSet.t -> bool
