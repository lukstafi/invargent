(** Substitution separation, transitive closure, and solved form for the
    native numeric sort ({!NumSort}, #349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

val separate_subst :
  Defs.quant_ops ->
  ?no_csts:bool ->
  ?avoid:Defs.VarSet.t ->
  ?keep:Defs.VarSet.t ->
  ?keep_uni:bool ->
  ?bvs:Defs.VarSet.t ->
  apply:bool ->
  NumDefs.formula ->
  Terms.subst * NumDefs.term Defs.VarMap.t * NumDefs.formula

val transitive_cl : Defs.quant_ops -> NumDefs.formula -> NumDefs.formula

val solved_form :
  NumEnv.t ->
  Defs.quant_ops ->
  keep:Defs.VarSet.t ->
  bvs:Defs.VarSet.t ->
  NumDefs.formula ->
  Terms.subst * NumDefs.formula
