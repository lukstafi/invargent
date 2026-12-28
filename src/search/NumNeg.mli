(** Negative-branch guard synthesis and separating hyperplanes for the native
    numeric sort ({!NumSort}, #349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

val separating_guard_max_rows : int
val separating_guard_max_variables : int

(** The fuel ran out while the separator search still described the cells for
    some choice of variables. When it runs out in an attempt at a guard, that
    attempt gives none. *)
exception Out_of_fuel

val separating_guard :
  NumEnv.t ->
  variables:Defs.VarSet.t ->
  live:NumLogic.state list ->
  forbidden:(NumDefs.formula * Defs.loc) list ->
  fuel:int ref ->
  accept:(NumDefs.term list -> 'a option) ->
  Defs.loc -> 'a option

val sparse_separating_guard :
  NumEnv.t ->
  variables:Defs.VarSet.t ->
  live:NumLogic.state list ->
  forbidden_states:NumLogic.state list ->
  fuel:int ref ->
  accept:(NumDefs.term list -> 'a option) ->
  Defs.loc -> 'a option

(** Eliminate universals outside [bvs] first. Order rows by their leading
    monomials under the same variable order. *)
val negation_order :
  Defs.quant_ops -> bvs:Defs.VarSet.t ->
  (Defs.var_name -> Defs.var_name -> int) * (NumLogic.w -> NumLogic.w -> int)

(** The optional state solves the simplified [cell]. Each [premise]
    bound must hold in the original forbidden branch. Equivalent bounds
    inside that branch can exclude different live arms.

    The first choice negates, for each cell by itself, the atom that costs the
    fewest live states. It is the answer if it keeps every live state and
    contradicts every cell.
    Otherwise the search looks for another guard that keeps every live state.
    Both read the integer variables as rationals.

    If that search finds nothing and the first choice does not provably keep a
    live state, a guard that provably keeps one replaces it. Here an integer
    variable needs an integer value. A guard that replaces a consistent first
    choice also refutes no arm: each arm is provably kept, or its premise is
    provably excluded.

    In every other case the first choice is the answer, also where a product or
    a limit leaves the question open. It can then lose every live state, be a
    contradiction, or admit a cell of which no atom can be negated in scope. *)
val negation_elim_pre_solved :
  ?satisfiable:(?state:NumLogic.state -> NumDefs.formula -> (exn, NumLogic.state) Aux.choice) ->
  ?implies_cnj:(NumLogic.state -> NumDefs.formula -> bool) ->
  ?upward_of:(Defs.var_name -> Defs.var_name -> bool) ->
  ?rigid_params:Defs.VarSet.t ->
  NumEnv.t ->
  Defs.quant_ops ->
  bvs:Defs.VarSet.t ->
  verif_cns:(NumLogic.state Lazy.t * NumLogic.state) list ->
  (NumDefs.formula Sort.negative * NumLogic.state option) list ->
  NumDefs.formula

val negation_elim :
  ?satisfiable:(?state:NumLogic.state -> NumDefs.formula -> (exn, NumLogic.state) Aux.choice) ->
  ?implies_cnj:(NumLogic.state -> NumDefs.formula -> bool) ->
  ?upward_of:(Defs.var_name -> Defs.var_name -> bool) ->
  ?rigid_params:Defs.VarSet.t ->
  NumEnv.t ->
  Defs.quant_ops ->
  bvs:Defs.VarSet.t ->
  verif_cns:NumLogic.state list ->
  (NumDefs.formula * Defs.loc) list ->
  NumDefs.formula
