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

    The guard contradicts every forbidden cell, and it keeps every live state
    where the search finds such a guard. Otherwise it keeps at least one, but
    it does not trade a consistent guard for one that contradicts the
    conclusion of an arm whose premise it admits. An integer variable of a kept
    state has an integer value, unless the state has none without the guard.
    Where a product or a limit leaves that undecided, the guard is the answer
    only if no guard for the same states is proven. If the search finds neither,
    or stops at a limit, the answer is a guard that keeps every state over the
    rationals, if it found one, and else the first choice: for each cell by
    itself, the negated atom that costs the fewest live states. That guard can
    lose them all. It can also be a contradiction, or admit a cell of which no
    atom can be negated in scope. *)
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
