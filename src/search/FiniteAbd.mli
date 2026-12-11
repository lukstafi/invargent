(** Preparation, candidate validation, and joint abduction shared by the
    finite sorts ({!OrderSort} and {!LatticeSort}) (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** [abd ~satisfiable ~subformula ~negation_elim ~abduct ~dissociate
    ~negatives branches] prepares one sort's abduction and calls [abduct].

    A dissociated pass, and a call with neither a conclusion to solve nor a
    negative guard to exclude, return no answer. Otherwise each branch yields
    a verification state: its premise together with the conclusions of every
    branch whose premise it contains, dropped when that is a contradiction.
    [negation_elim] turns the negative guards into one goal, placed before the
    branches that have a conclusion. Branches with an empty conclusion still
    contribute verification states.

    It translates no exception: other failures of [satisfiable], and every
    failure of [negation_elim] and [abduct], reach the caller. *)
val abd :
  satisfiable:('a list -> (exn, 's) Aux.choice) ->
  subformula:('a list -> 'a list -> bool) ->
  negation_elim:(verif_cns:'s list -> ('a list * Defs.loc) list -> 'a list) ->
  abduct:(verif_cns:'s list -> (bool * 'c list * 'a list * 'a list) list ->
          Defs.var_name list * 'a list) ->
  dissociate:bool ->
  negatives:('a list * Defs.loc) list ->
  (bool * 'c list * 'a list * 'a list) list ->
  Defs.var_name list * 'a list

(** Check one abduction candidate: it implies no discarded answer, is
    satisfiable, produces no refused foreign-universal consequence, and keeps
    every state in [verif_cns] and [validation] satisfiable. Returns the
    extended validation states. *)
val validate :
  implies_discard:('f -> 'f list -> bool) ->
  satisfiable:(?state:'s -> 'f -> (exn, 's) Aux.choice) ->
  fvs:('f -> Defs.VarSet.t) ->
  refuses_foreign:('s -> bool) ->
  Defs.quant_ops -> bvs:Defs.VarSet.t ->
  ?discard:'f list -> ?verif_cns:'s list ->
  ?validation:(Defs.VarSet.t * 's) list ->
  'f -> (Defs.VarSet.t * 's) list option

(** Run {!JointAbd.run} over the live branches, collapse the answer, and trim
    redundant atoms while preserving discard avoidance, satisfiability,
    [verif_cns], and [branch_implies] on every live branch. *)
val joint :
  sort:Defs.sort ->
  name:string ->
  limit:int ->
  observe:(JointAbd.stop -> unit) ->
  note:(JointAbd.signal -> unit) ->
  satisfiable:(?state:'s -> 'a list -> (exn, 's) Aux.choice) ->
  fvs:('a list -> Defs.VarSet.t) ->
  formula_of_sort:('a list -> Terms.formula) ->
  implies_discard:('a list -> 'a list list -> bool) ->
  branch_implies:('a list -> 'a list -> 'a list -> bool) ->
  collapse:('a list -> 'a list) ->
  attempt:(discard:'a list list -> validation:(Defs.VarSet.t * 's) list ->
           'a list -> 'a list * 'a list ->
           ('a list, (Defs.VarSet.t * 's) list) JointAbd.attempt) ->
  discard:'a list list ->
  verif_cns:'s list ->
  (bool * 'c list * 'a list * 'a list) list ->
  Defs.var_name list * 'a list
