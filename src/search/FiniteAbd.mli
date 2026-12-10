(** Preparation shared by the finite sorts' abduction stages (#349).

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
