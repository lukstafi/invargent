(** Per-solve predicate-variable quantifier environment and substitution.

    All hash tables live inside values allocated by {!create}, never at
    module top level. The live tables and {!t.add_b_vs_of} are exposed so the
    legacy numeric checks can share the same environment without snapshotting
    or losing updates.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Problem

(** Variables that moved, each with the variable whose place it took. *)
type places = Defs.var_name Defs.VarMap.t

type t = {
  op : Defs.quant_ops;
  cmp_v : Defs.var_name -> Defs.var_name -> Defs.var_scope;
  uni_v : Defs.var_name -> bool;
  settle_types : bvs:Defs.VarSet.t -> Terms.subst -> Terms.subst;
  (** Takes an answer to type abduction, and gives each type variable and index
      that the type of an existential variable determines the place of that
      variable in the prefix, unless it comes earlier. A term that has no single
      variable to move, such as [m + n], is replaced by an index that names it.

      [cmp_v], [upward_of] and [op] keep to these places from then on, up to
      {!forget_places}. The parameters [bvs] do not move. *)
  places : places ref;
  (** The places that [settle_types] gave to the answer at hand. Each state of
      a search keeps its own, and they become current with it. *)
  positive_b : Defs.var_name -> bool;
  is_chiK : int -> bool;
  add_b_vs_of : Defs.var_name -> Terms.hvsubst -> unit;
  b_vs : (Defs.var_name, Defs.VarSet.t) Hashtbl.t;
  b_qvs : (Defs.var_name, Defs.var_name list) Hashtbl.t;
  b_renaming : (Defs.var_name, Terms.hvsubst) Hashtbl.t;
  add_bchi : Defs.var_name -> int -> posi:bool -> chiK:bool -> unit;
  chiK_anchor : (int, Defs.var_name) Hashtbl.t;
  get_recbvs : unit -> Defs.VarSet.t;
  param_renaming : Defs.var_name -> bool;
  find_b : int -> Defs.var_name list;
  find_b_of_v : Defs.var_name -> Defs.var_name;
  find_chi : Defs.var_name -> int;
  mutable allbvs : Defs.VarSet.t;
  mutable allchi : Aux.Ints.t;
  mutable negbs : Defs.var_name list;
  recover_escaping : (int, Terms.subst) Hashtbl.t;
  checkpoint : unit -> unit -> unit;
  (** [checkpoint ()] is the function that puts back the present state of the
      environment, with that of [op] and of the table that {!create} returns
      beside it. The passes of a search change them all, so a search that
      starts again has to undo what the failed one did (#1471). *)
}

val create : Defs.quant_ops -> t * (Defs.var_name, Defs.var_name) Hashtbl.t

val modify_uni : uni_vars:Defs.VarSet.t -> t -> t

val forget_places : t -> Terms.answer Pred.Map.t list -> unit
(** Drops the place of each type variable that none of the predicate answers
    mentions. Indices keep theirs. *)

val upward_of : t -> Defs.var_name -> Defs.var_name -> bool

val pred_of_id : t -> int -> Pred.t

val renaming_sb : Terms.hvsubst -> Terms.subst
val renaming_assoc : (Defs.var_name * Defs.var_name) list -> Terms.subst

val matchup_vars :
  ?readonly:bool -> self_owned:bool -> t -> Defs.var_name ->
  Defs.var_name list -> Terms.hvsubst

val sb_brs_PredU :
  t -> Terms.answer Pred.Map.t -> raw_branch list -> u_subst_branch list

val sb_brs_PredB :
  t -> Terms.answer Pred.Map.t -> Terms.answer Pred.Map.t ->
  u_subst_branch list -> subst_branch list

val sb_atom_pred :
  ?readonly:bool -> t -> bool ->
  Terms.answer Pred.Map.t -> Terms.answer Pred.Map.t ->
  Terms.atom -> Terms.formula

val sb_formula_pred :
  ?readonly:bool -> t -> bool ->
  Terms.answer Pred.Map.t -> Terms.answer Pred.Map.t ->
  Terms.formula -> Terms.formula

val bparams : t -> Defs.VarSet.t
