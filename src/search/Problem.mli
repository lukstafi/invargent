(** Typed data structures for the rewritten search (#25, #349).

    Replaces bare integer predicate identifiers and positional tuples with
    named records. Carries no dependency on {!Phase} or host-specific discard
    representations.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** Typed second-order predicate variable, replacing bare [int] and
    [is_chiK] lookups. *)
module Pred : sig
  type kind =
    | Invariant
    | Postcondition

  type t

  val make : kind:kind -> int -> t
  val id : t -> int
  val kind : t -> kind
  val is_postcond : t -> bool
  val equal : t -> t -> bool
  val compare : t -> t -> int
  val pp : Format.formatter -> t -> unit

  module Set : Set.S with type elt = t
  module Map : Map.S with type key = t
end

(** Input clause after classifying whether it contains a recursive call or
    recursive existential opening. *)
type raw_branch = {
  is_nonrec : bool;
  prem : Terms.formula;
  concl : Terms.formula;
}

(** Positive occurrence of a unary predicate variable in a branch conclusion. *)
type chi_use = {
  pred : Pred.t;
  arg : Terms.typ;
}

(** Occurrence of a binary postcondition predicate variable. *)
type chiK_use = {
  pred : Pred.t;
  arg : Terms.typ;
  param : Terms.typ;
  loc : Defs.loc;
}

(** Branch after substituting unary predicates and splitting binary occurrences,
    replacing the 6-tuple of [sb_brs_PredU]. *)
type u_subst_branch = {
  is_nonrec : bool;
  chi_pos : chi_use list;
  chiK_neg : chiK_use list;
  chiK_pos : chiK_use list;
  prem : Terms.formula;
  concl : Terms.formula;
}

(** Branch after substituting both unary and binary predicates, replacing the
    5-tuple [(nonrec, chi_pos, chiK_pos, prem, concl)] of [sb_brs_PredB]. *)
type subst_branch = {
  is_nonrec : bool;
  chi_pos : chi_use list;
  chiK_neg : chiK_use list;
  chiK_pos : chiK_use list;
  prem : Terms.formula;
  concl : Terms.formula;
}

(** Branch passed to abduction, replacing [(nonrec, chi_pos, prem, concl)]. *)
type abd_branch = {
  is_nonrec : bool;
  chi_pos : (Pred.t * Terms.hvsubst) list;
  prem : Terms.formula;
  concl : Terms.formula;
}

(** Current predicate assignments, keyed in ascending predicate-ID order. *)
type solution = {
  sol : Terms.answer Pred.Map.t;
  rol : Terms.answer Pred.Map.t;
}

(** Result of one postcondition-generalization stage. *)
type postcond_step = {
  sol : Terms.answer Pred.Map.t;
  branches : subst_branch list;
  abdsjelim : Terms.formula;
  dissoc_abdsj : bool;
  g_rol : Terms.answer Pred.Map.t;
  g_rol_brs : (Pred.t * Terms.answer * Terms.formula list) list;
}

(** Structured failure carrying its sort, exception, accumulated solver flags,
    and whether the failure represents an explicit solver budget limit. *)
type failure = {
  sort : Defs.sort;
  exn : exn;
  flags : Defs.solver_flags;
  limit : bool;
}

(** Unsplit source match arm [(prem, guard, loc)] checked after convergence. Where
    the search takes a list of lists, each inner list has the copies of one arm, and
    the arm is dead only if all of them are. *)
type arm_premise = Terms.formula * Terms.formula * Defs.loc

(** Written contract [(pred_id, declared_typ, written_precondition)]. *)
type written_contract = int * Terms.typ * Terms.formula

(** Existential package definition to install in {!Terms.val-sigma} on success. *)
type package_entry =
  Terms.cns_name *
  (Defs.var_name list * Terms.formula * Terms.typ list *
   Terms.cns_name * Defs.var_name list)

(** Final answer returned by {!Search.Make.solve}. *)
type solve_result = {
  q_ops : Defs.quant_ops;
  residual : Terms.formula;
  sol : (int * Terms.answer) list;
  packages : package_entry list;
  flags : Defs.solver_flags;
  last_round : int;
}

(** Merge two {!Defs.solver_flags} snapshots by pointwise disjunction. *)
val merge_flags : Defs.solver_flags -> Defs.solver_flags -> Defs.solver_flags

(** Merge the numeric abduction budget bits ([num_timeout], [num_candidates],
    [num_fail]) of [saved] into [retry], preserving [retry]'s other flags. *)
val merge_num_abd_flags :
  Defs.solver_flags -> Defs.solver_flags -> Defs.solver_flags

(** Construct the iteration-budget exhaustion failure at [loc], setting
    [iter_timeout] on [flags] and marking [limit = true]. [unmet] becomes
    [unmet_postcond]: give it only when more passes would repeat the last. *)
val not_converging :
  ?unmet:string list -> flags:Defs.solver_flags -> Defs.loc -> failure

(** Whether an exception reports a reachable [assert false] branch. *)
val reachable_assert_msg : string
val is_reachable_assert : exn -> bool
