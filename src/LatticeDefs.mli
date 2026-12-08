(** Definitions for the open-world distributive lattice sort in InvarGenT.

    Declared constants and [≤] chains generate a bounded distributive lattice
    with join ([⊔]), meet ([⊓]), least element ([Bot], [⊥]), and greatest
    element ([Top], [⊤]). Atoms are [≤] and [=].

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

open Defs

val sort : sort

type term =
  | Bot
  | Top
  | Const of string
  | LVar of var_name
  | Join of term * term
  | Meet of term * term

type atom =
  | Eq of term * term * Defs.loc
  | Leq of term * term * Defs.loc

type formula = atom list

(** {2 Declared generator poset} *)

(** An immutable declared poset of lattice generators with dense integer IDs:
    [0] is [Bot], [1 .. k] are the user-declared constants in declaration
    order, and [k + 1] is [Top]. *)
type poset

(** The empty generator poset (only [{⊥, ⊤}] with [⊥ ≤ ⊤]). *)
val empty_poset : poset

(** Build a generator poset from comma-separated chains of declared constant
    names. Returns [Error msg] if two distinct declared constants form a cycle. *)
val build_poset : string list list -> (poset, string) result

(** Extend an existing generator poset with a later [lattice] declaration.
    Returns [Error msg] if distinct constants form a cycle or if the new
    closure introduces any [a ≤ b] between two earlier constants [a, b]
    that did not already hold in the previous poset. *)
val extend_poset : poset -> string list list -> (poset, string) result

val poset_equal : poset -> poset -> bool
val poset_size : poset -> int
val poset_const_count : poset -> int
val poset_bot_id : int
val poset_top_id : poset -> int
val poset_elements : poset -> string list
val poset_chains : poset -> string list list
val poset_mem : poset -> string -> bool
val poset_const_id : poset -> string -> int option
val poset_term_const_id : poset -> term -> int option
val poset_term_of_id : poset -> int -> term
val poset_name_of_id : poset -> int -> string
val poset_leq_id : poset -> int -> int -> bool
val poset_leq_term : poset -> term -> term -> bool

(** {2 Scoped active lattice for inference} *)

val current_lattice : unit -> poset
val set_lattice : poset -> unit
val reset_lattice : unit -> unit
val with_lattice : poset -> (unit -> 'a) -> 'a

(** {2 Normalization and term/atom utilities} *)

(** Syntactic lattice order sound in every bounded distributive lattice
    satisfying the declared generator order. *)
val synt_leq : poset -> term -> term -> bool

(** Canonicalize a term under associativity, commutativity, idempotence,
    absorption, extrema, and declared constant subsumption. *)
val normalize_term : ?poset:poset -> term -> term

val join_terms : ?poset:poset -> term list -> term
val meet_terms : ?poset:poset -> term list -> term

val fvs_term : term -> VarSet.t
val has_var_term : var_name -> term -> bool
val fvs_atom : atom -> VarSet.t
val prim_constr_var : atom -> var_name option
val fvs_formula : formula -> VarSet.t
val atom_loc : atom -> Defs.loc
val replace_loc_atom : Defs.loc -> atom -> atom
val replace_loc : Defs.loc -> formula -> formula
val eq_atom : atom -> atom -> bool
val formula_inter : formula -> formula -> formula
val subformula : formula -> formula -> bool
val iter_term_vars : (var_name -> unit) -> term -> unit
val iter_terms : (term -> unit) -> atom -> unit
val subst_term :
  (var_name -> Defs.loc -> 'a -> term) -> ('a * Defs.loc) VarMap.t -> term -> term
val lsubst_term : (term * Defs.loc) VarMap.t -> term -> term
val hvsubst_term : var_name VarMap.t -> term -> term
val term_size : term -> int
val subst_atom :
  (var_name -> Defs.loc -> 'a -> term) -> ('a * Defs.loc) VarMap.t -> atom -> atom
val lsubst_atom : (term * Defs.loc) VarMap.t -> atom -> atom
val hvsubst_atom : var_name VarMap.t -> atom -> atom
val atom_size : atom -> int
val formula_size : formula -> int
val term_no_parens : term -> bool
val taut_atom : ?poset:poset -> atom -> bool

(** {2 Printing} *)

val pr_term : Format.formatter -> term -> unit
val pr_atom : Format.formatter -> atom -> unit
val pr_formula : Format.formatter -> formula -> unit
val pr_chains : Format.formatter -> string list list -> unit
val pr_lsubst : Format.formatter -> (var_name * (term * Defs.loc)) list -> unit
