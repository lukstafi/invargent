(** Definitions for the numeric sort for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)

val sort : Defs.sort

type term =
  | Cst of int * int                  (** [Cst (i,j)] = $(i/j)$ *)
  | Lin of int * int * Defs.var_name  (** [Lin (i,j,n)] = $(i/j)*n$ *)
  | Add of term list
  | Mul of term list

(** Canonically sorted non-empty product of numeric variables. A singleton
    [[v]] is a linear coordinate; repeated variables represent powers. *)
module Mon : sig
  type t = Defs.var_name list
  val compare : t -> t -> int
  val of_var : Defs.var_name -> t
  val as_var : t -> Defs.var_name option
  val mul : t -> t -> t
  val vars : t -> Defs.VarSet.t
  val has_var : Defs.var_name -> t -> bool
  val degree : t -> int
  val is_nonlin : t -> bool
  val is_int : t -> bool
  val hvsubst : Defs.var_name Defs.VarMap.t -> t -> t
  val pr : Format.formatter -> t -> unit
end

module MonMap : Map.S with type key = Mon.t

type poly = Num.num MonMap.t * Num.num

(** Maximum number of monomials allowed during polynomial expansion. *)
val max_poly_monomials : int

(** The limit a {!Projection_limit} reached: [Expansion] is a polynomial
    expansion past {!max_poly_monomials}, [Rows] is a check's row budget
    ([max_rows], or the guard separator's), and [Enumeration] is a cap on
    candidate bounds or integer points. [Unbounded] is no cap: it marks a
    projection with infinitely many integer points, which no larger cap
    would enumerate. *)
type size_limit =
  | Expansion
  | Rows
  | Enumeration
  | Unbounded

(** Raised when polynomial expansion exceeds {!max_poly_monomials}, or when a
    numeric solver check exhausts its row or enumeration budget or meets an
    unbounded projection. The payload names the limit reached. *)
exception Projection_limit of size_limit

(** Message reported for a {!Projection_limit} that escapes a definition. *)
val solver_size_limit_msg : size_limit -> string

(** Run [f], reporting any {!Projection_limit} as a [Report_toplevel] at the
    definition [name] located at [loc]. *)
val locate_size_limit : string -> Defs.loc -> (unit -> 'a) -> 'a

val poly_of_term : term -> poly
val add_poly : poly -> poly -> poly
val scale_poly : Num.num -> poly -> poly
val mul_poly : poly -> poly -> poly
(** Whether two terms expand to the same polynomial. Raises
    [Projection_limit Expansion] past {!max_poly_monomials}. *)
val same_poly : term -> term -> bool
(** Visit the leaves of nested products in source order, stopping at [None]. *)
val fold_product : ('a -> term -> 'a option) -> 'a -> term -> 'a option
(** Greatest rational that divides a nonzero polynomial to integer coefficients. *)
val poly_content : poly -> Num.num
val integer_poly : poly -> bool
(** Syntactic integrality check: every leaf has denominator [1] and every
    variable has [Int_sort]. Sound without expanding products; fractional
    terms that simplify to integers return [false]. *)
val integer_summands : term -> bool
val has_mul : term -> bool
val is_nonlinear_poly : poly -> bool
(** Exact nonlinearity check. A product's degree is read from its factors
    without expanding it, and degree-at-most-1 summands are dropped before
    any tie at the maximal degree expands. *)
val is_nonlinear_term : term -> bool
(** Exact nonlinearity check on [t1 - t2]. Drops degree-at-most-1 summands
    and avoids expanding a unique highest-degree product or an identical pair;
    only ties at the maximal degree expand. *)
val is_nonlinear_diff : term -> term -> bool

(** Returns [false] without expanding when {!integer_summands} certifies the
    term. Otherwise expands the term and may raise [Projection_limit Expansion]. *)
val is_nonlinear_rational_term : term -> bool

(** Returns [false] without expanding when {!integer_summands} certifies both
    operands. Otherwise expands [t1 - t2] and may raise [Projection_limit Expansion]. *)
val is_nonlinear_rational_diff : term -> term -> bool

(** Exact sort. A product is classified from its factors, each expanded on
    its own; only a sum expands its summands in full. *)
val term_sort : term -> Defs.sort

val add : term -> term -> term
val mul : term -> term -> term
val diff : term -> term -> term

type atom =
  | Eq of term * term * Defs.loc
  | Leq of term * term * Defs.loc
  | Opti of term * term * Defs.loc
  | Subopti of term * term * Defs.loc
type formula = atom list

val is_nonlinear_atom : atom -> bool

(** [Eq] and [Leq] use {!is_nonlinear_rational_diff}. [Opti] and [Subopti]
    test the alternatives separately with {!is_nonlinear_rational_term}. *)
val is_nonlinear_rational_atom : atom -> bool

(** Exact integrality check for a linear or polynomial equation/inequality.
    Expands [t1 - t2] via [diff_poly] and requires every surviving nonzero
    monomial to have an integer coefficient and only [Int_sort] variables
    ([integer_poly]). Fails closed to [false] when expansion exceeds
    {!max_poly_monomials}, and returns [false] for [Opti] and [Subopti]. *)
val is_integral_atom : atom -> bool

(** The complement of a weak inequality between integer terms. *)
val int_complement : atom -> atom option

val fvs_term : term -> Defs.VarSet.t
val has_var_term : Defs.var_name -> term -> bool
val fvs_atom : atom -> Defs.VarSet.t
val fvs_formula : formula -> Defs.VarSet.t
val prim_constr_var : atom -> Defs.var_name option
val formula_inter : formula -> formula -> formula
val subformula : formula -> formula -> bool
val atom_loc : atom -> Defs.loc
val replace_loc_atom : Defs.loc -> atom -> atom
val replace_loc : Defs.loc -> formula -> formula
val eq_atom : atom -> atom -> bool
val subst_term :
  ?scale:(int -> int -> term -> term) ->
  (Defs.var_name -> Defs.loc -> 'a -> term) ->
  ('a * Defs.loc) Defs.VarMap.t ->
  term -> term
val subst_atom :
  ?scale:(int -> int -> term -> term) ->
  (Defs.var_name -> Defs.loc -> 'a -> term) ->
  ('a * Defs.loc) Defs.VarMap.t ->
  atom -> atom
val sum_terms : term list -> term
val nsubst_atom :
  term Defs.VarMap.t -> atom -> atom
val hvsubst_term :
  Defs.var_name Defs.VarMap.t -> term -> term
val hvsubst_atom :
  Defs.var_name Defs.VarMap.t -> atom -> atom
val term_size : term -> int
val atom_size : atom -> int
val formula_size : formula -> int
val iter_terms : (term -> unit) -> atom -> unit
val scale_term : int -> int -> term -> term
(** Convert a rational to a reduced [(num, den)] pair when both fit in OCaml [int]. *)
val source_fraction_opt : Num.num -> (int * int) option

(** A rational has no spelling in source coefficients, because its reduced
    numerator or denominator does not fit an [int]. Only the conversion to
    source coefficients raises this. Exact arithmetic never does. The numeric
    layer raises no other exception for it. [Search] and
    [Infer.with_numeric_range_error] turn it into a [Terms.NoAnswer] with a
    location.
    The argument locates the written constraint whose scale could not be
    recovered, or is [dummy_loc]. It is not the location of the row that
    overflows: a row keeps its location when an unrelated equation rewrites it. *)
exception Coefficient_overflow of Defs.loc

(** {!source_fraction_opt}, raising {!Coefficient_overflow} for [None]. *)
val source_fraction : Num.num -> int * int

(** Scale a term by an arbitrary-precision integer, returning [None] if any
    scaled coefficient falls outside OCaml [int]. *)
val scale_term_big_int : Big_int.big_int -> term -> term option
val iter_term_vars : (Defs.var_name -> unit) -> term -> unit
val denom : term -> Big_int.big_int
val flatten :
  term -> (int * int * Defs.var_name) list * (int * int)
val direct_opti :
  term -> term -> (Defs.var_name * bool * term * term) option

(** Recover zero-arm inequalities with {!opti_leq_sides} before filtering
    with this predicate. It flags the undirected [Opti] equations as
    discardable, including those with a zero arm. *)
val taut_atom_or_undir_opti : atom -> bool
(** Equation between a variable and a constant. *)
val equal_to_cst : atom -> bool

(** Drop zero addends recursively for display. *)
val strip_zero_addends : term -> term
val pr_term : Format.formatter -> term -> unit
val pr_atom : Format.formatter -> atom -> unit
val pr_formula : Format.formatter -> formula -> unit
val pr_num_subst :
  Format.formatter -> (term * Defs.loc) Defs.VarMap.t -> unit
val pr_nsubst :
  Format.formatter -> term Defs.VarMap.t -> unit

val term_no_parens : term -> bool

(** Exact rational coefficient arithmetic for witness alignment without
    fixed-width overflow. *)
type ratio
val ratio_of_pair : int -> int -> ratio
val div_ratio : ratio -> ratio -> ratio
val inv_ratio : ratio -> ratio
val equal_ratio : ratio -> ratio -> bool

(** [Redundant] means every fit seen so far would leave the inferred
    equations unchanged. *)
type opportunity = Unseen | Redundant | Possible

(** Search modes read by numeric abduction. *)
type search_mode = Ordinary | Observe of opportunity ref | Recover

type fits = {
  affine : search_mode;
  joint : search_mode;
  guard : search_mode;
}

val ordinary_fits : fits

(** Accounting buckets for the guarded-search work budget. *)
type guard_work_kind =
  | Guard_separator
  | Guard_validate
  | Guard_candidate
  | Guard_candidate_prep
  | Guard_other_rows

exception Guard_search_limit of string

(** The inference that tests whether a guard is needed has spent its budget
    ([GuardBudget.counting_charges]). It ends that inference: no strategy,
    retry or probe may read it as a failure of its own (#1249). *)
exception Confirmation_limit

val guard_search_limit_msg : string
val guard_projection_limit_msg : string
val hidden_extremum_msg : string
val source_range_error_msg : string

(** {!source_range_error_msg} with notes that locate the constraint of a
    {!Coefficient_overflow}. The notes are in the message because the search
    compares the locations of errors: a retry of assertion goals drops the
    goal whose location the error has. *)
val located_range_error_msg : Defs.loc -> string

(** Split [t <= 0] into positive-coefficient [lhs, rhs] representing
    [lhs <= rhs]. *)
val leq_zero_sides : term -> term * term

(** Extract the two sides of the inequality stated by [Opti (t1, t2)] when one
    of its terms is zero. *)
val opti_leq_sides : term -> term -> (term * term) option
