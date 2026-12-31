(** Stateless row algebra and Fourier-Motzkin elimination kernel for
    [Invargent_search] (#349).

    Every function here takes its row-budget charge callback explicitly and
    touches no global reference, diagnostic flag, strategy switch, or trace
    sink. Satisfies [Invargent_search.Sort.NUM].

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013 *)

val is_linear_atom : NumDefs.atom -> bool
val linear_atoms : NumDefs.atom list -> NumDefs.atom list
val num_of : Terms.typ -> NumDefs.term
val sort_formula : Terms.atom list -> NumDefs.atom list
val formula_of_sort : NumDefs.atom list -> Terms.atom list
val sort_of_assoc :
  (Defs.var_name * (Terms.typ * Defs.loc)) list -> NumDefs.atom list
val sort_of_subst : (Terms.typ * Defs.loc) Defs.VarMap.t -> NumDefs.atom list
type size_limit =
  NumDefs.size_limit =
    Expansion
  | Rows
  | Enumeration
  | Unbounded
exception Projection_limit of NumDefs.size_limit
exception Nonlinear_elimination
val solver_size_limit_msg : NumDefs.size_limit -> string
val ( !/ ) : int -> Num.num
(** A primitive factor has sorted nonzero terms, positive leading coefficient
    and unit content. Its constant is stored separately. *)
type factor = (NumDefs.Mon.t * int) list * int
(** [P (m, fs)] multiplies the monomial [m] by the factors [fs]. The row
    coefficient carries their signed content. A retained product has at most
    [NumDefs.max_poly_monomials] terms across its factors and multiplier.
    A nonempty multiplier counts as one term. Each nonzero factor constant
    counts as one term. *)
type mon = private V of NumDefs.Mon.t | P of NumDefs.Mon.t * factor list
module Coord : sig
  val of_var : Defs.var_name -> mon
  val of_vars : Defs.var_name list -> mon
  val as_var : mon -> Defs.var_name option
  val var_list : mon -> Defs.var_name list
  val vars : mon -> Defs.VarSet.t
  val has_var : Defs.var_name -> mon -> bool
  val degree : mon -> int
  val is_nonlin : mon -> bool
  val is_int : mon -> bool
  val compare : mon -> mon -> int
end
module MonMap : Map.S with type key = mon
type w = (mon * Num.num) list * Num.num * Defs.loc
type w_subst = w MonMap.t
val mon_min_var : (Defs.var_name -> Defs.var_name -> int) -> mon -> Defs.var_name
val cmp_mon : (Defs.var_name -> Defs.var_name -> int) -> mon -> mon -> int
val monmap_to_assoc : 'a MonMap.t -> (MonMap.key * 'a) list
val monmap_of_assoc : (MonMap.key * 'a) list -> 'a MonMap.t
val monmap_merge :
  'a MonMap.t -> 'a MonMap.t -> 'a MonMap.t
val concat_monmap :
  (MonMap.key -> 'a -> 'b list) -> 'a MonMap.t -> 'b list
val mon_has_any : Defs.VarSet.t -> mon -> bool
val mon_all_in : Defs.VarSet.t -> mon -> bool
val w_has_nonlinear : (mon * 'a) list * 'b * 'c -> bool
val w_size : ('a * Num.num) list * Num.num * 'b -> int
val compare_comb :
  (mon * Num.num) list -> (mon * Num.num) list -> int
module WSet : Set.S with type elt = w
val add_to_wset : WSet.elt list -> WSet.t -> WSet.t
val wset_of_list : WSet.elt list -> WSet.t
val wset_of_map : ('a -> WSet.t) -> 'a list -> WSet.t
val wset_map : (WSet.elt -> WSet.elt) -> WSet.t -> WSet.t
val wset_map_to_list : (WSet.elt -> 'a) -> WSet.t -> 'a list
val wset_partition_map :
  (WSet.elt -> ('a, 'b) Aux.choice) -> WSet.t -> 'a list * 'b list
module CombMap : Map.S with type key = (mon * Num.num) list
module CombPairMap :
  Map.S with type key = (mon * Num.num) list * (mon * Num.num) list
type affine = (Num.num * Defs.loc) CombMap.t
val affine_to_ineqn : ('a * 'b) CombMap.t -> (CombMap.key * 'a * 'b) list
val affine_add :
  is_lhs:bool ->
  CombMap.key * Num.num * 'a ->
  (Num.num * 'a) CombMap.t -> (Num.num * 'a) CombMap.t
val affine_mem :
  is_lhs:bool ->
  CombMap.key * Num.num * 'a -> (Num.num * 'b) CombMap.t -> bool
val affine_empty : 'a CombMap.t
val affine_partition_map :
  (CombMap.key * 'a * 'b -> ('c, 'd) Aux.choice) ->
  ('a * 'b) CombMap.t -> 'c list * 'd list
val affine_union :
  is_lhs:bool ->
  (Num.num * 'a) CombMap.t ->
  (Num.num * 'a) CombMap.t -> (Num.num * 'a) CombMap.t
val affine_of_list :
  is_lhs:bool ->
  (CombMap.key * Num.num * 'a) list -> (Num.num * 'a) CombMap.t
val affine_map :
  is_lhs:bool ->
  (CombMap.key * 'a * 'b -> CombMap.key * Num.num * 'c) ->
  ('a * 'b) CombMap.t -> (Num.num * 'c) CombMap.t
val affine_map_to_list :
  (CombMap.key * 'a * 'b -> 'c) -> ('a * 'b) CombMap.t -> 'c list
val add_to_affine :
  is_lhs:bool ->
  (CombMap.key * Num.num * 'a) list ->
  (Num.num * 'a) CombMap.t -> (Num.num * 'a) CombMap.t
val affine_exists :
  (CombMap.key * 'a * 'b -> bool) -> ('a * 'b) CombMap.t -> bool
type ineqs = (affine * affine) MonMap.t
type optis = (w * w) list
type suboptis = (w * w) list
val pr_vnum : Format.formatter -> mon * Num.num -> unit
val pr_w : Format.formatter -> w -> unit
val pr_sw : Format.formatter -> mon * w -> unit
val pr_w_subst : Format.formatter -> w MonMap.t -> unit
val pr_ineqs : Format.formatter -> ineqs -> unit
val pr_hineqs :
  Format.formatter ->
  (mon,
   (Num.num * Defs.loc) CombMap.t * (Num.num * Defs.loc) CombMap.t)
  Hashtbl.t -> unit
val pr_opti : Format.formatter -> w * w -> unit
val pr_optis : Format.formatter -> optis -> unit
val pr_subopti : Format.formatter -> w * w -> unit
val pr_suboptis : Format.formatter -> suboptis -> unit
val pr_ans : Format.formatter -> w MonMap.t * ineqs -> unit
val pr_state :
  Format.formatter -> w MonMap.t * ineqs * optis * suboptis -> unit
val pr_eq : Format.formatter -> w -> unit
val pr_ineq : Format.formatter -> w -> unit
val pr_eqn : Format.formatter -> w list -> unit
val pr_ineqn : Format.formatter -> w list -> unit
val pr_eqnineqn : Format.formatter -> w list * w list -> unit
val pr_sep_br :
  Format.formatter ->
  'a * (w list * w list) * (w list * w list * optis * suboptis) -> unit
val pr_br2 : Format.formatter -> NumDefs.formula * NumDefs.formula -> unit
val pr_br4 :
  Format.formatter -> 'a * 'b * NumDefs.formula * NumDefs.formula -> unit
type w_atom =
    Eq_w of w
  | Leq_w of w
  | Opti_w of (w * w)
  | Subopti_w of (w * w)
val pr_w_atom : Format.formatter -> w_atom -> unit
val pr_w_formula : Format.formatter -> w_atom list -> unit
val mult :
  Num.num ->
  ('a * Num.num) list * Num.num * 'b -> ('a * Num.num) list * Num.num * 'b
(** Raised by {!sum_w} and the solver on a row that is not sorted by the
    variable order they are given. A release build leaves the check out. *)
exception Unsorted_row of string

val sum_w :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  (mon * Num.num) list * Num.num * Defs.loc ->
  (mon * Num.num) list * Num.num * Defs.loc ->
  (mon * Num.num) list * Num.num * Defs.loc
val norm_w :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  (mon * Num.num) list * 'b * 'c -> (mon * Num.num) list * 'b * 'c
val mul_w :
  ?charge:(int -> unit) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  (mon * Num.num) list * Num.num * Defs.loc ->
  (mon * Num.num) list * Num.num * Defs.loc ->
  (mon * Num.num) list * Num.num * Defs.loc
val diff :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  (mon * Num.num) list * Num.num * Defs.loc ->
  (mon * Num.num) list * Num.num * Defs.loc ->
  (mon * Num.num) list * Num.num * Defs.loc
val norm_by_gcd :
  ('a * Num.num) list * Num.num * 'b -> ('a * Num.num) list * Num.num * 'b
val norm_by_lcd :
  ('a * Num.num) list * Num.num * 'b -> ('a * Num.num) list * Num.num * 'b
val integer_row : (mon * 'a) list * 'b * 'c -> bool
val round_integer_row :
  strict:bool ->
  ('a * Num.num) list * Num.num * 'b -> ('a * Num.num) list * Num.num * 'b
val round_closed_row :
  (mon * Num.num) list * Num.num * 'a ->
  (mon * Num.num) list * Num.num * 'a
val round_bound :
  is_lhs:bool ->
  mon ->
  (mon * Num.num) list * Num.num * 'a ->
  (mon * Num.num) list * Num.num * 'a
val zero_p : 'a list * Num.num * 'b -> bool
val taut_w : bool -> 'a list * Num.num * 'b -> bool
val contr_w : bool -> 'a list * Num.num * 'b -> bool
val equal_w :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  (mon * Num.num) list * Num.num * Defs.loc ->
  (mon * Num.num) list * Num.num * Defs.loc -> bool
val equal_2w :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  ((mon * Num.num) list * Num.num * Defs.loc) *
  ((mon * Num.num) list * Num.num * Defs.loc) ->
  ((mon * Num.num) list * Num.num * Defs.loc) *
  ((mon * Num.num) list * Num.num * Defs.loc) -> bool
val compare_w :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  (mon * Num.num) list * Num.num * Defs.loc ->
  (mon * Num.num) list * Num.num * Defs.loc -> int
val nonq_cmp_w :
  ('a * Num.num) list * Num.num * 'b ->
  ('a * Num.num) list * Num.num * 'c -> int
val equation_of_binding :
  'a -> ('a * Num.num) list * 'b * 'c -> ('a * Num.num) list * 'b * 'c
val unsubst :
  ((MonMap.key * Num.num) list * 'a * 'b) MonMap.t ->
  ((MonMap.key * Num.num) list * 'a * 'b) list
val unsolve_key : mon -> affine * affine -> w list
val unsolve : ineqs -> w list
val w_atom_loc : w_atom -> Defs.loc
val flatten_term :
  ?charge:(int -> unit) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  Defs.loc ->
  NumDefs.term -> (mon * Num.num) list * Num.num * Defs.loc
val flatten :
  ?charge:(int -> unit) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) -> NumDefs.atom -> w_atom
val flatten_formula :
  ?charge:(int -> unit) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  NumDefs.atom list -> w_atom list
val rename_w :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) -> Terms.hvsubst -> w -> w
val subst_mon_by_vars :
  ?charge:(int -> unit) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  Defs.loc ->
  ((mon * Num.num) list * Num.num * Defs.loc) MonMap.t ->
  mon -> (mon * Num.num) list * Num.num * Defs.loc
val subst_w_opt :
  ?charge:(int -> unit) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) -> w_subst -> w -> w option
val subst_w :
  ?charge:(int -> unit) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) -> w_subst -> w -> w
val subst_2w :
  ?charge:(int -> unit) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) -> w_subst -> w * w -> w * w
val subst_if_qv :
  uni_v:(Defs.VarSet.elt -> bool) ->
  bvs:Defs.VarSet.t ->
  cmp_v:(Defs.VarSet.elt -> Defs.VarSet.elt -> int) ->
  w_subst -> (mon * Num.num) list * Num.num * Defs.loc -> w
val subst_if_qv_2w :
  uni_v:(Defs.VarSet.elt -> bool) ->
  bvs:Defs.VarSet.t ->
  cmp_v:(Defs.VarSet.elt -> Defs.VarSet.elt -> int) ->
  w_subst ->
  ((mon * Num.num) list * Num.num * Defs.loc) *
  ((mon * Num.num) list * Num.num * Defs.loc) -> w * w
val subst_ineqs :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  w_subst -> ('a * (WSet.t * WSet.t)) list -> ('a * (WSet.t * WSet.t)) list
val sb_touches_mon : 'a MonMap.t -> MonMap.key -> bool
val displaced :
  cmp_m:('a -> 'b -> int) ->
  check_keys:bool ->
  is_key:('a -> bool) -> 'b -> ('a * 'c) list * 'd * 'e -> bool
val apply_sb_to_eqs :
  ?charge:(int -> unit) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  sb:w_subst -> w MonMap.t -> w MonMap.t * w list
val subst_one :
  ?charge:(int -> unit) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  MonMap.key * w -> w -> w
val apply_one_sb :
  ?charge:(int -> unit) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  MonMap.key * w ->
  (MonMap.key * ((mon * Num.num) list * Num.num * Defs.loc)) list ->
  (MonMap.key * w) list * w list
val fractional_state : w_subst * ineqs * optis * suboptis -> bool
val subst_w_atom :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  w_subst -> w_atom -> w_atom
val subst_w_formula :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  w_subst -> w_atom list -> w_atom list
val frac_of_num : Num.num -> int * int
val num_fits_int : Num.num -> bool
val num_fits_atom : Num.num -> bool
val row_fits_int : ('a * Num.num) list * Num.num * 'b -> bool
val row_vars_fit_sides : ('a * Num.num) list * 'b * 'c -> bool
val row_fits_sides : ('a * Num.num) list * Num.num * 'b -> bool

(** Test whether a normalized comparison row fits the source coefficient
    bounds with each monomial and constant placed on either side. *)
val can_expand_w : ('a * Num.num) list * Num.num * 'b -> bool
val orient_expandable_eq :
  ('a * Num.num) list * Num.num * 'b ->
  (('a * Num.num) list * Num.num * 'b) option
val expandable_row :
  equ:bool ->
  ('a * Num.num) list * Num.num * 'b ->
  (('a * Num.num) list * Num.num * 'b) option

(** Test whether each arm fits the source coefficient bounds as a standalone
    term after normalization. *)
val can_expand_pair :
  (('a * Num.num) list * Num.num * 'b) * (('c * Num.num) list * Num.num * 'd) ->
  bool
val denom_of_num : Num.num -> Big_int.big_int
val denom_w : ('a * Num.num) list * Num.num * 'b -> Num.num
val expand_mon_term : Num.num -> mon -> NumDefs.term
val expand_w :
  (mon * Num.num) list * Num.num * 'a -> NumDefs.term
val split_signed_vars :
  (mon * Num.num) list ->
  NumDefs.term list * NumDefs.term list
val expand_sides_cst :
  (mon * Num.num) list * 'a * 'b ->
  NumDefs.term * NumDefs.term * 'a * 'b
val unexpand_sides_cst :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  (NumDefs.term * NumDefs.term) * Num.num * Defs.loc ->
  (mon * Num.num) list * Num.num * Defs.loc
val canon_comb :
  (mon * Num.num) list -> (mon * Num.num) list
val split_sides_w :
  (mon * Num.num) list * 'a * 'b ->
  (mon * Num.num) list * (mon * Num.num) list * 'a * 'b
val unsplit_sides_w :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  ((mon * Num.num) list * (mon * Num.num) list) * 'b * 'c ->
  (mon * Num.num) list * 'b * 'c
val expand_sides :
  (mon * Num.num) list * Num.num * 'a ->
  NumDefs.term * NumDefs.term
val expand_cst : Num.num -> NumDefs.term
val unexpand_sides :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  (NumDefs.term * NumDefs.term) * Defs.loc ->
  (mon * Num.num) list * Num.num * Defs.loc
val expand_atom_row :
  bool ->
  (mon * Num.num) list * Num.num * Defs.loc -> NumDefs.atom
(** Outcome of fractional [min_int] scale recovery for one candidate row.
    [Scale_blocked] means a source witnessed the candidate (in both bound
    directions for an equation) yet neither a scaled image nor (for equations)
    a two-summand integer split spelling could be published. It carries the
    location of the first such source. *)
type source_scale_result =
  | Scale_recovered of w
  | Scale_miss
  | Scale_blocked of Defs.loc

(** A required affine equation can spell an oversized integer coefficient
    or constant as two signed source integers on either side.
    [expand_atom_opt] keeps the single-coefficient limit for optional rows.
    If a row overflows after a blocked recovery, the overflow names the source
    that [recover] found. *)
val expand_atom :
  ?recover:(equ:bool -> w -> source_scale_result) ->
  bool ->
  (mon * Num.num) list * Num.num * Defs.loc -> NumDefs.atom
(** Recover a fractional comparison under the solved bindings of one export
    site, keeping candidate coordinates fixed.

    A source is an affine comparison of the conjunction with a literal
    [min_int] and a fractional entry. It must qualify before any replacement:
    once the comparison's own terms are combined, the literal's entry is still
    [min_int], some entry is a fraction, and the row fits [row_fits_atom].
    Terms that would cancel only after a replacement do not count.

    A source witnesses the candidate when replacing its other coordinates by
    expressions over the candidate's turns it into a nonzero multiple of the
    candidate, positive for an inequality. An equation needs a source equation
    or two source bounds in opposite directions. The literal must reach some
    entry of the candidate with no other term contributing there. A scaled
    image puts [min_int] at that entry, which fixes its scale.

    Closed binding boundary: the replacements come from the affine atoms of
    the conjunction whose coefficients and constant fit within [max_int]. An
    equation always counts. An inequality counts when these atoms together
    force it to equality, as in a cycle of bounds of any length. The solved
    [eqs] supply only coordinates that these atoms leave open. Nonlinear
    atoms, extrema, integer rounding, and equalities that rest on a source or
    an oversized atom are outside. If finding the forced inequalities takes
    more than a fixed number of rows, only equations count.

    Within the boundary neither recovery nor the published row depends on the
    order of the conjunction. Atoms may relate the candidate's coordinates to
    each other, or fix them all. A replacement is then determined only up to
    the relations from atoms linked to it by shared variables, and any choice
    may witness. Two bounds must agree on the choice. If atoms fix the two
    bounds' coordinates separately, either bound can take either direction.
    The equation already follows from the atoms in that case.

    A miss weakens the answer in projection, which stays sound. In separation
    it raises [NumDefs.Coefficient_overflow], which [Search] and [Infer] turn
    into a located numeric [Terms.NoAnswer].

    Publishes a scaled image that fits [row_fits_atom]. For a witnessed
    equation without one, publishes a two-summand integer split spelling of
    the first of these that satisfies [row_fits_split_eq]: a scaled image, the
    normalized candidate, the original candidate. The last two keep their own
    scale and need not contain [min_int]. Otherwise returns [Scale_blocked].
    Partial application shares the source and affine rows. *)
val source_scale_detail :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  NumDefs.formula -> w_subst -> equ:bool -> w -> source_scale_result

(** Speculative adapter treating [Scale_blocked] as [None]. *)
val source_scale_opt :
  (equ:bool -> w -> source_scale_result) -> equ:bool -> w -> w option

(** Strict publication adapter raising {!NumDefs.Coefficient_overflow} on
    [Scale_blocked]. *)
val source_scale_strict :
  (equ:bool -> w -> source_scale_result) ->
  equ:bool -> w -> source_scale_result

(** The first recovered row over several export sites. Without one, the first
    [Scale_blocked], if any. *)
val source_scale_first :
  (equ:bool -> w -> source_scale_result) list ->
  equ:bool -> w -> source_scale_result

(** Try ordinary export before source recovery. Expand the returned row
    with [expand_atom_row] to preserve the checked scale. *)
val export_row :
  (equ:bool -> w -> source_scale_result) -> equ:bool -> w -> w option

val expand_atom_opt :
  bool ->
  (mon * Num.num) list * Num.num * Defs.loc ->
  NumDefs.atom option
val fail_row :
  string -> (mon * Num.num) list * Num.num * Terms.lc -> 'a
val expand_opti :
  ((mon * Num.num) list * Num.num * Defs.loc) *
  ((mon * Num.num) list * Num.num * Defs.loc) -> NumDefs.atom
val expand_subopti :
  ((mon * Num.num) list * Num.num * Defs.loc) *
  ((mon * Num.num) list * Num.num * Defs.loc) -> NumDefs.atom
val extract_v_subst :
  'a ->
  ('a * Num.num) list * Num.num * 'b ->
  'a * (('a * Num.num) list * Num.num * 'b)
val integer_w : (mon * Num.num) list * Num.num * 'a -> bool
val subsort_w :
  Defs.var_name -> (mon * Num.num) list * Num.num * 'a -> bool
val repivot_subst :
  ?charge:(int -> unit) ->
  cmp_v:(Defs.VarSet.elt -> Defs.VarSet.elt -> int) ->
  can_subst:(Defs.VarMap.key -> bool) ->
  keep:Defs.VarSet.t ->
  bvs:Defs.VarSet.t -> w Defs.VarMap.t -> w Defs.VarMap.t
val expand_formula : w_atom list -> NumDefs.atom list
val ans_to_num_formula :
  ?recover:(equ:bool -> w -> source_scale_result) ->
  ((MonMap.key * Num.num) list * Num.num * Defs.loc) MonMap.t *
  ineqs *
  (((mon * Num.num) list * Num.num * Defs.loc) *
   ((mon * Num.num) list * Num.num * Defs.loc))
  list *
  (((mon * Num.num) list * Num.num * Defs.loc) *
   ((mon * Num.num) list * Num.num * Defs.loc))
  list -> NumDefs.atom list
val cnj_to_num_formula :
  ?recover:(equ:bool -> w -> source_scale_result) ->
  ((mon * Num.num) list * Num.num * Defs.loc) list *
  ((mon * Num.num) list * Num.num * Defs.loc) list *
  (((mon * Num.num) list * Num.num * Defs.loc) *
   ((mon * Num.num) list * Num.num * Defs.loc))
  list *
  (((mon * Num.num) list * Num.num * Defs.loc) *
   ((mon * Num.num) list * Num.num * Defs.loc))
  list -> NumDefs.atom list
val cnj_to_w_formula :
  w list * w list * (w * w) list * (w * w) list -> w_atom list
val num_to_formula : NumDefs.atom list -> Terms.atom list
val eqn_of_eqs :
  ((MonMap.key * Num.num) list * 'a * 'b) MonMap.t ->
  ((MonMap.key * Num.num) list * 'a * 'b) list
val eqineq_loc_union :
  ('a * 'b * Defs.loc) list * ('a * 'b * Defs.loc) list -> Defs.loc
val un_ans :
  ((MonMap.key * Num.num) list * 'a * 'b) MonMap.t * ineqs ->
  ((MonMap.key * Num.num) list * 'a * 'b) list * w list
val clean_ws :
  Defs.VarSet.t ->
  bool ->
  ((mon * 'a) list * Num.num * 'b) list ->
  ((mon * 'a) list * Num.num * 'b) list
val clean_ws' :
  bool -> ('a list * Num.num * 'b) list -> ('a list * Num.num * 'b) list
val taut_ineq : 'a list * Num.num * 'b -> bool
val taut_strict_ineq : 'a list * Num.num * 'b -> bool
val ineq_transitive_cl :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  (NumDefs.term * NumDefs.term * Num.num * Defs.loc) list ->
  (NumDefs.term * NumDefs.term, Num.num * Defs.loc) Hashtbl.t
val best_lower_fraction : Num.num -> Num.num
val representable_lower_bound : Num.num -> Num.num option
val w_transitive_cl :
  (CombMap.key * CombMap.key * Num.num * Defs.loc) list ->
  (Num.num * Defs.loc) CombPairMap.t
module type SideTable =
  sig
    type key
    type t
    val build : cmp_v:(Defs.var_name -> Defs.var_name -> int) -> w list -> t
    (** A table of these rows as they are, without the rows they chain to. *)
    val of_closed : cmp_v:(Defs.var_name -> Defs.var_name -> int) -> w list -> t
    val find_opt : t -> key -> (Num.num * Defs.loc) option
    val fold : (key -> Num.num * Defs.loc -> 'a -> 'a) -> t -> 'a -> 'a
    val unsplit :
      cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
      key * Num.num * Defs.loc -> w
  end
val pr_transitive_cl :
  (module S : SideTable with type key = 'k and type t = 't) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  Format.formatter -> S.t -> unit
module TermSideTable : SideTable
module ExactSideTable : SideTable
val choose_side_table : bool -> (module SideTable)
val redund_key : ('a * Num.num) list -> ('a * Num.num) list
val redund_add :
  (mon * Num.num) list * Num.num * 'a ->
  (Num.num * 'a) CombMap.t -> (Num.num * 'a) CombMap.t
val redund_index :
  ((mon * Num.num) list * Num.num * 'a) list -> (Num.num * 'a) CombMap.t
val check_one_redund :
  (Num.num * 'a) CombMap.t -> (mon * Num.num) list * Num.num * 'b -> bool
val keep_one_nonredund :
  index:(Num.num * 'a) CombMap.t ->
  ((mon * Num.num) list * Num.num * 'a) list ->
  ((mon * Num.num) list * Num.num * 'a) list
val merge_one_nonredund :
  cmp_w:((mon * Num.num) list * Num.num * 'a ->
         (mon * Num.num) list * Num.num * 'a -> int) ->
  ((mon * Num.num) list * Num.num * 'a) list ->
  ((mon * Num.num) list * Num.num * 'a) list ->
  ((mon * Num.num) list * Num.num * 'a) list
val no_scope_viol :
  cmp_v:(Defs.VarSet.elt -> Defs.VarSet.elt -> Defs.var_scope) ->
  upward_of:(Defs.VarSet.elt -> Defs.VarSet.elt -> bool) ->
  bvs:Defs.VarSet.t -> (mon * 'a) list * 'b * 'c -> bool
val no_scope_viol_atom :
  cmp_v:(Defs.VarSet.elt -> Defs.VarSet.elt -> Defs.var_scope) ->
  upward_of:(Defs.VarSet.elt -> Defs.VarSet.elt -> bool) ->
  bvs:Defs.VarSet.t -> w_atom -> bool
val quant_viol :
  (Defs.VarSet.elt -> bool) ->
  (Defs.VarSet.elt -> Defs.VarSet.elt -> int) ->
  storeable:bool ->
  Defs.VarSet.t ->
  mon -> (mon * 'a) list -> bool
val split_formula :
  w_atom list -> w list * w list * (w * w) list * (w * w) list
val split_flatten :
  ?charge:(int -> unit) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  NumDefs.atom list -> w list * w list * (w * w) list * (w * w) list
val direct_opti :
  ((mon * Num.num) list * 'a * 'b) *
  ((mon * Num.num) list * 'c * 'd) ->
  (Defs.VarSet.elt * Defs.VarSet.t * bool *
   ((mon * Num.num) list * 'a * 'b) *
   ((mon * Num.num) list * 'c * 'd))
  option
val trans_wset :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  (mon * (WSet.t * WSet.t)) list ->
  bool -> ((mon * Num.num) list * Num.num * Defs.loc) list -> WSet.t
val row_charge : ?on_limit:(int -> unit) -> int option -> int -> unit
val trans_affine :
  ?charge:(int -> unit) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  ineqs ->
  is_lhs:bool ->
  ((mon * Num.num) list * Num.num * Defs.loc) list ->
  (Num.num * Defs.loc) CombMap.t
type quant_viol_response =
    Store_viol of Defs.VarSet.t
  | Fail_viol of Defs.VarSet.t
  | Ignore_viol
type num_solution = w_subst * ineqs * optis * suboptis

type solve_eqn_result = {
  state : num_solution;
  eqn : w list;
  ineqn : w list;
  implicits : w list;
  quant_viol : w_atom list;
  extremum_bounds : w list;
}

type proj_reducer =
  cmp_m:(mon -> mon -> int) ->
  ineqs ->
  w list ->
  w list ->
  w list * w list

(** Solve through the last implicit equality, returning the solved state,
    input equations and inequalities after substitution, implicit equations,
    quantifier violations and bounds supplied by extrema. *)
val solve_get_eqn :
  use_quants:quant_viol_response ->
  ?round_int:bool ->
  ?strict:bool ->
  ?charge:(int -> unit) ->
  ?reduce_pending:proj_reducer ->
  ?eqs:w_subst ->
  ?ineqs:ineqs ->
  ?eqs':w_subst ->
  ?optis:(w * w) list ->
  ?suboptis:(w * w) list ->
  ?eqn:w list ->
  ?ineqn:w list ->
  ?cnj:NumDefs.atom list ->
  ?cnj':w_atom list ->
  cmp_v:(Defs.VarSet.elt -> Defs.VarSet.elt -> int) ->
  cmp_w:(w -> w -> int) ->
  (Defs.VarSet.elt -> bool) ->
  solve_eqn_result
val solve :
  ?round_int:bool ->
  ?strict:bool ->
  ?charge:(int -> unit) ->
  ?reduce_pending:proj_reducer ->
  ?eqs:w_subst ->
  ?ineqs:ineqs ->
  ?eqs':w_subst ->
  ?optis:(w * w) list ->
  ?suboptis:(w * w) list ->
  ?eqn:w list ->
  ?ineqn:w list ->
  ?cnj:NumDefs.atom list ->
  ?cnj':w_atom list ->
  cmp_v:(Defs.VarSet.elt -> Defs.VarSet.elt -> int) ->
  cmp_w:(w -> w -> int) ->
  (Defs.VarSet.elt -> bool) -> w_subst * ineqs * (w * w) list * (w * w) list

(** [solve ~eqs ~ineqs ~eqn:(unsubst solved) ~ineqn], for equations [solved]
    that are already reduced. It adds [eqs] to [solved] and not the reverse,
    which is less work when [solved] is the larger. If every row is linear, the
    result and the rows charged are the same. *)
val solve_joined :
  ?charge:(int -> unit) ->
  solved:w_subst ->
  eqs:w_subst ->
  ineqs:ineqs ->
  optis:(w * w) list ->
  suboptis:(w * w) list ->
  ineqn:w list ->
  cmp_v:(Defs.VarSet.elt -> Defs.VarSet.elt -> int) ->
  cmp_w:(w -> w -> int) ->
  (Defs.VarSet.elt -> bool) -> w_subst * ineqs * (w * w) list * (w * w) list
val fvs_w : (mon * 'a) list * 'b * 'c -> Defs.VarSet.t
val fvs_2w :
  ((mon * 'a) list * 'b * 'c) *
  ((mon * 'd) list * 'e * 'f) -> Defs.VarSet.t
val fvs_w_atom : w_atom -> Defs.VarSet.t
val fvs_w_formula : w_atom list -> Defs.VarSet.t
val varset_intersects : Defs.VarSet.t -> Defs.VarSet.t -> bool
type eq_component = {
  representative : Defs.var_name;
  mutable parent : eq_component option;
  mutable members : Defs.var_name list;
  mutable size : int;
}
val eq_component_root : eq_component -> eq_component
val eq_components :
  ((MonMap.key * 'd) list * 'e * 'f) MonMap.t ->
  (Defs.var_name, eq_component) Hashtbl.t option
val close_vs_with_components :
  (Defs.VarSet.elt, eq_component) Hashtbl.t option ->
  Defs.VarSet.t -> Defs.VarSet.t
val joint_components_touch :
  (Defs.VarSet.elt, eq_component) Hashtbl.t ->
  (Defs.VarSet.elt, eq_component) Hashtbl.t ->
  Defs.VarSet.t -> Defs.VarSet.t -> bool
val implies_case :
  ?round_int:bool ->
  ?charge:(int -> unit) ->
  cmp_v:(Defs.VarSet.elt -> Defs.VarSet.elt -> int) ->
  cmp_w:(w -> w -> int) ->
  (Defs.VarSet.elt -> bool) ->
  w_subst ->
  ineqs ->
  w list ->
  ((mon * Num.num) list * Num.num * Defs.loc) list ->
  (w * w) list ->
  (((mon * Num.num) list * Num.num * Defs.loc) *
   ((mon * Num.num) list * Num.num * Defs.loc))
  list -> bool
val solve_scoped :
  use_quants:quant_viol_response ->
  ?charge:(int -> unit) ->
  eqs:w_subst ->
  ineqs:ineqs ->
  optis:(w * w) list ->
  suboptis:(w * w) list ->
  ?eqn:w list ->
  ?ineqn:w list ->
  ?cnj:NumDefs.atom list ->
  cmp_v:(Defs.VarSet.elt -> Defs.VarSet.elt -> int) ->
  cmp_w:(w -> w -> int) ->
  (Defs.VarSet.elt -> bool) ->
  (w_subst * ineqs * (w * w) list * (w * w) list) * w list * w list *
  w list * w_atom list
val extremum_arms :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  intro_cho_ineq:bool -> exact:bool -> w * w -> w_atom list list
val choice_arms :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  intro_cho_ineq:bool ->
  (w * w) list -> (w * w) list -> w_atom list list list
val case_split_limit_msg : string
val choice_arm_picks_cost : 'a list list -> int option
val choice_expansion_cost : 'a list list -> int option
val charge_choice_arms :
  cost:('a -> int option) -> charge:(int -> unit) -> 'a -> unit

(** The arms must use a common monomial order. For each duplicate pair,
    merge its guard calls into the matching arms of the first pair, even when
    the duplicate swaps the arms. The first pair keeps its arm order and
    source spans. *)
val dedup_extrema : (w * w) list -> (w * w) list
val choices :
  cost:(w_atom list list list -> int option) ->
  charge:(int -> unit) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  intro_cho_ineq:bool -> (w * w) list -> (w * w) list -> w_atom list list
val exists_linear_case :
  ?round_int:bool ->
  ?charge:(int -> unit) ->
  cmp_v:(Defs.VarSet.elt -> Defs.VarSet.elt -> int) ->
  cmp_w:(w -> w -> int) ->
  (Defs.VarSet.elt -> bool) ->
  (w_subst -> ineqs -> bool) ->
  w_subst -> ineqs -> w_atom list list list -> bool
val implies :
  ?round_int:bool ->
  ?charge:(int -> unit) ->
  cmp_v:(Defs.VarSet.elt -> Defs.VarSet.elt -> int) ->
  cmp_w:(w -> w -> int) ->
  (Defs.VarSet.elt -> bool) ->
  w_subst ->
  ineqs ->
  (w * w) list ->
  (w * w) list ->
  w list ->
  ((mon * Num.num) list * Num.num * Defs.loc) list ->
  (w * w) list ->
  (((mon * Num.num) list * Num.num * Defs.loc) *
   ((mon * Num.num) list * Num.num * Defs.loc))
  list -> bool
val implies_ineq :
  charge:(int -> unit) ->
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  cmp_w:(CombMap.key * Num.num * Terms.lc ->
         CombMap.key * Num.num * Terms.lc -> int) ->
  ineqs -> CombMap.key * Num.num * Terms.lc -> bool
val order_rows :
  (Defs.var_name -> Defs.var_name -> int) ->
  (mon * 'b) list * 'c * 'd -> (mon * 'e) list * 'f * 'g -> int
val make_cmp_with_clone :
  ?within:(Defs.var_name -> Defs.var_name -> int) ->
  Defs.quant_ops ->
  (Defs.var_name -> Defs.var_name -> int) *
  (unit -> Defs.var_name -> Defs.var_name -> int)
val make_cmp :
  ?within:(Defs.var_name -> Defs.var_name -> int) ->
  Defs.quant_ops -> Defs.var_name -> Defs.var_name -> int
val expand_eqineqs :
  ((MonMap.key * Num.num) list * Num.num * Defs.loc) MonMap.t ->
  ineqs -> NumDefs.atom list
type state = w_subst * ineqs * optis * suboptis
val empty_state :
  'a MonMap.t * 'b MonMap.t * 'c list * 'd list
val state_has_nonlinear :
  ((mon * 'a) list * 'b * 'c) MonMap.t *
  (('d * 'e) CombMap.t * ('f * 'g) CombMap.t) MonMap.t *
  (((mon * 'h) list * 'i * 'j) *
   ((mon * 'k) list * 'l * 'm))
  list *
  (((mon * 'n) list * 'o * 'p) *
   ((mon * 'q) list * 'r * 's))
  list -> bool
val formula_of_state :
  ((MonMap.key * Num.num) list * Num.num * Defs.loc) MonMap.t *
  ineqs *
  (((mon * Num.num) list * Num.num * Defs.loc) *
   ((mon * Num.num) list * Num.num * 'a))
  list *
  (((mon * Num.num) list * Num.num * Defs.loc) *
   ((mon * Num.num) list * Num.num * 'b))
  list -> NumDefs.atom list
val state_cmp_v : 'a -> 'a -> int
val state_cmp_w :
  (mon * Num.num) list * Num.num * Defs.loc ->
  (mon * Num.num) list * Num.num * Defs.loc -> int
val state_ordered :
  cmp_v:(Defs.var_name -> Defs.var_name -> int) ->
  ((mon * 'a) list * 'b * 'c) MonMap.t *
  ('d CombMap.t * 'e CombMap.t) MonMap.t *
  (((mon * 'f) list * 'g * 'h) *
   ((mon * 'i) list * 'j * 'k))
  list *
  (((mon * 'l) list * 'm * 'n) *
   ((mon * 'o) list * 'p * 'q))
  list -> bool
val rekey_state :
  ?charge:(int -> unit) ->
  cmp_v:(Defs.VarSet.elt -> Defs.VarSet.elt -> int) ->
  cmp_w:(w -> w -> int) ->
  w_subst * ineqs * (w * w) list * (w * w) list ->
  w_subst * ineqs * (w * w) list * (w * w) list
val state_has_case :
  ?round_int:bool ->
  ?charge:(int -> unit) ->
  (w_subst -> ineqs -> bool) ->
  w_subst * ineqs * (w * w) list * (w * w) list -> bool
val satisfiable_case_charged :
  charge:(int -> unit) ->
  ?round_int:bool ->
  ?state:w_subst * ineqs * (w * w) list * (w * w) list ->
  (w_subst -> ineqs -> bool) ->
  NumDefs.atom list -> w_subst * ineqs * (w * w) list * (w * w) list
val satisfiable_case_exn :
  ?max_rows:int ->
  ?round_int:bool ->
  ?state:w_subst * ineqs * (w * w) list * (w * w) list ->
  (w_subst -> ineqs -> bool) ->
  NumDefs.atom list -> w_subst * ineqs * (w * w) list * (w * w) list
val satisfiable_exn :
  ?max_rows:int ->
  ?round_int:bool ->
  ?state:w_subst * ineqs * (w * w) list * (w * w) list ->
  NumDefs.atom list -> w_subst * ineqs * (w * w) list * (w * w) list
val satisfiable_charged :
  charge:(int -> unit) ->
  ?round_int:bool ->
  ?state:w_subst * ineqs * (w * w) list * (w * w) list ->
  NumDefs.atom list ->
  (exn, w_subst * ineqs * (w * w) list * (w * w) list) Aux.choice
val satisfiable :
  ?max_rows:int ->
  ?round_int:bool ->
  ?state:w_subst * ineqs * (w * w) list * (w * w) list ->
  NumDefs.atom list ->
  (exn, w_subst * ineqs * (w * w) list * (w * w) list) Aux.choice
val abd_projection_limit_msg : string
val abduction_failed_msg : string
val contradictory_arm_msg : string

(** The search took an arm for dead code, and the answer leaves it live. *)
val discarded_arm_msg : string

(** No answer meets all requirements, even one that lets arms be dead. *)
val clash_msg : string
val intersect_integer_bound :
  Num.num option * Num.num option ->
  Num.num * Num.num -> Num.num option * Num.num option
val implies_cnj_charged :
  charge:(int -> unit) ->
  ?round_int:bool ->
  w_subst * ineqs * (w * w) list * (w * w) list -> NumDefs.atom list -> bool
val implies_cnj :
  ?max_rows:int ->
  ?round_int:bool ->
  w_subst * ineqs * (w * w) list * (w * w) list -> NumDefs.atom list -> bool
val project_exists_charged :
  charge:(int -> unit) ->
  ?round_int:bool ->
  ?exact:bool ->
  vars:Defs.VarSet.t -> NumDefs.atom list -> NumDefs.atom list list
val project_exists :
  ?max_rows:int ->
  ?round_int:bool ->
  ?exact:bool ->
  vars:Defs.VarSet.t -> NumDefs.atom list -> NumDefs.atom list list
val atom_violations :
  (Defs.loc -> NumDefs.term -> NumDefs.term -> 'a) ->
  NumDefs.atom -> 'a list list
val integer_equalities_possible :
  ((mon * Num.num) list * Num.num * 'a) MonMap.t -> bool
(** Whether the test finds that the facts make a term an integer. [false]
    leaves that open. The test finds an integer combination of 1 and products
    of integer variables, plus a rational combination of equations. The
    equations are those among the facts, and those that the facts without
    products force by their bounds. Among the integers that it misses are:
    - one that needs an equation multiplied, or substituted into a product: with
      [x = n] it finds [x] and not [x * x];
    - one that needs a bound and an equation with a product together: [x] with
      [n * n = 1], [n * n + y = 1], [n <= x] and [x <= n + y];
    - a minimum or maximum, and [1/2 n * (n + 1)].

    Raises [Projection_limit] when a product is too large to expand. *)
val integer_term_modulo : NumDefs.formula -> NumDefs.term -> bool
val bounded_integer_cover_points : int
val fvs_affine : 'a CombMap.t -> Defs.VarSet.t -> Defs.VarSet.t
val fvs_linear_state :
  ((mon * 'a) list * 'b * 'c) MonMap.t ->
  ('d CombMap.t * 'e CombMap.t) MonMap.t -> Defs.VarSet.t
val bounded_integer_cell_possible :
  ?on_limit:bool -> charge:(int -> unit) -> budget:int ref -> w_subst -> ineqs -> bool
val satisfiable_sorted_charged :
  charge:(int -> unit) ->
  ?on_limit:bool -> ?max_points:int -> NumDefs.atom list -> bool
val satisfiable_sorted :
  ?max_rows:int -> ?max_points:int -> NumDefs.atom list -> bool
(** The Farkas dual that {!affine_validity} projects: its private
    multipliers, then the conjunction over them and the coefficients.
    Raises [Nonlinear_elimination] when a row is not linear. *)
val affine_validity_dual :
  fresh:(unit -> Defs.var_name) ->
  Defs.loc ->
  ((Defs.var_name * Num.num) list * Num.num) Defs.VarMap.t ->
  (Defs.var_name * Num.num) list ->
  ((mon * Num.num) list * Num.num * 'a) MonMap.t ->
  ineqs -> Defs.VarSet.t * NumDefs.atom list
(** Raises [Nonlinear_elimination] when a row is not linear, and
    [Invalid_argument] when no inequality of the template is valid. *)
val affine_validity :
  fresh:(unit -> Defs.var_name) ->
  charge:(int -> unit) ->
  Defs.loc ->
  ((Defs.var_name * Num.num) list * Num.num) Defs.VarMap.t ->
  (Defs.var_name * Num.num) list ->
  ((mon * Num.num) list * Num.num * 'a) MonMap.t ->
  ineqs -> NumDefs.atom list
val coordinate_interval :
  ((mon * Num.num) list * Num.num * 'a) MonMap.t ->
  ((Num.num * 'b) CombMap.t * (Num.num * 'c) CombMap.t) MonMap.t ->
  Num.num Defs.VarMap.t -> Defs.var_name -> Num.num option * Num.num option
val nearest_in_interval :
  Num.num option * Num.num option -> Num.num -> Num.num
type subst = (NumDefs.term * Defs.loc) Defs.VarMap.t
val subst_num_formula : subst -> NumDefs.formula -> NumDefs.formula
val subst_formula : Terms.subst -> NumDefs.formula -> NumDefs.formula
type residual_eq_kind =
  | Nonlinear_eq
  | Held_int_eq of Defs.var_name
  | Linear_eq

val separate_subst_charged :
  charge:(int -> unit) ->
  Defs.quant_ops ->
  ?no_csts:bool ->
  ?avoid:Defs.VarSet.t ->
  ?keep:Defs.VarSet.t ->
  ?keep_uni:bool ->
  ?bvs:Defs.VarSet.t ->
  apply:bool ->
  NumDefs.formula ->
  Terms.subst * NumDefs.term Defs.VarMap.t * NumDefs.formula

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

(** Like {!separate_subst}, and also classifies each residual equation emitted
    from the solved system by the monomial degrees and integer-sort check of
    its normalized row, without rebuilding polynomials. *)
val separate_subst_classified :
  Defs.quant_ops ->
  ?no_csts:bool ->
  ?avoid:Defs.VarSet.t ->
  ?keep:Defs.VarSet.t ->
  ?keep_uni:bool ->
  ?bvs:Defs.VarSet.t ->
  apply:bool ->
  NumDefs.formula ->
  Terms.subst * NumDefs.term Defs.VarMap.t * NumDefs.formula *
  (residual_eq_kind * NumDefs.atom) list
