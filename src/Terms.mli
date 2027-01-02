(** Data structures and printing for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)
(** If [show_extypes = true], print existential type definitions in
    [gadti] signatures. Default [false]. *)
val show_extypes : bool ref
(** {2 Definitions} *)

val debug : bool ref

type cns_name =
| CNam of string
| Extype of int
| Record of string * string list
  (** The constructor of the record type of that name, with its fields in the
      order of the declaration, which is the order of its arguments (#991). *)
val tuple : cns_name
val check_constructor_name : (cns_name, Defs.loc * 'a) Hashtbl.t -> cns_name -> Defs.loc -> unit
val declare_constructor : (cns_name, Defs.loc * 'a) Hashtbl.t -> cns_name -> Defs.loc -> 'a -> unit
val numtype : cns_name
val integertype : cns_name
val booltype : cns_name
val stringtype : cns_name
val builtin_progseq : string

val sequence_operator : string
(** What an OCaml export calls for [e1; e2]. No program can bind it. *)

val sequence_operand : string
(** The variable of an exported [let] that stands for [e1; e2]. [pr_expr] prints
    that [let] in parentheses, as it prints a sequence. No program can bind it. *)

module CNames : (Set.S with type elt = cns_name)
val cnames_of_list : cns_name list -> CNames.t
val add_cnames : cns_name list -> CNames.t -> CNames.t

val init_types : CNames.t
val check_constructor_result : cns_name -> cns_name -> Defs.loc -> unit
val check_type_name :
  ?prim:bool -> (cns_name, Defs.loc * 'a) Hashtbl.t -> cns_name -> Defs.loc -> unit
val declare_type :
  ?prim:bool -> (cns_name, Defs.loc * 'a) Hashtbl.t -> cns_name -> Defs.loc -> 'a -> unit

type lc = Defs.loc

type pat =
    Zero of lc
  | One of lc
  | PVar of string * lc
  | PAnd of pat * pat * lc
  | PCons of cns_name * pat list * lc

val pat_loc : pat -> lc
(** The variable names bound by a pattern, prepended to [acc]. *)
val pat_vars : string list -> pat -> string list
(** How {!unwritable_pat} words the second of its reasons. *)
val only_name_after_as : string
(** What OCaml cannot write in the pattern, worded to follow "cannot", and the
    place where it stands: [!], or anything but a name after [as] (#985, #1476). *)
val unwritable_pat : pat -> (string * lc) option
(** Validate a [?[name]] field-split selection against the arm's pattern:
    [name] must appear beneath a constructor or tuple, and not on the
    right-hand side of [as]. Returns the binder's token location (#679). *)
val resolve_field_split_var : string -> pat -> (lc, string) result
(** Replace the [PVar] at [target_loc] inside a pattern (#679). *)
val replace_pat_var : lc -> pat -> pat -> pat
(** Keep only the ancestor constructors along the path to [target_loc],
    replacing sibling sub-patterns with wildcards (#679). *)
val prune_pat_to_var : lc -> pat -> pat

(** Which syntactic guard position a guard hole occupies (#432). *)
type guard_hole_kind =
| Guard_if
| Guard_eif
| Guard_when

(** What a hole [?] asks for (#432): a fill at an expression position, a
    case split at [match e with ?], [ematch e with ?], [function ?], or
    [efunction ?] (carrying the span of the whole split expression), a
    nested field split at [?[name]] inside a match arm (carrying the binder
    name, its pattern token location, the enclosing arm span, and the
    optional [when] guard span; #679), or a guard hole at [if ?], [eif ?],
    or [when ?]. *)
type hole_request =
| Fill
| Cases of lc
| Field_split of string * lc * lc * lc option
| Guard of guard_hole_kind

(** Integer arithmetic over operands of type ['e] (#992). A difference is a sum
    with an operand scaled by [-1]. *)
type 'e arith =
| Num of int
| NumAdd of 'e * 'e
| NumCoef of int * 'e

(** One conjunct of a [when] clause. [Guard_leq (a, b)] compares integers, and
    it is a premise of the clause. [Guard_bool e] has an [e] of type [Bool], and
    the clause learns nothing from it. *)
type 'e guard =
| Guard_leq of 'e * 'e
| Guard_bool of 'e

val map_arith : ('a -> 'b) -> 'a arith -> 'b arith
val map_guard : ('a -> 'b) -> 'a guard -> 'b guard
(** The operands in source order. *)
val arith_operands : 'e arith -> 'e list
val guard_operands : 'e guard list -> 'e list

(** [string option] at [Letrec] and [Letin] are documentation
    comments. ['a] and ['b] parameters stand for annotations, e.g. type
    annotations in the last stage of inference. *)
type ('a, 'b) expr =
| Var of string * lc
| Arith of ('a, 'b) expr arith * lc
| String of string * lc
| Cons of cns_name * ('a, 'b) expr list * lc
| App of ('a, 'b) expr * ('a, 'b) expr * lc
| Lam of 'b * ('a, 'b) clause list * lc
| ExLam of int * ('a, 'b) clause list * lc
| Letrec of string option * 'a * string * ('a, 'b) expr * ('a, 'b) expr * lc
| Letin of string option * pat * ('a, 'b) expr * ('a, 'b) expr * lc
| AssertFalse of lc
| Hole of hole_request * lc
| RuntimeFailure of ('a, 'b) expr * lc
| AssertLeq of ('a, 'b) expr * ('a, 'b) expr * ('a, 'b) expr * lc
| AssertEqty of ('a, 'b) expr * ('a, 'b) expr * ('a, 'b) expr * lc

and ('a, 'b) clause =
  pat * ('a, 'b) expr guard list * ('a, 'b) expr

(** [connected_by vars seed items] are the items connected to the variables [seed]
    through the variables [vars] of other items. *)
val connected_by : ('a -> Defs.VarSet.t) -> Defs.VarSet.t -> 'a list -> 'a list

(** How the parser writes [r.x] and [{r with x = e; …}] (#991):
    [let {x; _} = r in x] and [let {x = _; y = _y} = r in {x = e; y = _y}].
    [kept_field "y"] is that name [_y], which the lexer does not give to a
    variable. OCaml does. *)
val kept_field : string -> string
val is_kept_field : string -> bool
(** The constructor, the record and the field of an access. *)
val record_access : ('a, 'b) expr -> (cns_name * ('a, 'b) expr * string) option
(** The constructor and the record of an update, the fields that it keeps, and
    the others with their new values. *)
val record_update :
  ('a, 'b) expr ->
  (cns_name * ('a, 'b) expr * string list * (string * ('a, 'b) expr) list) option

val expr_loc : ('a, 'b) expr -> lc
val clause_loc : ('a, 'b) clause -> lc
(** Whether the clause of the function at the location comes from an
    or-pattern of its own. *)
val from_or_pattern : lc -> ('a, 'b) clause -> bool
(** Whether [name] occurs free in the expression, respecting shadowing by
    patterns and local bindings. *)
val expr_uses_var : string -> ('a, 'b) expr -> bool
(** The holes ([?]) of an expression in source order, including those in
    clause guards and in code that typing skips (#432). When [filter] is
    given, only holes whose request satisfies it are returned. *)
val expr_holes : ?filter:(hole_request -> bool) -> ('a, 'b) expr -> lc list
(** Recognizes the sentinel guard list placed by the parser for [if ?],
    [eif ?], and [when ?] (#432). *)
val guard_hole_of_guards :
  ('a, 'b) expr guard list -> (guard_hole_kind * lc) option
(** Recognizes the two-arm clause list lowered from [if ? then e1 else e2]
    and [eif ? then e1 else e2] (#432). *)
val guard_if_arms :
  ('a, 'b) clause list ->
  (guard_hole_kind * lc * ('a, 'b) expr * ('a, 'b) expr) option
(** [comparison_arms ineqs e1 e2 loc1 loc2] is the clause list of
    [if ineqs then e1 else e2] and of its [eif]. The [else] clause of a single
    comparison states the complement. *)
val comparison_arms :
  ('a, 'b) expr guard list -> ('a, 'b) expr -> ('a, 'b) expr ->
  lc -> lc -> ('a, 'b) clause list
(** Makes the two copies of the condition that [comparison_arms] repeats one
    expression again. The passes of the parser rebuild each copy, with patterns
    and packages of its own, while the checker finds a witness by the place of a
    call, which both copies have. *)
val share_condition : ('a, 'b) clause list -> ('a, 'b) clause list
(** The guards and the two branches of an expression that the OCaml export writes
    as one [if]: an [if] or [eif] over comparisons, or a [match] on [()] with a
    guarded clause and one without a guard. *)
val guarded_conditional :
  ('a, 'b) expr ->
  (('a, 'b) expr guard list * ('a, 'b) expr * ('a, 'b) expr) option
(** The values of the thesis's calculus, [v ::= K v̄ | λ(c̄)], with variables
    and literals, with arithmetic on values, and with a [let] or a [match]
    of values around values. Only the definition of a value is generalized
    (#261). *)
val is_value : ('a, 'b) expr -> bool
(** [let_rec_error x e loc]: the error and location of the first [let rec]
    that may not bind its right-hand side, among those inside [e] and then
    [let rec x = e] itself, at [loc]. A [let rec x] may bind the [v] of the
    thesis's [μx.v]: a function, a constructor applied to values, or another
    variable, possibly under local definitions. Evaluating [e] may store [x]
    in a constructor, but may neither return [x] nor inspect it, directly or
    through local names. [opens p] tells that the local [let] of pattern [p]
    opens an existential package, which inspects it. Only typing finds the
    openings, so a caller with an untyped program leaves [opens] out. *)
val let_rec_error :
  ?opens:(pat -> bool) -> string -> ('a, 'b) expr -> lc -> (string * lc) option
(** The same for the first refused [let rec] inside an expression. *)
val non_value_letrec :
  ?opens:(pat -> bool) -> ('a, 'b) expr -> (string * lc) option
val non_value_generalized_msg : string -> Defs.var_name list -> string

type alien_subterm =
  | Num_term of NumDefs.term
  | Order_term of OrderDefs.term
  | Lattice_term of LatticeDefs.term

type typ =
  | TVar of Defs.var_name
  | TCons of cns_name * typ list
  | Fun of typ * typ
  | Alien of alien_subterm

val num : NumDefs.term -> typ

type alien_atom =
  | Num_atom of NumDefs.atom
  | Order_atom of OrderDefs.atom
  | Lattice_atom of LatticeDefs.atom

type atom =
  | Eqty of typ * typ * lc
  | CFalse of lc
  | PredVarU of int * typ * lc
  | PredVarB of int * typ * typ * lc
  | NotEx of typ * lc
  | RetType of typ * typ * Defs.loc
  | A of alien_atom

val a_num : NumDefs.atom -> atom

type formula = atom list
type typ_scheme = Defs.var_name list * formula * typ

(** A type scheme written on a [let] or [let rec] definition.
    [flexible = true] marks a precondition carrying [_], which lets
    inference add atoms and specialize variables (#468). *)
type written_scheme = {
  scheme : typ_scheme;
  flexible : bool;
}

(** Whether a scheme or constructor in an annotated program came from the
    source or was produced by inference. *)
type provenance =
  | Written
  | Inferred

type answer = Defs.var_name list * formula

(** User input expression. A [let rec] carries its written type scheme,
    if any. A name in the scheme that its own quantifier does not bind
    refers to the same name in the nearest enclosing written scheme. *)
type uexpr = (written_scheme option, unit) expr

(** Applies the function to each immediate subexpression, the operands of
    clause guards included. *)
val map_subexprs : (('a, 'b) expr -> ('a, 'b) expr) -> ('a, 'b) expr -> ('a, 'b) expr

(** [map_written_schemes f bound e] replaces the written scheme of each local
    [let rec] in [e], outermost first, by [f bound' x loc scheme]. [bound']
    adds to [bound] the variables quantified by the enclosing local
    schemes. *)
val map_written_schemes :
  (Defs.VarSet.t -> string -> lc -> typ_scheme -> typ_scheme) ->
  Defs.VarSet.t -> uexpr -> uexpr

(** How a local [let rec] gets its scheme after constraint generation:
    either from an inferred/flexible predicate variable [chi_id], or directly
    from its rigid written scheme without allocating a predicate (#349). *)
type local_scheme_ref =
  | Local_chi of int * provenance
  | Local_rigid of typ_scheme

(** Post-constraint generation expression: scheme reference for each [let rec]
    expression, and variables standing for the argument and return type of
    each [function] expression. *)
type iexpr = (local_scheme_ref, (Defs.var_name * Defs.var_name)) expr

(** The argument and the return type of a [Lam]. Spare types are for an OCaml
    export that does not compile without them. [recovered] has the two types
    where simplification left one unknown and the constraint tells more. *)
type lam_types =
  { lam_arg : typ; lam_ret : typ; spare : bool; recovered : (typ * typ) option }

(** The annotation, besides providing the type scheme, tells whether
    nested type schemes have free variables in scope of the
    scheme, and whether the scheme was written. *)
type texpr = (typ_scheme * bool * provenance, lam_types option) expr
val tdelta : typ
val tdelta' : typ

val return_type : typ -> typ
val arg_types : typ -> typ list

val cns_str : cns_name -> string

val extype_id : int ref
val predvar_id : int ref

(** {3 Mapping and folding over types.} *)
type typ_map = {
  map_tvar : Defs.var_name -> typ;
  map_tcons : string -> typ list -> typ;
  map_exty : int -> typ list -> typ;
  map_fun : typ -> typ -> typ;
  map_alien : alien_subterm -> typ
}

type 'a typ_fold = {
  fold_tvar : Defs.var_name -> 'a;
  fold_tcons : string -> 'a list -> 'a;
  fold_exty : int -> 'a list -> 'a;
  fold_fun : 'a -> 'a -> 'a;
  fold_alien : alien_subterm -> 'a
}

val typ_id_map : typ_map

val typ_make_fold : ('a -> 'a -> 'a) -> 'a -> 'a typ_fold

val typ_map : typ_map -> typ -> typ

val typ_fold : 'a typ_fold -> typ -> 'a

(** {3 Zippers.} *)
type typ_dir =
| TCons_dir of cns_name * typ list * typ list
| Fun_left of typ
| Fun_right of typ
type typ_loc = {typ_sub : typ; typ_ctx : typ_dir list}

val typ_up : typ_loc -> typ_loc option
val typ_down : typ_loc -> typ_loc option
val typ_next : ?same_level:bool -> typ_loc -> typ_loc option
val typ_out : typ_loc -> typ

(** Set [extype_id] and [predvar_id] to [0]. *)
val reset_state : unit -> unit

(** Value declaration form in a parsed [.gadti] interface (#989). *)
type sig_val_kind =
  | Sig_external
  | Sig_external_val
  | Sig_val

(** What every value of a datatype satisfies (#983): names for its indices, in
    order, and a constraint on them. {!DatatypeInvariant} adds it to the
    constraint of each constructor, so only declarations carry it. *)
type datatype_invariant = Defs.var_name list * formula

(** [string option] stores the documentation comment appearing in
    front of a definition or declaration. *)
type struct_item =
| OrderDecl of string option * string list list * lc
| LatticeDecl of string option * string list list * lc
| TypConstr of string option * cns_name * Defs.sort list * datatype_invariant option * lc
| PrimTyp of string option * cns_name * Defs.sort list * string * lc
| ValConstr of
    string option * cns_name * Defs.var_name list * formula * typ list
    * cns_name * Defs.var_name list * lc
| PrimVal of
    string option * string * typ_scheme * (string, string) Aux.choice * lc
| LetRecVal of
    string option * string * uexpr * written_scheme option * uexpr list * lc
| LetVal of
    string option * pat * uexpr * written_scheme option * lc

(** The holes of a definition's body and tests (#432). When [filter] is
    given, only holes whose request satisfies it are returned. *)
val struct_item_holes : ?filter:(hole_request -> bool) -> struct_item -> lc list
(** Raise [Report_toplevel] if any [Field_split] hole was not attached to
    a [match]/[ematch]/[function]/[efunction] arm body (#679). *)
val check_unattached_field_splits : struct_item list -> unit

(** {2 Witnesses}

    A witness is the search's choice for a variable that the plain typing
    rules leave existential. The checker builds its definition and checks
    the obligation with it, so a wrong witness fails like any other
    conclusion. *)

(** What a placeholder variable of a witness stands for. *)
type wref =
  | WScheme of Defs.var_name
  (** A variable of the scheme instantiated at the use. *)
  | WScope of Defs.var_name
  (** A variable of an enclosing definition's scheme, by its name in the
      annotated program. In a witness for the type of a toplevel pattern's
      variable, a variable of the scheme published for it. *)
  | WOpened of pat * string * int list
  (** The variable at the path in the type of a program variable bound by
      the pattern (compared physically) of a package's opening or of an
      enclosing match arm. *)

(** The definition of a hidden variable of an instantiated scheme. *)
type wdef =
  | WEq of typ
  (** The variable equals the term. *)
  | WAbs of NumDefs.term
  (** The variable equals the absolute value of the term. *)

type witness = { wvar : Defs.var_name; wdef : wdef }

(** The placeholders of a group of witness terms. *)
type wrefs = (Defs.var_name * wref) list

(** The package type at an opening. A conditional chooses its sole numeric
    parameter with a strict guard on indices available before the opening. *)
type package_witness =
  | WParams of typ list
  | WIfLt of NumDefs.term * NumDefs.term * NumDefs.term * NumDefs.term

(** A published binding can use the same package at several arguments.
    Each replacement pairs the instance with its simplified existential body. *)
type package_views = (string * (typ * typ_scheme) list) list

(** The choices of the search in one toplevel definition: which package
    each [let ... in] opens, the parameters of an opened package, the copy
    of each variable of the constructor that a pattern (compared physically) or
    an opening introduces, the witnesses at uses of variables or constructors
    keyed by name and location, and the witnesses for free order or lattice variables
    introduced at local [let rec] definitions keyed by bound name and
    definition location. *)
type choices = {
  views : package_views;
  opened : (pat * int option) list;
  packages : (pat * (package_witness * wrefs)) list;
  copies : (pat * cns_name * (Defs.var_name * Defs.var_name) list) list;
  uses : ((string * lc) * (witness list * wrefs)) list;
  definitions : ((string * lc) * (witness list * wrefs)) list;
}

val no_choices : choices

(** A type consisting of a single variable of any sort. *)
val var_of_typ : typ -> Defs.var_name option

(** The variable at a path in a type: an argument index at each step. A join
    or a meet has two arguments, so [[0; 0]] leads to [f] in [Lev (f ⊔ A)]. *)
val var_at_path : typ -> int list -> Defs.var_name option

(** Represents both signature items and annotated structure items to
    be printed as OCaml source code. *)
type annot_item =
| IOrderDecl of string option * string list list * lc
| ILatticeDecl of string option * string list list * lc
| ITypConstr of string option * cns_name * Defs.sort list * datatype_invariant option * lc
| IPrimTyp of string option * cns_name * Defs.sort list * string * lc
| IValConstr of
    string option * cns_name * Defs.var_name list * formula * typ list
    * cns_name * typ list * provenance * lc
| IPrimVal of
    string option * string * typ_scheme * (string, string) Aux.choice * lc
| ILetRecVal of
    string option * string * texpr * typ_scheme *
      texpr list * choices * provenance * lc
| ILetVal of
    string option * pat * texpr * typ_scheme * (string * typ_scheme) list *
      choices * provenance * lc

(** The holes of an annotated definition's body and tests (#432). *)
val annot_item_holes : annot_item -> lc list

val nonidentity_bound_schemes :
  pat -> typ_scheme -> (string * typ_scheme) list -> (string * typ_scheme) list
(** A variable pattern that publishes the definition's own scheme is its
    identity instance. Return the published schemes excluding that instance. *)

val typ_size : typ -> int
val atom_size : atom -> int
val fvs_typ : typ -> Defs.VarSet.t
val fvs_typs : typ list -> Defs.VarSet.t
val fvs_atom : atom -> Defs.VarSet.t
val fvs_formula : formula -> Defs.VarSet.t
(** The listed variables, with those that the constraint and the types name. *)
val closed_vars : Defs.var_name list -> formula -> typ list -> Defs.var_name list
(** A toplevel scheme and the declaration of a constructor bind every variable that they
    name, listed after ∀ or not. The listed ones come first. *)
val closed_scheme : typ_scheme -> typ_scheme
val closed_cns_scheme :
  Defs.var_name list * formula * typ list * 'name * Defs.var_name list ->
  Defs.var_name list * formula * typ list * 'name * Defs.var_name list
val formula_loc : formula -> lc
val prim_constr_var : atom -> Defs.var_name option

(** {3 Formulas} *)

val atom_loc : atom -> lc

type subst = (typ * Defs.loc) Defs.VarMap.t
type hvsubst = Defs.var_name Defs.VarMap.t

(** Scope extension for a local [let rec] with scheme [(vs, phi, ty)] under
    enclosing scope predicate [in_scope]: returns [(outer, vs_set)] where
    [outer] holds the scheme's free variables not yet in scope (witnessed once
    for both body and continuation) and [vs_set] holds the scheme's quantified
    variables (in scope only inside the body, shadowing enclosing names). *)
val letrec_scope :
  in_scope:(Defs.var_name -> bool) -> typ_scheme ->
  Defs.VarSet.t * Defs.VarSet.t

type letrec_binding = {
  lr_witnesses : Defs.var_name list;
  lr_witness_sb : hvsubst;
  lr_ren_e2 : hvsubst;
  lr_ren_def : hvsubst;
  lr_sch : typ_scheme;
  lr_ws : Defs.var_name list;
  lr_phi_def : formula;
  lr_ty_def : typ;
}

(** Build the scope renamings, body instantiation, and bound scheme for a
    local [let rec] under enclosing variable renaming [ren]. The bound scheme
    [lr_sch] keeps the annotated quantifier list [vs] and substitutes only
    variables outside [vs] through [lr_ren_e2], so call witnesses naming [vs]
    resolve against the same variables in [Checker] and [Infer]. *)
val letrec_bind :
  renaming:(Defs.var_name list -> Defs.var_name list * hvsubst) ->
  hvsubst -> typ_scheme -> letrec_binding

type sep_formula = {
  cnj_typ : subst;
  cnj_num : NumDefs.formula;
  cnj_ord : OrderDefs.formula;
  cnj_lat : LatticeDefs.formula;
  cnj_so : formula
}
(** We could define [sep_formula = (subst, NumDefs.formula, ...)
    sep_sorts], but [sep_formula] is used frequently enough to earn
    a dedicated type. *)
type ('a, 'b, 'c, 'd, 'e) sep_sorts = {
  at_typ : 'a;
  at_num : 'b;
  at_ord : 'c;
  at_lat : 'd;
  at_so : 'e
}

(** Extract the numeric term of a numeric-sort type without evaluating
    {!NumDefs.term_sort}, avoiding polynomial expansion on large rational
    products. *)
val num_term_of : typ -> NumDefs.term option

(** Classification of a constructor-guard atom for numeric invariant
    derivation, shared between inference bounds and checker invariants. *)
type numeric_guard_atom =
  | Guard_num of NumDefs.atom
  | Guard_false of lc

val numeric_guard_atom : atom -> numeric_guard_atom option

val num_unbox : t2:typ -> Defs.loc -> typ -> NumDefs.term
val num_v_unbox : Defs.var_name -> Defs.loc -> typ -> NumDefs.term
val order_unbox : t2:typ -> Defs.loc -> typ -> OrderDefs.term
val lattice_unbox : t2:typ -> Defs.loc -> typ -> LatticeDefs.term
val subst_atom : ?scale_num:(int -> int -> NumDefs.term -> NumDefs.term) -> subst -> atom -> atom
val subst_formula : ?scale_num:(int -> int -> NumDefs.term -> NumDefs.term) -> subst -> formula -> formula
val hvsubst_formula : hvsubst -> formula -> formula
val subst_fo_atom : subst -> atom -> atom
val subst_fo_formula : subst -> formula -> formula
val fvs_sb : subst -> Defs.VarSet.t
val eq_atom : atom -> atom -> bool
val subformula : formula -> formula -> bool
(** [subformulas_among rows phi] lists the second components of the [rows]
    whose formula is a {!subformula} of [phi], in the order of [rows]. Apply it
    to [rows] once and to many formulas. It numbers the distinct atoms as [rows]
    introduce them, and rows whose lowest-numbered atoms agree share the test of
    those atoms. [on_visit] is called for each atom looked up, compared or
    tested. *)
val subformulas_among :
  ?on_visit:(unit -> unit) -> (formula * 'a) list -> formula -> 'a list
val formula_inter : formula -> formula -> formula
val formula_diff : formula -> formula -> formula

val replace_loc_atom : lc -> atom -> atom
val replace_loc : lc -> formula -> formula

(** Substitutions of variables [delta] and [delta']. *)
val sb_typ_unary : typ -> typ -> typ
val sb_typ_binary : typ -> typ -> typ -> typ
val sb_atom_unary : typ -> atom -> atom
val sb_atom_binary : typ -> typ -> atom -> atom
val sb_phi_unary : typ -> formula -> formula
val sb_phi_binary : typ -> typ -> formula -> formula

val enc_funtype : typ -> typ list -> typ

(** Turn [a -> b -> c -> d] into [[a; b; c; d]] etc. and a
    non-function type into a singleton list. *)
val collect_argtys : typ -> typ list
(** Patterns of consecutive single-branch [Lam] and the first
    non-single-branch-[Lam] expression, stopping before a [function ?]
    split request. *)
val collect_lambdas : ('a, 'b) expr -> pat list * ('a, 'b) expr
(** Arguments and the resulting function in reverse order of
    application: turn [((a b) c) d] into [a; b; c; d] etc., stopping at
    an explicit [match]/[ematch] split application or a {!guarded_conditional}. *)
val collect_apps : ('a, 'b) expr -> ('a, 'b) expr list

(** Connected component(s) of the hypergraph spanned on variables,
    containing the given variables. [validate] should raise
    [Contradiction] when a result is incorrect. *)
val connected :
  ?validate:(formula -> unit) ->
  Defs.var_name list -> answer -> answer


(** {2 Substitutions and unification} *)

exception Contradiction of Defs.sort * string * (typ * typ) option * lc
exception NoAnswer of Defs.sort * string * (typ * typ) option * lc
exception Suspect of formula * lc
(** The message of the [Contradiction] for a match arm that no value reaches. *)
val unreachable_arm_msg : string
(** The message that refuses a published type with a {!recursive_package}. *)
val recursive_package_msg : string
(** Change [Contradiction] to [NoAnswer] and vice-versa, identity on
    other exceptions. *)
val convert : exn -> exn

val subst_typ : ?scale_num:(int -> int -> NumDefs.term -> NumDefs.term) -> subst -> typ -> typ
val hvsubst_typ : hvsubst -> typ -> typ
val subst_sb : sb:subst -> subst -> subst
val hvsubst_sb : hvsubst -> subst -> subst
val update_sb : more_sb:subst -> subst -> subst
val update_one_sb : Defs.var_name -> (typ * Defs.loc) -> subst -> subst
(** [subst] must be a renaming of variables. *)
val revert_renaming : subst -> subst
(** Union/conjunction of sort-separated formulas, additionally
    perform an update of the term substitution. *)
val update_sep :
   ?typ_updated:bool -> more:sep_formula -> sep_formula -> sep_formula
(** Separate atoms into their sorts. Fails with [Assert_failure] on
    type-sort [Eqty] atoms that are not solved-form equations; see internal
    [sep_unsolved] in [Terms.ml] for unsolved type equations. *)
val sep_formulas : formula -> sep_formula
val unsep_formulas : sep_formula -> formula
val map_in_subst : (typ -> typ) -> subst -> subst
(** Substitute constants, and generally subterms identical to a term,
    with another term. [loc] is not used. *)
val c_subst_typ : (typ * (typ * lc)) list -> typ -> typ

(** Exact sort. Distinguishing integer from rational polynomials can
    require expansion. *)
val typ_sort : typ -> Defs.sort

(** Sort classes depend only on the outer term and any variable's sort. *)
val typ_is_type : typ -> bool
val typ_is_numeric : typ -> bool
val typ_is_order : typ -> bool
val typ_is_lattice : typ -> bool

(** A term fits its own sort, and integer terms also fit [Num_sort].
    Only an [Int_sort] requirement can require polynomial expansion. *)
val typ_fits_sort : typ -> Defs.sort -> bool

val atom_sort : atom -> Defs.sort

(** Register variable as [NotEx]. *)
val register_notex : Defs.var_name -> unit
(** [use_quants] whether to check for quantifier violations. [bvs] are
    variables that are parameters of invariants (or are candidates for
    such in the partial answer). The first element of returned triple
    is the unifier, the second are numeric constraints including
    equations, the third one are predicate variables and [NotEx]
    atoms. The substitution is not applied to the third element
    atoms! [on_visit] is called for each binding inspected to find the ones
    that a new binding rewrites. *)
val unify :
  ?use_quants:bool -> ?bvs:Defs.VarSet.t ->
  ?sb:subst -> ?on_visit:(Defs.var_name -> unit) -> Defs.quant_ops ->
  atom list -> sep_formula
(** Adds to a type mismatch that [solve] raised for this formula the two places
    that give one type two shapes, if it finds them. The location that the
    search compares stays. *)
val name_both_places : atom list -> exn -> exn
val solve_retypes :
  ?use_quants:bool -> ?bvs:Defs.VarSet.t ->
  sb:subst -> Defs.quant_ops ->
  atom list -> sep_formula
val solve :
  ?use_quants:bool -> ?bvs:Defs.VarSet.t ->
  ?sb:subst -> Defs.quant_ops ->
  atom list -> sep_formula
val assoc_to_formula : (Defs.var_name * (typ * Defs.loc)) list -> formula
val to_formula : subst -> formula
(** Find the atoms in the formula which are valid substitutions. *)
val subst_of_cnj :
  ?elim_uni:bool -> Defs.quant_ops -> formula -> subst * formula
val combine_sbs :
  ?use_quants:bool -> ?bvs:Defs.VarSet.t ->
  Defs.quant_ops ->
  ?more_phi:formula -> subst list -> sep_formula
val subst_solved :
  ?use_quants:bool -> ?bvs:Defs.VarSet.t ->
  Defs.quant_ops ->
  subst -> cnj:subst -> sep_formula
val cleanup :
  Defs.quant_ops -> Defs.var_name list -> subst ->
  Defs.var_name list * subst

(** {2 Global tables} *)

type sigma =
  (cns_name, Defs.var_name list * formula * typ list *
               cns_name * Defs.var_name list)
    Hashtbl.t

val sigma : sigma
(** Clear all named ([CNam _]) bindings from [sigma], keeping [Extype _]
    packages intact, and reinstall the built-in [True] and [False]
    constructors. *)
val reset_user_constructors : unit -> unit
val ex_type_chi : (int, int) Hashtbl.t
val all_ex_types : (int * lc) list ref

val builtin_gamma : (string * typ_scheme) list
val ty_unit : typ
val ty_string : typ

val fresh_typ_var : unit -> Defs.var_name
val fresh_num_var : unit -> Defs.var_name
val fresh_var : Defs.sort -> Defs.var_name
val freshen_var : Defs.var_name -> Defs.var_name
(** Run [f] and then reset the fresh variable counter, so that later
    variables keep their identifiers, and the program's printed types their
    names. The variables [f] makes may serve only as opaque keys
    afterwards. *)
val preserving_fresh_ids : (unit -> 'a) -> 'a

(** [save_fresh_names ()] returns a function that takes back every variable
    made fresh since, with the tables that its number indexes. Packages are not
    included. *)
val save_fresh_names : unit -> unit -> unit

(** {2 Printing} *)

val catches_all : ('a, 'b) clause -> bool
val pr_export_pat :
  ?export_cons_name:(cns_name -> string) ->
  ?export_var:(string -> string) ->
  ?export_pat_type:(pat -> (Format.formatter -> unit) option) ->
  ?export_record:(cns_name -> bool) ->
  (bool * string) list -> Format.formatter -> pat -> unit
val pr_pat : Format.formatter -> pat -> unit

type ('a, 'b) pr_expr_annot =
  | LetRecNode of 'a
  | LamNode of 'b
  | FunNode of 'b
  | MatchVal of 'b
  | MatchRes of 'b
  | LamOpen of 'b
  | FunOpen of 'b
  | MatchValOpen of 'b
  | MatchResOpen of 'b
  | LetInOpen of 'b
  | LetInNode of 'b

(** Prints the clauses of one source clause as one, with its or-pattern, if
    [joins_alternatives] holds between them and their actions print alike.
    Otherwise each is a clause. A record for which [export_record] does not
    hold is written as a constructor. [export_record_type] gives the type to
    write with a record whose fields do not tell it. *)
val pr_expr :
  ?export_num:(string * string * string * string * string) ->
  ?export_if:(string * string * string) ->
  ?export_bool:((bool * string) list) ->
  ?export_cons_name:(cns_name -> string) ->
  ?export_var:(string -> string) ->
  ?export_progseq:(string * string * string) ->
  ?export_runtime_failure:string ->
  ?branch_result_type:('b -> bool) ->
  ?export_refutation:('b -> (Format.formatter -> unit) option) ->
  ?export_cons_type:(('a, 'b) expr -> (Format.formatter -> unit) option) ->
  ?export_pat_type:(pat -> (Format.formatter -> unit) option) ->
  ?export_pat_vars:(pat -> ((Format.formatter -> unit) * (Format.formatter -> unit)) option) ->
  ?export_record:(cns_name -> bool) ->
  ?export_record_type:(cns_name -> (Format.formatter -> unit) option) ->
  ?joins_alternatives:(('a, 'b) clause -> ('a, 'b) clause -> bool) ->
  (Format.formatter -> ('a, 'b) pr_expr_annot -> unit) ->
  Format.formatter -> ('a, 'b) expr -> unit
val pr_uexpr : Format.formatter -> uexpr -> unit
val pr_iexpr : Format.formatter -> iexpr -> unit
val pr_atom : Format.formatter -> atom -> unit
val pr_formula : Format.formatter -> formula -> unit
val pr_ty : Format.formatter -> typ -> unit
val pr_alien_ty : Format.formatter -> alien_subterm -> unit
val pr_sort : Format.formatter -> Defs.sort -> unit
val pr_cns : Format.formatter -> cns_name -> unit
val pr_typscheme :
  Format.formatter -> typ_scheme -> unit
val pr_typscheme_unique_conjuncts :
  Format.formatter -> typ_scheme -> unit
val pr_binding : package_views -> string -> Format.formatter -> typ_scheme -> unit

(** Outermost package occurrences in a type. *)
val package_instances : typ -> typ list

(** A package that the scheme mentions, directly or in the content of another
    package, and that contains itself in the same way. The [∃]
    notation writes a package as its content, so it cannot write such a
    scheme. *)
val recursive_package : typ_scheme -> int option

(** Instantiate a package with distinct formal variables, avoiding capture
    of the enclosing scheme's variables. *)
val package_body : typ_scheme -> typ list ->
  Defs.var_name list * formula * typ list * cns_name * typ list -> typ_scheme option
val pr_written_scheme :
  Format.formatter -> written_scheme -> unit
val pr_ans :
  Format.formatter -> answer -> unit
val pr_subst : Format.formatter -> subst -> unit
val pr_hvsubst : Format.formatter -> hvsubst -> unit
val pr_typ_dir : Format.formatter -> typ_dir -> unit
val pr_typ_loc : Format.formatter -> typ_loc -> unit
val pr_struct_item : Format.formatter -> struct_item -> unit
val pr_program : Format.formatter -> struct_item list -> unit
val pr_sig_item : Format.formatter -> annot_item -> unit
val pr_signature : Format.formatter -> annot_item list -> unit
val pr_exception : Format.formatter -> exn -> unit
val pr_to_str : (Format.formatter -> 'a -> unit) -> 'a -> string

val parser_more_items : struct_item list ref
(** Declares the package type of a written existential, given its variables,
    formula, type and parameters. Returns its number. *)
val declare_package :
  Defs.var_name list * formula * typ * Defs.var_name list -> lc -> int
(** The type with a package type of its own in place of each written
    existential. The table has the copies made so far, by original number. *)
val copy_packages : (int, int) Hashtbl.t -> lc -> typ -> typ
val parser_typ_constrs : (cns_name, lc * int) Hashtbl.t
val parser_val_constrs : (cns_name, lc * int) Hashtbl.t
(** Declarations that an interface may use without repeating them. An action of
    ocamlyacc takes no argument, so {!Interface.parse_lexbuf} sets this for the
    parser and restores it. Programs are parsed with none. *)
val parser_context : struct_item list ref
val parser_last_typ : int ref
val parser_last_num : int ref

(** {2 Nice variables} *)

val index_sorts :
  (cns_name * Defs.sort list) list -> cns_name -> Defs.sort list option
(** Whether a source names a type that the lookup lacks and that is not
    built in. *)
val undeclared_type : (cns_name -> Defs.sort list option) -> cns_name -> bool
(** Refuse a type with an index where the type of a value belongs, or with an
    argument of the wrong sort. An index alone is accepted, as a side of an
    equation. [whole] (default false) says that the lookup knows every
    declaration of the program: a type that it lacks is then refused, unless it
    is built in, and an [Array] that it lacks needs a type among its
    arguments. *)
val check_type_sorts :
  ?whole:bool -> (cns_name -> Defs.sort list option) -> lc -> typ -> unit
(** {!check_type_sorts} for the type of a value and its constraint. *)
val check_scheme_sorts :
  ?whole:bool -> (cns_name -> Defs.sort list option) -> lc -> typ_scheme -> unit
val constructor_parameters :
  (cns_name -> Defs.sort list option) -> (Defs.sort -> Defs.var_name) ->
  cns_name -> typ list -> lc -> Defs.var_name list * formula
(** The variables a [let] pattern binds, comma-separated, or ["_"]. *)
val item_name_of_pat : pat -> string
(** The name and location of a source item, as diagnostics report it. *)
val struct_item_name_loc : struct_item -> string * Defs.loc
(** The name and location of an annotated item, as diagnostics report it. *)
val annot_item_name_loc : annot_item -> string * Defs.loc
(** Refuse duplicate declarations, wrong sorts and undeclared types. [whole] is
    as in {!check_type_sorts}, but true by default: an interface passes false,
    since its program can have the declaration of a type. [context] (default none)
    has the datatypes that an interface leaves out. They give the parameters of
    a constructor their sorts, but refuse nothing. *)
val check_source_sorts :
  ?whole:bool -> ?context:struct_item list -> struct_item list -> struct_item list
val order_of_struct_items : struct_item list -> OrderDefs.poset
val order_of_annot_items : annot_item list -> OrderDefs.poset
val lattice_of_struct_items : struct_item list -> LatticeDefs.poset
val lattice_of_annot_items : annot_item list -> LatticeDefs.poset
val resolve_index_typ :
  ?lookup:(cns_name -> Defs.sort list option) ->
  ?future_lattice:LatticeDefs.poset ->
  order:OrderDefs.poset -> lattice:LatticeDefs.poset ->
  lc -> typ -> typ
val resolve_index_formula :
  ?lookup:(cns_name -> Defs.sort list option) ->
  ?future_lattice:LatticeDefs.poset ->
  order:OrderDefs.poset -> lattice:LatticeDefs.poset ->
  lc -> formula -> formula
val resolve_order_typ : OrderDefs.poset -> lc -> typ -> typ
val resolve_order_formula : OrderDefs.poset -> lc -> formula -> formula
val check_order_consts_typ : OrderDefs.poset -> lc -> typ -> unit
val check_order_consts_scheme : OrderDefs.poset -> lc -> typ_scheme -> unit
val check_lattice_consts_typ : LatticeDefs.poset -> lc -> typ -> unit
val check_lattice_consts_scheme : LatticeDefs.poset -> lc -> typ_scheme -> unit
val typ_uses_order : typ -> bool
val formula_uses_order : formula -> bool
val typ_uses_lattice : typ -> bool
val formula_uses_lattice : formula -> bool
val next_var : Defs.VarSet.t -> Defs.sort -> Defs.var_name
(** The [fvs] argument only lists additional variable names to
    consider "occupied" besides variables in the answer provided. *)
val nice_ans :
  ?sb:hvsubst -> ?fvs:Defs.VarSet.t -> answer -> hvsubst * answer
