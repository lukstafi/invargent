(** Stateless numeric query, projection, witness, and guard-refutation
    procedures over {!NumLogic} (#349).

    Shared by [Infer], [Contract], [Cycles], and [Invargent_search]
    inside [invargent_shared]. Every entry point takes its row limits
    explicitly and allocates no top-level mutable state.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

(** Propose a scalar key from upper bounds on the payload. The same [key]
    denotes the outer key in [admission] and [required] and the formal
    parameter in [post]. Only terms over [scope] can be exported. *)
val conditional_key :
  scope:Defs.VarSet.t -> key:Defs.var_name -> result:Defs.var_name ->
  admission:NumDefs.formula -> post:NumDefs.formula ->
  bands:NumDefs.formula list -> required:NumDefs.formula ->
  Defs.loc -> Terms.package_witness option

(** Feasibility of a numeric premise and a finite conjunction of
    admission => postcondition clauses. *)
val conditional_satisfiable :
  ?max_rows:int -> NumDefs.formula -> (NumDefs.formula * NumDefs.formula) list -> bool

(** Return a linear cell if it is equivalent under [admission] to the
    nonempty projection. No variable in [vars] may occur in the admission.
    Generated rows, case visits, and candidate implication checks draw
    from the same [max_rows] budget. *)
val project_single_cell :
  ?max_rows:int -> vars:Defs.VarSet.t -> admission:NumDefs.formula ->
  NumDefs.formula -> NumDefs.formula option

type common_result =
  | Covered
  | Uncovered of { exact : bool; none_covered : bool }

(** Search for a free observation satisfying [pre] and
    [forall keys. admission => exists witnesses. post] over sorted valuations
    (passing [max_rows] for multi-coordinate integer tuple checks). *)
val common_result_check :
  max_rows:int ->
  ?alternatives:NumDefs.formula list ->
  keys:Defs.VarSet.t -> witnesses:Defs.VarSet.t ->
  admissions:NumDefs.formula list -> post:NumDefs.formula -> NumDefs.formula ->
  common_result

(** Rational feasibility query used by cycle and hidden-extremum checks. *)
val common_result_possible :
  keys:Defs.VarSet.t -> witnesses:Defs.VarSet.t ->
  admissions:NumDefs.formula list -> post:NumDefs.formula -> NumDefs.formula -> bool

type quant_block =
  | Forall of Defs.VarSet.t
  | Exists of Defs.VarSet.t

(** Validity of [prefix . /\_{i} (admission_i => post_i)] over the rationals.
    [prefix] lists disjoint quantifier blocks from outermost to innermost.
    Raises [Invalid_argument] on overlapping blocks or unbound variables,
    and [NumLogic.Projection_limit] when [max_rows] is exhausted. *)
val quantified_clauses_valid :
  ?caller:string -> ?max_rows:int -> prefix:quant_block list ->
  (NumDefs.formula * NumDefs.formula) list -> bool

(** Sample a constant from a solution that respects the variables' sorts.
    With [integer], the term must also take an integer value. *)
val constant_witness :
  max_rows:int -> integer:bool -> NumDefs.term -> NumDefs.formula -> Defs.loc ->
  NumDefs.term option

(** Sample integer [inputs] and a payload reaching the live arm, meeting
    its call requirements and violating a successor atom at some admitted
    outer key. The atom may mention a rational key. At those inputs every
    admitted key must allow the payload. When some key excludes it, sample
    the remaining inputs and, at that input, the payloads that every key
    allows, breadth first. An inequality or a minimum has one way to be
    violated, an equation two, and a maximum three. All ways share one
    budget of samples, each an input with a payload: eight, and one more
    for each way after the first. Their order can decide which sample is
    returned. Pass [[]]
    when [admission] already fixes the inputs. Each band must be a single
    integer comparison. Return the sampled input equalities, payload and
    instantiated atom, or [None] on a miss or limit. The refutation
    is a shortcut: a step that exhausts the samples, or the [max_rows]
    cells built between them, goes to the search. [witness value inputs cell]
    finds a sample, the values of [value] and [inputs] at an integer point of
    [cell]. The default solves [cell]. A test gives one that fails, because no
    formula makes a lookup fail. *)
val refuted_package_bound :
  max_rows:int ->
  ?witness:(NumDefs.term -> NumDefs.term list -> NumDefs.formula -> Defs.loc ->
            (NumDefs.term * NumDefs.formula) option) ->
  inputs:NumDefs.term list -> result:Defs.var_name ->
  admission:NumDefs.formula -> post:NumDefs.formula -> bands:NumDefs.formula list ->
  required:NumDefs.formula -> successor:NumDefs.formula -> Defs.loc ->
  (NumDefs.formula * NumDefs.term * NumDefs.atom) option

(** All integer values in the rational projection of the disjuncts onto the
    term. Raises [NumLogic.Projection_limit] for unbounded or oversized
    projections. *)
val bounded_integer_points :
  max_rows:int -> max_points:int -> NumDefs.term -> NumDefs.formula list -> Defs.loc ->
  NumDefs.term list

(** Eliminate numeric variables outside [protected] that are defined by linear
    equations in a branch premise, returning the constraints that still
    restrict [protected]. *)
val residual_premise_guards :
  protected:Defs.VarSet.t -> NumDefs.formula -> NumDefs.formula

(** Verify that a numeric precondition is inhabited, using a fast concrete
    sorted-point probe followed by bounded rational and integer feasibility
    checks that fail closed on unwitnessed nonlinear or budget-limited integer
    guards. *)
val check_num_inhabited : max_rows:int -> Defs.loc -> NumDefs.formula -> unit

(** Prove that every solution of the premise extends to the goal, keeping
    the premise variables and [keep_vars] fixed. An inconclusive proof
    leaves the two compatibility groups separate. *)
val implies_projected :
  max_rows:int -> keep_vars:Defs.VarSet.t ->
  NumDefs.formula -> NumDefs.formula -> bool

(** Does the body require a restriction on a rigid index? [can_elim r v]
    permits a local variable [v] to depend on [r]. *)
val specializes_rigid :
  max_rows:int -> Defs.quant_ops -> is_rigid:(Defs.var_name -> bool) ->
  can_elim:(Defs.var_name -> Defs.var_name -> bool) ->
  NumDefs.formula -> NumDefs.formula -> bool

(** Decide whether every step satisfying [guard] and [step] leaves the
    recession cone of [guard] along [params]. *)
val refutes_recursive_step :
  ?max_rows:int ->
  params:(Defs.var_name * Defs.var_name) list ->
  guard:NumDefs.formula ->
  NumDefs.formula ->
  Defs.loc option
