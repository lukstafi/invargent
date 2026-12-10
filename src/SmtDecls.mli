(** Fail-closed analyzer of opaque SMT-LIB declarations (such as
    [-horn_model] [define-fun]s) for {!Checker.query}'s solver routing and
    rational-vs-real soundness guard.

    Recognised forms (closed, fail-closed):
    - Model extraction ({!define_funs}, {!define_funs_named}, and
      {!defined_name}): shares the same SMT-LIB 2 lexer (whitespace, [;]
      line comments, parentheses, simple and [|quoted|] symbols,
      numerals/decimals, [#b]/[#x] bitvector literals, [:keywords], and
      ["..."] string literals with [""] escapes). {!define_funs_named}
      (and {!define_funs}, which projects its slices) extracts verbatim
      unquoted [(define-fun ...)] s-expressions at top level or as direct
      children of a top-level [(...)] or [(model ...)] container, pairing
      each with its unquoted simple or [|quoted|] symbol name (or [None]
      when the name token is missing or not a symbol, such as an unquoted
      [:keyword]) and skipping top-level atoms and other balanced commands
      (such as [define-fun-rec] or [declare-fun]). It deliberately does not
      fish [define-fun]s out of arbitrary nested s-expressions, does not
      treat quoted [|define-fun|] or [|model|] as command/container heads,
      and fails closed ([Error]) on any lexical error (unterminated string,
      malformed quoted symbol or backslash inside [|...|], unrecognised
      token) or unbalanced parentheses anywhere in the input.
      {!defined_name} reads a single balanced [(define-fun <sym> ...)]
      s-expression via the same lexer and returns [Some <sym>] (unquoted)
      for a simple or [|quoted|] symbol name, rejecting unquoted
      [:keywords], trailing tokens, lexical errors, and unbalanced
      parentheses with [None].
    - Top-level: each declaration string must parse as a single
      [(define-fun <sym> ((<param> <sort>) ...) <ret-sort> <body>)] with
      SMT-LIB whitespace, [;] line comments, simple or [|quoted|] symbols,
      integer/decimal literals (at most 1000 digits), [#b]/[#x] bitvector
      literals, and parenthesis depth at most 4096. Any other command,
      trailing token, parse error, duplicate function name, or redefinition
      of a built-in operator fails closed globally ([unsafe_facts] in the
      summary's global facts), affecting every obligation.
    - Per-predicate scoping: each valid [define-fun] accumulates its own
      {!facts} merged transitively with every earlier [define-fun] it
      references. {!Checker.query} merges {!global_facts} with the facts of
      every predicate referenced by the obligation (failing closed if a
      referenced predicate is missing while declarations are non-empty).
    - Sorts: [Real], [Int], [Bool], [Ty], [Ord], [Lat], and
      [(_ BitVec <k>)] with [k > 0]. Any other sort fails closed
      ([unsafe_facts]).
    - Terms accepted without setting [has_nonlinear_real]: bound variables,
      numeric and bitvector literals, [true]/[false], [Ord]/[Lat] constants
      ([O_Bot], [O_Top], [L_Bot], [L_Top], [OC_*], [LC_*], [LC_cex_*]),
      earlier [define-fun]s from the same list (matching arity and compatible
      argument sorts; nullary constant helpers retain their folded constant),
      boolean connectives ([not], [and], [or], [=>], [xor], [ite], [=],
      [distinct]), comparisons ([<], [<=], [>], [>=]), linear arithmetic
      ([+], [-], [abs], [to_real], [to_int], [is_int], [div], [mod],
      [((_ divisible <k>) <int>)] with [k > 0], [*] on [Int] or with at most
      one non-constant factor when [Real] is involved, [/] whose divisors all
      fold to nonzero rational constants within a 4096-bit folding cap),
      order/lattice/bitvector operations ([oleq], [lleq], [lleq_k*],
      [leq_k*], [ljoin], [lmeet], [bvor], [bvand], [bvnot], [concat],
      [LC_fn_*]), [Ty] constructors ([Fun], [T_*/<n>], [Ex<id>/<n>] without
      field-selector dots), parallel [let], [forall]/[exists], and term
      annotations [(! <body> ...)] whose attributes are drawn solely from
      non-semantic solver hints ([:weight <numeral>], [:qid <sym>],
      [:skolemid <sym>], [:pattern (<terms>)], [:no-pattern <term>]).
      [forall]/[exists] set [has_quantifier], and set [has_real_quantifier]
      when any binder has sort [Real], [Ty], or an unrecognised sort.
    - Known quantifier-free nonlinear [Real] operations ([*] with two or more
      non-constant numeric factors when [Real] is involved, and [/] with a
      non-constant, zero, or over-cap divisor) set [has_nonlinear_real] only.
      Constant folding stops conservatively before exceeding 4096 bits,
      degrading the folded result to non-constant integer or linear real.
    - Deliberately unrecognised constructs (e.g., Z3 [lambda], [^] or other
      unallowlisted operators/functions, [Ty] field selectors, annotated
      terms with other attributes such as [:named], indexed terms other than
      [(_ divisible k)], [as], [match], string literals, duplicate
      parameters/binders, sort mismatches, and unbound symbols) fail closed
      as [unsafe_facts] (setting [has_nonlinear_real], [has_quantifier],
      and [has_real_quantifier]) because opaque constructs such as Z3
      [lambda] equality can hide [Real] quantification.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2026
*)

(** Conservative soundness flags collected for one declaration or obligation. *)
type facts = {
  has_nonlinear_real : bool;
  has_quantifier : bool;
  has_real_quantifier : bool;
}

val empty_facts : facts
val unsafe_facts : facts
val merge_facts : facts -> facts -> facts

(** Analyzed summary of a list of SMT-LIB declarations, scoped by defined
    function name together with global fail-closed facts. *)
type summary

val empty_summary : summary

(** Whether the analyzed declaration list was non-empty. *)
val has_decls : summary -> bool

(** Global facts that apply to every obligation regardless of which
    predicates it references (set to {!unsafe_facts} on a top-level parse
    error, non-[define-fun] command, duplicate name, or built-in
    redefinition). *)
val global_facts : summary -> facts

(** Union of global facts and the facts of every defined function in the
    summary. *)
val facts_of_summary : summary -> facts

(** Facts for a single predicate name merged with {!global_facts}. Fails
    closed as {!unsafe_facts} when the predicate is absent from a non-empty
    summary. *)
val facts_for_pred : summary -> string -> facts

(** Analyze SMT-LIB declarations in order, propagating per-function facts
    transitively across calls to earlier [define-fun]s. *)
val analyze : string list -> summary

(** Extract each unquoted [(define-fun ...)] s-expression verbatim from a
    solver's SMT-LIB model output together with its unquoted symbol name
    (or [None] when the name token is missing or not a symbol), skipping
    comments and string literals via the shared lexer. Recognises bare
    top-level [define-fun]s as well as direct children of a top-level
    [(...)] or [(model ...)] container; returns [Error] on lexical errors
    or unbalanced parentheses. *)
val define_funs_named : string -> ((string option * string) list, string) result

(** Same as {!define_funs_named}, returning only the verbatim
    [(define-fun ...)] slices. *)
val define_funs : string -> (string list, string) result

(** Extract the unquoted function name from a single balanced
    [(define-fun <sym> ...)] s-expression using the shared lexer. Returns
    [None] for any other form, trailing tokens, lexical errors, or
    unbalanced parentheses. *)
val defined_name : string -> string option
