(** Pure replay analysis helpers for [call_inputs] and [guardless_callers] (#349).

    Lives inside [invargent_search] and operates directly on {!Quantifier.t},
    {!Problem.raw_branch}, and {!NumLogic} with no top-level mutable state.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** Whether [prem] is an external caller premise opening a recursive
    existential postcondition. *)
val opens_result_at_caller : is_rec_exchi:(int -> bool) -> Terms.formula -> bool

(** Decide which guard formulas are forced to be reachable by every legal
    assignment strategy under [branches]. Keeps [(Terms.formula * Terms.formula) list]
    so deferred retries can pass synthesized expanded contexts directly. *)
val forced_call_guard :
  Defs.quant_ops ->
  (Terms.formula * Terms.formula) list ->
  Terms.formula ->
  bool

(** Extract input-type samples for recursive predicates from call sites
    in [sites], preserving freshening order and {!Problem.raw_branch} records. *)
val call_input_samples :
  Quantifier.t ->
  Problem.raw_branch list ->
  Problem.raw_branch list ->
  Terms.sep_formula list

(** Strip numeric guards from external callers of recursive predicates.
    Returns [None] when no external caller carries a numeric guard; preserves
    each branch's [is_nonrec] flag. *)
val strengthen_guarded_callers :
  is_chiK:(int -> bool) ->
  Problem.raw_branch list ->
  Problem.raw_branch list option
