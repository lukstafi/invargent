(** Search settings passed as explicit arguments to {!Invargent_search}.

    No setting in this library lives in a top-level reference. The adapter
    layer reads existing CLI references once into a value of {!t}.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** Which half of a predicate's answer {!t.on_answer} reports: the
    invariant (precondition) or the postcondition. *)
type answer_kind = Pre | Post

(** Schedule and loop settings. The defaults match the old search's
    [disj_step = [|1; 1; 2; 3; 4; 8|]] and [timeout_count = 11], with early
    jumps to widening enabled. *)
type t = {
  term_abd_steps : int;
  (** Candidate-search step limit for one term branch ([-term_abduction_timeout]).
      The pass over whole types and the deep pass share it. If it runs out in
      the deep pass, a last pass over the parameters' types gets the same limit
      again, so a branch takes at most twice the limit. With [more_general]
      there is no last pass. *)
  term_abd_fails : int;
  (** Backtracking limit across term branches ([-term_abduction_fail], default 10). *)
  order_abd_steps : int;
  (** Candidate-step limit for one order branch (default 1000). *)
  order_abd_fails : int;
  (** Backtracking limit across order branches (default 10). *)
  on_joint_stop : JointAbd.stop -> unit;
  (** Called when a joint abduction loop stops without an answer. The driver
      connects it to the trace. *)
  on_solve_begin : unit -> unit;
  (** Called once when a solve starts. *)
  on_pass : pass_count:int -> restart:bool -> retry:bool -> supplier:bool -> int -> unit;
  (** Called at the start of each round with the phase's entry count, the
      round's tags, and the round number. *)
  on_premise_visit : unit -> unit;
  (** Called for each atom visited while a round finds the branches whose
      premises are contained in another's. A test counts that work here. *)
  answers_traced : unit -> bool;
  (** Whether to report each round's answers through {!on_answer}. The search
      prints answers only when this holds, since printing them costs time. *)
  on_answer : round:int -> kind:answer_kind -> int -> string -> unit;
  (** Called with the round, the answer's half, the predicate's id and the
      printed answer. *)
  on_solve_end : string -> int -> unit;
  (** Called when a solve stops, with the outcome ([converged], [failed],
      [timeout] or [failed-after-convergence]) and the last round. *)
  more_general : bool;
  (** Try abstracting subterms before preserving them (from [Abduction.more_general]). *)
  richer_answers : bool;
  (** Try retaining an equation before dropping it ([-richer_answers]). *)
  prefer_guess : bool;
  (** Try keeping guessed parameter equalities first ([-prefer_guess]). *)
  revert_cst : bool;
  (** Use premise equalities to replace constants with variables in candidates (from [Abduction.revert_cst]).
      After a refused answer, the type of an outer parameter is tried with its
      constants first, before a variable of an inner function (#1426). *)
  guess_eqs_nonvar : bool;
  (** Guess equalities between parameters bound to nonvariable terms (from [Abduction.guess_eqs_nonvar]). *)
  neg_before_abd : bool;
  (** Use negative guards to guide abduction before choosing an answer (from [Abduction.neg_before_abd]). *)
  more_existential : bool;
  (** Allow more existential variables when generalizing a postcondition ([-more_existential]). *)
  sort_negatives_after : int;
  (** Passes before index sorts receive negative guards, including the extra pass for [-keep_assert_false]. *)
  guessing : int;
  (** Strengthening rounds during which disjunction elimination guesses. *)
  before_forcing : int;
  (** Strengthening rounds before postcondition-forced abduction turns on. *)
  widen_on_event : bool;
  (** Allow the first strengthening window to end on a search event. *)
  widen_after : int;
  (** Scheduled widening boundary (default 8). An explicit [-convergence_step]
      selects the fixed schedule. *)
  budget : int;
  (** Initial round budget (default 11). A new low in postcondition atoms
      during widening restores [budget - widen_after] rounds before charging
      the advance. *)
  use_prior_discards : bool;
  (** Carry accumulated discards across passes. *)
  check_negatives : bool;
  (** Check [assert false] clauses once all positive branches participate. *)
  pure_lattice_bypass : bool;
  (** Allow finite-domain sorts with semantic equivalence to continue past
      [budget] while visiting semantically new states. *)
  nodeadcode : bool;
  (** Reject unreachable source arms when no observer callback overrides it. *)
  link_packages : bool;
  (** Let an arm that opens a package use the parameters of the package, and
      wait for its initial answer (#1355). A second attempt sets it. *)
  arm_parameters : bool;
  (** Let an arm of unknown index take the index of a parameter that bounds its
      own, when the index of another arm fails or narrows the answer (#1520).
      A second attempt clears it. *)
  supplier_pass : unit -> bool;
  (** Whether the supplier-pass strategy is enabled, queried without marking
      it reached; numeric convergence marks reach when tighter supplier caps
      are proposed. *)
  hidden_extremum_rows : int;
  (** Row budget passed to written-precondition satisfiability and
      {!NumQuery.quantified_clauses_valid} during hidden-extremum verification
      (matches [max 20_000 !GuardBudget.search_max_rows]). The single-clause
      non-alternating {!NumQuery.common_result_possible} fast path stays
      unbounded for parity with the legacy checker. *)
  integer_witnesses :
    facts:NumDefs.formula -> inner:Defs.VarSet.t ->
    (NumDefs.formula * NumDefs.atom) list -> bool;
  (** Whether the [inner] variables have values that meet every clause, a
      premise with its atom, wherever the others meet [facts]. A [false] can
      also mean that it was not decided.
      The driver connects it to [Contract.has_witnesses]. *)
}

(** Default settings matching the old search's defaults, with [supplier_pass]
    always enabled. The observers do nothing, [answers_traced] is false and
    [integer_witnesses] proves nothing. *)
val default : t
