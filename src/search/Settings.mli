(** Search settings passed as explicit arguments to {!Invargent_search}.

    No setting in this library lives in a top-level reference. The adapter
    layer reads existing CLI references once into a value of {!t}.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** Schedule and loop settings. The defaults match the old search's
    [disj_step = [|1; 1; 2; 3; 4; 8|]] and [timeout_count = 11]. *)
type t = {
  term_abd_steps : int;
  (** Candidate-search step limit for one term branch ([-term_abduction_timeout]). *)
  term_abd_fails : int;
  (** Backtracking limit across term branches ([-term_abduction_fail], default 10). *)
  order_abd_steps : int;
  (** Candidate-step limit for one order branch (default 1000). *)
  order_abd_fails : int;
  (** Backtracking limit across order branches (default 10). *)
  on_joint_stop : JointAbd.stop -> unit;
  (** Called when a joint abduction loop stops without an answer. The driver
      connects it to the trace. *)
  more_general : bool;
  (** Try abstracting subterms before preserving them (from [Abduction.more_general]). *)
  richer_answers : bool;
  (** Try retaining an equation before dropping it ([-richer_answers]). *)
  prefer_guess : bool;
  (** Try keeping guessed parameter equalities first ([-prefer_guess]). *)
  revert_cst : bool;
  (** Use premise equalities to replace constants with variables in candidates (from [Abduction.revert_cst]). *)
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
  widen_after : int;
  (** Total rounds before widening starts (matches [disj_step.(5)], default 8). *)
  budget : int;
  (** Non-converged rounds allowed before giving up (matches [timeout_count], default 11). *)
  early_postcond_abd : bool;
  (** Include postcondition parameters in abduction from the initial pass. *)
  use_prior_discards : bool;
  (** Carry accumulated discards across passes. *)
  check_negatives : bool;
  (** Check [assert false] clauses once all positive branches participate. *)
  pure_lattice_bypass : bool;
  (** Allow finite-domain sorts with semantic equivalence to continue past
      [budget] while visiting semantically new states. *)
  nodeadcode : bool;
  (** Reject unreachable source arms when no observer callback overrides it. *)
  supplier_pass : unit -> bool;
  (** Consulted only when the supplier-pass conditions hold, so the strategy
      is marked reached only when tested. *)
}

(** Default settings matching the old search's defaults, with [supplier_pass]
    always enabled. *)
val default : t
