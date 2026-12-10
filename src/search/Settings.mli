(** Search settings passed as explicit arguments to {!Invargent_search}.

    No setting in this library lives in a top-level reference. The adapter
    layer reads existing CLI references once into a value of {!t}.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** Schedule and loop settings. The defaults match the old search's
    [disj_step = [|1; 1; 2; 3; 4; 8|]] and [timeout_count = 11]. *)
type t = {
  term_abd_steps : int;
  term_abd_fails : int;
  more_general : bool;
  richer_answers : bool;
  prefer_guess : bool;
  revert_cst : bool;
  guess_eqs_nonvar : bool;
  neg_before_abd : bool;
  more_existential : bool;
  sort_negatives_after : int;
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
