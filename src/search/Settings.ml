(** Search settings passed as explicit arguments to {!Invargent_search}.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

type t = {
  guessing : int;
  before_forcing : int;
  widen_after : int;
  budget : int;
  early_postcond_abd : bool;
  use_prior_discards : bool;
  check_negatives : bool;
  pure_lattice_bypass : bool;
  nodeadcode : bool;
  supplier_pass : unit -> bool;
}

let default = {
  guessing = 2;
  before_forcing = 1;
  widen_after = 8;
  budget = 11;
  early_postcond_abd = true;
  use_prior_discards = true;
  check_negatives = true;
  pure_lattice_bypass = true;
  nodeadcode = true;
  supplier_pass = (fun () -> true);
}
