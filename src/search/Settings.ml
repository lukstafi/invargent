(** Search settings passed as explicit arguments to {!Invargent_search}.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

type answer_kind = Pre | Post

type t = {
  term_abd_steps : int;
  term_abd_fails : int;
  order_abd_steps : int;
  order_abd_fails : int;
  on_joint_stop : JointAbd.stop -> unit;
  on_solve_begin : unit -> unit;
  on_pass : pass_count:int -> restart:bool -> retry:bool -> supplier:bool -> int -> unit;
  on_premise_visit : unit -> unit;
  answers_traced : unit -> bool;
  on_answer : round:int -> kind:answer_kind -> int -> string -> unit;
  on_solve_end : string -> int -> unit;
  more_general : bool;
  richer_answers : bool;
  prefer_guess : bool;
  revert_cst : bool;
  guess_eqs_nonvar : bool;
  neg_before_abd : bool;
  more_existential : bool;
  sort_negatives_after : int;
  guessing : int;
  before_forcing : int;
  widen_on_event : bool;
  widen_after : int;
  budget : int;
  use_prior_discards : bool;
  check_negatives : bool;
  pure_lattice_bypass : bool;
  nodeadcode : bool;
  link_packages : bool;
  arm_parameters : bool;
  supplier_pass : unit -> bool;
  hidden_extremum_rows : int;
  integer_witnesses :
    facts:NumDefs.formula -> inner:Defs.VarSet.t ->
    (NumDefs.formula * NumDefs.atom) list -> bool;
}

let default = {
  term_abd_steps = 700;
  term_abd_fails = 10;
  order_abd_steps = 1000;
  order_abd_fails = 10;
  on_joint_stop = (fun _ -> ());
  on_solve_begin = (fun () -> ());
  on_pass = (fun ~pass_count:_ ~restart:_ ~retry:_ ~supplier:_ _ -> ());
  on_premise_visit = (fun () -> ());
  answers_traced = (fun () -> false);
  on_answer = (fun ~round:_ ~kind:_ _ _ -> ());
  on_solve_end = (fun _ _ -> ());
  more_general = false;
  richer_answers = false;
  prefer_guess = false;
  revert_cst = true;
  guess_eqs_nonvar = true;
  neg_before_abd = true;
  more_existential = false;
  sort_negatives_after = 1;
  guessing = 2;
  before_forcing = 1;
  widen_on_event = true;
  widen_after = 8;
  budget = 11;
  use_prior_discards = true;
  check_negatives = true;
  pure_lattice_bypass = true;
  nodeadcode = true;
  link_packages = false;
  arm_parameters = true;
  supplier_pass = (fun () -> true);
  hidden_extremum_rows = 20_000;
  integer_witnesses = (fun ~facts:_ ~inner:_ _ -> false);
}
