(** The proposal strategies and internal retries of the search, each with
    a name, so that a run can switch some of them off (the ablations of
    #17 and #88).

    A strategy is an alternative the search falls back to: a retry, a
    source rewrite, a proposed call typing, a cyclic-value guard, an
    abduction-internal retry, or a solver-iteration recovery pass. Its
    site asks [on s] last in the condition under which the alternative
    would be tried. When [s] is off, the site behaves as if the
    alternative had no answer, so the search goes on to the next one.

    [on] also records that the strategy was reached. A run that never
    reads a switch cannot be changed by it, so the ablation reruns a
    program only with the strategies its default run reached.

    The driver of {!Proposer} owns the selection of enabled strategies for
    all item-level layers and passes it to each strategy decision. Nine
    solver-internal and abduction-internal switches in [NumS], [Abduction],
    and [Invariants] still read the active selection through {!on} until
    stage 4 (#25) replaces those modules.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

type t = {
  name : string;
  doc : string;
  mutable reached : bool;
}

let registry = ref []

let define name doc =
  let s = {name; doc; reached = false} in
  registry := s :: !registry;
  s

let disabled = ref []
let active_enabled : (t -> bool) option ref = ref None

let default_enabled s = not (List.memq s !disabled)

let is_enabled s =
  match !active_enabled with
  | Some enabled -> enabled s
  | None -> default_enabled s

let consult ~enabled s =
  s.reached <- true;
  enabled s

let on s =
  s.reached <- true;
  is_enabled s

let with_selection enabled f =
  let saved = !active_enabled in
  active_enabled := Some enabled;
  Fun.protect ~finally:(fun () -> active_enabled := saved) f

(* The search modes and retries of NumS. *)
let affine_retry = define "affine_retry"
    "replay a failed item with affine fits (NumS.with_affine_retry)"
let joint_retry = define "joint_retry"
    "replay a failed item with joint fits, outside call proposals (NumS.with_joint_retry)"
let combined_guards = define "combined_guards"
    "replay a guarded binding with combined guard choices for a broader guard"

(* Source rewrites, retried when an item fails. *)
let branch_packages = define "branch_packages"
    "rewrite: move a package introduction into the selected match arm"
let name_consumed_matches = define "name_consumed_matches"
    "rewrite: give a consumed GADT match its own local definition"

(* Guards and comparisons. *)
let guard_erasure = define "guard_erasure"
    "certify guarded assert false arms, retrying with comparison goals"
let complement_proofs = define "complement_proofs"
    "retry proving the complements of failed guard comparisons"
let boundary_probes = define "boundary_probes"
    "retry probing the boundaries of ambiguous comparisons"
let value_patterns = define "value_patterns"
    "retry with patterns of the constructor values the program builds"
let separate_precondition = define "separate_precondition"
    "retry a recursive written signature with separated precondition clauses"

(* Call typings proposed for a definition with a written signature. *)
let exclude_bands = define "exclude_bands"
    "call proposal: open a call's result outside the observed guard bands"
let sampled_calls = define "sampled_calls"
    "call proposal: restrict calls by intervals fitted to constructor samples"
let symbolic_calls = define "symbolic_calls"
    "call proposal: restrict calls by symbolic intervals"
let guarded_calls = define "guarded_calls"
    "call proposal: restrict calls by intervals from the guards they reach"

(* Whole-search retries and iteration passes of Invariants.solve. *)
let call_inputs = define "call_inputs"
    "retry the search with samples of the inputs at result openings"
let guardless_callers = define "guardless_callers"
    "retry the search with the numeric guards of recursive callers removed"
let export_precondition = define "export_precondition"
    "retry with the exact linear parameter domain of a min/max residual"
let supplier_pass = define "supplier_pass"
    "solver: retry one widening pass with tighter supplier caps on the interface"
let recover_caller = define "recover_caller"
    "solver: recover forced caller bounds after the widening jump"

(* Abduction-internal retries of NumS. *)
let unsplit_retry = define "unsplit_retry"
    "abduction: retry from unsplit branches when witness-equation split fails"
let fixed_for_retry = define "fixed_for_retry"
    "abduction: retry with constants forced by unconditional or weaker branches"
let keep_discarded_retry = define "keep_discarded_retry"
    "abduction: retry with discarded cases kept when their check fails"
let hidden_witness_bounds = define "hidden_witness_bounds"
    "abduction: complete and round scaled linear premise bounds on hidden witnesses"

(* The cyclic-value cascade of Infer.infer. *)
let cycle_written = define "cycle_written"
    "cyclic value: replay a written scheme on a direct constructor cycle (Cycles.written_cycle)"
let cycle_affine = define "cycle_affine"
    "cyclic value: domain from affine images of the fields (Cycles.affine_cycle_guard)"
let cycle_planar = define "cycle_planar"
    "cyclic value: exact planar domain (Cycles.exact_planar_cycle_guard)"
let cycle_word = define "cycle_word"
    "cyclic value: domain pulled back through the fields (Cycles.word_cycle_guard)"
let cycle_spectral = define "cycle_spectral"
    "cyclic value: domain from the eigenvectors of the fields (Cycles.spectral_cycle_guard)"
let cycle_caller = define "cycle_caller"
    "cyclic value: cone that covers the callers (Cycles.caller_cycle_guard)"
let cycle_folded = define "cycle_folded"
    "cyclic value: folded domain that covers the callers (Cycles.folded_caller_guard)"
let alias_reuse = define "alias_reuse"
    "an alias reuses the scheme of the variable it names"

let all () = List.rev !registry

let groups () = [
  "cycles", [cycle_written; cycle_affine; cycle_planar; cycle_word;
             cycle_spectral; cycle_caller; cycle_folded];
  "all", all ();
]

let names () = List.map (fun s -> s.name) (all ())

let disable_one s =
  if not (List.memq s !disabled) then disabled := s :: !disabled

let disable spec =
  List.iter (fun name ->
      let name = String.trim name in
      match List.assoc_opt name (groups ()) with
      | Some ss -> List.iter disable_one ss
      | None ->
        match List.find_opt (fun s -> s.name = name) (all ()) with
        | Some s -> disable_one s
        | None ->
          raise (Arg.Bad (Printf.sprintf
              "unknown strategy %S; the strategies are: %s, and the groups %s"
              name (String.concat ", " (names ()))
              (String.concat ", " (List.map fst (groups ()))))))
    (String.split_on_char ',' spec)

let reached () = List.filter (fun s -> s.reached) (all ())

(** Runs [f] with the named strategies off and the reached marks cleared,
    then restores the selection and marks, also after an exception. *)
let without names f =
  let saved_disabled = !disabled in
  let saved_active = !active_enabled in
  let saved_reached = List.map (fun s -> s, s.reached) (all ()) in
  active_enabled := None;
  List.iter (fun s -> s.reached <- false) (all ());
  Fun.protect
    ~finally:(fun () ->
        disabled := saved_disabled;
        active_enabled := saved_active;
        List.iter (fun (s, r) -> s.reached <- r) saved_reached)
    (fun () -> List.iter disable names; f ())
