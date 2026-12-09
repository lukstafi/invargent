(** Tests for the registry of proposal strategies (the ablation of #17).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)
open OUnit

(* Read fixture flags from bench/programs.tsv so witness runs stay aligned
   with the manifest without duplicating its -allow_dead_code list. *)
let manifest_flags = lazy (
  let path =
    if Sys.file_exists "./bench/programs.tsv" then "./bench/programs.tsv"
    else "../bench/programs.tsv" in
  let tbl = Hashtbl.create 256 in
  In_channel.with_open_text path (fun input ->
      In_channel.input_lines input |> List.iter (fun line ->
          if String.trim line <> "" && not (String.starts_with ~prefix:"#" line) then
            match String.split_on_char '\t' line with
            | name :: _ :: flags :: _ when name <> "" ->
              let words = String.split_on_char ' ' (String.trim flags)
                          |> List.filter ((<>) "") in
              Hashtbl.replace tbl name words
            | _ -> failwith ("malformed row in " ^ path ^ ": " ^ line)));
  tbl)

(* The signature the command line would print for a fixture, run unchecked
   as [bench/evaluate.py --ablation] runs it, or the rejection it raises. *)
let infer_fixture file =
  let source = InvarGenTTest.input_file (InvarGenTTest.example_path file ^ ".gadt") in
  let flags =
    match Hashtbl.find_opt (Lazy.force manifest_flags) file with
    | Some flags -> flags
    | None -> failwith ("witness fixture missing from bench/programs.tsv: " ^ file) in
  let saved = !Defs.nodeadcode in
  if List.mem "-allow_dead_code" flags then Defs.nodeadcode := false;
  Fun.protect ~finally:(fun () -> Defs.nodeadcode := saved) (fun () ->
      match InvarGenTTest.infer_source ~check:false source with
      | _, annot -> Ok (Terms.pr_to_str Terms.pr_signature annot)
      | exception exn -> Error exn)

(* How a witness changes when its strategy is off. *)
type change =
  | Rejects of InvarGenTTest.rejection
  | Rejects_saying of string  (** a rejection that [rejection] does not name *)
  | Other_type

(* Each strategy with a fixture whose outcome changes when that strategy
   alone is off. A switch wired to nothing fails its row. *)
let witnesses : (Strategy.t * string * change) list =
  let open InvarGenTTest in
  let open Strategy in
  let r reason = Rejects reason in [
    affine_retry, "joint_affine_abduction", r Num_abduction;
    joint_retry, "joint_affine_abduction", r Num_abduction;
    combined_guards, "broader_guard", r Num_abduction;
    branch_packages, "packed_closure", r Type_mismatch;
    name_consumed_matches, "observed_coordinate", r Num_budget;
    value_patterns, "constructor_value_bounds", r Num_abduction;
    exclude_bands, "fractional_guard_result", r Reachable_assert;
    guardless_callers, "local_guard_helper", r Quantifier_violation;
    guard_erasure, "variable_width_interval", r Num_budget;
    complement_proofs, "interior_interval", r Num_budget;
    boundary_probes, "interior_interval", r Num_budget;
    call_inputs, "callback_input", Rejects_saying "term abduction failed";
    export_precondition, "exported_min_precondition", r Hidden_extremum;
    supplier_pass, "crossing_caps", r Not_converging;
    recover_caller, "moving_floor_calls", r Not_converging;
    unsplit_retry, "moving_floor_rising_test", r Num_abduction;
    fixed_for_retry, "guarded_client_key", r Num_budget;
    keep_discarded_retry, "kept_discarded_retry", Rejects_saying "discarded as dead code";
    hidden_witness_bounds, "liquid_bsearch_simpler", r Not_converging;
    cycle_written, "fixed_orbit", r Num_budget;
    cycle_affine, "affine_cyclic_values", r Not_converging;
    cycle_planar, "weighted_prefix_cycle", r Num_abduction;
    cycle_word, "word_guard_cycle", r Num_abduction;
    cycle_spectral, "spectral_cyclic_value", r Num_abduction;
    cycle_caller, "caller_cyclic_value", r Num_abduction;
    cycle_folded, "folded_quadratic_cycle", r Num_abduction;
    alias_reuse, "weighted_prefix_cycle", Other_type;
  ]

(* The strategies with no witness fixture in examples/: the three proposal
   strategies that bench/results/ablation.md (#87) found unneeded by any
   program (the finding for #18), plus [separate_precondition], whose
   reproducer passes on the first attempt now that [Invariants.check_hidden_extrema]
   reads the written precondition (#181). *)
let no_witness : Strategy.t list =
  Strategy.[sampled_calls; symbolic_calls; guarded_calls; separate_precondition]

let tests = "Strategy" >::: [
    "the strategy names are unique" >:: (fun () ->
        let names = Strategy.names () in
        assert_equal ~printer:string_of_int (List.length names)
          (List.length (List.sort_uniq compare names)));
    "an unknown strategy name is refused" >:: (fun () ->
        match Strategy.without ["affine_retry,no_such_strategy"] (fun () -> ()) with
        | () -> assert_failure "-disable accepted an unknown name"
        | exception Arg.Bad msg ->
          assert_bool msg (InvarGenTTest.contains msg "no_such_strategy"));
    "a group switches off each of its strategies, and without restores them" >:: (fun () ->
        (try Strategy.without ["cycles"] (fun () ->
             assert_bool "cycle_word is still on" (not (Strategy.on Strategy.cycle_word));
             assert_bool "affine_retry is off too" (Strategy.on Strategy.affine_retry);
             raise Exit)
         with Exit -> ());
        assert_bool "cycle_word stays off afterwards" (Strategy.is_enabled Strategy.cycle_word));
    "every strategy has a witness or is listed as needed by no fixture" >:: (fun () ->
        let covered =
          List.map (fun (s, _, _) -> s) witnesses @
          no_witness in
        List.iter (fun s ->
            assert_bool (s.Strategy.name ^ " has no witness and is not listed")
              (List.memq s covered)) (Strategy.all ()));
    "each strategy changes its witness when it is off" >:::
    List.map (fun (s, file, expected) ->
        (s.Strategy.name ^ ": " ^ file) >:: (fun () ->
            let default = infer_fixture file in
            let off = Strategy.without [s.Strategy.name] (fun () -> infer_fixture file) in
            match default, off, expected with
            | Error exn, _, _ ->
              assert_failure (file ^ " is rejected by default: " ^ Printexc.to_string exn)
            | Ok _, _, Rejects reason ->
              InvarGenTTest.assert_rejected (file ^ " without " ^ s.Strategy.name) reason
                (fun () -> match off with Ok _ -> () | Error exn -> raise exn)
            | Ok _, Ok _, Rejects_saying _ ->
              assert_failure (file ^ " is accepted without " ^ s.Strategy.name)
            | Ok _, Error exn, Rejects_saying part ->
              let shown = Terms.pr_to_str Terms.pr_exception exn in
              assert_bool (file ^ " without " ^ s.Strategy.name ^ ": " ^ shown)
                (InvarGenTTest.contains shown part)
            | Ok before, Ok after, Other_type ->
              assert_bool (file ^ " has the same signature without " ^ s.Strategy.name)
                (not (Aux.equal_modulo_layout before after))
            | Ok _, Error exn, Other_type ->
              assert_failure (file ^ " is rejected without " ^ s.Strategy.name ^ ": "
                              ^ Printexc.to_string exn)))
      witnesses;
  ]
