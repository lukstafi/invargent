(** Tests for the registry of proposal strategies (the ablation of #17).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)
open OUnit

(* The signature the command line would print for a fixture, run with the
   integer target as the command line is, or the rejection it raises. *)
let infer_fixture file =
  let source = InvarGenTTest.input_file (InvarGenTTest.example_path file ^ ".gadt") in
  match InvarGenTTest.infer_source ~integer_target:true source with
  | _, annot -> Ok (Terms.pr_to_str Terms.pr_signature annot)
  | exception exn -> Error exn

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
    exclude_bands, "fractional_guard_result", r Num_abduction;
    guardless_callers, "local_guard_helper", r Quantifier_violation;
    guard_erasure, "variable_width_interval", r Num_budget;
    complement_proofs, "interior_interval", r Num_budget;
    call_inputs, "callback_input", Rejects_saying "term abduction failed";
    export_precondition, "exported_min_precondition", r Hidden_extremum;
    supplier_pass, "crossing_caps", r Not_converging;
    recover_caller, "moving_floor_calls", r Not_converging;
    unsplit_retry, "moving_floor_rising_test", r Num_abduction;
    fixed_for_retry, "guarded_client_key", r Num_budget;
    cycle_affine, "affine_cyclic_values", r Not_converging;
    cycle_planar, "weighted_prefix_cycle", r Num_abduction;
    cycle_word, "word_guard_cycle", r Num_abduction;
    cycle_spectral, "spectral_cyclic_value", r Num_abduction;
    cycle_caller, "caller_cyclic_value", r Num_abduction;
    cycle_folded, "folded_quadratic_cycle", r Num_abduction;
    alias_reuse, "weighted_prefix_cycle", Other_type;
  ]

(* The strategies with no witness fixture in examples/: the four round-1
   proposal strategies that bench/results/ablation.md found unneeded by any
   program (the finding for #18), plus keep_discarded_retry, which is shown
   live by the direct NumS.abd test below. *)
let no_witness : Strategy.t list =
  Strategy.[boundary_probes; sampled_calls; symbolic_calls; guarded_calls;
            keep_discarded_retry]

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
        assert_bool "cycle_word stays off afterwards" Strategy.cycle_word.Strategy.enabled);
    "every strategy has a witness or is listed as needed by no fixture" >:: (fun () ->
        let covered = List.map (fun (s, _, _) -> s) witnesses @ no_witness in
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
    "keep_discarded_retry keeps a branch discarded against a deferred recursive branch" >:: (fun () ->
        let open Defs in
        let i = VNam (Num_sort, "i") and j = VNam (Num_sort, "j") in
        let bvs = vars_of_list [i; j] in
        let q = {cmp_v = (fun _ _ -> Same_params); uni_v = (fun _ -> false);
                 same_as = (fun _ _ -> ()); upward_of = (fun _ _ -> false);
                 b_renaming = (fun _ -> VarMap.empty)} in
        let num s = NumS.sort_formula (Parser.formula Lexer.token (Lexing.from_string s)) in
        (* At iter_no = 1 the recursive branch enters guard_brs before it is
           deferred to unproc_brs, so its conclusion [1 <= i] discards the
           non-recursive branch [i <= 0 => 1 <= j]. Checking the discarded
           branch then fails, and keep_discarded_retry recovers [1 <= j]. *)
        let brs = [
          true, [], num "i≤0", num "1≤j";
          false, [], num "i≤0", num "1≤i";
        ] in
        let run () =
          let saved_early = !NumS.early_num_abduction in
          NumS.early_num_abduction := false;
          Fun.protect ~finally:(fun () -> NumS.early_num_abduction := saved_early)
            (fun () ->
               NumS.abd q ~bvs ~xbvs:[] ~upward_of:(fun _ _ -> false)
                 ~nonparam_vars:VarSet.empty ~discard:[] ~iter_no:1 brs) in
        let (_, ans), reached = Strategy.without [] (fun () ->
            let res = run () in
            res, List.memq Strategy.keep_discarded_retry (Strategy.reached ())) in
        assert_bool "keep_discarded_retry should be marked reached" reached;
        assert_bool "the retry should infer 1 <= j"
          (NumS.implies_cnj (NumS.satisfiable_exn ans) (num "1≤j"));
        let disabled_err, reached_off =
          Strategy.without ["keep_discarded_retry"] (fun () ->
              let res = try ignore (run ()); None with exn -> Some exn in
              res, List.memq Strategy.keep_discarded_retry (Strategy.reached ())) in
        assert_bool "keep_discarded_retry should be marked reached when disabled" reached_off;
        match disabled_err with
        | None ->
          assert_failure "NumS.abd succeeded without keep_discarded_retry"
        | Some (Terms.Contradiction (Num_sort, msg, _, _)) ->
          assert_bool msg (InvarGenTTest.contains msg "discarded as dead code")
        | Some exn ->
          assert_failure ("unexpected rejection without keep_discarded_retry: " ^
                          Printexc.to_string exn));
  ]
