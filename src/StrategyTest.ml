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

(* The signature the command line would print for a witness, run unchecked
   as [bench/evaluate.py --ablation] runs it, or the rejection it raises. *)
type witness_input =
  | Fixture of string
  | Budgeted of string * int
  (** A fixture under [-num_abduction_timeout], where the default budget
      gives the same outcomes in several times the work. *)
  | Inline of string * string
  | Checked of string * string
  (** Inferred with the checker on, for a strategy that follows a refutation.
      The ablation never reaches such a strategy. *)

let witness_label = function
  | Fixture file | Budgeted (file, _) -> file
  | Inline (label, _) | Checked (label, _) -> label

let infer_witness = function
  | (Fixture file | Budgeted (file, _)) as input ->
    let source = InvarGenTTest.input_file (InvarGenTTest.example_path file ^ ".gadt") in
    let flags =
      match Hashtbl.find_opt (Lazy.force manifest_flags) file with
      | Some flags -> flags
      | None -> failwith ("witness fixture missing from bench/programs.tsv: " ^ file) in
    let saved = !Defs.nodeadcode and timeout = !GuardBudget.abd_timeout_count in
    Fun.protect ~finally:(fun () ->
        Defs.nodeadcode := saved;
        GuardBudget.abd_timeout_count := timeout) (fun () ->
        if List.mem "-allow_dead_code" flags then Defs.nodeadcode := false;
        (match input with
         | Budgeted (_, n) -> GuardBudget.abd_timeout_count := n
         | _ -> ());
        match InvarGenTTest.infer_source ~check:false source with
        | _, annot -> Ok (Terms.pr_to_str Terms.pr_signature annot)
        | exception exn -> Error exn)
  | (Inline (_, source) | Checked (_, source)) as input ->
    let check = match input with Checked _ -> true | _ -> false in
    (match InvarGenTTest.infer_source ~check source with
     | _, annot -> Ok (Terms.pr_to_str Terms.pr_signature annot)
     | exception exn -> Error exn)

(* Flexible twin of [guarded_client_key]: rigid solving without χ discharges
   the fixture directly, while flexible inference still exercises
   [fixed_for_retry]. *)
let flexible_guarded_client_key =
  "datatype Nat\n\
   datacons Z : Nat\n\
   datacons S : Nat ⟶ Nat\n\
   external let observe : ∀i. Integer i → Bool = \"fun v -> v = 0\"\n\
   let rec run : ∀i,n,k[0≤i ∧ i≤1 ∧ 2≤n ∧ 0≤k ∧ k≤n ∧ min(k,1 + -i)≤0 ∧ _].\n\
     Integer i → Integer n → Nat → ∃l[0≤l ∧ l≤i ∧ min(k+l + -n,n + -k)≤0]. Integer l =\n\
     fun flag width -> efunction\n\
     | Z -> 0\n\
     | S d -> 0\n\
   test (let p = run 1 4 (S (S Z)) in let ok = observe p in\n\
         let q = run 0 4 (S (S Z)) in observe q)\n"

let append_by_index =
  "datatype List : type * num\n\
   datacons LNil : ∀a. List (a, 0)\n\
   datacons LCons : ∀n, a[0 ≤ n]. a * List (a, n) ⟶ List (a, n + 1)\n\
   let rec append = function LNil -> (fun l -> l)\n\
  \  | LCons (x, xs) -> (fun l -> LCons (x, append xs l))\n"

let arm_opens_package =
  "let f = fun u ->\n\
     let j = efunction True -> u | False -> u in\n\
     let l = efunction True -> j True | False -> u in l\n"

let branch_function =
  "external let need_pos : ∀n[1 ≤ n]. Integer n → () = \"fun n -> assert (n >= 1)\"\n\
   let rec g k = if 1 <= k then (let h = fun j -> need_pos j in h k) else ()\n"

let unused_packages =
  "external let some : ∀a. Bool → a = \"fun _ -> assert false\"\n\
   let f = fun u ->\n\
     let a = efunction True -> some True | False -> some True in\n\
     let b = efunction True -> a False | False -> a True in u\n"

(* How a witness changes when its strategy is off. *)
type change =
  | Rejects of InvarGenTTest.rejection
  | Rejects_saying of string  (** a rejection that [rejection] does not name *)
  | Other_type

(* Each strategy with a witness whose outcome changes when that strategy
   alone is off. A switch wired to nothing fails its row. *)
let witnesses : (Strategy.t * witness_input * change) list =
  let open InvarGenTTest in
  let open Strategy in
  let f name = Fixture name in
  let r reason = Rejects reason in [
    affine_retry, f "joint_affine_abduction", r Num_abduction;
    joint_retry, f "joint_affine_abduction", r Num_abduction;
    combined_guards, f "broader_guard", r Num_abduction;
    plain_lets, Inline ("packages that nothing uses", unused_packages), r Type_abduction;
    unguarded_functions, Inline ("a branch's own function", branch_function), r Unreachable_arm;
    integer_parameters, Checked ("append over a rational index", append_by_index),
    Rejects_saying "does not follow (requirement of LCons)";
    branch_packages, f "packed_closure", r Type_mismatch;
    name_consumed_matches, f "observed_coordinate", r Not_converging;
    value_patterns, f "constructor_value_bounds", r Num_abduction;
    exclude_bands, Budgeted ("moving_native_menu", 40), r Reachable_assert;
    guardless_callers, f "local_guard_helper", r (Quantifier_violation Defs.Type_sort);
    guard_erasure, f "variable_width_interval", r Num_budget;
    complement_proofs, f "interior_interval", r Reachable_assert;
    boundary_probes, f "interior_interval", r Reachable_assert;
    call_inputs, f "callback_input", r Type_mismatch;
    export_precondition, f "exported_min_precondition", r Hidden_extremum;
    linked_packages, Inline ("an arm that opens a package", arm_opens_package), r Not_converging;
    supplier_pass, f "crossing_caps", r Not_converging;
    recover_caller, f "moving_floor_calls", r Not_converging;
    unsplit_retry, f "moving_floor_rising_test", r Num_abduction;
    fixed_for_retry, Inline ("guarded_client_key (flexible)", flexible_guarded_client_key), r Num_budget;
    keep_discarded_retry, f "kept_discarded_retry", Rejects_saying "discarded as dead code";
    hidden_witness_bounds, f "liquid_bsearch_simpler", r Not_converging;
    cycle_written, f "fixed_orbit", r Num_budget;
    cycle_affine, f "affine_cyclic_values", r Not_converging;
    cycle_planar, f "weighted_prefix_cycle", r Num_abduction;
    cycle_word, f "word_guard_cycle", r Num_abduction;
    cycle_spectral, f "spectral_cyclic_value", r Num_abduction;
    cycle_caller, f "caller_cyclic_value",
      Rejects_saying "The written type of starts is a contract";
    cycle_folded, f "folded_quadratic_cycle", r Num_abduction;
    alias_reuse, f "weighted_prefix_cycle", Other_type;
  ]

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
    "every strategy has a witness" >:: (fun () ->
        let covered = List.map (fun (s, _, _) -> s) witnesses in
        List.iter (fun s ->
            assert_bool (s.Strategy.name ^ " has no witness")
              (List.memq s covered)) (Strategy.all ()));
    "each strategy changes its witness when it is off" >:::
    List.map (fun (s, input, expected) ->
        let file = witness_label input in
        (s.Strategy.name ^ ": " ^ file) >:: (fun () ->
            (* The ablation reruns a program only with the strategies its
               default run reached, so a witness's own switch must be among
               them, or the ablation never shows the change asserted below. *)
            let default, reached =
              TestFixtures.reached_during (fun () -> infer_witness input) in
            let reached = List.memq s reached in
            assert_bool (file ^ " does not reach " ^ s.Strategy.name ^ " by default")
              reached;
            let off = Strategy.without [s.Strategy.name] (fun () -> infer_witness input) in
            match default, off, expected with
            | Error exn, _, _ ->
              assert_failure (file ^ " is rejected by default: " ^ Printexc.to_string exn)
            | Ok _, _, Rejects reason ->
              InvarGenTTest.assert_rejected (file ^ " without " ^ s.Strategy.name) reason
                (fun () -> match off with Ok _ -> () | Error exn -> raise exn)
            | Ok _, Ok _, Rejects_saying _ ->
              assert_failure (file ^ " is accepted without " ^ s.Strategy.name)
            | Ok _, Error exn, Rejects_saying part ->
              let shown = match exn with
                | Checker.Rejected { msg; _ } -> msg
                | exn -> Terms.pr_to_str Terms.pr_exception exn in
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
