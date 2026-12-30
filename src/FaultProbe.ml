(* Benchmark probe for the search-fault experiment (#994).
   Runs inference with checking disabled (matching [-no_check] so [Proposer]
   cannot backtrack past an unsound candidate), records the unchecked proposal's
   interface and OCaml export, retains [assert false] arms after inference so
   [SearchWiring.sort_negatives_after] stays undisturbed during search, and
   then invokes [InvarGenT.check_annotated] directly on that in-memory
   annotation. *)

let write_file path printer annot =
  let oc = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out_noerr oc) (fun () ->
      let ppf = Format.formatter_of_out_channel oc in
      printer ppf annot;
      Format.pp_print_flush ppf ())

let () =
  let proposal_sig = ref "" in
  let proposal_ml = ref "" in
  let full_annot = ref (fun () -> false) in
  let check annot =
    if !proposal_sig <> "" then
      write_file !proposal_sig Terms.pr_signature annot;
    (* Keep [assert false] arms executable in exported OCaml without changing
       the search's [sort_negatives_after] schedule during inference. *)
    OCaml.drop_assert_false := false;
    let full_annot = !full_annot () in
    if !proposal_ml <> "" then
      write_file !proposal_ml (OCaml.pr_ml ~funtys:full_annot ~lettys:full_annot) annot;
    InvarGenT.check_annotated annot in
  let cli, run = InvarGenT.cli_options ~check () in
  full_annot := run.full_annot;
  let extra = [
    ("-proposal_sig", Arg.Set_string proposal_sig,
     "<file> Write the unchecked proposal's .gadti interface before checking"), None;
    ("-proposal_ml", Arg.Set_string proposal_ml,
     "<file> Write the unchecked proposal's .ml export before checking"), None;
  ] in
  InvarGenT.run_cli (extra @ cli, run)
