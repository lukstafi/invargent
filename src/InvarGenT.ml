(** Dual-search composition root and CLI wrapper over {!Driver} (#349).

    Retains [-old_search] and [INVARGENT_NUM_SHADOW=1] while [invargent_old_search]
    remains in the repository for differential testing; {!Driver} holds the
    permanent native-only driver.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)

let version = Driver.version

(** Annotate [let-in] nodes in fallback mode of .ml generation. *)
let let_in_fallback = Driver.let_in_fallback

type search =
  | Old_search
  | New_search

let default_search = New_search

module Dual_replays = SearchReplays.Make (SearchAdapters.Sort_list)

let branches_of_search : search -> Driver.branch_solver = function
  | Old_search ->
    fun ?settings:_ ?(check_only = []) ?(arms = []) ?on_unreachable_arm
      ?written ?rigid_params:_ ?rigid_inhabs:_ ~uses_pos_assertions
      q_ops new_ex_types exty_res_of_chi brs ->
    Invariants.solve ~check_only ~arms ?on_unreachable_arm ?written
      ~uses_pos_assertions q_ops new_ex_types exty_res_of_chi brs
  | New_search -> Dual_replays.solve

let solve_checked_with ?(search = default_search) ?settings ?on_unreachable_arm
    check_only ?written ?rigid_params ~uses_pos_assertions ~new_ex_types ~preserve cn =
  Driver.solve_checked_with ~solve_branches:(branches_of_search search)
    ?settings ?on_unreachable_arm check_only ?written ?rigid_params
    ~uses_pos_assertions ~new_ex_types ~preserve cn

let solve_checked ?search check_only =
  solve_checked_with ?search check_only

let default_check_excluded check_only = solve_checked check_only

let solver = default_check_excluded []

let infer ?(search = default_search) ?check_excluded ?solver
    ?enabled ?check ?accept ?on_commit ?on_holes ?on_written_schemes
    ?rigid_without_chi ?extra_layers prog =
  let check_excluded = match check_excluded with
    | Some f -> f
    | None -> solve_checked ~search in
  let solver = match solver with
    | Some s -> s
    | None -> check_excluded [] in
  let rigid_without_chi = match rigid_without_chi with
    | Some b -> b
    | None -> search = New_search in
  Driver.infer ~check_excluded ~solver ?enabled ?check ?accept ?on_commit
    ?on_holes ?on_written_schemes ~rigid_without_chi ?extra_layers prog

let parse = Driver.parse
let parse_signature = Driver.parse_signature
let check_annotated = Driver.check_annotated

exception Incomplete_program = Driver.Incomplete_program
exception Incomplete_program_failed = Driver.Incomplete_program_failed

let report_holes ~search ~json ~source ?on_written_schemes fname parsed =
  Driver.report_holes ~solve_branches:(branches_of_search search)
    ~rigid_without_chi:(search = New_search) ~json ~source
    ?on_written_schemes fname parsed

let process_file ?(search = default_search) ?do_sig ?do_ml ?overwrite_ml
    ?ml_fname ?verif_ml ?full_annot ?holes_json ?on_written_schemes ?check
    fname =
  Driver.process_file ~solve_branches:(branches_of_search search)
    ~rigid_without_chi:(search = New_search) ?do_sig
    ?do_ml ?overwrite_ml ?ml_fname ?verif_ml ?full_annot ?holes_json
    ?on_written_schemes ?check fname

let set_pow_scaling = Driver.set_pow_scaling
let set_lin_thres_scaling = Driver.set_lin_thres_scaling

let cli_options () =
  let search = ref default_search in
  let extra_cli = [
    "-new_search", Arg.Unit (fun () -> search := New_search),
    " Use the rewritten phase-driven search loop (#349; default)";
    "-old_search", Arg.Unit (fun () -> search := Old_search),
    " Use the legacy search loop (temporary fallback until #350 removes it)";
  ] in
  Driver.cli_options ~extra_cli
    ~solve_branches:(fun () -> branches_of_search !search)
    ~rigid_without_chi:(fun () -> !search = New_search) ()

let main () = Driver.run_cli (cli_options ())
