(** Algorithms shared across sorts for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)

open Defs
open Terms
open Aux

module type ABD_PARAMS = sig
  type accu
  type args
  type answer
  type discarded
  type branch
  type br_state
  type validation = (VarSet.t * br_state) list
  val abd_fail_timeout : int ref
  val abd_fail_flag : bool ref
  val abd_simple :
    args -> discard:discarded list ->
    validation:validation ->
    validate:(VarSet.t -> answer -> unit) ->    
    neg_validate:(answer -> int) ->
    accu -> branch -> (accu * validation) option
  val extract_ans : accu -> answer
  val discard_ans : accu -> discarded
  val concl_of_br : branch -> formula
  val is_taut : answer -> bool
  val pr_branch : Format.formatter -> branch -> unit
  val pr_ans : Format.formatter -> answer -> unit
end

let debug_dep = ref 0

module JointAbduction (P : ABD_PARAMS) = struct

  let abd ?(probe = fun f -> f ()) ?(probe_br = fun b -> b) ?probe_acc
      args ~discard (init_validation : P.validation)
      ~validate ~neg_validate
      init_acc brs =
    P.abd_fail_flag := false;
    let saved_entry = Defs.save_solver_flags () in
    let init_discard = discard in
    let culprit = ref None
    and best_done = ref (-1) in
    let fail_stop ~exhausted ~discarded br =
      let concl =
        match !culprit with
        | None -> []
        | Some br -> P.concl_of_br br in
      let lc = List.fold_left loc_union dummy_loc
          (List.map atom_loc concl) in
      if exhausted || discarded then (
        (* [abd_simple] is heuristic, so a clean [None] on [(init_acc,
           init_discard)] (or [probe_acc], when forced unconditional equations
           are supplied) shows only that it found no answer for that branch
           within its budgets. In that case, keep [abd_fail_flag] clear
           and discard timeout/candidate flags set only while backtracking over
           discarded accumulators. *)
        let saved = Defs.save_solver_flags () in
        let unsolvable_from acc b =
          probe (fun () ->
              Defs.term_abd_timeout_flag := false;
              Defs.num_abd_timeout_flag := false;
              Defs.num_abd_candidates_flag := false;
              Defs.order_abd_timeout_flag := false;
              Defs.deadcode_flag := false;
              match P.abd_simple args ~discard:init_discard
                      ~validation:init_validation ~validate ~neg_validate
                      acc b with
              | None ->
                let hit_budget =
                  !Defs.term_abd_timeout_flag || !Defs.num_abd_timeout_flag
                  || !Defs.num_abd_candidates_flag || !Defs.order_abd_timeout_flag in
                let hit_deadcode = !Defs.deadcode_flag in
                if not hit_budget then (
                  Defs.restore_solver_flags
                    { saved with
                      Defs.term_timeout = saved_entry.Defs.term_timeout;
                      num_timeout = saved_entry.Defs.num_timeout;
                      num_candidates = saved_entry.Defs.num_candidates;
                      order_timeout = saved_entry.Defs.order_timeout;
                      deadcode = saved.Defs.deadcode || hit_deadcode };
                  true)
                else (
                  Defs.restore_solver_flags saved;
                  false)
              | Some _ ->
                Defs.restore_solver_flags saved;
                false
              | exception (Out_of_memory | Stack_overflow | Sys.Break as exn) ->
                Defs.restore_solver_flags saved;
                raise exn
              | exception _ ->
                Defs.restore_solver_flags saved;
                false) in
        let unsolvable b =
          let b' = probe_br b in
          unsolvable_from init_acc b ||
          (b' != b && unsolvable_from init_acc b') ||
          (match probe_acc with
           | Some acc_for ->
             (match acc_for b' with
              | Some acc -> unsolvable_from acc b'
              | None -> false)
           | None -> false) in
        let is_unsolvable =
          unsolvable br ||
          (match !culprit with
           | Some cbr when cbr != br -> unsolvable cbr
           | _ -> false) in
        if exhausted && not is_unsolvable then P.abd_fail_flag := true);
      raise (Suspect (concl, lc)) in
    let rec loop fails discard acc validation
        done_brs aside_brs = function
      | [] ->
        let best =
          List.length done_brs > !best_done &&
          (best_done := List.length done_brs; true) in
        check_aside fails best discard acc validation done_brs aside_brs
      | br::more_brs ->
        (*[* let ddepth = incr debug_dep; !debug_dep in *]*)
        (*[* Format.printf
          "abd-loop: [%d] #discard=%d, #done_brs=%d, #aside_brs=%d, \
          #more_brs=%d@\n%a@\n%!"
          ddepth (List.length discard) (List.length done_brs)
          (List.length aside_brs)
          (List.length more_brs) P.pr_branch br; *]*)
        match P.abd_simple args ~discard ~validation
                ~validate ~neg_validate acc br with
        | Some (acc, validation) ->
          loop fails discard acc validation (br::done_brs)
            aside_brs more_brs
        | None ->
          if fails > !P.abd_fail_timeout
          then (
            (*[* Format.printf
              "Joint.abd-loop: TIMEOUT %d failed [%d] at@ ans=%a@\n%!"
              fails ddepth
              P.pr_ans (P.extract_ans acc); *]*)
            fail_stop
              ~exhausted:(not (more_brs = [] && P.is_taut (P.extract_ans acc)))
              ~discarded:(discard != init_discard)
              br);
          loop (fails+1) discard acc validation done_brs
            (br::aside_brs) more_brs

    and check_aside fails best discard acc validation
        done_brs = function
      | [] ->
        (* Discard timeout/candidate/deadcode flags set only on abandoned
           branch orderings once joint abduction finds an answer. *)
        Defs.restore_solver_flags saved_entry;
        acc
      | br::aside_brs as all_aside ->
        (*[* let ddepth = incr debug_dep; !debug_dep in *]*)
        (*[* Format.printf
          "abd-aside: [%d] #discard=%d, #done_brs=%d, #aside_brs=%d@\n%a@\n%!"
          ddepth (List.length discard) (List.length done_brs)
          (List.length aside_brs) P.pr_branch br; *]*)
        match P.abd_simple args ~discard ~validation
                ~validate ~neg_validate acc br with
        | Some (acc, validation) ->
          check_aside fails best discard acc validation (br::done_brs)
            aside_brs
        | None ->
          if best then culprit := Some br;
          if P.is_taut (P.extract_ans acc) || fails > !P.abd_fail_timeout
          then (
            (*[* Format.printf
              "abd-check_aside: quit failed [%d] at fails=%d@ \
               fail_timeout=%d@ ans=%a@\n%!" ddepth fails !P.abd_fail_timeout
              P.pr_ans (P.extract_ans acc); *]*)
            fail_stop
              ~exhausted:(not (P.is_taut (P.extract_ans acc)) &&
                          fails > !P.abd_fail_timeout)
              ~discarded:(discard != init_discard)
              br)
          else
            loop (fails+1) (P.discard_ans acc::discard)
              init_acc init_validation [] []
              (all_aside @ List.rev done_brs) in

    if brs = [] then init_acc
    else loop 0 discard init_acc init_validation [] [] brs    

end


let transitive_cl = OrderClosure.transitive_cl
