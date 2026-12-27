(** Runtime ownership for guarded-search work budgets and row/fuel limits (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

open NumDefs

let guard_abduction_work = ref 8_000_000
let search_max_rows = ref 8_192
let abd_timeout_count = ref 1000
let confirmation_limit = ref 1_000_000
let undecided_confirmation_limit = ref 100_000

type charge_count = { limit : int option; mutable charged : int; mutable spent : bool }

let active_count : charge_count option ref = ref None

let count_charge n =
  match !active_count with
  | None -> ()
  | Some count ->
    (* The caller has not done the work of a refused charge. A smaller charge
       could still fit, so the count stays spent. *)
    if count.spent
    || Option.fold ~none:false ~some:(fun limit -> n > limit - count.charged) count.limit
    then (count.spent <- true; raise Confirmation_limit);
    count.charged <- count.charged + n

let counting_charges ?limit f =
  let count = { limit; charged = 0; spent = false } in
  let previous = !active_count in
  active_count := Some count;
  Fun.protect
    ~finally:(fun () ->
        active_count := previous;
        Trace.confirmation_charges count.charged limit)
    (fun () -> try Some (f ()) with Confirmation_limit -> None)

type guard_hooks = {
  spend_work : guard_work_kind -> int -> unit;
  separator_limit : unit -> unit;
  separator_skip : unit -> bool;
  projection_exhausted : unit -> unit;
  push_probe : Strategy.t -> unit;
  pop_probe : unit -> unit;
}

type guard_search_budget = {
  spend_work : guard_work_kind -> int -> unit;
  separator_limit : unit -> unit;
  separator_skip : unit -> bool;
  projection_exhausted : unit -> unit;
  push_probe : Strategy.t -> unit;
  pop_probe : unit -> unit;
  intervened : bool ref;
  used : int ref;
  trace_summary : unit -> unit;
}

let active_guard_budget : guard_search_budget option ref = ref None

let make_guard_search_budget () =
  let limit = !guard_abduction_work in
  let used = ref 0 in
  let separator = ref 0 and separator_limits = ref 0 in
  let validate = ref 0 and candidates = ref 0 and prep = ref 0 and other = ref 0 in
  (* A required projection can reach its row limit in every replay of an
     item. Each replay has its own local counter. *)
  let stops = ref 0 and max_stops = 4 in
  (* Affine separator search is an optional proposal heuristic inside
     [negation_elim]. Once four checks exceed the separator row cap,
     skip further separator projections for this item so repeated blowups
     do not exhaust the shared work budget. Leaving the guarded search
     running still lets forbidden-branch satisfiability checks, later
     strategies, and call-key admission checks succeed or refute the item. *)
  let max_separator_limits = 4 in
  let intervened = ref false in
  let active_probes : Strategy.t list ref = ref [] in
  let work_probes : Strategy.t list ref = ref [] in
  let sep_probes : Strategy.t list ref = ref [] in
  let proj_probes : Strategy.t list ref = ref [] in
  let note_probes target =
    List.iter (fun s ->
        if not (List.memq s !target) then target := s :: !target)
      !active_probes in
  let mark_probes target =
    intervened := true;
    List.iter Strategy.mark !target in
  let trace_summary () =
    Trace.guard_work ~used:!used ~limit ~separator:!separator
      ~separator_limits:!separator_limits ~validate:!validate
      ~candidates:!candidates ~prep:!prep ~other:!other ~stops:!stops in
  let bucket_of = function
    | Guard_separator -> separator
    | Guard_validate -> validate
    | Guard_candidate -> candidates
    | Guard_candidate_prep -> prep
    | Guard_other_rows -> other in
  let spend_work kind =
    let bucket = bucket_of kind in
    fun n ->
      if n > 0 then note_probes work_probes;
      if n > limit - !used then (
        mark_probes work_probes;
        Trace.num_limit "guarded_abduction.work" !used limit;
        raise (Guard_search_limit guard_search_limit_msg));
      used := !used + n;
      bucket := !bucket + n in
  let separator_limit () =
    note_probes sep_probes;
    incr separator_limits;
    if !separator_limits = max_separator_limits then
      Trace.num_limit "guarded_abduction.separators" !separator_limits max_separator_limits in
  let separator_skip () =
    if !separator_limits >= max_separator_limits then (
      mark_probes sep_probes;
      true)
    else false in
  let projection_exhausted () =
    note_probes proj_probes;
    incr stops;
    if !stops >= max_stops then (
      mark_probes proj_probes;
      Trace.num_limit "guarded_abduction.projections" !stops max_stops;
      raise (Guard_search_limit guard_projection_limit_msg)) in
  let push_probe s = active_probes := s :: !active_probes in
  let pop_probe () =
    match !active_probes with
    | _ :: rest -> active_probes := rest
    | [] -> () in
  { spend_work; separator_limit; separator_skip; projection_exhausted;
    push_probe; pop_probe; intervened; used; trace_summary }

let with_guard_probe s f =
  match !active_guard_budget with
  | None -> f ()
  | Some budget ->
    budget.push_probe s;
    Fun.protect ~finally:budget.pop_probe f

let guard_budget_intervened budget = !(budget.intervened)
let trace_guard_search_budget budget = budget.trace_summary ()

let with_guard_search_budget budget search =
  let previous = !active_guard_budget in
  active_guard_budget := Some budget;
  Fun.protect ~finally:(fun () -> active_guard_budget := previous) search

let without_guard_search_budget f =
  let previous = !active_guard_budget in
  active_guard_budget := None;
  Fun.protect ~finally:(fun () -> active_guard_budget := previous) f

let active_guard_work () =
  Option.map (fun budget -> !(budget.used)) !active_guard_budget

let active_guard_hooks () =
  Option.map (fun b -> {
      spend_work = b.spend_work;
      separator_limit = b.separator_limit;
      separator_skip = b.separator_skip;
      projection_exhausted = b.projection_exhausted;
      push_probe = b.push_probe;
      pop_probe = b.pop_probe;
    }) !active_guard_budget

let charge_guard_rows ?(kind = Guard_other_rows) rows =
  match !active_guard_budget with
  | None -> rows
  | Some budget ->
    let spend = budget.spend_work kind in
    fun n -> rows n; spend n

let traced_row_charge check =
  let limit = !search_max_rows in
  let charge =
    NumLogic.row_charge ~on_limit:(fun used -> Trace.num_limit check used limit) (Some limit) in
  fun n -> charge n; count_charge n

let search_row_charge check =
  charge_guard_rows (traced_row_charge check)
