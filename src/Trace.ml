(** Search trace for diagnosing convergence and numeric abduction (#90, #275).

    Tracing is off by default so standard output and expectations stay
    unchanged. The [-trace] flag sends per-pass and abduction lines to
    stderr, and [-trace_answers] sends each pass's proposed predicate
    answers; both flush at once so a run stopped mid-pass still shows
    where it was.

    The sink is global state for the same reason as [Strategy]: tracing is
    invoked from [Infer], [GuardBudget], [SearchReplays], and [SearchWiring].
    [Trace] lives in [invargent_infer], outside [invargent_shared], so
    [Invargent_search] reaches [Trace] only through the [Settings.t] and
    [NumEnv.t] observers that [SearchWiring] connects. Tests use {!capture}
    to collect lines without touching stderr.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

let sink : (string -> unit) option ref = ref None
let trace_search = ref false
let trace_answers = ref false
let solve_start = ref 0.0
let current_pass_tags = ref ""
let pass_observer : (int -> unit) option ref = ref None

let enabled () = !sink <> None && !trace_search
let answers_enabled () = !sink <> None && !trace_answers
let any_enabled () = !sink <> None && (!trace_search || !trace_answers)

let emit line =
  match !sink with
  | None -> ()
  | Some f -> f line

(** Runs [f] while forwarding every line emitted to the current sink also to
    [observer], without changing the active flags or elapsed-time clock. If the
    underlying sink disables itself (for instance [install_stderr] on
    [Sys_error]), keep it disabled rather than restoring the failed sink. *)
let with_tee observer f =
  let saved_sink = !sink in
  let installed =
    match saved_sink with
    | None -> None
    | Some orig ->
      let wrapped line =
        observer line;
        orig line in
      sink := Some wrapped;
      Some wrapped in
  Fun.protect
    ~finally:(fun () ->
        match installed, !sink with
        | Some wrapped, Some cur when cur == wrapped -> sink := saved_sink
        | _ -> ())
    f

let install_stderr () =
  sink := Some (fun line ->
      try Printf.eprintf "%s\n%!" line
      with Sys_error _ -> sink := None)

let to_stderr () =
  trace_search := true;
  install_stderr ()

let answers_to_stderr () =
  trace_answers := true;
  install_stderr ()

(** Runs [f] while collecting every trace line it emits, then restores
    the previous sink and flags, also after an exception. *)
let capture ?(search=true) ?(answers=false) f =
  let saved_sink = !sink in
  let saved_search = !trace_search in
  let saved_answers = !trace_answers in
  let saved_start = !solve_start in
  let saved_tags = !current_pass_tags in
  let lines = ref [] in
  sink := if search || answers then Some (fun line -> lines := line :: !lines) else None;
  trace_search := search;
  trace_answers := answers;
  solve_start := Sys.time ();
  current_pass_tags := "";
  Fun.protect
    ~finally:(fun () ->
        sink := saved_sink;
        trace_search := saved_search;
        trace_answers := saved_answers;
        solve_start := saved_start;
        current_pass_tags := saved_tags)
    (fun () ->
        let res = f () in
        res, List.rev !lines)

let elapsed () = Sys.time () -. !solve_start

(** Why inference solves an item. *)
type item_run =
  | Item_itself
  | Flexible_retry  (** after a rigid failure, for its diagnostic *)
  | Guard_confirmation  (** to test what a guard hole's report claims (#1199, #1200) *)

let item ~run name =
  if any_enabled () then
    let suffix = match run with
      | Item_itself -> ""
      | Flexible_retry -> " diagnostic_retry=flexible"
      | Guard_confirmation -> " guard_confirmation" in
    emit (Printf.sprintf "TRACE item %s%s" name suffix)

let solve_begin () =
  if any_enabled () then (
    solve_start := Sys.time ();
    current_pass_tags := "")

(* [active_work] reads the running total of the guarded-work budget in force.
   [GuardBudget] calls this module, so its reader arrives as an argument. It is
   a function so that an untraced run never reads the total. *)
let guard_work_str active_work =
  match active_work () with
  | None -> ""
  | Some used -> Printf.sprintf " guard_work=%d" used

let solve_retry ~active_work name =
  if enabled () then
    emit (Printf.sprintf "TRACE solve retry=%s%s t=%.3fs"
            name (guard_work_str active_work) (elapsed ()))

let solve_end ~active_work outcome iter_no =
  if enabled () then
    let pass_str = if iter_no >= 0 then Printf.sprintf " pass=%d" iter_no else "" in
    emit (Printf.sprintf "TRACE solve %s%s%s t=%.3fs"
            outcome pass_str (guard_work_str active_work) (elapsed ()))

(** Reports the most actual loop entries in one attempt by [f], including
    passes from attempts that raise. A fixture can start several searches.
    The suite records zero when [f] enters no loop. The CLI tally leaves
    the count blank for a refusal before search. *)
let with_max_pass_count report f =
  let saved_observer = !pass_observer in
  let highest = ref 0 in
  pass_observer := Some (fun count -> highest := max !highest count);
  Fun.protect f ~finally:(fun () ->
      pass_observer := saved_observer;
      report !highest)

let pass ~pass_count ~restart ~retry ~supplier iter_no =
  (match !pass_observer with Some observe -> observe pass_count | None -> ());
  if any_enabled () then (
    let tags =
      (if restart then ["restart"] else []) @
      (if retry then ["retry"] else []) @
      (if supplier then ["supplier"] else []) in
    let tag_str = match tags with
      | [] -> ""
      | _ -> " " ^ String.concat " " tags in
    current_pass_tags := tag_str;
    if enabled () then
      emit (Printf.sprintf "TRACE pass %d%s pass_count=%d t=%.3fs"
              iter_no tag_str pass_count (elapsed ())))

type split_mode = Unsplit | Split | Unsplit_fallback
type retry_mode = Direct | Const_global | Const_local

let split_mode_str = function
  | Unsplit -> "unsplit"
  | Split -> "split"
  | Unsplit_fallback -> "unsplit-fallback"

let attempt_str ~retry ~split ~kept_dead =
  let base = match retry with
    | Direct -> split_mode_str split
    | Const_global -> "const-retry-global/" ^ split_mode_str split
    | Const_local -> "const-retry-local/" ^ split_mode_str split in
  if kept_dead then base ^ "+keep-dead" else base

let num_abd ~iter_no ~site ~retry ~split ~kept_dead ~round_int ?retry_budget () =
  if enabled () then
    let site_str = match site with None -> "" | Some s -> " site=" ^ s in
    let retry_str = match retry_budget with
      | None -> ""
      | Some (used, limit) -> Printf.sprintf " retry_used=%d retry_limit=%d" used limit in
    emit (Printf.sprintf "TRACE num_abd pass=%d%s attempt=%s round_int=%b%s t=%.3fs"
            iter_no site_str (attempt_str ~retry ~split ~kept_dead) round_int retry_str (elapsed ()))

let num_retry ~active_work ~kind ~used ~limit ~exhausted =
  if enabled () then
    emit (Printf.sprintf "TRACE num_retry kind=%s used=%d limit=%d exhausted=%b%s t=%.3fs"
            kind used limit exhausted (guard_work_str active_work) (elapsed ()))

let num_limit check used limit =
  if enabled () then
    emit (Printf.sprintf "TRACE num_limit check=%s used=%d limit=%d t=%.3fs"
            check used limit (elapsed ()))

(** Numeric charges of an inference that tests what a guard hole's report claims (#1249). *)
let confirmation_charges used limit =
  if enabled () then
    emit (Printf.sprintf "TRACE guard_confirmation charges=%d limit=%s" used
            (Option.fold ~none:"none" ~some:string_of_int limit))

let guard_work ~used ~limit ~separator ~separator_limits ~validate ~candidates ~prep ~other ~stops =
  if enabled () then
    emit (Printf.sprintf
            "TRACE guard_work used=%d limit=%d separator=%d separator_limits=%d validate=%d candidates=%d prep=%d other=%d stops=%d t=%.3fs"
            used limit separator separator_limits validate candidates prep other stops (elapsed ()))

let neg_num ~iter_no ~site ~stage ~live ~dead ~kept ~dropped =
  if enabled () then
    let site_str = match site with None -> "" | Some s -> " site=" ^ s in
    emit (Printf.sprintf "TRACE neg_num pass=%d%s stage=%s live=%d dead=%d kept=[%s] dropped=[%s] t=%.3fs"
            iter_no site_str stage live dead (Aux.one_line kept) (Aux.one_line dropped) (elapsed ()))

let num_proved ~iter_no ~site ~goals =
  if enabled () then
    let site_str = match site with None -> "" | Some s -> " site=" ^ s in
    emit (Printf.sprintf "TRACE num_proved pass=%d%s goals=[%s] t=%.3fs"
            iter_no site_str (Aux.one_line goals) (elapsed ()))

type answer_kind = Pre | Post

let answer_kind_str = function
  | Pre -> "pre"
  | Post -> "post"

let answer ~iter_no ~kind pred_id text =
  if answers_enabled () then
    let body = match Aux.one_line text with "" -> "true" | s -> s in
    emit (Printf.sprintf "TRACE answer pass=%d%s kind=%s X%d = %s t=%.3fs"
            iter_no !current_pass_tags (answer_kind_str kind) pred_id body (elapsed ()))
