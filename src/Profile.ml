(* A sampling profiler, armed when INVARGENT_PROFILE is set. Every 10 ms of
   CPU time a SIGPROF tick records the OCaml call stack. At exit it prints
   to stderr, for each function, the ticks it was on the stack (inclusive)
   and the ticks it was the top frame (self), largest first, also when
   SIGINT or SIGTERM stops the run. INVARGENT_PROFILE limits the two
   function tables. A folded profile needs every distinct stack. *)

type t = {
  depth : int;
  ticks : int ref;
  at_limit : int ref;
  folded : (string, int) Hashtbl.t option;
}

let depth h = h.depth
let ticks h = !(h.ticks)
let at_limit h = !(h.at_limit)
let folded_count h =
  match h.folded with
  | None -> 0
  | Some table -> Hashtbl.length table

let profile rows =
  let depth =
    match Option.bind (Sys.getenv_opt "INVARGENT_PROFILE_DEPTH") int_of_string_opt with
    | Some n when n >= 2 && n <= 4096 -> n
    | _ -> 200 in
  let folded =
    if Sys.getenv_opt "INVARGENT_PROFILE_FOLDED" = Some "1" then
      Some (Hashtbl.create 256)
    else None in
  let inclusive = Hashtbl.create 256 and self = Hashtbl.create 256 in
  let ticks = ref 0 and at_limit = ref 0 in
  let bump table key =
    Hashtbl.replace table key (1 + Option.value ~default:0 (Hashtbl.find_opt table key)) in
  let frame slot = match Printexc.Slot.name slot with
    | Some name -> name
    | None -> match Printexc.Slot.location slot with
      | Some l -> Printf.sprintf "%s:%d" l.Printexc.filename l.Printexc.line_number
      | None -> "?" in
  let record stack =
    incr ticks;
    if Printexc.raw_backtrace_length stack = depth then incr at_limit;
    match Printexc.backtrace_slots stack with
    | None -> ()
    | Some slots ->
      let names = List.map frame (Array.to_list slots) in
      (* The handler itself is the top frame; skip it. *)
      let names = match names with _ :: rest -> rest | [] -> [] in
      match names with
      | [] -> ()
      | top :: _ ->
        bump self top;
        Option.iter (fun table -> bump table (String.concat ";" (List.rev names))) folded;
        List.iter (bump inclusive) (List.sort_uniq compare names) in
  let print_report () =
    Sys.set_signal Sys.sigprof Sys.Signal_ignore;
    ignore (Unix.setitimer Unix.ITIMER_PROF
              Unix.{ it_interval = 0.; it_value = 0. });
    let gc = Gc.quick_stat () in
    let top table =
      let all = Hashtbl.fold (fun k n acc -> (n, k) :: acc) table [] in
      List.filteri (fun i _ -> i < rows) (List.sort (fun a b -> compare b a) all) in
    Printf.eprintf "PROFILE %d ticks of 10 ms\nPROFILE inclusive:\n" !ticks;
    List.iter (fun (n, k) -> Printf.eprintf "PROFILE %6d %s\n" n k) (top inclusive);
    Printf.eprintf "PROFILE self:\n";
    List.iter (fun (n, k) -> Printf.eprintf "PROFILE %6d %s\n" n k) (top self);
    Printf.eprintf "PROFILE depth=%d at_limit=%d\n" depth !at_limit;
    Printf.eprintf
      "PROFILE gc minor_words=%.0f promoted_words=%.0f major_words=%.0f \
       minor_collections=%d major_collections=%d heap_words=%d top_heap_words=%d\n"
      gc.minor_words gc.promoted_words gc.major_words gc.minor_collections
      gc.major_collections gc.heap_words gc.top_heap_words;
    Option.iter (Hashtbl.iter (fun stack n ->
        Printf.eprintf "PROFILE folded %s %d\n" stack n)) folded;
    flush stderr in
  (* OCaml can dispatch another handler at a poll point. Finish the current
     sample before reporting, and finish the report before dying. OCaml
     blocks a signal while its own handler runs, so only a different
     signal can cut the SIGTERM report short. *)
  let phase = ref `Idle and pending_stop = ref 0 in
  let reraise_stop () =
    let s = !pending_stop in
    if s <> 0 then begin
      Sys.set_signal s Sys.Signal_default;
      Unix.kill (Unix.getpid ()) s
    end in
  let report () =
    match !phase with
    | `Sampling | `Reporting -> ()
    | `Reported -> reraise_stop ()
    | `Idle ->
      phase := `Reporting;
      Fun.protect print_report
        ~finally:(fun () -> phase := `Reported; reraise_stop ()) in
  let finish_sample () =
    phase := `Idle;
    if !pending_stop <> 0 then report () in
  let tick _ =
    if !phase = `Idle && !pending_stop = 0 then begin
      phase := `Sampling;
      (* Capture here so the only profiler frame is [tick] itself. *)
      match record (Printexc.get_callstack depth) with
      | () -> finish_sample ()
      | exception exn -> finish_sample (); raise exn
    end in
  let stop s =
    if !pending_stop = 0 then pending_stop := s;
    report () in
  at_exit report;
  List.iter (fun s -> Sys.set_signal s (Sys.Signal_handle stop))
    [Sys.sigint; Sys.sigterm];
  Sys.set_signal Sys.sigprof (Sys.Signal_handle tick);
  ignore (Unix.setitimer Unix.ITIMER_PROF
            Unix.{ it_interval = 0.01; it_value = 0.01 });
  { depth; ticks; at_limit; folded }

let install_from_env () =
  match Sys.getenv_opt "INVARGENT_PROFILE" with
  | None -> None
  | Some n -> Some (profile (Option.value ~default:40 (int_of_string_opt n)))
