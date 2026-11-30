(* A sampling profiler, armed when INVARGENT_PROFILE is set. Every 10 ms of
   CPU time a SIGPROF tick records the OCaml call stack. At exit it prints
   to stderr, for each function, the ticks it was on the stack (inclusive)
   and the ticks it was the top frame (self), largest first, also when
   SIGINT or SIGTERM stops the run. The value of INVARGENT_PROFILE is the
   number of rows to print; an empty or non-numeric value prints 40. *)
let profile rows =
  let inclusive = Hashtbl.create 256 and self = Hashtbl.create 256 in
  let ticks = ref 0 in
  let bump table key =
    Hashtbl.replace table key (1 + Option.value ~default:0 (Hashtbl.find_opt table key)) in
  let frame slot = match Printexc.Slot.name slot with
    | Some name -> name
    | None -> match Printexc.Slot.location slot with
      | Some l -> Printf.sprintf "%s:%d" l.Printexc.filename l.Printexc.line_number
      | None -> "?" in
  let tick _ =
    incr ticks;
    match Printexc.backtrace_slots (Printexc.get_callstack 200) with
    | None -> ()
    | Some slots ->
      let names = List.map frame (Array.to_list slots) in
      (* The handler itself is the top frame; skip it. *)
      let names = match names with _ :: rest -> rest | [] -> [] in
      (match names with top :: _ -> bump self top | [] -> ());
      List.iter (bump inclusive) (List.sort_uniq compare names) in
  let reported = ref false in
  let report () =
    if not !reported then begin
      reported := true;
      (* Stop sampling first, so the report does not count itself. *)
      ignore (Unix.setitimer Unix.ITIMER_PROF
                Unix.{ it_interval = 0.; it_value = 0. });
      let top table =
        let all = Hashtbl.fold (fun k n acc -> (n, k) :: acc) table [] in
        List.filteri (fun i _ -> i < rows) (List.sort (fun a b -> compare b a) all) in
      Printf.eprintf "PROFILE %d ticks of 10 ms\nPROFILE inclusive:\n" !ticks;
      List.iter (fun (n, k) -> Printf.eprintf "PROFILE %6d %s\n" n k) (top inclusive);
      Printf.eprintf "PROFILE self:\n";
      List.iter (fun (n, k) -> Printf.eprintf "PROFILE %6d %s\n" n k) (top self);
      flush stderr
    end in
  at_exit report;
  (* A run stopped by a time limit still reports, then dies of the same
     signal, so its parent sees how it ended. *)
  List.iter (fun s -> Sys.set_signal s (Sys.Signal_handle (fun _ ->
      report ();
      Sys.set_signal s Sys.Signal_default;
      Unix.kill (Unix.getpid ()) s)))
    [Sys.sigint; Sys.sigterm];
  Sys.set_signal Sys.sigprof (Sys.Signal_handle tick);
  ignore (Unix.setitimer Unix.ITIMER_PROF
            Unix.{ it_interval = 0.01; it_value = 0.01 })

let () =
  (match Sys.getenv_opt "INVARGENT_PROFILE" with
   | None -> ()
   | Some n -> profile (Option.value ~default:40 (int_of_string_opt n)));
  InvarGenT.main ()
