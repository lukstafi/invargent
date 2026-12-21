(* Subprocess workload for deterministic profiler tests (#980, #955).

   Arms the real sampling profiler via [Profile.install_from_env], descends
   non-tail-recursively to [-frames] call frames, and spins at the bottom
   until the profiler records enough samples (or a generous wall-clock bound
   expires). Running until a sample is taken removes timer luck while still
   failing when deep frames are truncated. With [-hold], it prints
   [ProfileProbe ready] on stdout at that point and keeps spinning, so a test
   can stop it with a signal while it still runs. *)

let[@inline never] rec work_step n acc =
  if n <= 0 then acc
  else work_step (n - 1) ((acc * 3 + 1) lxor n)

let[@inline never] spin h ~ticks0 ~target_at_limit ~max_deep_ticks ~hold ~deadline =
  let rec loop ready acc =
    let reached_limit =
      target_at_limit > 0 && Profile.at_limit h >= target_at_limit in
    let reached_ticks =
      max_deep_ticks > 0 && Profile.ticks h - ticks0 >= max_deep_ticks in
    if (reached_limit || reached_ticks) && not hold then `Done acc
    else if (reached_limit || reached_ticks) && not ready then begin
      print_string "ProfileProbe ready\n";
      flush stdout;
      loop true acc
    end
    else if Unix.gettimeofday () >= deadline then `Timeout (acc, Profile.ticks h - ticks0)
    else loop ready (work_step 4096 acc) in
  loop false 0

let[@inline never] rec descend depth f =
  if depth <= 0 then f ()
  else
    (* Keep [saved] live across the call so the frame stays on the stack. *)
    let saved = Sys.opaque_identity depth in
    let res = descend (depth - 1) f in
    ignore (Sys.opaque_identity saved);
    res

let fail_usage msg =
  Printf.eprintf "ProfileProbe: %s\n%!" msg;
  exit 2

let () =
  let frames = ref 300 in
  let target_at_limit = ref 1 in
  let max_deep_ticks = ref 5 in
  let timeout = ref 30.0 in
  let hold = ref false in
  let specs = [
    "-frames", Arg.Set_int frames,
    "N Recursive call depth before spinning (default 300)";
    "-target-at-limit", Arg.Set_int target_at_limit,
    "N Stop once at_limit reaches N (0 disables, default 1)";
    "-max-deep-ticks", Arg.Set_int max_deep_ticks,
    "N Stop once N ticks fire at full depth (0 disables, default 5)";
    "-timeout", Arg.Set_float timeout,
    "SEC Wall-clock bound in seconds (default 30.0)";
    "-hold", Arg.Set hold,
    " Once a stop condition holds, print a ready line on stdout and spin until \
     a signal or the wall-clock bound ends the run";
  ] in
  Arg.parse specs
    (fun arg -> fail_usage ("unexpected argument: " ^ arg))
    "ProfileProbe [options]";
  if !frames < 0 then fail_usage "-frames must be nonnegative";
  if !target_at_limit < 0 then fail_usage "-target-at-limit must be nonnegative";
  if !max_deep_ticks < 0 then fail_usage "-max-deep-ticks must be nonnegative";
  if !target_at_limit = 0 && !max_deep_ticks = 0 then
    fail_usage "at least one of -target-at-limit or -max-deep-ticks must be positive";
  if not (Float.is_finite !timeout) || !timeout <= 0.0 then
    fail_usage "-timeout must be a positive finite number";
  let h =
    match Profile.install_from_env () with
    | Some h -> h
    | None -> fail_usage "INVARGENT_PROFILE must be set" in
  let res =
    descend !frames (fun () ->
        let ticks0 = Profile.ticks h in
        let deadline = Unix.gettimeofday () +. !timeout in
        spin h ~ticks0 ~target_at_limit:!target_at_limit
          ~max_deep_ticks:!max_deep_ticks ~hold:!hold ~deadline) in
  match res with
  | `Done acc -> ignore (Sys.opaque_identity acc)
  | `Timeout (acc, deep_ticks) ->
    ignore (Sys.opaque_identity acc);
    Printf.eprintf
      "ProfileProbe: timed out after %.2fs (ticks=%d deep_ticks=%d at_limit=%d depth=%d)\n%!"
      !timeout (Profile.ticks h) deep_ticks (Profile.at_limit h) (Profile.depth h);
    exit 1
