(** Proposer interface and single strategy driver for InvarGenT (#24).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

type finished_candidate = {
  bindings : (string * Terms.typ_scheme) list;
  items : Terms.annot_item list;
  reusable_schemes : Terms.typ_scheme list;
}

type verdict =
  | Accepted
  | Accepted_original
  | Refuted of exn
  | Undecided of exn

type 'p failure = {
  exn : exn;
  flags : Defs.solver_flags;
  last : 'p;
  refuted : bool;
}

type snapshot = {
  all_ex_types : (int * Defs.loc) list;
  extype_id : int;
  include_constructors : bool;
  sigma_stacks :
    (Terms.cns_name *
     (Defs.var_name list * Terms.formula * Terms.typ list *
      Terms.cns_name * Defs.var_name list) list) list;
}

type checked_candidate = {
  finished : finished_candidate;
  state : snapshot;
}

type 'a found = {
  value : 'a;
  state : snapshot;
  flags : Defs.solver_flags;
  mutable checked : checked_candidate option;
}

let found_value f = f.value

type ('p, 'a) candidates =
  | Nothing
  | Retry of 'p
  | Problem of 'p * (('a found, 'p failure) result -> ('p, 'a) candidates)
  | Tentative of 'p * (('a found, 'p failure) result -> ('p, 'a) candidates)
  | Answer of 'a
  | Answer_or of 'a * ('p failure -> ('p, 'a) candidates)
  | Keep of 'a found
  | Check_or of 'a found * ('p failure -> ('p, 'a) candidates)
  | Fail of 'p failure
  | Refuse of exn

type ('p, 'a) ask =
  | Instead of ('p -> (unit -> ('p, 'a) candidates) option)
  | On_failure of ('p -> 'p failure -> (unit -> ('p, 'a) candidates) option)
  | On_refutation of ('p -> (unit -> ('p, 'a) candidates) option)
  | On_answer of ('p -> 'a found -> (unit -> ('p, 'a) candidates) option)

type ('p, 'a) strategy = {
  switch : Strategy.t option;
  ask : ('p, 'a) ask;
}

type ('p, 'a) layer = {
  strategies : ('p, 'a) strategy list;
  on_enter : ('p -> 'p) option;
  on_escape : ('p -> exn -> 'p failure option) option;
}

let make_layer ?on_enter ?on_escape strategies =
  { strategies; on_enter; on_escape }

let affine_search = ref NumDefs.Ordinary
let joint_search = ref NumDefs.Ordinary
let guard_choice = ref NumDefs.Ordinary

let with_fits (fits : NumDefs.fits) f =
  let prev_affine = !affine_search
  and prev_joint = !joint_search
  and prev_guard = !guard_choice in
  affine_search := fits.affine;
  joint_search := fits.joint;
  guard_choice := fits.guard;
  Fun.protect
    ~finally:(fun () ->
        affine_search := prev_affine;
        joint_search := prev_joint;
        guard_choice := prev_guard)
    f

let let_reading = ref NumDefs.Ordinary

let index_reading = ref NumDefs.Ordinary

let with_reading mode reading f =
  let prev = !mode in
  mode := reading;
  Fun.protect ~finally:(fun () -> mode := prev) f

let with_let_reading reading f = with_reading let_reading reading f
let with_index_reading reading f = with_reading index_reading reading f

let function_binding = ref NumDefs.Ordinary

let with_function_binding binding f =
  let prev = !function_binding in
  function_binding := binding;
  Fun.protect ~finally:(fun () -> function_binding := prev) f

let save ?(include_constructors = false) () =
  let all_ex_types = !Terms.all_ex_types in
  (* An expanded guard can register the same package more than once.
     Save its stack once, oldest first for replay with [Hashtbl.add]. *)
  let names =
    if include_constructors then Terms.CNames.of_seq (Hashtbl.to_seq_keys Terms.sigma)
    else List.fold_left (fun names (id, _) ->
        Terms.CNames.add (Terms.Extype id) names) Terms.CNames.empty all_ex_types in
  let sigma_stacks = Terms.CNames.fold (fun name stacks ->
      (name, List.rev (Hashtbl.find_all Terms.sigma name)) :: stacks) names [] in
  { all_ex_types; extype_id = !Terms.extype_id; include_constructors; sigma_stacks }

let restore snap =
  if snap.include_constructors then Hashtbl.clear Terms.sigma
  else (
    let clear = Aux.hashtbl_remove_all Terms.sigma in
    List.iter (fun (name, _) -> clear name) snap.sigma_stacks;
    (* A failed attempt can allocate an id before registering its package. *)
    for id = snap.extype_id + 1 to !Terms.extype_id do
      clear (Terms.Extype id)
    done;
    if !Terms.all_ex_types != snap.all_ex_types then
      List.iter (fun (id, _) -> clear (Terms.Extype id)) !Terms.all_ex_types);
  List.iter (fun (name, stack) ->
      List.iter (Hashtbl.add Terms.sigma name) stack) snap.sigma_stacks;
  Terms.all_ex_types := snap.all_ex_types;
  Terms.extype_id := snap.extype_id

type driver = {
  mutable gamma : (string * Terms.typ_scheme) list;
  mutable reusable_cycle_schemes : Terms.typ_scheme list;
  mutable rev_items : Terms.annot_item list;
  enabled : Strategy.t -> bool;
  accept : Terms.annot_item list -> verdict;
  on_commit : Terms.annot_item list -> unit;
  report : Terms.annot_item list -> string -> Terms.typ_scheme -> unit;
}

let create
    ?(initial_gamma = [])
    ?(enabled = Strategy.default_enabled)
    ?(accept = fun _ -> Accepted)
    ?(on_commit = ignore)
    ?(report = fun _ _ _ -> ())
    () =
  {
    gamma = initial_gamma;
    reusable_cycle_schemes = [];
    rev_items = [];
    enabled;
    accept;
    on_commit;
    report;
  }

let fork_for_diagnostics ?(bindings = []) d =
  { d with
    gamma = bindings @ d.gamma;
    accept = (fun _ -> Accepted);
    on_commit = ignore;
    report = (fun _ _ _ -> ()) }

let checker_accept session items =
  try
    let verdict = ref Accepted in
    let on_undecided_views _ = verdict := Accepted_original in
    Checker.check_candidate ~on_undecided_views session items;
    !verdict
  with
  | Checker.Rejected { refuted = true; _ } as exn -> Refuted exn
  | Checker.Rejected { refuted = false; _ } as exn -> Undecided exn

let checker_agrees ~declarations items =
  let verbose = !Checker.verbose and log_file = !Checker.log_file and log = !Smt.log in
  Fun.protect
    ~finally:(fun () ->
        Checker.verbose := verbose;
        Checker.log_file := log_file;
        Smt.log := log)
    (fun () ->
       Checker.verbose := false;
       Checker.log_file := "";
       Smt.log := None;
       match Checker.with_session ~declarations (fun session ->
           match checker_accept session items with
           | Accepted | Accepted_original -> Checker.finish_session session; true
           | Refuted _ | Undecided _ -> false) with
       | agrees -> Ok agrees
       | exception Defs.Report_toplevel (msg, _) -> Error msg)

let gamma d = d.gamma
let reusable_cycle_schemes d = d.reusable_cycle_schemes
let is_enabled d s = Strategy.consult ~enabled:d.enabled s
let peek_enabled d s = d.enabled s
let results d = List.rev d.gamma, List.rev d.rev_items

(* Internal control exceptions for hard stops that bypass ordinary fallbacks. *)
exception Undecided_stop of exn
exception Refused_stop of exn

let is_search_failure = function
  | Terms.NoAnswer _ | Terms.Contradiction _ | Checker.Rejected _ -> true
  | NumDefs.Coefficient_overflow _ -> true
  | _ -> false

let original_guards items =
  let open Terms in
  List.map (function
      | ILetVal (d,p,e,s,b,c,prov,lc) ->
        ILetVal (d,p,e,s,b,{c with views = []},prov,lc)
      | ILetRecVal (d,x,e,s,t,c,prov,lc) ->
        ILetRecVal (d,x,e,s,t,{c with views = []},prov,lc)
      | item -> item) items

let solve driver ~finish ~leaf ~layers problem =
  let item_snap = save () in
  let first_refutation : exn option ref = ref None in
  let record_refutation exn =
    if !first_refutation = None then first_refutation := Some exn in
  let check_found (f : 'a found) : (checked_candidate, exn * bool) result =
    match f.checked with
    | Some cc -> Ok cc
    | None ->
      restore f.state;
      Defs.restore_solver_flags f.flags;
      let finished =
        try Ok (finish f.value)
        with exn when is_search_failure exn -> Error exn in
      match finished with
      | Error exn -> Error (exn, false)
      | Ok finished ->
        (* Save any existential types created during finishing (e.g. pattern
           packing in LetVal) so commit retains them and rollback removes them. *)
        let post_finish_state = save () in
        match driver.accept finished.items with
        | (Accepted | Accepted_original) as verdict ->
          let finished = if verdict = Accepted then finished
            else {finished with items = original_guards finished.items} in
          let cc = { finished; state = post_finish_state } in
          f.checked <- Some cc;
          Ok cc
        | Refuted exn ->
          record_refutation exn;
          Error (exn, true)
        | Undecided exn ->
          raise (Undecided_stop exn) in
  let make_failure ?(refuted = false) last exn =
    let flags =
      if refuted then Defs.empty_solver_flags else Defs.save_solver_flags () in
    restore item_snap;
    { exn; flags; last; refuted } in
  let run_leaf ~tentative p =
    restore item_snap;
    Defs.clear_solver_flags ();
    try
      let value = leaf p in
      let f = { value; state = save (); flags = Defs.save_solver_flags (); checked = None } in
      if tentative then Ok f
      else
        match check_found f with
        | Ok _ -> Ok f
        | Error (exn, refuted) -> Error (make_failure ~refuted p exn)
    with exn when is_search_failure exn ->
      Error (make_failure p exn) in
  let consult_switch = function
    | None -> true
    | Some s -> is_enabled driver s in
  let rec eval_layers ~tentative ls p =
    match ls with
    | [] -> run_leaf ~tentative p
    | layer :: lower ->
      let p = match layer.on_enter with None -> p | Some f -> f p in
      let eval_below ~tentative p' = eval_layers ~tentative lower p' in
      let rec run_candidates ~tentative ~speculative current = function
        | Nothing -> current
        | Answer value ->
          let f = { value; state = save (); flags = Defs.empty_solver_flags; checked = None } in
          if tentative then Ok f
          else
            (match check_found f with
             | Ok _ -> Ok f
             | Error (exn, refuted) -> Error (make_failure ~refuted p exn))
        | Answer_or (value, on_fail) ->
          let f = { value; state = save (); flags = Defs.empty_solver_flags; checked = None } in
          if tentative then Ok f
          else
            (match check_found f with
             | Ok _ -> Ok f
             | Error (exn, refuted) ->
               run_candidates ~tentative ~speculative current
                 (on_fail (make_failure ~refuted p exn)))
        | Keep f ->
          restore f.state;
          if tentative then Ok f
          else
            (match check_found f with
             | Ok _ -> Ok f
             | Error (exn, refuted) -> Error (make_failure ~refuted p exn))
        | Check_or (f, on_fail) ->
          restore f.state;
          if tentative then Ok f
          else
            (match check_found f with
             | Ok _ -> Ok f
             | Error (exn, refuted) ->
               run_candidates ~tentative ~speculative current
                 (on_fail (make_failure ~refuted p exn)))
        | Fail f -> Error f
        | Refuse exn -> raise (Refused_stop exn)
        | Retry p' ->
          (match eval_below ~tentative p' with
           | Ok _ as ok -> ok
           | Error _
           | exception (Undecided_stop _ | Refused_stop _ | Defs.Report_toplevel _
                       | NumDefs.Projection_limit _ | NumDefs.Guard_search_limit _) ->
             current)
        | Problem (p', k) ->
          let res = eval_below ~tentative p' in
          run_candidates ~tentative ~speculative current (k res)
        | Tentative (p', k) ->
          let res =
            try eval_below ~tentative:true p' with
            | (Defs.Report_toplevel _ | NumDefs.Projection_limit NumDefs.Expansion) as exn ->
              Error (make_failure p' exn)
            | NumDefs.Guard_search_limit _ as exn when speculative -> Error (make_failure p' exn) in
          run_candidates ~tentative ~speculative current (k res) in
      let run_layer () =
        (* First check if any Instead strategy in this layer takes over.
           - [Nothing] declines, so the next [Instead] strategy (or the lower
             layers) runs.
           - A refuted [Answer] rolls back and continues to the next [Instead]
             strategy or lower layers; [first_refutation] preserves the
             rejection if no later candidate succeeds.
           - A [Problem]/[Tentative] that terminates with [Ok] or [Error]
             already ran the lower layers, so its outcome stands. *)
        let rec try_instead = function
          | [] -> None
          | { switch; ask = Instead ask } :: rest ->
            (match ask p with
             | None -> try_instead rest
             | Some thunk ->
               if not (consult_switch switch) then try_instead rest
               else
                 match thunk () with
                 | Nothing -> try_instead rest
                 | Answer _ as c ->
                   let sentinel = Error { exn = Exit; flags = Defs.empty_solver_flags; last = p; refuted = false } in
                   (match run_candidates ~tentative ~speculative:false sentinel c with
                    | Ok _ as ok -> Some ok
                    | Error _ -> try_instead rest)
                 | c ->
                   let sentinel = Error { exn = Exit; flags = Defs.empty_solver_flags; last = p; refuted = false } in
                   (match run_candidates ~tentative ~speculative:false sentinel c with
                    | Error { exn = Exit; _ } -> try_instead rest
                    | outcome -> Some outcome))
          | _ :: rest -> try_instead rest in
        let initial = match try_instead layer.strategies with
          | Some res -> res
          | None -> eval_below ~tentative p in
        List.fold_left (fun outcome strat ->
            match outcome, strat.ask with
            | _, Instead _ -> outcome
            | Error fail, On_failure ask ->
              (match ask p fail with
               | None -> outcome
               | Some thunk ->
                 if not (consult_switch strat.switch) then outcome
                 else run_candidates ~tentative ~speculative:false outcome (thunk ()))
            | Error _, On_refutation ask when !first_refutation <> None ->
              (match ask p with
               | None -> outcome
               | Some thunk ->
                 if not (consult_switch strat.switch) then outcome
                 else run_candidates ~tentative ~speculative:false outcome (thunk ()))
            | Ok ans, On_answer ask ->
              (match ask p ans with
               | None -> outcome
               | Some thunk ->
                 if not (consult_switch strat.switch) then outcome
                 else
                   let next = run_candidates ~tentative ~speculative:true outcome (thunk ()) in
                   (* If an improvement was refuted by the checker, keep the
                      already-checked incumbent rather than turning an Ok into
                      an Error. *)
                   match next, ans.checked with
                   | Error { refuted = true; _ }, Some _ ->
                     restore ans.state;
                     Ok ans
                   | _ -> next)
            | _ -> outcome)
          initial layer.strategies in
      try run_layer () with
      | Undecided_stop _ as exn -> raise exn
      | Refused_stop exn ->
        (match layer.on_escape with
         | Some handle ->
           (match handle p exn with
            | Some fail -> restore item_snap; Error fail
            | None -> raise (Refused_stop exn))
         | None -> raise (Refused_stop exn))
      | exn ->
        (match layer.on_escape with
         | Some handle ->
           (match handle p exn with
            | Some fail -> restore item_snap; Error fail
            | None -> raise exn)
         | None -> raise exn) in
  Strategy.with_selection driver.enabled @@ fun () ->
  Defs.clear_solver_flags ();
  try
    match eval_layers ~tentative:false (List.rev layers) problem with
    | Ok f ->
      (match check_found f with
       | Ok cc ->
         restore cc.state;
         Defs.clear_solver_flags ();
         cc
       | Error (exn, refuted) ->
         restore item_snap;
         if refuted then Defs.clear_solver_flags ();
         raise exn)
    | Error fail ->
      restore item_snap;
      (match !first_refutation with
       | Some exn ->
         Defs.clear_solver_flags ();
         raise exn
       | None ->
         Defs.restore_solver_flags fail.flags;
         raise fail.exn)
  with
  | Undecided_stop exn ->
    restore item_snap;
    Defs.clear_solver_flags ();
    raise exn
  | Refused_stop exn ->
    restore item_snap;
    Defs.clear_solver_flags ();
    raise exn
  | exn ->
    restore item_snap;
    raise exn

let commit driver (cc : checked_candidate) =
  restore cc.state;
  driver.on_commit cc.finished.items;
  driver.gamma <- cc.finished.bindings @ driver.gamma;
  driver.reusable_cycle_schemes <-
    cc.finished.reusable_schemes @ driver.reusable_cycle_schemes;
  driver.rev_items <- List.rev_append cc.finished.items driver.rev_items;
  List.iter (fun (x, sch) -> driver.report cc.finished.items x sch) cc.finished.bindings

let item ?(selected = ignore) driver ~finish ~leaf ~layers problem =
  let cc = solve driver ~finish ~leaf ~layers problem in
  selected cc.finished;
  commit driver cc
