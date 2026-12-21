(** CLI, file processing, and inference driver for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)
let version = "1.2"

(** Annotate [let-in] nodes in fallback mode of .ml generation. *)
let let_in_fallback = ref false

open Defs
open Terms
open Aux

type normalized_constraint = {
  nc_q_ops : Defs.quant_ops;
  nc_prefix : NumQuery.quant_block list;
  nc_written : (int * Terms.typ * Terms.formula) option;
  nc_rigid_params : Defs.VarSet.t option;
  nc_new_ex_types : (int * Defs.loc) list;
  nc_exty_res_of_chi : (int, int) Hashtbl.t option;
  nc_pre_simplify : Infer.branch list option;
  nc_post_simplify : Infer.branch list option;
  nc_normalize_error : string option;
  nc_allow_dead : bool;
  nc_check_only : Defs.loc list;
}

let solve_checked_with ?settings ?on_unreachable_arm ?on_normalized
    check_only ?written ?rigid_params ~uses_pos_assertions ~new_ex_types ~preserve cn =
  let q_ops, prefix, cn = Infer.prenexize_with_prefix cn in
  (*[* Format.printf "solver: cn=@\n%a@\n%!" Infer.pr_cnstrnt cn; *]*)
  let rigid_inhabs = ref [] in
  let allow_dead =
    Option.map (fun s -> not s.Invargent_search.Settings.nodeadcode) settings in
  let allow_dead_eff = Option.value allow_dead ~default:(not !Defs.nodeadcode) in
  let exty_res_of_chi, pre_brs, arms =
    try Infer.normalize_with_arms ?allow_dead ~rigid_inhabs q_ops cn
    with exn ->
      Option.iter (fun obs ->
          obs {
            nc_q_ops = q_ops;
            nc_prefix = prefix;
            nc_written = written;
            nc_rigid_params = rigid_params;
            nc_new_ex_types = new_ex_types;
            nc_exty_res_of_chi = None;
            nc_pre_simplify = None;
            nc_post_simplify = None;
            nc_normalize_error = Some (Printexc.to_string exn);
            nc_allow_dead = allow_dead_eff;
            nc_check_only = check_only;
          }) on_normalized;
      raise exn in
  (*[* Format.printf "solver: normalized=@\n%a@\n%!" Infer.pr_brs pre_brs; *]*)
  let brs = Infer.simplify preserve q_ops pre_brs in
  Option.iter (fun obs ->
      obs {
        nc_q_ops = q_ops;
        nc_prefix = prefix;
        nc_written = written;
        nc_rigid_params = rigid_params;
        nc_new_ex_types = new_ex_types;
        nc_exty_res_of_chi = Some exty_res_of_chi;
        nc_pre_simplify = Some pre_brs;
        nc_post_simplify = Some brs;
        nc_normalize_error = None;
        nc_allow_dead = allow_dead_eff;
        nc_check_only = check_only;
      }) on_normalized;
  SearchReplays.solve ?settings ~check_only ~arms ?on_unreachable_arm ?written
    ?rigid_params ~rigid_inhabs:!rigid_inhabs ~uses_pos_assertions
    q_ops new_ex_types exty_res_of_chi brs

let solve_checked check_only =
  solve_checked_with check_only

let default_check_excluded check_only = solve_checked check_only

let solver = default_check_excluded []

let infer ?check_excluded ?solver
    ?(enabled = Strategy.default_enabled) ?(check = !Checker.enabled)
    ?accept ?on_commit ?on_holes ?on_hole_commit ?on_item_event ?on_normalized
    ?(on_written_schemes = Contract.refuse)
    ?(extra_layers = []) prog =
  let check_excluded = match check_excluded, on_normalized with
    | Some f, _ -> f
    | None, None -> default_check_excluded
    | None, Some obs -> fun check_only -> solve_checked_with ~on_normalized:obs check_only in
  let solver = match solver with
    | Some s -> s
    | None -> check_excluded [] in
  let extra_layers =
    if !Cycles.enabled then Cycles.layers () @ extra_layers else extra_layers in
  Infer.infer_prog ~check_excluded ~enabled ~check ?accept ?on_commit ?on_holes ?on_hole_commit
    ?on_item_event
    ~guard_solver:SearchReplays.guard_solver
    ~on_written_schemes ~extra_layers solver prog

let parse lexbuf =
  try Parser.program Lexer.token lexbuf
  with Parsing.Parse_error ->
    raise (Report_toplevel
             ("Syntax error",
              Some (make_loc (Lexing.lexeme_start_p lexbuf)
                      (Lexing.lexeme_end_p lexbuf))))

let parse_signature lexbuf =
  try Parser.signature Lexer.token lexbuf
  with Parsing.Parse_error ->
    raise (Report_toplevel
             ("Syntax error",
              Some (make_loc (Lexing.lexeme_start_p lexbuf)
                      (Lexing.lexeme_end_p lexbuf))))

let print_checker_time () =
  if !Infer.time_toplevel then
    Format.printf "Checker: %d obligations, %d solver queries (%d quantified), %.3fs@\n%!"
      Checker.stats.obligations Checker.stats.queries Checker.stats.quantified
      Checker.stats.time

let check_annotated annot =
  if !Checker.enabled then (
    Checker.check_program annot;
    print_checker_time ())

exception Incomplete_program of int

exception Incomplete_program_failed of int

type interface_mode =
  | Infer_default
  | Verify
  | Update

let report_holes ~json ~source ?on_commit ?(on_written_schemes = Contract.refuse)
    fname parsed =
  (* Normalization preserves the item's location, even when names repeat. *)
  let holed = List.filter_map (fun item ->
      let name = match item with
        | LetRecVal (_, x, _, _, _, _) | LetVal (_, PVar (x, _), _, _, _) -> x
        | _ -> "let" in
      match List.sort_uniq compare (struct_item_holes item) with
      | [] -> None
      | locs -> Some (snd (struct_item_name_loc item), name, locs)) parsed in
  let committed = Hashtbl.create 16 in
  let reports = ref [] in
  (* Progress lines would break the JSON document on standard output. *)
  let inform = !Infer.inform_toplevel and time = !Infer.time_toplevel in
  if json then (Infer.inform_toplevel := false; Infer.time_toplevel := false);
  let collected_verdicts = ref [] in
  let deferred_written vs = collected_verdicts := !collected_verdicts @ vs in
  (* A refusal from [on_commit] waits, like the written-scheme verdicts,
     until every hole has been visited. *)
  let commit_failure = ref None in
  let deferred_commit = Option.map (fun f items ->
      if !commit_failure = None then
        try f items
        with (Report_toplevel _ | Contradiction _ | NoAnswer _) as exn ->
          commit_failure := Some exn) on_commit in
  let infer_failure =
    Fun.protect ~finally:(fun () ->
        Infer.inform_toplevel := inform; Infer.time_toplevel := time) (fun () ->
        try
          ignore (infer ~check:false ?on_commit:deferred_commit
                    ~on_holes:(fun rs -> reports := rs @ !reports)
                    ~on_hole_commit:(fun loc -> Hashtbl.replace committed loc ())
                    ~on_written_schemes:deferred_written
                    (Infer.normalize_program parsed));
          None
        with (Report_toplevel _ | Contradiction _ | NoAnswer _
             | Internal_inference_error _) as exn -> Some exn) in
  (* Deliver accumulated rigid-scheme verdicts even when a later definition
     failed inference so earlier contract diagnostics are not lost. *)
  let contract_failure =
    if !collected_verdicts = [] then !commit_failure
    else
      (try on_written_schemes !collected_verdicts; !commit_failure
       with (Report_toplevel _ | Contradiction _ | NoAnswer _
            | Internal_inference_error _) as exn -> Some exn) in
  (* A hole of a committed definition that has no report is one typing
     skipped. A hole of a definition inference did not finish is unsolved. *)
  let reached = List.map (fun r -> r.Holes.loc) !reports in
  let missing = List.concat_map (fun (item_loc, item, locs) ->
      let status = if Hashtbl.mem committed item_loc then Holes.Unreached else Holes.Unsolved in
      List.filter_map (fun loc ->
          if List.mem loc reached then None
          else Some {Holes.loc; item; item_scheme = None; status;
                     goal = None; any_type = false; given = []; requires = [];
                     bindings = []; split = None; guard = None}) locs) holed in
  let reports = !reports @ missing in
  let locs = List.concat_map (fun (_, _, locs) -> locs) holed in
  let count = List.length (List.sort_uniq compare locs) in
  let note = Printf.sprintf
      "InvarGenT: %d typed hole%s; the program is incomplete, so it was not \
       checked and no file was written." count (if count = 1 then "" else "s") in
  if json then (
    print_string (Holes.to_json ~source ~file:fname reports);
    print_newline ();
    prerr_endline note)
  else (
    Format.printf "%a%s@\n%!" (Holes.pr_text ~source) reports note);
  match contract_failure, infer_failure with
  | None, None -> raise (Incomplete_program count)
  | _, _ when json ->
    (* The errors go to standard error, after the reports. *)
    Option.iter (fun exn -> Format.eprintf "%a@\n%!" pr_exception exn) contract_failure;
    Option.iter (fun exn -> Format.eprintf "%a@\n%!" pr_exception exn) infer_failure;
    raise (Incomplete_program_failed count)
  | Some exn, None | None, Some exn -> raise exn
  | Some c_exn, Some i_exn ->
    Format.printf "%a@\n%!" pr_exception c_exn;
    raise i_exn

let read_text_file ~what path =
  let file = try open_in_bin path
    with Sys_error msg ->
      let full = match what with
        | None -> msg
        | Some label -> label ^ " " ^ path ^ ": " ^ msg in
      raise (Report_toplevel (full, None)) in
  let text =
    try In_channel.input_all file
    with exn -> close_in_noerr file; raise exn in
  close_in file;
  text

type binding_site =
  | Named_site of int * string * bool * Defs.loc
  | Pat_site of int * string * Defs.loc

type prepared_interface = {
  annotated : Terms.struct_item list;
  active_imported : ((string * Defs.loc), Interface.val_entry) Hashtbl.t;
  published_checks : (Defs.loc, (string * Interface.val_entry) list) Hashtbl.t;
}

let drop_n n xs =
  let rec go n xs =
    if n <= 0 then xs
    else match xs with [] -> [] | _ :: rest -> go (n - 1) rest in
  go n xs

let prepare_with_interface ~mode ~fname ~sig_fname ~disabled parsed iface =
  let sites_by_name = Hashtbl.create 32 in
  let add_site name site =
    let prev = Option.value (Hashtbl.find_opt sites_by_name name) ~default:[] in
    Hashtbl.replace sites_by_name name (site :: prev) in
  List.iteri (fun idx item ->
      match item with
      | LetRecVal (_, x, _, w_opt, _, loc) ->
        add_site x (Named_site (idx, x, w_opt <> None, loc))
      | LetVal (_, PVar (x, _), _, w_opt, loc) ->
        add_site x (Named_site (idx, x, w_opt <> None, loc))
      | LetVal (_, p, _, _, loc) ->
        List.iter (fun x -> add_site x (Pat_site (idx, x, loc)))
          (List.rev (pat_vars [] p))
      | OrderDecl _ | LatticeDecl _ | TypConstr _ | PrimTyp _
      | ValConstr _ | PrimVal _ -> ()) parsed;
  let entries_by_name = Hashtbl.create 32 in
  let name_order = ref [] in
  List.iter (fun (entry : Interface.val_entry) ->
      if entry.ve_kind = Sig_val then (
        if not (Hashtbl.mem entries_by_name entry.ve_name) then
          name_order := entry.ve_name :: !name_order;
        let prev = Option.value (Hashtbl.find_opt entries_by_name entry.ve_name) ~default:[] in
        Hashtbl.replace entries_by_name entry.ve_name (entry :: prev)))
    iface.Interface.values;
  let named_matches : (int, Interface.val_entry) Hashtbl.t = Hashtbl.create 32 in
  let pat_matches : (int, (string * Interface.val_entry) list) Hashtbl.t = Hashtbl.create 16 in
  List.iter (fun name ->
      let entries = List.rev (Hashtbl.find entries_by_name name) in
      let sites = List.rev (Option.value (Hashtbl.find_opt sites_by_name name) ~default:[]) in
      let k = List.length entries and n = List.length sites in
      let paired =
        if k > n then
          match mode with
          | Verify ->
            let first = List.hd entries in
            let msg =
              if n = 0 then
                Printf.sprintf "Interface %s declares val %s, which is not defined in %s"
                  sig_fname name fname
              else
                Printf.sprintf
                  "Interface %s declares %d val entries for %s, but %s defines it %d time%s"
                  sig_fname k name fname n (if n = 1 then "" else "s") in
            raise (Report_toplevel (msg, Some first.Interface.ve_loc))
          | Update | Infer_default ->
            List.combine (drop_n (k - n) entries) sites
        else
          List.combine entries (drop_n (n - k) sites) in
      List.iter (fun (entry, site) ->
          match site with
          | Named_site (idx, _, _, _) ->
            Hashtbl.replace named_matches idx entry
          | Pat_site (idx, x, _) ->
            let prev = Option.value (Hashtbl.find_opt pat_matches idx) ~default:[] in
            Hashtbl.replace pat_matches idx (prev @ [x, entry])) paired)
    (List.rev !name_order);
  let cur_lattice = ref LatticeDefs.empty_poset in
  let active_imported = Hashtbl.create 32 in
  let published_checks = Hashtbl.create 16 in
  let add_published_check loc pair =
    let prev = Option.value (Hashtbl.find_opt published_checks loc) ~default:[] in
    Hashtbl.replace published_checks loc (prev @ [pair]) in
  (* Every scheme is checked against the whole program's declarations:
     a built-in such as [Array] passes the site check before its own
     declaration, so only the whole program fixes its arity and sorts.
     Verify mode also checks the declarations before the definition, for a
     sharper refusal; whether update mode's regenerated file reads back is
     checked on the printed text instead. *)
  let validate_against items entry =
    let lookup = index_sorts (List.filter_map (function
        | TypConstr (_, name, sorts, _) | PrimTyp (_, name, sorts, _, _) ->
          Some (name, sorts)
        | _ -> None) items) in
    let order = order_of_struct_items items in
    Interface.validate_scheme_in_program ~lookup ~order ~lattice:!cur_lattice entry in
  let validate_or_fail idx x (entry : Interface.val_entry) =
    let at_site () = match mode with
      | Verify -> validate_against (List.filteri (fun i _ -> i < idx) parsed) entry
      | Update | Infer_default -> Ok () in
    match Result.bind (at_site ()) (fun () -> validate_against parsed entry) with
    | Ok () -> true
    | Error msg ->
      match mode with
      | Verify ->
        raise (Report_toplevel
                 (Printf.sprintf "Interface %s is incompatible with %s for %s: %s"
                    sig_fname fname x msg,
                  Some entry.ve_loc))
      | Update | Infer_default -> false in
  let annotated =
    List.concat (List.mapi (fun idx item ->
        match item with
        | LatticeDecl (_, chains, lc) ->
          (match LatticeDefs.extend_poset !cur_lattice chains with
           | Ok p -> cur_lattice := p
           | Error msg -> raise (Report_toplevel (msg, Some lc)));
          [item]
        | LetRecVal (doc, x, e, None, tests, loc) ->
          (match Hashtbl.find_opt named_matches idx with
           | Some entry when not (List.mem (x, loc) disabled) ->
             if validate_or_fail idx x entry then (
               let ex_items = Interface.activate_entry entry in
               Hashtbl.replace active_imported (x, loc) entry;
               ex_items @ [LetRecVal (doc, x, e,
                                      Some { scheme = entry.ve_scheme; flexible = false },
                                      tests, loc)])
             else [item]
           | _ -> [item])
        | LetVal (doc, (PVar (x, _) as p), e, None, loc) ->
          (match Hashtbl.find_opt named_matches idx with
           | Some entry when not (List.mem (x, loc) disabled) ->
             if validate_or_fail idx x entry then (
               let ex_items = Interface.activate_entry entry in
               Hashtbl.replace active_imported (x, loc) entry;
               ex_items @ [LetVal (doc, p, e,
                                   Some { scheme = entry.ve_scheme; flexible = false },
                                   loc)])
             else [item]
           | _ -> [item])
        | LetRecVal (_, x, _, Some _, _, loc)
        | LetVal (_, PVar (x, _), _, Some _, loc) ->
          (if mode = Verify then
             match Hashtbl.find_opt named_matches idx with
             | Some entry ->
               if validate_or_fail idx x entry then
                 add_published_check loc (x, entry)
             | None -> ());
          [item]
        | LetVal (_, _, _, _, loc) ->
          (if mode = Verify then
             match Hashtbl.find_opt pat_matches idx with
             | Some pairs ->
               List.iter (fun (x, entry) ->
                   if validate_or_fail idx x entry then
                     add_published_check loc (x, entry)) pairs
             | None -> ());
          [item]
        | OrderDecl _ | TypConstr _ | PrimTyp _ | ValConstr _ | PrimVal _ ->
          [item]) parsed) in
  { annotated; active_imported; published_checks }

let check_published_commit ~sig_fname ~published_checks ~on_verdicts items =
  (* An unannotated definition takes the interface scheme as its rigid
     contract, which inference refuses when uninhabited; a published scheme
     entails any vacuous precondition, so check the same refusal here. *)
  let check_inhabited (entry : Interface.val_entry) =
    let _, phi, _ = entry.ve_scheme in
    ignore (Infer.check_rigid_inhabited entry.ve_loc phi) in
  let check_binding ~loc ~choices name (entry : Interface.val_entry) published =
    check_inhabited entry;
    let views = Option.value (List.assoc_opt name choices.views) ~default:[] in
    let written_packages = Interface.packages_of_entry entry in
    let outcome =
      Contract.check_interface_scheme ~views ~written_packages
        ~written:entry.ve_scheme ~published () in
    if outcome <> Contract.Satisfied then
      on_verdicts ~extra_packages:written_packages
        [Contract.{ name; loc; local = false; written = entry.ve_scheme;
                    published; flexible = false; outcome }] in
  let pairs_at loc = Option.value (Hashtbl.find_opt published_checks loc) ~default:[] in
  List.iter (function
      | ILetRecVal (_, x, _, sch, _, choices, _, loc) ->
        List.iter (fun (name, entry) ->
            if name = x then check_binding ~loc ~choices x entry sch) (pairs_at loc)
      | ILetVal (_, _, _, _, typ_schs, choices, _, loc) ->
        List.iter (fun (name, (entry : Interface.val_entry)) ->
            match List.assoc_opt name typ_schs with
            | None ->
              raise (Report_toplevel
                       (Printf.sprintf "Interface %s declares val %s, which produced no binding"
                          sig_fname name, Some entry.ve_loc))
            | Some pub_sch -> check_binding ~loc ~choices name entry pub_sch)
          (pairs_at loc)
      | _ -> ()) items

let same_existing_path p1 p2 =
  p1 = p2 ||
  match Unix.stat p1, Unix.stat p2 with
  | s1, s2 -> s1.Unix.st_dev = s2.Unix.st_dev && s1.Unix.st_ino = s2.Unix.st_ino
  | exception Unix.Unix_error _ -> false

let process_file ?(do_sig=false) ?(do_ml=false)
    ?(overwrite_ml=true) ?ml_fname
    ?(verif_ml=true) ?(full_annot=false) ?(holes_json=false)
    ?(interface_mode=Infer_default)
    ?on_item_event ?on_normalized
    ?on_written_schemes ?check fname =
  if interface_mode = Update && !Terms.show_extypes then
    raise (Report_toplevel
             ("Options -update and -show_extypes cannot be used together", None));
  current_file_name := fname;
  let base = Filename.remove_extension fname in
  let sig_fname = base ^ ".gadti" in
  let ml_fname = match ml_fname with None -> base ^ ".ml" | Some f -> f in
  (* Every file the run may write, so that none of them replaces the
     interface it reads. *)
  if interface_mode <> Infer_default then
    List.iter (fun (what, enabled, path) ->
        if enabled && path <> "" && same_existing_path path sig_fname then
          raise (Report_toplevel
                   (Printf.sprintf "Refusing to write %s over the input interface %s"
                      what sig_fname, None)))
      ["OCaml export", do_ml, ml_fname;
       "checker log", true, !Checker.log_file;
       "Horn clauses", true, !Horn.output_file];
  let infer_annot_fun = !Infer.annotating_fun in
  let infer_annot_letin = !Infer.annotating_letin in
  let source = read_text_file ~what:None fname in
  let sig_source = match interface_mode with
    | Infer_default -> None
    | Verify | Update -> Some (read_text_file ~what:(Some "Cannot read interface") sig_fname) in
  let parse_pass disabled =
    current_file_name := fname;
    let parsed = parse (Lexing.from_string source) in
    match sig_source with
    | None -> parsed, None
    | Some s_src ->
      let iface = Interface.parse_string ~file:sig_fname s_src in
      let prep = prepare_with_interface ~mode:interface_mode ~fname ~sig_fname
          ~disabled parsed iface in
      prep.annotated, Some prep in
  let parsed, prep_opt = parse_pass [] in
  let restore_annotations () =
    Infer.annotating_fun := infer_annot_fun;
    Infer.annotating_letin := infer_annot_letin in
  Infer.annotating_fun := infer_annot_fun || full_annot;
  Infer.annotating_letin := infer_annot_letin || full_annot;
  let make_written_handler ~mode prep_opt source_refused =
    let default_source vs =
      match on_written_schemes with
      | Some f -> f vs
      | None -> Contract.refuse vs in
    match mode, prep_opt with
    | Infer_default, _ | _, None -> default_source
    | Verify, Some prep ->
      (fun vs ->
         let failing = List.filter (fun (v : Contract.verdict) ->
             not v.flexible && v.outcome <> Contract.Satisfied) vs in
         let is_imported (v : Contract.verdict) =
           not v.local && Hashtbl.mem prep.active_imported (v.name, v.loc) in
         (match on_written_schemes, failing with
          | Some f, _ -> f vs
          | None, primary :: _ when is_imported primary ->
            Contract.refuse_with ~origin:(Contract.Interface sig_fname) vs
          | None, _ -> Contract.refuse vs);
         (* A caller's callback decides about source contracts only; it
            cannot waive the interface being verified. *)
         match List.filter is_imported failing with
         | [] -> ()
         | imported -> Contract.refuse_with ~origin:(Contract.Interface sig_fname) imported)
    | Update, Some prep ->
      (fun vs ->
         let failing = List.filter (fun (v : Contract.verdict) ->
             not v.flexible && v.outcome <> Contract.Satisfied) vs in
         let non_imported = List.filter (fun (v : Contract.verdict) ->
             v.local || not (Hashtbl.mem prep.active_imported (v.name, v.loc))) failing in
         if non_imported <> [] then (
           source_refused := true;
           default_source non_imported)) in
  let make_commit_handler prep_opt =
    match interface_mode, prep_opt with
    | Verify, Some prep ->
      Some (check_published_commit ~sig_fname ~published_checks:prep.published_checks
              ~on_verdicts:(fun ~extra_packages vs ->
                  Option.iter (fun f -> f vs) on_written_schemes;
                  Contract.refuse_with ~origin:(Contract.Interface sig_fname)
                    ~extra_packages vs))
    | _ -> None in
  if List.exists (fun item -> struct_item_holes item <> []) parsed then (
    restore_annotations ();
    let source_refused = ref false in
    let hole_written = make_written_handler ~mode:interface_mode prep_opt source_refused in
    report_holes ~json:holes_json ~source ?on_commit:(make_commit_handler prep_opt)
      ~on_written_schemes:hole_written fname parsed);
  let check_in_driver = match check with
    | None -> !Checker.enabled
    | Some _ -> false in
  let initial_solver_flags = Defs.save_solver_flags () in
  let initial_deadcode = !Defs.deadcode_flag in
  let is_retryable_exn ~source_refused = function
    | _ when source_refused -> false
    | NoAnswer _ | Contradiction _ | NumDefs.Projection_limit _
    | NumDefs.Guard_search_limit _ -> true
    | Checker.Rejected { refuted = true; _ } -> true
    | Checker.Rejected { refuted = false; _ } -> false
    | Report_toplevel (msg, _) ->
      not (String.starts_with ~prefix:"Checker: " msg)
    | _ -> false in
  let find_failed_by_loc prep = function
    | Report_toplevel (_, Some lc)
    | Contradiction (_, _, _, lc)
    | NoAnswer (_, _, _, lc)
    | Checker.Rejected { loc = lc; _ } ->
      Hashtbl.fold (fun (x, item_loc) (entry : Interface.val_entry) acc ->
          match acc with
          | Some _ -> acc
          | None when item_loc = lc || entry.ve_loc = lc -> Some (x, item_loc)
          | None -> None) prep.active_imported None
    | _ -> None in
  let run_single_pass ~disabled pass_parsed pass_prep_opt =
    let source_refused = ref false in
    let eff_written = make_written_handler ~mode:interface_mode pass_prep_opt source_refused in
    let eff_commit = make_commit_handler pass_prep_opt in
    let current_item = ref None in
    let failed_item = ref None in
    let eff_item_event = match interface_mode, on_item_event with
      | Update, _ ->
        Some (fun ev ->
            (match ev with
             | Infer.Item_enter { name; loc; diagnostic_retry = false; _ } ->
               current_item := Some (name, loc);
               failed_item := None
             | Infer.Item_done { name; diagnostic_retry = false; committed = true; _ } ->
               (match !current_item with
                | Some (n, _) when n = name -> current_item := None; failed_item := None
                | _ -> ())
             | Infer.Item_done { name; diagnostic_retry = false; committed = false; _ } ->
               (match !current_item with
                | Some (n, loc) when n = name -> failed_item := Some (n, loc)
                | _ -> ())
             | _ -> ());
            Option.iter (fun f -> f ev) on_item_event)
      | (Infer_default | Verify), cb -> cb in
    try
      Ok (infer ~check:check_in_driver ?on_commit:eff_commit
            ?on_item_event:eff_item_event ?on_normalized
            ~on_written_schemes:eff_written
            (Infer.normalize_program pass_parsed))
    with exn ->
      match interface_mode, pass_prep_opt with
      | Update, Some prep when is_retryable_exn ~source_refused:!source_refused exn ->
        let target = match !failed_item with
          | Some key when Hashtbl.mem prep.active_imported key -> Some key
          | _ -> find_failed_by_loc prep exn in
        (match target with
         | Some key when not (List.mem key disabled) -> Error key
         | _ -> raise exn)
      | _ -> raise exn in
  let reset_for_replay () =
    Terms.reset_state ();
    Infer.reset_state ();
    Defs.restore_solver_flags initial_solver_flags;
    Defs.deadcode_flag := initial_deadcode;
    Infer.uses_pos_assertions := false in
  let rec run_passes disabled pass_parsed pass_prep_opt =
    match run_single_pass ~disabled pass_parsed pass_prep_opt with
    | Ok res -> res
    | Error failed_key ->
      reset_for_replay ();
      let disabled = failed_key :: disabled in
      let next_parsed, next_prep_opt = parse_pass disabled in
      run_passes disabled next_parsed next_prep_opt in
  (* [Aux.write_file_atomically] adds the final newline. *)
  let sig_body annot = Format.asprintf "%a" pr_signature annot in
  let read_back_failure body =
    match Interface.parse_string ~file:sig_fname (body ^ "\n") with
    | _ -> None
    | exception ((Report_toplevel _ | Contradiction _ | NoAnswer _ | Failure _) as exn) ->
      Some (String.trim (Format.asprintf "%a" pr_exception exn)) in
  let annot, update_body =
    try
      let _, annot = run_passes [] parsed prep_opt in
      match interface_mode with
      | Update when do_sig ->
        let body = sig_body annot in
        (match read_back_failure body with
         | None -> annot, Some body
         | Some reason ->
           (* A kept contract printed before a declaration it needs makes
              the file unreadable; the flagless inference prints in source
              order with no imported scheme. *)
           Format.printf
             "InvarGenT: The regenerated %s does not read back, inferring \
              without it:@\n%s@\n%!" sig_fname reason;
           reset_for_replay ();
           let all_named = List.filter_map (function
               | LetRecVal (_, x, _, _, _, loc) | LetVal (_, PVar (x, _), _, _, loc) ->
                 Some (x, loc)
               | _ -> None) parsed in
           let fb_parsed, fb_prep = parse_pass all_named in
           let _, annot = run_passes all_named fb_parsed fb_prep in
           let body = sig_body annot in
           match read_back_failure body with
           | None -> annot, Some body
           | Some reason ->
             raise (Report_toplevel
                      (Printf.sprintf
                         "Refusing to write %s: even the interface inferred without it \
                          does not read back:\n%s" sig_fname reason, None)))
      | _ -> annot, None
    with exn -> restore_annotations (); raise exn in
  restore_annotations ();
  (match check with
   | Some check_fn -> check_fn annot
   | None -> if !Checker.enabled then print_checker_time ());
  if !Horn.output_file <> "" then Horn.export ~source:fname annot;
  if !Horn.model_file <> "" then Horn.check_model annot;
  if !Horn.answer_check then Horn.check_answer annot;
  let write_file path printer = write_file_atomically path printer annot in
  let write_sig = match interface_mode with
    | Verify -> false
    | Infer_default | Update -> do_sig in
  if write_sig then (
    (match interface_mode with
     | Update ->
       let body = Option.get update_body in
       write_file_atomically ~allow_in_place_regular:false sig_fname
         Format.pp_print_string body
     | Infer_default | Verify ->
       write_file sig_fname pr_signature);
    Format.printf "InvarGenT: Generated file %s@\n%!" sig_fname);
  let generate_ml =
    do_ml && (overwrite_ml || not (Sys.file_exists ml_fname)) in
  let write_ml ~funtys ~lettys = write_file ml_fname (OCaml.pr_ml ~funtys ~lettys) in
  if generate_ml then (
    write_ml ~funtys:full_annot ~lettys:full_annot;
    Format.printf "InvarGenT: Generated file %s@\n%!" ml_fname)
  else if do_ml then
    Format.printf
      "InvarGenT: File %s not generated or verified, use option -overwrite_ml@\n%!"
      ml_fname;
  (* An .ml file this run did not write may be stale: verifying it would
     say nothing about the current program. *)
  if generate_ml && verif_ml then (
    let cmd = "ocamlc -w -25 -c " ^ Filename.quote ml_fname in
    let res = Sys.command cmd in
    Format.printf "InvarGenT: Command \"%s\" exited with code %d@\n%!"
      cmd res;
    let res =
      if res = 0 || full_annot || not infer_annot_fun then res
      else (
        write_ml ~funtys:true ~lettys:!let_in_fallback;
        Format.printf "InvarGenT: Regenerated file %s@\n%!" ml_fname;
        let res = Sys.command cmd in
        Format.printf "InvarGenT: Command \"%s\" exited with code %d@\n%!"
          cmd res;
        res) in
    if res <> 0 then (
      (* Move a failing export aside (or remove it if the rename fails) so a
         rerun without -overwrite_ml regenerates and rechecks it instead of
         treating it as a user's .ml. *)
      let failed_ml_fname = ml_fname ^ ".failed" in
      let move_outcome =
        try Sys.rename ml_fname failed_ml_fname; `Moved
        with Sys_error msg ->
          (try Sys.remove ml_fname; `Removed msg
           with Sys_error _ -> `Left msg) in
      if write_sig then
        Format.printf
          "InvarGenT: Wrote interface %s, but OCaml export %s did not compile."
          sig_fname ml_fname
      else
        Format.printf
          "InvarGenT: OCaml export %s did not compile." ml_fname;
      match move_outcome with
      | `Moved ->
        Format.printf " Moved the failed export to %s.@\n%!" failed_ml_fname
      | `Removed msg ->
        Format.printf
          " Could not move %s to %s (%s). Removed %s so a rerun regenerates it.@\n%!"
          ml_fname failed_ml_fname msg ml_fname
      | `Left msg ->
        Format.printf
          " Could not move %s to %s (%s) and left %s in place. Rerun with -overwrite_ml.@\n%!"
          ml_fname failed_ml_fname msg ml_fname);
    Some res)
  else None

let set_pow_scaling v =
  SearchConfig.complexity_scale := `Pow v

let format_help_float x =
  let ensure_decimal s =
    if String.contains s '.' || String.contains s 'e' || String.contains s 'E'
    then s else s ^ ".0" in
  let rec try_prec = function
    | [] -> ensure_decimal (Printf.sprintf "%.17g" x)
    | prec :: rest ->
      let s = Printf.sprintf "%.*g" prec x in
      if float_of_string_opt s = Some x then ensure_decimal s
      else try_prec rest in
  if Float.is_finite x then try_prec [15; 16; 17]
  else string_of_float x

let set_lin_thres_scaling v =
  SearchConfig.complexity_scale := `LinThres (2.0, v)

let cli_options ?on_item_event ?on_normalized ?check () =
  let do_ml = ref true
  and overwrite_ml = ref false
  and ml_fname = ref ""
  and do_sig = ref true
  and verif_ml = ref true
  and full_annot = ref false
  and holes_json = ref false
  and verify_mode = ref false
  and update_mode = ref false in
  let set_convergence_step i =
    SearchConfig.convergence_step := Some i in
  let with_integer_ref ((_, spec, _) as option) =
    option, (match spec with Arg.Set_int target -> Some target | _ -> None) in
  let nonnegative_int name target error help =
    let set n =
      if n < 0 then raise (Arg.Bad error);
      target := n in
    (name, Arg.Int set, help), Some target in
  let cli = List.map with_integer_ref [
    "-inform", Arg.Set Infer.inform_toplevel,
    " Print type schemes of toplevel definitions as they are inferred";
    "-time", Arg.Set Infer.time_toplevel,
    " Print inference time per toplevel definition and checker time, obligations, \
      solver queries and how many queries have quantified goals";
    "-no_sig", Arg.Clear do_sig,
    " Do not generate the `.gadti` file";
    "-verify", Arg.Set verify_mode,
    " Verify toplevel definitions against the existing `.gadti` file without rewriting it";
    "-update", Arg.Set update_mode,
    " Infer toplevel definitions using the existing `.gadti` file, retrying failing \
      definitions without their interface annotations, and regenerate `.gadti`";
    "-no_ml", Arg.Clear do_ml,
    " Do not generate the `.ml` file";
    "-overwrite_ml", Arg.Set overwrite_ml,
    " Overwrite the `.ml` file if it already exists";
    "-ml_file", Arg.Set_string ml_fname,
    "<file> Generate the exported OCaml file under the provided name";
    "-no_verif", Arg.Clear verif_ml,
    " Do not call `ocamlc -c` on the generated `.ml` file";
    "-holes_json", Arg.Set holes_json,
    " Report the holes (?) of an incomplete program as one JSON document on \
     standard output";
    "-full_annot", Arg.Set full_annot,
    " Annotate the `function` and `let..in` nodes in generated OCaml code";
    "-keep_assert_false", Arg.Clear OCaml.drop_assert_false,
    " Keep `assert false` clauses in exported code and delay negative guards by one search pass, retrying the earlier schedule if an assertion stays reachable. This can change the inferred type";
    "-allow_dead_code", Arg.Clear Defs.nodeadcode,
    " Allow more programs with dead code";
    "-force_no_dead_code", Arg.Set Defs.force_nodeadcode,
    " Forbid programs with dead code (can discard some good programs with \
     `min` or `max` in invariants)";
    "-term_abduction_timeout", Arg.Set_int SearchConfig.term_abd_timeout,
    (Printf.sprintf
       "<steps> Limit on term simple abduction steps (default %d)"
       !SearchConfig.term_abd_timeout);
    "-term_abduction_fail", Arg.Set_int SearchConfig.term_abd_fail,
    (Printf.sprintf
       "<steps> Limit on backtracking steps in term joint abduction (default %d)"
       !SearchConfig.term_abd_fail);
    "-no_alien_prem", Arg.Set SearchConfig.no_alien_prem,
    " Do not include alien (e.g. numerical) premise info in term abduction";
    "-convergence_step", Arg.Int set_convergence_step,
    (Printf.sprintf
       "<iteration> Fix the widening schedule. By default the search can jump to \
        iteration %d when the same answers leave a caller demand open. \
        Skipped rounds count toward the budget. \
        A restart past the threshold gives strengthening a longer window"
       SearchConfig.disj_step.(Array.length SearchConfig.disj_step - 1));
    "-early_postcond_abd", Arg.Set SearchConfig.early_postcond_abd,
    " Include postconditions from recursive calls in abduction from the start";
    "-num_abduction_rotations", Arg.Set_int SearchConfig.num_abd_rotations,
    (Printf.sprintf
       "<N> Numerical abduction: enumerate coefficients from +/- 1/N to +/- N before fitting branch samples (default %d)"
       !SearchConfig.num_abd_rotations);
    "-num_prune_at", Arg.Set_int SearchConfig.num_abd_prune_at,
    (Printf.sprintf
       "<N> Keep less than N elements in abduction sums (default %d)"
       !SearchConfig.num_abd_prune_at);
    "-num_abduction_timeout", Arg.Set_int GuardBudget.abd_timeout_count,
    (Printf.sprintf
       "<steps> Limit on numerical simple abduction steps (default %d)"
       !GuardBudget.abd_timeout_count);
  ] @ [
    nonnegative_int "-num_abduction_candidates" SearchConfig.num_abd_candidates_count
    "Expected a nonnegative candidate limit"
    (Printf.sprintf
       "<count> Limit on candidate work in a first numerical simple abduction search (default %d)"
       !SearchConfig.num_abd_candidates_count);
    nonnegative_int "-guard_abduction_work" GuardBudget.guard_abduction_work
    "Expected a nonnegative work limit"
    (Printf.sprintf
       "<count> Limit on cumulative candidate and projection work in a guarded search (default %d)"
       !GuardBudget.guard_abduction_work);
    nonnegative_int "-num_search_rows" GuardBudget.search_max_rows
    "Expected a nonnegative row limit"
    (Printf.sprintf
       "<rows> Limit on rows per abduction projection, extremum split, disjunction arm projection or cyclic replay implication (default %d)"
       !GuardBudget.search_max_rows);
  ] @ List.map with_integer_ref [
    "-num_abduction_fail", Arg.Set_int SearchConfig.num_abd_fail_timeout_count,
    (Printf.sprintf
       "<steps> Limit on backtracking steps in numerical joint abduction (default %d)"
       !SearchConfig.num_abd_fail_timeout_count);
    "-affine_penalty", Arg.Set_int SearchConfig.affine_penalty,
    (Printf.sprintf
       "<penalty> How much to penalize an abduction candidate inequality for \
        containing a constant term (default %d)"
       !SearchConfig.affine_penalty);
    "-reward_constrn", Arg.Set_int SearchConfig.reward_constrn,
    (Printf.sprintf
       "<reward> How much to reward introducing a constraint on a so-far \
        unconstrained variable, or penalize if negative (default %d)"
       !SearchConfig.reward_constrn);
    "-complexity_penalty", Arg.Set_float SearchConfig.complexity_penalty,
    (let scaling_desc =
       match !SearchConfig.complexity_scale with
       | `LinThres _ -> "the linear (default) or power scaling"
       | `Pow _ -> "the linear or power (default) scaling" in
     Printf.sprintf
       "<coefficient> How much to penalize for complexity; the coefficient of either \
        %s (default %s)"
       scaling_desc (format_help_float !SearchConfig.complexity_penalty));
    "-abd_lin_thres_scaling", Arg.Float set_lin_thres_scaling,
    (let base =
       "<height> Scale the complexity cost of coefficients linearly with a jump of \
        the given height after coefficient 1" in
     match !SearchConfig.complexity_scale with
     | `LinThres (_, h) -> Printf.sprintf "%s (default %s)" base (format_help_float h)
     | `Pow _ -> base);
    "-abd_pow_scaling", Arg.Float set_pow_scaling,
    (let base =
       "<power> Scale the complexity cost of coefficients according to the given power" in
     match !SearchConfig.complexity_scale with
     | `LinThres _ -> base
     | `Pow p -> Printf.sprintf "%s (default %s)" base (format_help_float p));
    "-prefer_bound_to_local", Arg.Set SearchConfig.prefer_bound_to_local,
    " Prefer a bound coming from outer scope, to inequality between \
     two local parameters";
    "-prefer_bound_to_outer", Arg.Set SearchConfig.prefer_bound_to_outer,
    " Prefer a bound coming from outer scope, to inequality between \
     two outer scope parameters";
    "-only_off_by_1", Arg.Set SearchConfig.only_off_by_1,
    " Limit the effect of -prefer_bound_to_local and \
     -prefer_bound_to_outer to inequalities with a constant 1";
    "-same_with_assertions", Arg.Set SearchConfig.same_with_assertions,
    " Do not treat definitions with positive assertions (assert num, \
     assert type) specially";
    "-concl_abd_penalty", Arg.Set_int SearchConfig.concl_abd_penalty,
    (Printf.sprintf
       "<penalty> Penalize abductive guess when the supporting argument comes from \
        the partial answer, instead of from the current premise (default %d)"
       !SearchConfig.concl_abd_penalty);
    "-more_general_num", Arg.Set SearchConfig.num_more_general,
    " Filter out less general numerical abduction candidate atoms";
    "-no_num_abduction", Arg.Set SearchConfig.no_num_abduction,
    " Turn off numerical abduction; will not ensure correctness";
    "-postcond_rotations", Arg.Set_int SearchConfig.disjelim_rotations,
    (Printf.sprintf
       "<N> In postconditions, check coefficients from 1/N to N (default %d)"
       !SearchConfig.disjelim_rotations);
    "-postcond_opti_limit", Arg.Set_int SearchConfig.max_opti_postcond,
    (Printf.sprintf
       "<count> Limit the number of atoms x = min(a, b), x = max(a, b) \
        in (intermediate and final) postconditions (default %d)"
       !SearchConfig.max_opti_postcond);
    "-postcond_subopti_limit", Arg.Set_int SearchConfig.max_subopti_postcond,
    (Printf.sprintf
       "<count> Limit the number of atoms min(a, b) <= x, x <= max(a, b) \
        in (intermediate and final) postconditions (default %d)"
       !SearchConfig.max_subopti_postcond);
    "-iterations_timeout", Arg.Set_int SearchConfig.iterations_timeout,
    (Printf.sprintf
       "<rounds> Initial search budget including retries (default %d). A new low in \
        postcondition atoms during widening restores the budget minus -convergence_step \
        before charging the next round"
       !SearchConfig.iterations_timeout);
    "-stronger_pruning", Arg.Set SearchConfig.strong_int_pruning,
    " Allow weaker answers by pruning integer inequalities whose violations \
     cannot exceed a unit margin.";
    "-richer_answers", Arg.Set SearchConfig.richer_answers,
    " Keep some equations in term abduction answers even if redundant.";
    "-prefer_guess", Arg.Set SearchConfig.prefer_guess,
    " Try to guess equality-between-parameters before considering other \
     possibilities. Implied by -richer_answers.";
    "-more_existential", Arg.Set SearchConfig.more_existential,
    " More general invariant at expense of more existential postcondition.";
    "-show_extypes", Arg.Set Terms.show_extypes,
    " Show datatypes encoding existential types, and their identifiers \
     with uses of existential types.";
    "-passing_ineq_trs", Arg.Set SearchConfig.passing_ineq_trs,
    " Include inequalities in conclusion when solving numerical abduction";
    "-not_annotating_fun", Arg.Clear Infer.annotating_fun,
    " Do not keep information for annotating `function` nodes";
    "-annotating_letin", Arg.Set Infer.annotating_letin,
    " Keep information for annotating `let..in` nodes";
    "-let_in_fallback", Arg.Set let_in_fallback,
    " Annotate `let..in` nodes in fallback mode of .ml generation";
    "-no_check", Arg.Clear Checker.enabled,
    " Do not check the inferred types with an external SMT solver";
    "-check_solver", Arg.Set_string Checker.solver_command,
    (Printf.sprintf
       "<command> The SMT solver command for the checker, reading SMT-LIB 2 from its \
        standard input (default `%s`; also `cvc5 --incremental`)"
       !Checker.solver_command);
    "-check_log", Arg.Set_string Checker.log_file,
    "<file> Write the commands sent to the checker's SMT solver to this file, \
     each answer following its command as a comment line";
    "-check_verbose", Arg.Set Checker.verbose,
    " Print the checker's constraints and obligations";
    "-check_rlimit", Arg.Set_int Checker.rlimit,
    (Printf.sprintf
       "<limit> Base SMT resource limit per query (default %d). Z3 uses 10× for \
        plain queries, default, and qsat, and 100× for qe. With -check_timeout 0 \
        and the same solver version, verdicts are reproducible across machines."
       !Checker.rlimit);
    "-check_timeout", Arg.Set_int Checker.timeout_ms,
    (Printf.sprintf
       "<ms> Time limit per solver query (each tactic of a quantified z3 portfolio) \
        and shared across diagnosis queries, in milliseconds (default %d, \
        0 uses only the solver's resource limit)"
       !Checker.timeout_ms);
    "-horn", Arg.Set_string Horn.output_file,
    "<file> Write the typing constraint as constrained Horn clauses (SMT-LIB 2) to \
     this file: the type shapes of the inferred answer, with its numeric \
     constraints as unknown predicates";
    "-horn_entry", Arg.String Horn.set_entry,
    "<mode> What the predicate of a definition no later definition uses starts \
     from: `inferred` (its inferred precondition, the default), `any` (every \
     input) or `none` (only its tests)";
    "-horn_int", Arg.Set Horn.int_sort,
    " Export, and check solutions of, the integer reading of the Horn \
     clauses: Int indices, integer coefficients (for solvers without \
     reliable rational arithmetic, such as Eldarica)";
    "-horn_check_answer", Arg.Set Horn.answer_check,
    " Check that the inferred answer solves the exported Horn clauses";
    "-horn_model", Arg.Set_string Horn.model_file,
    "<file> Check a solution of the exported Horn clauses, the `define-fun` \
     commands of a solver's model in this file, with the checker";
    "-disable", Arg.String Strategy.disable,
    "<strategies> Switch off these proposal strategies of the search, a comma-separated \
     list of names (see -list_strategies), or the groups `cycles` and `all`";
    "-no_cycles", Arg.Clear Cycles.enabled,
    " Do not run cyclic-value proposal strategies";
    "-list_strategies", Arg.Unit (fun () ->
        List.iter (fun s -> Printf.printf "%-22s %s\n" s.Strategy.name s.Strategy.doc)
          (Strategy.all ());
        exit 0),
    " Print the names of the proposal strategies that -disable takes";
    "-reached", Arg.Unit (fun () -> at_exit (fun () ->
        Printf.eprintf "Strategies reached: %s\n%!"
          (String.concat "," (List.map (fun s -> s.Strategy.name) (Strategy.reached ()))))),
    " On exit, print the proposal strategies this run consulted";
    "-trace", Arg.Unit Trace.to_stderr,
    " Print each search pass and which numeric abduction attempt answered, to stderr";
    "-trace_answers", Arg.Unit Trace.answers_to_stderr,
    " Print each search pass's proposed predicate answers, to stderr";
  ] in
  let run fname =
    if !verify_mode && !update_mode then
      raise (Report_toplevel ("Options -verify and -update cannot be used together", None));
    if !update_mode && not !do_sig then
      raise (Report_toplevel ("Options -update and -no_sig cannot be used together", None));
    if !update_mode && !Terms.show_extypes then
      raise (Report_toplevel ("Options -update and -show_extypes cannot be used together", None));
    let interface_mode =
      if !verify_mode then Verify
      else if !update_mode then Update
      else Infer_default in
    let ml_fname = if !ml_fname = "" then None else Some !ml_fname in
    process_file fname ~do_sig:!do_sig ~do_ml:!do_ml
      ~overwrite_ml:!overwrite_ml ?ml_fname ~verif_ml:!verif_ml
      ~full_annot:!full_annot ~holes_json:!holes_json ~interface_mode
      ?on_item_event ?on_normalized ?check in
  cli, run

let run_cli (cli, run) =
  let fname = ref "" in
  let anon_fun f = fname := f in
  let msg = "InvarGenT version "^version^
              ". Usage: "^Sys.argv.(0)^"[OPTIONS] source.gadt" in
  Arg.parse (Arg.align (List.map fst cli)) anon_fun msg;
  try
    match run !fname with
    | Some status when status <> 0 ->
      Format.printf
        "To skip OCaml export, use -no_ml; to skip compilation, use -no_verif.@\n%!";
      exit (if status > 0 && status < 256 then status else 2)
    | _ -> ()
  with
  | Incomplete_program _ -> exit 1
  | Incomplete_program_failed _ -> exit 2
  | Checker.Rejected {msg; loc; _} ->
    Format.printf "%a@\n%s@\n%!" pr_loc_long loc msg;
    Format.printf "To skip this check, use -no_check.@\n%!";
    exit 2
  | Sys_error msg ->
    Format.printf "%s@\n%!" msg;
    exit 2
  | Internal_inference_error _ as exn ->
    Format.printf "%a@\n%!" pr_exception exn;
    exit 2
  | (Report_toplevel _ | NumDefs.Projection_limit _
    | Contradiction _ | NoAnswer _) as exn ->
    Format.printf "%a@\n%!" pr_exception exn;
    if !Defs.deadcode_flag && !Defs.nodeadcode then Format.printf
        "To allow unreachable branches, try -allow_dead_code.@\n%!";
    if !Defs.term_abd_timeout_flag then Format.printf
        "Perhaps increase the -term_abduction_timeout parameter.@\n%!";
    if !Defs.term_abd_fail_flag then Format.printf
        "Perhaps increase the -term_abduction_fail parameter.@\n%!";
    if !Defs.num_abd_timeout_flag then Format.printf
        "Perhaps increase the -num_abduction_timeout parameter.@\n%!";
    if !Defs.num_abd_candidates_flag then Format.printf
        "Perhaps increase the -num_abduction_candidates parameter.@\n%!";
    (match exn with
     | NoAnswer (Num_sort, msg, _, _)
       when msg = NumLogic.abd_projection_limit_msg
            || msg = NumLogic.case_split_limit_msg
            || msg = NumDefs.guard_projection_limit_msg ->
       Format.printf "Perhaps increase the -num_search_rows parameter.@\n%!"
     | NoAnswer (Num_sort, msg, _, _) when msg = NumDefs.guard_search_limit_msg ->
       Format.printf "Perhaps increase the -guard_abduction_work parameter.@\n%!"
     | _ -> ());
    if !Defs.num_abd_fail_flag then Format.printf
        "Perhaps increase the -num_abduction_fail parameter.@\n%!";
    if !Defs.iter_timeout_flag then Format.printf
        "Perhaps increase the -iterations_timeout parameter or try one \
         of the options: \
         -more_existential, -prefer_guess, -prefer_bound_to_local.@\n%!";
    if !Defs.unfinished_postcond_flag then Format.printf
        "Perhaps some definition is used with requirements on@ its \
         inferred postcondition not warranted by the definition.@\n%!";
    exit 2

let main () = run_cli (cli_options ())
