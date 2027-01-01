(* Read-only typing-constraint shape observer for FSCD E1 (#688).
   Runs the ordinary compiler CLI path while writing structured JSON
   observations (constructor declarations, quantifier prefixes, and
   pre-simplify / post-simplify branch summaries) to [-shape_out <file>].
   Leaves ordinary stdout, stderr, .gadti generation, and exit status
   unchanged. *)

open Defs
open Terms

let json_bool b = if b then "true" else "false"
let json_int n = string_of_int n
let json_null = "null"
let json_opt f = function None -> json_null | Some x -> f x

let json_loc (lc : loc) =
  Holes.json_object [
    "start", Holes.json_pos lc.beg_pos;
    "end", Holes.json_pos lc.end_pos;
  ]

(* Canonical per-scope variable table preserving VNam vs VId and sort. *)
type var_table = {
  tbl : (var_name, int) Hashtbl.t;
  mutable rev_vars : (int * var_name) list;
  mutable next_id : int;
}

let make_var_table () =
  { tbl = Hashtbl.create 32; rev_vars = []; next_id = 0 }

let intern_var vt v =
  match Hashtbl.find_opt vt.tbl v with
  | Some id -> id
  | None ->
    let id = vt.next_id in
    vt.next_id <- id + 1;
    Hashtbl.replace vt.tbl v id;
    vt.rev_vars <- (id, v) :: vt.rev_vars;
    id

let json_var_entry (id, v) =
  let kind, raw = match v with
    | VNam (_, s) -> "VNam", Holes.json_string s
    | VId (_, n) -> "VId", json_int n in
  Holes.json_object [
    "id", json_int id;
    "kind", Holes.json_string kind;
    "raw", raw;
    "sort", Holes.json_string (sort_str (var_sort v));
    "label", Holes.json_string (var_str v);
  ]

let json_var_table vt =
  Holes.json_list (List.map json_var_entry (List.rev vt.rev_vars))

let json_var_set vt vs =
  Holes.json_list (List.map (fun v -> json_int (intern_var vt v)) (VarSet.elements vs))

let rec json_typ vt = function
  | TVar v ->
    Holes.json_object [
      "k", Holes.json_string "var";
      "v", json_int (intern_var vt v);
    ]
  | TCons (Record _, _) -> assert false
  | TCons (CNam name, args) ->
    Holes.json_object [
      "k", Holes.json_string "cons";
      "name", Holes.json_string name;
      "args", Holes.json_list (List.map (json_typ vt) args);
    ]
  | TCons (Extype id, args) ->
    Holes.json_object [
      "k", Holes.json_string "extype";
      "id", json_int id;
      "args", Holes.json_list (List.map (json_typ vt) args);
    ]
  | Fun (a, b) ->
    Holes.json_object [
      "k", Holes.json_string "fun";
      "dom", json_typ vt a;
      "cod", json_typ vt b;
    ]
  | Alien a ->
    let sort, fvs, text = match a with
      | Num_term t -> "num", NumDefs.fvs_term t, pr_to_str NumDefs.pr_term t
      | Order_term t -> "order", OrderDefs.fvs_term t, pr_to_str OrderDefs.pr_term t
      | Lattice_term t -> "lattice", LatticeDefs.fvs_term t, pr_to_str LatticeDefs.pr_term t in
    Holes.json_object [
      "k", Holes.json_string "alien";
      "sort", Holes.json_string sort;
      "vars", json_var_set vt fvs;
      "text", Holes.json_string text;
    ]

let json_atom vt = function
  | Eqty (t1, t2, _) ->
    Holes.json_object [
      "k", Holes.json_string "eqty";
      "lhs_sort", Holes.json_string (sort_str (typ_sort t1));
      "rhs_sort", Holes.json_string (sort_str (typ_sort t2));
      "lhs", json_typ vt t1;
      "rhs", json_typ vt t2;
    ]
  | CFalse _ ->
    Holes.json_object [
      "k", Holes.json_string "cfalse";
    ]
  | PredVarU (id, t, _) ->
    Holes.json_object [
      "k", Holes.json_string "pred_u";
      "id", json_int id;
      "arg", json_typ vt t;
    ]
  | PredVarB (id, t1, t2, _) ->
    Holes.json_object [
      "k", Holes.json_string "pred_b";
      "id", json_int id;
      "arg", json_typ vt t1;
      "param", json_typ vt t2;
    ]
  | NotEx (t, _) ->
    Holes.json_object [
      "k", Holes.json_string "notex";
      "arg", json_typ vt t;
    ]
  | RetType (t1, t2, _) ->
    Holes.json_object [
      "k", Holes.json_string "rettype";
      "lhs", json_typ vt t1;
      "rhs", json_typ vt t2;
    ]
  | Terms.A a ->
    let sort, fvs, text = match a with
      | Num_atom na -> "num", NumDefs.fvs_atom na, pr_to_str NumDefs.pr_atom na
      | Order_atom oa -> "order", OrderDefs.fvs_atom oa, pr_to_str OrderDefs.pr_atom oa
      | Lattice_atom la -> "lattice", LatticeDefs.fvs_atom la, pr_to_str LatticeDefs.pr_atom la in
    Holes.json_object [
      "k", Holes.json_string "alien_atom";
      "sort", Holes.json_string sort;
      "vars", json_var_set vt fvs;
      "text", Holes.json_string text;
    ]

let json_branch vt idx (prem, concl) =
  Holes.json_object [
    "index", json_int idx;
    "prem", Holes.json_list (List.map (json_atom vt) prem);
    "concl", Holes.json_list (List.map (json_atom vt) concl);
  ]

let branch_summary (brs : Infer.branch list) =
  let total = List.length brs in
  let non_empty_concl = ref 0 in
  let empty_concl = ref 0 in
  let cfalse = ref 0 in
  let stubs = ref 0 in
  List.iter (fun (prem, concl) ->
      if concl = [] then incr empty_concl
      else (
        incr non_empty_concl;
        if List.exists (function CFalse _ -> true | _ -> false) concl then
          incr cfalse
        else match prem, concl with
          | [], [PredVarU _] -> incr stubs
          | _ -> ())) brs;
  Holes.json_object [
    "total", json_int total;
    "non_empty_concl", json_int !non_empty_concl;
    "empty_concl", json_int !empty_concl;
    "cfalse", json_int !cfalse;
    "stubs", json_int !stubs;
  ]

let json_normalized_constraint (nc : InvarGenT.normalized_constraint) =
  Terms.preserving_fresh_ids @@ fun () ->
  let vt = make_var_table () in
  let prefix_json =
    Holes.json_list
      (List.map (fun blk ->
           let quant, vs = match blk with
             | NumQuery.Forall vs -> "forall", vs
             | NumQuery.Exists vs -> "exists", vs in
           Holes.json_object [
             "quant", Holes.json_string quant;
             "vars", json_var_set vt vs;
           ]) nc.nc_prefix) in
  let rigid_params_json = match nc.nc_rigid_params with
    | None -> Holes.json_list []
    | Some vs -> json_var_set vt vs in
  let pre_json =
    json_opt (fun brs ->
        Holes.json_list (List.mapi (json_branch vt) brs))
      nc.nc_pre_simplify in
  let pre_summary_json = json_opt branch_summary nc.nc_pre_simplify in
  let post_summary_json = json_opt branch_summary nc.nc_post_simplify in
  let post_count_json = json_opt (fun brs -> json_int (List.length brs)) nc.nc_post_simplify in
  let new_ex_json =
    Holes.json_list (List.map (fun (id, _) -> json_int id) nc.nc_new_ex_types) in
  let written_pred_json = match nc.nc_written with
    | None -> json_null
    | Some (chi_id, _, _) -> json_int chi_id in
  Holes.json_object [
    "vars", json_var_table vt;
    "prefix", prefix_json;
    "rigid_params", rigid_params_json;
    "has_written_contract", json_bool (nc.nc_written <> None);
    "written_pred_id", written_pred_json;
    "new_ex_types", new_ex_json;
    "allow_dead", json_bool nc.nc_allow_dead;
    "check_only_count", json_int (List.length nc.nc_check_only);
    "normalize_error", json_opt Holes.json_string nc.nc_normalize_error;
    "pre_simplify_branches", pre_json;
    "pre_simplify_summary", pre_summary_json;
    "post_simplify_branch_count", post_count_json;
    "post_simplify_summary", post_summary_json;
  ]

let json_attempt_meta ~attempt_index ~diagnostic_retry (nc : InvarGenT.normalized_constraint) =
  Holes.json_object [
    "attempt_index", json_int attempt_index;
    "diagnostic_retry", json_bool diagnostic_retry;
    "has_written_contract", json_bool (nc.nc_written <> None);
    "allow_dead", json_bool nc.nc_allow_dead;
    "check_only_count", json_int (List.length nc.nc_check_only);
    "normalize_error", json_opt Holes.json_string nc.nc_normalize_error;
    "pre_branch_count", json_opt (fun brs -> json_int (List.length brs)) nc.nc_pre_simplify;
    "post_branch_count", json_opt (fun brs -> json_int (List.length brs)) nc.nc_post_simplify;
  ]

let json_declarations raw_val_constrs (decls : annot_item list) =
  let datatypes = ref [] in
  let constructors = ref [] in
  List.iter (function
      | ITypConstr (_, name, sorts, _, lc) ->
        datatypes := Holes.json_object [
            "name", Holes.json_string (cns_str name);
            "is_extype", json_bool (match name with Extype _ -> true | CNam _ | Record _ -> false);
            "is_prim", json_bool false;
            "sorts", Holes.json_list (List.map (fun s -> Holes.json_string (sort_str s)) sorts);
            "loc", json_loc lc;
          ] :: !datatypes
      | IPrimTyp (_, name, sorts, _, lc) ->
        datatypes := Holes.json_object [
            "name", Holes.json_string (cns_str name);
            "is_extype", json_bool false;
            "is_prim", json_bool true;
            "sorts", Holes.json_list (List.map (fun s -> Holes.json_string (sort_str s)) sorts);
            "loc", json_loc lc;
          ] :: !datatypes
      | IValConstr (_, name, vs, phi, args, c_n, c_args, _, lc) ->
        let vt = make_var_table () in
        let qv_json = Holes.json_list (List.map (fun v -> json_int (intern_var vt v)) vs) in
        let args_json = Holes.json_list (List.map (json_typ vt) args) in
        let res_json = Holes.json_list (List.map (json_typ vt) c_args) in
        let res_fvs_json =
          Holes.json_list (List.map (fun t -> json_var_set vt (fvs_typ t)) c_args) in
        let phi_json = Holes.json_list (List.map (json_atom vt) phi) in
        let has_residual_type_eq =
          List.exists (function
              | Eqty (t1, t2, _) -> typ_sort t1 = Type_sort && typ_sort t2 = Type_sort
              | _ -> false) phi in
        let raw_phi_count = match Hashtbl.find_opt raw_val_constrs name with
          | Some n -> Some n
          | None -> None in
        constructors := Holes.json_object [
            "name", Holes.json_string (cns_str name);
            "is_extype", json_bool (match name with Extype _ -> true | CNam _ | Record _ -> false);
            "datatype", Holes.json_string (cns_str c_n);
            "loc", json_loc lc;
            "vars", json_var_table vt;
            "quantified_vars", qv_json;
            "arg_types", args_json;
            "result_indices", res_json;
            "result_index_fvs", res_fvs_json;
            "residual_phi", phi_json;
            "has_residual_type_eq", json_bool has_residual_type_eq;
            "raw_val_constr_phi_count", json_opt json_int raw_phi_count;
          ] :: !constructors
      | _ -> ()) decls;
  Holes.json_object [
    "datatypes", Holes.json_list (List.rev !datatypes);
    "constructors", Holes.json_list (List.rev !constructors);
  ]

let item_kind_str = function
  | Infer.Item_letrec -> "letrec"
  | Infer.Item_let_var -> "let_var"
  | Infer.Item_let_pat -> "let_pat"

type item_record = {
  ordinal : int;
  name : string;
  kind : string;
  loc : loc;
  has_written : bool;
  has_rigid_written : bool;
  mutable status : string;
  mutable error : string option;
  mutable ordinary_attempts : int;
  mutable diagnostic_attempts : int;
  mutable first_attempt_json : string option;
  mutable attempts_meta_rev : string list;
}

let json_item_record (r : item_record) =
  let direct_proposer = r.status = "committed" && r.ordinary_attempts = 0 in
  Holes.json_object [
    "ordinal", json_int r.ordinal;
    "name", Holes.json_string r.name;
    "kind", Holes.json_string r.kind;
    "loc", json_loc r.loc;
    "has_written", json_bool r.has_written;
    "has_rigid_written", json_bool r.has_rigid_written;
    "status", Holes.json_string r.status;
    "error", json_opt Holes.json_string r.error;
    "direct_proposer", json_bool direct_proposer;
    "ordinary_attempt_count", json_int r.ordinary_attempts;
    "diagnostic_attempt_count", json_int r.diagnostic_attempts;
    "first_attempt", Option.value r.first_attempt_json ~default:json_null;
    "attempts_meta", Holes.json_list (List.rev r.attempts_meta_rev);
  ]

let () =
  let shape_out = ref "" in
  let target_file = ref "" in
  let declarations_opt : annot_item list option ref = ref None in
  let items_by_ord : (int, item_record) Hashtbl.t = Hashtbl.create 32 in
  let item_order : int list ref = ref [] in
  let active_frame : (int * bool) option ref = ref None in
  let orphan_attempts_rev : string list ref = ref [] in
  let outcome_status = ref "interrupted" in
  let outcome_exit = ref (-1) in
  let outcome_error : string option ref = ref None in
  let wrote_report = ref false in

  let get_or_add_item ~ordinal ~name ~kind ~loc ~has_written ~has_rigid_written =
    match Hashtbl.find_opt items_by_ord ordinal with
    | Some r -> r
    | None ->
      let r = {
        ordinal;
        name;
        kind;
        loc;
        has_written;
        has_rigid_written;
        status = "in_progress";
        error = None;
        ordinary_attempts = 0;
        diagnostic_attempts = 0;
        first_attempt_json = None;
        attempts_meta_rev = [];
      } in
      Hashtbl.replace items_by_ord ordinal r;
      item_order := ordinal :: !item_order;
      r in

  let on_item_event = function
    | Infer.Item_declarations decls ->
      declarations_opt := Some decls
    | Infer.Item_enter { ordinal; name; kind; loc; has_written; has_rigid_written; diagnostic_retry } ->
      ignore (get_or_add_item ~ordinal ~name ~kind:(item_kind_str kind) ~loc
                ~has_written ~has_rigid_written);
      active_frame := Some (ordinal, diagnostic_retry)
    | Infer.Item_done { ordinal; diagnostic_retry; committed; error; _ } ->
      (match Hashtbl.find_opt items_by_ord ordinal with
       | Some r when not diagnostic_retry ->
         r.status <- (if committed then "committed" else "failed");
         r.error <- error
       | _ -> ());
      active_frame := None in

  let on_normalized (nc : InvarGenT.normalized_constraint) =
    match !active_frame with
    | Some (ordinal, diagnostic_retry) ->
      (match Hashtbl.find_opt items_by_ord ordinal with
       | Some r ->
         let idx = r.ordinary_attempts + r.diagnostic_attempts in
         if diagnostic_retry then
           r.diagnostic_attempts <- r.diagnostic_attempts + 1
         else (
           if r.ordinary_attempts = 0 then
             r.first_attempt_json <- Some (json_normalized_constraint nc);
           r.ordinary_attempts <- r.ordinary_attempts + 1);
         r.attempts_meta_rev <-
           json_attempt_meta ~attempt_index:idx ~diagnostic_retry nc :: r.attempts_meta_rev
       | None ->
         orphan_attempts_rev := json_normalized_constraint nc :: !orphan_attempts_rev)
    | None ->
      orphan_attempts_rev := json_normalized_constraint nc :: !orphan_attempts_rev in

  let fallback_static_metadata () =
    (* Runs only in at_exit after compilation finished or failed. Collects
       raw ValConstr guard counts, unreached/skipped source definitions, and
       declarations for fixtures rejected before Infer.run_with (e.g. #261). *)
    let raw_val_constrs = Hashtbl.create 32 in
    let source_defs = ref [] in
    if !target_file <> "" && Sys.file_exists !target_file then (
      try
        Terms.preserving_fresh_ids @@ fun () ->
        let source = In_channel.with_open_bin !target_file In_channel.input_all in
        let parsed = InvarGenT.parse (Lexing.from_string source) in
        let normalized = Infer.normalize_program parsed in
        List.iteri (fun ord (_, item) ->
            match item with
            | ValConstr (_, name, _, phi, _, _, _, _) ->
              Hashtbl.replace raw_val_constrs name (List.length phi)
            | LetRecVal (_, x, _, defsig, _, loc) ->
              let has_w = defsig <> None in
              let has_rw = match defsig with Some { flexible = false; _ } -> true | _ -> false in
              source_defs := (ord, x, "letrec", loc, has_w, has_rw) :: !source_defs
            | LetVal (_, PVar (x, _), _, defsig, loc) ->
              let has_w = defsig <> None in
              let has_rw = match defsig with Some { flexible = false; _ } -> true | _ -> false in
              source_defs := (ord, x, "let_var", loc, has_w, has_rw) :: !source_defs
            | LetVal (_, p, _, defsig, loc) ->
              let name = match pat_vars [] p with
                | x :: _ -> x
                | [] -> "let" in
              let has_w = defsig <> None in
              let has_rw = match defsig with Some { flexible = false; _ } -> true | _ -> false in
              source_defs := (ord, name, "let_pat", loc, has_w, has_rw) :: !source_defs
            | _ -> ()) normalized;
        if !declarations_opt = None then
          declarations_opt := Some (Infer.program_declarations normalized)
      with _ -> ());
    raw_val_constrs, List.rev !source_defs in

  let write_report () =
    if not !wrote_report && !shape_out <> "" then (
      wrote_report := true;
      let raw_val_constrs, source_defs = fallback_static_metadata () in
      List.iter (fun (ordinal, name, kind, loc, has_written, has_rigid_written) ->
          if not (Hashtbl.mem items_by_ord ordinal) then (
            let r = get_or_add_item ~ordinal ~name ~kind ~loc ~has_written ~has_rigid_written in
            r.status <- "skipped")) source_defs;
      let ordered_items =
        List.sort compare (List.sort_uniq compare !item_order)
        |> List.filter_map (Hashtbl.find_opt items_by_ord) in
      let decls_json = match !declarations_opt with
        | Some decls -> json_declarations raw_val_constrs decls
        | None -> json_null in
      let doc = Holes.json_object [
          "schema_version", json_int 1;
          "file", Holes.json_string !target_file;
          "compiler_outcome", Holes.json_object [
              "status", Holes.json_string !outcome_status;
              "exit_code", json_int !outcome_exit;
              "error", json_opt Holes.json_string !outcome_error;
              "checker_obligations", json_int Checker.stats.obligations;
              "checker_queries", json_int Checker.stats.queries;
            ];
          "declarations", decls_json;
          "items", Holes.json_list (List.map json_item_record ordered_items);
          "orphan_attempt_count", json_int (List.length !orphan_attempts_rev);
        ] in
      if !shape_out = "-" then (
        output_string stdout doc;
        output_char stdout '\n';
        flush stdout)
      else (
        let tmp = !shape_out ^ ".tmp" in
        Out_channel.with_open_bin tmp (fun oc ->
            output_string oc doc;
            output_char oc '\n');
        Sys.rename tmp !shape_out)) in

  at_exit write_report;
  List.iter (fun s ->
      Sys.set_signal s (Sys.Signal_handle (fun _ ->
          if !outcome_status = "interrupted" then (
            outcome_status := "signal_terminated";
            outcome_exit := 128 + s);
          write_report ();
          Sys.set_signal s Sys.Signal_default;
          Unix.kill (Unix.getpid ()) s)))
    [Sys.sigint; Sys.sigterm];

  let cli, cli_run = InvarGenT.cli_options ~on_item_event ~on_normalized () in
  let extra_cli = [
    ("-shape_out", Arg.Set_string shape_out,
     "<file> Write JSON constraint-shape observations to this file (or `-` for stdout)"),
    None;
  ] in
  let record_exception exn =
    let msg = pr_to_str pr_exception exn in
    outcome_error := Some msg;
    match exn with
    | InvarGenT.Incomplete_program _ ->
      outcome_status := "incomplete_program"; outcome_exit := 1
    | InvarGenT.Incomplete_program_failed _ ->
      outcome_status := "incomplete_program_failed"; outcome_exit := 2
    | Checker.Rejected { refuted; msg; _ } ->
      outcome_error := Some msg;
      outcome_status := (if refuted then "checker_refuted" else "checker_undecided");
      outcome_exit := 2
    | Report_toplevel ("Syntax error", _) ->
      outcome_status := "parse_error"; outcome_exit := 2
    | Sys_error msg ->
      outcome_error := Some msg;
      outcome_status := "sys_error"; outcome_exit := 2
    | Internal_inference_error _ | Changed_program _ ->
      outcome_status := "internal_error"; outcome_exit := 2
    | Report_toplevel _ | NumDefs.Projection_limit _ | Contradiction _ | NoAnswer _ ->
      outcome_status := "infer_failed"; outcome_exit := 2
    | _ ->
      outcome_status := "error"; outcome_exit := 2 in
  let wrapped_run fname =
    target_file := fname;
    try
      let res = cli_run.InvarGenT.run fname in
      (match res with
       | Some s when s <> 0 ->
         outcome_status := "ocamlc_failed";
         outcome_exit := (if s > 0 && s < 256 then s else 2)
       | _ ->
         outcome_status := "accepted";
         outcome_exit := 0);
      res
    with exn ->
      record_exception exn;
      raise exn in
  InvarGenT.run_cli (extra_cli @ cli, {cli_run with run = wrapped_run})
