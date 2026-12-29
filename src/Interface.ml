(** Reading and validating [.gadti] interface files (#989). *)

open Defs
open Terms

type val_entry = {
  ve_doc : string option;
  ve_name : string;
  ve_kind : Terms.sig_val_kind;
  ve_scheme : Terms.typ_scheme;
  ve_extypes : Terms.struct_item list;
  ve_loc : Defs.loc;
}

type t = {
  file : string option;
  items : Terms.struct_item list;
  values : val_entry list;
}

let rec collect_extypes_typ acc = function
  | TVar _ | Alien _ -> acc
  | Fun (a, b) -> collect_extypes_typ (collect_extypes_typ acc a) b
  | TCons (Extype id, args) ->
    List.fold_left collect_extypes_typ (Aux.Ints.add id acc) args
  | TCons (CNam _, args) ->
    List.fold_left collect_extypes_typ acc args

let collect_extypes_atom acc = function
  | Eqty (a, b, _) | PredVarB (_, a, b, _) | RetType (a, b, _) ->
    collect_extypes_typ (collect_extypes_typ acc a) b
  | PredVarU (_, t, _) | NotEx (t, _) ->
    collect_extypes_typ acc t
  | A _ | CFalse _ -> acc

let collect_extypes_formula acc phi =
  List.fold_left collect_extypes_atom acc phi

let collect_extypes_scheme acc (_, phi, ty) =
  collect_extypes_typ (collect_extypes_formula acc phi) ty

let closure_extypes val_constrs scheme =
  let rec loop visited queue =
    match queue with
    | [] -> visited
    | id :: rest ->
      if Aux.Ints.mem id visited then loop visited rest
      else
        let visited = Aux.Ints.add id visited in
        let next = match Hashtbl.find_opt val_constrs id with
          | None -> Aux.Ints.empty
          | Some (phi, args) ->
            List.fold_left collect_extypes_typ
              (collect_extypes_formula Aux.Ints.empty phi) args in
        let queue = Aux.Ints.fold (fun id' q ->
            if Aux.Ints.mem id' visited then q else id' :: q) next rest in
        loop visited queue in
  let roots = collect_extypes_scheme Aux.Ints.empty scheme in
  loop Aux.Ints.empty (Aux.Ints.elements roots)

let build_interface ?file tagged =
  let items = List.map fst tagged in
  let ex_val_constrs = Hashtbl.create 16 in
  let ex_items_in_order = List.filter_map (function
      | TypConstr (_, Extype id, _, _) as it -> Some (id, it)
      | ValConstr (_, Extype id, _, phi, args, _, _, _) as it ->
        Hashtbl.replace ex_val_constrs id (phi, args);
        Some (id, it)
      | _ -> None) items in
  let values = List.filter_map (function
      | PrimVal (ve_doc, ve_name, ve_scheme, _, ve_loc), Some ve_kind ->
        let needed = closure_extypes ex_val_constrs ve_scheme in
        let ve_extypes = List.filter_map (fun (id, it) ->
            if Aux.Ints.mem id needed then Some it else None) ex_items_in_order in
        Some { ve_doc; ve_name; ve_kind; ve_scheme; ve_extypes; ve_loc }
      | _ -> None) tagged in
  { file; items; values }

let parse_lexbuf ?file lexbuf =
  let saved_file = !current_file_name in
  let saved_order = OrderDefs.current_order () in
  let saved_lattice = LatticeDefs.current_lattice () in
  let saved_all_ex = !all_ex_types in
  let saved_extype_id = !extype_id in
  Option.iter (fun f ->
      current_file_name := f;
      Lexing.set_filename lexbuf f) file;
  Fun.protect
    ~finally:(fun () ->
        current_file_name := saved_file;
        OrderDefs.set_order saved_order;
        LatticeDefs.set_lattice saved_lattice;
        all_ex_types := saved_all_ex;
        (* Keep [extype_id] advanced so IDs allocated for this interface stay
           disjoint from later parses, while purging inactive packages from
           [sigma]. *)
        for id = saved_extype_id + 1 to !extype_id do
          Aux.hashtbl_remove_all sigma (Extype id)
        done)
    (fun () ->
       let tagged =
         try Parser.interface Lexer.token lexbuf
         with Parsing.Parse_error ->
           raise (Report_toplevel
                    ("Syntax error",
                     Some (make_loc (Lexing.lexeme_start_p lexbuf)
                             (Lexing.lexeme_end_p lexbuf)))) in
       build_interface ?file tagged)

let parse_string ?file text =
  parse_lexbuf ?file (Lexing.from_string text)

let parse_file path =
  let chan =
    try open_in_bin path
    with Sys_error msg ->
      raise (Report_toplevel ("Cannot read interface " ^ path ^ ": " ^ msg, None)) in
  let text =
    try In_channel.input_all chan
    with exn -> close_in_noerr chan; raise exn in
  close_in chan;
  parse_string ~file:path text

let activate_entry entry =
  List.iter (function
      | ValConstr (_, (Extype id as ety_cn), vs, phi, args, c_n, c_args, lc) ->
        if not (List.mem_assoc id !all_ex_types) then
          all_ex_types := (id, lc) :: !all_ex_types;
        Hashtbl.replace sigma ety_cn (vs, phi, args, c_n, c_args)
      | _ -> ()) entry.ve_extypes;
  entry.ve_extypes

let items_beside_vals iface =
  let vals = List.filter (fun entry -> entry.ve_kind = Sig_val) iface.values in
  List.filter (fun item ->
      not (List.exists (fun entry ->
          match item with
          | PrimVal (_, _, _, _, loc) -> loc = entry.ve_loc
          | _ -> List.memq item entry.ve_extypes) vals)) iface.items

let packages_of_entry entry =
  List.filter_map (function
      | ValConstr (_, (Extype _ as ety_cn), vs, phi, args, c_n, c_args, _) ->
        let params = List.map (fun v -> TVar v) c_args in
        Some (ety_cn, (vs, phi, args, c_n, params))
      | _ -> None) entry.ve_extypes

let builtin_nullary_types =
  [booltype; stringtype; CNam "Float"; CNam "Bytes"; CNam "Char"; CNam "Int"]

let check_known_types ~lookup ~extypes loc (_, phi, ty) =
  let rec check_typ = function
    | TVar _ | Alien _ -> ()
    | Fun (a, b) -> check_typ a; check_typ b
    | TCons (Extype _ as name, args) ->
      if not (List.mem_assoc name extypes) then
        raise (Report_toplevel ("Undeclared existential type " ^ cns_str name, Some loc));
      List.iter check_typ args
    | TCons (CNam _ as name, args) ->
      if name <> tuple && lookup name = None && not (CNames.mem name init_types) then
        raise (Report_toplevel ("Undeclared type constructor " ^ cns_str name, Some loc));
      List.iter check_typ args in
  let check_atom = function
    | Eqty (a, b, _) | PredVarB (_, a, b, _) | RetType (a, b, _) ->
      check_typ a; check_typ b
    | PredVarU (_, t, _) | NotEx (t, _) -> check_typ t
    | A _ | CFalse _ -> () in
  check_typ ty;
  List.iter check_atom phi

let validate_scheme_in_program ~whole ~lookup ~order ~lattice entry =
  let extypes = List.filter_map (function
      | TypConstr (_, (Extype _ as name), sorts, _) -> Some (name, sorts)
      | _ -> None) entry.ve_extypes in
  let extended_lookup name =
    match List.assoc_opt name extypes with
    | Some _ as res -> res
    | None ->
      match lookup name with
      | Some _ as res -> res
      | None ->
        if List.mem name builtin_nullary_types then Some [] else None in
  let check_one loc sch =
    check_known_types ~lookup:extended_lookup ~extypes loc sch;
    check_scheme_sorts ~whole extended_lookup loc sch;
    check_order_consts_scheme order loc sch;
    check_lattice_consts_scheme lattice loc sch in
  try
    check_one entry.ve_loc entry.ve_scheme;
    List.iter (function
        | ValConstr (_, _, vs, phi, args, cn, ps, lc) ->
          let result = TCons (cn, List.map (fun v -> TVar v) ps) in
          check_one lc (vs, phi, TCons (tuple, result :: args))
        | _ -> ()) entry.ve_extypes;
    Ok ()
  with Report_toplevel (msg, _) -> Error msg
