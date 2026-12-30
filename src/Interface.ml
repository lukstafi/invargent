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

(* The packages of [items] that a scheme refers to, in declaration order. *)
let packages_of_items items =
  let ex_val_constrs = Hashtbl.create 16 in
  let ex_items_in_order = List.filter_map (function
      | TypConstr (_, Extype id, _, _) as it -> Some (id, it)
      | ValConstr (_, Extype id, _, phi, args, _, _, _) as it ->
        Hashtbl.replace ex_val_constrs id (phi, args);
        Some (id, it)
      | _ -> None) items in
  fun scheme ->
    let needed = closure_extypes ex_val_constrs scheme in
    List.filter_map (fun (id, it) ->
        if Aux.Ints.mem id needed then Some it else None) ex_items_in_order

let build_interface ?file tagged =
  let items = List.map fst tagged in
  let packages = packages_of_items items in
  let values = List.filter_map (function
      | PrimVal (ve_doc, ve_name, ve_scheme, _, ve_loc), Some ve_kind ->
        Some { ve_doc; ve_name; ve_kind; ve_scheme; ve_extypes = packages ve_scheme; ve_loc }
      | _ -> None) tagged in
  { file; items; values }

let parse_lexbuf ?file ?(context = []) lexbuf =
  let saved_file = !current_file_name in
  let saved_order = OrderDefs.current_order () in
  let saved_lattice = LatticeDefs.current_lattice () in
  let saved_all_ex = !all_ex_types in
  let saved_extype_id = !extype_id in
  let saved_context = !parser_context in
  Option.iter (fun f ->
      current_file_name := f;
      Lexing.set_filename lexbuf f) file;
  Fun.protect
    ~finally:(fun () ->
        parser_context := saved_context;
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
       parser_context := context;
       let tagged =
         try Parser.interface Lexer.token lexbuf
         with Parsing.Parse_error ->
           raise (Report_toplevel
                    ("Syntax error",
                     Some (make_loc (Lexing.lexeme_start_p lexbuf)
                             (Lexing.lexeme_end_p lexbuf)))) in
       build_interface ?file tagged)

let parse_string ?file ?context text =
  parse_lexbuf ?file ?context (Lexing.from_string text)

let parse_file ?context path =
  let chan =
    try open_in_bin path
    with Sys_error msg ->
      raise (Report_toplevel ("Cannot read interface " ^ path ^ ": " ^ msg, None)) in
  let text =
    try In_channel.input_all chan
    with exn -> close_in_noerr chan; raise exn in
  close_in chan;
  parse_string ~file:path ?context text

let activate_packages = List.iter (function
    | ValConstr (_, (Extype id as ety_cn), vs, phi, args, c_n, c_args, lc) ->
      if not (List.mem_assoc id !all_ex_types) then
        all_ex_types := (id, lc) :: !all_ex_types;
      Hashtbl.replace sigma ety_cn (vs, phi, args, c_n, c_args)
    | _ -> ())

let activate_entry entry =
  activate_packages entry.ve_extypes;
  entry.ve_extypes

let packages_of_entry entry =
  List.filter_map (function
      | ValConstr (_, (Extype _ as ety_cn), vs, phi, args, c_n, c_args, _) ->
        let params = List.map (fun v -> TVar v) c_args in
        Some (ety_cn, (vs, phi, args, c_n, params))
      | _ -> None) entry.ve_extypes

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
    | None -> lookup name in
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

let pair_last entries sites =
  let rec split n = function
    | x :: rest when n > 0 -> let first, last = split (n - 1) rest in x :: first, last
    | xs -> [], xs in
  let k = List.length entries and n = List.length sites in
  let unpaired, entries = split (k - n) entries in
  unpaired, List.combine entries (snd (split (n - k) sites))

let surplus_message ~file ~program_file ~what name ~entries ~sites =
  if sites = 0 then
    Printf.sprintf "Interface %s declares %s %s, which is not defined in %s"
      file what name program_file
  else
    Printf.sprintf "Interface %s declares %d %s entries for %s, but %s defines it %d time%s"
      file entries what name program_file sites (if sites = 1 then "" else "s")

type disagreement = {
  dis_loc : Defs.loc;
  dis_program_loc : Defs.loc option;
  dis_message : string;
}

let in_file_order found =
  let position d = d.dis_loc.beg_pos.Lexing.pos_cnum in
  List.stable_sort (fun a b -> compare (position a) (position b)) found

(* Run [f] with [packages] registered, for printing. *)
let with_packages packages f =
  let tags = List.filter_map (function
      | ValConstr (_, (Extype _ as tag), _, _, _, _, _, _) -> Some tag
      | _ -> None) packages in
  let saved_types = !all_ex_types
  and saved_sigma = List.map (Hashtbl.find_opt sigma) tags in
  Fun.protect
    ~finally:(fun () ->
        all_ex_types := saved_types;
        List.iter2 (fun tag -> function
            | Some package -> Hashtbl.replace sigma tag package
            | None -> Aux.hashtbl_remove_all sigma tag) tags saved_sigma)
    (fun () -> activate_packages packages; f ())

(* The packages with names for their own variables that occur nowhere else. *)
let distinct_names packages scheme =
  let vars_of_scheme (vs, phi, ty) = add_vars vs (VarSet.union (fvs_formula phi) (fvs_typ ty)) in
  let used = ref (List.fold_left (fun used -> function
      | ValConstr (_, _, vs, phi, args, _, _, _) ->
        VarSet.union used (vars_of_scheme (vs, phi, TCons (tuple, args)))
      | _ -> used) (vars_of_scheme scheme) packages) in
  List.map (function
      | ValConstr (doc, tag, vs, phi, args, cn, params, loc) ->
        let names = VarSet.fold (fun v names ->
            let name = next_var !used (var_sort v) in
            used := VarSet.add name !used;
            VarMap.add v name names)
            (VarSet.diff (vars_of_list vs) (vars_of_list params)) VarMap.empty in
        let rename v = Option.value (VarMap.find_opt v names) ~default:v in
        ValConstr (doc, tag, List.map rename vs, hvsubst_formula names phi,
                   List.map (hvsubst_typ names) args, cn, params, loc)
      | item -> item) packages

let without_doc = function
  | TypConstr (_, name, sorts, loc) -> TypConstr (None, name, sorts, loc)
  | PrimTyp (_, name, sorts, text, loc) -> PrimTyp (None, name, sorts, text, loc)
  | OrderDecl (_, chains, loc) -> OrderDecl (None, chains, loc)
  | ValConstr (_, name, vs, phi, args, cn, ps, loc) ->
    ValConstr (None, name, vs, phi, args, cn, ps, loc)
  | item -> item

let pr_declaration item = match without_doc item with
  (* The text after [=] is the program's alone. *)
  | PrimTyp (doc, name, sorts, text, loc) ->
    Holes.one_line pr_sig_item (IPrimTyp (doc, name, sorts, text, loc))
  | item -> Holes.one_line pr_struct_item item

let same_type_declaration ours theirs = match ours, theirs with
  | TypConstr (_, _, s1, _), TypConstr (_, _, s2, _)
  | PrimTyp (_, _, s1, _, _), PrimTyp (_, _, s2, _, _) -> s1 = s2
  | _ -> false

(* [OrderDefs.poset_equal] also compares the order in which the elements were
   first written. *)
let same_order ours theirs =
  let names p = List.sort compare (OrderDefs.poset_elements p) in
  let leq p a b = OrderDefs.(poset_leq_term p (Const a) (Const b)) in
  names ours = names theirs
  && List.for_all (fun a ->
      List.for_all (fun b -> leq ours a b = leq theirs a b) (names ours)) (names ours)

let lattice_relation p a b =
  let leq a b = LatticeDefs.(poset_leq_term p (Const a) (Const b)) in
  if leq a b then a ^ " ≤ " ^ b
  else if leq b a then b ^ " ≤ " ^ a
  else a ^ " and " ^ b ^ " unrelated"

type shape_part =
  | Token of Parser.token
  | Variable of Defs.sort * int  (** by its first place among the variables *)
  | Package_list of int list  (** the variables that a package binds *)

(* A text without the names of its variables. The list of variables before a
   whole type is optional, so it does not count. A list is printed in the order
   of the names, and it can have a name that occurs nowhere else. *)
let shape_of_text text =
  let lexbuf = Lexing.from_string text in
  let places = Hashtbl.create 8 in
  let variable name =
    let sort = List.find (fun s -> String.contains (var_letters s) name.[0]) all_sorts in
    let place = match Hashtbl.find_opt places name with
      | Some place -> place
      | None ->
        let place = Hashtbl.length places in
        Hashtbl.add places name place;
        place in
    Variable (sort, place) in
  let rec listed names = match Lexer.token lexbuf with
    | Parser.DOT -> names, []
    | Parser.LBRACKET as token -> names, [`Part (Token token)]
    | Parser.(LIDENT_ABCRST name | LIDENT_NUMERIC name | LIDENT_EFGH name | LIDENT_OPQ name) ->
      listed (name :: names)
    | _ -> listed names in
  let rec read parts = match Lexer.token lexbuf with
    | Parser.EOF -> List.rev parts
    | Parser.ALL -> read (snd (listed []) @ parts)
    | Parser.EX ->
      let names, rest = listed [] in
      read (rest @ `Names names :: parts)
    | Parser.(LIDENT_ABCRST name | LIDENT_NUMERIC name | LIDENT_EFGH name | LIDENT_OPQ name) ->
      read (`Part (variable name) :: parts)
    | token -> read (`Part (Token token) :: parts) in
  let parts = read [] in
  List.map (function
      | `Part part -> part
      | `Names names ->
        Package_list (List.sort compare (List.filter_map (Hashtbl.find_opt places) names)))
    parts

type declared_text = {
  shown : string;
  shape : shape_part list Lazy.t;
}

(* The text of a [datacons] or an [external] of [items]. *)
let declared_text items =
  let packages_of = packages_of_items items in
  fun item ->
    let scheme = match item with
      | ValConstr (_, _, vs, phi, args, _, params, _) ->
        params @ vs, phi, TCons (tuple, args)
      | PrimVal (_, _, scheme, _, _) -> scheme
      | _ -> invalid_arg "Interface.declared_text" in
    let packages = packages_of scheme in
    let print packages = with_packages packages (fun () ->
        match item with
        | PrimVal _ -> Holes.one_line pr_typscheme scheme
        | _ -> pr_declaration item) in
    { shown = print packages;
      (* Two packages can use one name for different variables. *)
      shape = lazy (shape_of_text (print (distinct_names packages scheme))) }

let same_text ours theirs = Lazy.force ours.shape = Lazy.force theirs.shape

let disagreements ~declarations ~program_file ~program iface =
  (* A text with numbers for its packages would not read back. *)
  let saved_show = !show_extypes in
  show_extypes := false;
  Fun.protect ~finally:(fun () -> show_extypes := saved_show) @@ fun () ->
  let file = Option.value iface.file ~default:"" in
  let found = ref [] in
  let report ?program_loc dis_loc dis_message =
    found := { dis_loc; dis_program_loc = program_loc; dis_message } :: !found in
  let differ loc what program_loc ours theirs =
    report ~program_loc loc
      (Format.asprintf "Interface %s and %s, %a, declare %s differently:\n\
                        \  interface: %s\n\
                        \  program: %s"
         file program_file pr_loc_span program_loc what ours theirs) in
  let missing loc what name =
    report loc (surplus_message ~file ~program_file ~what name ~entries:1 ~sites:0) in
  let find_declaration declares = List.find_opt declares program in
  let program_loc item = snd (struct_item_name_loc item) in
  let order = order_of_struct_items program
  and lattice = lattice_of_struct_items program in
  let written = lazy (declarations program) in
  (* The text of a declaration of the program as the writer of interfaces gives
     it, which solves the conditions of a constructor, and the reader takes it. *)
  let text_through_file item =
    let written = match item with
      | ValConstr (_, name, _, _, _, _, _, _) ->
        List.filter (function
            | IValConstr (_, n, _, _, _, _, _, _, _) -> n = name
            | _ -> false) (Lazy.force written)
      | PrimVal (_, x, scheme, _, loc) -> [IPrimVal (None, x, scheme, Aux.Right x, loc)]
      | _ -> [] in
    match parse_string ~context:program (Format.asprintf "%a@." pr_signature written) with
    | { items; _ } ->
      Option.map (declared_text items)
        (List.find_opt (function
             | ValConstr (_, CNam _, _, _, _, _, _, _) | PrimVal _ -> true
             | _ -> false) items)
    | exception Report_toplevel _ -> None in
  let our_text = declared_text iface.items and their_text = declared_text program in
  let compare_texts what loc ours theirs =
    let ours = our_text ours and text = their_text theirs in
    if not (same_text ours text
            || Option.fold ~none:false ~some:(same_text ours) (text_through_file theirs))
    then differ loc what (program_loc theirs) ours.shown text.shown in
  let own_lattice = lattice_of_struct_items iface.items in
  let earlier_constants = ref [] in
  (* The program's constants, from the last to the first, each with the place of
     the declaration that introduces it. *)
  let constants = List.fold_left (fun found item -> match item with
      | LatticeDecl (_, chains, loc) ->
        List.fold_left (fun found name ->
            if List.mem_assoc name found then found else (name, loc) :: found)
          found (List.concat chains)
      | _ -> found) [] program in
  let compare_constant loc name =
    if not (List.mem_assoc name constants) then missing loc "lattice constant" name
    else (
      List.iter (fun other ->
          let ours_rel = lattice_relation own_lattice other name
          and theirs_rel = lattice_relation lattice other name in
          if ours_rel <> theirs_rel then
            (* A later declaration cannot relate two earlier constants, so the
               one that has the second of them settles their relation. *)
            let _, theirs = List.find (fun (n, _) -> n = other || n = name) constants in
            differ loc ("lattice constants " ^ other ^ " and " ^ name)
              theirs ours_rel theirs_rel)
        (List.rev !earlier_constants);
      earlier_constants := name :: !earlier_constants) in
  List.iter (function
      | (TypConstr (_, (CNam _ as name), _, loc) | PrimTyp (_, (CNam _ as name), _, _, loc))
        as ours ->
        (match find_declaration (function
             | TypConstr (_, n, _, _) | PrimTyp (_, n, _, _, _) -> n = name
             | _ -> false) with
         | None ->
           let what = match ours with PrimTyp _ -> "external type" | _ -> "datatype" in
           missing loc what (cns_str name)
         | Some theirs when not (same_type_declaration ours theirs) ->
           differ loc ("type " ^ cns_str name) (program_loc theirs)
             (pr_declaration ours) (pr_declaration theirs)
         | Some _ -> ())
      | OrderDecl (_, _, loc) as ours ->
        (match find_declaration (function OrderDecl _ -> true | _ -> false) with
         | None -> missing loc "an" "order"
         | Some theirs when not (same_order (order_of_struct_items iface.items) order) ->
           differ loc "the order" (program_loc theirs)
             (pr_declaration ours) (pr_declaration theirs)
         | Some _ -> ())
      | LatticeDecl (_, chains, loc) ->
        List.iter (fun name ->
            if not (List.mem name !earlier_constants) then compare_constant loc name)
          (List.concat chains)
      | ValConstr (_, (CNam _ as name), _, _, _, _, _, loc) as ours ->
        (match find_declaration (function
             | ValConstr (_, n, _, _, _, _, _, _) -> n = name
             | _ -> false) with
         | None -> missing loc "datacons" (cns_str name)
         | Some theirs -> compare_texts ("datacons " ^ cns_str name) loc ours theirs)
      | _ -> ()) iface.items;
  let externals = List.filter (fun entry -> entry.ve_kind <> Sig_val) iface.values in
  List.iter (fun name ->
      let declares = function PrimVal (_, x, _, _, _) -> x = name | _ -> false in
      let entries = List.filter (fun entry -> entry.ve_name = name) externals
      and sites = List.filter declares program in
      let surplus, pairs = pair_last entries sites in
      List.iter (fun entry ->
          report entry.ve_loc
            (surplus_message ~file ~program_file ~what:"external" name
               ~entries:(List.length entries) ~sites:(List.length sites))) surplus;
      List.iter (fun ({ ve_scheme; ve_loc; _ }, theirs) ->
          compare_texts ("external " ^ name) ve_loc
            (PrimVal (None, name, ve_scheme, Aux.Right name, ve_loc)) theirs)
        pairs)
    (Aux.unique_sorted (List.map (fun entry -> entry.ve_name) externals));
  in_file_order (List.rev !found)
