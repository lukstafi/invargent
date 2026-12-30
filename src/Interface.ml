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

let activate_entry entry =
  List.iter (function
      | ValConstr (_, (Extype id as ety_cn), vs, phi, args, c_n, c_args, lc) ->
        if not (List.mem_assoc id !all_ex_types) then
          all_ex_types := (id, lc) :: !all_ex_types;
        Hashtbl.replace sigma ety_cn (vs, phi, args, c_n, c_args)
      | _ -> ()) entry.ve_extypes;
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

(* With [known], every type constructor has to be a declared one. *)
let validate_entry ~known ~whole ~lookup ~order ~lattice entry =
  let extypes = List.filter_map (function
      | TypConstr (_, (Extype _ as name), sorts, _) -> Some (name, sorts)
      | _ -> None) entry.ve_extypes in
  let extended_lookup name =
    match List.assoc_opt name extypes with
    | Some _ as res -> res
    | None -> lookup name in
  let check_one loc sch =
    if known then check_known_types ~lookup:extended_lookup ~extypes loc sch;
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

let validate_scheme_in_program = validate_entry ~known:true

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

type comparison =
  | Same
  | Different
  | Undecided of string

type disagreement = {
  dis_loc : Defs.loc;
  dis_message : string;
}

let in_file_order found =
  let position d = d.dis_loc.beg_pos.Lexing.pos_cnum in
  List.stable_sort (fun a b -> compare (position a) (position b)) found

(* Run [f] with the packages of [entry] registered, for printing and for the
   comparison of types. *)
let with_packages entry f =
  let saved = !all_ex_types in
  let added = List.filter_map (function
      | ValConstr (_, (Extype _ as tag), _, _, _, _, _, _) when not (Hashtbl.mem sigma tag) ->
        Some tag
      | _ -> None) entry.ve_extypes in
  Fun.protect
    ~finally:(fun () ->
        all_ex_types := saved;
        List.iter (Aux.hashtbl_remove_all sigma) added)
    (fun () -> ignore (activate_entry entry); f ())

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

(* A constructor as a scheme. The tuple keeps the number of its arguments apart
   from an argument that is a tuple. An interface can leave out the datatype,
   whose sorts then come from the program, by [lookup]. *)
let constructor_scheme ~lookup vs phi args cn params loc =
  let params = List.map (fun v -> TVar v) params in
  let used = ref (add_vars vs (VarSet.union (fvs_formula phi) (fvs_typs (params @ args)))) in
  let fresh sort =
    let v = next_var !used sort in
    used := VarSet.add v !used;
    v in
  let params, eqs = constructor_parameters lookup fresh cn params loc in
  vs, eqs @ phi, TCons (tuple, TCons (cn, List.map (fun v -> TVar v) params) :: args)

let disagreements ~same_type ~program_file ~program iface =
  let file = Option.value iface.file ~default:"" in
  let found = ref [] in
  let report dis_loc dis_message = found := { dis_loc; dis_message } :: !found in
  let differ ?reason loc what program_loc ours theirs =
    report loc
      (Format.asprintf "Interface %s and %s, %a, declare %s differently%s:\n\
                        \  interface: %s\n\
                        \  program: %s"
         file program_file pr_loc_span program_loc what
         (match reason with None -> "" | Some reason -> " (" ^ reason ^ ")") ours theirs) in
  let missing loc what name =
    report loc (surplus_message ~file ~program_file ~what name ~entries:1 ~sites:0) in
  let find_declaration declares = List.find_opt declares program in
  let program_loc item = snd (struct_item_name_loc item) in
  let order = order_of_struct_items program
  and lattice = lattice_of_struct_items program
  and lookup = index_sorts (List.filter_map (function
      | TypConstr (_, name, sorts, _) | PrimTyp (_, name, sorts, _, _) -> Some (name, sorts)
      | _ -> None) program) in
  let compare_types kind entry program_loc theirs ~pr_ours ~pr_theirs =
    let what = kind ^ " " ^ entry.ve_name in
    with_packages entry @@ fun () ->
    (* The interface was read by its own declarations alone, so the types that
       it leaves out were not checked. A program can use types of OCaml without
       declaring them, and so can its interface. *)
    match validate_entry ~known:false ~whole:true ~lookup ~order ~lattice entry with
    | Error reason ->
      differ ~reason entry.ve_loc what program_loc (pr_ours ()) (pr_theirs ())
    | Ok () ->
      match same_type ~interface:entry.ve_scheme ~program:theirs with
      | Same -> ()
      | Different -> differ entry.ve_loc what program_loc (pr_ours ()) (pr_theirs ())
      | Undecided reason ->
        report entry.ve_loc
          (Format.asprintf "The types of %s in interface %s and %s, %a, could not be \
                            compared (%s):\n\
                            \  interface: %s\n\
                            \  program: %s"
             what file program_file pr_loc_span program_loc reason
             (pr_ours ()) (pr_theirs ())) in
  let packages = packages_of_items iface.items in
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
      | ValConstr (_, (CNam _ as name), vs, phi, args, cn, ps, loc) as ours ->
        (match find_declaration (function
             | ValConstr (_, n, _, _, _, _, _, _) -> n = name
             | _ -> false) with
         | Some (ValConstr (_, _, vs', phi', args', cn', ps', _) as theirs) ->
           let ve_scheme = constructor_scheme ~lookup vs phi args cn ps loc in
           let entry = { ve_doc = None; ve_name = cns_str name; ve_kind = Sig_external;
                         ve_scheme; ve_extypes = packages ve_scheme; ve_loc = loc } in
           compare_types "datacons" entry (program_loc theirs)
             (constructor_scheme ~lookup vs' phi' args' cn' ps' loc)
             ~pr_ours:(fun () -> pr_declaration ours)
             ~pr_theirs:(fun () -> pr_declaration theirs)
         | _ -> missing loc "datacons" (cns_str name))
      | _ -> ()) iface.items;
  let externals = List.filter (fun entry -> entry.ve_kind <> Sig_val) iface.values in
  List.iter (fun name ->
      let entries = List.filter (fun entry -> entry.ve_name = name) externals in
      let sites = List.filter_map (function
          | PrimVal (_, x, sch, _, loc) when x = name -> Some (sch, loc)
          | _ -> None) program in
      let surplus, pairs = pair_last entries sites in
      List.iter (fun entry ->
          report entry.ve_loc
            (surplus_message ~file ~program_file ~what:"external" name
               ~entries:(List.length entries) ~sites:(List.length sites))) surplus;
      List.iter (fun (entry, (theirs, program_loc)) ->
          compare_types "external" entry program_loc theirs
            ~pr_ours:(fun () -> Holes.one_line pr_typscheme entry.ve_scheme)
            ~pr_theirs:(fun () -> Holes.one_line pr_typscheme theirs))
        pairs)
    (Aux.unique_sorted (List.map (fun entry -> entry.ve_name) externals));
  in_file_order (List.rev !found)
