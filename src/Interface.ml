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
      | TypConstr (_, Extype id, _, _, _) as it -> Some (id, it)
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

let validate_scheme_in_program ~whole ~lookup ~order ~lattice entry =
  let extypes = List.filter_map (function
      | TypConstr (_, (Extype _ as name), sorts, _, _) -> Some (name, sorts)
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
  dis_repair : string option;
}

let in_file_order found =
  let position d = d.dis_loc.beg_pos.Lexing.pos_cnum in
  List.stable_sort (fun a b -> compare (position a) (position b)) found

let pr_declaration = function
  (* The text after [=] is the program's alone. *)
  | PrimTyp (_, name, sorts, text, loc) ->
    Holes.one_line pr_sig_item (IPrimTyp (None, name, sorts, text, loc))
  | TypConstr (_, name, sorts, inv, loc) ->
    Holes.one_line pr_struct_item (TypConstr (None, name, sorts, inv, loc))
  | OrderDecl (_, chains, loc) ->
    Holes.one_line pr_struct_item (OrderDecl (None, chains, loc))
  | item -> Holes.one_line pr_struct_item item

let same_type_declaration ours theirs = match ours, theirs with
  | TypConstr (_, _, s1, None, _), TypConstr (_, _, s2, None, _)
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

(* A variable of one side while two declarations are walked. [scope] numbers the
   ∃ that binds it, or is 0, and [place] numbers the variables that were met. *)
type occurrence = {
  scope : int;
  mutable place : int option;
}

(* Whether two [datacons] or [external] items, or two datatypes with an
   invariant, have the same types and conditions, node by node, as the parser
   gives them. Only the names of variables can differ, by a renaming that is one
   to one, so each side has a table of its own.
   A printed type would not do: two types can print alike. *)
let same_declaration (ours_items, ours) (theirs_items, theirs) =
  let packages items =
    let table = Hashtbl.create 16 in
    List.iter (function
        | ValConstr (_, Extype id, vs, phi, args, _, params, _) ->
          let own = VarSet.diff (vars_of_list vs) (vars_of_list params) in
          Hashtbl.replace table id (VarSet.elements own, phi, args)
        | _ -> ()) items;
    table in
  let our_packages = packages ours_items and their_packages = packages theirs_items in
  let our_vars = Hashtbl.create 16 and their_vars = Hashtbl.create 16 in
  let places = ref 0 and scopes = ref 0 in
  let find vars v = match Hashtbl.find_opt vars v with
    | Some occurrence -> occurrence
    | None ->
      let occurrence = { scope = 0; place = None } in
      Hashtbl.add vars v occurrence;
      occurrence in
  let var v w =
    let a = find our_vars v and b = find their_vars w in
    var_sort v = var_sort w && a.scope = b.scope && a.place = b.place
    && (if a.place = None then (
        incr places;
        a.place <- Some !places;
        b.place <- Some !places);
        true) in
  let all same xs ys = List.compare_lengths xs ys = 0 && List.for_all2 same xs ys in
  let both same (a, b) (c, d) = same a c && same b d in
  let rec num a b = match a, b with
    | NumDefs.Lin (i, j, v), NumDefs.Lin (k, l, w) -> i = k && j = l && var v w
    | NumDefs.Add xs, NumDefs.Add ys | NumDefs.Mul xs, NumDefs.Mul ys -> all num xs ys
    | NumDefs.Cst (i, j), NumDefs.Cst (k, l) -> i = k && j = l
    | _ -> false in
  let order a b = match a, b with
    | OrderDefs.OVar v, OrderDefs.OVar w -> var v w
    | OrderDefs.Const x, OrderDefs.Const y -> x = y
    | OrderDefs.Bot, OrderDefs.Bot | OrderDefs.Top, OrderDefs.Top -> true
    | _ -> false in
  let rec lattice a b = match a, b with
    | LatticeDefs.LVar v, LatticeDefs.LVar w -> var v w
    | LatticeDefs.Join (a, b), LatticeDefs.Join (c, d)
    | LatticeDefs.Meet (a, b), LatticeDefs.Meet (c, d) -> both lattice (a, b) (c, d)
    | LatticeDefs.Const x, LatticeDefs.Const y -> x = y
    | LatticeDefs.Bot, LatticeDefs.Bot | LatticeDefs.Top, LatticeDefs.Top -> true
    | _ -> false in
  let rec typ a b = match a, b with
    | TVar v, TVar w -> var v w
    | Fun (a, b), Fun (c, d) -> both typ (a, b) (c, d)
    (* The arguments of a package only list its free variables. *)
    | TCons (Extype i, _), TCons (Extype j, _) ->
      (match Hashtbl.find_opt our_packages i, Hashtbl.find_opt their_packages j with
       | Some a, Some b -> package a b
       | _ -> false)
    | TCons (CNam c, xs), TCons (CNam d, ys) -> c = d && all typ xs ys
    | Alien (Num_term a), Alien (Num_term b) -> num a b
    | Alien (Order_term a), Alien (Order_term b) -> order a b
    | Alien (Lattice_term a), Alien (Lattice_term b) -> lattice a b
    | _ -> false
  and package (own, phi, args) (own', phi', args') =
    incr scopes;
    (* An inner name hides an outer one until it is removed. *)
    let bind vars = List.iter (fun v ->
        Hashtbl.add vars v { scope = !scopes; place = None }) in
    bind our_vars own; bind their_vars own';
    let same = all atom phi phi' && all typ args args' in
    List.iter (Hashtbl.remove our_vars) own;
    List.iter (Hashtbl.remove their_vars) own';
    same
  and atom a b = match a, b with
    | Eqty (a, b, _), Eqty (c, d, _) -> both typ (a, b) (c, d)
    | CFalse _, CFalse _ -> true
    | A (Num_atom a), A (Num_atom b) ->
      (match a, b with
       | NumDefs.Eq (a, b, _), NumDefs.Eq (c, d, _)
       | NumDefs.Leq (a, b, _), NumDefs.Leq (c, d, _)
       | NumDefs.Opti (a, b, _), NumDefs.Opti (c, d, _)
       | NumDefs.Subopti (a, b, _), NumDefs.Subopti (c, d, _) -> both num (a, b) (c, d)
       | _ -> false)
    | A (Order_atom a), A (Order_atom b) ->
      (match a, b with
       | OrderDefs.Eq (a, b, _), OrderDefs.Eq (c, d, _)
       | OrderDefs.Leq (a, b, _), OrderDefs.Leq (c, d, _) -> both order (a, b) (c, d)
       | _ -> false)
    | A (Lattice_atom a), A (Lattice_atom b) ->
      (match a, b with
       | LatticeDefs.Eq (a, b, _), LatticeDefs.Eq (c, d, _)
       | LatticeDefs.Leq (a, b, _), LatticeDefs.Leq (c, d, _) -> both lattice (a, b) (c, d)
       | _ -> false)
    (* The parser gives no other atom to a declaration. *)
    | _ -> false in
  match ours, theirs with
  | PrimVal (_, _, (_, phi, ty), _, _), PrimVal (_, _, (_, phi', ty'), _, _) ->
    all atom phi phi' && typ ty ty'
  | ValConstr (_, _, _, phi, args, cn, params, _),
    ValConstr (_, _, _, phi', args', cn', params', _) ->
    cn = cn' && all var params params' && all atom phi phi' && all typ args args'
  | TypConstr (_, n, _, Some (params, phi), _), TypConstr (_, n', _, Some (params', phi'), _) ->
    n = n' && all var params params' && all atom phi phi'
  | _ -> false

(* The source of a declaration on one line, without its documentation. *)
let source_line source loc =
  let first = loc.beg_pos.Lexing.pos_cnum in
  let text = String.sub source first (loc.end_pos.Lexing.pos_cnum - first) in
  let lexbuf = Lexing.from_string text in
  let rec start () = match Lexer.token lexbuf with
    | Parser.DOCUCOMMENT _ -> start ()
    | _ -> Lexing.lexeme_start lexbuf in
  let start = start () in
  String.sub text start (String.length text - start)
  |> String.map (function '\n' | '\r' | '\t' -> ' ' | c -> c)
  |> String.split_on_char ' ' |> List.filter (( <> ) "") |> String.concat " "

let disagreements ~declarations ~source ~program_file ~program iface =
  let file = Option.value iface.file ~default:"" in
  let found = ref [] in
  let report ?program_loc ?repair dis_loc dis_message =
    found := { dis_loc; dis_program_loc = program_loc; dis_message; dis_repair = repair }
             :: !found in
  let differ ?(repair = "copy the program's line, or run -update") loc what program_loc
      ours theirs =
    report ~program_loc ~repair loc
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
  let declared = lazy (declarations program) in
  (* A declaration of the program as the writer of interfaces gives it, which
     solves the conditions of a constructor. A number of a package, which an
     option shows, would not read back. *)
  let written_line item =
    let items = match item with
      | ValConstr (_, name, _, _, _, _, _, _) ->
        List.filter_map (function
            | IValConstr (_, n, vs, phi, args, cn, params, origin, loc) when n = name ->
              Some (IValConstr (None, n, vs, phi, args, cn, params, origin, loc))
            | _ -> None) (Lazy.force declared)
      | PrimVal (_, x, scheme, ext, loc) -> [IPrimVal (None, x, scheme, ext, loc)]
      | TypConstr (_, name, sorts, invariant, loc) ->
        [ITypConstr (None, name, sorts, invariant, loc)]
      | _ -> [] in
    let shown = !show_extypes in
    show_extypes := false;
    Fun.protect ~finally:(fun () -> show_extypes := shown)
      (fun () -> Holes.one_line pr_signature items) in
  (* A printed constructor has the invariant as it is printed, so it is read with
     the interface's. The program can write the same invariant in another way. *)
  let context = List.map (function
      | TypConstr (_, name, _, Some _, _) as theirs ->
        Option.value ~default:theirs (List.find_opt (function
            | TypConstr (_, n, _, Some _, _) -> n = name
            | _ -> false) iface.items)
      | item -> item) program in
  let same_when_read ours line =
    match parse_string ~context line with
    | { items; _ } ->
      List.exists (fun theirs -> same_declaration (iface.items, ours) (items, theirs)) items
    | exception Report_toplevel _ -> false in
  let compare_declarations what loc ours theirs =
    if not (same_declaration (iface.items, ours) (program, theirs)) then
      let line = written_line theirs in
      if not (same_when_read ours line) then
        (* The line of the interface is quoted, since printing can give two types
           the same text. *)
        differ loc what (program_loc theirs) (source_line source loc) line in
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
            (* The program can need several declarations for this relation, so no
               single line of it is enough to copy. *)
            differ ~repair:"run -update" loc ("lattice constants " ^ other ^ " and " ^ name)
              theirs ours_rel theirs_rel)
        (List.rev !earlier_constants);
      earlier_constants := name :: !earlier_constants) in
  List.iter (function
      | (TypConstr (_, (CNam _ as name), _, _, loc) | PrimTyp (_, (CNam _ as name), _, _, loc))
        as ours ->
        (match find_declaration (function
             | TypConstr (_, n, _, _, _) | PrimTyp (_, n, _, _, _) -> n = name
             | _ -> false) with
         | None ->
           let what = match ours with PrimTyp _ -> "external type" | _ -> "datatype" in
           missing loc what (cns_str name)
         | Some (TypConstr (_, _, _, Some _, _) as theirs)
           when (match ours with TypConstr (_, _, _, Some _, _) -> true | _ -> false) ->
           compare_declarations ("type " ^ cns_str name) loc ours theirs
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
         | Some theirs -> compare_declarations ("datacons " ^ cns_str name) loc ours theirs)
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
          compare_declarations ("external " ^ name) ve_loc
            (PrimVal (None, name, ve_scheme, Aux.Right name, ve_loc)) theirs)
        pairs)
    (Aux.unique_sorted (List.map (fun entry -> entry.ve_name) externals));
  in_file_order (List.rev !found)
