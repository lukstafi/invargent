/** YACC-type grammar for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*/

%{
open Defs
open Terms
open Lexing

let pr i s = Printf.printf "%d-%s;%!" i s

let get_loc () =
  try
    make_loc (symbol_start_pos ()) (symbol_end_pos ())
  with Invalid_argument _ -> dummy_loc

let rhs_loc i = make_loc (rhs_start_pos i) (rhs_end_pos i)

let unclosed opening_name opening_num closing_name closing_num =
  ignore (Format.flush_str_formatter ());
  Format.fprintf Format.str_formatter
    "@[<0>Syntax error:@ unclosed@ \"%s\"@ at@ %a:@ \"%s\" expected@ at@ %a@]"
    opening_name pr_loc (rhs_loc opening_num)
    closing_name pr_loc (rhs_loc closing_num);
  raise (Report_toplevel
	    (Format.flush_str_formatter (),
	    Some (rhs_loc closing_num)))

let syntax_error what where =
    raise (Report_toplevel ("Syntax error: "^what,
			   Some (rhs_loc where)))

let negate_coefficient j =
  if j=min_int then raise (Report_toplevel ("Numeric literal exceeds the source coefficient range", Some (get_loc ())));
  -j

let fraction j k =
  if k=0 then raise (Report_toplevel ("Zero denominator in a numeric index", Some (get_loc ())));
  (* Numeric routines assume positive denominators. *)
  if k>0 then j,k else
    (* Reduce first: [min_int/-2] fits once reduced. *)
    let r = Ratio.normalize_ratio (Ratio.create_ratio (Big_int.big_int_of_int j) (Big_int.big_int_of_int k)) in
    let n = Ratio.numerator_ratio r and d = Ratio.denominator_ratio r in
    if Big_int.is_int_big_int n && Big_int.is_int_big_int d
       && Big_int.(gt_big_int n (big_int_of_int min_int))
    then Big_int.int_of_big_int n, Big_int.int_of_big_int d
    else raise (Report_toplevel ("Numeric literal exceeds the source coefficient range", Some (get_loc ())))

(* The first letter of a type variable selects its sort. Each sort is
   listed with its keyword in the source syntax. *)
let variable_sorts = all_sorts

let name_sort loc v =
  match List.find_opt (fun sort -> String.contains (var_letters sort) v.[0])
          variable_sorts with
  | Some sort -> sort
  | None ->
    let group sort =
      let letters = List.sort compare (List.of_seq (String.to_seq (var_letters sort))) in
      String.concat " " (List.map (String.make 1) letters) ^ " for " ^ sort_str sort in
    syntax_error
      ("type variable <"^v^"> starts with a letter reserved for a future sort. \
        The first letter selects the sort: "
       ^ String.concat "; " (List.map group variable_sorts))
      loc

let more_items = parser_more_items
let existential evs exphi ty loc =
  let allvs = VarSet.union (fvs_typ ty) (fvs_formula exphi) in
  let allvs = VarSet.diff allvs (vars_of_list [delta; delta']) in
  let pvs = VarSet.elements (VarSet.diff allvs (vars_of_list evs)) in
  let allvs = VarSet.elements allvs in
  let targs = List.map (fun v -> TVar v) pvs in
  let ety_id = declare_package (allvs, exphi, ty, pvs) loc in
  let ety = TCons (Extype ety_id, targs) in
  (*[* Format.printf "Parser-existential-ex_types: id=%d@ phi=%a@ ty=%a@\n%!"
    ety_id pr_formula exphi pr_ty ty;
  *]*)
  (* Here in [ety] the variables are free, unlike the
     occurrences in [exphi]. *)
  ety

let unary_typ name =
  name = "Num" || name = "Integer"
  || match Hashtbl.find_opt parser_typ_constrs (CNam name) with
     | Some (_, arity) -> arity = 1
     | None -> List.exists (function
         | TypConstr (_, n, [_], _, _) | PrimTyp (_, n, [_], _, _) -> n = CNam name
         | _ -> false) !parser_context
let unary_val name =
  match Hashtbl.find_opt parser_val_constrs name with
  | Some (_, 1) -> true
  | _ -> false
let last_typ = parser_last_typ
let last_num = parser_last_num

let declare_typ_constr ~prim name arity id_pos =
  declare_type ~prim parser_typ_constrs name (rhs_loc id_pos) arity

let declare_val_constr name arity id_pos =
  declare_constructor parser_val_constrs name (rhs_loc id_pos) arity

let extract_datatyp allvs loc = function
  | TCons (CNam m as n, args) (*[*as ty*]*) ->
    (*[*Format.printf "Parser-extract_datatyp: ty=%a@\n%!" pr_ty ty; *]*)
    let args = match args with
      | [TCons (CNam "Tuple", targs)] when not (unary_typ m) ->
        targs
      | _ -> args in
    let loc = {loc with generated = true} in
    let (_, phi), args = Aux.fold_map
      (fun (used, phi) -> function
      | TVar v as t ->
        if not (VarSet.mem v used) then (VarSet.add v used, phi), v
        else
          let v' = next_var (VarSet.union used allvs) (var_sort v) in
          (VarSet.add v' used, Eqty (t, TVar v', loc)::phi), v'
      | Alien (Num_term (NumDefs.Lin (1,1,v) as t)) ->
        if not (VarSet.mem v used) then (VarSet.add v used, phi), v
        else
          let v' = next_var (VarSet.union used allvs) (var_sort v) in
          (VarSet.add v' used,
           A (Num_atom NumDefs.(Eq (t, Lin (1,1,v'), loc)))::phi), v'
      | Alien (Order_term (OrderDefs.OVar v as t)) ->
        if not (VarSet.mem v used) then (VarSet.add v used, phi), v
        else
          let v' = next_var (VarSet.union used allvs) Order_sort in
          (VarSet.add v' used,
           A (Order_atom OrderDefs.(Eq (t, OVar v', loc)))::phi), v'
      | Alien (Lattice_term (LatticeDefs.LVar v as t)) ->
        if not (VarSet.mem v used) then (VarSet.add v used, phi), v
        else
          let v' = next_var (VarSet.union used allvs) Lattice_sort in
          (VarSet.add v' used,
           A (Lattice_atom LatticeDefs.(Eq (t, LVar v', loc)))::phi), v'
      | t ->
        let v = next_var (VarSet.union used allvs) (typ_sort t) in
        (VarSet.add v used, Eqty (t, TVar v, loc)::phi), v)
      (VarSet.empty, []) args in
    (*[*Format.printf
      "Parser-extract_datatyp: n=%s@ args=%s@ phi=%a@\n%!"
      (cns_str n) (String.concat "," (List.map var_str args))
      pr_formula phi; *]*)
    n, args, phi
  | _ -> raise (Report_toplevel ("Syntax error: expected datatype",
			         Some loc))

let expand_if_syntax_nums is_ex ineqs e1 e2 cond_lc case1_lc case2_lc lc =
  let cases = comparison_arms ineqs e1 e2 case1_lc case2_lc in
  if is_ex
  then (incr extype_id;
        App (ExLam (!extype_id, cases, lc),
             Cons (tuple, [], cond_lc), lc))
  else App (Lam ((), cases, lc), Cons (tuple, [], cond_lc), lc)


let expand_if_guard_hole is_ex q_loc e1 e2 case1_lc case2_lc lc =
  let kind = if is_ex then Guard_eif else Guard_if in
  let cases =
    [One case1_lc, [Guard_bool (Hole (Guard kind, q_loc))], e1;
     One case2_lc, [], e2] in
  if is_ex
  then (incr extype_id;
        App (ExLam (!extype_id, cases, lc),
             Cons (tuple, [], q_loc), lc))
  else App (Lam ((), cases, lc), Cons (tuple, [], q_loc), lc)

let expand_if_syntax_bool is_ex cond e1 e2 case1_lc case2_lc lc =
  (* The [if] asks for a [Bool], and its branches do not. *)
  let case1_lc = {case1_lc with gives = Neither}
  and case2_lc = {case2_lc with gives = Neither} in
  let cases =
    [PCons (CNam "True", [], case1_lc), [], e1;
     PCons (CNam "False", [], case2_lc), [], e2] in
  if is_ex
  then (incr extype_id;
        App (ExLam (!extype_id, cases, lc), cond, lc))
  else App (Lam ((), cases, lc), cond, lc)

let split_lam is_ex ~lam_loc ~q_loc ~whole_loc =
  let arm = [One q_loc, [], Hole (Cases whole_loc, q_loc)] in
  if is_ex then (incr extype_id; ExLam (!extype_id, arm, lam_loc))
  else Lam ((), arm, lam_loc)

let split_expr is_ex scrutinee q_loc whole_loc =
  let fn = split_lam is_ex ~lam_loc:q_loc ~q_loc ~whole_loc in
  App (fn, scrutinee, whole_loc)

(* The pattern where the grammar allows no or-pattern. *)
let single_pattern i p = OrPattern.single p (rhs_loc i)

let finalize_match_case arm_loc when_loc pat guards body =
  let body = match body with
    | Hole (Field_split (name, _, _, _), q_loc) when q_loc.end_pos = arm_loc.end_pos ->
      if OrPattern.has_choice pat then
        raise (Report_toplevel
                 ("cannot split field " ^ name ^ ": the pattern of this arm is an \
                   or-pattern. Write its alternatives as arms of their own", Some q_loc));
      (match resolve_field_split_var name (OrPattern.single pat arm_loc) with
       | Ok var_loc -> Hole (Field_split (name, var_loc, arm_loc, when_loc), q_loc)
       | Error msg -> raise (Report_toplevel (msg, Some q_loc)))
    | e -> e in
  OrPattern.clauses pat guards body arm_loc

type parsed_item =
  | Ready of Terms.struct_item
  | ReadySigVal of Terms.struct_item * Terms.sig_val_kind
  | RawValConstr of
      string option * cns_name * var_name list * formula * typ list *
      typ * (cns_name * loc) option * loc * loc

let builtin_type_names =
  CNames.fold (fun c acc -> match c with CNam name -> name :: acc | Extype _ | Record _ -> acc)
    init_types []

let to_lattice_term loc = function
  | Alien (Lattice_term t) -> t
  | TVar v when var_sort v = Lattice_sort -> LatticeDefs.LVar v
  | Alien (Order_term OrderDefs.Bot) -> LatticeDefs.Bot
  | Alien (Order_term OrderDefs.Top) -> LatticeDefs.Top
  | TCons (CNam name, []) -> LatticeDefs.Const name
  | _ ->
    raise (Report_toplevel ("Syntax error: lattice operand expected", Some loc))

let to_order_term_opt = function
  | Alien (Order_term t) -> Some t
  | TVar v when var_sort v = Order_sort -> Some (OrderDefs.OVar v)
  | TCons (CNam name, []) -> Some (OrderDefs.Const name)
  | _ -> None

let to_num_term loc = function
  | Alien (Num_term t) -> t
  | TVar v when is_numeric_sort (var_sort v) -> NumDefs.Lin (1, 1, v)
  | _ ->
    raise (Report_toplevel ("Syntax error: numeric operand expected", Some loc))

let make_eq loc t1 t2 =
  if typ_is_lattice t1 || typ_is_lattice t2 then
    let coerce = function
      | Alien (Order_term OrderDefs.Bot) -> Alien (Lattice_term LatticeDefs.Bot)
      | Alien (Order_term OrderDefs.Top) -> Alien (Lattice_term LatticeDefs.Top)
      | TCons (CNam name, []) -> Alien (Lattice_term (LatticeDefs.Const name))
      | t -> t in
    let t1 = coerce t1 and t2 = coerce t2 in
    if typ_is_lattice t1 && typ_is_lattice t2 then
      A (Lattice_atom (LatticeDefs.Eq (to_lattice_term loc t1, to_lattice_term loc t2, loc)))
    else Eqty (t1, t2, loc)
  else Eqty (t1, t2, loc)

let make_leq loc t1 t2 =
  match t1, t2 with
  | Alien (Num_term n1), Alien (Num_term n2) ->
    A (Num_atom (NumDefs.Leq (n1, n2, loc)))
  | _ when typ_is_lattice t1 || typ_is_lattice t2 ->
    A (Lattice_atom (LatticeDefs.Leq (to_lattice_term loc t1, to_lattice_term loc t2, loc)))
  | _ ->
    (match to_order_term_opt t1, to_order_term_opt t2 with
     | Some o1, Some o2 -> A (Order_atom (OrderDefs.Leq (o1, o2, loc)))
     | _ ->
       raise (Report_toplevel ("Syntax error: incompatible operands for ≤", Some loc)))

let rigid_intro (vs, phi, flex) =
  match flex with
  | [] -> vs, phi
  | loc :: _ ->
    raise (Report_toplevel
             ("Syntax error: _ in a precondition needs a definition with a body",
              Some loc))

let datatype_with_indices doc name name_pos intro result result_pos loc =
  let vs, phi = rigid_intro intro in
  let params, invariant =
    DatatypeInvariant.declared name (vs, phi, result) (rhs_loc result_pos) in
  declare_typ_constr ~prim:false name (List.length params) name_pos;
  Ready (TypConstr (doc, name, List.map var_sort params, invariant, loc))

type record_header = {
  doc : string option;
  name : string;
  vs : var_name list;
  phi : formula;
  result : typ;
  result_loc : loc;
}

(* A rule of its own reduces the header before the parser reads the fields, so
   that they can use the type that it declares. *)
let record_header doc name name_pos (vs, phi) result result_pos =
  let params = DatatypeInvariant.parameters (CNam name) result (rhs_loc result_pos) in
  declare_typ_constr ~prim:false (CNam name) (List.length params) name_pos;
  {doc; name; vs; phi; result; result_loc = rhs_loc result_pos},
  List.map var_sort params

(* The type goes right before its constructor, after the packages of the fields. *)
let record_declaration ({doc; name; vs; phi; result; result_loc}, sorts) fields loc =
  Records.check_declaration name vs (result, result_loc) phi fields;
  more_items := TypConstr (None, CNam name, sorts, None, loc) :: !more_items;
  RawValConstr (doc, Record (name, List.map (fun ((f, _), _) -> f) fields), vs, phi,
                List.map snd fields, result, Some (CNam name, loc), result_loc, loc)

let scheme_uses_order (vs, phi, ty) =
  List.exists (fun v -> var_sort v = Order_sort) vs
  || formula_uses_order phi || typ_uses_order ty

let struct_item_uses_order = function
  | OrderDecl _ | LatticeDecl _ -> false
  | TypConstr (_, _, _, Some (_, phi), _) when formula_uses_order phi -> true
  | TypConstr (_, _, sorts, _, _) | PrimTyp (_, _, sorts, _, _) ->
    List.mem Order_sort sorts
  | ValConstr (_, _, vs, phi, args, _, ps, _) ->
    List.exists (fun v -> var_sort v = Order_sort) (vs @ ps)
    || formula_uses_order phi || List.exists typ_uses_order args
  | PrimVal (_, _, sch, _, _) -> scheme_uses_order sch
  | LetVal (_, _, e, sch, _) | LetRecVal (_, _, e, sch, _, _) as item ->
    let tests = match item with LetRecVal (_, _, _, _, tests, _) -> tests | _ -> [] in
    (* A local written scheme counts as a use too. *)
    let local = ref false in
    List.iter (fun e -> ignore (map_written_schemes (fun _ _ _ sch ->
        if scheme_uses_order sch then local := true; sch) VarSet.empty e)) (e :: tests);
    !local || Option.fold ~none:false ~some:(fun w -> scheme_uses_order w.scheme) sch

(* The declarations of the context that an interface leaves out. A name that it
   declares hides the same name of the context, whatever either stands for. *)
let inherited_declarations raw_items =
  let own = Hashtbl.create 32 and own_order = ref false in
  let declare name = Hashtbl.replace own name () in
  List.iter (function
      | Ready (TypConstr (_, CNam name, _, _, _) | PrimTyp (_, CNam name, _, _, _)) -> declare name
      | Ready (OrderDecl (_, chains, _)) ->
        own_order := true;
        List.iter (List.iter declare) chains
      | Ready (LatticeDecl (_, chains, _)) -> List.iter (List.iter declare) chains
      | _ -> ()) raw_items;
  let inherited name = not (Hashtbl.mem own name) in
  (* The rest of a chain is still a chain. *)
  let rest chains =
    List.filter (( <> ) []) (List.map (List.filter inherited) chains) in
  List.filter_map (fun item ->
      match item with
      | TypConstr (_, CNam name, _, _, _) | PrimTyp (_, CNam name, _, _, _)
        when inherited name -> Some item
      | OrderDecl (doc, chains, loc) when not !own_order ->
        Some (OrderDecl (doc, rest chains, loc))
      | LatticeDecl (doc, chains, loc) -> Some (LatticeDecl (doc, rest chains, loc))
      | _ -> None) !parser_context

(* What gives the names in an index their meaning. [full_lattice] has the
   constants of later declarations too. *)
type index_scope = {
  lookup : cns_name -> sort list option;
  (* As written: each constructor reads the constants in its own scope. *)
  invariants : (cns_name * datatype_invariant) list;
  order : OrderDefs.poset;
  lattice : LatticeDefs.poset;
  full_lattice : LatticeDefs.poset;
}

let finalize_items ~whole raw_items =
  let context = inherited_declarations raw_items in
  let order_decls = List.filter_map (function
      | Ready (OrderDecl (_, chains, loc)) -> Some (chains, loc)
      | _ -> None) raw_items in
  let poset, decl_loc = match order_decls with
    | [] -> order_of_struct_items context, None
    | [chains, loc] ->
      (match OrderDefs.build_poset chains with
       | Ok p -> p, Some loc
       | Error msg -> raise (Report_toplevel (msg, Some loc)))
    | _ :: (_, loc) :: _ ->
      raise (Report_toplevel ("Duplicate order declaration", Some loc)) in
  (* Pre-validate all lattice declarations in source order so we can detect
     collisions globally and diagnose pre-declaration constant uses. *)
  let context_lattice = lattice_of_struct_items context in
  let read_lattices start =
    List.fold_left (fun (acc, locs) item ->
        match item with
        | Ready (LatticeDecl (_, chains, loc)) ->
          (match LatticeDefs.extend_poset acc chains with
           | Ok p ->
             let new_locs = List.fold_left (fun m chain ->
                 List.fold_left (fun m name ->
                     if OrderClosure.StrMap.mem name m then m
                     else OrderClosure.StrMap.add name loc m) m chain) locs chains in
             p, new_locs
           | Error msg -> raise (Report_toplevel (msg, Some loc)))
        | _ -> acc, locs) (start, OrderClosure.StrMap.empty) raw_items in
  let full_lattice, lat_decl_locs = read_lattices context_lattice in
  (* Declared element/constant names must be disjoint from built-in types,
     user type constructors, and each other. *)
  List.iter (fun name ->
      if OrderDefs.poset_mem poset name then
        raise (Report_toplevel
                 ("Order element " ^ name ^ " collides with built-in type " ^ name,
                  decl_loc));
      if LatticeDefs.poset_mem full_lattice name then
        raise (Report_toplevel
                 ("Lattice constant " ^ name ^ " collides with built-in type " ^ name,
                  OrderClosure.StrMap.find_opt name lat_decl_locs)))
    builtin_type_names;
  List.iter (fun name ->
      if LatticeDefs.poset_mem full_lattice name then
        raise (Report_toplevel
                 ("Lattice constant " ^ name ^ " collides with order element " ^ name,
                  OrderClosure.StrMap.find_opt name lat_decl_locs)))
    (OrderDefs.poset_elements poset);
  List.iter (function
      | Ready (TypConstr (_, CNam name, _, _, loc)
              | PrimTyp (_, CNam name, _, _, loc)) ->
        if OrderDefs.poset_mem poset name then
          raise (Report_toplevel
                   ("Order element " ^ name ^ " collides with a type constructor",
                    Some loc));
        if LatticeDefs.poset_mem full_lattice name then
          raise (Report_toplevel
                   ("Lattice constant " ^ name ^ " collides with a type constructor",
                    Some loc))
      | _ -> ()) raw_items;
  let type_sorts = List.filter_map (function
      | TypConstr (_, name, sorts, _, _) | PrimTyp (_, name, sorts, _, _) -> Some (name, sorts)
      | _ -> None) in
  let type_invariants = List.filter_map (function
      | TypConstr (_, name, _, Some invariant, _) -> Some (name, invariant)
      | _ -> None) in
  let own_items = List.filter_map (function
      | Ready item -> Some item
      | _ -> None) raw_items in
  let own_sorts = type_sorts own_items and own_invariants = type_invariants own_items in
  let own_lookup = index_sorts own_sorts in
  OrderDefs.set_order poset;
  LatticeDefs.set_lattice context_lattice;
  let scope = ref { lookup = index_sorts (type_sorts context @ own_sorts);
                    invariants = type_invariants context @ own_invariants;
                    order = poset; lattice = context_lattice; full_lattice } in
  (* [unary_typ] keeps a tuple together for a type that is unary in the context.
     Read without the context, it is a list of arguments again, unless the
     interface declares the type unary itself. *)
  let own_arity name =
    match own_lookup name with None -> Some [] | sorts -> sorts in
  let own_scope = ref { lookup = own_arity;
                        invariants = own_invariants;
                        order = if decl_loc = None then OrderDefs.empty_poset else poset;
                        lattice = LatticeDefs.empty_poset;
                        full_lattice = fst (read_lattices LatticeDefs.empty_poset) } in
  let resolve_formula { lookup; order; lattice; full_lattice; _ } loc phi =
    resolve_index_formula ~lookup ~future_lattice:full_lattice ~order ~lattice loc phi
  and resolve_typ { lookup; order; lattice; full_lattice; _ } loc ty =
    resolve_index_typ ~lookup ~future_lattice:full_lattice ~order ~lattice loc ty in
  let resolve_scheme_in scope loc (vs, phi, ty) =
    vs, resolve_formula scope loc phi, resolve_typ scope loc ty in
  let resolve_scheme loc sch = resolve_scheme_in !scope loc sch in
  (* What the datatype of a constructor adds to its constraint. *)
  let invariant_atoms scope n loc fields result phi =
    match result with
    | TCons (name, _) when List.mem_assoc name scope.invariants ->
      let params, written = List.assoc name scope.invariants in
      let read scope = resolve_formula scope loc written in
      let written = try read scope with Report_toplevel (msg, _) as exn ->
        (* An error of the invariant itself belongs to the datatype. *)
        (match read { scope with lattice = scope.full_lattice } with
         | _ ->
           raise (Report_toplevel
                    ("Constructor " ^ cns_str n ^ " comes too early for the invariant of datatype "
                     ^ cns_str name ^ ": " ^ msg, Some loc))
         | exception Report_toplevel _ -> raise exn) in
      DatatypeInvariant.constructor_atoms name (params, written) ~fields ~result phi
    | _ -> [] in
  (* The context only helps to read an item. An item that is an error with it
     and none without it is read without it, so that an interface is refused
     here only for its own declarations: [-update] can then drop a contract
     that its program does not allow. *)
  let read_item read =
    if context = [] then read !scope
    else
      let read_checked () =
        let item = read !scope in
        (match item with
         | PrimVal (_, _, sch, _, loc) -> check_scheme_sorts ~whole own_lookup loc sch
         | ValConstr (_, _, vs, phi, args, _, _, loc) ->
           check_scheme_sorts ~whole own_lookup loc (vs, phi, TCons (tuple, args))
         | TypConstr (_, name, _, Some (params, phi), loc) ->
           check_scheme_sorts ~whole own_lookup loc
             (params, phi, TCons (name, List.map (fun v -> TVar v) params))
         | _ -> ());
        item in
      try read_checked () with Report_toplevel _ as exn ->
        try read !own_scope with Report_toplevel _ -> raise exn in
  (* Every name of a toplevel written scheme is bound, quantified or not. *)
  let written_names = function
    | Some { scheme = (vs, phi, ty); _ } ->
      add_vars vs (VarSet.union (fvs_formula phi) (fvs_typ ty))
    | None -> VarSet.empty in
  (* A local scheme binds the names its ∀ lists. Any other name must be bound
     by an enclosing written scheme, and refers to that variable. *)
  let resolve_local_schemes =
    map_written_schemes (fun bound x loc sch ->
        let (vs, phi, ty) as sch = resolve_scheme loc sch in
        let free = VarSet.diff (VarSet.union (fvs_formula phi) (fvs_typ ty))
            (vars_of_list vs) in
        let unbound = VarSet.elements (VarSet.diff free bound) in
        if unbound <> [] then
          raise (Report_toplevel
                   ("The type of local definition "^x^" uses "
                    ^String.concat ", " (List.map var_str unbound)
                    ^", which neither its own ∀ nor an enclosing written scheme binds",
                    Some loc));
        sch) in
  let tagged = List.map (function
      | Ready (LatticeDecl (doc, chains, loc)) ->
        let extend scope =
          match LatticeDefs.extend_poset !scope.lattice chains with
          | Ok lattice -> scope := { !scope with lattice }
          | Error msg -> raise (Report_toplevel (msg, Some loc)) in
        extend scope; extend own_scope;
        LatticeDefs.set_lattice !scope.lattice;
        LatticeDecl (doc, chains, loc), None
      | Ready (TypConstr (doc, name, sorts, Some (params, phi), loc)) ->
        read_item (fun scope ->
            TypConstr (doc, name, sorts, Some (params, resolve_formula scope loc phi), loc)),
        None
      | Ready (ValConstr (doc, n, vs, phi, args, c_n, c_args, loc)) ->
        let item = read_item (fun scope ->
            ValConstr (doc, n, vs, resolve_formula scope loc phi,
                       List.map (resolve_typ scope loc) args, c_n, c_args, loc)) in
        (match n, item with
         | Extype _, ValConstr (_, _, vs, phi, args, _, _, _) ->
           Hashtbl.replace sigma n (vs, phi, args, c_n, c_args)
         | _ -> ());
        item, None
      | Ready (PrimVal (doc, x, sch, ext, loc)) ->
        PrimVal (doc, x, resolve_scheme loc sch, ext, loc), None
      | ReadySigVal (PrimVal (doc, x, sch, ext, loc), kind) ->
        read_item (fun scope ->
            PrimVal (doc, x, resolve_scheme_in scope loc sch, ext, loc)), Some kind
      | ReadySigVal (item, kind) -> item, Some kind
      | Ready (LetVal (doc, p, e, sch, loc)) ->
        let sch = Option.map (fun w -> { w with scheme = resolve_scheme loc w.scheme }) sch in
        (* Inference binds the written variables of a pattern binding
           nowhere around its body, so they do not reach local schemes. *)
        let bound = match p with PVar _ -> written_names sch | _ -> VarSet.empty in
        LetVal (doc, p, resolve_local_schemes bound e, sch, loc), None
      | Ready (LetRecVal (doc, x, e, sch, tests, loc)) ->
        let sch = Option.map (fun w -> { w with scheme = resolve_scheme loc w.scheme }) sch in
        LetRecVal (doc, x, resolve_local_schemes (written_names sch) e, sch,
                   List.map (resolve_local_schemes VarSet.empty) tests, loc), None
      | Ready item -> item, None
      | RawValConstr (doc, n, vs, phi, args, res, expected_cn, res_loc, loc) ->
        NumDefs.locate_size_limit (cns_str n) loc @@ fun () ->
        read_item (fun scope ->
          let phi = resolve_formula scope loc phi in
          let args = List.map (resolve_typ scope loc) args in
          let res = resolve_typ scope res_loc res in
          (* [extract_datatyp] replaces an index by a fresh variable, so the sorts
             are checked before it, where an error can name the written one. *)
          check_scheme_sorts ~whole own_lookup loc ([], [], res);
          let phi = phi @ invariant_atoms scope n loc args res phi in
          let allvs = VarSet.union (vars_of_list vs)
              (VarSet.union (fvs_formula phi)
                 (List.fold_left VarSet.union (fvs_typ res)
                    (List.map fvs_typ args))) in
          let c_n, c_args, more_phi = extract_datatyp allvs res_loc res in
          (match expected_cn with
           | Some (decl_cn, decl_loc) when c_n <> decl_cn ->
             raise (Report_toplevel
                      ("Syntax error: mismatch between declared and actual type of constructor",
                       Some decl_loc))
           | _ -> ());
          check_constructor_result n c_n res_loc;
          let more_phi = resolve_formula scope res_loc more_phi in
          let vs = Aux.unique_sorted (c_args @ vs) in
          let phi = more_phi @ phi in
          ValConstr (doc, n, vs, phi, args, c_n, c_args, loc)), None)
      raw_items in
  let items, kinds = List.split tagged in
  (* An order declaration may follow unrelated items, but must precede any
     item that uses the order sort or any declared order constant. *)
  (match decl_loc with
   | None -> ()
   | Some loc ->
     let seen_order_use = ref false in
     List.iter (function
         | OrderDecl _ ->
           if !seen_order_use then
             raise (Report_toplevel
                      ("Order declaration must precede items that use the order sort",
                       Some loc))
         | item ->
           if struct_item_uses_order item then seen_order_use := true)
       items);
  let items = check_source_sorts ~whole ~context items in
  check_unattached_field_splits items;
  (* An interface has no terms. *)
  let items = if whole then Records.resolve items else items in
  List.combine items kinds

let finalize_program raw_items =
  List.map fst (finalize_items ~whole:true raw_items)

let finalize_signature raw_items = finalize_items ~whole:false raw_items

%}

      /* Ocamlyacc Declarations */
%token LPAREN RPAREN LBRACKET RBRACKET LBRACE RBRACE COMMA DOT DOTDOT
%token COLON EQUAL PLUSEQUAL SEMICOLON AND
%token UNDERSCORE EXCLAMATION LOGAND
%token LET REC IN ALL EX
%token <string> UIDENT
%token <string> LIDENT_ABCRST LIDENT_NUMERIC LIDENT_RESERVED LIDENT_OPQ LIDENT_EFGH
%token <int> INT
%token <string> STRING
%token <string> DOCUCOMMENT
%token STAR SLASH
%token MINUS
%token PLUS ARROW BAR AS
%token MIN MAX
%token BOT TOP JOIN MEET
%token FUNCTION EFUNCTION FUN MATCH EMATCH WITH WHEN IF EIF THEN ELSE
%token NUM INT_SORT TYPE ORDER LATTICE
%token LESSEQUAL
%token ASSERT FALSE RUNTIME_FAILURE TEST QUESTION
%token DATACONS DATATYPE EXTERNAL LONGARROW DOUBLEARROW
%token <(string * Defs.loc) list> OPTIONS
%token EOF

%nonassoc IN
%nonassoc LET AND
%nonassoc below_WITH
%nonassoc FUNCTION EFUNCTION WITH WHEN
%nonassoc THEN
%nonassoc ELSE
%right ARROW
%nonassoc BAR
%nonassoc AS
%nonassoc or_pattern                  /* above AS BAR */
%left SEMICOLON
%nonassoc record_field                /* a semicolon ends a field */
%right BARBAR
%nonassoc below_LOGAND
%nonassoc LOGAND
%nonassoc below_COMMA
%left COMMA
%nonassoc DOT
%left JOIN
%left MEET
%left PLUS MINUS
%nonassoc STAR
%nonassoc prec_constr_appl              /* above AS BAR COLONCOLON COMMA */
%nonassoc LPAREN LBRACKET LBRACE

%start program signature interface typ formula cn_branches comparison
%type <Terms.struct_item list> program signature
%type <(Terms.struct_item * Terms.sig_val_kind option) list> interface
%type <Terms.typ> simple_typ typ
%type <Terms.formula> formula
%type <Terms.uexpr * Terms.uexpr> comparison
%type <(Terms.formula * Terms.formula) list> cn_branches

/* Grammar follows */
%%
/* Add new sort entries to these rules */
sort:
  | NUM
      { Num_sort }
  | INT_SORT
      { Int_sort }
  | TYPE
      { Type_sort }
  | ORDER
      { Order_sort }
  | LATTICE
      { Lattice_sort }
;

alien_term:
  | num_term { Num_term $1 }
  | order_term { Order_term $1 }
  | lattice_var { Lattice_term $1 }
;

alien_term_nostar:
  | num_term_nostar { Num_term $1 }
  | order_term { Order_term $1 }
  | lattice_var { Lattice_term $1 }
;

alien_atom:
  | num_atom { Num_atom $1 }
;

/* Add new sort syntax here (most recent domain first) */

/* Open-world distributive lattice sort: variables e/f/g/h, join/meet, repeatable chains. */

lattice_var:
  | LIDENT_EFGH
    { LatticeDefs.LVar (VNam (Lattice_sort, $1)) }
;

lattice_decl_elem:
  | UIDENT
    { $1 }
  | BOT
    { syntax_error "⊥ is implicit in a lattice declaration" 1 }
  | TOP
    { syntax_error "⊤ is implicit in a lattice declaration" 1 }
;

lattice_chain:
  | lattice_decl_elem
    { [$1] }
  | lattice_chain LESSEQUAL lattice_decl_elem
    { $3 :: $1 }
;

lattice_chains:
  | lattice_chain
    { [List.rev $1] }
  | lattice_chains COMMA lattice_chain
    { List.rev $3 :: $1 }
;

/* Closed-world order sort: declared elements under <=, with implicit bot/top. */

order_term:
  | BOT
    { OrderDefs.Bot }
  | TOP
    { OrderDefs.Top }
  | LIDENT_OPQ
    { OrderDefs.OVar (VNam (Order_sort, $1)) }
;

order_decl_elem:
  | UIDENT
    { $1 }
  | BOT
    { syntax_error "⊥ is implicit in an order declaration" 1 }
  | TOP
    { syntax_error "⊤ is implicit in an order declaration" 1 }
;

order_chain:
  | order_decl_elem
    { [$1] }
  | order_chain LESSEQUAL order_decl_elem
    { $3 :: $1 }
;

order_chains:
  | order_chain
    { [List.rev $1] }
  | order_chains COMMA order_chain
    { List.rev $3 :: $1 }
;

/* Numerical sort */

num_var:
  | LIDENT_NUMERIC { VNam (name_sort 1 $1, $1) }
;

num_factor:
  | num_coef
    { let j,k = $1 in NumDefs.Cst (j,k) }
  | num_coef num_var
    { let j,k = $1 in NumDefs.Lin (j,k,$2) }
  | MINUS num_var
    { NumDefs.Lin (-1,1,$2) }
  | num_var
    { NumDefs.Lin (1,1,$1) }
  | MINUS LPAREN num_term RPAREN
    { NumDefs.scale_term (-1) 1 $3 }
  | LPAREN num_term RPAREN
    { $2 }
;

num_prod:
  | num_factor
    { $1 }
  | num_prod STAR num_factor
    { NumDefs.mul $1 $3 }
;

num_term:
  | num_prod
    { $1 }
  | num_term PLUS num_prod
    { NumDefs.add $1 $3 }
  | num_term MINUS num_prod
    { NumDefs.diff $1 $3 }
;

num_term_nostar:
  | num_factor
    { $1 }
  | num_term_nostar PLUS num_factor
    { NumDefs.add $1 $3 }
  | num_term_nostar MINUS num_factor
    { NumDefs.diff $1 $3 }
;

num_atom:
  | MIN BAR MAX LPAREN num_term COMMA num_term RPAREN
    { NumDefs.Opti ($5, $7, get_loc ()) }
  | MIN BAR BAR MAX LPAREN num_term COMMA num_term RPAREN
    { NumDefs.Subopti ($6, $8, get_loc ()) }
  | num_term EQUAL MIN LPAREN num_term COMMA num_term RPAREN
    { NumDefs.Opti (NumDefs.diff $1 $5, NumDefs.diff $1 $7, get_loc ()) }
  | num_term EQUAL MAX LPAREN num_term COMMA num_term RPAREN
    { NumDefs.Opti (NumDefs.diff $5 $1, NumDefs.diff $7 $1, get_loc ()) }
  | typ_with_star LESSEQUAL MAX LPAREN num_term COMMA num_term RPAREN
    { let lhs = to_num_term (rhs_loc 1) $1 in
      NumDefs.Subopti (NumDefs.diff lhs $5, NumDefs.diff lhs $7, get_loc ()) }
  | MIN LPAREN num_term COMMA num_term RPAREN LESSEQUAL typ_with_star
    { let rhs = to_num_term (rhs_loc 8) $8 in
      NumDefs.Subopti (NumDefs.diff $3 rhs, NumDefs.diff $5 rhs, get_loc ()) }
  | num_term EQUAL num_term
    { NumDefs.Eq ($1, $3, get_loc ()) }

num_coef:
  | INT  { $1, 1 }
  | MINUS INT { negate_coefficient $2, 1 }
  | INT SLASH INT { fraction $1 $3 }
  | MINUS INT SLASH INT { fraction (negate_coefficient $2) $4 }
  | LPAREN INT SLASH INT RPAREN { fraction $2 $4 }
  | LPAREN MINUS INT SLASH INT RPAREN { fraction (negate_coefficient $3) $5 }


/* Remaining grammar */ 
expr:
  | opt_docucomment LET REC lident opt_sig_typ_scheme EQUAL expr IN expr
      { Letrec ($1, $5, $4, $7, $9, get_loc ()) }
  | opt_docucomment LET REC lident simple_pattern_list
    opt_sig_typ_scheme EQUAL expr IN expr
      { Letrec ($1, $6, $4,
                (List.fold_right (fun p e -> Lam ((), [p, [], e], get_loc ()))
	           (List.rev $5) $8),
                $10, get_loc ()) }
  | opt_docucomment LET pattern EQUAL expr IN expr
      { Letin ($1, single_pattern 3 $3, $5, $7, get_loc ()) }
  | opt_docucomment LET pattern simple_pattern_list EQUAL expr IN expr
      { Letin ($1, single_pattern 3 $3,
                (List.fold_right (fun p e -> Lam ((), [p, [], e], get_loc ()))
	           (List.rev $4) $6),
               $8, get_loc ()) }
  | opt_docucomment LET REC EQUAL expr IN expr
      { syntax_error "lacking let-rec-binding identifier" 4 }
  | opt_docucomment LET EQUAL expr IN expr
      { syntax_error "lacking let-binding pattern" 3 }
  | opt_docucomment LET REC lident opt_sig_typ_scheme EQUAL expr error
      { unclosed "let" 2 "in" 8 }
  | opt_docucomment LET pattern EQUAL expr error
      { unclosed "let" 2 "in" 6 }
  | FUNCTION opt_bar match_cases %prec below_WITH
      { Lam ((), List.rev $3, get_loc ()) }
  | EFUNCTION opt_bar match_cases %prec below_WITH
      { incr extype_id; ExLam (!extype_id, List.rev $3, get_loc ()) }
  | FUNCTION QUESTION
      { let loc = get_loc () in
        split_lam false ~lam_loc:loc ~q_loc:(rhs_loc 2) ~whole_loc:loc }
  | EFUNCTION QUESTION
      { let loc = get_loc () in
        split_lam true ~lam_loc:loc ~q_loc:(rhs_loc 2) ~whole_loc:loc }
  | FUNCTION error
      { syntax_error "function case branches expected" 2 }
  | EFUNCTION error
      { syntax_error "existential function case branches expected" 2 }
  | FUN simple_pattern_list match_action
      { List.fold_right (fun p e -> Lam ((), [p, [], e], get_loc ()))
	  (List.rev $2) $3 }
  | MATCH expr WITH opt_bar match_cases %prec below_WITH
      { App (Lam ((), List.rev $5,
                  make_loc (rhs_start_pos 3) (rhs_end_pos 5)),
             $2, get_loc ()) }
  | EMATCH expr WITH opt_bar match_cases %prec below_WITH
      { incr extype_id;
        App (ExLam (!extype_id, List.rev $5,
                  make_loc (rhs_start_pos 3) (rhs_end_pos 5)),
             $2, get_loc ()) }
  | MATCH expr WITH QUESTION
      { split_expr false $2 (rhs_loc 4) (get_loc ()) }
  | EMATCH expr WITH QUESTION
      { split_expr true $2 (rhs_loc 4) (get_loc ()) }
  | MATCH expr error
      { unclosed "match" 1 "with" 3 }
  | EMATCH expr error
      { unclosed "ematch" 1 "with" 3 }
  | IF expr_leqs_list THEN expr ELSE expr
      { expand_if_syntax_nums false (List.rev $2) $4 $6
            (rhs_loc 2)
            (rhs_loc 4)
            (rhs_loc 6)
            (get_loc ()) }
  | EIF expr_leqs_list THEN expr ELSE expr
      { expand_if_syntax_nums true (List.rev $2) $4 $6
            (rhs_loc 2)
            (rhs_loc 4)
            (rhs_loc 6)
            (get_loc ()) }
  | IF expr THEN expr ELSE expr
      { match $2 with
        | Hole (Fill, q_loc) when rhs_loc 2 = q_loc ->
          expand_if_guard_hole false q_loc $4 $6
            (rhs_loc 4) (rhs_loc 6) (get_loc ())
        | _ ->
          expand_if_syntax_bool false $2 $4 $6
            (rhs_loc 4)
            (rhs_loc 6)
            (get_loc ()) }
  | EIF expr THEN expr ELSE expr
      { match $2 with
        | Hole (Fill, q_loc) when rhs_loc 2 = q_loc ->
          expand_if_guard_hole true q_loc $4 $6
            (rhs_loc 4) (rhs_loc 6) (get_loc ())
        | _ ->
          expand_if_syntax_bool true $2 $4 $6
            (rhs_loc 4)
            (rhs_loc 6)
            (get_loc ()) }
  | ASSERT FALSE
      { AssertFalse (get_loc ()) }
  | RUNTIME_FAILURE expr
      { RuntimeFailure ($2, get_loc ()) }
  | ASSERT NUM expr LESSEQUAL expr SEMICOLON expr
      { AssertLeq ($3, $5, $7, get_loc ()) }
  | ASSERT TYPE expr EQUAL expr SEMICOLON expr
      { AssertEqty ($3, $5, $7, get_loc ()) }
  | expr PLUS expr
      { Arith (NumAdd ($1, $3), get_loc ()) }
  | expr MINUS expr
      { let negated =
          Arith (NumCoef (-1, $3), make_loc (rhs_start_pos 2) (rhs_end_pos 3)) in
        Arith (NumAdd ($1, negated), get_loc ()) }
  | expr error
      { syntax_error "error after expression " 2 }
  | expr STAR expr
      { match $1 with
        | Arith (Num i, _) -> Arith (NumCoef (i, $3), get_loc ())
        | _ ->
          raise (Report_toplevel ("Non-constant coefficient",
			          Some (get_loc ()))) }
  | expr SEMICOLON expr
      { App (App (Var (builtin_progseq, get_loc ()),
                  $1, get_loc ()), $3, get_loc ()) }
  | expr_comma_list %prec below_COMMA
      { Cons (tuple, (List.rev $1), get_loc ()) }
  | simple_expr
      { $1 }
  | simple_expr_list
      { let loc = get_loc () in
	match List.rev $1 with
	  | [] | [_] -> assert false
	  | [f; a] ->
	      (match f, a with
		| Cons (x, [], _), Cons (n, args, _)
		    (* syntax... *)
		    when n = tuple && not (unary_val x) ->
		    Cons (x, args, loc)
		| Cons (x, [], _), _ -> Cons (x, [ a ], loc)
		| _ -> App(f, a, loc))
	  | f::args -> List.fold_left (fun f a ->
	      App (f, a, make_loc (symbol_start_pos ()) (expr_loc a).end_pos)) f args }
;     
simple_expr:
  | lident
      { Var ($1, get_loc ()) }
  | UIDENT
      { Cons (CNam $1, [], get_loc ()) }
  | INT
      { Arith (Num $1, get_loc ()) }
  | STRING
      { String ($1, get_loc ()) }
  | QUESTION
      { Hole (Fill, get_loc ()) }
  | QUESTION LBRACKET lident RBRACKET
      { Hole (Field_split ($3, dummy_loc, dummy_loc, None), get_loc ()) }
  | LPAREN RPAREN
      { Cons (tuple, [], get_loc ()) }
  | LPAREN expr RPAREN
      { $2 }
  | LPAREN expr error
      { unclosed "(" 1 ")" 3 }
  | simple_expr DOT lident
      { match $1 with
        (* As in OCaml, [M.x] is no field: a constructor is not a record. *)
        | Cons (CNam _, [], _) -> raise Parsing.Parse_error
        | record -> Records.access record ($3, rhs_loc 3) (get_loc ()) }
  | LBRACE field_values opt_semicolon RBRACE
      { Records.construction (List.rev $2) (get_loc ()) }
  | LBRACE simple_expr WITH field_values opt_semicolon RBRACE
      { Records.update $2 (List.rev $4) (get_loc ()) }
  | LBRACE RBRACE
      { syntax_error "a record has at least one field" 2 }
;
field_values:
  | field_value
      { [ $1 ] }
  | field_values SEMICOLON field_value
      { $3 :: $1 }
;
field_value:
  | lident
      { let loc = rhs_loc 1 in ($1, loc), Var ($1, loc) }
  | lident EQUAL expr %prec record_field
      { ($1, rhs_loc 1), $3 }
;
opt_semicolon:
  | /* empty */      { () }
  | SEMICOLON        { () }
;
simple_expr_list:
  | simple_expr simple_expr
      { [ $2 ; $1 ] }
  | simple_expr_list simple_expr
      { $2 :: $1 }
;
expr_comma_list:
  | expr_comma_list COMMA expr
      { $3 :: $1 }
  | expr COMMA expr
      { [ $3; $1 ] }
;
expr_semicolon_list:
  | expr_semicolon_list SEMICOLON expr
      { $3 :: $1 }
  | expr
      { [ $1 ] }
;

match_case:
  | pattern match_action
      { finalize_match_case (get_loc ()) None $1 [] $2 }
  | pattern when_clause
      { let gs, when_loc, e = $2 in finalize_match_case (get_loc ()) when_loc $1 gs e }
;
match_cases:
  | match_case
      { List.rev $1 }
  | match_cases BAR match_case
      { List.rev_append $3 $1 }
;
when_clause:
  | WHEN guards match_action
      { match $2 with
        | [Guard_bool (Hole (Fill, q_loc))] when rhs_loc 2 = q_loc ->
          [Guard_bool (Hole (Guard Guard_when, q_loc))], None, $3
        | guards ->
          List.rev guards, Some (make_loc (rhs_start_pos 1) (rhs_end_pos 2)), $3 }
;
guards:
  | guard
      { [$1] }
  | guards LOGAND guard
      { $3 :: $1 }
;
guard:
  | expr LESSEQUAL expr
      { Guard_leq ($1, $3) }
  | expr
      { Guard_bool $1 }
;
expr_leqs_list:
  | expr LESSEQUAL expr
    { [Guard_leq ($1, $3)] }
  | expr_leqs_list LOGAND expr LESSEQUAL expr
    { Guard_leq ($3, $5) :: $1 } 
arrow_expr:
  | ARROW expr %prec below_WITH
      { $2 }
;
match_action:
  | arrow_expr
      { $1 }
  | error
      { syntax_error "-> expected (function or match action)" 1 }
;

pattern:
  | simple_pattern
      { $1 }
  | UIDENT pattern %prec prec_constr_appl
      { OrPattern.constructor ~unary:(unary_val (CNam $1)) $1 $2 (get_loc ()) }
  | pattern AS pattern
      { OrPattern.alias $1 ($3, rhs_loc 3) (get_loc ()) }
  | pattern BAR pattern %prec or_pattern
      { OrPattern.choice ($1, rhs_loc 1) ($3, rhs_loc 3) }
  | pattern_comma_list  %prec below_COMMA
      { OrPattern.tuple (List.rev $1) (get_loc ()) }
;
pattern_comma_list:
  | pattern COMMA pattern
      { [ $3 ; $1 ] }
  | pattern_comma_list COMMA pattern
      { $3 :: $1 }
;

simple_pattern:
  lident                                    { OrPattern.plain (PVar ($1, get_loc ())) }
  | UNDERSCORE                              { OrPattern.plain (One (get_loc ())) }
  | EXCLAMATION                             { OrPattern.plain (Zero (get_loc ())) }
  | UIDENT %prec prec_constr_appl
      { OrPattern.plain (PCons (CNam $1, [], get_loc ())) }
  | LPAREN RPAREN
      { OrPattern.plain (PCons (tuple, [], get_loc ())) }
  | LPAREN pattern RPAREN
      { $2 }
  | LBRACE field_patterns opt_other_fields RBRACE
      { OrPattern.record (List.rev $2) (get_loc ()) }
  | LBRACE field_patterns opt_other_fields error
      { unclosed "{" 1 "}" 4 }
  | LBRACE RBRACE
      { syntax_error "a record pattern names at least one field" 2 }
  | LBRACE UNDERSCORE
      { syntax_error "a record pattern names at least one field" 2 }
;
field_patterns:
  | field_pattern
      { [ $1 ] }
  | field_patterns SEMICOLON field_pattern
      { $3 :: $1 }
;
field_pattern:
  | lident
      { let loc = rhs_loc 1 in ($1, loc), OrPattern.plain (PVar ($1, loc)) }
  | lident EQUAL pattern
      { ($1, rhs_loc 1), $3 }
;
opt_other_fields:
  | opt_semicolon                         { () }
  | SEMICOLON UNDERSCORE opt_semicolon    { () }
;
simple_pattern_list:
  | simple_pattern
      { [ single_pattern 1 $1 ] }
  | simple_pattern_list simple_pattern
      { single_pattern 2 $2 :: $1 }
;

typ:
  | EX ex_binders DOT typ
      { existential $2 [] $4 (get_loc ()) }
  | EX ex_binders LBRACKET formula RBRACKET DOT typ
      { existential $2 $4 $7 (get_loc ()) }
  | simple_typ
      { $1 }
  | typ ARROW typ
      { Fun ($1, $3) }
  | typ JOIN typ
      { Alien (Lattice_term (LatticeDefs.Join (to_lattice_term (rhs_loc 1) $1,
                                               to_lattice_term (rhs_loc 3) $3))) }
  | typ MEET typ
      { Alien (Lattice_term (LatticeDefs.Meet (to_lattice_term (rhs_loc 1) $1,
                                               to_lattice_term (rhs_loc 3) $3))) }
  | typ_comma_list %prec below_COMMA
      { TCons (tuple, List.rev $1) }
  | UIDENT simple_typ
      { match $2 with
	| TCons (CNam "Tuple", args)
	    (* syntax... *)
	    when not (unary_typ $1) ->
	    TCons (CNam $1, args)
	| _ -> TCons (CNam $1, [ $2 ]) }
;

typ_comma_list:
  | typ COMMA typ
      { [ $3 ; $1 ] }
  | typ_comma_list COMMA typ
      { $3 :: $1 }
;

simple_typ:
  | LIDENT_ABCRST   { TVar (VNam (Type_sort, $1)) }
  | UIDENT          { TCons (CNam $1, []) }
  | alien_term_nostar { Alien $1 }
  | LPAREN RPAREN
      { TCons (tuple, []) }
  | LPAREN typ_with_star RPAREN
      { $2 }
  | LPAREN typ_with_star error
      { unclosed "(" 1 ")" 3 }
;

typ_with_star:
  | EX ex_binders DOT typ_with_star
      { existential $2 [] $4 (get_loc ()) }
  | EX ex_binders LBRACKET formula RBRACKET DOT typ_with_star
      { existential $2 $4 $7 (get_loc ()) }
  | simple_typ_with_star
      { $1 }
  | typ_with_star ARROW typ_with_star
      { Fun ($1, $3) }
  | typ_with_star JOIN typ_with_star
      { Alien (Lattice_term (LatticeDefs.Join (to_lattice_term (rhs_loc 1) $1,
                                               to_lattice_term (rhs_loc 3) $3))) }
  | typ_with_star MEET typ_with_star
      { Alien (Lattice_term (LatticeDefs.Meet (to_lattice_term (rhs_loc 1) $1,
                                               to_lattice_term (rhs_loc 3) $3))) }
  | typ_with_star_comma_list %prec below_COMMA
      { TCons (tuple, List.rev $1) }
  | UIDENT simple_typ_with_star
      { match $2 with
	| TCons (CNam "Tuple", args)
	    (* syntax... *)
	    when not (unary_typ $1) ->
	    TCons (CNam $1, args)
	| _ -> TCons (CNam $1, [ $2 ]) }
;

typ_with_star_comma_list:
  | typ_with_star COMMA typ_with_star
      { [ $3 ; $1 ] }
  | typ_with_star_comma_list COMMA typ_with_star
      { $3 :: $1 }
;

simple_typ_with_star:
  | LIDENT_ABCRST   { TVar (VNam (Type_sort, $1)) }
  | UIDENT          { TCons (CNam $1, []) }
  | alien_term      { Alien $1 }
  | LPAREN RPAREN
      { TCons (tuple, []) }
  | LPAREN typ_with_star RPAREN
      { $2 }
  | LPAREN typ_with_star error
      { unclosed "(" 1 ")" 3 }
;

formula_atom:
  | typ_with_star EQUAL typ_with_star
      { [make_eq (get_loc ()) $1 $3] }
  | typ_with_star LESSEQUAL typ_with_star
      { [make_leq (get_loc ()) $1 $3] }
  | alien_atom
      { [A $1] }
  | FALSE    { [CFalse (get_loc ())] }
  | UIDENT
      { if $1 = "FALSE" then [CFalse (get_loc ())]
        else syntax_error ("unexpected identifier " ^ $1 ^ " in formula") 1 }
;

formula:
  | formula_logand_list %prec below_LOGAND
      { List.rev $1 }
  | formula_atom
      { $1 }
;

formula_logand_list:
  | formula LOGAND formula
      { $3 @ $1 }
  | formula_logand_list LOGAND formula
      { $3 @ $1 }
;

precond_elem:
  | UNDERSCORE
      { [], [get_loc ()] }
  | formula_atom
      { $1, [] }
;

precond_formula:
  | precond_elem
      { $1 }
  | precond_formula LOGAND precond_elem
      { let phi1, f1 = $1 and phi2, f2 = $3 in
        phi2 @ phi1, f1 @ f2 }
;

cn_branch:
  | DOUBLEARROW { [], [] }
  | DOUBLEARROW formula { [], $2 }
  | formula DOUBLEARROW { $1, [] }
  | formula DOUBLEARROW formula { $1, $3 }

cn_branches_list:
  | cn_branch { [$1] }
  | cn_branches_list BAR cn_branch { $3 :: $1 }

cn_branches:
  | cn_branches_list EOF { List.rev $1 }

constr_intro:
  | ALL lident_list DOT
      { List.rev $2, [], [] }
  | ALL lident_list LBRACKET precond_formula RBRACKET DOT
      { let phi, flex = $4 in List.rev $2, List.rev phi, flex }
  | ALL lident_list LBRACKET precond_formula RBRACKET error
      { unclosed "all" 1 "." 6 }
  | ALL lident_list LBRACKET precond_formula error
      { unclosed "[" 3 "]" 5 }
  | ALL lident_list error
      { unclosed "all" 1 "." 3 }
  | ALL LBRACKET precond_formula RBRACKET DOT
      { let phi, flex = $3 in [], List.rev phi, flex }
  | ALL LBRACKET precond_formula RBRACKET error
      { unclosed "all" 1 "." 5 }
  | ALL LBRACKET precond_formula error
      { unclosed "[" 2 "]" 4 }
  | ALL error
      { syntax_error "variables or [ expected" 2 }
;

opt_constr_intro:
  | constr_intro
      { $1 }
  | /* empty */
      { [], [], [] }
;

ex_binders:
  | /* empty */ { [] }
  | lident_list { $1 }
;

lident_list:
  | lident
      { [ VNam (name_sort 1 $1, $1) ] }
  | lident_list lident
      { VNam (name_sort 2 $2, $2) :: $1 }
  | lident_list COMMA lident
      { VNam (name_sort 3 $3, $3) :: $1 }
;

decl_item_raw:
  | opt_docucomment ORDER order_chains
      { Ready (OrderDecl ($1, List.rev $3, get_loc ())) }
  | opt_docucomment ORDER error
      { syntax_error "order element expected after order" 3 }
  | opt_docucomment LATTICE lattice_chains
      { Ready (LatticeDecl ($1, List.rev $3, get_loc ())) }
  | opt_docucomment LATTICE error
      { syntax_error "lattice constant expected after lattice" 3 }
  | opt_docucomment
    DATACONS UIDENT COLON opt_constr_intro typ_star_list LONGARROW typ
      { let n = CNam $3 in
        declare_val_constr n (List.length $6) 3;
        let vs, phi = rigid_intro $5 in
        RawValConstr ($1, n, vs, phi, List.rev $6, $8, None, rhs_loc 8, get_loc ()) }
  | opt_docucomment
    DATACONS UIDENT COLON opt_constr_intro typ_star_list error
      { unclosed "datacons" 2 "-->" 7 }
  | opt_docucomment
    DATACONS UIDENT COLON opt_constr_intro LONGARROW
      { syntax_error
	  "do not use --> for constructors without arguments" 6 }
  | opt_docucomment DATACONS UIDENT COLON opt_constr_intro typ
      { let n = CNam $3 in
        declare_val_constr n 0 3;
        let vs, phi = rigid_intro $5 in
        RawValConstr ($1, n, vs, phi, [], $6, None, rhs_loc 6, get_loc ()) }
  | opt_docucomment
    DATACONS UIDENT COLON opt_constr_intro typ_star_list LONGARROW error
      { syntax_error ("inside the constructor value type") 5 }
  | opt_docucomment DATACONS UIDENT COLON opt_constr_intro error
      { syntax_error ("inside the constructor type") 5 }
  | opt_docucomment DATACONS UIDENT COLON error
      { syntax_error ("<all>, <with>,"^
	  " a star-separated list of types, or a type expected") 5 }
  | opt_docucomment DATACONS COLON
      { syntax_error
	  "lacking constructor identifier" 3 }
  | opt_docucomment DATACONS UIDENT error
      { unclosed "datacons" 2 ":" 4 }
  | opt_docucomment DATATYPE UIDENT COLON sort_star_list
      { declare_typ_constr ~prim:false (CNam $3) (List.length $5) 3;
        Ready (TypConstr ($1, CNam $3, List.rev $5, None, get_loc ())) }
  | opt_docucomment DATATYPE UIDENT COLON constr_intro typ
      { datatype_with_indices $1 (CNam $3) 3 $5 $6 6 (get_loc ()) }
  | opt_docucomment DATATYPE UIDENT COLON constr_intro error
      { syntax_error ("expected " ^ $3 ^ " applied to its indices") 6 }
  | opt_docucomment DATATYPE COLON
      { syntax_error
	  "lacking type identifier" 3 }
  | opt_docucomment DATATYPE UIDENT
      { declare_typ_constr ~prim:false (CNam $3) 0 3;
        Ready (TypConstr ($1, CNam $3, [], None, get_loc ())) }
  | record_header LBRACE field_declarations opt_semicolon RBRACE
      { record_declaration $1 (List.rev $3) (get_loc ()) }
  | record_header LBRACE field_declarations opt_semicolon error
      { unclosed "{" 2 "}" 5 }
  | record_header LBRACE RBRACE
      { syntax_error "a record has at least one field" 3 }
;

record_header:
  | opt_docucomment DATATYPE UIDENT EQUAL
      { record_header $1 $3 3 ([], []) (TCons (CNam $3, [])) 3 }
  | opt_docucomment TYPE UIDENT EQUAL
      { record_header $1 $3 3 ([], []) (TCons (CNam $3, [])) 3 }
  | opt_docucomment DATATYPE UIDENT COLON constr_intro typ EQUAL
      { record_header $1 $3 3 (rigid_intro $5) $6 6 }
  | opt_docucomment TYPE UIDENT COLON constr_intro typ EQUAL
      { record_header $1 $3 3 (rigid_intro $5) $6 6 }
;
field_declarations:
  | field_declaration
      { [ $1 ] }
  | field_declarations SEMICOLON field_declaration
      { $3 :: $1 }
;
field_declaration:
  | lident COLON typ
      { ($1, rhs_loc 1), $3 }
  | lident COLON ALL
      { syntax_error "a field cannot have a type with ∀" 3 }
  | lident lident
      { if $1 = "mutable" then syntax_error "mutable fields are not supported" 1
        else syntax_error ("expected : after the field " ^ $1) 2 }
  | DOCUCOMMENT
      { syntax_error "a field has no documentation comment; write it before the record" 1 }
;

structure_item_raw:
  | decl_item_raw
      { $1 }
  | opt_docucomment
    TYPE UIDENT PLUSEQUAL UIDENT COLON opt_constr_intro typ_star_list
      LONGARROW typ
      { let n = CNam $5 in
        declare_val_constr n (List.length $8) 5;
        let vs, phi = rigid_intro $7 in
        RawValConstr ($1, n, vs, phi, List.rev $8, $10,
                      Some (CNam $3, rhs_loc 3), rhs_loc 10, get_loc ()) }
  | opt_docucomment TYPE UIDENT PLUSEQUAL UIDENT COLON opt_constr_intro typ
      { let n = CNam $5 in
        declare_val_constr n 0 5;
        let vs, phi = rigid_intro $7 in
        RawValConstr ($1, n, vs, phi, [], $8,
                      Some (CNam $3, rhs_loc 3), rhs_loc 8, get_loc ()) }
  | opt_docucomment TYPE UIDENT EQUAL DOTDOT COLON sort_star_list
      { declare_typ_constr ~prim:false (CNam $3) (List.length $7) 3;
        Ready (TypConstr ($1, CNam $3, List.rev $7, None, get_loc ())) }
  | opt_docucomment TYPE UIDENT EQUAL DOTDOT COLON constr_intro typ
      { datatype_with_indices $1 (CNam $3) 3 $7 $8 8 (get_loc ()) }
  | opt_docucomment TYPE UIDENT EQUAL DOTDOT COLON constr_intro error
      { syntax_error ("expected " ^ $3 ^ " applied to its indices") 8 }
  | opt_docucomment EXTERNAL TYPE UIDENT COLON sort_star_list EQUAL STRING
      { declare_typ_constr ~prim:true (CNam $4) (List.length $6) 4;
        Ready (PrimTyp ($1, CNam $4, List.rev $6, $8, get_loc ())) }
  | opt_docucomment TYPE UIDENT EQUAL DOTDOT
      { declare_typ_constr ~prim:false (CNam $3) 0 3;
        Ready (TypConstr ($1, CNam $3, [], None, get_loc ())) }
  | opt_docucomment EXTERNAL TYPE UIDENT EQUAL STRING
      { declare_typ_constr ~prim:true (CNam $4) 0 4;
        Ready (PrimTyp ($1, CNam $4, [], $6, get_loc ())) }
  | opt_docucomment
    EXTERNAL lident COLON opt_constr_intro typ EQUAL STRING
      { let vs, phi = rigid_intro $5 in
        Ready (PrimVal ($1, $3, (vs, phi, $6), Aux.Left $8, get_loc ())) }
  | opt_docucomment
    EXTERNAL lident COLON opt_constr_intro typ
      { let vs, phi = rigid_intro $5 in
        Ready (PrimVal ($1, $3, (vs, phi, $6), Aux.Left $3, get_loc ())) }
  | opt_docucomment
    EXTERNAL LET lident COLON opt_constr_intro typ EQUAL STRING
      { let vs, phi = rigid_intro $6 in
        Ready (PrimVal ($1, $4, (vs, phi, $7), Aux.Right $9, get_loc ())) }
  | opt_docucomment EXTERNAL COLON
      { syntax_error
	  "lacking external binding identifier" 3 }
  | opt_docucomment LET REC lident opt_sig_typ_scheme EQUAL expr opt_tests
      { Ready (LetRecVal ($1, $4, $7, $5, $8, get_loc ())) }
  | opt_docucomment LET REC lident simple_pattern_list
    opt_sig_typ_scheme EQUAL expr opt_tests
      { Ready (LetRecVal ($1, $4,
                   (List.fold_right
                      (fun p e -> Lam ((), [p, [], e], get_loc ()))
	              (List.rev $5) $8),
                   $6, $9, get_loc ())) }
  | opt_docucomment LET REC EQUAL
      { syntax_error
	  "lacking global let-rec-binding identifier" 4 }
  | opt_docucomment LET pattern opt_sig_typ_scheme EQUAL expr
      { Ready (LetVal ($1, single_pattern 3 $3, $6, $4, get_loc ())) }
  | opt_docucomment LET pattern simple_pattern_list
    opt_sig_typ_scheme EQUAL expr
      { Ready (LetVal ($1, single_pattern 3 $3,
                   (List.fold_right
                      (fun p e -> Lam ((), [p, [], e], get_loc ()))
	              (List.rev $4) $7),
                $5, get_loc ())) }
  | opt_docucomment LET EQUAL
      { syntax_error
	  "lacking global let-binding identifier" 3 }
;
opt_docucomment:
  | /* empty */
      { None }
  | DOCUCOMMENT
      { Some $1 }
opt_sig_typ_scheme:
  | /* empty */
      { None }
  | COLON opt_constr_intro typ
      { let vs, phi, flex = $2 in
        Some { scheme = (vs, phi, $3); flexible = flex <> [] } }
;
opt_tests:
  | /* empty */
      { [] }
  | TEST expr_semicolon_list
      { List.rev $2 }
;
structure_item:
  | structure_item_raw
      { let res = List.map (fun it -> Ready it) (List.rev !more_items) @ [ $1 ] in
        more_items := []; res }

typ_star_list:
  | typ
      { [ $1 ] }
  | typ_star_list STAR typ
      { $3 :: $1 }
;

sort_star_list:
  | sort           { [ $1 ] }
  | sort_star_list STAR sort
      { $3 :: $1 }
  | error
      { syntax_error "unrecognized sort" 1 }
;

opt_bar:
  | /* empty */      { () }
  | BAR              { () }
;

structure_item_list:
  | structure_item    { [ $1 ] }
  | structure_item_list structure_item { $2 :: $1 }
  | DOCUCOMMENT OPTIONS
      { syntax_error "a documentation comment cannot describe #options" 1 }
  | structure_item_list OPTIONS
      { syntax_error "#options must be the first item, and the only one of its kind" 2 }
;

/* The driver reads the options from the source before it parses the program. */
opt_options:
  | /* empty */
      { () }
  | OPTIONS
      { () }
  | OPTIONS OPTIONS
      { syntax_error "#options must be the first item, and the only one of its kind" 2 }
;

(* A previous parse may have failed partway through its declarations. *)
start_declarations:
  | /* empty */
      { Hashtbl.clear parser_typ_constrs; Hashtbl.clear parser_val_constrs; more_items := [] }
;

program:
  | start_declarations opt_options EOF { OrderDefs.reset_order (); LatticeDefs.reset_lattice (); [] }
  | start_declarations opt_options structure_item_list EOF { finalize_program (List.concat (List.rev $3)) }
;

sig_item_raw:
  | decl_item_raw
      { $1 }
  | opt_docucomment EXTERNAL TYPE UIDENT COLON sort_star_list
      { declare_typ_constr ~prim:true (CNam $4) (List.length $6) 4;
        Ready (PrimTyp ($1, CNam $4, List.rev $6, $4, get_loc ())) }
  | opt_docucomment EXTERNAL TYPE UIDENT
      { declare_typ_constr ~prim:true (CNam $4) 0 4;
        Ready (PrimTyp ($1, CNam $4, [], $4, get_loc ())) }
  | opt_docucomment EXTERNAL lident COLON opt_constr_intro typ
      { let vs, phi = rigid_intro $5 in
        ReadySigVal (PrimVal ($1, $3, (vs, phi, $6), Aux.Left $3, get_loc ()),
                     Sig_external) }
  | opt_docucomment EXTERNAL LIDENT_RESERVED lident COLON opt_constr_intro typ
      { if $3 <> "val" then syntax_error ("expected val, got " ^ $3) 3;
        let vs, phi = rigid_intro $6 in
        ReadySigVal (PrimVal ($1, $4, (vs, phi, $7), Aux.Right $4, get_loc ()),
                     Sig_external_val) }
  | opt_docucomment LIDENT_RESERVED lident COLON opt_constr_intro typ
      { if $2 <> "val" then syntax_error ("expected val, got " ^ $2) 2;
        let vs, phi = rigid_intro $5 in
        ReadySigVal (PrimVal ($1, $3, (vs, phi, $6), Aux.Right $3, get_loc ()),
                     Sig_val) }
;

sig_item:
  | sig_item_raw
      { let res = List.map (fun it -> Ready it) (List.rev !more_items) @ [ $1 ] in
        more_items := []; res }
;

sig_item_list:
  | sig_item    { [ $1 ] }
  | sig_item_list sig_item { $2 :: $1 }
;

/* The edit that a guard hole's report suggests. */
comparison:
  | expr LESSEQUAL expr EOF { $1, $3 }
;

signature:
  | start_declarations EOF { OrderDefs.reset_order (); LatticeDefs.reset_lattice (); [] }
  | start_declarations sig_item_list EOF { List.map fst (finalize_signature (List.concat (List.rev $2))) }
;

interface:
  | start_declarations EOF { OrderDefs.reset_order (); LatticeDefs.reset_lattice (); [] }
  | start_declarations sig_item_list EOF { finalize_signature (List.concat (List.rev $2)) }
;

lident:
  | LIDENT_ABCRST { $1 }
  | LIDENT_NUMERIC { $1 }
  | LIDENT_RESERVED  { $1 }
  | LIDENT_OPQ    { $1 }
  | LIDENT_EFGH   { $1 }
