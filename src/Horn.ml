(** Export of the typing constraint as constrained Horn clauses.

    The export starts from the annotated program that [Infer.infer_prog]
    returns. It keeps the type shapes and abstracts the numeric constraints: every
    inferred scheme, of a toplevel or nested [let rec] and of an existential
    type, has its numeric atoms replaced by an uninterpreted predicate over
    the index variables of its type. An index position that holds a term
    other than a variable gets a fresh variable first, so the predicate also
    has to say what the term was. Positions holding the same variable keep
    sharing it: which indices are equal is part of the shape.

    The checker's own generator then produces the typing constraint with
    the derived datatype bounds as premises. Its one-point elimination
    and splitting turn the constraint into obligations. An obligation
    whose conclusion is a predicate application
    is a rule; one whose conclusion is a constraint is a query. An
    obligation that keeps an existential quantifier around a predicate
    application has an existential head, which ordinary CHC solvers do not
    accept; the file then says so in its header.

    A CHC solver looks for some solution, not the weakest precondition, and
    a predicate that only occurs in premises can be false. So each toplevel
    definition that no later definition uses, a root, gets an entry rule:
    the precondition InvarGenT inferred for it implies its predicate. The
    solver then has to find the other predicates so that every root is
    safe on the domain InvarGenT gives it.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2026
*)
open Defs
open Terms

(** {2 Settings} *)

(** Where the roots' predicates start: from the precondition InvarGenT
    inferred, from every input, or from nothing (only tests and calls). *)
type entry = Entry_inferred | Entry_any | Entry_none

let entry = ref Entry_inferred
let output_file = ref ""
let model_file = ref ""
let answer_check = ref false
(* The integer reading of the clauses: see [Smt.int_mode]. *)
let int_sort = ref false

let with_mode k =
  let saved = !Smt.int_mode in
  Smt.int_mode := !int_sort;
  Fun.protect ~finally:(fun () -> Smt.int_mode := saved) k

let set_entry = function
  | "inferred" -> entry := Entry_inferred
  | "any" -> entry := Entry_any
  | "none" -> entry := Entry_none
  | s -> raise (Arg.Bad ("-horn_entry: expected inferred, any or none, not " ^ s))

let entry_name () = match !entry with
  | Entry_inferred -> "inferred" | Entry_any -> "any" | Entry_none -> "none"

(** {2 Predicates} *)

(* [answer]: InvarGenT's own solution for the predicate, as the body of
   a [define-fun] over [params]. *)
type pred = { id : int; name : string; what : string;
              params : var_name list; answer : string }

let preds : pred list ref = ref []

let reset () =
  preds := [];
  Hashtbl.reset Smt.predicates

let register base params answer what =
  let taken name = List.exists (fun p -> p.name = name) !preds in
  let rec unique i =
    let name = if i = 0 then base else base ^ "_" ^ string_of_int i in
    if taken name then unique (i + 1) else name in
  let name = unique 0 in
  let id = List.length !preds in
  Hashtbl.replace Smt.predicates id (name, List.map var_sort params);
  preds := !preds @ [{id; name; what; params; answer}];
  id

(** {2 Abstraction} *)

let num_var_of = function
  | TVar v when is_numeric_sort (var_sort v) -> Some v
  | Alien (Num_term (NumDefs.Lin (1, 1, v))) -> Some v
  | _ -> None

(* Give each distinct numeric index term that is not a variable a fresh
   variable; [tbl] remembers the terms already replaced. *)
let generalize tbl t =
  let rec go t =
    match num_var_of t with
    | Some v -> TVar v
    | None ->
      match t with
      | Alien (Num_term _) ->
        (match List.assoc_opt t !tbl with
         | Some v -> TVar v
         | None ->
           let v = Checker.fresh (typ_sort t) in
           tbl := !tbl @ [t, v];
           TVar v)
      | TVar _ | Alien _ -> t
      | Fun (a, b) -> Fun (go a, go b)
      (* The numeric parameters of an existential type are variables of
         the scheme (see [rewrite_ex]), or given. *)
      | TCons (Extype e, args) ->
        TCons (Extype e, List.map (fun t ->
            if typ_is_numeric t then t else go t) args)
      | TCons (c, args) -> TCons (c, List.map go args) in
  go t

(* The numeric variables of the types, in order of first occurrence. *)
let num_vars_in_order tys =
  let seen = ref [] in
  let rec go = function
    | TVar v when is_numeric_sort (var_sort v) ->
      if not (List.mem v !seen) then seen := v :: !seen
    | TVar _ | Alien _ -> ()
    | Fun (a, b) -> go a; go b
    | TCons (_, args) -> List.iter go args in
  List.iter go tys;
  List.rev !seen

let numeric_atom = function
  | A (Num_atom _) -> true
  | Eqty (t, _, _) -> typ_is_numeric t
  | _ -> false

(* Types in the header. An existential type prints as its name and
   parameters: [pr_ty] would print the constraint InvarGenT inferred for
   it, which the clauses leave unknown. *)
let rec typ_str ?(arg=false) t =
  match t with
  | TVar v -> var_str v
  (* [pr_to_str pr_ty] formats into [Format.str_formatter]'s default vertical
     box and 78-column margin, so break hints in sums or long lattice terms
     emit newlines that would leave an uncommented line in the SMT-LIB header. *)
  | Alien _ -> Aux.one_line (pr_to_str pr_ty t)
  | Fun (a, b) ->
    let s = typ_str ~arg:true a ^ " → " ^ typ_str b in
    if arg then "(" ^ s ^ ")" else s
  | TCons (Extype i, args) ->
    typ_str (TCons (CNam ("Ex" ^ string_of_int i), args))
  | TCons (c, args) when c = tuple -> "(" ^ String.concat ", " (List.map typ_str args) ^ ")"
  | TCons (c, []) -> cns_str c
  | TCons (c, [(TVar _ | TCons (_, [])) as a]) -> cns_str c ^ " " ^ typ_str a
  | TCons (c, args) -> cns_str c ^ " (" ^ String.concat ", " (List.map typ_str args) ^ ")"

(* A description fits on one comment line. *)
let describe name ty args =
  Printf.sprintf "%s : %s, over %s" name (typ_str ty)
    (match args with
     | [] -> "no index"
     | _ -> String.concat ", " (List.map var_str args))

(** {2 Parameters of existential types}

    InvarGenT builds the parameters of an existential type from the indices
    of the definition that returns it, as in [Num k → ∃j[k≤j]. Num j], and a
    parameter can be a term: [State i → ∃j[4 i + 1≤j]. Num j]. Generalizing
    such a term to a fresh variable would leave it undetermined at every
    call, an existential head. Instead, a parameter list that is not made of
    distinct variables can become the variables it mentions, and the
    constructor of the existential type takes the terms in. The terms
    must determine those variables so equal package types stay equal. *)

(* For each existential type with a rewritten parameter list: the old
   parameters, as terms over the new variables. *)
let ex_params : (int, typ list) Hashtbl.t = Hashtbl.create 8

let is_num_typ t = typ_is_numeric t

let rec ex_uses acc = function
  | TVar _ | Alien _ -> acc
  | Fun (a, b) -> ex_uses (ex_uses acc a) b
  | TCons (Extype e, args) -> List.fold_left ex_uses ((e, args) :: acc) args
  | TCons (_, args) -> List.fold_left ex_uses acc args

(* The types of the local schemes of [prov] in an expression. *)
let rec expr_schemes prov acc =
  let expr_schemes = expr_schemes prov in
  function
  | Letrec (_, ((_, _, ty), _, p), _, e1, e2, _) ->
    let acc = if p = prov then ty :: acc else acc in
    expr_schemes (expr_schemes acc e1) e2
  | Var _ | Num _ | String _ | AssertFalse _ | Hole _ -> acc
  | NumAdd (a, b, _) | App (a, b, _) | Letin (_, _, a, b, _) ->
    expr_schemes (expr_schemes acc a) b
  | NumCoef (_, a, _) | RuntimeFailure (a, _) -> expr_schemes acc a
  | Cons (_, args, _) -> List.fold_left expr_schemes acc args
  | Lam (_, cls, _) | ExLam (_, cls, _) ->
    List.fold_left (fun acc (_, guards, e) ->
        List.fold_left (fun acc (a, b) -> expr_schemes (expr_schemes acc a) b)
          (expr_schemes acc e) guards) acc cls
  | AssertLeq (a, b, c, _) | AssertEqty (a, b, c, _) ->
    expr_schemes (expr_schemes (expr_schemes acc a) b) c

(* The new parameter list: the type parameters, then the numeric
   variables of the numeric parameters in order of first occurrence. *)
let new_params args =
  List.filter (fun t -> not (is_num_typ t)) args
  @ List.map (fun v -> TVar v)
    (num_vars_in_order (List.map (fun t ->
         match t with
         | Alien (Num_term nt) ->
           TCons (tuple, List.map (fun v -> TVar v)
                    (VarSet.elements (NumDefs.fvs_term nt)))
         | t -> t) (List.filter is_num_typ args)))

(* If two instances have equal parameters, their variables must agree. *)
let params_determine_vars nums =
  try
    let vars = fvs_typs nums in
    let _, copies = Checker.renaming (VarSet.elements vars) in
    let equal_params = List.map (fun t ->
        Checker.mk_leaf (Eqty (t, hvsubst_typ copies t, dummy_loc))) nums in
    let undetermined, _, _ = Checker.one_point vars equal_params in
    VarSet.is_empty undetermined
  with NumDefs.Projection_limit _ -> false

(* Decide which existential types get new parameters: those produced by
   inference, used in exactly one inferred scheme and in no unrewritten
   type, with numeric parameters that determine their variables and are
   not themselves distinct variables. *)
let plan_ex_params ~inferred_ex ~fixed_tys ~inferred_tys =
  Hashtbl.reset ex_params;
  let fixed = List.map fst (List.fold_left ex_uses [] fixed_tys) in
  let uses = List.fold_left ex_uses [] inferred_tys in
  let ids = List.sort_uniq compare (List.map fst uses) in
  List.iter (fun e ->
      if List.mem e inferred_ex && not (List.mem e fixed) then
        match List.filter (fun (e', _) -> e' = e) uses with
        | [_, args] ->
          let nums = List.filter is_num_typ args in
          let vars = List.filter_map num_var_of nums in
          let distinct = List.length (List.sort_uniq compare vars) = List.length vars in
          if (List.length vars <> List.length nums || not distinct)
             && params_determine_vars nums then
            Hashtbl.replace ex_params e args
        | _ -> ()) ids

let rec rewrite_ex = function
  | TVar _ | Alien _ as t -> t
  | Fun (a, b) -> Fun (rewrite_ex a, rewrite_ex b)
  | TCons (Extype e, args) when Hashtbl.mem ex_params e ->
    TCons (Extype e, new_params (List.map rewrite_ex args))
  | TCons (c, args) -> TCons (c, List.map rewrite_ex args)

(* InvarGenT's answer for a predicate over [args]: the numeric atoms it
   replaces, each generalized term equal to its variable, and the other
   variables existential. *)
let answer_body args num_phi tbl =
  let atoms = num_phi @ List.map (fun (t, v) -> Eqty (TVar v, t, dummy_loc)) tbl in
  let others = VarSet.elements (VarSet.diff (fvs_formula atoms) (vars_of_list args)) in
  Smt.exists others (Smt.formula atoms)

(* Variables referenced free by any local [Letrec] scheme in [e], following
   [Checker.gen]'s scoping: a [Letrec]'s [vs] bind inside its own scheme and
   body [e1], not in its continuation [e2]. *)
let rec free_scheme_vars = function
  | Letrec (_, ((vs, phi, ty), _, _), _, e1, e2, _) ->
    let bound = vars_of_list vs in
    let own = VarSet.diff (VarSet.union (fvs_formula phi) (fvs_typ ty)) bound in
    let in_e1 = VarSet.diff (free_scheme_vars e1) bound in
    VarSet.union own (VarSet.union in_e1 (free_scheme_vars e2))
  | Var _ | Num _ | String _ | AssertFalse _ | Hole _ -> VarSet.empty
  | NumAdd (a, b, _) | App (a, b, _) | Letin (_, _, a, b, _) ->
    VarSet.union (free_scheme_vars a) (free_scheme_vars b)
  | NumCoef (_, a, _) | RuntimeFailure (a, _) -> free_scheme_vars a
  | Cons (_, args, _) ->
    List.fold_left (fun acc a -> VarSet.union acc (free_scheme_vars a)) VarSet.empty args
  | Lam (_, cls, _) | ExLam (_, cls, _) ->
    List.fold_left (fun acc (_, guards, e) ->
        let acc = VarSet.union acc (free_scheme_vars e) in
        List.fold_left (fun acc (a, b) ->
            VarSet.union acc (VarSet.union (free_scheme_vars a) (free_scheme_vars b)))
          acc guards) VarSet.empty cls
  | AssertLeq (a, b, c, _) | AssertEqty (a, b, c, _) ->
    VarSet.union (free_scheme_vars a)
      (VarSet.union (free_scheme_vars b) (free_scheme_vars c))

(** Replace the numeric atoms of a scheme by a predicate over the index
    variables that remain in its generalized type and non-numeric constraint,
    plus any binders in [vs] that nested schemes in its body reference free
    ([nested]). A toplevel scheme is closed. A nested one also takes the
    unshadowed variables of [outer] (the index variables of enclosing
    definitions not bound in [vs]), whether or not InvarGenT's answer mentions
    them, together with any other free numeric variable of the enclosing scope
    that the scheme mentions. Returns the scheme unchanged when it has no
    numeric content. *)
let abstract_scheme ?(outer=[]) ?(nested=VarSet.empty) ~toplevel ~name ~kind (vs, phi, ty) =
  let ty = rewrite_ex ty in
  let vs = if toplevel then Checker.closed_vars vs phi [ty] else vs in
  let tbl = ref [] in
  let ty' = generalize tbl ty in
  let num_phi, rest = List.partition numeric_atom phi in
  let keep =
    VarSet.union (VarSet.union (fvs_typ ty') (fvs_formula rest))
      (VarSet.inter (vars_of_list vs) nested) in
  let pos = num_vars_in_order [ty'] in
  (* Include numeric variables that survive inside [rest], inside an
     unrewritten existential parameter in [ty'], or because a nested scheme
     references them free, so [answer_body] does not existentially quantify
     away constraints on a surviving binder. *)
  let pos =
    pos @ VarSet.elements (VarSet.filter (fun v ->
        is_numeric_sort (var_sort v) && not (List.mem v pos)) keep) in
  let outer =
    if toplevel then [] else
      (* Variables in [vs] shadow [outer]: keeping them in [args] would bind
         local occurrences in [answer_body] to the enclosing parameter instead
         of quantifying them existentially. *)
      let enclosing =
        List.filter (fun v -> not (List.mem v pos) && not (List.mem v vs)) outer in
      enclosing
      @ VarSet.elements (VarSet.filter (fun v ->
          is_numeric_sort (var_sort v) && not (List.mem v vs) && not (List.mem v pos)
          && not (List.mem v enclosing))
          (VarSet.union (fvs_formula phi) (fvs_typ ty))) in
  let args = pos @ outer in
  if args = [] && num_phi = [] then vs, phi, ty else
    let id = register (kind ^ "_" ^ name) args (answer_body args num_phi !tbl)
        (describe name ty' args) in
    let vs' = List.filter (fun v -> VarSet.mem v keep) vs @ List.map snd !tbl in
    vs', rest @ [Smt.pred_atom id (List.map (fun v -> TVar v) args) dummy_loc], ty'

(* The index variables a scheme brings into scope. *)
let scheme_indices (_, _, ty) = num_vars_in_order [ty]

(* [outer]: the index variables of the enclosing definitions. *)
let rec abstract_expr ?(outer=[]) scope e =
  let go = abstract_expr ~outer scope in
  let clause (p, guards, e) =
    p, List.map (fun (a, b) -> go a, go b) guards, go e in
  match e with
  | Letrec (docu, (sch, b, prov), x, e1, e2, loc) ->
    let name = scope ^ "_" ^ x in
    (* A written local scheme stays as it is, as a written toplevel one does. *)
    let sch = match prov with
      | Written -> sch
      | Inferred ->
        abstract_scheme ~outer ~nested:(free_scheme_vars e1)
          ~toplevel:false ~name ~kind:"inv" sch in
    let inner = outer @ List.filter (fun v -> not (List.mem v outer))
        (scheme_indices sch) in
    Letrec (docu, (sch, b, prov), x, abstract_expr ~outer:inner name e1, go e2, loc)
  | Var _ | Num _ | String _ | AssertFalse _ | Hole _ -> e
  | NumAdd (a, b, loc) -> NumAdd (go a, go b, loc)
  | NumCoef (k, a, loc) -> NumCoef (k, go a, loc)
  | Cons (k, args, loc) -> Cons (k, List.map go args, loc)
  | App (a, b, loc) -> App (go a, go b, loc)
  | Lam (ann, cls, loc) -> Lam (ann, List.map clause cls, loc)
  | ExLam (k, cls, loc) -> ExLam (k, List.map clause cls, loc)
  (* The pattern stays the same value: the checker finds the package it
     opens by physical equality. *)
  | Letin (docu, p, a, b, loc) -> Letin (docu, p, go a, go b, loc)
  | RuntimeFailure (a, loc) -> RuntimeFailure (go a, loc)
  | AssertLeq (a, b, c, loc) -> AssertLeq (go a, go b, go c, loc)
  | AssertEqty (a, b, c, loc) -> AssertEqty (go a, go b, go c, loc)

(* A name for a pattern binding's own predicate: its variables. *)
let pat_name p =
  match List.rev (pat_vars [] p) with
  | [] -> "let"
  | xs -> String.concat "_" xs

(* The free variables of an expression: a parameter, a pattern variable or
   a local definition of the same name as a toplevel definition is not a
   use of it. *)
let rec refs acc e =
  let without bound fvs = List.filter (fun x -> not (List.mem x bound)) fvs in
  match e with
  | Var (x, _) -> x :: acc
  | Num _ | String _ | AssertFalse _ | Hole _ -> acc
  | NumAdd (a, b, _) | App (a, b, _) -> refs (refs acc a) b
  | Letrec (_, _, x, a, b, _) -> without [x] (refs (refs [] a) b) @ acc
  | Letin (_, p, a, b, _) -> refs acc a @ without (pat_vars [] p) (refs [] b)
  | NumCoef (_, a, _) | RuntimeFailure (a, _) -> refs acc a
  | Cons (_, args, _) -> List.fold_left refs acc args
  | Lam (_, cls, _) | ExLam (_, cls, _) ->
    List.fold_left (fun acc (p, guards, e) ->
        let inner = List.fold_left (fun acc (a, b) -> refs (refs acc a) b) (refs [] e) guards in
        without (pat_vars [] p) inner @ acc)
      acc cls
  | AssertLeq (a, b, c, _) | AssertEqty (a, b, c, _) -> refs (refs (refs acc a) b) c

(* Whether [x], defined at toplevel, is used by the items after it: up to
   the item that defines [x] again. A non-recursive redefinition's own body
   still sees the old [x]. *)
let rec used_later x = function
  | [] -> false
  | ILetRecVal (_, y, e, _, tests, _, _, _) :: later ->
    if y = x then false
    else List.mem x (List.fold_left refs (refs [] e) tests) || used_later x later
  | ILetVal (_, p, e, _, _, _, _, _) :: later ->
    List.mem x (refs [] e) || (not (List.mem x (pat_vars [] p)) && used_later x later)
  | IPrimVal (_, y, _, _, _) :: later -> y <> x && used_later x later
  | _ :: later -> used_later x later

(* A root has an entry: the original and the abstracted scheme, plus
   the lattice poset in scope where the root was defined. *)
type root = { root : string; orig : typ_scheme; abs : typ_scheme;
              loc : loc; root_lattice : LatticeDefs.poset }

let abstracted (_, phi, _) = List.exists Smt.is_pred_atom phi

(* A root's entry relates its inferred scheme, with the parameters of
   existential types rewritten as in the abstraction, to the abstracted
   one. *)
let root_of lattice used x (vs, phi, ty) abs loc =
  if used x || not (abstracted abs) then None
  else Some {root = x; orig = (vs, phi, rewrite_ex ty); abs; loc; root_lattice = lattice}

(* The constructor of an existential type whose parameters [rewrite_ex]
   replaces: the old parameters become equations with the terms of the
   use, over fresh copies of its variables. *)
let rewrite_ex_constr e phi c_args loc =
  match Hashtbl.find_opt ex_params e with
  | None -> phi, c_args
  | Some olds ->
    let us = List.filter_map num_var_of
        (List.filter is_num_typ (new_params olds)) in
    let ws, sb = Checker.renaming us in
    let olds = List.map (hvsubst_typ sb) olds in
    let eqs = List.concat (List.map2 (fun c o ->
        if is_num_typ c then [Eqty (c, o, loc)] else []) c_args olds) in
    phi @ eqs,
    List.filter (fun t -> not (is_num_typ t)) c_args @ List.map (fun v -> TVar v) ws

(* For each [Letin] pattern, map every variable in [Checker]'s [st.ren] to
   the binding site that introduced it, walking the original and abstracted
   expressions in lockstep. Keeping a [WScope] witness only when both maps
   agree on the binding site drops witnesses whose binder abstraction removed
   or re-bound to an enclosing scope. *)
let letin_binding_scopes orig_scope abs_scope orig_exprs abs_exprs =
  let next_id = ref 0 in
  let fresh_id () = incr next_id; !next_id in
  let bind id vars env =
    VarSet.fold (fun v env -> VarMap.add v id env) vars env in
  let acc = ref [] in
  let rec walk orig_ren abs_ren e_orig e_abs =
    match e_orig, e_abs with
    | Letin (_, p, e1, e2, _), Letin (_, _, a1, a2, _) ->
      acc := (p, (orig_ren, abs_ren)) :: !acc;
      walk orig_ren abs_ren e1 a1;
      walk orig_ren abs_ren e2 a2
    | Letrec (_, (osch, _, _), _, oe1, oe2, _),
      Letrec (_, (asch, _, _), _, ae1, ae2, _) ->
      let oouter, ovs_set =
        letrec_scope ~in_scope:(fun v -> VarMap.mem v orig_ren) osch in
      let aouter, avs_set =
        letrec_scope ~in_scope:(fun v -> VarMap.mem v abs_ren) asch in
      let outer_id = fresh_id () and own_id = fresh_id () in
      let orig_e2 = bind outer_id oouter orig_ren in
      let abs_e2 = bind outer_id aouter abs_ren in
      let orig_e1 = bind own_id ovs_set orig_e2 in
      let abs_e1 = bind own_id avs_set abs_e2 in
      walk orig_e1 abs_e1 oe1 ae1;
      walk orig_e2 abs_e2 oe2 ae2
    | (Var _ | Num _ | String _ | AssertFalse _ | Hole _), _ -> ()
    | NumAdd (a, b, _), NumAdd (a', b', _)
    | App (a, b, _), App (a', b', _) ->
      walk orig_ren abs_ren a a'; walk orig_ren abs_ren b b'
    | NumCoef (_, a, _), NumCoef (_, a', _)
    | RuntimeFailure (a, _), RuntimeFailure (a', _) ->
      walk orig_ren abs_ren a a'
    | Cons (_, args, _), Cons (_, args', _) ->
      List.iter2 (walk orig_ren abs_ren) args args'
    | Lam (_, cls, _), Lam (_, cls', _)
    | ExLam (_, cls, _), ExLam (_, cls', _) ->
      List.iter2 (fun (_, gs, e) (_, gs', e') ->
          walk orig_ren abs_ren e e';
          List.iter2 (fun (a, b) (a', b') ->
              walk orig_ren abs_ren a a'; walk orig_ren abs_ren b b') gs gs')
        cls cls'
    | AssertLeq (a, b, c, _), AssertLeq (a', b', c', _)
    | AssertEqty (a, b, c, _), AssertEqty (a', b', c', _) ->
      walk orig_ren abs_ren a a'; walk orig_ren abs_ren b b'; walk orig_ren abs_ren c c'
    | _ -> assert false in
  let top_id = fresh_id () in
  let orig_top = bind top_id orig_scope VarMap.empty in
  let abs_top = bind top_id abs_scope VarMap.empty in
  List.iter2 (fun (oe, is_top) ae ->
      let o_ren, a_ren =
        if is_top then orig_top, abs_top else VarMap.empty, VarMap.empty in
      walk o_ren a_ren oe ae) orig_exprs abs_exprs;
  !acc

(* Package witnesses refer to a scheme variable or an earlier opening.
   Abstraction can drop a scheme variable, change which binder a name
   resolves to, or change a package's parameters. In those cases the clauses
   leave its parameters existential. The index paths in constructor payloads
   survive generalization. *)
let abstract_choices (ovs, ophi, oty) (avs, aphi, aty) orig_e abs_e
    ?(orig_tests=[]) ?(abs_tests=[]) choices =
  let orig_scope = vars_of_list (Checker.closed_vars ovs ophi [oty]) in
  let abs_scope = vars_of_list (Checker.closed_vars avs aphi [aty]) in
  let scopes = letin_binding_scopes orig_scope abs_scope
      ((orig_e, true) :: List.map (fun t -> t, false) orig_tests)
      (abs_e :: abs_tests) in
  let packages = List.filter (fun (p, (witness, refs)) ->
      match witness, List.assq_opt p choices.opened, List.assq_opt p scopes with
      | WParams _, Some (Some i), Some (orig_ren, abs_ren)
        when not (Hashtbl.mem ex_params i) ->
        List.for_all (function
            | _, WScope v ->
              (match VarMap.find_opt v orig_ren, VarMap.find_opt v abs_ren with
               | Some id1, Some id2 -> id1 = id2
               | _ -> false)
            | _, WOpened _ -> true
            | _, WScheme _ -> false) refs
      | _ -> false) choices.packages in
  (* Numeric call witnesses can name variables eliminated during numeric
     abstraction, while order and lattice variables and constraints survive intact. *)
  let is_index_sort s = s = Order_sort || s = Lattice_sort in
  let keep_index_witnesses ~allow_scheme entries =
    List.filter (fun (_, (ws, refs)) ->
        ws <> [] &&
        List.for_all (fun {wvar; _} -> is_index_sort (var_sort wvar)) ws &&
        List.for_all (function
            | _, WScope v -> is_index_sort (var_sort v)
            | _, WOpened _ -> true
            | _, WScheme _ -> allow_scheme) refs) entries in
  let uses = keep_index_witnesses ~allow_scheme:true choices.uses in
  let definitions = keep_index_witnesses ~allow_scheme:false choices.definitions in
  {choices with packages; uses; definitions; views = []}

(** The program with its inferred numeric constraints abstracted, and the
    roots. Definitions and existential types marked [Written] came from the
    source and stay as they are; only those marked [Inferred] become
    predicates. *)
let abstract_program annot =
  reset ();
  let inferred_ex, fixed_tys, inferred_tys =
    List.fold_left (fun (inferred_ex, fixed, inferred) item ->
        match item with
        | IPrimVal (_, _, (_, _, ty), _, _) -> inferred_ex, ty :: fixed, inferred
        | IValConstr (_, Extype i, _, _, args, _, _, Inferred, _) ->
          i :: inferred_ex, args @ fixed, inferred
        | IValConstr (_, _, _, _, args, _, c_args, _, _) ->
          inferred_ex, args @ c_args @ fixed, inferred
        | ILetRecVal (_, _, e, (_, _, ty), tests, _, prov, _) ->
          let nested p = List.fold_left (expr_schemes p) (expr_schemes p [] e) tests in
          let fixed = nested Written @ fixed and inferred = nested Inferred @ inferred in
          (match prov with
           | Written -> inferred_ex, ty :: fixed, inferred
           | Inferred -> inferred_ex, fixed, ty :: inferred)
        | ILetVal (_, p, e, ((_, _, ty) as sch), schs, _, prov, _) ->
          let fixed = expr_schemes Written [] e @ fixed
          and inferred = expr_schemes Inferred [] e @ inferred in
          let schs = nonidentity_bound_schemes p sch schs in
          let tys = ty :: List.map (fun (_, (_, _, t)) -> t) schs in
          (match prov with
           | Written -> inferred_ex, tys @ fixed, inferred
           | Inferred -> inferred_ex, fixed, tys @ inferred)
        | IOrderDecl _ | ILatticeDecl _ | ITypConstr _ | IPrimTyp _ -> inferred_ex, fixed, inferred)
      ([], [], []) annot in
  plan_ex_params ~inferred_ex ~fixed_tys ~inferred_tys;
  let rec go lattice acc roots = function
    | [] -> List.rev acc, List.rev roots
    | item :: later ->
      let used x = used_later x later in
      let item_name, item_loc = annot_item_name_loc item in
      let lattice, item', item_roots =
        NumDefs.locate_size_limit item_name item_loc @@ fun () ->
        match item with
        | ILatticeDecl (_, chains, loc) ->
          let lattice = match LatticeDefs.extend_poset lattice chains with
            | Ok p -> p
            | Error msg -> raise (Report_toplevel (msg, Some loc)) in
          lattice, item, []
        | ILetRecVal (docu, x, e, sch, tests, elim, Written, loc) ->
          let e' = abstract_expr ~outer:(scheme_indices sch) x e
          and tests' = List.map (abstract_expr x) tests in
          lattice,
          ILetRecVal (docu, x, e', sch, tests',
                      abstract_choices sch sch e e' ~orig_tests:tests ~abs_tests:tests' elim,
                      Written, loc), []
        | ILetVal (docu, p, e, sch, schs, elim, Written, loc) ->
          let e' = abstract_expr ~outer:(scheme_indices sch) (pat_name p) e in
          lattice,
          ILetVal (docu, p, e', sch, schs, abstract_choices sch sch e e' elim, Written, loc), []
        | ILetRecVal (docu, x, e, sch, tests, elim, Inferred, loc) ->
          let abs = abstract_scheme ~nested:(free_scheme_vars e)
              ~toplevel:true ~name:x ~kind:"pre" sch in
          let e' = abstract_expr ~outer:(scheme_indices abs) x e
          and tests' = List.map (abstract_expr x) tests in
          lattice,
          ILetRecVal (docu, x, e', abs, tests',
                      abstract_choices sch abs e e' ~orig_tests:tests ~abs_tests:tests' elim,
                      Inferred, loc),
          Option.to_list (root_of lattice used x sch abs loc)
        | ILetVal (docu, (PVar (x, _) as p), e, sch, schs, elim, Inferred, loc) ->
          let abs = abstract_scheme ~nested:(free_scheme_vars e)
              ~toplevel:true ~name:x ~kind:"pre" sch in
          let schs = List.map (fun (y, s) -> y, if y = x then abs else s) schs in
          let e' = abstract_expr ~outer:(scheme_indices abs) x e in
          lattice,
          ILetVal (docu, p, e', abs, schs, abstract_choices sch abs e e' elim, Inferred, loc),
          Option.to_list (root_of lattice used x sch abs loc)
        | ILetVal (docu, p, e, sch, schs, elim, Inferred, loc) ->
          (* A pattern binding publishes a scheme for each variable: each is
             inferred, gets a predicate, and is a root when unused later.
             The definition's own scheme gets one too. *)
          let name = pat_name p in
          let abs = abstract_scheme ~nested:(free_scheme_vars e)
              ~toplevel:true ~name ~kind:"pre" sch in
          let published = List.map (fun (x, s) ->
              x, s, abstract_scheme ~toplevel:true ~name:x ~kind:"pre" s) schs in
          let e' = abstract_expr ~outer:(scheme_indices abs) name e in
          lattice,
          ILetVal (docu, p, e', abs,
                   List.map (fun (x, _, a) -> x, a) published,
                   abstract_choices sch abs e e' elim,
                   Inferred, loc),
          List.filter_map (fun (x, s, a) -> root_of lattice used x s a loc) published
        | IValConstr (docu, (Extype i as name), vs, phi, args, c_n, c_args, Inferred, loc) ->
          let phi, c_args = rewrite_ex_constr i phi c_args loc in
          let tbl = ref [] in
          let args' = List.map (generalize tbl) args in
          let c_args' = List.map (generalize tbl) c_args in
          let vs = Checker.closed_vars vs phi (args @ c_args) in
          let pos = num_vars_in_order (args' @ c_args') in
          let num_phi, rest = List.partition numeric_atom phi in
          if pos = [] && num_phi = [] then lattice, item, [] else
            let id = register ("post_" ^ string_of_int i) pos
                (answer_body pos num_phi !tbl)
                (describe ("Ex" ^ string_of_int i)
                   (List.fold_right (fun a t -> Fun (a, t)) args' (TCons (c_n, c_args'))) pos) in
            let keep = VarSet.union (fvs_typs (args' @ c_args')) (fvs_formula rest) in
            let vs' = List.filter (fun v -> VarSet.mem v keep) vs @ List.map snd !tbl in
            let phi' = rest @ [Smt.pred_atom id (List.map (fun v -> TVar v) pos) loc] in
            lattice, IValConstr (docu, name, vs', phi', args', c_n, c_args', Inferred, loc), []
        | ITypConstr (docu, (Extype i as name), _, inv, loc) when Hashtbl.mem ex_params i ->
          let sorts = List.map typ_sort (new_params (Hashtbl.find ex_params i)) in
          lattice, ITypConstr (docu, name, sorts, inv, loc), []
        | IOrderDecl _ | ITypConstr _ | IPrimTyp _ | IValConstr _ | IPrimVal _ -> lattice, item, [] in
      go lattice (item' :: acc) (List.rev_append item_roots roots) later in
  go LatticeDefs.empty_poset [] [] annot

(* The entry of a root: its inferred precondition, or with [Entry_any] only
   the non-numeric part of it, implies its predicate. *)
let entry_formula r =
  let (vs, phi, ty) = r.orig and (vs', phi', ty') = r.abs in
  let ws, sb = Checker.renaming (Checker.closed_vars vs phi [ty]) in
  (* Under [Entry_inferred], reuse [r.orig]'s binders as witnesses for retained
     binders in [r.abs] (such as a numeric-only binder kept for a nested scheme)
     so the entry rule stays an ordinary Horn clause instead of an existential
     head; only fresh variables introduced by [generalize] remain existential.
     Under [Entry_any], numeric premises are dropped so hidden binders must stay
     existentially quantified. *)
  let us, ub = match !entry with
    | Entry_inferred ->
      let extra = List.filter (fun v -> not (VarMap.mem v sb))
          (Checker.closed_vars vs' phi' [ty']) in
      let us, extra_sb = Checker.renaming extra in
      us, VarMap.union (fun _ v _ -> Some v) extra_sb sb
    | Entry_any | Entry_none ->
      Checker.renaming (Checker.closed_vars vs' phi' [ty']) in
  let prem = match !entry with
    | Entry_any -> List.filter (fun a -> not (numeric_atom a)) phi
    | Entry_inferred | Entry_none -> phi in
  let ctx = {Checker.item = "the entry of " ^ r.root; arm = None} in
  Checker.all ws
    (Checker.imp (hvsubst_formula sb prem)
       (Checker.ex us
          (Checker.leaves ctx "entry"
             (Eqty (hvsubst_typ ub ty', hvsubst_typ sb ty, r.loc)
              :: replace_loc r.loc (hvsubst_formula ub phi')))))

(** The constraint items of the abstracted program, with the entries. *)
(* Refuse nonlinear rational programs before abstraction or file creation so
   irrational real solutions cannot enter a Horn model. Integer-only nonlinear
   programs pass through and export with integer arithmetic. *)
let reject_nonlinear_rational annot =
  let fail loc msg =
    raise (Report_toplevel
             ("Horn: nonlinear rational arithmetic is not supported (" ^ msg ^ ")",
              Some loc)) in
  let check_term loc t =
    if NumDefs.is_nonlinear_rational_term t
    then fail loc (pr_to_str NumDefs.pr_term t) in
  let rec check_typ loc = function
    | TVar _ -> ()
    | Fun (a, b) -> check_typ loc a; check_typ loc b
    | TCons (_, args) -> List.iter (check_typ loc) args
    | Alien (Num_term t) -> check_term loc t
    | Alien (Order_term _ | Lattice_term _) -> () in
  let check_atom fallback_loc = function
    | A (Num_atom a) ->
      let loc =
        let lc = NumDefs.atom_loc a in
        if lc = dummy_loc then fallback_loc else lc in
      if NumDefs.is_nonlinear_rational_atom a then
        fail loc (pr_to_str NumDefs.pr_atom a)
    | Eqty (t1, t2, lc) ->
      let loc = if lc = dummy_loc then fallback_loc else lc in
      (match Terms.num_term_of t1, Terms.num_term_of t2 with
       | Some a, Some b ->
         if NumDefs.is_nonlinear_rational_diff a b then
           fail loc (pr_to_str NumDefs.pr_atom (NumDefs.Eq (a, b, loc)))
       | _ -> check_typ loc t1; check_typ loc t2)
    | PredVarU (_, t, lc) | NotEx (t, lc) ->
      check_typ (if lc = dummy_loc then fallback_loc else lc) t
    | PredVarB (_, t1, t2, lc) | RetType (t1, t2, lc) ->
      let loc = if lc = dummy_loc then fallback_loc else lc in
      check_typ loc t1; check_typ loc t2
    | CFalse _ | A (Order_atom _ | Lattice_atom _) -> () in
  let check_scheme loc (_, phi, ty) =
    List.iter (check_atom loc) phi;
    check_typ loc ty in
  let check_choices loc choices =
    List.iter (fun (_, (witness, _)) ->
        match witness with
        | WParams ts -> List.iter (check_typ loc) ts
        | WIfLt (a, b, yes, no) ->
          List.iter (check_term loc) [a; b; yes; no]) choices.packages in
  let rec check_expr = function
    | Letrec (_, (sch, _, _), _, e1, e2, loc) ->
      check_scheme loc sch; check_expr e1; check_expr e2
    | Var _ | Num _ | String _ | AssertFalse _ | Hole _ -> ()
    | NumAdd (a, b, _) | App (a, b, _) -> check_expr a; check_expr b
    | NumCoef (_, a, _) | RuntimeFailure (a, _) -> check_expr a
    | Cons (_, args, _) -> List.iter check_expr args
    | Lam (_, cls, _) | ExLam (_, cls, _) ->
      List.iter (fun (_, gs, e) ->
          List.iter (fun (a, b) -> check_expr a; check_expr b) gs;
          check_expr e) cls
    | Letin (_, _, a, b, _) -> check_expr a; check_expr b
    | AssertLeq (a, b, c, _) | AssertEqty (a, b, c, _) ->
      check_expr a; check_expr b; check_expr c in
  List.iter (fun item ->
      let name, loc = annot_item_name_loc item in
      NumDefs.locate_size_limit name loc @@ fun () ->
      match item with
      | IOrderDecl _ | ILatticeDecl _ | ITypConstr _ | IPrimTyp _ -> ()
      | IValConstr (_, _, _, phi, args, _, c_args, _, loc) ->
        List.iter (check_atom loc) phi;
        List.iter (check_typ loc) args;
        List.iter (check_typ loc) c_args
      | IPrimVal (_, _, sch, _, loc) -> check_scheme loc sch
      | ILetRecVal (_, _, e, sch, tests, choices, _, loc) ->
        check_scheme loc sch;
        check_choices loc choices;
        check_expr e;
        List.iter check_expr tests
      | ILetVal (_, _, e, sch, schs, choices, _, loc) ->
        check_scheme loc sch;
        List.iter (fun (_, s) -> check_scheme loc s) schs;
        check_choices loc choices;
        check_expr e) annot

let generate_with_lattice_located annot =
  reject_nonlinear_rational annot;
  (* Derive the same bounds as the checker before the constructor guards
     become predicates. The integer reading keeps these premises. *)
  let invariants =
    let saved = !Smt.int_mode in
    Smt.int_mode := false;
    Fun.protect ~finally:(fun () -> Smt.int_mode := saved)
      (fun () -> Checker.derive_invariants ~locate_limit:NumDefs.locate_size_limit annot) in
  let annot', roots = abstract_program annot in
  let saved = !Checker.inhabited_obligations in
  Checker.inhabited_obligations := false;
  let items = Fun.protect
      ~finally:(fun () -> Checker.inhabited_obligations := saved)
      (fun () ->
         Checker.generate_with_lattice_located
           ~locate_limit:NumDefs.locate_size_limit ~invariants ~values:false annot') in
  let items = List.map (fun (x, f, lat, loc) -> x, x, f, lat, loc) items in
  let entries = match !entry with
    | Entry_none -> []
    | Entry_inferred | Entry_any ->
      List.map (fun r -> "the entry of " ^ r.root, r.root, entry_formula r, r.root_lattice, r.loc) roots in
  items @ entries, roots, Checker.annotated_sorts annot'

let generate_with_lattice annot =
  let items, roots, lookup = generate_with_lattice_located annot in
  List.map (fun (label, _, f, lat, _) -> label, f, lat) items, roots, lookup

let generate annot =
  let items, roots, lookup = generate_with_lattice annot in
  List.map (fun (x, f, _) -> x, f) items, roots, lookup

(** {2 Clauses} *)

type kind =
  | Rule                (* a predicate application in the head *)
  | Query               (* false in the head *)
  | Existential         (* a predicate application under an existential *)
  | Quantified_query    (* a quantified constraint in the body *)

type clause = { kind : kind; vars : var_name list; text : string;
                ob : Checker.obligation; lattice : LatticeDefs.poset;
                item : string; loc : loc }

(* An equation that no substitution satisfies: the premise is false. *)
let clash = function
  | Eqty (t1, t2, _) ->
    (match t1, t2 with
     | TCons (f, a), TCons (g, b) -> f <> g || List.length a <> List.length b
     | Fun _, TCons _ | TCons _, Fun _ -> true
     | TVar v, t | t, TVar v ->
       var_sort v = Type_sort && t <> TVar v && VarSet.mem v (fvs_typ t)
     | _ -> false)
  | CFalse _ -> true
  | _ -> false

let rec has_pred = function
  | Checker.Atoms ls -> List.exists (fun l -> Smt.is_pred_atom l.Checker.atom) ls
  | Checker.Conj fs -> List.exists has_pred fs
  | Checker.Imp (_, f) | Checker.All (_, f)
  | Checker.Ex (_, f) | Checker.SatEx (_, f) -> has_pred f

(* The top-level conjuncts of a conclusion: its atoms and the rest. *)
let rec conjuncts (ls, rest) = function
  | Checker.Atoms l -> ls @ l, rest
  | Checker.Conj fs -> List.fold_left conjuncts (ls, rest) fs
  | f -> ls, rest @ [f]

let free_vars prems goal =
  VarSet.elements (VarSet.union (fvs_formula prems) (Checker.fvs_f goal))

(* A head applies the predicate to distinct variables; a term or a repeated
   variable moves into the body as an equation. *)
let normalize_head atom =
  match atom with
  | PredVarU (id, TCons (c, args), loc) ->
    let used = ref VarSet.empty and eqs = ref [] in
    let sorts = match Hashtbl.find_opt Smt.predicates id with
      | Some (_, sorts) -> sorts
      | None -> List.map typ_sort args in
    let args = List.map2 (fun sort t ->
        match num_var_of t with
        | Some v when var_sort v = sort && not (VarSet.mem v !used) ->
          used := VarSet.add v !used; TVar v
        | _ ->
          let v = Checker.fresh sort in
          used := VarSet.add v !used;
          eqs := !eqs @ [Eqty (TVar v, t, loc)];
          TVar v) sorts args in
    PredVarU (id, TCons (c, args), loc), !eqs
  | _ -> assert false

let clause ~lattice kind prems goal_text goal ob =
  let vars = free_vars prems goal in
  let body = Smt.formula prems in
  let needs_cex =
    !Smt.horn_lattice_mode
    && LatticeDefs.poset_const_count lattice > 0
    && (Smt.mentions_lattice_constant body
        || Smt.mentions_lattice_constant goal_text) in
  let body =
    if not needs_cex then body else
    match Smt.lattice_cex_axioms lattice with
    | [] -> body
    | ax ->
      if body = "true" then Smt.conj ax
      else Smt.conj (body :: ax) in
  let text = match kind with
    | Rule | Existential -> "(=> " ^ body ^ " " ^ goal_text ^ ")"
    | Query | Quantified_query ->
      "(=> (and " ^ body ^ " (not " ^ goal_text ^ ")) false)" in
  let text =
    if needs_cex then
      let var_bs = List.map (fun v ->
          "(" ^ Smt.var_sym v ^ " " ^ Smt.smt_sort (var_sort v) ^ ")") vars in
      let all_bs = var_bs @ Smt.lattice_cex_binders lattice in
      if all_bs = [] then text
      else "(forall (" ^ String.concat " " all_bs ^ ") " ^ text ^ ")"
    else Smt.forall vars text in
  {kind; vars; text; ob; lattice; item = ""; loc = dummy_loc}

(* Under [∀vs. prem ⟹ f], an equation of [prem] that binds a variable of
   [vs] substitutes it; a premise that no substitution satisfies makes the
   implication true. Both steps preserve equivalence. *)
let rec eliminate_premises f =
  match f with
  | Checker.All (vs, Checker.Imp (prem, body)) ->
    let flex, sb, prem = Checker.one_point (vars_of_list vs) (List.map Checker.mk_leaf prem) in
    let body, restored_vs, restored_eqs = Checker.subst_f_pruning sb body in
    let flex = VarSet.union flex restored_vs in
    let prem = restored_eqs @ List.map (fun l -> l.Checker.atom) prem in
    if List.exists clash prem then Checker.Conj [] else
      Checker.all (List.filter (fun v -> VarSet.mem v flex) vs)
        (Checker.imp prem (eliminate_premises body))
  | Checker.All (vs, g) -> Checker.All (vs, eliminate_premises g)
  | Checker.Imp (prem, g) ->
    (* No variable to bind, but equations between constructor terms still
       decompose, and identities drop. *)
    let _, _, prem = Checker.one_point VarSet.empty (List.map Checker.mk_leaf prem) in
    let prem = List.map (fun l -> l.Checker.atom) prem in
    if List.exists clash prem then Checker.Conj [] else
      Checker.imp prem (eliminate_premises g)
  | Checker.Ex (vs, g) -> Checker.Ex (vs, eliminate_premises g)
  | Checker.SatEx (vs, g) -> Checker.SatEx (vs, eliminate_premises g)
  | Checker.Conj fs -> Checker.Conj (List.map eliminate_premises fs)
  | Checker.Atoms _ -> f

let rec bound_vars = function
  | Checker.Atoms _ -> VarSet.empty
  | Checker.Conj fs ->
    List.fold_left (fun acc f -> VarSet.union acc (bound_vars f)) VarSet.empty fs
  | Checker.Imp (_, f) -> bound_vars f
  | Checker.All (vs, f) | Checker.Ex (vs, f) | Checker.SatEx (vs, f) ->
    add_vars vs (bound_vars f)

let rec premise_vars = function
  | Checker.Atoms _ -> VarSet.empty
  | Checker.Conj fs ->
    List.fold_left (fun acc f -> VarSet.union acc (premise_vars f)) VarSet.empty fs
  | Checker.Imp (p, f) -> VarSet.union (fvs_formula p) (premise_vars f)
  | Checker.All (_, f) | Checker.Ex (_, f) | Checker.SatEx (_, f) -> premise_vars f

(* An existential type variable that occurs only in conclusions [v = τ],
   with the same [τ] each time and [τ] in its scope, has the witness [τ]:
   any witness makes those conclusions equations, and [τ] makes them true.
   This also preserves equivalence. *)
let rec witness_types f =
  match f with
  | (Checker.Ex (vs, body) | Checker.SatEx (vs, body)) as ef ->
    let sat = match ef with Checker.SatEx _ -> true | _ -> false in
    let body = witness_types body in
    let inner = bound_vars body and in_prems = premise_vars body in
    let leaves = Checker.leaves_of body in
    let witness v =
      if var_sort v <> Type_sort || VarSet.mem v in_prems then None else
        let sides = List.map (fun l ->
            match l.Checker.atom with
            | Eqty (TVar u, t, _) when u = v -> Some t
            | Eqty (t, TVar u, _) when u = v -> Some t
            | a -> if VarSet.mem v (fvs_atom a) then Some (TVar v) else None)
            leaves in
        match List.sort_uniq compare (List.filter_map Fun.id sides) with
        | [t] when t <> TVar v
                   && VarSet.is_empty (VarSet.inter (fvs_typ t) (add_vars vs inner)) ->
          Some t
        | _ -> None in
    let sb = List.fold_left (fun sb v ->
        match witness v with
        | Some t -> VarMap.add v (t, dummy_loc) sb
        | None -> sb) VarMap.empty vs in
    if VarMap.is_empty sb then
      (if sat then Checker.SatEx (vs, body) else Checker.Ex (vs, body))
    else
      let wrap = if sat then Checker.sat_ex else Checker.ex in
      wrap (List.filter (fun v -> not (VarMap.mem v sb)) vs)
        (Checker.subst_f sb body)
  | Checker.All (vs, g) -> Checker.All (vs, witness_types g)
  | Checker.Imp (p, g) -> Checker.Imp (p, witness_types g)
  | Checker.Conj fs -> Checker.Conj (List.map witness_types fs)
  | Checker.Atoms _ -> f

(* A conclusion equating constructor terms is the equations of their
   arguments; a numeric equation whose polynomial difference vanishes
   holds, while an oversized structural integer product stays for SMT.
   Without decomposing constructor terms, [Num (n + -1 + 1) = Num n]
   would bring the type datatype into a numeric problem. *)
let rec decompose atom =
  match atom with
  | Eqty (t1, t2, loc) ->
    (match t1, t2 with
     | _ when t1 = t2 -> []
     | TCons (f, a1), TCons (g, a2) when f = g && List.length a1 = List.length a2 ->
       List.concat (List.map2 (fun x y -> decompose (Eqty (x, y, loc))) a1 a2)
     | Fun (a1, r1), Fun (a2, r2) ->
       decompose (Eqty (a1, a2, loc)) @ decompose (Eqty (r1, r2, loc))
     | _ ->
       match Terms.num_term_of t1, Terms.num_term_of t2 with
       | Some x, Some y ->
         (match Checker.Lin.diff x y with
          | Some form when Checker.Lin.is_zero form -> []
          | Some _ | None -> [atom])
       | _ -> [atom])
  | _ -> [atom]

(* A predicate application in a premise also takes distinct variables. *)
let normalize_body =
  List.concat_map (fun a ->
      if Smt.is_pred_atom a then
        let a, eqs = normalize_head a in a :: eqs
      else [a])

let rec clauses_of_obligation ?(lattice = LatticeDefs.empty_poset) (ob : Checker.obligation) =
  let all = VarSet.union (vars_of_list ob.univ)
      (VarSet.union (fvs_formula ob.prems) (Checker.fvs_f ob.goal)) in
  (* Every variable of an obligation is universal: equations in the
     premise substitute, and decompose between constructor terms. *)
  let _, sb, prems = Checker.one_point all (List.map Checker.mk_leaf ob.prems) in
  let goal, _, restored_eqs = Checker.subst_f_pruning sb ob.goal in
  let prems = restored_eqs @ List.map (fun l -> l.Checker.atom) prems in
  if List.exists clash prems then [] else
  let goal = Checker.simplify
      (witness_types (eliminate_premises goal)) in
  let ls, rest = conjuncts ([], []) goal in
  (* The steps above can expose implications and universals: split them
     into obligations of their own. *)
  if List.exists (function Checker.Imp _ | Checker.All _ -> true | _ -> false) rest
  then List.concat_map (clauses_of_obligation ~lattice) (Checker.split [] prems [] goal) else
  let pred_ls, cons_ls =
    List.partition (fun l -> Smt.is_pred_atom l.Checker.atom) ls in
  let cons_ls = List.concat_map (fun l ->
      List.map (fun atom -> {l with Checker.atom}) (decompose l.Checker.atom)) cons_ls in
  let mk_ob prems goal = {Checker.univ = []; prems; goal} in
  (* A head that is among the premises holds: a non-recursive definition
     publishes the scheme it was checked with. *)
  let pred_ls = List.filter (fun l -> not (List.mem l.Checker.atom prems)) pred_ls in
  let prems = normalize_body prems in
  let rules = List.map (fun l ->
      let head, eqs = normalize_head l.Checker.atom in
      let prems = prems @ eqs in
      let goal = Checker.Atoms [{l with Checker.atom = head}] in
      clause ~lattice Rule prems (Smt.atom head) goal (mk_ob prems goal)) pred_ls in
  let query = match cons_ls with
    | [] -> []
    | _ ->
      let goal = Checker.Atoms cons_ls in
      [clause ~lattice Query prems (Checker.smt_of goal) goal (mk_ob prems goal)] in
  (* That some instance of a predicate exists, [∃vs. P(vs)], is the
     inhabitation requirement the export turns off in the checker
     ([Checker.inhabited_obligations]); a published scheme that does not
     mention the definition's indices asks it too ([Checker.Bound_scheme]).
     Real call and entry obligations are never dropped, even when a predicate's
     only parameters are hidden binders. Entries are what keep a predicate from
     being vacuously false. *)
  let inhabitation = function
    | (Checker.Ex (vs, Checker.Atoms [{Checker.atom = PredVarU (id, TCons (c, args), _);
                                       kind = Checker.Inhabitation | Checker.Bound_scheme; _}])
      | Checker.SatEx (vs, Checker.Atoms [{Checker.atom = PredVarU (id, TCons (c, args), _);
                                           kind = Checker.Inhabitation | Checker.Bound_scheme; _}]))
      when id >= 0 && c = tuple ->
      (* The arguments are distinct bound variables: nothing relates them.
         [∃n. P (n, -n)] is a real requirement, not this. *)
      let vars = List.filter_map num_var_of args in
      List.length vars = List.length args
      && List.length (List.sort_uniq compare vars) = List.length vars
      && List.for_all (fun v -> List.mem v vs) vars
    | _ -> false in
  let quantified = List.filter_map (fun f ->
      if inhabitation f then None else
      let kind = if has_pred f then Existential else Quantified_query in
      Some (clause ~lattice kind prems (Checker.smt_of f) f (mk_ob prems f))) rest in
  rules @ query @ quantified

(** {2 Output} *)

let count kind cls = List.length (List.filter (fun c -> c.kind = kind) cls)

(* Whether the clauses need the type and order datatypes: read off the text
   they print, so it cannot drift from what the printer emits. *)
let uses_datatypes cls = List.exists (fun c -> Smt.mentions_datatypes c.text) cls

let clause_is_nonlinear c =
  List.exists Checker.atom_has_nonlinear c.ob.prems
  || Checker.f_has_nonlinear c.ob.goal

let pr_header ppf ?nonlinear ~source ~roots cls =
  let p fmt = Format.fprintf ppf fmt in
  p "; Constrained Horn clauses exported by InvarGenT from %s.@\n" source;
  p "; Type shapes come from InvarGenT's answer; its numeric constraints are@\n";
  p "; the unknown predicates below.@\n";
  List.iter (fun pr -> p "; %s: %s@\n" pr.name pr.what) !preds;
  p "; Entries (-horn_entry %s): %s@\n" (entry_name ())
    (match roots, !entry with
     | _, Entry_none | [], _ -> "none"
     | _ -> String.concat ", " (List.map (fun r -> r.root) roots));
  p "; Clauses: %d rules, %d queries.@\n" (count Rule cls) (count Query cls);
  p "; Existential heads: %d.@\n" (count Existential cls);
  p "; Quantified bodies: %d.@\n" (count Quantified_query cls);
  if !Smt.int_mode then
    p "; Numbers: Int (-horn_int). Coefficients are scaled to integers. Where@\n\
       ; the export solved an equation such as 2 n = k for n, these clauses do@\n\
       ; not require the solution to be an integer.@\n"
  else p "; Numbers: Int and Real, according to index sorts.@\n";
  let is_nonlinear = match nonlinear with
    | Some b -> b
    | None -> List.exists clause_is_nonlinear cls in
  if is_nonlinear then
    p "; Arithmetic: nonlinear.@\n"

(** The clauses of a program, and its roots. Each clause carries the
    lattice poset in scope where its item was declared. *)
let clauses annot =
  let final_lattice = lattice_of_annot_items annot in
  let k_max = LatticeDefs.poset_const_count final_lattice in
  let items, roots, lookup = generate_with_lattice_located annot in
  let per_item = List.map (fun (label, loc_name, f, lat, loc) ->
      loc_name, loc, lat,
      NumDefs.locate_size_limit loc_name loc (fun () ->
          Checker.obligations_of [label, f])) items in
  let ctors =
    Checker.collect_constructors_grouped ~lookup
      (List.map (fun (loc_name, loc, _, obs) ->
           NumDefs.locate_size_limit loc_name loc, obs) per_item) in
  let clauses = Smt.with_types ctors (fun () ->
      List.concat_map (fun (loc_name, loc, lat, obs) ->
          let k_clause = LatticeDefs.poset_const_count lat in
          Smt.with_horn_lattice_scope ~k_clause ~k_max (fun () ->
              NumDefs.locate_size_limit loc_name loc (fun () ->
                  List.map (fun c -> {c with item = loc_name; loc})
                    (List.concat_map (clauses_of_obligation ~lattice:lat) obs))))
        per_item) in
  clauses, roots, lookup

(** Publishes the exported Horn clauses to [!output_file] through
    {!Aux.write_file_atomically} with [~allow_in_place_regular:false]: absent
    paths and regular files publish via a temporary sibling rename, genuine
    stream destinations (such as a FIFO or [/dev/null]) stream in place, and
    symbolic links to regular files or regular files in directories that refuse
    sibling creation fail with [Sys_error] before opening the destination. *)
let export ~source annot =
  with_mode @@ fun () ->
  let order = order_of_annot_items annot in
  let lattice = lattice_of_annot_items annot in
  let k_max = LatticeDefs.poset_const_count lattice in
  let cls, roots, lookup = Smt.with_horn_lattice (fun () -> clauses annot) in
  let nonlinear =
    List.exists (fun c ->
        NumDefs.locate_size_limit c.item c.loc (fun () -> clause_is_nonlinear c))
      cls in
  let needs_datatypes = uses_datatypes cls in
  let export_ctors =
    if not needs_datatypes then []
    else
      Checker.collect_constructors_grouped ~lookup
        (List.map (fun c -> NumDefs.locate_size_limit c.item c.loc, [c.ob]) cls) in
  let horn_scopes =
    List.filter_map (fun c ->
        let ks = LatticeDefs.poset_const_count c.lattice in
        if ks < k_max then Some ks else None) cls
    |> List.sort_uniq compare in
  Aux.write_file_atomically ~allow_in_place_regular:false !output_file (fun ppf () ->
      pr_header ppf ~nonlinear ~source ~roots cls;
      Format.fprintf ppf "(set-logic HORN)@\n";
      if needs_datatypes then
        Format.fprintf ppf "%s@\n"
          (Smt.declare_types ~order ~lattice ~horn:true ~horn_scopes export_ctors);
      List.iter (fun pr ->
          Format.fprintf ppf "(declare-fun %s (%s) Bool)@\n" (Smt.pred_sym pr.id)
            (String.concat " " (List.map (fun v -> Smt.smt_sort (var_sort v)) pr.params))) !preds;
      List.iter (fun c -> Format.fprintf ppf "(assert %s)@\n" c.text) cls;
      Format.fprintf ppf "(check-sat)") ();
  Format.printf "InvarGenT: Generated file %s (%d rules, %d queries, \
                 %d existential heads, %d quantified bodies)@\n%!"
    !output_file (count Rule cls) (count Query cls)
    (count Existential cls) (count Quantified_query cls)

(** {2 Checking a solution} *)

let definitions_named text =
  match SmtDecls.define_funs_named text with
  | Ok defs -> defs
  | Error msg -> failwith ("Horn: " ^ msg ^ " in the model")

(* The [define-fun] commands in a solver's output, as written. *)
let definitions text = List.map snd (definitions_named text)

let read_file fname =
  let ch = open_in_bin fname in
  Fun.protect ~finally:(fun () -> close_in ch)
    (fun () -> really_input_string ch (in_channel_length ch))

(** Check a solution of the exported clauses, given as the [define-fun]
    commands of a solver's model, with the checker's solver. By default the
    obligations are the exported clauses; with [~full] they are the
    checker's obligations for the abstracted program and its entries,
    before the export's eliminations, which the solver decides only for
    small programs. The checker uses parsed facts for the predicates
    each obligation references, including their helper dependencies.
    Raises [Checker.Rejected] when an obligation fails. *)
let check_model ?(full=false) annot =
  with_mode @@ fun () ->
  let defs = definitions_named (read_file !model_file) in
  let items, lookup =
    if full then
      let items, _, lookup = generate_with_lattice annot in items, lookup
    else
      let cls, _, lookup = clauses annot in
      List.mapi (fun i c ->
          "clause " ^ string_of_int (i + 1),
          Checker.all c.vars (Checker.imp c.ob.prems c.ob.goal),
          c.lattice) cls, lookup in
  let defs = List.filter (fun (name, _) ->
      match name with
      | Some n -> not (Smt.datatype_symbol n || Smt.datatype_symbol ("|" ^ n ^ "|"))
      | None -> true) defs in
  let names = List.filter_map fst defs in
  let defs = List.map snd defs in
  List.iter (fun pr ->
      if not (List.mem (Smt.escape pr.name) names) then
        raise (Report_toplevel
                 ("Horn: the model in " ^ !model_file ^ " does not define "
                  ^ pr.name, None))) !preds;
  let order = order_of_annot_items annot in
  Checker.check_items_by_lattice ~order ~lookup ~declarations:defs items;
  Format.printf "InvarGenT: The solution in %s passes the checker (%d predicates)@\n%!"
    !model_file (List.length !preds)

(** Check that InvarGenT's own answer solves the exported clauses: the
    export asks no more than the problem InvarGenT solved. Raises
    [Checker.Rejected] when a clause fails. *)
let check_answer annot =
  with_mode @@ fun () ->
  let order = order_of_annot_items annot in
  let cls, _, lookup = clauses annot in
  let defs = List.map (fun pr ->
      "(define-fun " ^ Smt.pred_sym pr.id ^ " "
      ^ Smt.binders pr.params ^ " Bool " ^ pr.answer ^ ")") !preds in
  let items = List.mapi (fun i c ->
      "clause " ^ string_of_int (i + 1),
      Checker.all c.vars (Checker.imp c.ob.prems c.ob.goal),
      c.lattice) cls in
  Checker.check_items_by_lattice ~order ~lookup ~declarations:defs items;
  Format.printf "InvarGenT: The inferred answer solves the exported clauses \
                 (%d predicates)@\n%!" (List.length !preds)
