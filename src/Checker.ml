(** An independent checker of inferred types.

    The checker regenerates the typing constraint of the annotated program
    that [Infer.infer_prog] returns, using its own generator for the plain
    typing rules. It shares neither the constraint generator nor the solver
    of inference: every obligation goes to an external SMT solver.

    The annotated program supplies the scheme of every [let rec], the
    definitions of the existential types, the package each [let ... in]
    opens, and every arm the search erased, as [assert false]. An erased
    arm thus yields an obligation that its premises are contradictory.

    The annotated program also carries the search's witnesses for some
    existential variables: the parameters of a package that a [let ... in]
    opens, and the hidden indices of a scheme at a use. The checker builds
    the definition of each witnessed variable itself and checks the
    obligation with it. It does not trust a witness: a wrong one fails like
    any other conclusion.

    Other existential variables are eliminated before solving only by the
    one-point rule: an equation [x = t] in the conjunction that binds [x]
    substitutes [t] for [x]. Equations between constructor terms are first
    decomposed. Both steps preserve equivalence, so the checker searches
    for no witness: the solver receives the remaining quantifiers in
    program order. A closed existential is decided as the satisfiability
    of its body.

    One rule goes beyond the plain typing rules. Every value of a datatype
    satisfies an invariant of its indices, which the checker derives from
    the program's constructors with its own solver (see [derive_invariants]).
    The argument of a function whose type a scheme gives, and every variable
    its pattern binds, is such a value, so the invariant of its type is a
    premise of the clause. The scheme quantifies the indices universally,
    so no choice of the solver can falsify the premise. Nowhere else is the
    invariant assumed: not at a variable, so not for a recursive value
    inside its own definition. Where a value is built, the plain rules
    check the constructor's guard, and the derivation has shown once that
    the guard gives the invariant. A definition whose obligations hold
    without the rule is checked as before; only a definition that fails is
    checked again with it.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2026
*)
open Defs
open Terms

(** {2 Settings} *)

let enabled = ref true
let solver_command = ref "z3 -in"
(* The [qe] tactic does not count resources at the same pace in every
   phase, so a time limit bounds it as well. *)
let timeout_ms = ref 10000
(* The base of the solver's resource limits per obligation. The limits give
   the same verdict on every machine; for z3 one million units is a few
   seconds of quantifier elimination on a recent desktop processor. *)
let rlimit = ref 1_000_000
let verbose = ref false
let log_file = ref ""
(* Numbers are native integers: a guard compares integers. *)
(* Require that some instance of every definition's scheme satisfies its
   constraint. The Horn export turns this off: over an unknown predicate
   the requirement is an existential head. *)
let inhabited_obligations = ref true
(* Treat every goal as quantified: the declarations sent before the
   obligations (a Horn solver's model) may contain quantifiers. *)
let quantified_declarations = ref false

(** The checker does not accept the program. [refuted] says that some
    obligation has a counterexample; otherwise the solver could only not
    decide them. *)
exception Rejected of { msg : string; loc : loc; refuted : bool }

(** {2 Obligations} *)

(* Where a conclusion comes from: the definition or test, and the
   innermost match arm. *)
type ctx = { item : string; arm : loc option }

type leaf = { atom : atom; ctx : ctx; what : string }

type f =
  | Atoms of leaf list
  | Conj of f list
  | Imp of formula * f
  | All of var_name list * f
  | Ex of var_name list * f
  | SatEx of var_name list * f

let fresh_id = ref 0
let fresh sort =
  incr fresh_id;
  VNam (sort, "%" ^ string_of_int !fresh_id)
(* A fresh copy of a variable keeps its name, for messages. *)
let freshen v =
  incr fresh_id;
  let base = match v with
    | VNam (_, n) ->
      (match String.index_opt n '%' with Some i -> String.sub n 0 i | None -> n)
    | VId _ -> "" in
  VNam (var_sort v, base ^ "%" ^ string_of_int !fresh_id)

let conj = function [f] -> f | fs -> Conj fs
let ex vs f = if vs = [] then f else Ex (vs, f)
let sat_ex vs f = match f with Conj [] | Atoms [] -> Conj [] | _ -> SatEx (vs, f)
let all vs f = if vs = [] then f else All (vs, f)
let imp prem f =
  match prem, f with
  | [], f -> f
  | _, (Conj [] | Atoms []) -> Conj []
  | _ -> Imp (prem, f)
let leaves ctx what atoms = Atoms (List.map (fun atom -> {atom; ctx; what}) atoms)

let num_typ term = TCons (integertype, [Alien (Num_term term)])
let num_var v = TCons (integertype, [TVar v])
let lin v = NumDefs.Lin (1, 1, v)
let bool_typ = TCons (booltype, [])

let renaming vs =
  let ws = List.map freshen vs in
  ws, varmap_of_assoc (List.combine vs ws)

(* A scheme from a declaration or a toplevel definition is closed: all its
   variables are instantiated. *)
let closed_vars vs phi tys =
  VarSet.elements
    (add_vars vs (VarSet.union (fvs_formula phi) (fvs_typs tys)))

let close (vs, phi, ty) = closed_vars vs phi [ty], phi, ty

(* Only the listed variables of a scheme are generalized: the free ones
   belong to the enclosing scope. *)
let instantiate (vs, phi, ty) =
  let ws, sb = renaming vs in
  ws, hvsubst_formula sb phi, hvsubst_typ sb ty

(** {2 The plain typing rules} *)

type constructor = var_name list * formula * typ list * cns_name * typ list

(** {2 Datatype invariants}

    A family is a datatype with a numeric parameter and at least one
    constructor. Its invariant is a list of bounds [s ≤ t] between zero and
    its numeric parameters, written as pairs of parameter positions, where
    [None] stands for zero. [derive_invariants] below computes it. *)
type bound = int option * int option
type invariants = (cns_name * bound list) list

let num_term_of = function
  | Alien (Num_term t) -> Some t
  | TVar v when is_numeric_sort (var_sort v) -> Some (lin v)
  | _ -> None

let order_term_of = function
  | Alien (Order_term t) -> Some t
  | TVar v when var_sort v = Order_sort -> Some (OrderDefs.OVar v)
  | _ -> None

let typ_of_order = function
  | OrderDefs.OVar v -> TVar v
  | c -> Alien (Order_term c)

let lattice_term_of = function
  | Alien (Lattice_term t) -> Some t
  | TVar v when var_sort v = Lattice_sort -> Some (LatticeDefs.LVar v)
  | _ -> None

let typ_of_lattice = function
  | LatticeDefs.LVar v -> TVar v
  | t -> Alien (Lattice_term t)

let bound_atom args loc (l, r) =
  let term = function
    | None -> Some (NumDefs.Cst (0, 1))
    | Some i -> try num_term_of (List.nth args i) with Failure _ -> None in
  match term l, term r with
  | Some a, Some b -> Some (A (Num_atom (NumDefs.Leq (a, b, loc))))
  | _ -> None

(* What every value of type [t] satisfies: the invariant of its datatype at
   its indices. A type variable, a function or a tuple gives nothing. *)
let value_facts (invs : invariants) loc t =
  match t with
  | TCons ((CNam _ as d), args) ->
    (match List.assoc_opt d invs with
     | Some bounds -> List.filter_map (bound_atom args loc) bounds
     | None -> [])
  | _ -> []

type state = {
  order : OrderDefs.poset;
  lattice : LatticeDefs.poset;
  constructors : (cns_name, constructor) Hashtbl.t;
  lookup : cns_name -> sort list option;
  (* Annotation variable names in scope, mapped to checker variables. *)
  ren : var_name VarMap.t;
  (* The search's choices in this definition. *)
  choices : choices;
  (* What the packages opened so far bind: the pattern of the opening, and
     the program variables with their types. *)
  opened_envs : (pat * (string * typ) list) list;
  ctx : ctx;
  (* The index bounds derived from datatype constructors. *)
  invariants : invariants;
  (* The expected type is the type of a definition's scheme, or a part of it
     reached along its arrows: its variables are universally quantified. *)
  chain : bool;
  (* The variables in scope that a local [let rec] chose as witnesses. *)
  witnessed : VarSet.t;
  (* Set when this item assumes an invariant. *)
  assumed : bool ref;
}

let rejection_message ~refuted detail =
  Printf.sprintf "Checker: [%s] %s"
    (if refuted then "refuted" else "undecided") detail

let reject detail loc =
  raise (Rejected {msg = rejection_message ~refuted:true detail; loc; refuted = true})

(** {2 The search's witnesses}

    A witness defines a variable that the typing rules leave existential.
    The checker resolves its placeholders and builds the definition, an
    equation or [Opti (u - v, -u - v)] for [v = |u|]. Both have exactly one
    solution for every value of the other variables, so [∀v. D(v) ⟹ Q]
    implies [∃v. Q]. A conditional package parameter uses the same rule
    with an SMT [ite] over the indices in scope at the call. A wrong
    witness makes the conclusion fail. *)

let malformed what loc =
  reject ("the search's witness " ^ what ^ " is malformed") loc

(* The variable at a path in a type: an argument index at each step. *)
let rec var_at_path t path =
  match t, path with
  | TVar v, [] -> Some v
  | Alien (Num_term (NumDefs.Lin (1, 1, v))), [] -> Some v
  | Alien (Order_term (OrderDefs.OVar v)), [] -> Some v
  | Alien (Lattice_term (LatticeDefs.LVar v)), [] -> Some v
  | TCons (_, args), i :: path when i >= 0 && i < List.length args ->
    var_at_path (List.nth args i) path
  | Fun (a, _), 0 :: path -> var_at_path a path
  | Fun (_, r), 1 :: path -> var_at_path r path
  | _ -> None

(* The checker variable each placeholder stands for. [scheme] renames the
   variables of an instantiated scheme that a witness may mention. *)
let resolve_refs st ~scheme what loc (refs : wrefs) =
  List.fold_left (fun sb (ph, r) ->
      let v = match r with
        | WScheme v -> VarMap.find_opt v scheme
        | WScope v -> VarMap.find_opt v st.ren
        | WOpened (p, x, path) ->
          (match List.assq_opt p st.opened_envs with
           | None -> None
           | Some penv ->
             (match List.assoc_opt x penv with
              | None -> None
              | Some t -> var_at_path t path)) in
      match v with
      | Some v when var_sort v = var_sort ph -> VarMap.add ph v sb
      | _ -> malformed what loc) VarMap.empty refs

(* The definitions of the witnessed variables of an instance of [sch] at
   the use of [x] at [loc]: the variables, and the premises defining them.
   A definition may mention the instance's parameters, the variables
   defined before it, and variables in scope. *)
let instance_witnesses st x loc (vs, _, ty) sb =
  (* In integer mode a definition with a fractional coefficient can have no
     solution, which would make its premise vacuous. *)
  let integral {wdef; _} = match wdef with
    | WEq t -> (match num_term_of t with Some n -> Smt.integral n | None -> true)
    | WAbs u -> Smt.integral u in
  match List.assoc_opt (x, loc) st.choices.uses with
  | Some (ws, _) when !Smt.int_mode && not (List.for_all integral ws) -> ([], []), ([], [])
  | Some (ws, _) when List.exists (fun {wvar; wdef} ->
        var_sort wvar = Int_sort && match wdef with
        | WEq t -> typ_sort t <> Int_sort
        | WAbs t -> NumDefs.term_sort t <> Int_sort) ws -> ([], []), ([], [])
  | None -> ([], []), ([], [])
  | Some (ws, refs) ->
    let what = "for " ^ x in
    let ph = resolve_refs st ~scheme:sb what loc refs in
    let params = fvs_typ ty in
    let witnessed_params = VarSet.of_list (List.filter_map (fun {wvar; _} ->
        if (var_sort wvar = Order_sort || var_sort wvar = Lattice_sort)
           && VarSet.mem wvar params
        then VarMap.find_opt wvar sb else None) ws) in
    let allowed = ref (VarSet.of_list (List.filter_map (fun v ->
        if VarSet.mem v params then
          match VarMap.find_opt v sb with
          | Some v' when not (VarSet.mem v' witnessed_params) -> Some v'
          | _ -> None
        else None) vs)) in
    let outer = VarSet.of_list (List.filter_map (function
        | ph_v, (WScope _ | WOpened _) -> VarMap.find_opt ph_v ph
        | _ -> None) refs) in
    let defs = List.map (fun {wvar; wdef} ->
        let is_param = VarSet.mem wvar params in
        let v = match VarMap.find_opt wvar sb with
          | Some v when (not is_param
                         || var_sort wvar = Order_sort
                         || var_sort wvar = Lattice_sort)
                        && not (VarSet.mem v !allowed) -> v
          | _ -> malformed what loc in
        let check fvs =
          if not (VarSet.subset fvs (VarSet.union !allowed outer)) then malformed what loc in
        let atom = match wdef with
          | WEq t ->
            let t = hvsubst_typ ph t in
            check (fvs_typ t);
            (try
               check_order_consts_typ st.order loc t;
               check_lattice_consts_typ st.lattice loc t
             with Report_toplevel (msg, l) -> reject msg (Option.value l ~default:loc));
            (match num_term_of t, order_term_of t, lattice_term_of t with
             | Some n, _, _ when is_numeric_sort (var_sort v) ->
               A (Num_atom (NumDefs.Eq (lin v, n, loc)))
             | _, Some ot, _ when var_sort v = Order_sort ->
               A (Order_atom (OrderDefs.Eq (OrderDefs.OVar v, ot, loc)))
             | _, _, Some lt when var_sort v = Lattice_sort ->
               A (Lattice_atom (LatticeDefs.Eq (LatticeDefs.LVar v, lt, loc)))
             | _ when var_sort v = typ_sort t -> Eqty (TVar v, t, loc)
             | _ -> malformed what loc)
          | WAbs u ->
            if not (is_numeric_sort (var_sort v)) then malformed what loc;
            let u = NumDefs.hvsubst_term ph u in
            check (NumDefs.fvs_term u);
            let minus_v = NumDefs.Lin (-1, 1, v) in
            A (Num_atom (NumDefs.Opti (NumDefs.Add [u; minus_v],
                                       NumDefs.Add [NumDefs.scale_term (-1) 1 u; minus_v],
                                       loc))) in
        allowed := VarSet.add v !allowed;
        is_param, v, atom) ws in
    let pdefs, hdefs = List.partition (fun (ip, _, _) -> ip) defs in
    (List.map (fun (_, v, _) -> v) pdefs, List.map (fun (_, _, a) -> a) pdefs),
    (List.map (fun (_, v, _) -> v) hdefs, List.map (fun (_, _, a) -> a) hdefs)

(* A fresh instance of a constructor. *)
let constructor_with_sb st k loc =
  try
    let vs, phi, args, c_n, c_args = Hashtbl.find st.constructors k in
    let orig_vs = closed_vars vs phi (args @ c_args) in
    let ws, sb = renaming orig_vs in
    let orig_ty = TCons (tuple, TCons (c_n, c_args) :: args) in
    ws, hvsubst_formula sb phi, List.map (hvsubst_typ sb) args, c_n,
    List.map (hvsubst_typ sb) c_args, (orig_vs, phi, orig_ty), sb
  with Not_found -> reject ("undefined constructor " ^ cns_str k) loc

let constructor st k loc =
  let ws, phi, args, c_n, c_args, _, _ = constructor_with_sb st k loc in
  ws, phi, args, c_n, c_args

let check_arity k expected found loc =
  if expected <> found then
    reject (Printf.sprintf "arity mismatch for %s (expected %d, found %d)"
              (cns_str k) expected found) loc

let rec single_assert_false = function
  | AssertFalse _ -> true
  | Letin (_, _, AssertFalse _, _, _) -> true
  | Lam (_, [_, _, e], _) -> single_assert_false e
  | _ -> false

(* The pattern fits the scrutinee type: the conclusion of a match. *)
let rec pat_fits st p t =
  match p with
  | Zero | One _ | PVar _ -> Conj []
  | PAnd (p1, p2, _) -> Conj [pat_fits st p1 t; pat_fits st p2 t]
  | PCons (CNam "Tuple", args, loc) ->
    let vs = List.map (fun _ -> fresh Type_sort) args in
    let tys = List.map (fun v -> TVar v) vs in
    ex vs (Conj (leaves st.ctx "pattern" [Eqty (TCons (tuple, tys), t, loc)]
                 :: List.map2 (pat_fits st) args tys))
  | PCons (k, args, loc) ->
    let ws, phi, argtys, c_n, c_args = constructor st k loc in
    check_arity k (List.length argtys) (List.length args) loc;
    let avs = VarSet.inter (vars_of_list ws) (fvs_typs c_args) in
    let bvs = VarSet.diff (vars_of_list ws) avs in
    let inner = imp phi (Conj (List.map2 (pat_fits st) args argtys)) in
    ex (VarSet.elements avs)
      (Conj [leaves st.ctx "pattern" [Eqty (TCons (c_n, c_args), t, loc)];
             all (VarSet.elements bvs) inner])

(* The variables, premises and environment of a successful match. *)
let rec pat_binds st p t =
  match p with
  | Zero | One _ -> [], [], []
  | PVar (x, _) -> [], [], [x, t]
  | PAnd (p1, p2, _) ->
    let vs1, prem1, env1 = pat_binds st p1 t
    and vs2, prem2, env2 = pat_binds st p2 t in
    vs1 @ vs2, prem1 @ prem2, env1 @ env2
  | PCons (CNam "Tuple", args, loc) ->
    let vs = List.map (fun _ -> fresh Type_sort) args in
    let tys = List.map (fun v -> TVar v) vs in
    List.fold_left2 (fun (vs, prem, env) p t ->
        let vs', prem', env' = pat_binds st p t in
        vs @ vs', prem @ prem', env @ env')
      (vs, [Eqty (TCons (tuple, tys), t, loc)], []) args tys
  | PCons (k, args, loc) ->
    let ws, phi, argtys, c_n, c_args = constructor st k loc in
    check_arity k (List.length argtys) (List.length args) loc;
    List.fold_left2 (fun (vs, prem, env) p t ->
        let vs', prem', env' = pat_binds st p t in
        vs @ vs', prem @ prem', env @ env')
      (ws, Eqty (TCons (c_n, c_args), t, loc) :: phi, []) args argtys

let mono (x, t) = x, ([], [], t)

(* Some instance of a definition's scheme satisfies its constraint. Without
   this a contradictory scheme would make the body's obligation vacuous. *)
let inhabited_what_prefix = "satisfiability of the type of "
let bound_scheme_what = "requirement"

(* Whether a leaf label belongs to an inhabitation obligation ([inhabited] or
   [bound_schemes]), as opposed to a real call or entry requirement. *)
let is_inhabitation_label what =
  what = bound_scheme_what
  || String.starts_with ~prefix:inhabited_what_prefix what

let inhabited st name sch loc =
  if not !inhabited_obligations then Conj [] else
  let us, phi, _ = instantiate sch in
  sat_ex us (leaves st.ctx (inhabited_what_prefix ^ name)
               (replace_loc loc phi))

let rec gen st env e t : f =
  (* Only the cases below that keep [t] pass [chain] on. *)
  let chain = st.chain in
  let st = if chain then {st with chain = false} else st in
  match e with
  | Var (x, loc) ->
    (match List.assoc_opt x env with
     | None -> reject ("undefined variable " ^ x) loc
     | Some ((vs, phi, ty) as sch) ->
       let ws, sb = renaming vs in
       let phi = hvsubst_formula sb phi and ty = hvsubst_typ sb ty in
       (* The type equation stays beside the requirements, where the
          one-point rule sees it. *)
       let (pdefined, pdefs), (defined, defs) = instance_witnesses st x loc sch sb in
       let what = if defined = [] && pdefined = [] then "requirement of " ^ x
         else "requirement of " ^ x ^ ", at the search's witness" in
       let p_atoms = if pdefs = [] then [] else [leaves st.ctx what pdefs] in
       ex (List.filter (fun w -> not (List.mem w defined)) ws)
         (Conj (p_atoms @
                [leaves st.ctx "type" [Eqty (ty, t, loc)];
                 all defined (imp defs (leaves st.ctx what (replace_loc loc phi)))])))
  | Num (i, loc) ->
    leaves st.ctx "type" [Eqty (num_typ (NumDefs.Cst (i, 1)), t, loc)]
  | NumAdd (e1, e2, loc) ->
    let a1 = fresh Int_sort and a2 = fresh Int_sort in
    ex [a1; a2]
      (Conj [gen st env e1 (num_var a1); gen st env e2 (num_var a2);
             leaves st.ctx "type"
               [Eqty (t, num_typ (NumDefs.Add [lin a1; lin a2]), loc)]])
  | NumCoef (x, e, loc) ->
    let a = fresh Int_sort in
    ex [a] (Conj [gen st env e (num_var a);
                  leaves st.ctx "type"
                    [Eqty (t, num_typ (NumDefs.Lin (x, 1, a)), loc)]])
  | String (_, loc) -> leaves st.ctx "type" [Eqty (ty_string, t, loc)]
  | Cons (CNam "Tuple", args, loc) ->
    let vs = List.map (fun _ -> fresh Type_sort) args in
    let tys = List.map (fun v -> TVar v) vs in
    ex vs (Conj (leaves st.ctx "type" [Eqty (t, TCons (tuple, tys), loc)]
                 :: List.map2 (gen st env) args tys))
  | Cons (k, args, loc) ->
    let ws, phi, argtys, c_n, c_args, sch, sb = constructor_with_sb st k loc in
    check_arity k (List.length argtys) (List.length args) loc;
    let (pdefined, pdefs), (defined, defs) = instance_witnesses st (cns_str k) loc sch sb in
    let what = if defined = [] && pdefined = [] then "requirement of " ^ cns_str k
      else "requirement of " ^ cns_str k ^ ", at the search's witness" in
    let p_atoms = if pdefs = [] then [] else [leaves st.ctx what pdefs] in
    ex (List.filter (fun w -> not (List.mem w defined)) ws)
      (Conj (p_atoms @
             leaves st.ctx "type" [Eqty (TCons (c_n, c_args), t, loc)]
             :: all defined (imp defs (leaves st.ctx what (replace_loc loc phi)))
             :: List.map2 (gen st env) args argtys))
  | App (e1, e2, _) ->
    let a = fresh Type_sort in
    ex [a] (Conj [gen st env e1 (Fun (TVar a, t)); gen st env e2 (TVar a)])
  | Lam (_, cls, _) | ExLam (_, cls, _) when chain && (match t with Fun _ -> true | _ -> false) ->
    (* The argument of a function whose type the scheme gives. *)
    let t1, t2 = match t with Fun (t1, t2) -> t1, t2 | _ -> assert false in
    Conj (List.map (gen_clause ~receives:true {st with chain} env t1 t2) cls)
  | Lam (_, cls, loc) | ExLam (_, cls, loc) ->
    let a1 = fresh Type_sort and a2 = fresh Type_sort in
    let t1 = TVar a1 and t2 = TVar a2 in
    ex [a1; a2]
      (Conj (leaves st.ctx "type" [Eqty (Fun (t1, t2), t, loc)]
             :: List.map (gen_clause st env t1 t2) cls))
  | AssertFalse loc -> leaves st.ctx "assert false" [CFalse loc]
  | RuntimeFailure (e, _) -> gen st env e ty_string
  | Letin (_, _, AssertFalse _, _, loc) -> leaves st.ctx "assert false" [CFalse loc]
  | Letin (_, _, (RuntimeFailure _ as e1), _, _) -> gen st env e1 t
  | AssertLeq (e1, e2, e3, loc) ->
    let a1 = fresh Int_sort and a2 = fresh Int_sort in
    ex [a1; a2]
      (Conj [leaves st.ctx "assertion"
               [A (Num_atom (NumDefs.Leq (lin a1, lin a2, loc)))];
             gen st env e1 (num_var a1); gen st env e2 (num_var a2);
             gen st env e3 t])
  | AssertEqty (e1, e2, e3, loc) ->
    let a1 = fresh Type_sort and a2 = fresh Type_sort in
    ex [a1; a2]
      (Conj [leaves st.ctx "assertion" [Eqty (TVar a1, TVar a2, loc)];
             gen st env e1 (TVar a1); gen st env e2 (TVar a2);
             gen st env e3 t])
  | Letrec (_, ((vs, phi, ty), _, _), x, e1, e2, loc) ->
    (* The rule for [let rec] generalizes, which is sound only for a value:
       the thesis's [μx.v] (#261). *)
    if not (is_rec_value x e1) then reject (non_value_letrec_msg x) loc;
    check_scheme_sorts st.lookup loc (vs, phi, ty);
    (try
       check_order_consts_scheme st.order loc (vs, phi, ty);
       check_lattice_consts_scheme st.lattice loc (vs, phi, ty)
     with Report_toplevel (msg, l) -> reject msg (Option.value l ~default:loc));
    (* A variable of the scheme that is neither generalized nor in scope
       stands for a type of the enclosing code: a witness chosen here. *)
    let free = VarSet.diff (VarSet.union (fvs_formula phi) (fvs_typ ty))
        (vars_of_list vs) in
    let outer = VarSet.filter (fun v -> not (VarMap.mem v st.ren)) free in
    let witnesses, witness_sb = renaming (VarSet.elements outer) in
    let ren = VarMap.union (fun _ v _ -> Some v) witness_sb st.ren in
    let ws, own = renaming vs in
    let ren_def = VarMap.union (fun _ v _ -> Some v) own ren in
    let phi_def = hvsubst_formula ren_def phi and ty_def = hvsubst_typ ren_def ty in
    let sch = ws, phi_def, ty_def in
    let env = (x, sch) :: env in
    (* A witness is chosen, here or by an enclosing [let rec], so a type
       that mentions one is not universally quantified. *)
    let witnessed = add_vars witnesses st.witnessed in
    let def_chain = st.invariants <> []
                    && VarSet.is_empty (VarSet.inter (fvs_typ ty_def) witnessed) in
    let st = {st with witnessed} in
    ex witnesses
      (Conj [all ws (imp phi_def (gen {st with ren = ren_def; chain = def_chain}
                                    env e1 ty_def));
             inhabited st x sch loc;
             gen {st with ren; chain} env e2 t])
  | Letin (_, p, e1, e2, loc) ->
    let opened = match List.assq_opt p st.choices.opened with
      | Some (Some i) -> Some i
      | _ -> None in
    let p' = match opened with
      | Some i -> PCons (Extype i, [p], loc)
      | None -> p in
    let check t1 =
      Conj [gen st env e1 t1;
            gen_clause ~arm:false ?opening:(Option.map (fun _ -> p) opened)
              {st with chain} env t1 t (p', [], e2)] in
    let infer () = let a = fresh Type_sort in ex [a] (check (TVar a)) in
    match opened, List.assq_opt p st.choices.packages with
    | Some i, Some (witness, refs) ->
      let tag = Extype i and what = "for the package" in
      (match witness with
       | WIfLt _ when !Smt.int_mode -> infer ()
       | _ ->
         let ph = resolve_refs st ~scheme:VarMap.empty what loc refs in
         let in_scope vs =
           if not (VarSet.for_all (fun v -> VarMap.mem v ph) vs) then malformed what loc in
         match witness with
         | WParams params ->
           List.iter (fun t -> in_scope (fvs_typ t)) params;
           let ty = TCons (tag, List.map (hvsubst_typ ph) params) in
           (try
              check_type_sorts st.lookup loc ty;
              check_order_consts_typ st.order loc ty;
              check_lattice_consts_typ st.lattice loc ty
            with Report_toplevel _ -> malformed what loc);
           check ty
         | WIfLt (a, b, yes, no) ->
           let sort = match Hashtbl.find_opt st.constructors tag with
             | Some (_, _, _, _, [t]) when is_numeric_sort (typ_sort t) -> typ_sort t
             | _ -> malformed what loc in
           let rec valid = function
             | NumDefs.Cst (_, d) -> d <> 0
             | NumDefs.Lin (_, d, v) -> d <> 0 && is_numeric_sort (var_sort v)
             | NumDefs.Add ts | NumDefs.Mul ts -> List.for_all valid ts in
           let resolve term =
             if not (valid term) then malformed what loc;
             in_scope (NumDefs.fvs_term term);
             NumDefs.hvsubst_term ph term in
           let a = resolve a and b = resolve b
           and yes = resolve yes and no = resolve no in
           if not (subsort (NumDefs.term_sort yes) sort && subsort (NumDefs.term_sort no) sort)
           then infer ()
           else
             let key = fresh sort in
             (* The definition supplies a key before the package introduces its payload. *)
             all [key] (imp [Smt.conditional_key_atom (lin key) a b yes no loc]
                          (check (TCons (tag, [TVar key])))))
    | _ -> infer ()

(* With [receives], the clause takes the argument of a function whose type
   a scheme gives: the argument, and every variable the pattern binds, is a
   value of its type, which satisfies its datatype's invariant. *)
and gen_clause ?(arm=true) ?(receives=false) ?opening st env t1 t2 (p, guards, e as cl) =
  let chain = st.chain in
  let st = {st with chain = false} in
  let plain = match p, guards with (PVar _ | One _), [] -> true | _ -> false in
  let st = if not arm || plain then st else
      {st with ctx = {st.ctx with arm = Some (clause_loc cl)}} in
  let fits =
    if single_assert_false e && guards = [] then Conj [] else pat_fits st p t1 in
  let bs, prem, penv = pat_binds st p t1 in
  let prem = if not receives then prem else
      let loc = clause_loc cl in
      let tys = List.fold_left (fun tys t -> if List.mem t tys then tys else tys @ [t])
          [] (t1 :: List.map snd penv) in
      let facts = List.concat_map (value_facts st.invariants loc) tys in
      if facts <> [] then st.assumed := true;
      prem @ facts in
  let st = match opening with
    | None -> st
    | Some key -> {st with opened_envs = (key, penv) :: st.opened_envs} in
  let env = List.map mono penv @ env in
  let gvs, checks, conds = List.fold_right (fun (e1, e2) (gvs, checks, conds) ->
      let a1 = fresh Int_sort and a2 = fresh Int_sort in
      a1 :: a2 :: gvs,
      gen st env e1 (num_var a1) :: gen st env e2 (num_var a2) :: checks,
      let loc = expr_loc e1 in
      A (Num_atom (NumDefs.Leq (lin a1, lin a2, loc))) :: conds)
      guards ([], [], []) in
  let body = gen {st with chain} env e t2 in
  Conj [fits; all bs (imp prem (ex gvs (Conj (checks @ [imp conds body]))))]

(** {2 Toplevel items} *)

let builtin_constructors () =
  let tbl = Hashtbl.create 64 in
  Hashtbl.add tbl (CNam "True") ([], [], [], booltype, []);
  Hashtbl.add tbl (CNam "False") ([], [], [], booltype, []);
  tbl

(* The body of a definition under its scheme, with its tests. *)
let definition st env x ((vs, phi, ty) as sch) e tests loc =
  let ws, own = renaming (closed_vars vs phi [ty]) in
  let phi' = hvsubst_formula own phi and ty' = hvsubst_typ own ty in
  let def_st = {st with ren = own; chain = st.invariants <> []} in
  let body = all ws (imp phi' (gen def_st env e ty')) in
  let tests = List.map (fun test ->
      gen {st with ctx = {item = "a test of " ^ x; arm = None}} env test bool_typ)
      tests in
  Conj (body :: inhabited st x sch loc :: tests)

(* The schemes a toplevel pattern publishes for its variables: each must be
   an instance of the definition's scheme [sch] through the pattern. *)
let bound_schemes st p sch schs loc =
  let schs = nonidentity_bound_schemes p sch schs in
  List.map (fun (x, (xvs, xphi, xty)) ->
      let xws, xsb = renaming (closed_vars xvs xphi [xty]) in
      let us, uphi, uty = instantiate sch in
      let bs, prem, penv = pat_binds st p uty in
      let xty' = hvsubst_typ xsb xty in
      let xt = try List.assoc x penv with Not_found ->
        reject (x ^ " is not bound by the pattern") loc in
      (* Whatever the pattern binds is the value's to choose, so it is
         universal: a hidden type cannot become the scheme's. *)
      let ctx = {st.ctx with item = "the type of " ^ x} in
      all xws (imp (hvsubst_formula xsb xphi)
                 (ex us (Conj [leaves ctx bound_scheme_what uphi;
                               all bs (imp prem
                                         (leaves ctx "type" [Eqty (xt, xty', loc)]))]))))
    schs

(* A toplevel [let] generalizes only a value (#261). A toplevel scheme is
   closed, so every variable in a type would be generalized. The scheme of
   the definition is tested with the schemes it publishes: each published
   one is checked against its own instance of it, so a variable there would
   let two names of one value take different instances. [values] is off for
   the Horn export, whose schemes have variables in place of the index terms
   it abstracts. *)
let ungeneralized_unless_value ~values e schs loc =
  if values && not (is_value e) then
    List.iter (fun (x, (_, _, ty)) ->
        match VarSet.elements (fvs_typ ty) with
        | [] -> ()
        | vs -> reject (non_value_generalized_msg x vs) loc) schs

let gen_item ?(invariants=[]) ?(assumed=ref false) ?(values=true) ~order ~lattice lookup constructors env item =
  let st ctx choices =
    {order; lattice; constructors; lookup; ren = VarMap.empty; choices; opened_envs = []; ctx; invariants;
     chain = false; witnessed = VarSet.empty; assumed} in
  let check_sch loc sch =
    check_scheme_sorts lookup loc sch;
    try
      check_order_consts_scheme order loc sch;
      check_lattice_consts_scheme lattice loc sch
    with Report_toplevel (msg, l) -> reject msg (Option.value l ~default:loc) in
  match item with
  | IOrderDecl _ | ILatticeDecl _ | ITypConstr _ | IPrimTyp _ -> env, []
  | IValConstr (_, name, vs, phi, args, c_n, c_args, _, loc) ->
    check_sch loc (vs, phi, TCons (tuple, TCons (c_n, c_args) :: args));
    let ps, eqs = constructor_parameters lookup fresh c_n c_args loc in
    let params = List.map (fun v -> TVar v) ps in
    let vs = closed_vars vs phi (args @ c_args @ params) in
    Hashtbl.replace constructors name (vs, eqs @ phi, args, c_n, params);
    env, []
  | IPrimVal (_, x, sch, _, loc) ->
    check_sch loc sch;
    (x, close sch) :: env, []
  | ILetRecVal (_, x, e, sch, tests, choices, _, loc) ->
    if not (is_rec_value x e) then reject (non_value_letrec_msg x) loc;
    check_sch loc sch;
    let sch = close sch in
    let env = (x, sch) :: env in
    let st = st {item = "the definition of " ^ x; arm = None} choices in
    env, [x, definition st env x sch e tests loc]
  | ILetVal (_, (PVar (x, _) as p), e, sch, schs, choices, _, loc) ->
    check_sch loc sch;
    List.iter (fun (_, s) -> check_sch loc s) schs;
    ungeneralized_unless_value ~values e ((x, sch) :: schs) loc;
    let sch = close sch and schs = List.map (fun (x, s) -> x, close s) schs in
    let st = st {item = "the definition of " ^ x; arm = None} choices in
    let f = definition st env x sch e [] loc in
    schs @ env, [x, Conj (f :: bound_schemes st p sch schs loc)]
  | ILetVal (_, p, e, sch, schs, choices, _, loc) ->
    check_sch loc sch;
    List.iter (fun (_, s) -> check_sch loc s) schs;
    ungeneralized_unless_value ~values e ((pr_to_str pr_pat p, sch) :: schs) loc;
    let (vs, phi, ty) as sch = close sch in
    let schs = List.map (fun (x, s) -> x, close s) schs in
    let name = pr_to_str pr_pat p in
    let st = st {item = "the definition of " ^ name; arm = None} choices in
    let ws, own = renaming (closed_vars vs phi [ty]) in
    let phi' = hvsubst_formula own phi and ty' = hvsubst_typ own ty in
    let body = all ws (imp phi' (Conj [pat_fits st p ty';
                                       gen {st with ren = own; chain = invariants <> []}
                                         env e ty'])) in
    schs @ env, [name, Conj (body :: inhabited st name sch loc
                             :: bound_schemes st p sch schs loc)]

(** {2 One-point elimination} *)

module Lin = struct
  open Num
  (* A polynomial form: coefficients of monomials, and a constant. *)
  type t = NumDefs.poly

  let scale = NumDefs.scale_poly
  let add = NumDefs.add_poly
  let of_term = NumDefs.poly_of_term

  let to_int_pair x =
    let r = Ratio.normalize_ratio (ratio_of_num x) in
    Big_int.int_of_big_int (Ratio.numerator_ratio r),
    Big_int.int_of_big_int (Ratio.denominator_ratio r)

  let mon_to_term vs c =
    let j, d = to_int_pair c in
    match vs with
    | [] -> NumDefs.Cst (j, d)
    | [v] -> NumDefs.Lin (j, d, v)
    | v :: rest ->
      NumDefs.Mul (NumDefs.Lin (j, d, v) :: List.map (fun u -> NumDefs.Lin (1, 1, u)) rest)

  (* Raises [Failure] when a coefficient does not fit an int. *)
  let to_term ((m, k) : t) =
    let vars = NumDefs.MonMap.fold (fun vs c acc ->
        mon_to_term vs c :: acc) m [] in
    let cst = if sign_num k = 0 then [] else
        let j, d = to_int_pair k in [NumDefs.Cst (j, d)] in
    match vars @ cst with
    | [NumDefs.Lin (1, 1, v)] -> TVar v
    | [] -> Alien (Num_term (NumDefs.Cst (0, 1)))
    | [t] -> Alien (Num_term t)
    | ts -> Alien (Num_term (NumDefs.Add ts))

  (* Solve [form = 0] for a degree-1 variable satisfying [ok] that does not
     occur in any other monomial of [m]. *)
  let solve ok ((m, k) : t) =
    NumDefs.MonMap.bindings m |> List.find_map (fun (vs, c) ->
        match vs with
        | [v] when ok v
                && not (NumDefs.MonMap.exists (fun u _ ->
                    u <> [v] && NumDefs.Mon.has_var v u) m) ->
          let rest = NumDefs.MonMap.remove [v] m, k in
          let solution = scale (num_of_int (-1) // c) rest in
          if var_sort v = Int_sort &&
             not (NumDefs.integer_poly solution)
          then None
          else (try Some (v, to_term solution) with Failure _ -> None)
        | _ -> None)
  let is_zero ((m, k) : t) = NumDefs.MonMap.is_empty m && sign_num k = 0
end

let subst_leaf sb l = {l with atom = subst_atom sb l.atom}

let rec subst_f sb = function
  | Atoms ls -> Atoms (List.map (subst_leaf sb) ls)
  | Conj fs -> Conj (List.map (subst_f sb) fs)
  | Imp (p, f) -> Imp (subst_formula sb p, subst_f sb f)
  | All (vs, f) -> All (vs, subst_f sb f)
  | Ex (vs, f) -> Ex (vs, subst_f sb f)
  | SatEx (vs, f) -> SatEx (vs, subst_f sb f)

(* Gather the conjunction under a block of existentials: its variables,
   its atoms, and its other conjuncts. *)
let rec flatten sat (vs, ls, rest) = function
  | Ex (ws, f) when not sat -> flatten sat (vs @ ws, ls, rest) f
  | SatEx (ws, f) when sat -> flatten sat (vs @ ws, ls, rest) f
  | Conj fs -> List.fold_left (flatten sat) (vs, ls, rest) fs
  | Atoms l -> vs, ls @ l, rest
  | f -> vs, ls, rest @ [f]

let is_int_overflow = function
  | Failure msg when msg = "int_of_big_int" -> true
  | _ -> false

(* Variables in [sb] whose numeric substitution overflows an OCaml int when
   applied to a linear coefficient in the target. *)
let overflowing_in_num_term sb acc t =
  let rec go acc = function
    | NumDefs.Cst _ -> acc
    | NumDefs.Lin (j, k, v) ->
      if VarSet.mem v acc then acc else
      (match VarMap.find_opt v sb with
       | Some (rhs, _) ->
         (match num_term_of rhs with
          | Some n ->
            (try ignore (NumDefs.scale_term j k n); acc
             with e when is_int_overflow e -> VarSet.add v acc)
          | None -> acc)
       | None -> acc)
    | NumDefs.Add ts | NumDefs.Mul ts -> List.fold_left go acc ts in
  go acc t

let rec overflowing_in_typ sb acc = function
  | TVar _ -> acc
  | Fun (a, b) -> overflowing_in_typ sb (overflowing_in_typ sb acc a) b
  | TCons (_, args) -> List.fold_left (overflowing_in_typ sb) acc args
  | Alien (Num_term t) -> overflowing_in_num_term sb acc t
  | Alien (Order_term _ | Lattice_term _) -> acc

let overflowing_in_atom sb acc = function
  | Eqty (t1, t2, _) | PredVarB (_, t1, t2, _) | RetType (t1, t2, _) ->
    overflowing_in_typ sb (overflowing_in_typ sb acc t1) t2
  | PredVarU (_, t, _) | NotEx (t, _) -> overflowing_in_typ sb acc t
  | CFalse _ -> acc
  | A (Num_atom (NumDefs.Eq (a, b, _) | NumDefs.Leq (a, b, _)
                 | NumDefs.Opti (a, b, _) | NumDefs.Subopti (a, b, _))) ->
    overflowing_in_num_term sb (overflowing_in_num_term sb acc a) b
  | A (Order_atom _ | Lattice_atom _) -> acc

let rec overflowing_in_f sb acc = function
  | Atoms ls ->
    List.fold_left (fun acc l -> overflowing_in_atom sb acc l.atom) acc ls
  | Conj fs -> List.fold_left (overflowing_in_f sb) acc fs
  | Imp (p, f) ->
    overflowing_in_f sb (List.fold_left (overflowing_in_atom sb) acc p) f
  | All (_, f) | Ex (_, f) | SatEx (_, f) -> overflowing_in_f sb acc f

let eq_atom_of v rhs loc =
  match num_term_of rhs with
  | Some n when is_numeric_sort (var_sort v) ->
    A (Num_atom (NumDefs.Eq (lin v, n, loc)))
  | _ ->
    match order_term_of rhs, lattice_term_of rhs with
    | Some t, _ when var_sort v = Order_sort ->
      A (Order_atom (OrderDefs.Eq (OrderDefs.OVar v, t, loc)))
    | _, Some t when var_sort v = Lattice_sort ->
      A (Lattice_atom (LatticeDefs.Eq (LatticeDefs.LVar v, t, loc)))
    | _ -> Eqty (TVar v, rhs, loc)

(* Remove the overflowing bindings [bad] from [sb], returning the pruned
   substitution and each backed-out binding's defining equation. *)
let prune_bindings sb bad =
  VarSet.fold (fun v (sb_ok, restored) ->
      match VarMap.find_opt v sb with
      | None -> sb_ok, restored
      | Some (rhs, loc) ->
        VarMap.remove v sb_ok, (v, eq_atom_of v rhs loc) :: restored)
    bad (sb, [])

(* Apply [apply (get_sb ()) x]; if numeric scaling overflows an OCaml int,
   find the offending bindings with [overflowing], prune them via [on_prune],
   and retry with the pruned substitution. *)
let with_pruning ~get_sb ~overflowing ~on_prune apply x =
  try apply (get_sb ()) x
  with e when is_int_overflow e ->
    let sb = get_sb () in
    let bad = overflowing sb VarSet.empty x in
    assert (not (VarSet.is_empty bad));
    on_prune bad;
    apply (get_sb ()) x

type elim_state = {
  mutable flex : VarSet.t;
  mutable sb : subst;
  mutable origins : (ctx * string) VarMap.t;
  mutable blocked : VarSet.t;
}

let back_out_state st bad =
  let sb, restored = prune_bindings st.sb bad in
  st.sb <- sb;
  List.map (fun (v, atom) ->
      let ctx, what = VarMap.find v st.origins in
      st.origins <- VarMap.remove v st.origins;
      st.flex <- VarSet.add v st.flex;
      st.blocked <- VarSet.add v st.blocked;
      {atom; ctx; what})
    restored

let subst_f_pruning sb f =
  let sb_ref = ref sb and bad_ref = ref VarSet.empty and eqs_ref = ref [] in
  let f' = with_pruning ~get_sb:(fun () -> !sb_ref)
      ~overflowing:overflowing_in_f
      ~on_prune:(fun bad ->
          let sb_ok, restored = prune_bindings !sb_ref bad in
          sb_ref := sb_ok;
          bad_ref := bad;
          eqs_ref := List.map snd restored)
      subst_f f in
  f', !bad_ref, !eqs_ref

let bind_opt v t loc sb =
  let one = VarMap.singleton v (t, loc) in
  try
    Some (VarMap.add v (t, loc)
            (VarMap.map (fun (u, l) -> subst_typ one u, l) sb))
  with e when is_int_overflow e -> None

(* Unify the equations among [ls], binding only variables in [flex] that are
   not in [blocked]. A binding whose substitution would overflow an OCaml int
   is backed out into its defining equation and added to [blocked], keeping
   the returned substitution idempotent and free of overflow on the remaining
   leaves. *)
let one_point_with ~blocked flex ls =
  let st = {flex; sb = VarMap.empty; origins = VarMap.empty; blocked} in
  let residual = ref [] in
  let subst_typ_safe = with_pruning ~get_sb:(fun () -> st.sb)
      ~overflowing:overflowing_in_typ
      ~on_prune:(fun bad -> residual := back_out_state st bad @ !residual)
      subst_typ in
  let eliminate leaf v t =
    match bind_opt v t (atom_loc leaf.atom) st.sb with
    | None ->
      st.blocked <- VarSet.add v st.blocked;
      false
    | Some sb' ->
      st.sb <- sb';
      st.origins <- VarMap.add v (leaf.ctx, leaf.what) st.origins;
      st.flex <- VarSet.remove v st.flex;
      true in
  let numeric leaf a b =
    (* Solve with the bindings so far applied: a solution must not mention
       a variable that is already eliminated. *)
    let a = subst_typ_safe a and b = subst_typ_safe b in
    match num_term_of a, num_term_of b with
    | Some a, Some b ->
      let form = Lin.add (Lin.of_term a) (Lin.scale (Num.num_of_int (-1)) (Lin.of_term b)) in
      if Lin.is_zero form then true
      else
        let ok v = VarSet.mem v st.flex && not (VarSet.mem v st.blocked) in
        (match Lin.solve ok form with
         | Some (v, t) -> eliminate leaf v t
         | None -> false)
    | _ -> false in
  let rec eq leaf t1 t2 =
    let t1 = subst_typ_safe t1 and t2 = subst_typ_safe t2 in
    if t1 = t2 then () else
    (* Two cases, not an or-pattern: a guard sees only the first match. *)
    let bindable v t =
      (var_sort v = Type_sort || var_sort v = Order_sort || var_sort v = Lattice_sort)
      && var_sort v = typ_sort t
      && VarSet.mem v st.flex
      && not (VarSet.mem v st.blocked)
      && not (VarSet.mem v (fvs_typ t)) in
    match t1, t2 with
    | TVar v, t when bindable v t ->
      if not (eliminate leaf v t) then
        residual := {leaf with atom = Eqty (t1, t2, atom_loc leaf.atom)} :: !residual
    | t, TVar v when bindable v t ->
      if not (eliminate leaf v t) then
        residual := {leaf with atom = Eqty (t1, t2, atom_loc leaf.atom)} :: !residual
    | Alien (Order_term (OrderDefs.OVar v)), t when bindable v t ->
      if not (eliminate leaf v t) then
        residual := {leaf with atom = Eqty (t1, t2, atom_loc leaf.atom)} :: !residual
    | t, Alien (Order_term (OrderDefs.OVar v)) when bindable v t ->
      if not (eliminate leaf v t) then
        residual := {leaf with atom = Eqty (t1, t2, atom_loc leaf.atom)} :: !residual
    | Alien (Lattice_term (LatticeDefs.LVar v)), t when bindable v t ->
      if not (eliminate leaf v t) then
        residual := {leaf with atom = Eqty (t1, t2, atom_loc leaf.atom)} :: !residual
    | t, Alien (Lattice_term (LatticeDefs.LVar v)) when bindable v t ->
      if not (eliminate leaf v t) then
        residual := {leaf with atom = Eqty (t1, t2, atom_loc leaf.atom)} :: !residual
    | TCons (f, a1), TCons (g, a2) when f = g && List.length a1 = List.length a2 ->
      List.iter2 (eq leaf) a1 a2
    | Fun (a1, r1), Fun (a2, r2) -> eq leaf a1 a2; eq leaf r1 r2
    | _ ->
      if not (numeric leaf t1 t2) then
        residual := {leaf with atom = Eqty (t1, t2, atom_loc leaf.atom)} :: !residual in
  let others = List.filter (fun leaf ->
      match leaf.atom with
      | Eqty (t1, t2, _) -> eq leaf t1 t2; false
      | A (Num_atom (NumDefs.Eq (a, b, _))) ->
        not (numeric leaf (Alien (Num_term a)) (Alien (Num_term b)))
      | A (Order_atom (OrderDefs.Eq (a, b, _))) ->
        eq leaf (typ_of_order a) (typ_of_order b); false
      | A (Lattice_atom (LatticeDefs.Eq (a, b, _))) ->
        eq leaf (typ_of_lattice a) (typ_of_lattice b); false
      | _ -> true) ls in
  let post_restored = ref [] in
  let subst_leaf_post = with_pruning ~get_sb:(fun () -> st.sb)
      ~overflowing:(fun sb acc l -> overflowing_in_atom sb acc l.atom)
      ~on_prune:(fun bad -> post_restored := back_out_state st bad @ !post_restored)
      subst_leaf in
  let leaves = List.rev_map subst_leaf_post !residual @ List.map subst_leaf_post others in
  st.flex, st.sb, !post_restored @ leaves, st.origins, st.blocked

let one_point flex ls =
  let flex, sb, leaves, _, _ = one_point_with ~blocked:VarSet.empty flex ls in
  flex, sb, leaves

let rec fvs_f = function
  | Atoms ls -> List.fold_left (fun acc l -> VarSet.union acc (fvs_atom l.atom)) VarSet.empty ls
  | Conj fs -> List.fold_left (fun acc f -> VarSet.union acc (fvs_f f)) VarSet.empty fs
  | Imp (p, f) -> VarSet.union (fvs_formula p) (fvs_f f)
  | All (vs, f) | Ex (vs, f) | SatEx (vs, f) -> VarSet.diff (fvs_f f) (vars_of_list vs)

(* A defining equation for a single variable of [flex] whose solution exists
   for every valuation of the remaining variables. *)
let hoistable_var flex leaf =
  let numeric_def a b =
    match num_term_of a, num_term_of b with
    | Some a, Some b ->
      let m, k =
        Lin.add (Lin.of_term a) (Lin.scale (Num.num_of_int (-1)) (Lin.of_term b)) in
      let flex_vars =
        NumDefs.MonMap.fold (fun vs _ acc ->
            List.fold_left (fun acc v ->
                if VarSet.mem v flex then VarSet.add v acc else acc) acc vs)
          m VarSet.empty in
      (match VarSet.elements flex_vars with
       | [v] ->
         (match NumDefs.MonMap.find_opt [v] m with
          | Some c when not (NumDefs.MonMap.exists (fun u _ ->
              u <> [v] && NumDefs.Mon.has_var v u) m) ->
            let solution =
              Lin.scale Num.(num_of_int (-1) // c) (NumDefs.MonMap.remove [v] m, k) in
            if var_sort v = Int_sort then
              if NumDefs.integer_poly solution then Some v else None
            else if not !Smt.int_mode then Some v
            else
              let rest_m, rest_k = solution in
              if Num.is_integer_num rest_k
                 && NumDefs.MonMap.for_all (fun _ x -> Num.is_integer_num x) rest_m
              then Some v else None
          | _ -> None)
       | _ -> None)
    | _ -> None in
  let type_or_idx_def v t =
    (var_sort v = Type_sort || var_sort v = Order_sort || var_sort v = Lattice_sort)
    && typ_sort t = var_sort v && VarSet.mem v flex
    && VarSet.is_empty (VarSet.inter flex (fvs_typ t)) in
  match leaf.atom with
  | A (Num_atom (NumDefs.Eq (a, b, _))) ->
    numeric_def (Alien (Num_term a)) (Alien (Num_term b))
  | A (Order_atom (OrderDefs.Eq (OrderDefs.OVar v, t, _)))
    when type_or_idx_def v (typ_of_order t) -> Some v
  | A (Order_atom (OrderDefs.Eq (t, OrderDefs.OVar v, _)))
    when type_or_idx_def v (typ_of_order t) -> Some v
  | A (Lattice_atom (LatticeDefs.Eq (LatticeDefs.LVar v, t, _)))
    when type_or_idx_def v (typ_of_lattice t) -> Some v
  | A (Lattice_atom (LatticeDefs.Eq (t, LatticeDefs.LVar v, _)))
    when type_or_idx_def v (typ_of_lattice t) -> Some v
  | Eqty (TVar v, t, _) when type_or_idx_def v t -> Some v
  | Eqty (t, TVar v, _) when type_or_idx_def v t -> Some v
  | Eqty (a, b, _) -> numeric_def a b
  | _ -> None

let rec simplify f =
  match f with
  | Atoms ls -> Atoms (List.filter (fun l -> match l.atom with
      | Eqty (t1, t2, _) -> t1 <> t2
      | A (Order_atom (OrderDefs.Eq (t1, t2, _))) -> t1 <> t2
      | A (Lattice_atom (LatticeDefs.Eq (t1, t2, _))) -> t1 <> t2
      | _ -> true) ls)
  | Conj fs ->
    (match List.filter (function Conj [] | Atoms [] -> false | _ -> true)
             (List.map simplify fs) with
     | [f] -> f
     | fs -> Conj fs)
  | Imp (p, f) -> imp p (simplify f)
  | All (vs, f) -> all vs (simplify f)
  | (Ex _ | SatEx _) as ef ->
    let sat = match ef with SatEx _ -> true | _ -> false in
    let vs, ls, rest = flatten sat ([], [], []) ef in
    (* Repeat while a binding enables another elimination. *)
    let rec eliminate flex sb origins blocked ls =
      let flex', sb', ls', origins', blocked' = one_point_with ~blocked flex ls in
      let st = {flex = flex'; sb = sb'; origins = origins'; blocked = blocked'} in
      let restored = ref [] in
      let subst_prev = with_pruning ~get_sb:(fun () -> st.sb)
          ~overflowing:overflowing_in_typ
          ~on_prune:(fun bad -> restored := back_out_state st bad @ !restored)
          subst_typ in
      let sb = VarMap.map (fun (t, l) -> subst_prev t, l) sb in
      let sb = VarMap.union (fun _ b _ -> Some b) st.sb sb in
      let origins = VarMap.union (fun _ b _ -> Some b) st.origins origins in
      let ls' = !restored @ ls' in
      if VarSet.cardinal st.flex < VarSet.cardinal flex
      then eliminate st.flex sb origins st.blocked ls'
      else st.flex, sb, origins, ls' in
    let flex, sb, origins, ls =
      eliminate (vars_of_list vs) VarMap.empty VarMap.empty VarSet.empty ls in
    let st = {flex; sb; origins; blocked = VarSet.empty} in
    let restored = ref [] in
    let rest = with_pruning ~get_sb:(fun () -> st.sb)
        ~overflowing:(fun sb acc fs -> List.fold_left (overflowing_in_f sb) acc fs)
        ~on_prune:(fun bad -> restored := back_out_state st bad @ !restored)
        (fun sb fs -> List.map (subst_f sb) fs) rest in
    let flex = st.flex and ls = !restored @ ls in
    (* When a defining equation stayed uneliminated (e.g. its substitution
       overflowed an OCaml int), hoist [∃v. eq ∧ F] to [∀v. eq ⟹ F] rather
       than leaving an existential over inner quantifiers. Keep the
       existential when hoisting would leave a residual existential
       conjunction with no inner quantifiers, so [query] keeps its SAT fast
       path. *)
    let rec hoist flex hvs heqs ls =
      let rec pick rev = function
        | [] -> None
        | leaf :: tail ->
          (match hoistable_var flex leaf with
           | Some v -> Some (v, leaf.atom, List.rev_append rev tail)
           | None -> pick (leaf :: rev) tail) in
      match pick [] ls with
      | None -> flex, List.rev hvs, List.rev heqs, ls
      | Some (v, eq, ls') ->
        hoist (VarSet.remove v flex) (v :: hvs) (eq :: heqs) ls' in
    let flex', hvs, heqs, ls' = hoist flex [] [] ls in
    let flex, hvs, heqs, ls =
      if not sat && hvs <> [] && (VarSet.is_empty flex' || rest <> [])
      then flex', hvs, heqs, ls'
      else flex, [], [], ls in
    let body = simplify (Conj (Atoms ls :: rest)) in
    let body = miniscope ~sat (List.filter (fun v -> VarSet.mem v flex) vs) body in
    match body with
    | Conj [] | Atoms [] -> Conj []
    | _ -> all hvs (imp heqs body)

(* Give each group of existentials only the conjuncts that mention it:
   [(∃x. A) ∧ B] when [x] is not free in [B]. Keep [SatEx] unsplit so a
   ground or shared-model inhabitation query stays a single SAT check. *)
and miniscope ~sat vs body =
  if sat then
    let fvs = fvs_f body in
    sat_ex (List.filter (fun v -> VarSet.mem v fvs) vs) body
  else if vs = [] then body else
  let conjuncts = match body with
    | Conj fs -> List.concat_map (function
        | Atoms ls -> List.map (fun l -> Atoms [l]) ls | f -> [f]) fs
    | Atoms ls -> List.map (fun l -> Atoms [l]) ls
    | f -> [f] in
  let bound = vars_of_list vs in
  let tagged = List.map (fun f -> VarSet.inter bound (fvs_f f), f) conjuncts in
  (* Merge the groups of conjuncts that share a variable. *)
  let groups = List.fold_left (fun groups (vs, f) ->
      if VarSet.is_empty vs then groups @ [vs, [f]] else
      let joined, apart = List.partition (fun (ws, _) ->
          not (VarSet.is_empty (VarSet.inter vs ws))) groups in
      apart @ [List.fold_left (fun (vs, fs) (ws, gs) ->
          VarSet.union vs ws, gs @ fs) (vs, [f]) joined])
      [] tagged in
  let merge fs = match List.concat_map (function
      | Atoms ls -> [Atoms ls] | f -> [f]) fs with
    | [f] -> f | fs -> Conj fs in
  let wrap = if sat then sat_ex else ex in
  conj (List.map (fun (ws, fs) ->
      let fs = merge fs in
      wrap (List.filter (fun v -> VarSet.mem v ws) vs) fs) groups)

(** {2 Splitting} *)

(* An obligation: for all [univ], [prems] imply [goal]. Conjunctions
   split through universal quantifiers and implications; a block of
   existentials keeps its conjuncts together. *)
type obligation = { univ : var_name list; prems : formula; goal : f }

let rec split univ prems acc f =
  let rec atoms_of acc = function
    | Atoms ls -> ls @ acc, []
    | Conj fs ->
      List.fold_right (fun f (ls, rest) ->
          let ls', rest' = atoms_of [] f in ls' @ ls, rest' @ rest) fs (acc, [])
    | f -> acc, [f] in
  let ls, rest = atoms_of [] f in
  let acc = if ls = [] then acc else {univ; prems; goal = Atoms ls} :: acc in
  List.fold_left (fun acc f ->
      match f with
      | Imp (p, f) -> split univ (prems @ p) acc f
      | All (vs, f) -> split (univ @ vs) prems acc f
      | Ex _ | SatEx _ -> {univ; prems; goal = f} :: acc
      | Atoms _ | Conj _ -> assert false)
    acc rest

(** {2 Printing} *)

let pr_premises ppf prems =
  let print ppf = function
    | PredVarU (id,_,_) as atom when id = Smt.conditional_key_pred ->
      Format.pp_print_string ppf (Smt.atom atom)
    | atom -> pr_atom ppf atom in
  Aux.pr_sep_list " ∧" print ppf prems

let rec pr_f ppf = function
  | Atoms ls ->
    Format.fprintf ppf "@[<hov 2>%a@]" pr_formula (List.map (fun l -> l.atom) ls)
  | Conj fs ->
    Format.fprintf ppf "@[<hv 0>%a@]"
      (Format.pp_print_list ~pp_sep:(fun ppf () -> Format.fprintf ppf " ∧@ ") pr_f) fs
  | Imp (p, f) -> Format.fprintf ppf "@[<hv 2>[%a] ⟹@ %a@]" pr_premises p pr_f f
  | All (vs, f) -> Format.fprintf ppf "@[<hv 2>∀%a.@ %a@]" pr_vars (vars_of_list vs) pr_f f
  | Ex (vs, f) | SatEx (vs, f) -> Format.fprintf ppf "@[<hv 2>∃%a.@ (%a)@]" pr_vars (vars_of_list vs) pr_f f

let pr_obligation ppf ob =
  Format.fprintf ppf "@[<hv 2>∀%a.@ [%a] ⟹@ %a@]"
    pr_vars (vars_of_list ob.univ) pr_premises ob.prems pr_f ob.goal

(** {2 Solving} *)

(* Injectivity makes equality at a numeric-indexed constructor a
   conjunction of index equalities. A package opening can then stay in
   arithmetic even when the key is quantified. *)
let index_equalities = function
  | Eqty (TCons (c, args), TCons (d, args'), loc)
    when c = d && List.compare_lengths args args' = 0
         && List.for_all (fun t -> num_term_of t <> None) args
         && List.for_all (fun t -> num_term_of t <> None) args' ->
    List.map2 (fun a b -> Eqty (a, b, loc)) args args'
  | atom -> [atom]

module BoundPairs = Map.Make (struct
    type t = NumDefs.term * NumDefs.term
    let compare = compare
  end)

(* A guard with opposite bounds fixes an index. Exposing the equality lets
   quantifier elimination solve for the index before considering integrality. *)
let opposite_bounds premises =
  let bounds = List.fold_left (fun bounds -> function
      | A (Num_atom (NumDefs.Leq (a, b, _))) when a <> b ->
        BoundPairs.add (a, b) false bounds
      | _ -> bounds) BoundPairs.empty premises in
  let _, rev = List.fold_left (fun (bounds, rev) atom ->
      match atom with
      | A (Num_atom (NumDefs.Leq (a, b, loc))) ->
        (match BoundPairs.find_opt (b, a) bounds with
         | None -> bounds, atom :: rev
         | Some true -> bounds, rev
         | Some false ->
           let bounds = BoundPairs.add (a, b) true (BoundPairs.add (b, a) true bounds) in
           bounds, A (Num_atom (NumDefs.Eq (a, b, loc))) :: rev)
      | _ -> bounds, atom :: rev) (bounds, []) premises in
  List.rev rev

let rec smt_of ?(premises=Smt.formula) = function
  | Atoms ls -> Smt.conj (List.map (fun l -> Smt.atom l.atom) ls)
  | Conj fs -> Smt.conj (List.map (smt_of ~premises) fs)
  | Imp (p, f) -> "(=> " ^ premises p ^ " " ^ smt_of ~premises f ^ ")"
  | All (vs, f) -> Smt.forall vs (smt_of ~premises f)
  | Ex (vs, f) | SatEx (vs, f) -> Smt.exists vs (smt_of ~premises f)

let smt_query = smt_of ~premises:(fun p ->
    Smt.formula (List.concat_map index_equalities (opposite_bounds p)))

let rec leaves_of = function
  | Atoms ls -> ls
  | Conj fs -> List.concat_map leaves_of fs
  | Imp (_, f) | All (_, f) | Ex (_, f) | SatEx (_, f) -> leaves_of f

let is_trivial = function Atoms [] | Conj [] -> true | _ -> false

(* Keep only leaves satisfying [pred], pruning empty subtrees and
   quantifiers whose variables no longer appear. Every sort is inhabited,
   so pruning a trivial quantified subtree preserves validity. *)
let rec keep_where pred = function
  | Atoms ls -> Atoms (List.filter pred ls)
  | Conj fs ->
    (match List.filter (fun f -> not (is_trivial f))
             (List.map (keep_where pred) fs) with
     | [] -> Conj []
     | [f] -> f
     | fs -> Conj fs)
  | Imp (p, f) -> imp p (keep_where pred f)
  | All (vs, f) ->
    let f = keep_where pred f in
    if is_trivial f then Conj []
    else
      let fvs = fvs_f f in
      all (List.filter (fun v -> VarSet.mem v fvs) vs) f
  | Ex (vs, f) ->
    let f = keep_where pred f in
    if is_trivial f then Conj []
    else
      let fvs = fvs_f f in
      ex (List.filter (fun v -> VarSet.mem v fvs) vs) f
  | SatEx (vs, f) ->
    let f = keep_where pred f in
    if is_trivial f then Conj []
    else
      let fvs = fvs_f f in
      sat_ex (List.filter (fun v -> VarSet.mem v fvs) vs) f

let is_type_eq l =
  match l.atom with
  | Eqty (a, b, _) -> typ_sort a = Type_sort && typ_sort b = Type_sort
  | _ -> false

let typs_of_atom = function
  | Eqty (a, b, _) -> [a; b]
  | _ -> []

(* The constructors of the type sort used in the obligations. *)
let collect_constructors ?(lookup = index_sorts []) obligations =
  let tbl = Hashtbl.create 32 in
  let rec typ = function
    | TVar _ | Alien _ -> ()
    | Fun (a, b) -> typ a; typ b
    | TCons (c, args) ->
      let arity = List.length args in
      let actual = List.map typ_sort args in
      let sorts = match lookup c with
        | Some declared when List.length declared = arity -> declared
        | _ ->
          (match Hashtbl.find_opt tbl (c, arity) with
           | None -> actual
           | Some old -> List.map2 (fun a b -> if subsort a b then b else a) actual old) in
      Hashtbl.replace tbl (c, arity) sorts;
      List.iter typ args in
  let atom a = List.iter typ (typs_of_atom a) in
  let rec f = function
    | Atoms ls -> List.iter (fun l -> atom l.atom) ls
    | Conj fs -> List.iter f fs
    | Imp (p, g) -> List.iter atom p; f g
    | All (_, g) | Ex (_, g) | SatEx (_, g) -> f g in
  List.iter (fun ob -> List.iter atom ob.prems; f ob.goal) obligations;
  Hashtbl.replace tbl (tuple, 0) [];
  Hashtbl.fold (fun (c, _) sorts acc -> (c, sorts) :: acc) tbl []

type stats = { mutable queries : int; mutable obligations : int; mutable time : float;
               mutable quantified : int }
(* [quantified] counts the queries whose goal keeps a quantifier. *)
let stats = { queries = 0; obligations = 0; time = 0.; quantified = 0 }

let rec quantified = function
  | Atoms _ -> false
  | Conj fs -> List.exists quantified fs
  | Imp (_, f) -> quantified f
  | All _ | Ex _ | SatEx _ -> true

let rec unwitnessed_ex sort = function
  | Atoms _ | SatEx _ -> None
  | Conj fs -> List.find_map (unwitnessed_ex sort) fs
  | Imp (_, g) | All (_, g) -> unwitnessed_ex sort g
  | Ex (vs, body) ->
    let svs = List.filter (fun v -> var_sort v = sort) vs in
    if svs <> [] then Some (svs, leaves_of body)
    else unwitnessed_ex sort body

let rec reject_unwitnessed_ex sort = function
  | (Atoms _ | SatEx _) as f -> f
  | Conj fs -> Conj (List.map (reject_unwitnessed_ex sort) fs)
  | Imp (p, g) -> Imp (p, reject_unwitnessed_ex sort g)
  | All (vs, g) -> All (vs, reject_unwitnessed_ex sort g)
  | Ex (vs, body) ->
    if List.exists (fun v -> var_sort v = sort) vs then
      Atoms [{atom = CFalse dummy_loc; ctx = {item = ""; arm = None}; what = ""}]
    else
      Ex (vs, reject_unwitnessed_ex sort body)

let rec typ_has_nonlinear = function
  | TVar _ -> false
  | Fun (a, b) -> typ_has_nonlinear a || typ_has_nonlinear b
  | TCons (_, args) -> List.exists typ_has_nonlinear args
  | Alien (Num_term t) -> NumDefs.is_nonlinear_term t
  | Alien (Order_term _ | Lattice_term _) -> false

let atom_has_nonlinear = function
  | A (Num_atom a) -> NumDefs.is_nonlinear_atom a
  | Eqty (t1, t2, _) ->
    (match num_term_of t1, num_term_of t2 with
     | Some a, Some b -> NumDefs.is_nonlinear_diff a b
     | _ -> typ_has_nonlinear t1 || typ_has_nonlinear t2)
  | PredVarU (_, t, _) | NotEx (t, _) -> typ_has_nonlinear t
  | PredVarB (_, t1, t2, _) | RetType (t1, t2, _) ->
    typ_has_nonlinear t1 || typ_has_nonlinear t2
  | CFalse _ | A (Order_atom _ | Lattice_atom _) -> false

let rec f_has_nonlinear = function
  | Atoms ls -> List.exists (fun l -> atom_has_nonlinear l.atom) ls
  | Conj fs -> List.exists f_has_nonlinear fs
  | Imp (p, g) -> List.exists atom_has_nonlinear p || f_has_nonlinear g
  | All (_, g) | Ex (_, g) | SatEx (_, g) -> f_has_nonlinear g

let rec all_vars_f acc = function
  | Atoms ls -> List.fold_left (fun acc l -> VarSet.union acc (fvs_atom l.atom)) acc ls
  | Conj fs -> List.fold_left all_vars_f acc fs
  | Imp (p, g) -> all_vars_f (VarSet.union acc (fvs_formula p)) g
  | All (vs, g) | Ex (vs, g) | SatEx (vs, g) ->
    all_vars_f (VarSet.union acc (vars_of_list vs)) g

let rec has_real_existential = function
  | Atoms _ -> false
  | Conj fs -> List.exists has_real_existential fs
  | Imp (_, g) | All (_, g) -> has_real_existential g
  | Ex (vs, g) | SatEx (vs, g) ->
    List.exists (fun v -> var_sort v = Num_sort || var_sort v = Type_sort) vs
    || has_real_existential g

(** Summary of opaque SMT-LIB declarations (such as [-horn_model]
    [define-fun]s) needed by [query]'s rational-vs-real soundness guard.

    Recognised forms (closed, fail-closed):
    - Top-level: each declaration string must parse as a single
      [(define-fun <sym> ((<param> <sort>) ...) <ret-sort> <body>)] with
      SMT-LIB whitespace, [;] line comments, simple or [|quoted|] symbols,
      integer/decimal literals (at most 1000 digits), [#b]/[#x] bitvector
      literals, and parenthesis depth at most 4096. Any other command,
      trailing token, parse error, duplicate function name, or redefinition
      of a built-in operator fails closed globally ([unsafe_decl_facts] in
      [global]), affecting every obligation.
    - Per-predicate scoping: each valid [define-fun] accumulates its own
      [decl_facts] merged transitively with every earlier [define-fun] it
      references. [query] merges [global] with the facts of every predicate
      referenced by the obligation (failing closed if a referenced predicate
      is missing while declarations are non-empty).
    - Sorts: [Real], [Int], [Bool], [Ty], [Ord], [Lat], and
      [(_ BitVec <k>)] with [k > 0]. Any other sort fails closed
      ([unsafe_decl_facts]).
    - Terms accepted without setting [has_nonlinear_real]: bound variables,
      numeric and bitvector literals, [true]/[false], [Ord]/[Lat] constants
      ([O_Bot], [O_Top], [L_Bot], [L_Top], [OC_*], [LC_*], [LC_cex_*]),
      earlier [define-fun]s from the same list (matching arity and compatible
      argument sorts; nullary constant helpers retain their folded constant),
      boolean connectives ([not], [and], [or], [=>], [xor], [ite], [=],
      [distinct]), comparisons ([<], [<=], [>], [>=]), linear arithmetic
      ([+], [-], [abs], [to_real], [to_int], [is_int], [div], [mod],
      [((_ divisible <k>) <int>)] with [k > 0], [*] on [Int] or with at most
      one non-constant factor when [Real] is involved, [/] whose divisors all
      fold to nonzero rational constants within a 4096-bit folding cap),
      order/lattice/bitvector operations ([oleq], [lleq], [lleq_k*],
      [leq_k*], [ljoin], [lmeet], [bvor], [bvand], [bvnot], [concat],
      [LC_fn_*]), [Ty] constructors ([Fun], [T_*/<n>], [Ex<id>/<n>] without
      field-selector dots), parallel [let], [forall]/[exists], and term
      annotations [(! <body> ...)] whose attributes are drawn solely from
      non-semantic solver hints ([:weight <numeral>], [:qid <sym>],
      [:skolemid <sym>], [:pattern (<terms>)], [:no-pattern <term>]).
      [forall]/[exists] set [has_quantifier], and set [has_real_quantifier]
      when any binder has sort [Real], [Ty], or an unrecognised sort.
    - Known quantifier-free nonlinear [Real] operations ([*] with two or more
      non-constant numeric factors when [Real] is involved, and [/] with a
      non-constant, zero, or over-cap divisor) set [has_nonlinear_real] only.
      Constant folding stops conservatively before exceeding 4096 bits,
      degrading the folded result to non-constant [K_int]/[K_linear_real].
    - Deliberately unrecognised constructs (e.g., Z3 [lambda], [^] or other
      unallowlisted operators/functions, [Ty] field selectors, annotated
      terms with other attributes such as [:named], indexed terms other than
      [(_ divisible k)], [as], [match], string literals, duplicate
      parameters/binders, sort mismatches, and unbound symbols) fail closed
      as [unsafe_decl_facts] (setting [has_nonlinear_real], [has_quantifier],
      and [has_real_quantifier]) because opaque constructs such as Z3
      [lambda] equality can hide [Real] quantification. *)
type decl_facts = {
  has_nonlinear_real : bool;
  has_quantifier : bool;
  has_real_quantifier : bool;
}

let empty_decl_facts = {
  has_nonlinear_real = false;
  has_quantifier = false;
  has_real_quantifier = false;
}

let unsafe_decl_facts = {
  has_nonlinear_real = true;
  has_quantifier = true;
  has_real_quantifier = true;
}

let merge_decl_facts a b = {
  has_nonlinear_real = a.has_nonlinear_real || b.has_nonlinear_real;
  has_quantifier = a.has_quantifier || b.has_quantifier;
  has_real_quantifier = a.has_real_quantifier || b.has_real_quantifier;
}

type decl_summary = {
  global : decl_facts;
  by_name : (string, decl_facts) Hashtbl.t;
  has_decls : bool;
}

let empty_decl_summary = {
  global = empty_decl_facts;
  by_name = Hashtbl.create 0;
  has_decls = false;
}

let decl_facts_of_summary summary =
  Hashtbl.fold (fun _ f acc -> merge_decl_facts acc f) summary.by_name summary.global

let decl_facts_for_pred summary name =
  match Hashtbl.find_opt summary.by_name name with
  | Some f -> merge_decl_facts summary.global f
  | None -> if summary.has_decls then unsafe_decl_facts else summary.global

module Decl_analyzer = struct
  type sexpr =
    | Sym of string
    | Int_lit of string
    | Dec_lit of string * string
    | Bv_lit
    | Str_lit
    | List of sexpr list

  let is_digit = function '0'..'9' -> true | _ -> false
  let is_hex = function '0'..'9' | 'a'..'f' | 'A'..'F' -> true | _ -> false
  let is_sym_char = function
    | 'A'..'Z' | 'a'..'z' | '0'..'9'
    | '~' | '!' | '@' | '$' | '%' | '^' | '&' | '*' | '_'
    | '-' | '+' | '=' | '<' | '>' | '.' | '?' | '/' -> true
    | _ -> false

  let is_delim s i =
    i >= String.length s ||
    match s.[i] with ' ' | '\t' | '\n' | '\r' | '(' | ')' | ';' -> true | _ -> false

  type token =
    | LParen
    | RParen
    | Atom of sexpr

  let tokenize s =
    let n = String.length s in
    let rec skip_ws i =
      if i >= n then n else
      match s.[i] with
      | ' ' | '\t' | '\n' | '\r' -> skip_ws (i + 1)
      | ';' ->
        let rec skip_line j =
          if j >= n then n
          else if s.[j] = '\n' then skip_ws (j + 1)
          else skip_line (j + 1) in
        skip_line (i + 1)
      | _ -> i in
    let rec scan i acc =
      let i = skip_ws i in
      if i >= n then Ok (List.rev acc) else
      match s.[i] with
      | '(' -> scan (i + 1) (LParen :: acc)
      | ')' -> scan (i + 1) (RParen :: acc)
      | '|' ->
        let rec close j =
          if j >= n || s.[j] = '\\' then None
          else if s.[j] = '|' then Some j
          else close (j + 1) in
        (match close (i + 1) with
         | None -> Error ()
         | Some stop ->
           scan (stop + 1) (Atom (Sym (String.sub s (i + 1) (stop - i - 1))) :: acc))
      | '"' ->
        let rec close j =
          if j >= n then None
          else if s.[j] = '"' then
            if j + 1 < n && s.[j + 1] = '"' then close (j + 2)
            else Some j
          else close (j + 1) in
        (match close (i + 1) with
         | None -> Error ()
         | Some stop -> scan (stop + 1) (Atom Str_lit :: acc))
      | '#' ->
        if i + 2 >= n then Error () else
        let pred = match s.[i + 1] with
          | 'b' -> Some (function '0' | '1' -> true | _ -> false)
          | 'x' -> Some is_hex
          | _ -> None in
        (match pred with
         | None -> Error ()
         | Some ok ->
           let rec digits j = if j < n && ok s.[j] then digits (j + 1) else j in
           let stop = digits (i + 2) in
           if stop = i + 2 || not (is_delim s stop) then Error ()
           else scan stop (Atom Bv_lit :: acc))
      | '0'..'9' ->
        let rec digits j = if j < n && is_digit s.[j] then digits (j + 1) else j in
        let j = digits i in
        if j < n && s.[j] = '.' then
          let k = digits (j + 1) in
          if k = j + 1 || not (is_delim s k) then Error ()
          else
            let a = String.sub s i (j - i)
            and b = String.sub s (j + 1) (k - j - 1) in
            scan k (Atom (Dec_lit (a, b)) :: acc)
        else if is_delim s j then
          scan j (Atom (Int_lit (String.sub s i (j - i))) :: acc)
        else Error ()
      | ':' ->
        let rec rest j = if j < n && is_sym_char s.[j] then rest (j + 1) else j in
        let stop = rest (i + 1) in
        if stop = i + 1 || not (is_delim s stop) then Error ()
        else scan stop (Atom (Sym (String.sub s i (stop - i))) :: acc)
      | c when is_sym_char c ->
        let rec rest j = if j < n && is_sym_char s.[j] then rest (j + 1) else j in
        let stop = rest (i + 1) in
        if not (is_delim s stop) then Error ()
        else scan stop (Atom (Sym (String.sub s i (stop - i))) :: acc)
      | _ -> Error () in
    scan 0 []

  let max_depth = 4096
  let max_lit_digits = 1000
  let max_const_bits = 4096

  let parse_one s =
    match tokenize s with
    | Error () -> Error ()
    | Ok toks ->
      let rec parse_expr depth = function
        | _ when depth > max_depth -> Error ()
        | Atom e :: rest -> Ok (e, rest)
        | LParen :: rest -> parse_list (depth + 1) [] rest
        | RParen :: _ | [] -> Error ()
      and parse_list depth acc = function
        | RParen :: rest -> Ok (List (List.rev acc), rest)
        | [] -> Error ()
        | toks ->
          match parse_expr depth toks with
          | Error () -> Error ()
          | Ok (e, rest) -> parse_list depth (e :: acc) rest in
      match parse_expr 0 toks with
      | Ok (e, []) -> Ok e
      | _ -> Error ()

  type decl_sort =
    | S_real
    | S_int
    | S_bool
    | S_ty
    | S_other
    | S_unknown

  type expr_kind =
    | K_const_int of Num.num
    | K_int
    | K_const_real of Num.num
    | K_linear_real
    | K_bool
    | K_other

  let num_bits q =
    let r = Num.ratio_of_num q in
    max (Big_int.num_bits_big_int (Ratio.numerator_ratio r))
        (Big_int.num_bits_big_int (Ratio.denominator_ratio r))

  let num_of_int_lit s =
    if String.length s > max_lit_digits then None
    else Some (Num.num_of_big_int (Big_int.big_int_of_string s))

  let is_positive_numeral s =
    String.exists (fun c -> c <> '0') s

  let num_of_dec_lit a b =
    if String.length a + String.length b > max_lit_digits then None
    else
      let num_bi = Big_int.big_int_of_string (a ^ b) in
      let den_bi = Big_int.power_int_positive_int 10 (String.length b) in
      Some (Num.div_num (Num.num_of_big_int num_bi) (Num.num_of_big_int den_bi))

  let add_bounded a b =
    if num_bits a + num_bits b + 1 > max_const_bits then None
    else
      let c = Num.add_num a b in
      if num_bits c > max_const_bits then None else Some c

  let sub_bounded a b =
    if num_bits a + num_bits b + 1 > max_const_bits then None
    else
      let c = Num.sub_num a b in
      if num_bits c > max_const_bits then None else Some c

  let mul_bounded a b =
    if num_bits a + num_bits b > max_const_bits then None
    else
      let c = Num.mult_num a b in
      if num_bits c > max_const_bits then None else Some c

  let div_bounded a b =
    if Num.sign_num b = 0 || num_bits a + num_bits b > max_const_bits then None
    else
      let c = Num.div_num a b in
      if num_bits c > max_const_bits then None else Some c

  let fold_bounded f init xs =
    List.fold_left (fun acc x ->
        match acc with
        | None -> None
        | Some a -> f a x) (Some init) xs

  let parse_sort = function
    | Sym "Real" -> S_real
    | Sym "Int" -> S_int
    | Sym "Bool" -> S_bool
    | Sym "Ty" -> S_ty
    | Sym ("Ord" | "Lat") -> S_other
    | List [Sym "_"; Sym "BitVec"; Int_lit k] when is_positive_numeral k -> S_other
    | _ -> S_unknown

  let kind_of_sort = function
    | S_real -> K_linear_real
    | S_int -> K_int
    | S_bool -> K_bool
    | S_ty | S_other -> K_other
    | S_unknown -> K_linear_real

  let is_int_kind = function K_const_int _ | K_int -> true | _ -> false
  let is_numeric_kind = function
    | K_const_int _ | K_int | K_const_real _ | K_linear_real -> true
    | _ -> false

  let compat_with_sort s k =
    match s, k with
    | S_real, (K_const_int _ | K_int | K_const_real _ | K_linear_real) -> true
    | S_int, (K_const_int _ | K_int) -> true
    | S_bool, K_bool -> true
    | (S_ty | S_other), K_other -> true
    | _ -> false

  let builtin_names = [
    "define-fun"; "let"; "forall"; "exists"; "_"; "!"; "as"; "match";
    "true"; "false"; "not"; "and"; "or"; "=>"; "xor"; "ite"; "="; "distinct";
    "<"; "<="; ">"; ">="; "+"; "-"; "*"; "/"; "div"; "mod"; "abs";
    "to_real"; "to_int"; "is_int";
    "O_Bot"; "O_Top"; "oleq"; "L_Bot"; "L_Top"; "ljoin"; "lmeet"; "lleq";
    "bvor"; "bvand"; "bvnot"; "concat"; "Fun";
  ]

  let all_digits s i stop =
    let rec go j = j >= stop || (is_digit s.[j] && go (j + 1)) in
    i < stop && go i

  let is_ty_ctor_sym ~arity s =
    if s = "Fun" then arity = 2
    else if not (String.contains s '.') then
      match String.rindex_opt s '/' with
      | Some slash when all_digits s (slash + 1) (String.length s) ->
        let valid_head =
          String.starts_with ~prefix:"T_" s && slash > 2
          || (String.starts_with ~prefix:"Ex" s && all_digits s 2 slash) in
        if not valid_head then false else
        (match int_of_string_opt (String.sub s (slash + 1) (String.length s - slash - 1)) with
         | Some n -> n = arity
         | None -> false)
      | _ -> false
    else false

  let is_lat_scoped_op s =
    let check prefix =
      String.starts_with ~prefix s
      && all_digits s (String.length prefix) (String.length s) in
    check "lleq_k" || check "leq_k"

  type def_entry = {
    param_sorts : decl_sort list;
    ret_sort : decl_sort;
    const_val : expr_kind option;
    facts : decl_facts;
  }

  let analyze declarations =
    if declarations = [] then empty_decl_summary else
    let global = ref empty_decl_facts in
    let by_name : (string, decl_facts) Hashtbl.t = Hashtbl.create 16 in
    let defined : (string, def_entry) Hashtbl.t = Hashtbl.create 16 in
    let analyze_one decl =
      match parse_one decl with
      | Ok (List [Sym "define-fun"; Sym name; List params; ret_e; body])
        when not (List.mem name builtin_names) && not (Hashtbl.mem defined name) ->
        let facts = ref empty_decl_facts in
        let add_facts f = facts := merge_decl_facts !facts f in
        let mark_nonlinear () =
          facts := { !facts with has_nonlinear_real = true } in
        let fail_closed () = add_facts unsafe_decl_facts in
        let rec check_expr env = function
          | Int_lit s ->
            (match num_of_int_lit s with
             | Some q -> K_const_int q
             | None -> K_int)
          | Dec_lit (a, b) ->
            (match num_of_dec_lit a b with
             | Some q -> K_const_real q
             | None -> K_linear_real)
          | Bv_lit -> K_other
          | Str_lit -> fail_closed (); K_linear_real
          | Sym s ->
            (match List.assoc_opt s env with
             | Some k -> k
             | None ->
               match Hashtbl.find_opt defined s with
               | Some ({ param_sorts = []; ret_sort; const_val; facts = callee_facts }) ->
                 add_facts callee_facts;
                 (match const_val with
                  | Some k -> k
                  | None -> kind_of_sort ret_sort)
               | Some _ -> fail_closed (); K_linear_real
               | None ->
                 if s = "true" || s = "false" || String.starts_with ~prefix:"LC_cex_" s then K_bool
                 else if s = "O_Bot" || s = "O_Top" || s = "L_Bot" || s = "L_Top"
                         || String.starts_with ~prefix:"OC_" s
                         || (String.starts_with ~prefix:"LC_" s
                             && not (String.starts_with ~prefix:"LC_fn_" s))
                         || is_ty_ctor_sym ~arity:0 s then K_other
                 else (fail_closed (); K_linear_real))
          | List [] -> fail_closed (); K_linear_real
          | List (Sym "let" :: List bindings :: [body]) ->
            let seen = Hashtbl.create (List.length bindings) in
            let ok = ref (bindings <> []) in
            let new_bindings = List.filter_map (function
                | List [Sym v; e] ->
                  let k = check_expr env e in
                  if Hashtbl.mem seen v then (ok := false; None)
                  else (Hashtbl.add seen v (); Some (v, k))
                | other ->
                  ignore (check_expr env other);
                  ok := false;
                  None) bindings in
            if not !ok then fail_closed ();
            check_expr (new_bindings @ env) body
          | List (Sym ("forall" | "exists") :: rest) ->
            facts := { !facts with has_quantifier = true };
            (match rest with
             | [List binders; body] ->
               let seen = Hashtbl.create (List.length binders) in
               let ok = ref (binders <> []) in
               let bound = List.filter_map (function
                   | List [Sym v; sort_e] ->
                     let s = parse_sort sort_e in
                     (match s with
                      | S_real | S_ty -> facts := { !facts with has_real_quantifier = true }
                      | S_unknown -> fail_closed ()
                      | S_int | S_bool | S_other -> ());
                     if Hashtbl.mem seen v then (ok := false; None)
                     else (Hashtbl.add seen v (); Some (v, kind_of_sort s))
                   | _ ->
                     ok := false;
                     None) binders in
               if not !ok then fail_closed ();
               let bk = check_expr (bound @ env) body in
               if bk <> K_bool then fail_closed ();
               K_bool
             | _ ->
               fail_closed ();
               List.iter (fun e -> ignore (check_expr env e)) rest;
               K_bool)
          | List (Sym "!" :: body :: attrs) when attrs <> [] ->
            let rec check_attrs = function
              | [] -> true
              | Sym ":weight" :: Int_lit _ :: rest -> check_attrs rest
              | Sym (":qid" | ":skolemid") :: Sym _ :: rest -> check_attrs rest
              | Sym ":pattern" :: List _ :: rest -> check_attrs rest
              | Sym ":no-pattern" :: _ :: rest -> check_attrs rest
              | _ -> false in
            if not (check_attrs attrs) then fail_closed ();
            check_expr env body
          | List [List [Sym "_"; Sym "divisible"; Int_lit k]; e]
            when is_positive_numeral k ->
            let k = check_expr env e in
            if not (is_int_kind k) then fail_closed ();
            K_bool
          | List (Sym op :: args) ->
            let ks = List.map (check_expr env) args in
            (match op, ks with
             | "not", [K_bool] -> K_bool
             | ("and" | "or"), (_ :: _ as ks) when List.for_all ((=) K_bool) ks -> K_bool
             | ("=>" | "xor"), (_ :: _ :: _ as ks) when List.for_all ((=) K_bool) ks -> K_bool
             | "ite", [K_bool; t; e] ->
               (match t, e with
                | K_bool, K_bool -> K_bool
                | (K_const_int _ | K_int), (K_const_int _ | K_int) -> K_int
                | a, b when is_numeric_kind a && is_numeric_kind b -> K_linear_real
                | K_other, K_other -> K_other
                | _ -> fail_closed (); K_linear_real)
             | ("=" | "distinct"), (_ :: _ :: _ as ks) ->
               let all_ok =
                 List.for_all ((=) K_bool) ks
                 || List.for_all is_numeric_kind ks
                 || List.for_all ((=) K_other) ks in
               if not all_ok then fail_closed ();
               K_bool
             | ("<" | "<=" | ">" | ">="), (_ :: _ :: _ as ks) ->
               if not (List.for_all is_numeric_kind ks) then fail_closed ();
               K_bool
             | "+", (_ :: _ as ks) when List.for_all is_numeric_kind ks ->
               if List.for_all (function K_const_int _ -> true | _ -> false) ks then
                 let qs = List.map (function K_const_int q -> q | _ -> assert false) ks in
                 (match fold_bounded add_bounded (Num.num_of_int 0) qs with
                  | Some q -> K_const_int q
                  | None -> K_int)
               else if List.for_all is_int_kind ks then K_int
               else if List.for_all (function K_const_int _ | K_const_real _ -> true | _ -> false) ks then
                 let qs = List.map (function
                     | K_const_int q | K_const_real q -> q | _ -> assert false) ks in
                 (match fold_bounded add_bounded (Num.num_of_int 0) qs with
                  | Some q -> K_const_real q
                  | None -> K_linear_real)
               else K_linear_real
             | "-", (first :: rest as ks) when List.for_all is_numeric_kind ks ->
               let fold_sub q0 qs =
                 if qs = [] then Some (Num.minus_num q0)
                 else fold_bounded sub_bounded q0 qs in
               if List.for_all (function K_const_int _ -> true | _ -> false) ks then
                 let q0 = match first with K_const_int q -> q | _ -> assert false in
                 let qs = List.map (function K_const_int q -> q | _ -> assert false) rest in
                 (match fold_sub q0 qs with Some q -> K_const_int q | None -> K_int)
               else if List.for_all is_int_kind ks then K_int
               else if List.for_all (function K_const_int _ | K_const_real _ -> true | _ -> false) ks then
                 let val_of = function K_const_int q | K_const_real q -> q | _ -> assert false in
                 (match fold_sub (val_of first) (List.map val_of rest) with
                  | Some q -> K_const_real q
                  | None -> K_linear_real)
               else K_linear_real
             | "*", (_ :: _ as ks) when List.for_all is_numeric_kind ks ->
               if List.for_all (function K_const_int _ -> true | _ -> false) ks then
                 let qs = List.map (function K_const_int q -> q | _ -> assert false) ks in
                 (match fold_bounded mul_bounded (Num.num_of_int 1) qs with
                  | Some q -> K_const_int q
                  | None -> K_int)
               else if List.for_all is_int_kind ks then K_int
               else
                 let non_const = List.fold_left (fun n -> function
                     | K_const_int _ | K_const_real _ -> n
                     | K_int | K_linear_real -> n + 1
                     | K_bool | K_other -> n + 2) 0 ks in
                 if non_const = 0 then
                   let qs = List.map (function
                       | K_const_int q | K_const_real q -> q | _ -> assert false) ks in
                   (match fold_bounded mul_bounded (Num.num_of_int 1) qs with
                    | Some q -> K_const_real q
                    | None -> K_linear_real)
                 else if non_const = 1 then K_linear_real
                 else (mark_nonlinear (); K_linear_real)
             | "/", (first :: (_ :: _ as divs)) when List.for_all is_numeric_kind (first :: divs) ->
               let nonzero_const = function
                 | K_const_int q | K_const_real q when Num.sign_num q <> 0 -> Some q
                 | _ -> None in
               let div_qs = List.map nonzero_const divs in
               if List.exists Option.is_none div_qs then (mark_nonlinear (); K_linear_real)
               else
                 (match first with
                  | K_const_int q | K_const_real q ->
                    (match fold_bounded div_bounded q (List.map Option.get div_qs) with
                     | Some r -> K_const_real r
                     | None -> K_linear_real)
                  | K_int | K_linear_real -> K_linear_real
                  | K_bool | K_other -> assert false)
             | ("div" | "mod"), [a; b] when is_int_kind a && is_int_kind b -> K_int
             | "abs", [K_const_int q] -> K_const_int (Num.abs_num q)
             | "abs", [K_int] -> K_int
             | "abs", [K_const_real q] -> K_const_real (Num.abs_num q)
             | "abs", [K_linear_real] -> K_linear_real
             | "to_real", [K_const_int q] -> K_const_real q
             | "to_real", [K_int] -> K_linear_real
             | "to_int", [k] when is_numeric_kind k -> K_int
             | "is_int", [k] when is_numeric_kind k -> K_bool
             | ("oleq" | "lleq"), [K_other; K_other] -> K_bool
             | op, [K_other; K_other] when is_lat_scoped_op op -> K_bool
             | ("ljoin" | "lmeet" | "bvor" | "bvand" | "concat"), (_ :: _ :: _ as ks)
               when List.for_all ((=) K_other) ks -> K_other
             | "bvnot", [K_other] -> K_other
             | op, [K_bool] when String.starts_with ~prefix:"LC_fn_" op -> K_other
             | op, ks when is_ty_ctor_sym ~arity:(List.length ks) op -> K_other
             | op, ks ->
               (match Hashtbl.find_opt defined op with
                | Some ({ param_sorts; ret_sort; facts = callee_facts; _ })
                  when List.length param_sorts = List.length ks
                       && List.for_all2 compat_with_sort param_sorts ks ->
                  add_facts callee_facts;
                  kind_of_sort ret_sort
                | _ -> fail_closed (); K_linear_real))
          | List (head :: args) ->
            ignore (check_expr env head);
            List.iter (fun a -> ignore (check_expr env a)) args;
            fail_closed ();
            K_linear_real in
        let ret = parse_sort ret_e in
        if ret = S_unknown then fail_closed ();
        let seen = Hashtbl.create (List.length params) in
        let ok = ref true in
        let param_info = List.filter_map (function
            | List [Sym v; sort_e] ->
              let s = parse_sort sort_e in
              if s = S_unknown then fail_closed ();
              if Hashtbl.mem seen v then (ok := false; None)
              else (Hashtbl.add seen v (); Some (v, s))
            | _ -> ok := false; None) params in
        if not !ok then fail_closed ();
        let env = List.map (fun (v, s) -> v, kind_of_sort s) param_info in
        let bk = check_expr env body in
        if not (compat_with_sort ret bk) then fail_closed ();
        let const_val =
          if params = [] && !ok && !facts = empty_decl_facts then
            match ret, bk with
            | S_real, (K_const_int q | K_const_real q) -> Some (K_const_real q)
            | S_int, K_const_int q -> Some (K_const_int q)
            | _ -> None
          else None in
        Hashtbl.replace by_name name !facts;
        if !ok && ret <> S_unknown then
          Hashtbl.add defined name {
            param_sorts = List.map snd param_info;
            ret_sort = ret;
            const_val;
            facts = !facts;
          }
      | _ -> global := unsafe_decl_facts in
    List.iter analyze_one declarations;
    { global = !global; by_name; has_decls = true }
end

let analyze_declarations = Decl_analyzer.analyze

let pred_name_of_id id =
  match Hashtbl.find_opt Smt.predicates id with
  | Some (name, _) -> Smt.escape name
  | None -> "P" ^ string_of_int id

let facts_for_obligation summary ob goal =
  if not summary.has_decls then summary.global else
  let acc = ref summary.global in
  let seen = Hashtbl.create 8 in
  let add_atom = function
    | PredVarU (id, TCons (c, _), _) when id >= 0 && c = tuple ->
      if not (Hashtbl.mem seen id) then (
        Hashtbl.add seen id ();
        acc := merge_decl_facts !acc (decl_facts_for_pred summary (pred_name_of_id id)))
    | _ -> () in
  let rec add_f = function
    | Atoms ls -> List.iter (fun l -> add_atom l.atom) ls
    | Conj fs -> List.iter add_f fs
    | Imp (p, g) -> List.iter add_atom p; add_f g
    | All (_, g) | Ex (_, g) | SatEx (_, g) -> add_f g in
  List.iter add_atom ob.prems;
  add_f goal;
  !acc

let query ?deadline ?(decl_summary = empty_decl_summary) solver ob goal =
  let expired = match deadline with
    | Some d -> Unix.gettimeofday () >= d
    | None -> false in
  if expired then Smt.Unknown (Smt.Single "timeout") else
  (stats.queries <- stats.queries + 1;
   let decl_facts = facts_for_obligation decl_summary ob goal in
   let has_nonlinear_ob =
     List.exists atom_has_nonlinear ob.prems || f_has_nonlinear goal in
   let all_ob_vars =
     all_vars_f (VarSet.union (vars_of_list ob.univ) (fvs_formula ob.prems)) goal in
   let has_nonlinear_real_ob =
     decl_facts.has_nonlinear_real
     || (has_nonlinear_ob && not !Smt.int_mode &&
         VarSet.exists (fun v -> var_sort v = Num_sort) all_ob_vars) in
   let quantified_decls = !quantified_declarations || decl_facts.has_quantifier in
   let free = VarSet.diff
       (VarSet.union (fvs_formula ob.prems) (fvs_f goal)) (vars_of_list ob.univ) in
   match ob.univ, ob.prems, goal with
   | [], [], (Ex (us, g) | SatEx (us, g)) when not quantified_decls
                          && VarSet.is_empty free && not (quantified g) ->
     (* A closed existential holds iff its body is satisfiable.
        Over nonlinear [Real], a model can use irrational coordinates, so [Sat]
        cannot witness a rational point, while [Unsat] still refutes it. *)
     Smt.push solver;
     List.iter (Smt.declare_const solver) (VarSet.elements (fvs_f g));
     Smt.assert_ solver (smt_query g);
     let answer = match Smt.check ?deadline solver with
       | Smt.Sat ->
         if has_nonlinear_real_ob then Smt.Unknown (Smt.Single "nonlinear rational witness")
         else Smt.Unsat
       | Smt.Unsat -> Smt.Sat
       | Smt.Unknown _ as answer -> answer in
     Smt.pop solver;
     ignore us;
     answer
   | _ ->
   if has_nonlinear_real_ob && (has_real_existential goal || decl_facts.has_real_quantifier) then
     Smt.Unknown (Smt.Single (if has_real_existential goal then "nonlinear rational existential"
                              else "nonlinear rational quantifier in declarations"))
   else begin
     if quantified goal then stats.quantified <- stats.quantified + 1;
     Smt.push solver;
     List.iter (Smt.declare_const solver) (ob.univ @ VarSet.elements free);
     (* These premises are outside the binders, so opposite bounds need no
        rewrite for quantifier elimination. *)
     List.iter (fun a -> Smt.assert_ solver (Smt.atom a))
       (List.concat_map index_equalities ob.prems);
     Smt.assert_ solver ("(not " ^ smt_query goal ^ ")");
     let raw =
       Smt.check ?deadline ~quantified:(quantified_decls || quantified goal)
         ~default_first:(quantified_decls || has_nonlinear_ob || decl_facts.has_nonlinear_real) solver in
     Smt.pop solver;
     match raw with
     | Smt.Sat when has_nonlinear_real_ob ->
       Smt.Unknown (Smt.Single "nonlinear rational countermodel")
     | answer -> answer
   end)

(** {2 Deriving the invariants}

    A bound enters round [r] of a family's invariant when every constructor
    of the family implies it at its result indices, from its own numeric
    guard and the round [r - 1] invariants of its fields. Round 0 is empty,
    and the rounds stop when one adds nothing.

    Why every value satisfies the result. A value of type [D(ī)] is a
    constructor [K] of [D] applied to values, at an instance whose guard
    holds, whose result indices are [ī], and whose fields have the field
    types: the meaning the match rule already gives a datatype. The proof
    is by induction on the round, never on the value: a bound of round [r]
    follows from the guard of the value's constructor and from the bounds of
    round [r - 1] on its fields, which hold of every value by induction. So
    the result holds of cyclic values too. A bound that only a field's own
    bound of the same round establishes, such as [0 ≤ n] for a tower of
    successors, never enters, and rightly: [let rec t = Step t] has every
    index. *)

(* The numeric part of a constructor's guard. Dropping the rest only
   weakens the premise. *)
let numeric phi = List.filter (function
    | A (Num_atom _) | CFalse _ -> true
    | Eqty (a, b, _) -> num_term_of a <> None && num_term_of b <> None
    | _ -> false) phi

(* The candidate bounds of each family, with that family's constructors. *)
let invariant_candidates annot =
  let rules d = List.filter_map (function
      | IValConstr (_, _, _, phi, args, c_n, c_args, _, loc) when c_n = d ->
        Some (numeric phi, args, c_args, loc)
      | _ -> None) annot in
  List.filter_map (function
      (* A literal is a value of [Num] that no constructor builds. *)
      | ITypConstr (_, (CNam _ as d), sorts, _)
        when List.exists is_numeric_sort sorts && d <> numtype && d <> integertype ->
        let positions = None :: List.filter_map (fun x -> x)
            (List.mapi (fun i s -> if is_numeric_sort s then Some (Some i) else None) sorts) in
        let pool = List.concat_map (fun l -> List.filter_map (fun r ->
            if l = r then None else Some (l, r)) positions) positions in
        (match rules d with [] -> None | rules -> Some (d, pool, rules))
      | _ -> None) annot

(** A query that the solver cannot decide derives no bound, and marks the
    derivation incomplete so a subsequent failure under weaker premises is
    reported as undecided rather than refuted. *)
let solve_invariants_status solver families : invariants * bool =
  let complete = ref true in
  let holds previous (guard, fields, c_args, loc) bound =
    match bound_atom c_args loc bound with
    | None -> false
    | Some atom ->
      let goal = Atoms [{atom; ctx = {item = "an invariant"; arm = None};
                         what = "invariant"}] in
      let prems = guard @ List.concat_map (value_facts previous loc) fields in
      match query solver {univ = []; prems; goal} goal with
      | Smt.Unsat -> true
      | Smt.Sat -> false
      | Smt.Unknown _ -> complete := false; false in
  let rec close previous =
    let next = List.map (fun (d, pool, rules) ->
        let prior = try List.assoc d previous with Not_found -> [] in
        d, List.filter (fun bound -> List.mem bound prior ||
                                     List.for_all (fun r -> holds previous r bound) rules)
          pool) families in
    if next = previous then next else close next in
  let invariants =
    List.filter (fun (_, bounds) -> bounds <> [])
      (close (List.map (fun (d, _, _) -> d, []) families)) in
  invariants, !complete

let solve_invariants solver families : invariants =
  fst (solve_invariants_status solver families)

let pr_invariant ppf (d, bounds) =
  let pos = function None -> "0" | Some i -> "#" ^ string_of_int i in
  Format.fprintf ppf "%s: %s" (cns_str d)
    (String.concat " ∧ " (List.map (fun (l, r) -> pos l ^ " ≤ " ^ pos r) bounds))

let pr_place ppf loc =
  let col = loc.beg_pos.Lexing.pos_cnum - loc.beg_pos.Lexing.pos_bol in
  Format.fprintf ppf "line %d, column %d" loc.beg_pos.Lexing.pos_lnum col

let describe ?(decided=true) ?(blamed=true) (leaf : leaf) =
  let where = match leaf.ctx.arm with
    | None -> leaf.ctx.item
    | Some arm -> Format.asprintf "the arm at %a of %s" pr_place arm leaf.ctx.item in
  if not blamed then
    match leaf.atom with
    | CFalse _ when leaf.what = "assert false" ->
      "the branch ending in assert false, in " ^ where
    | atom ->
      Format.asprintf "%s (%s), in %s" (pr_to_str pr_atom atom) leaf.what where
  else
  match leaf.atom with
  | CFalse _ when decided && leaf.what = "assert false" ->
    "the branch ending in assert false is reachable: its premises do not \
     contradict each other under the inferred types, in " ^ where
  | CFalse _ when leaf.what = "assert false" ->
    "the branch ending in assert false may be reachable: the solver could \
     not show that its premises contradict each other, in " ^ where
  | atom ->
    Format.asprintf "%s does not follow (%s), in %s" (pr_to_str pr_atom atom)
      leaf.what where

let failure_reason = function
  | Smt.Sat -> ""
  | Smt.Unknown reason ->
    let detail = Smt.format_unknown_reason reason in
    (match Smt.classify_unknown reason with
     | Smt.Resource_limit ->
       " [the solver ran out of its resource limit: " ^ detail ^ "; see -check_rlimit]"
     | Smt.Timeout ->
       " [the solver timed out: " ^ detail ^ "; see -check_timeout]"
     | Smt.Ambiguous ->
       " [the solver stopped with an ambiguous reason: " ^ detail
       ^ "; see -check_rlimit and -check_timeout]"
     | Smt.Other ->
       if String.trim detail = "" then " [the solver answered unknown]"
       else " [the solver answered unknown: " ^ detail ^ "]")
  | Smt.Unsat -> assert false

(* Wall-clock time in milliseconds shared by the diagnosis queries of one
   program check. [None] disables the timer. A timed budget is spent when
   less than one millisecond remains. *)
type diag_budget = { mutable remaining_ms : float option }

let new_diag_budget timeout_ms =
  { remaining_ms =
      if timeout_ms = 0 then None else Some (float_of_int (max 0 timeout_ms)) }

let diag_exhausted budget =
  match budget.remaining_ms with Some ms -> ms < 1. | None -> false

(* The solver's resource limit bounds each diagnosis sub-query. With a
   timer, building the filtered goal and solving it share a deadline and
   both spend [budget]. A spent budget skips both steps. *)
let diag_query ~decl_summary budget solver ob make_goal =
  match budget.remaining_ms with
  | Some ms when ms < 1. -> None
  | None -> Some (query ~decl_summary solver ob (make_goal ()))
  | Some remaining_ms ->
    let start = Unix.gettimeofday () in
    let deadline = start +. remaining_ms /. 1000. in
    let goal = make_goal () in
    let answer = query ~deadline ~decl_summary solver ob goal in
    let elapsed_ms = max 0. ((Unix.gettimeofday () -. start) *. 1000.) in
    budget.remaining_ms <- Some (max 0. (remaining_ms -. elapsed_ms));
    Some answer

(* The description of a failing obligation whose initial check returned
   [answer], with a location. All follow-up queries draw from [budget]. *)
let diagnose_failure ~budget ?(decl_summary = empty_decl_summary) solver ob answer =
  let list ?decided ?blamed ppf ls =
    Format.pp_print_list (fun ppf l ->
        Format.fprintf ppf "    %a: %s" pr_place (atom_loc l.atom)
          (describe ?decided ?blamed l))
      ppf ls in
  match answer with
  | Smt.Unsat -> assert false
  | Smt.Unknown _ ->
    (* Undecided: name the conclusions without more queries, which could
       be undecided as well. *)
    let ls = leaves_of ob.goal in
    ((match ls with
        | [l] -> describe ~decided:false l ^ failure_reason answer
        | _ -> Format.asprintf "the solver could not decide whether these \
                                conclusions hold%s:@\n%a"
                 (failure_reason answer) (list ~decided:false ?blamed:None) ls),
     atom_loc (List.hd ls).atom, false)
  | Smt.Sat ->
    let ls = leaves_of ob.goal in
    if ls = [] then assert false;
    let fallback ~exhausted candidates =
      Format.asprintf
        (if exhausted then
           "these conclusions do not all hold [diagnosis time limit reached]:@\n%a"
         else
           "no common choice of types satisfies these conclusions together:@\n%a")
        (list ?decided:None ~blamed:(not exhausted)) candidates,
      atom_loc (List.hd candidates).atom, true in
    let diagnose_scope goal fixed candidates =
      match candidates with
      | [] -> assert false
      | [l] -> describe l ^ failure_reason answer, atom_loc l.atom, true
      | _ ->
        let rec find_single = function
          | [] -> `None
          | l :: rest ->
            match diag_query ~decl_summary budget solver ob (fun () ->
                    keep_where (fun x -> fixed x || x == l) goal) with
            | None -> `Exhausted
            | Some Smt.Sat -> `Found l
            | Some (Smt.Unsat | Smt.Unknown _) -> find_single rest in
        match find_single candidates with
        | `Found l -> describe l ^ failure_reason answer, atom_loc l.atom, true
        | `Exhausted -> fallback ~exhausted:true candidates
        | `None ->
          (* The conclusions without which the others would hold. *)
          let rec find_blamed acc = function
            | [] -> `Done (List.rev acc)
            | l :: rest ->
              match diag_query ~decl_summary budget solver ob (fun () ->
                      keep_where (fun x -> x != l) goal) with
              | None -> `Exhausted
              | Some Smt.Unsat -> find_blamed (l :: acc) rest
              | Some (Smt.Unknown _) when diag_exhausted budget ->
                `Exhausted
              | Some (Smt.Sat | Smt.Unknown _) -> find_blamed acc rest in
          match find_blamed [] candidates with
          | `Exhausted -> fallback ~exhausted:true candidates
          | `Done [] -> fallback ~exhausted:false candidates
          | `Done blamed ->
            Format.asprintf
              "these conclusions cannot hold together with the others \
               sharing their choice of types:@\n%a"
              (list ?decided:None ?blamed:None) blamed,
            atom_loc (List.hd blamed).atom, true in
    (* When type equations appear beside other conclusions, test them on
       their own first. If they hold together, keep them fixed and restrict
       both blame and the no-blame fallback to [others], so already-valid
       equations that only tie existential indices to program types never
       appear in a numeric failure report. *)
    let type_eqs, others = List.partition is_type_eq ls in
    if type_eqs = [] || others = [] then
      diagnose_scope ob.goal (fun _ -> false) ls
    else
      let type_goal = lazy (keep_where is_type_eq ob.goal) in
      match diag_query ~decl_summary budget solver ob (fun () -> Lazy.force type_goal) with
      | None -> fallback ~exhausted:true ls
      | Some Smt.Unsat -> diagnose_scope ob.goal is_type_eq others
      | Some Smt.Sat -> diagnose_scope (Lazy.force type_goal) (fun _ -> false) type_eqs
      | Some (Smt.Unknown _) when diag_exhausted budget ->
        fallback ~exhausted:true ls
      | Some (Smt.Unknown _) -> diagnose_scope ob.goal (fun _ -> false) ls

let eliminate_premise_eqs ob =
  let univ_set = vars_of_list ob.univ in
  let _, sb, _ = one_point univ_set
      (List.map (fun atom -> {atom; ctx = {item = ""; arm = None}; what = ""}) ob.prems) in
  if VarMap.is_empty sb then ob.goal
  else
    let goal', _, _ = subst_f_pruning sb ob.goal in
    simplify goal'

let check_term_witness ?(decl_summary = empty_decl_summary) sort solver ob =
  let goal = eliminate_premise_eqs ob in
  match unwitnessed_ex sort goal with
  | None -> None
  | Some (_, ls) ->
    match query ~decl_summary solver ob (reject_unwitnessed_ex sort goal) with
    | Smt.Unsat -> None
    | (Smt.Sat | Smt.Unknown _) as answer ->
      let ls = if ls <> [] then ls else leaves_of goal in
      let loc, where = match ls with
        | l :: _ ->
          let w = match l.ctx.arm with
            | None -> l.ctx.item
            | Some arm -> Format.asprintf "the arm at %a of %s" pr_place arm l.ctx.item in
          atom_loc l.atom, Some w
        | [] -> dummy_loc, None in
      Some (answer, loc, where)

let unwitnessed_failure sort loc where answer =
  let place = match where with
    | None -> ""
    | Some w -> ", in " ^ w in
  let detail = match sort with
    | Order_sort ->
      "order existential requires a term witness (variable in scope or declared constant)"
    | Lattice_sort ->
      "lattice existential requires a term witness (lattice term over variables in scope and declared constants)"
    | _ -> assert false in
  detail ^ place ^ failure_reason answer, loc, (answer = Smt.Sat)

let check_term_witnesses ?(decl_summary = empty_decl_summary) solver ob =
  match check_term_witness ~decl_summary Order_sort solver ob with
  | Some (answer, loc, where) -> Some (Order_sort, answer, loc, where)
  | None ->
    match check_term_witness ~decl_summary Lattice_sort solver ob with
    | Some (answer, loc, where) -> Some (Lattice_sort, answer, loc, where)
    | None -> None

let diagnose ?(budget = new_diag_budget !timeout_ms) ?(decl_summary = empty_decl_summary) solver ob =
  match query ~decl_summary solver ob ob.goal with
  | Smt.Unsat ->
    (match check_term_witnesses ~decl_summary solver ob with
     | Some (sort, answer, loc, where) -> Some (unwitnessed_failure sort loc where answer)
     | None -> None)
  | (Smt.Sat | Smt.Unknown _) as answer ->
    Some (diagnose_failure ~budget ~decl_summary solver ob answer)

(* At most this many failures are reported. *)
let max_reported = 4

(* The failures of [obligations], until [limit] failures. *)
let failures_of ?(limit=max_reported) ?(budget = new_diag_budget !timeout_ms)
    ?(decl_summary = empty_decl_summary) solver obligations =
  List.rev (List.fold_left (fun acc ob ->
      if List.length acc >= limit then acc else
      match diagnose ~budget ~decl_summary solver ob with
      | None -> acc
      | Some failure -> failure :: acc) [] obligations)

let report failures =
  let refuted = List.exists (fun (_, _, r) -> r) failures in
  match failures with
  | [] -> ()
  | [detail, loc, _] -> raise (Rejected {msg = rejection_message ~refuted detail; loc; refuted})
  | ((_, loc, _) :: _) as all ->
    let detail = Format.asprintf "%d obligations fail:@\n%a"
        (List.length all)
        (Format.pp_print_list (fun ppf (msg, loc, _) ->
             Format.fprintf ppf "  %a: %s" pr_place loc msg)) all in
    raise (Rejected {msg = rejection_message ~refuted detail; loc; refuted})

let obligations_of items =
  List.concat_map (fun (_, f) -> List.rev (split [] [] [] (simplify f))) items

let check_all ?(budget = new_diag_budget !timeout_ms) ?(decl_summary = empty_decl_summary) solver obligations =
  report (failures_of ~budget ~decl_summary solver obligations)

(* The items of [annot] in order, each with whether it assumes an
   invariant. *)
let annotated_sorts annot =
  index_sorts (List.filter_map (function
      | ITypConstr (_, name, sorts, _) | IPrimTyp (_, name, sorts, _, _) ->
        Some (name, sorts)
      | _ -> None) annot)

type check_state = {
  order : OrderDefs.poset;
  has_order_decl : bool;
  lattice : LatticeDefs.poset;
  sort_decls : (cns_name * sort list) list;
  constructors : (cns_name, var_name list * formula * typ list * cns_name * typ list) Hashtbl.t;
  env : (string * typ_scheme) list;
}

let empty_state () = {
  order = OrderDefs.empty_poset;
  has_order_decl = false;
  lattice = LatticeDefs.empty_poset;
  sort_decls = [];
  constructors = builtin_constructors ();
  env = builtin_gamma;
}

let extend_state ?invariants ?values st annot =
  let order, has_order_decl =
    List.fold_left (fun (order, has_decl) -> function
        | IOrderDecl (_, chains, loc) ->
          if has_decl then
            reject "duplicate order declaration" loc;
          let p = match OrderDefs.build_poset chains with
            | Ok p -> p
            | Error msg -> reject msg loc in
          List.iter (fun name ->
              if LatticeDefs.poset_mem st.lattice name then
                reject ("constant " ^ name ^ " is declared in both order and lattice") loc)
            (OrderDefs.poset_elements p);
          p, true
        | _ -> order, has_decl) (st.order, st.has_order_decl) annot in
  let sort_decls =
    List.fold_left (fun acc -> function
        | ITypConstr (_, name, sorts, _) | IPrimTyp (_, name, sorts, _, _) ->
          (name, sorts) :: acc
        | _ -> acc) st.sort_decls annot in
  let lookup = index_sorts (List.rev sort_decls) in
  let constructors = Hashtbl.copy st.constructors in
  let lattice, env, rev_items = List.fold_left (fun (lattice, env, acc) item ->
      match item with
      | ILatticeDecl (_, chains, loc) ->
        let p = match LatticeDefs.extend_poset lattice chains with
          | Ok p -> p
          | Error msg -> reject msg loc in
        List.iter (fun name ->
            if OrderDefs.poset_mem order name then
              reject ("constant " ^ name ^ " is declared in both order and lattice") loc)
          (LatticeDefs.poset_elements p);
        p, env, acc
      | _ ->
        let assumed = ref false in
        let env, fs = gen_item ?invariants ~assumed ?values ~order ~lattice lookup constructors env item in
        lattice, env,
        List.rev_append (List.map (fun (x, f) -> x, f, !assumed, lattice) fs) acc)
      (st.lattice, st.env, []) annot in
  {order; has_order_decl; lattice; sort_decls; constructors; env}, lookup, List.rev rev_items

let generate_with_lattice ?invariants ?values annot =
  let _, _, items = extend_state ?invariants ?values (empty_state ()) annot in
  List.map (fun (x, f, _, lat) -> x, f, lat) items

let generate_items ?invariants annot =
  let _, _, items = extend_state ?invariants (empty_state ()) annot in
  List.map (fun (x, f, assumed, _) -> x, f, assumed) items

let generate ?invariants annot =
  List.map (fun (x, f, _) -> x, f) (generate_items ?invariants annot)

let downgrade_incomplete complete failures =
  if complete then failures
  else List.map (fun (msg, loc, _) -> msg, loc, false) failures

(* Check the items; an item that fails is checked again with the
   invariants, when [retry] generates them for it. [retry] is called at
   most once, at the first failure, and returns the program's items again,
   in the same order, together with whether invariant derivation was
   complete. Diagnosis is deferred until the failures to report are known
   in program order, so discarded or truncated failures spend none of
   [budget]. *)
let check_retrying ~order ~lattice ~lookup ~budget ?(decl_summary = empty_decl_summary)
    ?declared solver retry per_item =
  let second = ref None in
  let regenerated () = match !second with
    | Some pair -> pair
    | None ->
      let items, complete = retry solver in
      let pair = Array.of_list items, complete in
      second := Some pair;
      pair in
  let counted = ref 0 in
  let first = List.mapi (fun i obligations ->
      if !counted >= max_reported then [], false else
      let rec go acc = function
        | [] -> List.rev acc, false
        | ob :: rest ->
          let fail_opt =
            match query ~decl_summary solver ob ob.goal with
            | Smt.Unsat ->
              (match check_term_witnesses ~decl_summary solver ob with
               | Some (sort, answer, loc, where) ->
                 Some (`TermWitness (sort, ob, answer, loc, where))
               | None -> None)
            | (Smt.Sat | Smt.Unknown _) as answer -> Some (`Query (ob, answer)) in
          match fail_opt with
          | None -> go acc rest
          | Some failure ->
            let items, _ = regenerated () in
            let _, _, assumed = items.(i) in
            if assumed then [], true
            else if List.length acc + 1 + !counted >= max_reported then
              List.rev (failure :: acc), false
            else go (failure :: acc) rest in
      let failures, again = go [] obligations in
      counted := !counted + List.length failures;
      failures, again) per_item in
  let diagnose_raw limit raw =
    let rec take n acc xs =
      if n <= 0 then List.rev acc else
      match xs with
      | [] -> List.rev acc
      | `Query (ob, answer) :: rest ->
        take (n - 1) (diagnose_failure ~budget ~decl_summary solver ob answer :: acc) rest
      | `TermWitness (sort, _, answer, loc, where) :: rest ->
        take (n - 1) (unwitnessed_failure sort loc where answer :: acc) rest in
    take limit [] raw in
  let complete = match !second with None -> true | Some (_, c) -> c in
  let again = List.concat (List.mapi (fun i (_, again) ->
      if again then [i] else []) first) in
  if again <> [] then (
      let items, _ = regenerated () in
      let per_item = List.map (fun i ->
          let x, f, _ = items.(i) in
          if !verbose then Format.printf "@[<hv 2>Checker: %s, with invariants:@ %a@]@\n%!" x pr_f f;
          i, obligations_of [x, f]) again in
      let all = List.concat_map snd per_item in
      let deferred = List.concat_map (fun (raw, _) ->
          List.map (function
              | `Query (ob, _) | `TermWitness (_, ob, _, _, _) -> ob) raw) first in
      stats.obligations <- stats.obligations + List.length all;
      (* The session starts again, so that it declares the type
         constructors of these obligations and any deferred failures, in
         the same transcript. *)
      Smt.reset solver;
      let ctors = collect_constructors ~lookup (all @ deferred) in
      Option.iter (fun r -> r := Some (order, lattice, ctors)) declared;
      Smt.with_types ctors @@ fun () ->
      Smt.declare solver (Smt.declare_types ~order ~lattice ctors);
      (* In program order, until the report is full. *)
      report (downgrade_incomplete complete (List.rev (snd (List.fold_left (fun (i, acc) (raw, again) ->
          let limit = max_reported - List.length acc in
          let failures =
            if limit <= 0 then []
            else if again then failures_of ~limit ~budget ~decl_summary solver (List.assoc i per_item)
            else diagnose_raw limit raw in
          i + 1, List.rev_append failures acc) (0, []) first)))))
  else
    report (downgrade_incomplete complete
              (List.concat_map (fun (raw, _) -> diagnose_raw max_reported raw) first))

let solver_error ?hint msg =
  let msg = match hint with None -> msg | Some hint -> msg ^ "\n" ^ hint in
  raise (Report_toplevel ("Checker: " ^ msg, None))

let start_solver ?(timeout = !timeout_ms) ?hint () =
  if !log_file <> "" && !Smt.log = None then
    Smt.log := Some (open_out !log_file);
  try Smt.start !solver_command ~rlimit:!rlimit ~timeout_ms:timeout with
  | Not_found ->
    solver_error ?hint ("the SMT solver `" ^ !solver_command ^ "` is not \
                        installed or not in PATH. Install z3 or choose a solver \
                        with -check_solver.")
  | Smt.Solver_failure msg -> solver_error ?hint msg

let with_solver ?(timeout = !timeout_ms) ?hint k =
  let solver = start_solver ~timeout ?hint () in
  Fun.protect ~finally:(fun () -> Smt.close solver)
    (fun () -> try k solver with Smt.Solver_failure msg -> solver_error ?hint msg)

(** Derive bounds from the original constructors, together with whether
    every derivation query received a definite verdict. *)
let derive_invariants_status ?solver annot =
  match invariant_candidates annot with
  | [] -> [], true
  | families ->
    match solver with
    | Some solver -> solve_invariants_status solver families
    | None ->
      (* Export and model validation must derive the same premises. These
         quantifier-free queries use a resource limit independent of load. *)
      with_solver ~timeout:0 ~hint:"Horn clauses need a solver to derive datatype bounds."
        (fun solver -> solve_invariants_status solver families)

(** Derive bounds from the original constructors. The checker can reuse
    its solver when it retries a failed definition. *)
let derive_invariants ?solver annot =
  fst (derive_invariants_status ?solver annot)

let merge_ctors current needed =
  let tbl = Hashtbl.create 32 in
  let add (c, sorts) =
    let arity = List.length sorts in
    match Hashtbl.find_opt tbl (c, arity) with
    | None -> Hashtbl.replace tbl (c, arity) sorts
    | Some old ->
      Hashtbl.replace tbl (c, arity)
        (List.map2 (fun a b -> if subsort a b then b else a) old sorts) in
  List.iter add current;
  List.iter add needed;
  Hashtbl.fold (fun (c, _) sorts acc -> (c, sorts) :: acc) tbl []

let ctors_subset ~current needed =
  List.for_all (fun (c, sorts) ->
      match List.find_opt (fun (c', sorts') ->
          c' = c && List.compare_lengths sorts sorts' = 0) current with
      | Some (_, cur_sorts) -> cur_sorts = sorts
      | None -> false) needed

let check_items_in_solver ?(order = OrderDefs.empty_poset)
    ?(lattice = LatticeDefs.empty_poset) ~lookup ?(declarations=[]) ?retry ?declared solver items =
  if !verbose then List.iter (fun (x, f) ->
      Format.printf "@[<hv 2>Checker: %s:@ %a@]@\n%!" x pr_f f) items;
  let per_item = List.map (fun item -> obligations_of [item]) items in
  let obligations = List.concat per_item in
  if !verbose then List.iter (fun ob ->
      Format.printf "@[<hv 2>Checker obligation:@ %a@]@\n%!" pr_obligation ob) obligations;
  stats.obligations <- stats.obligations + List.length obligations;
  let needed = collect_constructors ~lookup obligations in
  let ctors = match declared with
    | None ->
      Smt.declare solver (Smt.declare_types ~order ~lattice needed);
      List.iter (Smt.declare solver) declarations;
      needed
    | Some dec_ref ->
      match !dec_ref with
      | Some (cur_ord, cur_lat, cur)
        when OrderDefs.poset_equal cur_ord order
             && LatticeDefs.poset_equal cur_lat lattice
             && ctors_subset ~current:cur needed -> cur
      | cur_opt ->
        let merged = match cur_opt with
          | None -> needed
          | Some (_, _, cur) -> merge_ctors cur needed in
        if cur_opt <> None then Smt.reset solver;
        Smt.declare solver (Smt.declare_types ~order ~lattice merged);
        List.iter (Smt.declare solver) declarations;
        dec_ref := Some (order, lattice, merged);
        merged in
  let decl_summary = analyze_declarations declarations in
  Smt.with_types ctors @@ fun () ->
  let budget = new_diag_budget !timeout_ms in
  match retry with
  | None -> check_all ~budget ~decl_summary solver obligations
  | Some retry ->
    check_retrying ~order ~lattice ~lookup ~budget ~decl_summary ?declared solver retry per_item

(** Check constraint items, as [generate] makes them. [declarations] are
    sent to the solver after the datatypes and before the obligations: the
    Horn export passes the definitions of its predicates here. *)
let check_items ?(order = OrderDefs.empty_poset) ?(lattice = LatticeDefs.empty_poset)
    ?(lookup = index_sorts []) ?(declarations=[]) ?retry ?solver_hint items =
  let start = Unix.gettimeofday () in
  Fun.protect
    ~finally:(fun () ->
        stats.time <- stats.time +. (Unix.gettimeofday () -. start))
    (fun () ->
      (* Even an empty check diagnoses a missing solver. *)
      with_solver ?hint:solver_hint (fun solver ->
          check_items_in_solver ~order ~lattice ~lookup ~declarations ?retry solver items))

(* Partition generated items into consecutive runs sharing the same
   in-scope lattice poset, preserving each item's original index for
   invariant-backed retry. *)
let group_by_lattice items =
  let rec go cur_lat cur_rev acc = function
    | [] ->
      let acc = if cur_rev = [] then acc else (cur_lat, List.rev cur_rev) :: acc in
      List.rev acc
    | (idx, x, f, assumed, lat) :: rest ->
      if cur_rev = [] then go lat [idx, x, f, assumed] acc rest
      else if LatticeDefs.poset_equal cur_lat lat then
        go cur_lat ((idx, x, f, assumed) :: cur_rev) acc rest
      else
        go lat [idx, x, f, assumed] ((cur_lat, List.rev cur_rev) :: acc) rest in
  go LatticeDefs.empty_poset [] []
    (List.mapi (fun i (x, f, assumed, lat) -> i, x, f, assumed, lat) items)

(** Check constraint items, each paired with the lattice poset in scope
    at its declaration site. Consecutive items sharing a lattice poset
    reuse the same solver declarations without a reset. *)
let check_items_by_lattice ?(order = OrderDefs.empty_poset)
    ?(lookup = index_sorts []) ?(declarations=[]) ?retry_for ?solver_hint items =
  let runs = group_by_lattice
      (List.map (fun (x, f, lat) -> x, f, false, lat) items) in
  let start = Unix.gettimeofday () in
  Fun.protect
    ~finally:(fun () ->
        stats.time <- stats.time +. (Unix.gettimeofday () -. start))
    (fun () ->
      with_solver ?hint:solver_hint (fun solver ->
          let declared = ref None in
          List.iter (fun (lat, run_items) ->
              let batch = List.map (fun (_, x, f, _) -> x, f) run_items in
              let retry = Option.map (fun f ->
                  let indices = List.map (fun (idx, _, _, _) -> idx) run_items in
                  fun solver -> f solver indices) retry_for in
              check_items_in_solver ~order ~lattice:lat ~lookup ~declarations
                ?retry ~declared solver batch) runs))

(** Raises [Rejected] when an obligation does not hold or the solver
    cannot decide it, and [Report_toplevel] when the solver is missing. *)
let check_program annot =
  let st, lookup, gen_items = extend_state (empty_state ()) annot in
  let inv_cache = ref None in
  let retry_for solver indices =
    let all_arr, complete = match !inv_cache with
      | Some pair -> pair
      | None ->
        let invariants, complete = derive_invariants_status ~solver annot in
        if !verbose then List.iter (fun inv ->
            Format.printf "@[<hv 2>Checker invariant:@ %a@]@\n%!" pr_invariant inv)
            invariants;
        let _, _, all = extend_state ~invariants (empty_state ()) annot in
        let pair = Array.of_list all, complete in
        inv_cache := Some pair;
        pair in
    List.map (fun idx ->
        let x, f, assumed, _ = all_arr.(idx) in x, f, assumed) indices,
    complete in
  let items = List.map (fun (x, f, _, lat) -> x, f, lat) gen_items in
  check_items_by_lattice ~order:st.order ~lookup ~retry_for
    ~solver_hint:"Use -no_check to skip the program check." items

(** A persistent checking session across the items of one program. It keeps
    one SMT solver process, evaluates each candidate against a tentative copy
    of the committed environment and constructors, and advances state only
    when [commit_items] is called. *)
type session = {
  declarations : annot_item list;
  solver_hint : string option;
  mutable state : check_state;
  mutable solver : Smt.solver option;
  declared : (OrderDefs.poset * LatticeDefs.poset * (cns_name * sort list) list) option ref;
  mutable invariants : (invariants * bool) option;
  mutable checked_any : bool;
}

let open_session ?(declarations=[]) ?(solver_hint="Use -no_check to skip the program check.") () =
  let init_order =
    try order_of_annot_items declarations
    with Report_toplevel (msg, l) -> reject msg (Option.value l ~default:dummy_loc) in
  {
    declarations;
    solver_hint = Some solver_hint;
    state = { (empty_state ()) with order = init_order };
    solver = None;
    declared = ref None;
    invariants = None;
    checked_any = false;
  }

let ensure_solver session =
  match session.solver with
  | Some s -> s
  | None ->
    let s = start_solver ?hint:session.solver_hint () in
    session.solver <- Some s;
    s

let close_session session =
  match session.solver with
  | None -> ()
  | Some s ->
    session.solver <- None;
    Smt.close s

(** Check [candidate_items] in the context of committed items without
    mutating [session.state]. *)
let check_candidate session candidate_items =
  let start = Unix.gettimeofday () in
  Fun.protect
    ~finally:(fun () ->
        stats.time <- stats.time +. (Unix.gettimeofday () -. start))
    (fun () ->
      let next_st, lookup, gen_items = extend_state session.state candidate_items in
      let runs = group_by_lattice gen_items in
      if runs <> [] then (
        session.checked_any <- true;
        let solver = ensure_solver session in
        let inv_items_cache = ref None in
        let regen_all solver =
          match !inv_items_cache with
          | Some pair -> pair
          | None ->
            let invariants, complete = match session.invariants with
              | Some pair -> pair
              | None ->
                let pair = derive_invariants_status ~solver session.declarations in
                if !verbose then List.iter (fun inv ->
                    Format.printf "@[<hv 2>Checker invariant:@ %a@]@\n%!" pr_invariant inv)
                    (fst pair);
                session.invariants <- Some pair;
                pair in
            let _, _, items_with_inv = extend_state ~invariants session.state candidate_items in
            let pair = Array.of_list items_with_inv, complete in
            inv_items_cache := Some pair;
            pair in
        try
          List.iter (fun (lat, run_items) ->
              let retry solver =
                let all_arr, complete = regen_all solver in
                List.map (fun (idx, _, _, _) ->
                    let x, f, assumed, _ = all_arr.(idx) in x, f, assumed) run_items,
                complete in
              let items = List.map (fun (_, x, f, _) -> x, f) run_items in
              check_items_in_solver ~order:next_st.order ~lattice:lat ~lookup ~retry
                ~declared:session.declared solver items) runs
        with Smt.Solver_failure msg -> solver_error ?hint:session.solver_hint msg))

let commit_items session items =
  let next_state, _, _ = extend_state session.state items in
  session.state <- next_state

(** Diagnose a missing solver even when a program had no obligations. *)
let finish_session session =
  if not session.checked_any then ignore (ensure_solver session)

let with_session ?declarations ?solver_hint k =
  let session = open_session ?declarations ?solver_hint () in
  Fun.protect ~finally:(fun () -> close_session session) (fun () -> k session)
