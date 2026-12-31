(** Inferring and normalizing formulas for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)

let annotating_fun = ref true
let annotating_letin = ref false
let inform_toplevel = ref false
let time_toplevel = ref false
let merge_rec_nonrec = ref (* false *)true

open Defs
open Terms
open Aux

type cnstrnt =
| A of formula
| And of cnstrnt list
| Impl of formula * cnstrnt
| Or of var_name *
          (VarSet.t * cnstrnt * formula * (unit -> unit)) list * cnstrnt
| All of VarSet.t * cnstrnt
| Ex of VarSet.t * cnstrnt
| ArmCheck of loc
| RigidInhab of formula * loc

let rec atoms_of_cnstrnt k = function
| A cnj -> k cnj
| ArmCheck _ | RigidInhab _ -> k []
| And [] -> k []
| And [cn] -> atoms_of_cnstrnt k cn
| And (cn::cns) ->
  atoms_of_cnstrnt
    (fun cnj0 -> atoms_of_cnstrnt
      (fun cnj1 -> k (cnj0 @ cnj1)) (And cns))
    cn
| Impl ([], cn) -> atoms_of_cnstrnt k cn
| All (vs, cn) ->
  if VarSet.is_empty vs then atoms_of_cnstrnt k cn
  else All (vs, atoms_of_cnstrnt k cn)
| Ex (vs, cn) ->
  if VarSet.is_empty vs then atoms_of_cnstrnt k cn
  else Ex (vs, atoms_of_cnstrnt k cn)
| _ -> assert false

open Format

let rec pr_cnstrnt ppf = function
  | A atoms -> pr_formula ppf atoms
  | And cns -> fprintf ppf "@[<0>";
    pr_sep_list " ∧" pr_cnstrnt ppf cns; fprintf ppf "@]"
  | Impl (prem,concl) -> fprintf ppf "@[<2>";
    pr_formula ppf prem; fprintf ppf "@ ⟹@ %a@]" pr_cnstrnt concl
  | Or (v, cns, phi) -> fprintf ppf "@[<0>[";
    pr_sep_list " ∨" (pr_disj_cnstrnt v) ppf cns;
    fprintf ppf "], Φ(%s)=@\n%a@]" (var_str v) pr_cnstrnt phi
  | All (vs, cn) ->
    fprintf ppf "@[<0>∀%a.@ %a@]"
      (pr_sep_list "," pr_tyvar) (VarSet.elements vs) pr_cnstrnt cn
  | Ex (vs, cn) ->
    fprintf ppf "@[<0>∃%a.@ %a@]"
      (pr_sep_list "," pr_tyvar) (VarSet.elements vs) pr_cnstrnt cn
  | ArmCheck lc -> fprintf ppf "arm(%a)" pr_loc lc
  | RigidInhab (phi, lc) ->
    fprintf ppf "inhab(%a@ %a)" pr_formula phi pr_loc lc

and pr_disj_cnstrnt v ppf (vs, c, d, _) =
     fprintf ppf "@[<0>%a ∧@ (∀%a,%s.%a@ ⟹@ Φ)@]" pr_cnstrnt c
       pr_vars vs (var_str v) pr_formula d

let pr_brs_old ppf brs =
  pr_line_list "| " (fun ppf (prem,(sb, num, ord, so)) ->
    let concl = to_formula sb @ num @ ord @ so in
    fprintf ppf "@[<2>%a@ ⟹@ %a@]" pr_formula prem pr_formula concl) ppf brs

let pr_brs ppf brs =
  pr_line_list "| " (fun ppf (prem,concl) ->
    fprintf ppf "@[<2>%a@ ⟹@ %a@]" pr_formula prem pr_formula concl) ppf brs

let pr_rbrs ppf brs =
  pr_line_list "| " (fun ppf (prem,concl) ->
    fprintf ppf "@[<2>%a@ ⟹@ %a@]" pr_formula prem pr_formula concl) ppf brs

let pr_rbrs3 ppf brs =
  pr_line_list "| " (fun ppf (nonrecursive_branch, prem,concl) ->
    fprintf ppf "@[<2>nonrec=%b;@ %a@ ⟹@ %a@]"
      nonrecursive_branch pr_formula prem pr_formula concl) ppf brs

let pr_rbrs4 ppf brs =
  pr_line_list "| " (fun ppf (nonrecursive_branch, chiK_pos, prem,concl) ->
    fprintf ppf "@[<2>nonrec=%b; #chiK_pos=%d;@ %a@ ⟹@ %a@]"
      nonrecursive_branch (List.length chiK_pos) pr_formula prem pr_formula concl) ppf brs

let pr_rbrs5 ppf brs =
  (* TODO: print the chiK *)
  pr_line_list "| " (fun ppf (nonrecursive_branch, chi_pos, chiK_pos, prem, concl) ->
    fprintf ppf "@[<2>nonrec=%b;@ chiK_pos=%a;@ %a@ ⟹@ %a@]"
      nonrecursive_branch (pr_sep_list "," Format.pp_print_int)
      (List.map (fun (i,_,_,_) -> i) chiK_pos)
      pr_formula prem pr_formula concl) ppf brs


let separate_sep_subst_classified ?(avoid=VarSet.empty) ?keep ?bvs
    ?(keep_uni=false) ~apply
    q {cnj_typ; cnj_num; cnj_ord; cnj_lat; cnj_so} =
  let filter sb =
    if keep_uni && VarSet.is_empty avoid
    then sb
    else
      VarMap.filter
        (fun v _ -> not (VarSet.mem v avoid) &&
                    (keep_uni || not (q.uni_v v))) sb in
  let sb_ty = filter cnj_typ in
  let sb_num, _, cnj_num, eq_kinds =
    NumLogic.separate_subst_classified q ~avoid ?keep ~keep_uni ?bvs ~apply cnj_num in
  let sb_num = filter sb_num in
  let sb_ord, _, cnj_ord =
    OrderLogic.separate_subst (OrderDefs.current_order ()) q ~avoid ~keep_uni ?keep ?bvs ~apply cnj_ord in
  let sb_lat, _, cnj_lat =
    LatticeLogic.separate_subst (LatticeDefs.current_lattice ()) q ~avoid ~keep_uni ?keep ?bvs ~apply cnj_lat in
  let more_sb = varmap_merge sb_num (varmap_merge sb_ord sb_lat) in
  let sb = update_sb ~more_sb sb_ty in
  sb, eq_kinds,
  {cnj_typ=VarMap.empty; cnj_num; cnj_ord; cnj_lat;
   cnj_so=subst_formula more_sb cnj_so}

let separate_sep_subst ?avoid ?keep ?bvs ?keep_uni ~apply q sep =
  let sb, _, sep =
    separate_sep_subst_classified ?avoid ?keep ?bvs ?keep_uni ~apply q sep in
  sb, sep

let separate_subst_classified ?avoid ?keep ?bvs ?(keep_uni=false) ~apply q phi =
  let sb, eq_kinds, {cnj_typ; cnj_num; cnj_ord; cnj_lat; cnj_so} =
    separate_sep_subst_classified ?avoid ?keep ?bvs ~keep_uni ~apply q
      (solve ~use_quants:false q phi) in
  assert (VarMap.is_empty cnj_typ);
  sb, eq_kinds,
  NumLogic.formula_of_sort cnj_num @
  OrderLogic.formula_of_sort cnj_ord @
  LatticeLogic.formula_of_sort cnj_lat @ cnj_so

let separate_subst ?avoid ?keep ?bvs ?keep_uni ~apply q phi =
  let sb, _, phi =
    separate_subst_classified ?avoid ?keep ?bvs ?keep_uni ~apply q phi in
  sb, phi

(* Bounded multi-sort satisfiability of an already-unified conjunction.
   A numeric row limit, nonlinearity stop, or coefficient overflow is
   treated conservatively as satisfiable. *)
let check_sep_sat ?(bound_base = true) sep =
  let num_cn = sep.cnj_num and ord_cn = sep.cnj_ord and lat_cn = sep.cnj_lat in
  let num_sat =
    num_cn = [] ||
    let base_sat =
      if bound_base then
        try Aux.is_right (NumLogic.satisfiable ~max_rows:!GuardBudget.search_max_rows num_cn)
        with NumLogic.Projection_limit _ -> true
           | NumDefs.Coefficient_overflow _ -> true
      else Aux.is_right (NumLogic.satisfiable num_cn) in
    base_sat &&
    NumLogic.satisfiable_sorted ~max_rows:!GuardBudget.search_max_rows num_cn in
  let ord_sat =
    ord_cn = [] || Aux.is_right (OrderLogic.satisfiable (OrderDefs.current_order ()) ord_cn) in
  let lat_sat =
    lat_cn = [] || Aux.is_right (LatticeLogic.satisfiable (LatticeDefs.current_lattice ()) lat_cn) in
  if num_sat && ord_sat && lat_sat then
    let sort =
      if num_cn = [] && ord_cn = [] && lat_cn = [] then Type_sort
      else if lat_cn <> [] && num_cn = [] && ord_cn = [] then Lattice_sort
      else if ord_cn <> [] && num_cn = [] then Order_sort
      else Num_sort in
    Ok sort
  else Error ()

let check_conjunction_sat ?(check_cfalse = false) ?(bound_base = true) q atoms =
  if check_cfalse && List.exists (function CFalse _ -> true | _ -> false) atoms then
    Error ()
  else
    try
      let sep = unify ~use_quants:false q atoms in
      match check_sep_sat ~bound_base sep with
      | Ok sort -> Ok (sep, sort)
      | Error () -> Error ()
    with Contradiction _ -> Error ()

(** {2 Constraint inference} *)

let ex_intro_elim e =
  let rec aux = function
    | Var _ | Num _ | NumAdd _ | NumCoef _ | String _
    | Cons _ -> false
    | App (e1, _, _) -> aux e1
    | Lam _ -> false
    | ExLam _ -> true
    | Letrec (_, _, _, _, e2, _) -> aux e2
    | Letin (_, _, _, e2, _) -> true
    | AssertFalse _ | Hole _ -> true
    | RuntimeFailure _ -> true
    | AssertLeq (_, _, e, _)
    | AssertEqty (_, _, e, _) -> aux e in
  aux e

(* Global state for fresh variable guarantees: not re-entrant. *)
let fresh_chi_id = ref 0
let fresh_expr_var_id = ref 0

let pack_value k e =
  let lc = expr_loc e in
  Letin (None, PVar ("xcase", lc), e, Cons (Extype k, [Var ("xcase", lc)], lc), lc)

(* Where the written type has packages: at the value itself, after an arrow, or
   in some fields of a tuple. *)
type package_target =
  | Package of int
  | Result of package_target
  | Fields of package_target option list

let rec package_target = function
  | Fun (_, t) -> Option.map (fun t -> Result t) (package_target t)
  | TCons (Extype id, _) -> Some (Package id)
  | TCons (CNam "Tuple", ts) ->
    let fields = List.map package_target ts in
    if List.for_all Option.is_none fields then None else Some (Fields fields)
  | _ -> None

let signature_target = function
  | None -> None
  | Some { scheme = (_, _, ty); _ } -> package_target ty

(* A written package can hold further packages. An [efunction] without a written
   type has no content here yet, only a type variable. *)
let content_target id =
  match Hashtbl.find_opt sigma (Extype id) with
  | Some (_, _, [ty], _, _) -> package_target ty
  | _ -> None

(* Pack each package of the value [e] again, as the one [target] names in its
   place. The first [let] evaluates [e], and each further one a partial
   application, so every effect of [e] and of its applications stays where it
   was. The names cannot capture: [e] is outside the scope of its [let], and what
   follows uses only the names bound last. *)
let rec forward_value target e =
  let lc = expr_loc e in
  match target with
  | Package id ->
    (match content_target id with
     | None -> pack_value id e
     | Some content ->
       let x = "xcase" in
       Letin (None, PVar (x, lc), e,
              Cons (Extype id, [forward_value content (Var (x, lc))], lc), lc))
  | Result target ->
    let f = "xfun" and x = "xarg" in
    Letin (None, PVar (f, lc), e,
           Lam ((), [PVar (x, lc), [],
                     forward_value target (App (Var (f, lc), Var (x, lc), lc))], lc), lc)
  | Fields targets ->
    let names = List.mapi (fun i _ -> "xfield" ^ string_of_int (i + 1)) targets in
    Letin (None, PCons (tuple, List.map (fun x -> PVar (x, lc)) names, lc), e,
           Cons (tuple, List.map2 (fun x target ->
               let field = Var (x, lc) in
               Option.fold ~none:field ~some:(fun t -> forward_value t field) target)
               names targets, lc), lc)

let rec whole_pat_vars = function
  | PVar (x, _) -> [x]
  | PAnd (p1, p2, _) -> whole_pat_vars p1 @ whole_pat_vars p2
  | _ -> []

let unwind_app expr =
  let rec aux args = function
    | App (f, a, _) -> aux (a :: args) f
    | head -> head, args in
  aux [] expr

(* [target] has the packages of the written type. A tail that can already hold
   other packages, a callee's or a toplevel value's, has them opened and packed
   again as the written ones: two packages never have equal types, and the
   constructor makes the opened facts prove the written postcondition. Every
   other tail still needs [efunction] or [ematch].

   [locals] holds the local names whose bare use is no package, innermost first:
   a [let] has opened what it binds, and an argument cannot be existential. That
   holds for the whole value. A name that a pattern binds inside a tuple or a
   constructor can still be a package, so it is not in [locals]. Nor is an
   unwritten local [let rec] that is an alias of such a name. A [let] opens one
   layer, so a name that it binds to a package directly inside a package is still
   one. Only types could tell, and such a name counts as opened. The list also
   holds a recursive name inside its own definition, whose result it cannot be.
   A name in [locals] can still be a function or a tuple that holds packages. A
   recursive name comes with the target of its written type, if any: a self-call
   has that type already and stays a tail call. *)
let normalize_with_target ?target ?recursive e =
  (*[* Format.printf
    "normalize_expr: e=@\n%a@\n%!" pr_uexpr e; *]*)
  let new_ex_types = ref [] in
  let rec applied target args = match target, args with
    | target, [] -> target
    | Some (Result target), _ :: args -> applied (Some target) args
    | _ -> None in
  let bind p locals =
    let bound = pat_vars [] p in
    List.map (fun x -> x, None) (whole_pat_vars p)
    @ List.filter (fun (x, _) -> not (List.mem x bound)) locals in
  let within target x locals = (x, target) :: locals in
  let rec after_letrec sch x e locals =
    let others = List.filter (fun (y, _) -> y <> x) locals in
    match sch, signature_target sch with
    | Some _, Some (Package _) -> others
    | None, _ when aliases_package (within None x locals) e -> others
    | _ -> within None x locals
  (* Whether the value [e] is a name that can be a package. *)
  and aliases_package locals = function
    | Var (x, _) -> not (List.mem_assoc x locals)
    | Letin (_, p, _, e, _) -> aliases_package (bind p locals) e
    | Letrec (_, sch, x, e1, e2, _) -> aliases_package (after_letrec sch x e1 locals) e2
    | AssertLeq (_, _, e, _) | AssertEqty (_, _, e, _) -> aliases_package locals e
    | _ -> false in
  let holds_other_packages target locals e = match target, unwind_app e with
    | Package _, (Var (x, _), []) -> not (List.mem_assoc x locals)
    | _, (Var (f, _), args) ->
      applied (Option.join (List.assoc_opt f locals)) args <> Some target
    | _ -> false in
  let rec aux ?target ~locals k' e =
    match k', target, e with
    | Some k, _, e when not (ex_intro_elim e) ->
      (match content_target k with
       (* The [let] that packs [e] would open a package packed inside it. *)
       | Some (Package _) -> forward_value (Package k) (aux ~locals None e)
       | target -> pack_value k (aux ?target ~locals None e))
    | None, Some target, (Var _ | App _) when holds_other_packages target locals e ->
      forward_value target (aux ~locals None e)
    | _, _, ((Var _ | Num _ | String _) as x) -> x
    | None, Some (Fields targets), Cons (CNam "Tuple", es, lc)
      when List.compare_lengths targets es = 0 ->
      Cons (tuple, List.map2 (fun target e -> aux ?target ~locals None e) targets es, lc)
    | _, _, Cons (k, es, lc) -> Cons (k, List.map (aux ~locals None) es, lc)
    | _, _, App (e1, e2, lc) ->
      let target = Option.map (fun t -> Result t) target in
      App (aux ?target ~locals k' e1, aux ~locals None e2, lc)
    | _, _, NumAdd (e1, e2, lc) -> NumAdd (aux ~locals None e1, aux ~locals None e2, lc)
    | _, _, NumCoef (x, e, lc) -> NumCoef (x, aux ~locals None e, lc)
    | _, _, Lam ((), cls, lc) ->
      let target = match target with
        | Some (Result target) -> Some target
        | _ -> None in
      Lam ((), List.map (aux_cl ?target ~locals k') cls, lc)
    | None, Some (Result (Package id)), ExLam (_, cls, lc) ->
      (* Each branch must pack a witness of the written existential. *)
      Lam ((), List.map (aux_cl ~locals (Some id)) cls, lc)
    | None, Some (Result (Result _ as target)), ExLam (_, cls, lc) ->
      (* The written package belongs to the last arrow. *)
      Lam ((), List.map (aux_cl ~target ~locals None) cls, lc)
    | None, _, ExLam (k, cls, lc) ->
      let chi_id = incr fresh_chi_id; !fresh_chi_id in
      let ety_cn = Extype k in
      let ex_sch =
        [delta; delta'],
        [PredVarB (chi_id, tdelta, tdelta', lc)],
        [tdelta], ety_cn, [delta'] in
      Hashtbl.add ex_type_chi k chi_id;
      Hashtbl.add sigma ety_cn ex_sch;
      (*[* Format.printf "normalize_expr: adding exty %d head pat=%a@\n%!"
        chi_id pr_pat (fst3 (List.hd cls)); *]*)
      new_ex_types := (k, lc) :: !new_ex_types;
      all_ex_types := (k, lc) :: !all_ex_types;
      let cls = match guard_if_arms cls with
        | Some (Guard_eif, q_loc, e1, e2) ->
          (* Keep unwritten [eif ?] arms unpacked so each arm can pick its own
             payload witness while [ExLam] keeps the outer package link. *)
          [One (expr_loc e1), [Hole (Guard Guard_eif, q_loc), Num (0, dummy_loc)], aux ~locals None e1;
           One (expr_loc e2), [], aux ~locals None e2]
        | _ -> List.map (aux_cl ~locals (Some k)) cls in
      ExLam (k, cls, lc)
    | Some _, _, ExLam (_, cls, lc) ->
      Lam ((), List.map (aux_cl ~locals k') cls, lc)
    | _, _, Letrec (docu, sch, x, e1, e2, lc) ->
      (* A written existential result is packed as at toplevel. *)
      let written = signature_target sch in
      Letrec (docu, sch, x,
              aux ?target:written ~locals:(within written x locals) None e1,
              aux ?target ~locals:(after_letrec sch x e1 locals) k' e2, lc)
    | _, _, Letin (docu, p, e1, e2, lc) ->
      Letin (docu, p, aux ~locals None e1,
             aux ?target ~locals:(bind p locals) k' e2, lc)
    | _, _, ((AssertFalse _ | Hole _) as e) -> e
    | _, _, RuntimeFailure (e, lc) -> RuntimeFailure (aux ~locals None e, lc)
    | _, _, AssertLeq (e1, e2, range, lc) ->
      AssertLeq (aux ~locals None e1, aux ~locals None e2,
                 aux ?target ~locals k' range, lc)
    | _, _, AssertEqty (e1, e2, range, lc) ->
      AssertEqty (aux ~locals None e1, aux ~locals None e2,
                  aux ?target ~locals k' range, lc)
  and aux_cl ?target ~locals k' (p, guards, e) =
    let locals = bind p locals in
    p, List.map (fun (e1,e2) -> aux ~locals None e1, aux ~locals None e2) guards,
    aux ?target ~locals k' e in
  let locals = match recursive with
    | Some x -> within target x []
    | None -> [] in
  let e = aux ?target ~locals None e in
  !new_ex_types, e

let normalize_expr e = normalize_with_target e

(* A consumed result is needed by a surrounding expression. Tail lets and
   assertions pass that demand through. A lambda starts a new result scope. *)
let rewrite_matches transform e tests =
  let rec visit consumed expr =
    let value e = visit true e and tail e = visit consumed e in
    let expr = match expr with
      | Letin (doc, p, (Lam _ as fn), b, loc) -> Letin (doc, p, visit false fn, tail b, loc)
      | Letin (doc, p, a, b, loc) -> Letin (doc, p, value a, tail b, loc)
      | Letrec (doc, sch, x, a, b, loc) -> Letrec (doc, sch, x, visit false a, tail b, loc)
      | Lam (ann, arms, loc) -> Lam (ann, List.map visit_arm arms, loc)
      | ExLam (k, arms, loc) -> ExLam (k, List.map visit_arm arms, loc)
      | App ((Lam _ as fn), arg, loc) -> App (visit false fn, value arg, loc)
      | App (a, b, loc) -> App (value a, value b, loc)
      | Cons (k, args, loc) -> Cons (k, List.map value args, loc)
      | NumAdd (a, b, loc) -> NumAdd (value a, value b, loc)
      | NumCoef (n, a, loc) -> NumCoef (n, value a, loc)
      | AssertLeq (a, b, body, loc) -> AssertLeq (value a, value b, tail body, loc)
      | AssertEqty (a, b, body, loc) -> AssertEqty (value a, value b, tail body, loc)
      | RuntimeFailure (msg, loc) -> RuntimeFailure (value msg, loc)
      | (Var _ | Num _ | String _ | AssertFalse _ | Hole _) as e -> e in
    transform consumed expr
  and visit_arm (p, gs, body) =
    p, List.map (fun (a, b) -> visit true a, visit true b) gs, visit false body in
  visit false e, List.map (visit false) tests

(* Move a generated package introduction into the selected match arm. The
   constructor is shared. Opening decisions are keyed by the fresh lets.
   [on_match] receives the annotation of each match whose arms get packages. *)
let branch_packages ?(on_match = ignore) e tests =
  let changed = ref false in
  let rec pack k = function
    | App (Lam (ann, arms, floc), arg, loc) ->
      changed := true;
      on_match ann;
      App (Lam (ann, List.map (fun (p, gs, body) -> p, gs, pack k body) arms,
                floc), arg, loc)
    | Letin (doc, p, v, body, loc) -> Letin (doc, p, v, pack k body, loc)
    | Letrec (doc, sch, x, v, body, loc) -> Letrec (doc, sch, x, v, pack k body, loc)
    | AssertLeq (a, b, body, loc) -> AssertLeq (a, b, pack k body, loc)
    | AssertEqty (a, b, body, loc) -> AssertEqty (a, b, pack k body, loc)
    | (AssertFalse _ | RuntimeFailure _ | Hole _) as e -> e
    | value -> pack_value k value in
  let move _ = function
    | Letin (None, PVar ("xcase", _), (App (Lam _, _, _) as cases),
             Cons (Extype k, [Var ("xcase", _)], _), _) -> pack k cases
    | e -> e in
  let result = rewrite_matches move e tests in
  if !changed then Some result else None

(* The variables for the argument and the result of each match that
   [branch_packages] would pack arm by arm, or [None] if it changes nothing in
   the source [e]. Constraint generation makes [annotated] from [e]. It also
   writes [efunction] as [Lam], so only [e] can say whether the rewrite
   applies. *)
let packed_matches (e : uexpr) tests (annotated : iexpr) annotated_tests =
  Option.map (fun _ ->
      let found = ref [] in
      ignore (branch_packages ~on_match:(fun vs -> found := vs :: !found)
                annotated annotated_tests);
      !found) (branch_packages e tests)

let phantom_enumeration = Hashtbl.create 5
(* Presence of a value [None] means that the datatype is excluded from
   being part of a phantom enumeration. *)
let phantom_enumeration_arg : (cns_name, cns_name list option array) Hashtbl.t
  = Hashtbl.create 15

exception Not_enum
(* The source guard is already a valid constructor presentation. A solved
   form can need a coefficient too large for one literal, even when the
   constructor will only be opened at zero. When the invariant of its datatype
   leaves no value to the constructor declared at [loc], the error is there.
   Solving can meet the two sides of a contradiction in either order, so the
   constructor's own constraint is solved alone to tell whose fault it is. *)
let constructor_subst ?loc ~apply vs phi =
  let solve phi = separate_subst ~bvs:(vars_of_list vs) ~apply empty_q phi in
  let origin a = (atom_loc a).invariant_of in
  try solve phi
  with NumDefs.Coefficient_overflow _ -> VarMap.empty,phi
     | Contradiction (sort, msg, tys, at)
       when loc <> None && List.exists (fun a -> origin a <> None) phi ->
       let own, added = List.partition (fun a -> origin a = None) phi in
       (try ignore (solve own) with NumDefs.Coefficient_overflow _ -> ());
       let rec first own = function
         | [] -> None
         | a :: rest ->
           match solve (own @ [a]) with
           | _ -> first (own @ [a]) rest
           | exception (Contradiction _ | NumDefs.Coefficient_overflow _) -> origin a in
       let at = match at.invariant_of with None -> first own added | known -> known in
       let beg_pos, end_pos = snd (Option.get at) in
       raise (Contradiction (sort, msg, tys, at_guard_use ~kind:Datatype_invariant
                               (Option.get loc) (make_loc beg_pos end_pos)))

let extract_phantom_enumerations = function
  | OrderDecl _ | LatticeDecl _ | TypConstr _ | PrimTyp _ | LetRecVal _ | LetVal _ -> ()
  | ValConstr (_, _, vs, phi, _, name, args, loc) ->
    let sb,_ = constructor_subst ~loc ~apply:false vs phi in
    let args =
      Array.map (fun v -> subst_typ sb (TVar v)) (Array.of_list args) in
    let enums =
      try Hashtbl.find phantom_enumeration_arg name
      with Not_found ->
        let enums = Array.make (Array.length args) (Some []) in
        Hashtbl.add phantom_enumeration_arg name enums;
        enums in
    Array.iteri
      (fun i ->
         function
         | None ->
           (match args.(i) with
            | TCons (c_name, []) ->
              (*[* Format.printf "not-enum: %a@\n" pr_cns c_name; *]*)
              (* Mark [c_name] as not an enum. *)
              (try
                 let bad_enum = Hashtbl.find phantom_enumeration c_name in
                 List.iter
                   (fun name -> Hashtbl.replace phantom_enumeration name [])
                   bad_enum;
                 Hashtbl.replace phantom_enumeration c_name []
               with Not_found -> Hashtbl.add phantom_enumeration c_name [])
            | _ -> ())
         | Some enum ->
           (match args.(i) with
            | TCons (c_name, []) ->
              (*[* Format.printf "is-enum: %a@\n" pr_cns c_name; *]*)
              (try
                 let old_enum =
                   try
                     let enum = Hashtbl.find phantom_enumeration c_name in
                     if enum = [] then (
                       (*[* Format.printf "but not enum %a@\n"
                         pr_cns c_name; *]*)
                       List.iter
                         (fun name ->
                            Hashtbl.replace phantom_enumeration name [])
                         enum;
                       enums.(i) <- None;
                       raise Not_enum)
                     else enum
                   with Not_found -> [] in
                 let new_enum =
                   list_remove c_name
                     (unique_sorted (List.sort compare (old_enum @ enum))) in
                 enums.(i) <- Some (c_name::new_enum);
                 if new_enum <> [] then
                   Hashtbl.replace phantom_enumeration c_name new_enum;
                 List.iter
                   (function
                     | d_name when d_name <> c_name ->
                       let d_enum =
                         try Hashtbl.find phantom_enumeration d_name
                         with Not_found -> [] in
                       Hashtbl.replace phantom_enumeration d_name
                         (list_remove d_name
                            (unique_sorted (List.sort compare 
                                              (c_name::new_enum @ d_enum))))
                     | _ -> ())
                   enum
               with Not_enum -> ())
            | t ->
              (* Mark position as not enumeration position. *)
              (*[* Format.printf "not-enum-2: %a; enum=%a@\n" pr_ty t
                (pr_sep_list "," pr_cns) enum; *]*)
              List.iter
                (fun name -> Hashtbl.replace phantom_enumeration name [])
                enum;
              enums.(i) <- None))
      enums

  | PrimVal (_, _, (_, _, ty), _, loc) ->
    match return_type ty with
    | TCons (c_name, []) ->
      (* Mark [c_name] as not an enum. *)
      (try
         let bad_enum = Hashtbl.find phantom_enumeration c_name in
         List.iter
           (fun name -> Hashtbl.replace phantom_enumeration name [])
           bad_enum;
         Hashtbl.replace phantom_enumeration c_name []
       with Not_found -> Hashtbl.add phantom_enumeration c_name [])
    | _ -> ()

(* The thesis gives [let rec x = e] a meaning only for a value [e], as
   [μx.v]. This is the first right-hand side in the item that is none. *)
let item_non_value = function
  | LetRecVal (_, x, e, _, tests, lc) ->
    (match let_rec_error x e lc with
     | Some _ as error -> error
     | None -> List.find_map (fun e -> non_value_letrec e) tests)
  | LetVal (_, _, e, _, _) -> non_value_letrec e
  | _ -> None

let normalize_item item =
  let name, loc = struct_item_name_loc item in
  NumDefs.locate_size_limit name loc @@ fun () ->
  match item with
  (* [forward_value] could put a function around the use of a recursive name that
     makes this item no value. [infer_prog] refuses the item as it is written. *)
  | item when item_non_value item <> None -> [], item
  | (OrderDecl _ | LatticeDecl _ | TypConstr _ | PrimTyp _ | ValConstr _ | PrimVal _) as item ->
    extract_phantom_enumerations item;
    (*[* Format.printf "phantom %d enumerations after: %a@\n"
      (Hashtbl.length phantom_enumeration) pr_struct_item item;
    Hashtbl.iter
      (fun name enum -> Format.printf "phantom: name=%a enum=%a@\n"
        pr_cns name (pr_sep_list "," pr_cns) enum) phantom_enumeration; *]*)
    [], item
  | LetRecVal (docu, x, e, ty, tes, lc) ->
    let extys, e =
      normalize_with_target ?target:(signature_target ty) ~recursive:x e in
    let extys, tes = fold_map
        (fun extys e ->
           let more_extys, e = normalize_expr e in
           more_extys @ extys, e)
        extys tes in
    extys, LetRecVal (docu, x, e, ty, tes, lc)
  | LetVal (docu, p, e, ty, lc) ->
    let target = match p with PVar _ -> signature_target ty | _ -> None in
    let extys, e = normalize_with_target ?target e in
    extys, LetVal (docu, p, e, ty, lc)

(* No source program can use this name. *)
let unknown_guard = "guard ?"

type guard_filling =
  | Says_nothing
  | Comparison of uexpr * uexpr

(* The arm [e] of an unwritten [eif ?], which [normalize_expr] has left without
   a package, packed in [k] as it packs the arms of other matches. An [efunction]
   in the tail of [e] then has no package of its own: its arms go in [k] too.
   The package that they had stays declared, though nothing uses it. *)
let rec pack_arm k e =
  let pack = pack_arm k in
  if not (ex_intro_elim e) then pack_value k e
  else match e with
    | App (fn, arg, lc) -> App (pack fn, arg, lc)
    | ExLam (own, cls, lc) ->
      let rec repack e = match map_subexprs repack e with
        | Cons (Extype id, args, lc) when id = own -> Cons (Extype k, args, lc)
        | e -> e in
      let pack_body = match guard_if_arms cls with
        | Some (Guard_eif, _, _, _) -> pack
        | _ -> repack in
      Lam ((), List.map (fun (p, guards, body) -> p, guards, pack_body body) cls, lc)
    | Letrec (docu, sch, x, e1, e2, lc) -> Letrec (docu, sch, x, e1, pack e2, lc)
    | Letin (docu, p, e1, e2, lc) -> Letin (docu, p, e1, pack e2, lc)
    | AssertLeq (e1, e2, e, lc) -> AssertLeq (e1, e2, pack e, lc)
    | AssertEqty (e1, e2, e, lc) -> AssertEqty (e1, e2, pack e, lc)
    | e -> e

(* The normalized [item] with [filling] in place of the guard hole at [loc]
   (#1199, #1200), in every clause that the parser copied it to. As a guard that says nothing, an [if ?] or [eif ?] gets the
   Boolean variable [unknown_guard]. A [when] clause takes only comparisons, and
   [0 <= 0] tells later arms nothing. *)
let fill_guard filling loc item =
  let loc = written_loc loc and filled = ref false in
  let fill_when (p, guards, body) =
    p, List.map (function
        | Hole (Guard Guard_when, q_loc), _ when written_loc q_loc = loc ->
          filled := true;
          (match filling with
           | Says_nothing -> Num (0, q_loc), Num (0, q_loc)
           | Comparison (lhs, rhs) -> lhs, rhs)
        | guard -> guard) guards, body in
  let rec fill = function
    | App ((Lam (_, cls, lam_loc) | ExLam (_, cls, lam_loc)) as fn,
           (Cons (CNam "Tuple", [], _) as unit), app_loc) as e ->
      (match guard_if_arms cls with
       | Some (_, q_loc, e1, e2) when written_loc q_loc = loc ->
         filled := true;
         let e1, e2 = match fn with
           | ExLam (k, _, _) -> pack_arm k e1, pack_arm k e2
           | _ -> e1, e2 in
         let arms, arg = match filling with
           | Says_nothing ->
             [PCons (CNam "True", [], expr_loc e1), [], e1;
              PCons (CNam "False", [], expr_loc e2), [], e2],
             Var (unknown_guard, q_loc)
           | Comparison (lhs, rhs) ->
             comparison_arms [lhs, rhs] e1 e2 (expr_loc e1) (expr_loc e2), unit in
         App ((match fn with
             | ExLam (k, _, _) -> ExLam (k, arms, lam_loc)
             | _ -> Lam ((), arms, lam_loc)), arg, app_loc)
       | _ -> descend e)
    | e -> descend e
  and descend = function
    | Lam (ann, cls, lc) -> map_subexprs fill (Lam (ann, List.map fill_when cls, lc))
    | ExLam (k, cls, lc) -> map_subexprs fill (ExLam (k, List.map fill_when cls, lc))
    | e -> map_subexprs fill e in
  let item = match item with
    | LetRecVal (docu, x, e, ty, tests, lc) ->
      LetRecVal (docu, x, fill e, ty, List.map fill tests, lc)
    | LetVal (docu, p, e, ty, lc) -> LetVal (docu, p, fill e, ty, lc)
    | item -> item in
  assert !filled;
  item

let rec exists_subexpr p e =
  p e ||
  let found = ref false in
  ignore (map_subexprs (fun e -> if exists_subexpr p e then found := true; e) e);
  !found

let normalize_program prog =
  OrderDefs.with_order (order_of_struct_items prog) (fun () ->
      LatticeDefs.with_lattice LatticeDefs.empty_poset (fun () ->
          List.map (fun item ->
              (match item with
               | LatticeDecl (_, chains, lc) ->
                 (match LatticeDefs.extend_poset (LatticeDefs.current_lattice ()) chains with
                  | Ok p -> LatticeDefs.set_lattice p
                  | Error msg -> raise (Report_toplevel (msg, Some lc)))
               | _ -> ());
              normalize_item item) prog))

let rec flat_and = function
  | And cns -> concat_map flat_and cns
  | A cns -> List.map (fun cn -> A [cn]) cns
  | cn -> [cn]

let cn_and cn1 cn2 = And (flat_and cn1 @ flat_and cn2)


let freshen_cns_scheme (vs, phi, argtys, c_n, c_args) =
  let env = List.map (fun v->v, freshen_var v) vs in
  let env_sb = varmap_of_assoc env in
  let argtys = List.map (hvsubst_typ env_sb) argtys in
  let phi = hvsubst_formula env_sb phi in
  let vs = List.map snd env in
  let c_args = List.map (flip List.assoc env) c_args in
  vs, phi, argtys, c_n, c_args

let freshening vs =
  let env = List.map (fun v -> v, freshen_var v) vs in
  List.map snd env, varmap_of_assoc env

let freshen_val_scheme (vs, phi, res) =
  let vs, renaming = freshening vs in
  vs, hvsubst_formula renaming phi, hvsubst_typ renaming res

let closed_vars vs phi tys =
  VarSet.elements
    (add_vars vs (VarSet.union (fvs_formula phi) (fvs_typs tys)))

let listed_first vs phi tys =
  let listed = vars_of_list vs in
  vs @ List.filter (fun v -> not (VarSet.mem v listed)) (closed_vars vs phi tys)

(* A toplevel written scheme binds every variable it names, listed after ∀ or
   not. The unlisted ones follow the listed ones, in the order of their names. *)
let closed_scheme (vs, phi, ty) = listed_first vs phi [ty], phi, ty

(* So does a constructor's declaration. [freshen_cns_scheme] renames only the
   bound variables, so an unbound one would be shared by all uses. *)
let closed_cns_scheme (vs, phi, args, c_n, c_args) =
  listed_first vs phi (args @ List.map (fun v -> TVar v) c_args),
  phi, args, c_n, c_args

(* Rename the written schemes of local [let rec] definitions. A nested scheme
   that rebinds a renamed name renames its binder too, so it keeps its own
   variable. *)
let rename_written_schemes renaming =
  let rename v = try VarMap.find v renaming with Not_found -> v in
  map_written_schemes (fun _ _ _ (vs, phi, ty) ->
      List.map rename vs, hvsubst_formula renaming phi, hvsubst_typ renaming ty)
    VarSet.empty

let rec has_written_local (e : uexpr) =
  let cl (_, guards, body) =
    List.exists (fun (a, b) -> has_written_local a || has_written_local b) guards
    || has_written_local body in
  match e with
  | Var _ | Num _ | String _ | AssertFalse _ | Hole _ -> false
  | Letrec (_, Some _, _, _, _, _) -> true
  | NumCoef (_, a, _) | RuntimeFailure (a, _) -> has_written_local a
  | NumAdd (a, b, _) | App (a, b, _) | Letrec (_, None, _, a, b, _)
  | Letin (_, _, a, b, _) -> has_written_local a || has_written_local b
  | AssertLeq (a, b, c, _) | AssertEqty (a, b, c, _) ->
    has_written_local a || has_written_local b || has_written_local c
  | Cons (_, args, _) -> List.exists has_written_local args
  | Lam (_, cls, _) | ExLam (_, cls, _) -> List.exists cl cls

let constr_gen_pat p tau =
  let rec aux tau = function
    | Zero _ | One _ | PVar _ -> And []
    | PAnd (p1, p2, _) -> cn_and (aux tau p1) (aux tau p2)
    | PCons (CNam "Tuple", args, loc) ->
      let argvs = List.map (fun _ -> fresh_typ_var ()) args in
      let argtys = List.map (fun v -> TVar v) argvs in
      let cns = List.map2 aux argtys args in
      let tupt = TCons (tuple, argtys) in
      Ex (vars_of_list argvs, And (A [Eqty (tupt, tau, loc)]::cns))
    | PCons (k, args, loc) ->
      (*[* Format.printf "constructors: %!";
      Hashtbl.iter (fun k _ -> Format.printf "%s, " (cns_str k)) sigma;
      Format.printf "@\n%!";
      *]*)
      let scheme =
        try Hashtbl.find sigma k
        with Not_found -> raise
          (Report_toplevel ("Undefined constructor "^cns_str k, Some loc)) in
      let abvs, phi, argtys, c_n, c_args = freshen_cns_scheme scheme in
      if List.length args <> List.length argtys
      then raise
          (Report_toplevel
             (Format.sprintf
               "Pattern arity mismatch for %s (expected %d, found %d)"
                (cns_str k) (List.length argtys) (List.length args),
              Some loc));
      let avs = vars_of_list c_args in
      let res = TCons (c_n, List.map (fun v->TVar v) c_args) in
      let bvs = VarSet.diff (vars_of_list abvs) avs in
      let argphi =
        List.fold_left cn_and (And [])
          (List.map2 aux argtys args) in
      let cn =
        if phi=[] || argphi=And [] then argphi else Impl (phi, argphi) in
      let cn = if VarSet.is_empty bvs then cn else All (bvs, cn) in
      Ex (avs, And [A [Eqty (res, tau, loc)]; cn]) in
  aux tau p
  
type envfrag = VarSet.t * formula * (string * typ) list

let envfrag_x (vs1, eqs1, phi1, env1) (vs2, eqs2, phi2, env2) =
  VarSet.union vs1 vs2, eqs1 @ eqs2, phi1 @ phi2, env1 @ env2
let envfrag_empty = VarSet.empty, [], [], []
let typ_to_sch (x, ty) = x, ([], [], ty)

let tuple_premises arity t loc =
  let argvs = List.init arity (fun _ -> fresh_typ_var ()) in
  let argtys = List.map (fun v -> TVar v) argvs in
  let res = TCons (tuple, argtys) in
  let eq = Eqty (res, t, loc) in
  vars_of_list argvs, eq, argtys

(* [pattern_copies] collects the variables of the constructor of each pattern,
   with the copies that stand for them in the pattern. *)
let envfrag_gen_pat_split ?pattern_copies count p t =
  let rec aux t = function
    | Zero _ | One _ -> envfrag_empty
    | PVar (x, _) -> VarSet.empty, [], [], [x, t]
    | PAnd (p1, p2, _) ->
      envfrag_x (aux t p1) (aux t p2)
    | PCons (CNam "Tuple", ps, loc) ->
      let bs, eq, argtys = tuple_premises (List.length ps) t loc in
      let ef0 = bs, [eq], [eq], [] in
      (*[* Format.printf "envfrag_gen_pat: [%d]@ bs=%a@\n%!"
        count pr_vars bs; *]*)
      List.fold_left envfrag_x ef0 (List.map2 aux argtys ps)
    | PCons (k, ps, loc) as p ->
      let scheme =
        try Hashtbl.find sigma k
        with Not_found -> raise
          (Report_toplevel ("Undefined constructor "^cns_str k, Some loc)) in
      let vs, cphi, args, c_n, c_args = freshen_cns_scheme scheme in
      let cphi = List.map (fun a ->
          replace_loc_atom {(atom_loc a) with stated_by = Some loc; gives = Both} a) cphi in
      if List.length args <> List.length ps
      then raise
          (Report_toplevel
             (Format.sprintf
               "Pattern arity mismatch for %s (expected %d, found %d)"
                (cns_str k) (List.length args) (List.length ps),
              Some loc));
      Option.iter (fun copies ->
          let declared, _, _, _, _ = scheme in
          copies := (p, k, List.combine declared vs) :: !copies) pattern_copies;
      let res = TCons (c_n, List.map (fun v->TVar v) c_args) in
      let eq = Eqty (res, t, loc) in
      let ef0 = vars_of_list vs, [eq], eq :: cphi, [] in
      (*[* Format.printf
        "envfrag_gen_pat: [%d]@ bs=%a@ phi=%a@ args=%a c_args=%a@\n%!"
        count pr_vars (vars_of_list vs) pr_formula (eq::cphi)
        pr_ty (TCons (tuple, args)) pr_vars (vars_of_list c_args); *]*)
      List.fold_left envfrag_x ef0 (List.map2 aux args ps) in
  ignore count;
  aux t p

let envfrag_gen_pat ?pattern_copies count p t =
  let bs, _, phi, env = envfrag_gen_pat_split ?pattern_copies count p t in
  bs, phi, env

(* The location that the constraint gives the [CFalse] of such an expression. *)
let rec single_assert_false_loc = function
    | AssertFalse loc | Letin (_, _, AssertFalse _, _, loc) -> Some loc
    | Lam (_, [_, _, e], _) -> single_assert_false_loc e
    | _ -> None

let single_assert_false e = single_assert_false_loc e <> None

(* Single-clause [assert false] lambdas keep their inferred type annotation
   whenever function annotations are enabled, so OCaml export can see an
   unanchored lambda's argument type (e.g. when bound by a local [let]). *)
let annotate_lam_clauses = function
  | [_, _, e] -> !annotating_letin || (!annotating_fun && single_assert_false e)
  | _ -> !annotating_fun

(* [evals_to_assert_false e] holds when evaluating [e] unconditionally reaches
   [assert false] without crossing a bare function abstraction (an immediately
   applied lambda or match qualifies when every arm reaches [assert false]).
   [ends_in_assert_false e] holds when every tail path of an arm ends in
   [assert false] (including single- or multi-arm functions/matches whose arms
   all end in [assert false]). Both match exhaustively over [Terms.expr]. *)
let rec evals_to_assert_false = function
    | AssertFalse _ -> true
    | Var _ | Num _ | String _ | Lam _ | ExLam _ | Hole _ -> false
    | App ((Lam (_, cls, _) | ExLam (_, cls, _)), arg, _) ->
      evals_to_assert_false arg
      || (cls <> [] && List.for_all (fun (_, _, e) -> evals_to_assert_false e) cls)
    | NumAdd (e1, e2, _) | App (e1, e2, _) | Letin (_, _, e1, e2, _) ->
      evals_to_assert_false e1 || evals_to_assert_false e2
    | NumCoef (_, e, _) | RuntimeFailure (e, _) | Letrec (_, _, _, _, e, _) ->
      evals_to_assert_false e
    | Cons (_, args, _) -> List.exists evals_to_assert_false args
    | AssertLeq (e1, e2, e3, _) | AssertEqty (e1, e2, e3, _) ->
      evals_to_assert_false e1 || evals_to_assert_false e2
      || evals_to_assert_false e3

let rec ends_in_assert_false = function
    | AssertFalse _ -> true
    | Var _ | Num _ | String _ | Hole _ -> false
    | NumAdd (e1, e2, _) ->
      evals_to_assert_false e1 || evals_to_assert_false e2
    | NumCoef (_, e, _) | RuntimeFailure (e, _) -> evals_to_assert_false e
    | Cons (_, args, _) -> List.exists evals_to_assert_false args
    | App ((Lam (_, cls, _) | ExLam (_, cls, _)), arg, _) ->
      evals_to_assert_false arg
      || (cls <> [] && List.for_all (fun (_, _, e) -> ends_in_assert_false e) cls)
    | App (e1, e2, _) ->
      evals_to_assert_false e1 || evals_to_assert_false e2
    | Lam (_, cls, _) | ExLam (_, cls, _) ->
      cls <> [] && List.for_all (fun (_, _, e) -> ends_in_assert_false e) cls
    | Letrec (_, _, _, _, e, _) -> ends_in_assert_false e
    | Letin (_, _, e1, e2, _) ->
      evals_to_assert_false e1 || ends_in_assert_false e2
    | AssertLeq (e1, e2, e3, _) | AssertEqty (e1, e2, e3, _) ->
      evals_to_assert_false e1 || evals_to_assert_false e2
      || ends_in_assert_false e3

let impl prem concl =
  if prem=[] || concl = A [] || concl = And []
  then concl else Impl (prem, concl)

let letin_count = ref 0

let uses_pos_assertions = ref false

(* Leading lambdas give a lower bound on the number of arguments needed
   before a package can be returned. An efunction contributes one arrow. *)
let rec lambda_depth = function
  | Lam (_, [_, [], body], _) -> 1 + lambda_depth body
  | Lam _ | ExLam _ -> 1
  | _ -> 0

(* Compare actual values from this pattern. An expression computed using
   native arithmetic, including a call to an inferred successor function,
   can overflow even when its inferred index is an affine term. *)
let guard_operand env = function
  | Var (x, _) -> (try Some (List.assoc x env) with Not_found -> None)
  | Num (n, _) -> Some (TCons (integertype, [num (NumDefs.Cst (n,1))]))
  | _ -> None

let guard_atom = function
  | Eqty _ | Terms.A (Num_atom _) | Terms.A (Order_atom _) | Terms.A (Lattice_atom _) -> true
  | _ -> false

let rec refined_pattern = function
  | PCons (k, args, _) ->
    let constrains_index = match k with
      | Extype _ | CNam "Tuple" -> false
      | CNam _ ->
        (match Hashtbl.find_opt sigma k with
         | Some (_, phi, _, _, _) -> List.exists guard_atom phi
         | None -> false) in
    constrains_index || List.exists refined_pattern args
  | PAnd (a, b, _) -> refined_pattern a || refined_pattern b
  | Zero _ | One _ | PVar _ -> false

let is_single_unrefined_cns ?family_counts k =
  match Hashtbl.find_opt sigma k with
  | Some (_, phi, _, c_n, _) when not (List.exists guard_atom phi) ->
    (match family_counts with
     | Some tbl -> Option.value ~default:0 (Hashtbl.find_opt tbl c_n) = 1
     | None ->
       Hashtbl.fold (fun k' (_, _, _, c_n', _) ok ->
           ok && (k' = k || c_n' <> c_n))
         sigma true)
  | _ -> false

let rec refutable_pat ?family_counts = function
  | PCons ((Extype _ | CNam "Tuple"), args, _) -> List.exists (refutable_pat ?family_counts) args
  | PCons (k, args, _) ->
    not (is_single_unrefined_cns ?family_counts k) || List.exists (refutable_pat ?family_counts) args
  | PAnd (a, b, _) -> refutable_pat ?family_counts a || refutable_pat ?family_counts b
  | Zero _ | One _ | PVar _ -> false

(* Give a consumed GADT match its own unary arrow predicate. The ordinary
   local-definition rule checks every admitted instance in the original
   lexical environment. The old use instantiates the inferred scheme. *)
let name_consumed_matches e tests =
  let used = ref Strings.empty and serial = ref 0 in
  let rec fresh () =
    incr serial;
    let name = "_match_result" ^ string_of_int !serial in
    if Strings.mem name !used then fresh () else name in
  let refined = function
    | Lam ((), arms, _) -> List.exists (fun (p, _, _) -> refined_pattern p) arms
    | _ -> false in
  let bind fn loc use =
    (* Descendants have already been visited, including references that will
       lie in the scope of the new binder. *)
    let x = fresh () in
    Letrec (None, None, x, fn, use (Var (x, expr_loc fn)), loc) in
  let name consumed = function
    | Var (x, _) as e -> used := Strings.add x !used; e
    | App (fn, arg, loc) when consumed && refined fn ->
      bind fn loc (fun f -> App (f, arg, loc))
    | Letin (doc, p, fn, body, loc) when refined fn ->
      (* Keep the original binding monomorphic even if its RHS can now be
         given a polymorphic contract. *)
      bind fn loc (fun f -> Letin (doc, p, f, body, loc))
    | fn when consumed && refined fn -> bind fn (expr_loc fn) (fun f -> f)
    | e -> e in
  let result = rewrite_matches name e tests in
  if !serial = 0 then None else Some result

(* A call's instance of a local definition's necessary contract: a fresh
   copy of its arrow equated with the call's type, and the contract atoms
   that [keep] selects. *)
let contract_instance ~keep contract t loc facts =
  match Lazy.force contract with
  | None -> facts
  | Some scheme ->
    let _, phi, arrow = freshen_val_scheme scheme in
    Eqty (t, arrow, loc) :: List.rev_append (List.filter keep phi) facts

let structural_atom = function
  | Eqty (a, b, _) -> typ_is_type a && typ_is_type b
  | _ -> false

(* The premise of a nested [if] arm. It cannot entail a type equation, so
   the type structure of the arm does not depend on it. *)
let comparisons_only = List.for_all (function
    | Terms.A (Num_atom (NumDefs.Leq _)) -> true
    | _ -> false)

(* An ordinary let has one alternative. Its link only names the let's type,
   so [b0 = rhs ⟹ cn] under a universal [b0] asserts what [b0 = rhs ∧ cn]
   does under an existential one. *)
let ordinary_let = function
  | Or (b0, [bs, (A [NotEx (rhs, _)] as c_cn), ([Eqty (TVar x, t, _)] as link), _], cn)
    when VarSet.is_empty bs && x = b0 && t = rhs -> Some (b0, c_cn, link, cn)
  | _ -> None

(* The type of a let's RHS, the link that binds it, the let's other
   alternatives, and the continuation. A let with other alternatives may open
   a package instead, unless its RHS has a [known_rhs]. *)
let let_opening = function
  | Or (v, (bs, A [NotEx (rhs, _)], [Eqty (TVar x, t, _) as link], _) :: others, sub)
    when VarSet.is_empty bs && x = v && t = rhs -> Some (rhs, link, others, sub)
  | _ -> None

let known_rhs = function
  | TCons (CNam _, _) | Fun _ -> true
  | _ -> false

(* A local recursive definition checks every member of its input predicate.
   Project its mandatory equations onto the arrow. A constructor-only premise
   may be used once the accumulated equations already entail it. The summary
   does not depend on any recursive predicate or guarded RHS.

   Given [callees], the summary is structural instead (#1037). It holds only
   type-sort equations, which it also reads beneath comparisons, past a let
   that opens no package, and from the summaries of the local definitions in
   [callees]. An index within a type may then hold only beneath a comparison,
   so the reader must erase it.
   [callees] lists the definitions completed before this one. A call to this
   definition or to an enclosing one is therefore dropped, as is a call to
   any definition outside the toplevel one, and forcing summaries ends. *)
let necessary_contract ?callees gamma anchor body =
  let captured = List.fold_left (fun free (_, (bound, phi, t)) ->
      let used = VarSet.union (fvs_typ t) (fvs_formula phi) in
      VarSet.union free (VarSet.diff used (vars_of_list bound))) VarSet.empty gamma in
  let add_atom facts atom = match callees, atom with
    | None, _ -> if guard_atom atom then atom :: facts else facts
    | Some callees, PredVarU (i, t, loc) ->
      (match List.assoc_opt i callees with
       | Some contract -> contract_instance ~keep:structural_atom contract t loc facts
       | None -> facts)
    | Some _, _ -> if structural_atom atom then atom :: facts else facts in
  (* [pending] pairs each part that waits with the test that admits it. *)
  let rec collect (facts, pending as acc) = function
    | A atoms -> List.fold_left add_atom facts atoms, pending
    | And parts -> List.fold_left collect acc parts
    | Ex (_, part) | Impl ([], part) -> collect acc part
    | Impl (prem, part) when callees <> None && comparisons_only prem -> collect acc part
    | Impl (prem, part) when List.for_all (function Eqty _ -> true | _ -> false) prem ->
      let implied apply = List.for_all (function
          | Eqty (a, b, _) -> apply a = apply b | _ -> false) prem in
      facts, (implied, part) :: pending
    | Or _ as cn when callees <> None ->
      (match let_opening cn with
       | Some (_, link, [], part) -> collect acc (cn_and (A [link]) part)
       | Some (rhs, link, _, part) ->
         facts, ((fun apply -> known_rhs (apply rhs)), cn_and (A [link]) part) :: pending
       | None -> acc)
    | All _ | Or _ | Impl _ | ArmCheck _ | RigidInhab _ -> acc in
  let rec close (facts, pending) =
    let solved = unify ~use_quants:false empty_q facts in
    let apply = subst_typ solved.cnj_typ in
    let ready, rest = List.partition (fun (admits, _) -> admits apply) pending in
    if ready <> [] then close (List.fold_left
        (fun acc (_, part) -> collect acc part) (facts, rest) ready) else
    let shared = VarMap.filter (fun v _ -> VarSet.mem v captured) solved.cnj_typ in
    let numeric = if callees = None then NumLogic.formula_of_sort solved.cnj_num else [] in
    let arrow = apply anchor and phi = to_formula shared @ numeric in
    let vs = VarSet.diff (VarSet.union (fvs_typ arrow) (fvs_formula phi)) captured in
    Some (VarSet.elements vs, phi, arrow) in
  try close (collect ([], []) body)
  with Contradiction _ -> None
     | NumDefs.Coefficient_overflow _ -> None

type guard_check_verdict =
  | Guard_checks
  | Guard_fails of string option
  | Guard_check_undecided of string

type guard_index =
  | One_index
  | No_index
  | Index_not_found
  | Index_undecided

type guard_abduce_result =
  | Guard_abduced of NumDefs.atom list
  | Guard_no_guard_needed
  | Guard_abduce_failed of string
  | Guard_abduce_undecided of string

type guard_branch_input = {
  gb_cn : cnstrnt;
  gb_has_unresolved_local_pred : bool;
}

type guard_solver = {
  gs_abduce :
    guard_vars:Defs.VarSet.t ->
    entry_prem:Terms.formula ->
    ?else_input:guard_branch_input ->
    guard_branch_input ->
    guard_abduce_result;
  gs_check_else_negation :
    comparisons:NumDefs.formula ->
    guard_branch_input ->
    guard_check_verdict;
  gs_check_branch :
    guard_branch_input ->
    guard_check_verdict;
  gs_one_index : guard_branch_input -> guard_index;
  gs_check_instances :
    guard_branch_input ->
    guard_check_verdict;
}

(* The atoms a constraint asserts unconditionally, not those under a
   premise, a universal binder or a disjunction. *)
let rec shallow_atoms acc = function
  | A atoms -> List.rev_append atoms acc
  | And cns -> List.fold_left shallow_atoms acc cns
  | Ex (_, cn) | Impl ([], cn) -> shallow_atoms acc cn
  | All _ | Or _ | Impl _ | ArmCheck _ | RigidInhab _ -> acc

(* The alternative of a [let] that opens the package of the type [rhs]. *)
let package_alternative rhs disjs = match rhs with
  | TCons ((Extype _ as tag), _) ->
    List.find_opt (fun (_, c_cn, _, _) -> List.exists (function
        | Eqty (TCons (c, _), _, _) | Eqty (_, TCons (c, _), _) -> c = tag
        | _ -> false) (shallow_atoms [] c_cn)) disjs
  | _ -> None

(* The atoms a constraint asserts replaced by [f] of them, and its premises
   by [premise] of them. *)
let rec map_asserted ?(premise = Fun.id) f cn =
  let recur = map_asserted ~premise f in
  match cn with
  | A phi -> f phi
  | And cns -> And (List.map recur cns)
  | Impl (prem, cn) -> Impl (premise prem, recur cn)
  | Or (v, disjs, cn) ->
    Or (v, List.map (fun (vs, c_cn, entered, tr) ->
        vs, recur c_cn, premise entered, tr) disjs, recur cn)
  | All (vs, cn) -> All (vs, recur cn)
  | Ex (vs, cn) -> Ex (vs, recur cn)
  | ArmCheck _ | RigidInhab _ -> cn

(* Whether a constraint defines the predicate of a local recursive function. *)
let rec defines_predicate = function
  | A _ | ArmCheck _ | RigidInhab _ -> false
  | And cns -> List.exists defines_predicate cns
  | Impl (prem, cn) ->
    List.exists (function PredVarU _ | PredVarB _ -> true | _ -> false) prem || defines_predicate cn
  | Or (_, disjs, cn) ->
    List.exists (fun (_, c_cn, _, _) -> defines_predicate c_cn) disjs || defines_predicate cn
  | All (_, cn) | Ex (_, cn) -> defines_predicate cn

let rec mentions vs = function
  | A phi | RigidInhab (phi, _) -> not (VarSet.disjoint vs (fvs_formula phi))
  | And cns -> List.exists (mentions vs) cns
  | Impl (prem, cn) -> mentions vs (A prem) || mentions vs cn
  | Or (_, disjs, cn) ->
    List.exists (fun (_, c_cn, entered, _) -> mentions vs c_cn || mentions vs (A entered)) disjs
    || mentions vs cn
  | All (_, cn) | Ex (_, cn) -> mentions vs cn
  | ArmCheck _ -> false

(* A copy of [cn] with the free variables in [ren] renamed and every binder
   fresh, so that the copy and the original can share one prefix. *)
let rec freshen_cnstrnt ren = function
  | A phi -> A (hvsubst_formula ren phi)
  | And cns -> And (List.map (freshen_cnstrnt ren) cns)
  | Impl (prem, cn) -> Impl (hvsubst_formula ren prem, freshen_cnstrnt ren cn)
  | All (vs, cn) -> let vs, ren = freshen_binders ren vs in All (vs, freshen_cnstrnt ren cn)
  | Ex (vs, cn) -> let vs, ren = freshen_binders ren vs in Ex (vs, freshen_cnstrnt ren cn)
  | Or (b0, disjs, cn) ->
    (* The prefix binds [b0] where it first meets an unbound one. *)
    let b0, ren = match VarMap.find_opt b0 ren with
      | Some w -> w, ren
      | None -> let w = freshen_var b0 in w, VarMap.add b0 w ren in
    Or (b0, List.map (fun (bs, c_cn, entered, tr) ->
        let bs, ren = freshen_binders ren bs in
        bs, freshen_cnstrnt ren c_cn, hvsubst_formula ren entered, tr) disjs,
        freshen_cnstrnt ren cn)
  | ArmCheck _ as cn -> cn
  | RigidInhab (phi, lc) -> RigidInhab (hvsubst_formula ren phi, lc)
and freshen_binders ren vs =
  VarSet.fold (fun v (vs, ren) ->
      let w = freshen_var v in VarSet.add w vs, VarMap.add v w ren)
    vs (VarSet.empty, ren)

(* [cn] without its arm checks, except those that [keep] accepts, given the
   premises around them. [keep_inhabited] keeps the checks of rigid schemes. *)
let drop_arm_checks ?(keep = fun _ -> false) ~keep_inhabited cn =
  let rec aux premise = function
    | A _ as cn -> cn
    | RigidInhab _ as cn -> if keep_inhabited then cn else And []
    | ArmCheck _ as cn -> if keep premise then cn else And []
    | And cns -> And (List.map (aux premise) cns)
    | Impl (prem, cn) -> Impl (prem, aux (prem @ premise) cn)
    | Or (v, disjs, cn) ->
      let entered = List.concat_map (fun (_, _, entered, _) -> entered) disjs in
      Or (v, List.map (fun (vs, c_cn, entered, tr) -> vs, aux premise c_cn, entered, tr) disjs,
          aux (entered @ premise) cn)
    | All (vs, cn) -> All (vs, aux premise cn)
    | Ex (vs, cn) -> Ex (vs, aux premise cn) in
  aux [] cn

(* The variables that [cn] binds, and the atoms that it asserts or assumes as
   equations. *)
let rec bound_and_links (bound, links as acc) = function
  | A phi -> bound, phi @ links
  | RigidInhab _ | ArmCheck _ -> acc
  | And cns -> List.fold_left bound_and_links acc cns
  | Impl (prem, cn) -> bound_and_links (bound, equations prem @ links) cn
  | Or (v, disjs, cn) ->
    let acc = List.fold_left (fun (bound, links) (vs, c_cn, entered, _) ->
        bound_and_links (VarSet.union vs bound, equations entered @ links) c_cn)
        (VarSet.add v bound, links) disjs in
    bound_and_links acc cn
  | All (vs, cn) | Ex (vs, cn) -> bound_and_links (VarSet.union vs bound, links) cn
and equations phi = List.filter (function Eqty _ -> true | _ -> false) phi

(* The variables of [vs] and those that [cn] binds and ties to them. *)
let tied_variables vs cn =
  let bound, links = bound_and_links (vs, []) cn in
  let links = List.map (fun atom -> VarSet.inter bound (fvs_atom atom)) links in
  let rec close tied links =
    let near, far = List.partition (fun link -> not (VarSet.disjoint tied link)) links in
    if near = [] then tied else close (List.fold_left VarSet.union tied near) far in
  close vs links

(* [∃vs. value ∧ body], where the types [vs] of a function occur only under the
   comparisons of one branch of [body]. The function's own requirements then
   move into that branch, next to its uses (#1423):

       ∃a. V[a] ∧ (g ⟹ B[a])   is   (∃a. V[a]) ∧ (g ⟹ ∃a. V[a] ∧ B[a])

   The two are equivalent, because the choice of [a] can depend on whether [g]
   holds. It cannot depend on a universal variable of [body], so the search for
   the branch stops at one. The first conjunct types the function where nothing
   calls it.

   An arm of the function whose premise does not depend on [a] is checked in the
   first conjunct alone, because [g] can exclude an arm that is live where the
   program binds the function. If the premise depends on [a], the call can
   exclude the arm, so it is also checked in the branch. [None] means that there
   is no such branch. *)
let bind_in_branch vs value body =
  let bound cn =
    let tied = tied_variables vs value in
    let keep premise = not (VarSet.disjoint tied (fvs_formula premise)) in
    Ex (vs, cn_and (drop_arm_checks ~keep ~keep_inhabited:true value) cn) in
  let rec enter = function
    | And cns ->
      (match List.partition (mentions vs) cns with
       | [cn], others -> Option.map (fun cn -> And (others @ [cn])) (enter cn)
       | _ -> None)
    | Ex (ws, cn) -> Option.map (fun cn -> Ex (ws, cn)) (enter cn)
    | Impl (prem, _) when mentions vs (A prem) -> None
    | Impl (prem, cn) ->
      (match enter cn with
       | Some cn -> Some (Impl (prem, cn))
       | None when prem <> [] && comparisons_only prem -> Some (Impl (prem, bound cn))
       | None -> None)
    | Or (v, ([ws, c_cn, entered, _] as disjs), cn)
      when VarSet.is_empty ws && not (mentions vs c_cn || mentions vs (A entered)) ->
      Option.map (fun cn -> Or (v, disjs, cn)) (enter cn)
    | All (ws, cn) when VarSet.is_empty ws -> enter cn
    | A _ | Or _ | All _ | ArmCheck _ | RigidInhab _ -> None in
  if defines_predicate value then None
  else Option.map (fun body -> cn_and (freshen_cnstrnt VarMap.empty (Ex (vs, value))) body) (enter body)

(* A closed type without an index, such as [()]. *)
let rec unindexed = function
  | TCons (_, args) -> List.for_all unindexed args
  | Fun (a, r) -> unindexed a && unindexed r
  | TVar _ | Alien _ -> false

(* The constraint of an inferred package has one variable for all of its
   parameters. The search solves it to a tuple of them, while a solved package
   has them side by side. Written with a tuple, two packages unify even where a
   variable stands between them. A sole parameter that is a type stands for
   itself, since nothing tells it from such a variable. *)
let tuple_package_typ =
  typ_map {typ_id_map with map_exty = fun id args ->
      TCons (Extype id, match args with
        | [TCons (c, [t])] when c = tuple && typ_is_type t -> [t]
        | [t] when typ_is_type t -> args
        | _ -> [TCons (tuple, args)])}

let tuple_package_indices =
  let typ = tuple_package_typ in
  List.map (function
      | Eqty (a, b, loc) -> Eqty (typ a, typ b, loc)
      | NotEx (t, loc) -> NotEx (typ t, loc)
      | a -> a)

(* [arity] tells how many parameters a solved package has. A tuple of another
   length is itself the sole parameter. *)
let spread_package_indices arity =
  typ_map {typ_id_map with map_exty = fun id args ->
      TCons (Extype id, match args with
        | [TCons (c, ts)] when c = tuple && arity id = Some (List.length ts) -> ts
        | _ -> args)}

(* The postcondition of the solved package [(vs, phi, [res], _, params)] for a
   value of type [t1] and the parameters [t2], with the variables it opens. *)
let package_instance (vs, phi, res, params) t1 t2 loc =
  let fresh, ren = freshening vs in
  let params = List.map (fun v ->
      TVar (match VarMap.find_opt v ren with Some u -> u | None -> v)) params in
  let links = match t2, params with
    | TCons (c, ts), _ when c = tuple && List.compare_lengths ts params = 0 ->
      List.map2 (fun t p -> Eqty (t, p, loc)) ts params
    | _, [p] when typ_is_type p -> [Eqty (t2, p, loc)]
    | _ -> [Eqty (t2, TCons (tuple, params), loc)] in
  fresh, Eqty (t1, hvsubst_typ ren res, loc) :: links @ hvsubst_formula ren phi

let tuple_solver_indices gs =
  let input i = {i with gb_cn = map_asserted ~premise:tuple_package_indices
                            (fun phi -> A (tuple_package_indices phi)) i.gb_cn} in
  { gs_abduce = (fun ~guard_vars ~entry_prem ?else_input branch ->
        gs.gs_abduce ~guard_vars ~entry_prem:(tuple_package_indices entry_prem)
          ?else_input:(Option.map input else_input) (input branch));
    gs_check_else_negation = (fun ~comparisons branch ->
        gs.gs_check_else_negation ~comparisons (input branch));
    gs_check_branch = (fun branch -> gs.gs_check_branch (input branch));
    gs_one_index = (fun branch -> gs.gs_one_index (input branch));
    gs_check_instances = (fun branch -> gs.gs_check_instances (input branch)) }

module Obs = HoleObs.Make (struct
    type nonrec cnstrnt = cnstrnt
    let shallow_atoms = shallow_atoms
  end)
open Obs

(* A let links the pattern to its RHS. Where the let may open a package,
   wait for the type of the RHS before following the continuation. *)
(* [under] says which premises the traversal may cross. *)
let rec collect_plain_lets ?(under = fun _ -> false) add_atom (facts, openings as acc) = function
  | A atoms -> List.fold_left add_atom facts atoms, openings
  | And parts -> List.fold_left (collect_plain_lets ~under add_atom) acc parts
  | Ex (_, part) | Impl ([], part) -> collect_plain_lets ~under add_atom acc part
  | Impl (prem, part) when under prem -> collect_plain_lets ~under add_atom acc part
  | Or _ as cn ->
    (match let_opening cn with
     | Some (_, link, [], sub) ->
       collect_plain_lets ~under add_atom acc (cn_and (A [link]) sub)
     | Some (rhs, link, _, sub) -> facts, (rhs, link, [], sub) :: openings
     | None -> acc)
  | All _ | Impl _ | ArmCheck _ | RigidInhab _ -> acc

(* The facts [collect] gathers from [cn] and from the continuation of each
   let once the facts so far give its RHS a type that [plain] accepts.
   [openings] are the lets entered before [cn]. *)
let close_plain_lets ?(plain = known_rhs) ?(openings = []) ~use_quants ~solve q collect cn =
  let rec close previous (facts, openings) =
    let facts = List.rev_append (solve facts) previous in
    if openings = [] then facts else
    let sep = unify ~use_quants q facts in
    let more, waiting = List.fold_left (fun (added, waiting) ((rhs, link, _, sub) as op) ->
        if plain (subst_typ sep.cnj_typ rhs) then collect (link :: added, waiting) sub
        else added, op :: waiting) ([], []) openings in
    if more = [] then facts else close facts (more, waiting) in
  close [] (collect ([], openings) cn)

(* Keep necessary first-order observations. Existential names are fresh per
   occurrence. A plain let binds the RHS itself. A package supplies its local
   witness only after entry into that let's body. *)
let guard_context contracts observations =
  let boundaries = ref [] in
  let add_atom facts = function
    | PredVarU (i, t, loc) when Hashtbl.mem contracts i ->
      contract_instance ~keep:(fun _ -> true) (Hashtbl.find contracts i) t loc facts
    | atom -> if guard_atom atom then atom :: facts else facts in
  let collect = collect_plain_lets add_atom in
  let observe acc = function
    | Evaluated cn -> collect acc cn
    | Entered_let (cn, rhs, plain, packages) ->
      let facts, openings = collect acc cn in
      facts, (rhs, plain, packages, A []) :: openings
    | Rigid _ | Local_precond _ -> acc in
  let rec close (facts, openings) =
    let solved = unify ~use_quants:false empty_q facts in
    let open_one ((added, waiting) as acc) ((rhs, plain, packages, sub) as opening) =
      match subst_typ solved.cnj_typ rhs with
      | TCons (CNam _, _) | Fun _ -> collect (plain :: added, waiting) sub
      | TCons ((Extype _ as tag), _) when List.mem_assoc tag packages ->
        let entered = List.assoc tag packages in
        List.iter (function
            | Terms.A (Num_atom (NumDefs.Leq (a, b, loc))) ->
              boundaries := NumDefs.Eq (a, b, loc) :: !boundaries
            | _ -> ()) entered;
        collect acc (A entered)
      | _ -> added, opening :: waiting in
    let added, waiting = List.fold_left open_one ([], []) openings in
    if added <> [] then close (List.rev_append added facts, waiting) else
    match NumLogic.satisfiable solved.cnj_num with
    | Left _ -> None
    | Right state -> Some (state, !boundaries) in
  try close (List.fold_left observe ([], []) observations)
  with Contradiction _ -> None
     | NumDefs.Coefficient_overflow _ -> None

let excludes_comparisons state comparisons =
  try match NumLogic.satisfiable ~state comparisons with Left _ -> true | Right _ -> false
  with NumDefs.Coefficient_overflow _ -> false

let integer_complement = function
  | Terms.A (Num_atom atom) -> NumDefs.int_complement atom
  | _ -> None

type band_endpoint = Literal of int | Bound_value of string * loc

type 'a guard_band = At_least of 'a | At_most of 'a | Between of 'a * 'a
type observed_bands = band_endpoint guard_band list ref

let map_band f = function
  | At_least x -> At_least (f x) | At_most x -> At_most (f x)
  | Between (a,b) -> Between (f a,f b)
type guard_bounds =
  | Observe_comparisons of bool ref
  | Prove_complements of bool ref * observed_bands
  | Probe_boundaries of observed_bands

(* A comparison forced on even one package boundary is a poor choice to
   falsify throughout an opening. Use the remaining position to propose a
   goal. Only the check on the full package can certify the assertion. *)
let remaining_comparison mode context conditions =
  match conditions, context with
  | [_], _ -> Some 0
  | _, Some (state, boundaries) ->
    let candidates = mapi_some (fun i atom -> match integer_complement atom with
        | Some neg when not (excludes_comparisons state [neg]) -> Some (i, neg)
        | _ -> None) conditions in
    (match candidates, mode with
     | [(i, _)], _ -> Some i
     | _ :: _ :: _, Prove_complements (seen,_) ->
       if boundaries <> [] then seen := true;
       None
     | _ :: _ :: _, Probe_boundaries _ ->
       let probes = map_some (fun eq ->
           try match NumLogic.satisfiable ~state [eq] with
             | Left _ -> None | Right boundary -> Some boundary
           with NumDefs.Coefficient_overflow _ -> None) boundaries in
       (match List.filter (fun (_, neg) ->
            not (List.exists (fun probe -> excludes_comparisons probe [neg]) probes)) candidates with
        | [(i, _)] -> Some i | _ -> None)
     | _ -> None)
  | _ -> None

type source_arm = (written_scheme option, unit) clause
type arm_check = Check_with_postconditions of int option | No_assertion_goal
type assertion_goals =
  | No_assertion_goals
  | Collect_assertion_goals of (source_arm * (unit -> arm_check)) list ref * guard_bounds
  | Check_assertion_goals of source_arm list * (source_arm * int) list

type numeric_band = NumDefs.term guard_band
(* A call policy types each recursive call at one instance of its scheme,
   whose key is fixed by the scheme's parameters and the call's arguments
   before the result is opened. Choosing the key after the opening needs a
   type of the form ∃l.∀k, which the system does not have (#38). *)
type call_policy = No_call_policy | Exclude_bands of numeric_band list
(* [Refuted] names the recursive call that no key can type. *)
type admission = Admitted | Unavailable | Refuted of loc

let unavailable_key_msg =
  "No admitted call key avoids every guarded band"

(* The search compares the location, which stays that of the definition. *)
let unavailable_key ~call definition =
  Contradiction (Num_sort, unavailable_key_msg, None,
                 {(expr_loc definition) with shown = Some call})

let successor_bound_msg = "The recursive step violates the written result bound "

(* The bands an opening avoids, and the fresh instance it opens: a package
   type, its variables, and the premises tying it to the call's arguments. *)
type replay = Outside_bands of cns_name * numeric_band list * (typ * VarSet.t * formula)

(* At an integer opening, failure of lo <= r <= hi has unit slack on
   at least one side. Fresh names avoid negating an input coefficient. *)
let outside_bands loc value bands =
  let open NumDefs in
  let alias term =
    let x = fresh_var (term_sort term) in x, Lin (1,1,x), Eq (Lin (1,1,x),term,loc) in
  let x,r,link = alias value in
  let complement a b =
    match int_complement (Leq (a,b,loc)) with
    | Some atom -> atom
    | None -> raise (NoAnswer (Num_sort, "A guard band needs integer operands",None,loc)) in
  let side a b = match complement a b with
    | Leq (left,right,_) -> diff left right
    | _ -> assert false in
  let outside (vs,phi) = function
    | At_least lo -> vs,complement lo r::phi
    | At_most hi -> vs,complement r hi::phi
    | Between (lo,hi) ->
      let i,l,left = alias lo and j,h,right = alias hi in
      add_vars [i;j] vs, Subopti (side l r,side r h,loc)::left::right::phi in
  let vars,atoms = List.fold_left outside (VarSet.singleton x,[link]) bands in
  vars,NumLogic.formula_of_sort atoms

(* None denotes zero, Some i the numeric index at parameter position i.
   A bound enters a round only after every constructor justifies it from
   the preceding round's facts about immediate value fields. *)
let index_bound args loc (left,right) =
  let term = function
    | None -> NumDefs.Cst (0,1)
    | Some i -> NumLogic.num_of (List.nth args i) in
  NumDefs.Leq (term left,term right,loc)

(* Extract numeric facts from a constructor guard without requiring solved
   type equalities: [constructor_subst] falls back to the raw guard on
   coefficient overflow, and dropping non-numeric atoms only weakens the
   premise. *)
let numeric_guard phi =
  map_some (fun atom ->
      match numeric_guard_atom atom with
      | Some (Guard_num a) -> Some a
      | Some (Guard_false lc) ->
        Some (NumDefs.Leq (NumDefs.Cst (1, 1), NumDefs.Cst (0, 1), lc))
      | None -> None) phi

let constructor_value_bounds decls =
  let families = map_some (function
      | ITypConstr (_,(CNam _ as name),sorts,_,_)
        when List.exists is_numeric_sort sorts && name <> numtype && name <> integertype ->
        let rules = map_some (function
            | IValConstr (_,_,_,phi,fields,parent,params,_,loc) when parent=name ->
              Some (numeric_guard phi, fields, params, loc)
            | _ -> None) decls in
        if rules=[] then None else
        let positions = None :: map_some (fun (i,s) ->
            if is_numeric_sort s then Some (Some i) else None) (List.mapi (fun i s -> i,s) sorts) in
        let pool = concat_map (fun i -> map_some (fun j ->
            if i=j then None else Some (i,j)) positions) positions in
        Some (name,sorts,rules,pool)
      | _ -> None) decls in
  let rec close previous =
    let child loc = function
      | TCons (name,args) when List.mem_assoc name previous ->
        List.map (index_bound args loc) (List.assoc name previous)
      | _ -> [] in
    let next = List.map (fun (name,_,rules,pool) ->
        let checks = List.map (fun (guard,fields,args,loc) ->
            match
              try Some (NumLogic.satisfiable (guard @ concat_map (child loc) fields))
              with NumLogic.Projection_limit _ -> None
            with
            | None -> fun _ -> false
            | Some (Left _) -> fun _ -> true
            | Some (Right state) -> fun bound ->
              try NumLogic.implies_cnj state [index_bound args loc bound]
              with NumLogic.Projection_limit _ -> false) rules in
        let prior = List.assoc name previous in
        name, List.filter (fun bound -> List.mem bound prior ||
            List.for_all (fun check -> check bound) checks) pool)
        families in
    if next=previous then next else close next in
  let proved = close (List.map (fun (name,_,_,_) -> name,[]) families) in
  map_some (fun (name,sorts,_,_) -> match List.assoc name proved with
      | [] -> None | bounds -> Some (name,(sorts,bounds))) families

let value_patterns families relevant e arrow =
  let rec collect args e = match args,e with
    | TCons (name,params)::rest,Lam (_,arms,_) ->
      concat_map (fun (pat,_,body) ->
          let nested = collect rest body in
          match pat with
          | PVar (_,loc) when List.mem_assoc name families ->
            let sorts,bounds = List.assoc name families in
            if VarSet.is_empty (VarSet.inter relevant
                (NumDefs.fvs_formula (List.map (index_bound params loc) bounds)))
            then nested else (pat,(name,sorts,bounds))::nested
          | _ -> nested) arms
    | _::rest,Lam (_,arms,_) -> concat_map (fun (_,_,body) -> collect rest body) arms
    | _ -> [] in
  collect (arg_types arrow) e

(* Whether matching [pat] fixes the shape of the value, beyond [()]. *)
let rec inspects_shape = function
  | PCons (CNam "Tuple", [], _) -> false
  | PCons (Extype _, args, _) -> List.exists inspects_shape args
  | PCons _ -> true
  | PAnd (p1, p2, _) -> inspects_shape p1 || inspects_shape p2
  | Zero _ | One _ | PVar _ -> false

(* The syntax of a value as a function of at least so many arguments, or as a
   tuple. [Arrows 0] says nothing about the value. *)
type value_shape = Arrows of int | Parts of value_shape list

let rec holds_function = function
  | Arrows n -> n > 0
  | Parts shapes -> List.exists holds_function shapes

let rec part_shapes p shape = match p, shape with
  | PVar (x, _), _ -> [x, shape]
  | PCons (CNam "Tuple", ps, _), Parts shapes when List.compare_lengths ps shapes = 0 ->
    List.concat (List.map2 part_shapes ps shapes)
  | _ -> List.map (fun x -> x, Arrows 0) (pat_vars [] p)

(* Whether matching only names a value and its components. *)
let rec names_parts = function
  | PVar _ | One _ -> true
  | PCons (CNam "Tuple", ps, _) -> List.for_all names_parts ps
  | PCons _ | PAnd _ | Zero _ -> false

(* As [inspects_shape], for the value of [e]. Unpacking a tuple the program
   writes there inspects only its components. *)
let rec inspects_value p e =
  match p, e with
  | PCons (CNam "Tuple", ps, _), Cons (CNam "Tuple", es, _)
    when List.compare_lengths ps es = 0 -> List.exists2 inspects_value ps es
  | PAnd (p1, p2, _), _ -> inspects_value p1 e || inspects_value p2 e
  | _ -> inspects_shape p

type local_written_entry = {
  lw_chi_id : int;
  lw_loc : Defs.loc;
  lw_name : string;
  lw_binders : (int * Defs.var_name) list;
  lw_scope : guard_observation Lazy.t list;
}

(* The items connected to [seed] through the variables [vars] projects. *)
let connected_by vars seed items =
  let rec loop vs =
    let vs' = List.fold_left (fun acc a ->
        let avs = vars a in
        if VarSet.is_empty (VarSet.inter acc avs) then acc
        else VarSet.union acc avs) vs items in
    if VarSet.cardinal vs' = VarSet.cardinal vs then vs else loop vs' in
  let reach = loop seed in
  List.filter (fun a -> not (VarSet.is_empty (VarSet.inter reach (vars a)))) items

let connected_undirected seed phi = connected_by fvs_atom seed phi

(* A hole's value can reach a guard's detached branches along any path the
   observation graph follows (#966). When a guard's branches use a local,
   the item's ordinary holes are refused rather than tracked along each
   path. [hole_reports] applies this to the item's body and tests
   together, since each is generated on its own. *)
let has_detached_uses =
  List.exists (fun h -> match h.hole_guard with
      | Some gh -> gh.gh_uses <> []
      | None -> false)

let constr_gen_expr_with_arities ?paired ?paired_openings ?package_openings ?pattern_copies ?(value_patterns=[]) ?holes ?on_hole_obs ?local_written ?family_counts ?(shadowed_scalars=CNames.empty) ?(rigid_without_chi=false) ?rigid_params ?rigid_preconds ?(written=[]) ?defines ?(in_body=true) ~assertion_goals arities gamma e t =
  let is_trusted_scalar = function
    | TCons (c, [_]) when c = integertype && not (CNames.mem c shadowed_scalars) -> true
    | TCons (c, []) when c = booltype && not (CNames.mem c shadowed_scalars) -> true
    | _ -> false in
  (* Which parameters of an arrow [admits] accepts, and whether its result is
     a trusted scalar. A type variable as the result gives [open_result]. *)
  let rec arrow_params ~admits ~open_result = function
    | Fun (arg, r) ->
      Option.map (fun (rest, ret_sc) -> admits arg :: rest, ret_sc)
        (arrow_params ~admits ~open_result r)
    | TVar _ -> open_result
    | ret -> Some ([], is_trusted_scalar ret) in
  let cns_arg_scalars = arrow_params ~admits:is_trusted_scalar ~open_result:None in
  (* A callee cannot invoke an argument of arbitrary type. *)
  let unknown_params (vs, _, ty) =
    arrow_params ty ~open_result:(Some ([], false)) ~admits:(function
        | TVar v -> List.mem v vs
        | arg -> is_trusted_scalar arg) in
  let contracts = Hashtbl.create 2 in
  (* Structural contracts of the local definitions completed so far. Guard
     collection may run beside hole observation, and needs [contracts] with
     its numeric atoms. *)
  let shape_contracts = ref [] in
  let local_uses = Hashtbl.create 2 in
  let asserted_indices = ref VarSet.empty in
  let scheme_instances = ref [] in
  (* The recursive definitions around the current expression, by the schemes
     that [gamma] gives them, the uses of each in its own body, and the
     predicates of the definitions nested in one. *)
  let enclosing = ref (Option.to_list defines) in
  let recursive_calls = ref [] and nested = ref [] in
  let inside scheme generate =
    let saved = !enclosing in
    enclosing := scheme :: saved;
    Fun.protect ~finally:(fun () -> enclosing := saved) generate in
  let passing_results () =
    List.fold_left (fun acc (_, phi, _) ->
        List.filter_map (function PredVarU (i, _, _) -> Some i | _ -> None) phi @ acc)
      !nested !enclosing in
  let alias_arities = Hashtbl.create 2 in
  let rec known_arrows gamma = function
    | App (f, _, _) -> max 0 (known_arrows gamma f - 1)
    | Var (x, _) when List.mem_assoc x gamma ->
      let _, phi, typ = List.assoc x gamma in
      let depth = match typ with
        | TVar v when Hashtbl.mem alias_arities v -> Hashtbl.find alias_arities v
        | _ -> List.length (arg_types typ) in
      List.fold_left (fun n -> function
          | PredVarU (i, arg, _) when arg = typ && Hashtbl.mem arities i ->
            max n (Hashtbl.find arities i)
          | _ -> n) depth phi
    | e -> lambda_depth e in
  (* What evaluating the expression gives, as far as its syntax tells.
     [locals] has the shapes of the variables bound inside it. *)
  let rec value_shape locals gamma = function
    | Var (x, _) when List.mem_assoc x locals -> List.assoc x locals
    | App (f, _, _) ->
      (match value_shape locals gamma f with
       | Arrows n -> Arrows (max 0 (n - 1))
       | Parts _ -> Arrows 0)
    | Cons (CNam "Tuple", args, _) -> Parts (List.map (value_shape locals gamma) args)
    | Letin (_, p, e1, e2, _) ->
      value_shape (part_shapes p (value_shape locals gamma e1) @ locals) gamma e2
    | Letrec (_, _, x, e1, e2, _) ->
      let shape = value_shape ((x, Arrows 0) :: locals) gamma e1 in
      value_shape ((x, shape) :: locals) gamma e2
    | e -> Arrows (known_arrows gamma e) in
  let moved_functions = ref 0 in
  let elim_extype = ref [] and preserve = ref [] in
  let collecting = match assertion_goals with Collect_assertion_goals _ -> true | _ -> false in
  (* A hole's report and a rigid local-scheme check read the same
     observations that guard collection builds (#432, #468). *)
  let observing = collecting || holes <> None || local_written <> None in
  let gamma0 = gamma in
  (* Only a saturated reference to this recursive binding gets a paired
     opening. A local binding with the same spelling has its own scheme. *)
  let rec paired_call gamma depth = function
    | App (fn,_,_) -> paired_call gamma (depth+1) fn
    | Var (name,_) ->
      (match paired with
       | Some (binding,(vs,phi,arrow),other) when depth = List.length (arg_types arrow) &&
           (try List.assoc name gamma == binding with Not_found -> false) ->
         let vs,renaming = freshening vs in
         Some (vs, hvsubst_formula renaming phi, hvsubst_typ renaming arrow,
               other renaming)
       | _ -> None)
    | _ -> None in
  let is_split_exlam = function
    | ExLam (_, [One _, [], Hole (Cases _, _)], _) -> true
    | _ -> false in
  let is_split_lam = function
    | Lam (_, [One _, [], Hole (Cases _, _)], _)
    | ExLam (_, [One _, [], Hole (Cases _, _)], _) -> true
    | _ -> false in
  let builtin_progseq_scheme = List.assoc builtin_progseq builtin_gamma in
  let is_unshadowed_progseq gamma fn =
    fn = builtin_progseq
    && (try List.assoc builtin_progseq gamma == builtin_progseq_scheme
        with Not_found -> false) in
  let next_oe_id = ref 0 in
  let next_hole_id = ref 0 in
  let oe_empty = { oe_id = 0; oe_fvs = []; oe_lo = max_int; oe_hi = 0; oe_kind = Oe_cns [] } in
  let merge_fvs lists = List.sort_uniq String.compare (List.concat lists) in
  let drop_names bound fvs = List.filter (fun x -> not (List.mem x bound)) fvs in
  let merge_range oes =
    List.fold_left (fun (lo, hi) e -> (min lo e.oe_lo, max hi e.oe_hi)) (max_int, 0) oes in
  let mk_oe oe_kind =
    if holes = None then oe_empty
    else begin
      incr next_oe_id;
      let oe_fvs, (oe_lo, oe_hi) = match oe_kind with
        | Oe_cns _ | Oe_abort -> [], (max_int, 0)
        | Oe_hole h ->
          (* A closure around a guard hole captures what the detached
             branches use, so that discovery can find it (#1102). *)
          Option.fold ~none:[] ~some:(fun gh -> gh.gh_uses) h.hole_guard,
          (h.hole_id, h.hole_id)
        | Oe_var (x, _) | Oe_global_alias (x, _) -> [x], (max_int, 0)
        | Oe_seq (es, ret) ->
          let all = match ret with Some e -> e :: es | None -> es in
          merge_fvs (List.map (fun e -> e.oe_fvs) all), merge_range all
        | Oe_bag es ->
          merge_fvs (List.map (fun e -> e.oe_fvs) es), merge_range es
        | Oe_app (e1, e2) ->
          merge_fvs [e1.oe_fvs; e2.oe_fvs], merge_range [e1; e2]
        | Oe_let (whole, other, rhs, body, _, _) ->
          merge_fvs [rhs.oe_fvs; drop_names (whole @ other) body.oe_fvs], merge_range [rhs; body]
        | Oe_letrec (x, rhs, body, _) ->
          let fvs = drop_names [x] (merge_fvs [rhs.oe_fvs; body.oe_fvs]) in
          fvs, merge_range [rhs; body]
        | Oe_lam (_, arms, shadowed_arms) ->
          let arm_fvs arm =
            drop_names arm.oa_vars (merge_fvs (List.map (fun e -> e.oe_fvs) (arm_oes arm))) in
          let fvs = merge_fvs (List.map arm_fvs (arms @ shadowed_arms)) in
          let all_oes = List.concat_map arm_oes (arms @ shadowed_arms) in
          fvs, merge_range all_oes
        | Oe_attach (_, _, _, inner) | Oe_arg_scope (_, _, inner) ->
          inner.oe_fvs, (inner.oe_lo, inner.oe_hi) in
      { oe_id = !next_oe_id; oe_fvs; oe_lo; oe_hi; oe_kind }
    end in
  let target_visits = ref 0 and target_path_checks = ref 0 and target_entries = ref 0 in
  let rec collect_all_holes acc oe =
    incr target_visits;
    if oe.oe_lo > oe.oe_hi then acc
    else match oe.oe_kind with
      | Oe_hole h -> h :: acc
      | Oe_cns _ | Oe_var _ | Oe_global_alias _ | Oe_abort -> acc
      | Oe_seq (es, ret) ->
        let acc = List.fold_left collect_all_holes acc es in
        Option.fold ~none:acc ~some:(collect_all_holes acc) ret
      | Oe_bag es ->
        List.fold_left collect_all_holes acc es
      | Oe_app (e1, e2) ->
        collect_all_holes (collect_all_holes acc e1) e2
      | Oe_let (_, _, rhs, body, _, _) | Oe_letrec (_, rhs, body, _) ->
        collect_all_holes (collect_all_holes acc rhs) body
      | Oe_lam (_, arms, shadowed_arms) ->
        List.fold_left (fun acc arm ->
            List.fold_left collect_all_holes acc (arm_oes arm))
          acc (arms @ shadowed_arms)
      | Oe_attach (_, _, _, inner) | Oe_arg_scope (_, _, inner) ->
        collect_all_holes acc inner in
  let rec unwrap_lam prefix oe =
    incr target_visits;
    match oe.oe_kind with
    | Oe_lam (_, arms, shadowed_arms) -> Some (prefix, oe.oe_id, arms, shadowed_arms)
    | Oe_seq (es, Some ret) -> unwrap_lam (es @ prefix) ret
    | Oe_attach (_, _, _, inner) | Oe_arg_scope (_, _, inner) -> unwrap_lam prefix inner
    | _ -> None in
  let add_per_arm path h per_arm =
    let rec insert = function
      | [] -> [(path, [h])]
      | (p, hs as entry) :: rest ->
        incr target_path_checks;
        if p = path then (p, h :: hs) :: rest else entry :: insert rest in
    insert per_arm in
  let rec peel_app args oe =
    incr target_visits;
    match oe.oe_kind with
    | Oe_app (e1, e2) -> peel_app (e2 :: args) e1
    | _ -> (oe, args) in
  let rec split_arg_holes path (direct, per_arm, crossed) oe =
    incr target_visits;
    if oe.oe_lo > oe.oe_hi then (direct, per_arm, crossed)
    else match oe.oe_kind with
      | Oe_hole h ->
        if path = [] then (h :: direct, per_arm, crossed)
        else (direct, add_per_arm path h per_arm, crossed)
      | Oe_cns _ | Oe_var _ | Oe_global_alias _ | Oe_abort -> (direct, per_arm, crossed)
      | Oe_seq (es, ret) ->
        let acc = List.fold_left (split_arg_holes path) (direct, per_arm, crossed) es in
        Option.fold ~none:acc ~some:(split_arg_holes path acc) ret
      | Oe_bag es ->
        List.fold_left (split_arg_holes path) (direct, per_arm, crossed) es
      | Oe_attach (_, _, _, inner) | Oe_arg_scope (_, _, inner) ->
        split_arg_holes path (direct, per_arm, crossed) inner
      | Oe_let (_, _, rhs, body, has_prem, _) ->
        let acc = split_arg_holes path (direct, per_arm, crossed) rhs in
        let body_path = if has_prem then Step_refut_let oe.oe_id :: path else path in
        split_arg_holes body_path acc body
      | Oe_letrec (_, rhs, body, _) ->
        let acc = split_arg_holes path (direct, per_arm, crossed) rhs in
        split_arg_holes path acc body
      | Oe_app _ ->
        let head, args = peel_app [] oe in
        let acc = List.fold_left (split_arg_holes path) (direct, per_arm, crossed) args in
        let rec apply_head acc e remaining =
          match unwrap_lam [] e, remaining with
          | Some (prefix, lam_oe_id, arms, shadowed_arms), _ :: rest ->
            let acc = List.fold_left (split_arg_holes path) acc prefix in
            if is_straight_line_lam arms shadowed_arms then
              apply_head acc (List.hd arms).oa_body rest
            else
              let direct, per_arm, crossed =
                List.fold_left (fun (d, pa, c) (idx, arm) ->
                    let d, pa, c = match arm.oa_first_guard with
                      | Some g ->
                        if idx = 0 && not arm.oa_has_prem then
                          split_arg_holes path (d, pa, c) g
                        else (d, pa, collect_all_holes c g)
                      | None -> (d, pa, c) in
                    let c = List.fold_left collect_all_holes c arm.oa_later_guards in
                    let arm_path = Step_arm (lam_oe_id, idx) :: path in
                    split_arg_holes arm_path (d, pa, c) arm.oa_body)
                  acc (List.mapi (fun i a -> (i, a)) arms) in
              let crossed =
                List.fold_left (fun c arm ->
                    List.fold_left collect_all_holes c (arm_oes arm))
                  crossed shadowed_arms in
              (direct, per_arm, crossed)
          | _ -> split_arg_holes path acc e in
        apply_head acc head args
      | Oe_lam _ ->
        (* An unapplied lambda body is not evaluated at the enclosing call or
           constructor site; its holes are handled when invoked or deferred. *)
        (direct, per_arm, crossed) in
  let split_arg_list arg_oes =
    List.fold_left (split_arg_holes []) ([], [], []) arg_oes in
  let known_target_ids direct per_arm crossed =
    let add_id acc h = h.hole_id :: acc in
    let acc = List.fold_left add_id [] direct in
    let acc = List.fold_left (fun a (_, hs) -> List.fold_left add_id a hs) acc per_arm in
    List.fold_left add_id acc crossed in
  let wrap_arg_scope ?(scope_kind = Ordinary_scope) known_ids arg =
    match arg.oe_kind with
    | Oe_cns _ | Oe_abort -> arg
    | Oe_hole _ when scope_kind = Ordinary_scope -> arg
    | _ -> mk_oe (Oe_arg_scope (known_ids, scope_kind, arg)) in
  let wrap_attach_parts direct per_arm crossed oe =
    if direct = [] && per_arm = [] && crossed = [] then oe
    else begin
      (* Any hole syntactically attached to an [App] or [Cons] cannot bypass a
         sequencing frame, since an enclosing partial application could still
         drop its requirements. *)
      let disqualify h =
        incr target_entries;
        h.hole_seq_eligible := false in
      List.iter disqualify direct;
      List.iter (fun (_, hs) -> List.iter disqualify hs) per_arm;
      List.iter disqualify crossed;
      mk_oe (Oe_attach (direct, per_arm, crossed, oe))
    end in
  let wrap_attach arg_oes oe =
    let direct, per_arm, crossed = split_arg_list arg_oes in
    wrap_attach_parts direct per_arm crossed oe in
  let slice_holes ~since recorded =
    let rec take acc = function
      | l when l == since -> acc
      | h :: rest -> take (h :: acc) rest
      | [] -> acc in
    take [] !recorded in
  let recorded_holes () = match holes with Some r -> !r | None -> [] in
  let before_all = recorded_holes () in
  (* Tells the holes recorded since [since] what follows the let around them. *)
  let note_let_body ~since =
    let inside = Option.fold ~none:[] ~some:(slice_holes ~since) holes in
    fun cn -> List.iter (fun h -> h.hole_let_bodies := cn :: !(h.hole_let_bodies)) inside in
  let detached_mode = ref false in
  (* The branches of a guard hole are generated detached, so their uses of
     a local never reach the observation graph. Read them off the source. *)
  let branch_uses locals branches =
    List.filter (fun x -> List.exists (expr_uses_var x) branches)
      (List.sort_uniq String.compare (List.map fst locals)) in
  let split_gamma gamma =
    let rec split acc g =
      if g == gamma0 then List.rev acc, g
      else match g with
        | b :: rest -> split (b :: acc) rest
        | [] -> List.rev acc, [] in
    split [] gamma in
  (* Resolve the RHS before the binder enters scope. Its fresh type
     variable identifies the binding even if either name is rebound. *)
  let global_aliases = Hashtbl.create 2 in
  let rec is_global g env =
    if env == gamma0 then List.mem_assoc g gamma0
    else match env with
      | (x, _) :: rest -> x <> g && is_global g rest
      | [] -> false in
  let record_alias gamma binder p rhs =
    match p, rhs with
    | PVar _, Var (g, _) when holes <> None && is_global g gamma ->
      Hashtbl.add global_aliases binder g
    | _ -> () in
  let rec aux_in scope ?in_neg ?scrutinee ?cases ?split_outer ?operator ?call ?in_app_spine gamma t e =
    match holes with
    | None -> aux_gen scope ?in_neg ?scrutinee ?cases ?split_outer ?operator ?call gamma t e
    | Some _ ->
      aux_gen scope ?in_neg ?scrutinee ?cases ?split_outer ?operator ?call ?in_app_spine gamma t e
  and gen_detached scope gamma goal_ty expr =
    let saved_elim = !elim_extype in
    let saved_preserve = !preserve in
    let saved_pos = !uses_pos_assertions in
    let saved_pkg = Option.map (!) package_openings in
    let saved_copies = Option.map (!) pattern_copies in
    let saved_paired = Option.map (!) paired_openings in
    let saved_lw = Option.map (!) local_written in
    let saved_detached = !detached_mode in
    let chi_lo = !fresh_chi_id in
    detached_mode := true;
    let res =
      Fun.protect
        ~finally:(fun () ->
            detached_mode := saved_detached;
            elim_extype := saved_elim;
            preserve := saved_preserve;
            uses_pos_assertions := saved_pos;
            (match package_openings, saved_pkg with Some r, Some v -> r := v | _ -> ());
            (match pattern_copies, saved_copies with Some r, Some v -> r := v | _ -> ());
            (match paired_openings, saved_paired with Some r, Some v -> r := v | _ -> ());
            (match local_written, saved_lw with Some r, Some v -> r := v | _ -> ()))
        (fun () ->
           let (cn, _), _ = aux_in scope gamma goal_ty expr in
           cn) in
    let chi_hi = !fresh_chi_id in
    res, (chi_lo, chi_hi)
  and aux_gen scope ?(in_neg=false) ?scrutinee ?cases ?split_outer ?operator ?call ?(in_app_spine=false) gamma t e : (cnstrnt * iexpr) * obs_expr =
    let aux = aux_in scope ~in_neg in
    (*[* Format.printf "constr_gen: t=%a e=@\n%a@\n%!"
      pr_ty t pr_uexpr e;
    *]*)
    match e with
    | Var (x, loc) when not (List.mem_assoc x gamma) ->
      raise (Report_toplevel ("Undefined variable "^x, Some loc))
    | Var (x, loc) as e ->
      let scheme = List.assoc x gamma in
      if holes <> None && List.memq scheme !enclosing then
        recursive_calls := loc :: !recursive_calls;
      let vs, phi, res = match operator with
        | None -> freshen_val_scheme scheme
        | Some (phi,res) -> [],phi,res in
      let phi = List.map (fun atom ->
          let origin = atom_loc atom in
          match atom with
          | A _ | Eqty _ ->
            (* A function that is not called here is required of where it is
               named. *)
            replace_loc_atom (at_guard_use (Option.value ~default:loc call) origin) atom
          | _ when origin.call_guards <> [] ->
            replace_loc_atom {origin with call_guards = []} atom
          | _ -> atom) phi in
      let cn = Ex (vars_of_list vs, cn_and (A [Eqty (res, t, loc)]) (A phi)) in
      if holes <> None && not !detached_mode then
        (scheme_instances := (vars_of_list vs, x) :: !scheme_instances;
         List.iter (function
             | PredVarU (i, arg, _) -> Hashtbl.add local_uses i arg
             | _ -> ()) phi);
      let cns_oe = mk_oe (Oe_cns [cn]) in
      let cns_ref =
        if phi = [] then None
        else match cns_arg_scalars res with
          | Some ([], _) -> None
          | params_opt -> Some (cns_oe.oe_id, params_opt) in
      let var = match cns_ref, res with
        | None, TVar v when Hashtbl.mem global_aliases v ->
          Oe_global_alias (x, Hashtbl.find global_aliases v)
        | _ -> Oe_var (x, cns_ref) in
      let oe = mk_oe (Oe_seq ([cns_oe], Some (mk_oe var))) in
      (cn, e), oe
    | Num (i, loc) as e ->
      let cn = A [Eqty (TCons (integertype, [num (NumDefs.Cst (i,1))]), t, loc)] in
      (cn, e), mk_oe (Oe_cns [cn])
    | NumAdd (e1, e2, loc) ->
      let a1 = fresh_var Int_sort in
      let a2 = fresh_var Int_sort in
      let t1 = TCons (integertype, [TVar a1]) in
      let t2 = TCons (integertype, [TVar a2]) in
      (*[* Format.printf "constr_gen_expr: NumAdd=%a + %a@\n%!"
        pr_uexpr e1 pr_uexpr e2; *]*)
      let (cn1, e1), oe1 = aux gamma t1 e1 in
      let (cn2, e2), oe2 = aux gamma t2 e2 in
      let rt = TCons (integertype, [Alien (Num_term NumDefs.(
          Add [Lin (1,1,a1); Lin (1,1,a2)]))]) in
      let eq = A [Eqty (t, rt, {loc with gives = Second})] in
      let oe = mk_oe (Oe_seq ([oe1; oe2; mk_oe (Oe_cns [eq])], None)) in
      (Ex (vars_of_list [a1; a2],
           cn_and cn1 (cn_and cn2 eq)),
       NumAdd (e1, e2, loc)), oe
    | NumCoef (x, e, loc) ->
      let a1 = fresh_var Int_sort in
      let t1 = TCons (integertype, [TVar a1]) in
      (*[* Format.printf "constr_gen_expr: NumCoef=%d * %a@\n%!"
        x pr_uexpr e; *]*)
      let (cn, e), oe1 = aux gamma t1 e in
      let rt = TCons (integertype, [Alien (Num_term NumDefs.(
          Lin (x, 1, a1)))]) in
      let eq = A [Eqty (t, rt, {loc with gives = Second})] in
      let oe = mk_oe (Oe_seq ([oe1; mk_oe (Oe_cns [eq])], None)) in
      (Ex (VarSet.singleton a1,
           cn_and cn eq),
       NumCoef (x, e, loc)), oe
    | String (_, loc) as e ->
      let cn = A [Eqty (ty_string, t, loc)] in
      (cn, e), mk_oe (Oe_cns [cn])
    | Cons (CNam "Tuple", args, loc) ->
      let argvs =
        List.map (fun _ -> fresh_typ_var ()) args in
      let argtys = List.map (fun v -> TVar v) argvs in
      let pairs, oes = List.split (List.map2 (aux gamma) argtys args) in
      let cns, args = List.split pairs in
      let tupt = TCons (tuple, argtys) in
      let eq = A [Eqty (t, tupt, {loc with gives = Second})] in
      let oe = mk_oe (Oe_bag (mk_oe (Oe_cns [eq]) :: oes)) in
      let oe = if holes <> None then wrap_attach oes oe else oe in
      (Ex (vars_of_list argvs, And (eq::cns)),
       Cons (CNam "Tuple", args, loc)), oe
    | Cons (k, args, loc) when not (Hashtbl.mem sigma k)->
      raise (Report_toplevel ("Undefined constructor "^cns_str k, Some loc))
    | Cons (k, args, loc) ->
      let vs, phi, argtys, c_n, c_args =
        freshen_cns_scheme (Hashtbl.find sigma k) in
      if List.length args <> List.length argtys
      then raise
          (Report_toplevel
             (Format.asprintf
                "Arity mismatch for %s (expected %d, found %d): (%a)"
                (cns_str k) (List.length argtys) (List.length args)
                (pr_sep_list " | " pr_uexpr) args,
              Some loc));
      let res = TCons (c_n, List.map (fun v->TVar v) c_args) in
      let pairs, oes = List.split (List.map2 (aux gamma) argtys args) in
      let cns, args = List.split pairs in
      let phi =
        List.map (function
            | (Terms.A _ | Eqty _) as a ->
              let declared = atom_loc a in
              let kind = match k with
                | Extype _ -> Existential_constraint
                | CNam _ when declared.invariant_of <> None -> Datatype_invariant
                | CNam _ -> Constructor_constraint in
              replace_loc_atom
                (if declared.generated then loc else at_guard_use ~kind loc declared) a
            | CFalse declared when declared.invariant_of <> None ->
              CFalse (at_guard_use ~kind:Datatype_invariant loc declared)
            | a -> a) phi in
      let head = A (Eqty (res, t, loc)::phi) in
      (match k with
       | CNam x when holes <> None ->
         scheme_instances := (vars_of_list vs, x) :: !scheme_instances
       | _ -> ());
      let oe =
        if holes <> None then
          let direct, per_arm, crossed = split_arg_list oes in
          let known_ids = known_target_ids direct per_arm crossed in
          let scoped_oes = match k, args with
            (* [pack_value] forwards a completed branch through a fresh
               binding. The existential postcondition belongs to the
               result type, outside the call and constructor requirements
               collected for a hole. *)
            | Extype _, [Var _] -> oes
            | _ -> List.map (wrap_arg_scope known_ids) oes in
          let oe = mk_oe (Oe_bag (mk_oe (Oe_cns [head]) :: scoped_oes)) in
          wrap_attach_parts direct per_arm crossed oe
        else oe_empty in
      let cn = List.fold_left cn_and head cns in
      (*[* Format.printf "constr_gen_expr: Cons=%a@\nphi=%a@\ncn=%a@\n%!"
        pr_uexpr e pr_formula phi pr_cnstrnt cn; *]*)
      (Ex (vars_of_list vs, cn),
       Cons (k, args, loc)), oe
    | App ((Lam ((), cls, _) | ExLam (_, cls, _) as fn), Cons (CNam "Tuple", [], _), loc)
      when Option.is_some (guard_if_arms cls) ->
      let kind, q_loc, e1, e2 = match guard_if_arms cls with
        | Some x -> x | None -> assert false in
      let ex_link_info, outer_cn = match fn with
        | ExLam (ety_id, _, _) ->
          let a0 = fresh_typ_var () in
          let t0 = TVar a0 in
          let chi_id =
            try Hashtbl.find ex_type_chi ety_id
            with Not_found -> assert false in
          let a1 = fresh_typ_var () in
          let t1 = TVar a1 in
          Some (ety_id, chi_id, t1, loc),
          Ex (vars_of_list [a0; a1],
              A [RetType (t, t0, loc);
                 Eqty (t0, TCons (Extype ety_id, [t1]), loc);
                 PredVarU (chi_id, t1, loc)])
        | _ -> None, A [] in
      let oe = match holes with
        | Some recorded when not !detached_mode ->
          let locals, outer = split_gamma gamma in
          let result = fresh_typ_var () in
          let gh_then_cn, gh_then_chis, gh_else_cn, gh_else_chis, gh_else_open =
            match ex_link_info with
            | Some (_, chi_id, t1, ex_loc) ->
              let a_t = fresh_typ_var () and a_e = fresh_typ_var () in
              let cn_t, chi_t = gen_detached scope gamma (TVar a_t) e1 in
              let cn_e, chi_e = gen_detached scope gamma (TVar a_e) e2 in
              (* Connect each detached arm's payload to the solved package's
                 type and postcondition while keeping branch-local witnesses. *)
              Ex (VarSet.singleton a_t,
                  cn_and cn_t (A [PredVarB (chi_id, TVar a_t, t1, ex_loc)])),
              chi_t,
              Ex (VarSet.singleton a_e,
                  cn_and cn_e (A [PredVarB (chi_id, TVar a_e, t1, ex_loc)])),
              chi_e, None
            | None ->
              let cn_t, chi_t = gen_detached scope gamma t e1 in
              let cn_e, chi_e = gen_detached scope gamma (TVar result) e2 in
              cn_t, chi_t,
              map_asserted (fun phi ->
                  A (subst_formula (VarMap.singleton result (t, loc)) phi)) cn_e, chi_e,
              Some (result, cn_e) in
          let gh = {
            gh_kind = kind;
            gh_then_cn;
            gh_then_chis;
            gh_then_holes = (expr_holes e1 <> []);
            gh_else = Some (gh_else_cn, gh_else_chis, expr_holes e2 <> []);
            gh_ex_link = ex_link_info;
            gh_else_open;
            gh_contracts = !shape_contracts;
            gh_uses = branch_uses locals [e1; e2];
            gh_asserted = asserted_indices;
            gh_instances = scheme_instances;
            gh_calls = recursive_calls;
            gh_passing = passing_results ();
          } in
          incr next_hole_id;
          let hole_id = !next_hole_id in
          let h = {
            hole_id; hole_loc = q_loc; hole_goal = t; hole_scope = scope;
            hole_requires = ref []; hole_arm_requires = ref []; hole_obs_unavailable = ref None;
            hole_let_bodies = ref []; hole_recursive_use = ref false; hole_unproved = ref false;
            hole_gamma = locals; hole_outer = outer;
            hole_cases = None; hole_split_outer = None; hole_guard = Some gh; hole_in_body = in_body;
            hole_seq_eligible = ref true;
          } in
          recorded := h :: !recorded;
          mk_oe (Oe_hole h)
        | _ -> oe_empty in
      (outer_cn, Hole (Guard kind, q_loc)), oe
    | App (e1, e2, loc) ->
      let a = fresh_typ_var () in
      let ta = TVar a in
      let is_progseq =
        not in_app_spine
        && match e1 with
        | App (Var (f, _), _, _) -> is_unshadowed_progseq gamma f
        | _ -> false in
      (*[* Format.printf "constr_gen_expr: App=@\n%a@\n%!"
        pr_uexpr e; *]*)
      let ((cn1, e1), oe1), ((cn2, e2), oe2) =
        let forward_scrutinee = match e1 with
          | Lam _ -> observing
          | _ -> holes <> None && is_split_exlam e1 in
        if forward_scrutinee then
          (* A literal lambda (or a marked [ematch e with ?] split) enters its
             body after the argument returns. Generate the function first to
             retain the normal variable order. *)
          let argument = ref (And []) in
          let fn = aux_in scope ~scrutinee:(ta, lazy !argument)
              gamma (Fun (ta, t)) e1 in
          let value = aux gamma ta e2 in
          argument := fst (fst value);
          fn, value
        else
          (* The head's precondition can depend on any curried argument. *)
          let call = match call with Some outer -> outer | None -> loc in
          let e1_in_spine = match e1 with App _ -> true | _ -> false in
          let fn = aux_in scope ?operator ~call ~in_app_spine:e1_in_spine
              gamma (Fun (ta, t)) e1 in
          fn, aux gamma ta e2 in
      let oe =
        if holes <> None && not in_app_spine then
          let finish_app oe direct per_arm crossed =
            let known_ids = known_target_ids direct per_arm crossed in
            let rec wrap_spine_args e =
              match e.oe_kind with
              | Oe_app (f, a) ->
                { e with oe_kind = Oe_app (wrap_spine_args f, wrap_arg_scope known_ids a) }
              | _ -> e in
            wrap_attach_parts direct per_arm crossed (wrap_spine_args oe) in
          match is_progseq, oe1.oe_kind with
          | true, Oe_app (head, a1) ->
            let direct, per_arm, crossed = split_arg_list [a1; oe2] in
            let guards = List.for_all (fun h -> h.hole_guard <> None) in
            if guards direct && List.for_all (fun (_, hs) -> guards hs) per_arm
               && guards crossed then
              (* A sequence requires nothing of its operands, so a guard in one
                 is not attached to it (#1157). Its frame still refuses a guard
                 whose result is used, or that an enclosing call holds.
                 Non-operator saturated unshadowed [e1; e2] with no syntactic
                 targets carries no precondition; lowering to [Oe_seq] avoids
                 treating [builtin_progseq] as an opaque callee while keeping
                 [Oe_arg_scope] frames ([Seq_discard_scope] on [a1],
                 [Seq_tail_scope] on [oe2]) that allow only eligible unattached
                 guard holes in unused-result position. *)
              mk_oe (Oe_seq ([head; wrap_arg_scope ~scope_kind:Seq_discard_scope [] a1],
                             Some (wrap_arg_scope ~scope_kind:Seq_tail_scope [] oe2)))
            else
              finish_app (mk_oe (Oe_app (oe1, oe2))) direct per_arm crossed
          | _ ->
            let oe = mk_oe (Oe_app (oe1, oe2)) in
            let direct, per_arm, crossed = split_arg_list (snd (peel_app [] oe)) in
            finish_app oe direct per_arm crossed
        else mk_oe (Oe_app (oe1, oe2)) in
      let notex =
        (* Let a split request on an existential scrutinee reach [hole_reports]
           so it can explain that the package must be opened with [let] first;
           completed matches keep the normal [NotEx] check. *)
        if holes <> None && is_split_lam e1 then And []
        else A [NotEx (ta, loc)] in
      (Ex (VarSet.singleton a,
           cn_and cn1 (cn_and cn2 notex)),
       App (e1, e2, loc)), oe
    | Lam ((), cls, loc) ->
      let a1 = fresh_typ_var () in
      let t1 = TVar a1 in
      let a2 = fresh_typ_var () in
      let t2 = TVar a2 in
      let scope = match scrutinee with
        | None -> scope
        | Some (actual, facts) -> lazy (Evaluated (And [A [Eqty (t1, actual, loc)]; Lazy.force facts])) :: scope in
      let scope =
        if holes <> None then
          lazy (Local_precond (Eqty (Fun (t1, t2), t, loc), None)) :: scope
        else scope in
      let all_neg = List.for_all (fun (_, _, e) -> single_assert_false e) cls in
      let (arms, shadowed_arms, _), checked = fold_map (fun (arms, shadowed_arms, shadowed) cl ->
          let checked, oa =
            aux_cl_in scope ~is_arm:true ~in_neg ~shadowed
              ~constrain_scrutinee:(not in_neg && all_neg)
              0 gamma t1 t2 cl in
          let arms, shadowed_arms =
            if shadowed then arms, oa :: shadowed_arms
            else oa :: arms, shadowed_arms in
          (arms, shadowed_arms, shadowed || catches_all cl), checked) ([], [], false) cls in
      let cns, cls = List.split checked in
      let eq = A [Eqty (Fun (t1, t2), t, loc)] in
      let cn = List.fold_left cn_and eq cns in
      let oe = mk_oe (Oe_lam (eq, List.rev arms, List.rev shadowed_arms)) in
      if annotate_lam_clauses cls
      then preserve := a1::a2:: !preserve;
      (Ex (vars_of_list [a1; a2], cn),
       Lam ((a1, a2), cls, loc)), oe
    | AssertFalse loc as e -> (A [CFalse loc], e), mk_oe Oe_abort
    | Hole (req, loc) as e ->
      (* Typed at the expected type, as [assert false] is without the
         [CFalse] (#432). *)
      let oe = match holes with
        | Some recorded when not !detached_mode ->
          let locals, outer = split_gamma gamma in
          let hole_cases, hole_split_outer = match req, cases with
            | (Cases _ | Field_split _), Some _ -> cases, split_outer
            | _ -> None, None in
          incr next_hole_id;
          let hole_id = !next_hole_id in
          let h = {
            hole_id; hole_loc = loc; hole_goal = t; hole_scope = scope;
            hole_requires = ref []; hole_arm_requires = ref []; hole_obs_unavailable = ref None;
            hole_let_bodies = ref []; hole_recursive_use = ref false; hole_unproved = ref false;
            hole_gamma = locals; hole_outer = outer;
            hole_cases; hole_split_outer; hole_guard = None; hole_in_body = in_body;
            hole_seq_eligible = ref false;
          } in
          recorded := h :: !recorded;
          mk_oe (Oe_hole h)
        | _ -> oe_empty in
      (A [], e), oe
    | RuntimeFailure (e, loc) ->
      let (cn, e), oe1 = aux gamma ty_string e in
      (cn, RuntimeFailure (e, loc)), mk_oe (Oe_seq ([oe1], Some (mk_oe Oe_abort)))
    | Letin (_, _, AssertFalse _, _, loc) ->
      (A [CFalse loc], AssertFalse loc), mk_oe Oe_abort
    | Letin (_, _, (RuntimeFailure _ as e1), _, _) ->
      aux gamma t e1
    | AssertLeq (e1, e2, e3, loc) ->
      uses_pos_assertions := true;
      let a1 = fresh_var Int_sort in
      asserted_indices := VarSet.add a1 !asserted_indices;
      let t1 = TVar a1 in
      let a2 = fresh_var Int_sort in
      let t2 = TVar a2 in
      let nt1 = TCons (integertype, [t1]) in
      let nt2 = TCons (integertype, [t2]) in
      let (cn1, e1), oe1 = aux gamma nt1 e1 in
      let (cn2, e2), oe2 = aux gamma nt2 e2 in
      let (cn3, e3), oe3 = aux gamma t e3 in
      let leq = A [Terms.A NumDefs.(Num_atom (
          Leq (Lin (1,1,a1), Lin (1,1,a2), loc)))] in
      let oe = mk_oe (Oe_seq ([oe1; oe2; mk_oe (Oe_cns [leq])], Some oe3)) in
      let cn = cn_and leq (cn_and cn1 (cn_and cn2 cn3)) in
      (Ex (vars_of_list [a1; a2], cn),
       AssertLeq (e1, e2, e3, loc)), oe
    | AssertEqty (e1, e2, e3, loc) ->
      uses_pos_assertions := true;
      let a1 = fresh_typ_var () in
      let t1 = TVar a1 in
      let a2 = fresh_typ_var () in
      let t2 = TVar a2 in
      let (cn1, e1), oe1 = aux gamma t1 e1 in
      let (cn2, e2), oe2 = aux gamma t2 e2 in
      let (cn3, e3), oe3 = aux gamma t e3 in
      (*[* Format.printf
        "constr_gen-AssertEqty:@ %a == %a@\n%!" pr_ty t1 pr_ty t2; *]*)
      let eq = A [Eqty (t1, t2, loc)] in
      let oe = mk_oe (Oe_seq ([oe1; oe2; mk_oe (Oe_cns [eq])], Some oe3)) in
      let cn = cn_and eq (cn_and cn1 (cn_and cn2 cn3)) in
      (Ex (vars_of_list [a1; a2], cn),
       AssertEqty (e1, e2, e3, loc)), oe
    | Letrec (docu, None, x, e1, e2, loc) ->
      let a = fresh_typ_var () in
      let b = fresh_typ_var () in
      let chi_id = incr fresh_chi_id; !fresh_chi_id in
      let tb = TVar b in
      let chi_b = PredVarU (chi_id, tb, expr_loc e1) in
      let chi_a = PredVarU (chi_id, TVar a, expr_loc e1) in
      Hashtbl.replace arities chi_id (lambda_depth e1);
      if !enclosing <> [] then nested := chi_id :: !nested;
      let monotype = [b], [chi_b], tb in
      let gamma = (x, monotype)::gamma in
      let def_scope =
        if holes <> None then
          lazy (Local_precond (chi_b, Some (Hashtbl.find_all local_uses chi_id))) :: scope
        else scope in
      let (cn1, e1), oe1 = inside monotype (fun () ->
          aux_in def_scope ~in_neg gamma tb e1) in
      if collecting then Hashtbl.add contracts chi_id (lazy (necessary_contract gamma tb cn1));
      if holes <> None then begin
        (* Read the list here, not when the contract is forced. *)
        let callees = !shape_contracts in
        shape_contracts := (chi_id, lazy (necessary_contract ~callees gamma tb cn1)) :: callees
      end;
      let (cn2, e2), oe2 = aux_in scope ?call gamma t e2 in
      let def_cn = 
        All (vars_of_list [b],
             Impl ([chi_b], cn1)) in
      (cn_and def_cn (cn_and (Ex (vars_of_list [a], A [chi_a])) cn2),
       Letrec (docu, Local_chi (chi_id, Inferred), x, e1, e2, loc)),
      mk_oe (Oe_letrec (x, oe1, oe2, Inferred_scheme))
    | Letrec (docu, Some { scheme = (vs, sig_cn, ty); flexible }, x, e1, e2, loc)
      when rigid_without_chi && not flexible ->
      (* A rigid local scheme is a contract (#349, #468): check the body
         under the written precondition with its own binders universal, and
         instantiate the written scheme directly at every use. *)
      let vs, renaming = freshening vs in
      let sig_cn = hvsubst_formula renaming sig_cn
      and tb = hvsubst_typ renaming ty in
      let e1 = rename_written_schemes renaming e1 in
      let vs_set = vars_of_list vs in
      Option.iter (fun rp -> rp := VarSet.union vs_set !rp) rigid_params;
      Option.iter (fun rp -> rp := (vs_set, sig_cn) :: !rp) rigid_preconds;
      let outer_vs =
        VarSet.diff (VarSet.union (fvs_typ tb) (fvs_formula sig_cn)) vs_set in
      preserve := VarSet.elements outer_vs @ !preserve;
      let contract = vs, sig_cn, tb in
      let gamma = (x, contract) :: gamma in
      let def_scope = if holes <> None
        then lazy (Rigid {vars = vs_set; flexible = false}) :: lazy (Evaluated (A sig_cn)) :: scope
        else scope in
      let (cn1, e1), oe1 = inside contract (fun () ->
          aux_in def_scope ~in_neg gamma tb e1) in
      let (cn2, e2), oe2 = aux_in scope ?call gamma t e2 in
      let def_cn =
        let body = impl sig_cn cn1 in
        if VarSet.is_empty vs_set then body else All (vs_set, body) in
      (* Scoped inhabitation: keep outer-connected atoms in the enclosing
         branch so dead arms discharge vacuously, while omitting closed/ground
         atoms that [check_rigid_inhabited] validates under open-world
         [SatEx] semantics during annotation. *)
      let sat_cn =
        if sig_cn = [] then And []
        else
          let sat_vs, sat_ren = freshening vs in
          let sat_phi = hvsubst_formula sat_ren sig_cn in
          let outer_guard_vs = VarSet.diff (fvs_formula sig_cn) vs_set in
          let outer_atoms =
            if VarSet.is_empty outer_guard_vs then []
            else connected_undirected outer_guard_vs sat_phi in
          let false_atoms =
            List.filter (function CFalse _ -> true | _ -> false) sat_phi in
          let sat_atoms = false_atoms @ outer_atoms in
          if sat_atoms = [] then And []
          else
            let ex_vs =
              VarSet.inter (vars_of_list sat_vs) (fvs_formula sat_atoms) in
            if VarSet.is_empty ex_vs then A sat_atoms
            else Ex (ex_vs, A sat_atoms) in
      let inhab_cn =
        if sig_cn = [] then And [] else RigidInhab (sig_cn, loc) in
      (cn_and def_cn (cn_and inhab_cn (cn_and sat_cn cn2)),
       Letrec (docu, Local_rigid (vs, sig_cn, tb), x, e1, e2, loc)),
      mk_oe (Oe_letrec (x, oe1, oe2, Complete_scheme))
    | Letrec (docu, Some { scheme = (vs, sig_cn, ty); flexible }, x, e1, e2, loc) ->
      (* As [constr_gen_letrec] does for a toplevel scheme: χ holds of an anchor
         that has the written shape, and the body assumes the written
         precondition. The scheme generalizes only its own variables; any
         other name is a variable of an enclosing written scheme. *)
      let vs, renaming = freshening vs in
      let sig_cn = hvsubst_formula renaming sig_cn
      and tb = hvsubst_typ renaming ty in
      let e1 = rename_written_schemes renaming e1 in
      let lc = expr_loc e1 in
      let anchor = TVar (fresh_typ_var ()) in
      let a = fresh_typ_var () in
      let chi_id = incr fresh_chi_id; !fresh_chi_id in
      Option.iter (fun lw ->
          lw := {
            lw_chi_id = chi_id;
            lw_loc = loc;
            lw_name = x;
            lw_binders = List.mapi (fun i v -> i, v) vs;
            lw_scope = scope;
          } :: !lw) local_written;
      let chi_b = PredVarU (chi_id, anchor, lc) in
      let chi_a = PredVarU (chi_id, TVar a, lc) in
      let signature_shape = [Eqty (anchor, tb, lc)] in
      let anchor_vars = fvs_typ anchor in
      Hashtbl.replace arities chi_id (lambda_depth e1);
      let within =
        VarSet.elements anchor_vars @ vs, chi_b :: signature_shape @ sig_cn, tb in
      let gamma = (x, within) :: gamma in
      (* A hole in the definition may assume its written precondition. Guard
         collection keeps its own observations. *)
      let def_scope = if holes <> None
        then lazy (Local_precond (chi_b, None))
             :: lazy (Rigid {vars = vars_of_list vs; flexible})
             :: lazy (Evaluated (A (signature_shape @ sig_cn))) :: scope
        else scope in
      let (cn1, e1), oe1 = inside within (fun () ->
          aux_in def_scope ~in_neg gamma anchor e1) in
      let contract = Lazy.from_val (Some (vs, sig_cn, tb)) in
      if collecting then Hashtbl.add contracts chi_id contract;
      if holes <> None then shape_contracts := (chi_id, contract) :: !shape_contracts;
      let (cn2, e2), oe2 = aux_in scope ?call gamma t e2 in
      let precondition = List.filter (function
          | Eqty (t, _, _) -> not (typ_is_type t)
          | _ -> true) sig_cn in
      let def_cn =
        All (anchor_vars,
             Ex (vars_of_list vs,
                 Impl ([chi_b], cn_and (A (signature_shape @ sig_cn))
                         (impl precondition cn1)))) in
      (cn_and def_cn (cn_and (Ex (vars_of_list [a], A [chi_a])) cn2),
       Letrec (docu, Local_chi (chi_id, Written), x, e1, e2, loc)),
      mk_oe (Oe_letrec (x, oe1, oe2, if flexible then Partial_scheme else Complete_scheme))
    | Letin (docu, p, rhs, body, loc)
      when names_parts p
        && ((match p with PVar _ -> !all_ex_types <> [] && known_arrows gamma rhs > 0 | _ -> false)
            || match !Proposer.function_binding with
            | NumDefs.Ordinary -> false
            | (NumDefs.Recover | NumDefs.Observe _) when not (holds_function (value_shape [] gamma rhs)) -> false
            | NumDefs.Recover -> true
            | NumDefs.Observe seen -> seen := NumDefs.Possible; false) ->
      (* The pattern only names this ordinary value and its components, so each
         variable has one monotype. Keep the binding in scope for every use of the
         alias. The general rule below guards the body with [tb0 = ta0], which
         separates a call from what the function requires. The search can then ask
         for the requirement outside the branch that holds the call (#1386). *)
      let types = ref [] in
      let rec type_parts p shape = match p, shape with
        | PCons (_, ps, _), _ ->
          let shapes = match shape with
            | Parts shapes when List.compare_lengths ps shapes = 0 -> shapes
            | _ -> List.map (fun _ -> Arrows 0) ps in
          let tys, envs = List.split (List.map2 type_parts ps shapes) in
          TCons (tuple, tys), List.concat envs
        | _ ->
          let a = fresh_typ_var () in
          types := a :: !types;
          (match shape with Arrows n -> Hashtbl.add alias_arities a n | Parts _ -> ());
          TVar a, (match p with PVar (x, _) -> [x, ([], [], TVar a)] | _ -> []) in
      let ta, env = type_parts p (value_shape [] gamma rhs) in
      let since = recorded_holes () in
      let moved_before = !moved_functions in
      let (value_cn, rhs), oe_rhs = aux gamma ta rhs in
      (* Each move copies the value, so a move inside a value that moves again
         would double the constraint at every level. *)
      let movable = !moved_functions = moved_before in
      let note_body = note_let_body ~since in
      (match ta with TVar a -> record_alias gamma a p rhs | _ -> ());
      let body_scope = if observing then lazy (Evaluated value_cn) :: scope else scope in
      let (body_cn, body), oe_body = aux_in body_scope ?call (env @ gamma) t body in
      note_body body_cn;
      elim_extype := (p, None) :: !elim_extype;
      let vs = vars_of_list !types in
      let cn = match !Proposer.function_binding with
        | NumDefs.Recover when movable -> bind_in_branch vs value_cn body_cn
        | NumDefs.Ordinary | NumDefs.Recover -> None
        | NumDefs.Observe seen ->
          if bind_in_branch vs value_cn body_cn <> None then seen := NumDefs.Possible;
          None in
      if cn <> None then incr moved_functions;
      (Option.value cn ~default:(Ex (vs, cn_and value_cn body_cn)),
       Letin (docu, p, rhs, body, loc)),
      let whole = whole_pat_vars p in
      let other = List.filter (fun x -> not (List.mem x whole)) (List.map fst env) in
      mk_oe (Oe_let (whole, other, oe_rhs, oe_body, false, inspects_value p rhs))
    | Letin (docu, p, e1, e2, loc) (* as e *) ->
      let count = incr letin_count; !letin_count in
      (*[* Format.printf "constr_gen-Letin: [%d] starting...@\n%!" count; *]*)
      let a0 = fresh_typ_var () in
      let ta0 = TVar a0 in
      let since = recorded_holes () in
      let extra_vars, other, ((cn1,e1), oe1) = match paired with
        | None -> [],None,aux gamma ta0 e1
        | Some _ ->
          (match paired_call gamma 0 e1 with
           | None -> [],None,aux gamma ta0 e1
           | Some (vs,phi,arrow,other) ->
             vs,Some other,aux_in scope ~operator:(phi,arrow) gamma ta0 e1) in
      (*[* Format.printf
        "constr_gen-Letin: [%d] generated ta0=%a@ cn1=%a@\ne1=%a@\n%!"
        count pr_ty ta0 pr_cnstrnt cn1 pr_iexpr e1; *]*)
      let note_body = note_let_body ~since in
      let b0 = fresh_typ_var () in
      let tb0 = TVar b0 in
      record_alias gamma b0 p e1;
      let open_package tag package lc =
        let vs,phi,env = envfrag_gen_pat count (PCons (tag,[PVar ("x",lc)],lc)) package in
        match env with [_,value] -> vs,phi,value | _ -> assert false in
      (* A single target can also guide abduction from the initial opening.
         In a family, later admissions can require an earlier postcondition.
         The exported predicate must certify the whole family before use. *)
      let packages = ref [] in
      let plain = Eqty (tb0, ta0, loc) in
      let body_scope = if observing then
          lazy (Entered_let (cn1, ta0, plain, !packages)) :: scope else scope in
      (* A refutable constructor pattern in [let] is a one-arm match, so it
         gets the same unreachability check unless [e1] unconditionally
         evaluates to [assert false]. Irrefutable bindings skip [ArmCheck]. *)
      let is_arm = refutable_pat ?family_counts p && not (evals_to_assert_false e1) in
      let (cn2, (p, _, e2)), oa =
        aux_cl_in body_scope ~is_arm ?call count gamma tb0 t (p, [], e2) in
      note_body cn2;
      (*[* Format.printf
        "constr_gen-Letin: [%d] generated tb0=%a@ cn2=%a@\np2=%a@ e2=%a@\n%!"
        count pr_ty tb0 pr_cnstrnt cn2 pr_pat p pr_iexpr e2; *]*)
      (* Aiming at: Or of var_name *
          (VarSet.t * cnstrnt * formula * (unit -> unit)) list * cnstrnt *)
      let disjs = List.map
          (fun (i, loc) ->
             let k = Extype i in
             let bs,d_prem,value = open_package k ta0 loc in
             (* A paired opening uses a fresh instance. Its parameters
                need a certificate that applies to the call and the
                continuation together. *)
             let trigger () =
               elim_extype := (p, Some i) :: !elim_extype;
               match other, paired_openings with
               | None, _ ->
                 Option.iter (fun openings ->
                     openings := (p, (i, ta0, value)) :: !openings) package_openings
               | Some (Outside_bands (tag,_,_)), Some sites when tag = k ->
                 sites := (p,i) :: !sites
               | _ -> () in
             let pcn = constr_gen_pat (PCons (k, [p], loc)) ta0 in
             (* The program opens the package here and declares it elsewhere. *)
             let opened value = Eqty (tb0,value,{loc with stated_by = Some (expr_loc e1); gives = Both}) in
             let entered = opened value :: d_prem in
             let bs,entered = match other with
               | Some (Outside_bands (tag,bands,(package,fresh,premises))) when tag=k ->
                 (* Every fact about the result must come from the one
                    typing whose key excludes the bands. The admission
                    proves such a key exists; this opening holds for every
                    admitted instance, so it holds at that key, and the
                    call's own instance stays unconstrained by it. *)
                 let witnesses,post,value = open_package k package loc in
                 (match value with
                  | TCons (n,[r]) when n=integertype ->
                    let vars,phi = outside_bands loc (NumLogic.num_of r) bands in
                    VarSet.union bs (VarSet.union fresh (VarSet.union witnesses vars)),
                    opened value :: premises @ post @ phi
                  | _ -> bs,entered)
               | _ -> bs,entered in
             if observing then packages := (k, entered) :: !packages;
             bs, pcn, entered, trigger)
          !all_ex_types in
      let altcn = A [NotEx (ta0, loc)] in
      let alttr () = elim_extype := (p, None) :: !elim_extype in
      let disjs =
        (VarSet.empty, altcn, [plain], alttr)::disjs in
      (*[* Format.printf
        "constr_gen-Letin: [%d] t=%a@\ndisjs=@ %a@\n%!%!"
        count pr_ty t (pr_sep_list " ∨" (pr_disj_cnstrnt b0)) disjs;
      *]*)
      (Ex (vars_of_list (a0::extra_vars), cn_and cn1 (Or (b0, disjs, cn2))),
       Letin (docu, p, e1, e2, loc)),
      mk_oe (Oe_let (oa.oa_whole, oa.oa_other, oe1, oa.oa_body, oa.oa_has_prem, inspects_value p e1))
    | ExLam (ety_id, cls, loc) ->
      let a0 = fresh_typ_var () in
      let t0 = TVar a0 in
      let chi_id =
        try Hashtbl.find ex_type_chi ety_id
        with Not_found -> assert false in
      let (cn, e), oe_lam = aux_in scope ~in_neg ?scrutinee gamma t (Lam ((), cls, loc)) in
      let a1 = fresh_typ_var () in
      let t1 = TVar a1 in
      let cn_ex =
        Ex (vars_of_list [a1],
            (A [RetType (t, t0, loc);
                Eqty (t0, TCons (Extype ety_id, [t1]), loc);
                PredVarU (chi_id, t1, loc)])) in
      let oe = mk_oe (Oe_seq ([mk_oe (Oe_cns [cn_ex])], Some oe_lam)) in
      (Ex (vars_of_list [a0], cn_and cn_ex cn),
       e), oe

  and aux_cl_in scope ?(is_arm=false) ?(in_neg=false) ?(shadowed=false) ?(constrain_scrutinee=false) ?call count gamma t1 t2 ((p, guards, e) as arm) =
    let is_neg = single_assert_false e in
    let t3 = if is_neg then TVar (fresh_typ_var ()) else t1 in
    let guarded_neg = is_neg && guards <> [] in
    let scrutinee = if guarded_neg then t1 else t3 in
    let returns_function = match e with Lam _ -> not shadowed | _ -> false in
    let pcns =
      constr_gen_pat p (if returns_function || constrain_scrutinee then t1 else scrutinee) in
    let bs, prem, env = envfrag_gen_pat ?pattern_copies count p scrutinee in
    let pcns,bs,prem = match (try Some (List.assq p value_patterns) with Not_found -> None) with
      | None -> pcns,bs,prem
      | Some (name,sorts,bounds) ->
        (* Enforce the datatype head in the ordinary pattern constraint.
           Its indices in the implication are universally quantified exactly
           as for a constructor pattern. The source binds the original value. *)
        let instance () =
          let vs = List.map fresh_var sorts in
          let args = List.map (fun v -> TVar v) vs in
          vars_of_list vs, args, Eqty (TCons (name,args),scrutinee,pat_loc p) in
        let shape,_,required = instance () and vars,args,matched = instance () in
        let facts = NumLogic.formula_of_sort (List.map (index_bound args (pat_loc p)) bounds) in
        cn_and pcns (Ex (shape,A [required])), VarSet.union bs vars, matched :: facts @ prem in
    (*[* Format.printf "constr_gen-aux_cl: [%d] t1=%a@ t2=%a@ t3=%a@ bs=%a@ prem=%a@\n%!"
      count pr_ty t1 pr_ty t2 pr_ty t3 pr_vars bs pr_formula prem; *]*)
    let gamma' = List.map typ_to_sch env @ gamma in
    let pattern_scope = if observing then lazy (Evaluated (A prem)) :: scope else scope in
    match guard_hole_of_guards guards with
    | Some (Guard_when, q_loc) ->
      let oa_vars = List.map fst env in
      let oa_whole = whole_pat_vars p in
      let oa_other = List.filter (fun x -> not (List.mem x oa_whole)) oa_vars in
      let body_oe = match holes with
        | Some recorded when not !detached_mode ->
          let locals, outer = split_gamma gamma' in
          let gh_then_cn, gh_then_chis = gen_detached pattern_scope gamma' t2 e in
          let gh = {
            gh_kind = Guard_when;
            gh_then_cn;
            gh_then_chis;
            gh_then_holes = (expr_holes e <> []);
            gh_else = None;
            gh_ex_link = None;
            gh_else_open = None;
            gh_contracts = !shape_contracts;
            gh_uses = branch_uses locals [e];
            gh_asserted = asserted_indices;
            gh_instances = scheme_instances;
            gh_calls = recursive_calls;
            gh_passing = passing_results ();
          } in
          incr next_hole_id;
          let hole_id = !next_hole_id in
          let h = {
            hole_id; hole_loc = q_loc; hole_goal = t2; hole_scope = pattern_scope;
            hole_requires = ref []; hole_arm_requires = ref []; hole_obs_unavailable = ref None;
            hole_let_bodies = ref []; hole_recursive_use = ref false; hole_unproved = ref false;
            hole_gamma = locals; hole_outer = outer;
            hole_cases = None; hole_split_outer = None; hole_guard = Some gh; hole_in_body = in_body;
            hole_seq_eligible = ref true;
          } in
          recorded := h :: !recorded;
          mk_oe (Oe_hole h)
        | _ -> oe_empty in
      let oa = {
        oa_whole;
        oa_other;
        oa_vars;
        oa_ignores_argument = false;
        oa_guarded = true;
        oa_first_guard = None;
        oa_later_guards = [];
        oa_body = body_oe;
        oa_dead = None;
        oa_has_prem = prem <> [] || not (VarSet.is_empty bs);
        oa_binders = bs;
        oa_pattern = prem;
        oa_premise = None;
      } in
      (pcns, (p, [Hole (Guard Guard_when, q_loc), Num (0, dummy_loc)], Num (0, dummy_loc))), oa
    | Some ((Guard_if | Guard_eif), q_loc) ->
      let oa_vars = List.map fst env in
      let oa_whole = whole_pat_vars p in
      let oa_other = List.filter (fun x -> not (List.mem x oa_whole)) oa_vars in
      let oa = {
        oa_whole; oa_other; oa_vars; oa_ignores_argument = false;
        oa_guarded = true;
        oa_first_guard = None; oa_later_guards = [];
        oa_body = oe_empty; oa_dead = None;
        oa_has_prem = prem <> [] || not (VarSet.is_empty bs);
        oa_binders = bs;
        oa_pattern = prem;
        oa_premise = None;
      } in
      (pcns, (p, [Hole (Guard Guard_when, q_loc), Num (0, dummy_loc)], Num (0, dummy_loc))), oa
    | None ->
    let returned = ref (And [], []) in
    let body_scope = if not observing || guards = [] then pattern_scope else
        lazy (let evaluation, tests = !returned in Evaluated (And [evaluation; A tests])) :: pattern_scope in
    (* An arm of real code is never erased: it must type-check (#6, #12).
       A path ending in [assert false] keeps its negative obligation, and
       a guarded one can use comparison goals to discharge it. *)
    let asserted_guard = match e with
      | AssertFalse _ -> guards <> []
      | _ -> false in
    let cases, split_outer = match p, guards, e with
      | One _, [], Hole (Cases whole, _) -> Some (t1, Holes.Whole whole), None
      | _, _, Hole (Field_split (binder, var_loc, arm, when_loc), _) ->
        (match List.assoc_opt binder env with
         | Some field_ty ->
           Some (field_ty, Holes.Field { binder; var_loc; arm; pat = p; guards; when_loc }),
           Some (scrutinee, scope)
         | None -> None, None)
      | _ -> None, None in
    (* A guard hole detaches its branches from the observation graph.
       Check the source body while it still includes their variable uses. *)
    let oa_ignores_argument =
      holes <> None && is_arm && guards = [] &&
      not (List.exists (fun (x, _) -> expr_uses_var x e) env) in
    let (concl, e), body_oe =
      aux_in body_scope ~in_neg:(in_neg || is_neg) ?cases ?split_outer ?call gamma' t2 e in
    let neg_prem =
      if is_neg && not guarded_neg
      then [Eqty (t1, t3, dummy_loc)]
      else [] in
    let (g_as, g_concl, g_cond, first_guard_oe, later_guard_oes), checked_guards = fold_map
        (fun (g_as, g_concl, g_cond, first_guard_oe, later_guard_oes) (e1,e2) ->
           let a1 = fresh_var Int_sort and a2 = fresh_var Int_sort in
           (* A hole in an operand is evaluated after the comparisons before
              it passed. Guard collection keeps its own observations. *)
           let operand_scope =
             if holes = None || g_cond = [] then pattern_scope
             else lazy (Evaluated (And [g_concl; A g_cond])) :: pattern_scope in
           let (cn1,e1), oe1 = aux_in operand_scope gamma' (TCons (integertype, [TVar a1])) e1
           and (cn2,e2), oe2 = aux_in operand_scope gamma' (TCons (integertype, [TVar a2])) e2 in
           let first_guard_oe, later_guard_oes =
             if g_cond = [] then Some (mk_oe (Oe_seq ([oe1; oe2], None))), later_guard_oes
             else first_guard_oe, oe2 :: oe1 :: later_guard_oes in
           (add_vars [a1; a2] g_as,
            cn_and (cn_and cn1 cn2) g_concl,
            Terms.A (Num_atom (NumDefs.Leq
                                 (NumDefs.Lin (1,1,a1),
                                  NumDefs.Lin (1,1,a2),
                                  dummy_loc))) :: g_cond,
            first_guard_oe,
            later_guard_oes),
           (e1,e2))
        (VarSet.empty, And [], [], None, []) guards in
    returned := g_concl, g_cond;
    (match assertion_goals with
     | Collect_assertion_goals (pending, bounds) when asserted_guard ->
       let check () =
         let observations = Evaluated g_concl :: List.map Lazy.force pattern_scope in
         let context = lazy (guard_context contracts observations) in
         if List.exists (function Entered_let (_, _, _, _ :: _) -> true | _ -> false) observations
         then (match bounds with
           | Observe_comparisons seen | Prove_complements (seen,_) ->
             (* Leave source assertions in the ordinary searches. A later
                replay may use a check-only negative at their original site. *)
             seen := true; No_assertion_goal
           | Probe_boundaries _ ->
             Check_with_postconditions (remaining_comparison bounds (Lazy.force context) g_cond))
         else No_assertion_goal in
       pending := (arm, check) :: !pending
     | _ -> ());
    let arm_concl =
      if is_arm && not (ends_in_assert_false e) && (prem <> [] || guards <> [])
      then cn_and (ArmCheck (clause_loc arm)) concl
      else concl in
    let checked = impl (neg_prem @ g_cond) arm_concl in
    let checked = match assertion_goals with
      | Check_assertion_goals (_, bounds) when List.mem_assq arm bounds ->
        (* Make the failed comparison a conclusion at this opening. All uses
           share its call instance. The original negative remains checked. *)
        (match integer_complement (List.nth g_cond (List.assq arm bounds)) with
         | Some neg -> cn_and (A [Terms.A (Num_atom neg)]) checked
         | None -> checked)
      | _ -> checked in
    let cn = impl prem (cn_and g_concl checked) in
    let cn = if VarSet.is_empty g_as then cn else Ex (g_as, cn) in
    let cn = if VarSet.is_empty bs then cn else All (bs, cn) in
    (*[* Format.printf "constr_gen-aux_cl: [%d]@\ncn=%a@\n%!"
      count pr_cnstrnt cn; *]*)
    let exvs = 
      if is_neg then fvs_typ t3 else VarSet.empty in
    let cn = cn_and pcns cn in
    let oa_vars = List.map fst env in
    let oa_whole = whole_pat_vars p in
    let oa_other = List.filter (fun x -> not (List.mem x oa_whole)) oa_vars in
    let refutable = refutable_pat ?family_counts p in
    let oa = {
      oa_whole;
      oa_other;
      oa_vars;
      oa_ignores_argument;
      oa_guarded = guards <> [];
      oa_first_guard = first_guard_oe;
      oa_later_guards = List.rev later_guard_oes;
      oa_body = body_oe;
      oa_dead = single_assert_false_loc e;
      oa_has_prem = refutable;
      oa_binders = bs;
      oa_pattern = prem;
      oa_premise = Some (And [g_concl; A g_cond]);
    } in
    ((if VarSet.is_empty exvs then cn else Ex (exvs, cn)),
     (p, checked_guards, e)), oa in

  (* A hole's report starts from the definition's written premises. *)
  let scope0 = match holes, written with
    | Some _, _ :: _ -> [lazy (Evaluated (A written))]
    | _ -> [] in
  let cn, root_oe = aux_in scope0 gamma t e in
  (match holes with
   | None -> ()
   | Some recorded ->
     let on_hole_obs replay =
       Option.iter (fun f ->
           f { replay with
               HoleObs.obs_target_visits = !target_visits;
               obs_target_path_checks = !target_path_checks;
               obs_target_entries = !target_entries }) on_hole_obs in
     match slice_holes ~since:before_all recorded with
     | [] ->
       (* A body can be free of holes while one of its tests has some. *)
       on_hole_obs HoleObs.empty_obs_stats
     | new_holes -> run_obs_graph ~on_hole_obs ~globals:gamma0 ~unknown_params new_holes root_oe);
  (* Keep every variable a hole's report will name (#432). *)
  Option.iter (List.iter (fun h ->
      let observed = List.concat_map (fun o ->
          match Lazy.force o with
          | Evaluated cn -> shallow_atoms [] cn
          | Entered_let (cn, rhs, plain, packages) ->
            Eqty (rhs, rhs, dummy_loc) :: plain
            :: shallow_atoms (List.concat_map snd packages) cn
          | Rigid {vars = vs; _} ->
            VarSet.fold (fun v acc -> Eqty (TVar v, TVar v, dummy_loc) :: acc) vs []
          (* A plain hole's report names only its goal and its environment,
             kept below, although it reads the lambda links too (#929).
             Keeping their variables would change how inference solves the
             definition, and with it the order of the conditions in the
             scheme that the report prints. *)
          | Local_precond (atom, _) ->
            if h.hole_cases <> None || h.hole_guard <> None then [atom] else [])
          h.hole_scope in
      let vs = List.fold_left (fun vs (_, (_, _, ty)) -> VarSet.union vs (fvs_typ ty))
          (VarSet.union (fvs_typ h.hole_goal)
             (fvs_formula
                (List.fold_left (fun acc r ->
                     Option.value ~default:[] r.ar_premise @ r.ar_atoms @ acc)
                    (observed @ !(h.hole_requires)) !(h.hole_arm_requires)))) h.hole_gamma in
      preserve := VarSet.elements vs @ !preserve)) (Option.map (!) holes);
  cn, elim_extype, !preserve

let live_packages packages = List.filter (fun (i, _) -> List.mem_assoc i !all_ex_types) packages

let gen_expr ?package_openings ?pattern_copies ?holes ?on_hole_obs ?local_written ?family_counts ?shadowed_scalars ?rigid_without_chi ?rigid_params ?rigid_preconds ?written ~assertion_goals gamma e t =
  constr_gen_expr_with_arities ?package_openings ?pattern_copies ?holes ?on_hole_obs ?local_written ?family_counts ?shadowed_scalars ?rigid_without_chi ?rigid_params ?rigid_preconds ?written ~assertion_goals (Hashtbl.create 2) gamma e t

let constr_gen_expr gamma e t = gen_expr ~assertion_goals:No_assertion_goals gamma e t

let constr_gen_tests ?package_openings ?pattern_copies ?holes ?on_hole_obs ?local_written ?family_counts ?shadowed_scalars ?rigid_without_chi ?rigid_params ?rigid_preconds ~assertion_goals ~arities gamma tests =
  let elim_cells = ref [] in
  let cns, tests, preserve = split3
      (List.map
         (fun e ->
            let (cn, e), elim_ex, preserve = constr_gen_expr_with_arities ?package_openings ?pattern_copies ?holes ?on_hole_obs ?local_written ?family_counts ?shadowed_scalars ?rigid_without_chi ?rigid_params ?rigid_preconds ~in_body:false ~assertion_goals arities gamma e
                (TCons (booltype, [])) in
            elim_cells := elim_ex :: !elim_cells;
            cn, e, preserve)
         tests) in
  List.fold_left cn_and (And []) cns,
  tests, !elim_cells, List.concat preserve

(* A failed guard can suggest a forbidden interval for an opened result.
   The source operands only guide search. Every exclusion is checked again
   with the original operands and the complete package. *)
let guard_band = function
  | PVar (r,_), guards, _ ->
    let endpoint = function
      | Num (n,_) -> Literal n | Var (x,lc) when x<>r -> Bound_value (x,lc)
      | _ -> raise Not_found in
    let bound = function
      | Var (x,_),u when x=r -> At_most (endpoint u)
      | l,Var (x,_) when x=r -> At_least (endpoint l)
      | _ -> raise Not_found in
    (try match List.map bound guards with
       | [b] -> Some b
       | [At_least l;At_most u] | [At_most u;At_least l] ->
         (match l,u with Literal a,Literal b when a>b -> None | _ -> Some (Between (l,u)))
       | _ -> None
     with Not_found -> None)
  | _ -> None

(* Resolve a guard operand at its lexical occurrence. A numeric argument
   and a local alias of it carry the same observation. An unrelated binder
   hides the outer value, even when the source uses the same spelling. *)
let observed_bands arrow body bands =
  let bindings = Hashtbl.create 8 in
  let rec bind env p ty = match p with
    | PVar (x,_) ->
      let env = List.remove_assoc x env in
      (match ty with None -> env | Some t -> (x,t)::env)
    | PAnd (a,b,_) -> bind (bind env a ty) b ty
    | PCons (tag,ps,_) ->
      (match ty with
       | Some (TCons (n,ts)) when n=tuple && tag=tuple && List.length ps=List.length ts ->
         List.fold_left2 (fun env p t -> bind env p (Some t)) env ps ts
       | _ -> List.fold_left (fun env p -> bind env p None) env ps)
    | One _ | Zero _ -> env in
  let rec visit env args expr =
    let child = visit env [] in
    match expr with
    | Var (x,lc) -> (match guard_operand env expr with
        | Some (TCons (n,[t])) when n=integertype -> Hashtbl.replace bindings (x,lc) (NumLogic.num_of t)
        | _ -> ())
    | Lam (_,arms,_) | ExLam (_,arms,_) ->
      let input,tail = match args with a::rest -> a,rest | [] -> None,[] in
      List.iter (fun (p,guards,rhs) ->
          let env = bind env p input in
          List.iter (fun (a,b) -> visit env [] a; visit env [] b) guards;
          visit env tail rhs) arms
    | Letin (_,p,a,b,_) -> child a; visit (bind env p (guard_operand env a)) args b
    | Letrec (_,_,x,a,b,_) -> let env = List.remove_assoc x env in visit env [] a; visit env args b
    | App ((Lam _ as fn),a,_) -> visit env (guard_operand env a :: args) fn; child a
    | App (a,b,_) | NumAdd (a,b,_) -> child a; child b
    | NumCoef (_,a,_) | RuntimeFailure (a,_) -> child a
    | Cons (_,xs,_) -> List.iter child xs
    | AssertLeq (a,b,c,_) | AssertEqty (a,b,c,_) -> child a; child b; visit env args c
    | Num _ | String _ | AssertFalse _ | Hole _ -> () in
  if List.exists (function Between (Literal _,Literal _) | At_least (Literal _) | At_most (Literal _) -> false | _ -> true) bands then
    visit [] (List.map (fun t -> Some t) (arg_types arrow)) body;
  let resolve = function Literal n -> NumDefs.Cst (n,1)
    | Bound_value (x,lc) -> Hashtbl.find bindings (x,lc) in
  map_some (fun band -> try Some (map_band resolve band) with Not_found -> None) bands

let interval_call_key arrow body bands =
  match List.rev (collect_argtys arrow) with
  | TCons ((Extype _ as tag), actuals) :: _ when bands <> [] ->
    let scheme = Hashtbl.find sigma tag in
    let singles = function _::_::_ as bs -> List.map (fun b -> [b]) bs | _ -> [] in
    let on_guard () = match scheme with
      | _,_,[TCons (n,[_])],_,_ when n=integertype &&
          List.for_all typ_is_numeric actuals ->
        (match unique_sorted (observed_bands arrow body bands) with
         | [] -> [] | bs -> List.map (fun bands -> Exclude_bands bands) (bs :: singles bs))
      | _ -> [] in
    [Strategy.exclude_bands, on_guard]
  | _ -> []

let hidden_extremum_msg =
  "A min/max requirement constrains an index beyond its precondition or branch premise"

let is_unreachable_arm = function
  | Contradiction (_, msg, _, _) -> msg = unreachable_arm_msg
  | _ -> false

(* A dead-arm rejection discovered by a recovery retry outranks a stale
   non-dead-arm failure from the earlier attempt. *)
let prefer_unreachable ~fail retry =
  if is_unreachable_arm retry.Proposer.exn && not (is_unreachable_arm fail.Proposer.exn)
  then retry else fail

(* [NumLogic.expand_atom] prints the greatest variable last. *)
let row_order v1 v2 = compare v2 v1

(* The row of a bound on integers whose constant is a fraction once its
   coefficients are coprime: [-k + 1/2] for [1/2 ≤ k] and for [1 ≤ 2 k]. [None]
   where a variable has the sort [num], and for an equation or an extremum. *)
let fractional_int_row = function
  | Terms.A (Num_atom (NumDefs.Leq _ as a)) ->
    (match NumLogic.flatten ~cmp_v:row_order a with
     | NumLogic.Leq_w row when NumLogic.integer_row row ->
       let _, cst, _ as row = NumLogic.norm_by_gcd (NumLogic.norm_by_lcd row) in
       if Num.is_integer_num cst then None else Some row
     | _ -> None
     | exception NumDefs.Projection_limit _ -> None)
  | _ -> None

let round_int_row row =
  try Some (Terms.A (Num_atom
                       (NumLogic.expand_atom false (NumLogic.round_integer_row ~strict:false row))))
  with NumDefs.Coefficient_overflow _ -> None

(* Tighten inequalities over purely [Int_sort] variables in a written
   premise (e.g. [n ≤ 21/4] implies [n ≤ 5] over integers) so rational-only
   feasibility checks such as [check_hidden_extrema] see the integer bound (#93). *)
let tighten_int_premise phi =
  let extra = List.filter_map (fun a -> Option.bind (fractional_int_row a) round_int_row) phi in
  if extra = [] then phi else phi @ extra

(* Solving the equations of a published type can leave a fractional bound on an
   integer index: [1 ≤ n] is [1/2 ≤ k] for [n = 2 k]. Round it (#1292).
   Whoever reads the type solves it again, and whole bounds can be harder to
   solve. They can contradict each other, or fix an index of [types] whose value
   overflows a coefficient, as [3 ≤ k ∧ k ≤ 3] does under [2000000000000000000 k].
   All fractions stay then. *)
let round_published_bounds types phi =
  let bounds = List.map (fun a -> a, Option.bind (fractional_int_row a) round_int_row) phi in
  let unchanged = List.filter_map (fun (a, whole) -> if whole = None then Some a else None) bounds in
  if List.compare_lengths unchanged phi = 0 then phi else
    let rounded = List.rev (List.fold_left (fun acc -> function
        | a, None -> a :: acc
        | _, Some whole when List.exists (eq_atom whole) (unchanged @ acc) -> acc
        | _, Some whole -> whole :: acc) [] bounds) in
    let numeric = List.filter_map (function
        | Terms.A (Num_atom a) -> Some a | _ -> None) rounded in
    try
      (* Unlike [separate_subst], this tries the arms of [min] and [max]. *)
      ignore (NumLogic.satisfiable_exn ~max_rows:!GuardBudget.search_max_rows numeric);
      let solution, _ =
        separate_subst ~bvs:(fvs_formula rounded) ~apply:true empty_q rounded in
      List.iter (fun t -> ignore (subst_typ solution t)) types;
      rounded
    with Contradiction _ | NumDefs.Coefficient_overflow _ | NumDefs.Projection_limit _ -> phi

let round_package i =
  let vs, phi, tys, cn, pvs = Hashtbl.find sigma (Extype i) in
  Hashtbl.replace sigma (Extype i) (vs, round_published_bounds tys phi, tys, cn, pvs)

let constr_gen_letrec ?paired_openings ?package_openings ?pattern_copies ?holes ?on_hole_obs ?local_written ?family_counts ?shadowed_scalars ?(rigid_without_chi=false) ?(rigid_top=false) ?(w_vs=[]) ?rigid_params ?rigid_preconds ?call_signature ?(assume_precondition=true) ?(value_patterns=[]) ?(call_constraints=No_call_policy) ~assertion_goals ?(nonrecursive_branch=false) gamma x e sig_cn tb tests =
  if rigid_top then begin
    let written_vs = add_vars w_vs (VarSet.union (fvs_typ tb) (fvs_formula sig_cn)) in
    Option.iter (fun rp -> rp := VarSet.union written_vs !rp) rigid_params;
    let call_signature = Option.value call_signature ~default:sig_cn in
    let def_typ =
      let vs = VarSet.union (fvs_typ tb) (fvs_formula call_signature) in
      VarSet.elements (VarSet.union written_vs vs), call_signature, tb in
    let gamma =
      if nonrecursive_branch then gamma else (x, def_typ) :: gamma in
    let arities = Hashtbl.create 2 in
    let paired = match call_constraints with
      | No_call_policy -> None
      | Exclude_bands bands ->
        let tag = match return_type tb with TCons (tag,_) -> tag | _ -> assert false in
        let vs,_,_ = def_typ and lc = expr_loc e in
        let other sb =
          let fresh,copy = freshening vs in
          let arrow = hvsubst_typ sb tb and opened = hvsubst_typ copy tb in
          let same = List.map2 (fun a b -> Eqty (a,b,lc)) (arg_types opened) (arg_types arrow) in
          let admitted = List.filter (function Terms.A (Num_atom _) -> true | _ -> false)
              (hvsubst_formula copy call_signature) in
          Outside_bands (tag,List.map (map_band (NumDefs.hvsubst_term sb)) bands,
                         (return_type opened,vars_of_list fresh,same @ admitted)) in
        Some (def_typ,def_typ,other) in
    let (expr_cn, e), elim_cell, preserve =
      constr_gen_expr_with_arities ?paired ?paired_openings ?package_openings ?pattern_copies ?holes ?on_hole_obs ?local_written ?family_counts ?shadowed_scalars
        ~rigid_without_chi ?rigid_params ?rigid_preconds
        ~written:(if assume_precondition then sig_cn else [])
        ?defines:(if nonrecursive_branch then None else Some def_typ)
        ~value_patterns ~assertion_goals arities gamma e tb in
    let def_cn =
      let body = impl (tighten_int_premise sig_cn) expr_cn in
      if VarSet.is_empty written_vs then body else All (written_vs, body) in
    let test_cn, tests, elim_cells, more_preserve =
      constr_gen_tests ?package_openings ?pattern_copies ?holes ?on_hole_obs ?local_written ?family_counts ?shadowed_scalars
        ~rigid_without_chi ?rigid_params ?rigid_preconds ~assertion_goals ~arities gamma tests in
    0, def_typ, cn_and def_cn test_cn, e, tests, elim_cell :: elim_cells,
    more_preserve @ preserve
  end else begin
  (* χ is a predicate on one type variable. A written scheme constrains
     the instances χ can admit, and each recursive use instantiates both. *)
  let anchor = match tb, sig_cn with
    | TVar _, [] -> tb
    | _ -> TVar (fresh_typ_var ()) in
  let signature_shape =
    if anchor = tb then [] else [Eqty (anchor, tb, expr_loc e)] in
  let a = fresh_typ_var () in
  let chi_id = incr fresh_chi_id; !fresh_chi_id in
  let chi_b = PredVarU (chi_id, anchor, expr_loc e) in
  let chi_a = PredVarU (chi_id, TVar a, expr_loc e) in
  let bvs = VarSet.union (fvs_typ tb) (fvs_formula sig_cn) in
  let anchor_vars = fvs_typ anchor in
  let call_signature = Option.value call_signature ~default:sig_cn in
  let def_typ =
    let vs = VarSet.union (fvs_typ tb) (fvs_formula call_signature) in
    VarSet.elements (VarSet.union vs anchor_vars),
    chi_b :: (signature_shape @ call_signature), tb in
  let gamma =
    if nonrecursive_branch then gamma else (x, def_typ)::gamma in
  let arities = Hashtbl.create 2 in
  Hashtbl.add arities chi_id (lambda_depth e);
  let paired = match call_constraints with
    | No_call_policy -> None
    | Exclude_bands bands ->
      let tag = match return_type tb with TCons (tag,_) -> tag | _ -> assert false in
      let vs,_,_ = def_typ and lc = expr_loc e in
      (* A fresh copy of the whole scheme with the call's argument values:
         the same coordinates vary here as in the admission check. *)
      let other sb =
        let fresh,copy = freshening vs in
        let arrow = hvsubst_typ sb tb and opened = hvsubst_typ copy tb in
        let same = List.map2 (fun a b -> Eqty (a,b,lc)) (arg_types opened) (arg_types arrow) in
        let admitted = List.filter (function Terms.A (Num_atom _) -> true | _ -> false)
            (hvsubst_formula copy call_signature) in
        Outside_bands (tag,List.map (map_band (NumDefs.hvsubst_term sb)) bands,
                       (return_type opened,vars_of_list fresh,same @ admitted)) in
      Some (def_typ,def_typ,other) in
  let written_local = has_written_local e in
  let (expr_cn, e), elim_cell, preserve =
    constr_gen_expr_with_arities ?paired ?paired_openings ?package_openings ?pattern_copies ?holes ?on_hole_obs ?local_written ?family_counts ?shadowed_scalars
      ~rigid_without_chi ?rigid_params ?rigid_preconds
      ~written:(if assume_precondition then signature_shape @ sig_cn else signature_shape)
      ?defines:(if nonrecursive_branch then None else Some def_typ)
      ~value_patterns ~assertion_goals arities gamma e anchor in
  let def_cn =
    (* A local written scheme may name this definition's written variables,
       so its body goes under their binder. *)
    let definition = if assume_precondition && (sig_cn <> [] || written_local) then
        (* Type equalities determine the shape exported to OCaml. *)
        let type_eqs, precondition = List.partition (function
            | Eqty (t, _, _) -> typ_is_type t
            | _ -> false) sig_cn in
        let body facts =
          if rigid_without_chi && written_local then
            (* Keep the body implication out of the same [cn_and] as the
               signature-shape/facts conclusion so [normalize_with_arms] does
               not strip shared atoms from the body's premise. *)
            cn_and
              (Impl ([chi_b], A (signature_shape @ facts)))
              (Impl (chi_b :: signature_shape @ precondition, expr_cn))
          else
            Impl ([chi_b], cn_and (A (signature_shape @ facts)) (impl precondition expr_cn)) in
        (* The definition and the premise it assumes share a witness for the
           full guard, including indices projected away at recursive calls. *)
        let clauses = if nonrecursive_branch then body type_eqs
          else body sig_cn in
        Ex (bvs, clauses)
      else
        let body = if signature_shape = [] && sig_cn = [] then expr_cn
          else cn_and (Ex (bvs, A (signature_shape @ sig_cn))) expr_cn in
        Impl ([chi_b], body) in
    All (anchor_vars, definition) in
  let test_cn, tests, elim_cells, more_preserve =
    constr_gen_tests ?package_openings ?pattern_copies ?holes ?on_hole_obs ?local_written ?family_counts ?shadowed_scalars ~rigid_without_chi ?rigid_params ?rigid_preconds ~assertion_goals ~arities gamma tests in
  chi_id, def_typ,
  cn_and def_cn (cn_and (Ex (vars_of_list [a], A [chi_a])) test_cn),
  e, tests, elim_cell::elim_cells, more_preserve @ preserve
  end


let rec erase_index_args extra = function
  | TVar v as t when var_sort v = Type_sort -> t
  | (TVar _ | Alien _) as t ->
    let v' = fresh_var (typ_sort t) in
    extra := VarSet.add v' !extra;
    TVar v'
  | TCons (c, args) -> TCons (c, List.map (erase_index_args extra) args)
  | Fun (a, b) -> Fun (erase_index_args extra a, erase_index_args extra b)

(* Whether the scheme [filled], found with a hole filled, asks no more of the
   indices of the arguments than [opened], found with the hole open. A variable
   of [opened] can stand for a type that only the branches show. It then takes
   its structure from [filled], but at any indices. So two arguments with types
   of their own in [opened] can share one in [filled], as the two branches do
   under any guard. A definition can also return functions, or be a tuple of
   them.
   A condition of [filled] can tie an index of the result to the arguments, as
   when the result is half of one. The arguments then have to leave that index
   an integer, which only [Contract.project] looks for. *)
let keeps_domain ~opened:(_, phi, ty) (vs, phi', ty') =
  preserving_fresh_ids @@ fun () ->
  let rec shapes sb = function
    | TVar v, t when var_sort v = Type_sort ->
      if VarMap.mem v sb then sb
      else VarMap.add v (erase_index_args (ref VarSet.empty) t, dummy_loc) sb
    | Fun (a, r), Fun (a', r') -> shapes (shapes sb (a, a')) (r, r')
    | TCons (c, args), TCons (c', args')
      when c = c' && List.compare_lengths args args' = 0 ->
      List.fold_left shapes sb (List.combine args args')
    | _ -> sb in
  let rec has_fun = function
    | Fun _ -> true
    | TCons (_, args) -> List.exists has_fun args
    | TVar _ | Alien _ -> false in
  let rec domain = function
    | Fun (a, r) -> Fun (a, domain r)
    | TCons (c, args) when List.exists has_fun args -> TCons (c, List.map domain args)
    | _ -> TCons (tuple, []) in
  let sb = shapes VarMap.empty (ty, ty') in
  let phi = subst_formula sb phi and ty = domain (subst_typ sb ty) and ty' = domain ty' in
  let covers phi' =
    Contract.covers_written_domain (closed_vars [] phi [ty], phi, ty) (vs, phi', ty') in
  let inner = VarSet.diff (vars_of_list vs) (fvs_typ ty') in
  covers phi' || Option.fold ~none:false ~some:covers (Contract.project ~inner phi')

(* [filled], as in [keeps_domain], in the names of [opened], and then of
   [at_hole]: a variable takes the name at its place in one of these types.
   The name of another sort would say something else, as [Num x] does for
   [Num n]. Any other variable gets a name that is neither in [opened] nor in
   [used], so that a name shown beside both types means one thing. *)
let named_like ~opened:(_, phi, ty) ~at_hole ~used (vs, phi', ty') =
  let rec pair rn = function
    | Fun (a, r), Fun (a', r') -> pair (pair rn (a, a')) (r, r')
    | TCons (c, args), TCons (c', args')
      when c = c' && List.compare_lengths args args' = 0 ->
      List.fold_left pair rn (List.combine args args')
    | t, t' ->
      match var_of_typ t, var_of_typ t' with
      (* The report does not name what it does not list. *)
      | Some (VNam _ as v), Some w
        when var_sort v = var_sort w && not (VarMap.mem w rn)
          && not (VarMap.exists (fun _ v' -> v = v') rn) -> VarMap.add w v rn
      | _ -> rn in
  let used = VarSet.union used (VarSet.union (fvs_formula phi) (fvs_typ ty)) in
  let _, rn = List.fold_left (fun (used, rn) w ->
      if VarMap.mem w rn then used, rn
      else
        let v = next_var used (var_sort w) in
        VarSet.add v used, VarMap.add w v rn)
      (used, pair (pair VarMap.empty (ty, ty')) (at_hole, ty')) vs in
  List.map (fun w -> VarMap.find w rn) vs, hvsubst_formula rn phi', hvsubst_typ rn ty'

let constr_gen_let ?package_openings ?pattern_copies ?holes ?on_hole_obs ?local_written ?family_counts ?shadowed_scalars ?rigid_without_chi ?rigid_params ?written ~assertion_goals gamma p e ta =
  let is_arm = refutable_pat ?family_counts p && not (evals_to_assert_false e) in
  let pcns = constr_gen_pat p ta in
  let bs, exeqs, exphi, env = envfrag_gen_pat_split 0 p ta in
  let (cn, e), elim_cell, preserve = gen_expr ?package_openings ?pattern_copies ?holes ?on_hole_obs ?local_written ?family_counts ?shadowed_scalars ?rigid_without_chi ?rigid_params ?written ~assertion_goals gamma e ta in
  (* OCaml retains GADT type indices on toplevel [let] patterns even when
     index-sort contradictions are allowed, so enforce type-level pattern
     equations unconditionally while erasing index arguments. *)
  let type_cn =
    let type_bs, _, type_phi, _ = envfrag_gen_pat_split 0 p ta in
    let extra = ref VarSet.empty in
    let type_eqs = List.filter_map (function
        | Eqty (t1, t2, lc) when typ_is_type t1 && typ_is_type t2 ->
          Some (Eqty (erase_index_args extra t1, erase_index_args extra t2, lc))
        | _ -> None) type_phi in
    if type_eqs = [] then And []
    else
      let vs = VarSet.union type_bs !extra in
      if VarSet.is_empty vs then A type_eqs else Ex (vs, A type_eqs) in
  let arm_cn =
    if is_arm then
      (* Fresh pattern binders keep [bs] out of [prenexize]'s universal set,
         which [separate_subst] would drop when solving [exphi]. *)
      let arm_bs, arm_prem, _ = envfrag_gen_pat 0 p ta in
      if arm_prem = [] then And []
      else
        let check = impl arm_prem (ArmCheck (pat_loc p)) in
        if VarSet.is_empty arm_bs then check else All (arm_bs, check)
    else And [] in
  is_arm, bs, exeqs, exphi, env, cn_and (cn_and pcns type_cn) (cn_and cn arm_cn),
  (p, e), elim_cell, preserve

type solution =
  quant_ops * Terms.formula *
    (int * (Defs.var_name list * Terms.formula)) list

type solver = ?written:(int * typ * formula) ->
  ?rigid_params:VarSet.t ->
  uses_pos_assertions:bool -> new_ex_types:(int * loc) list ->
  preserve:VarSet.t -> cnstrnt -> solution

type program = ((int * Defs.loc) list * Terms.struct_item) list

(* Native overflow can invalidate the index of a value before it reaches a
   constructor, including through a call in a later item. *)
let can_use_assertion_goals prog =
  let rec exact = function
    | NumAdd _ | NumCoef _ -> false
    | Var _ | Num _ | String _ | AssertFalse _ | Hole _ -> true
    | App (a,b,_) | Letrec (_,_,_,a,b,_) | Letin (_,_,a,b,_) -> exact a && exact b
    | Cons (_,args,_) -> List.for_all exact args
    | Lam (_,arms,_) | ExLam (_,arms,_) -> List.for_all (fun (_,guards,body) ->
        exact body && List.for_all exact_guard guards) arms
    | RuntimeFailure (e,_) -> exact e
    | AssertLeq (a,b,e,_) | AssertEqty (a,b,e,_) -> exact a && exact b && exact e
  and exact_guard = function
    (* The parser marks the implicit else complement with a generated
       literal. OCaml emits that branch as an else without the addition. *)
    | NumAdd (rhs, Num (1,lc), _), lhs when lc = dummy_loc -> exact lhs && exact rhs
    | a,b -> exact a && exact b in
  List.for_all (function
    | _, LetRecVal (_,_,body,_,tests,_) -> exact body && List.for_all exact tests
    | _, LetVal (_,_,body,_,_) -> exact body
    | _ -> true) prog

(* Every assertion goal comes from an arm that is [assert false], so whether
   goals are on makes no difference to a program without one. *)
let has_assert_false =
  let asserts = exists_subexpr (function AssertFalse _ -> true | _ -> false) in
  List.exists (function
    | _, LetRecVal (_,_,body,_,tests,_) -> List.exists asserts (body :: tests)
    | _, LetVal (_,_,body,_,_) -> asserts body
    | _ -> false)

let family_constructor_counts (prog : program) =
  let tbl = Hashtbl.create 32 in
  Hashtbl.replace tbl booltype 2;
  List.iter (function
      | _, ValConstr (_, _, _, _, _, c_n, _, _) ->
        let prev = Option.value ~default:0 (Hashtbl.find_opt tbl c_n) in
        Hashtbl.replace tbl c_n (prev + 1)
      | _ -> ()) prog;
  tbl

let shadowed_builtin_scalars (prog : program) =
  List.fold_left (fun acc (_, item) ->
      match item with
      | TypConstr (_, n, _, _, _) | PrimTyp (_, n, _, _, _)
        when n = integertype || n = booltype -> CNames.add n acc
      | ValConstr (_, _, _, _, _, c_n, _, _)
        when c_n = integertype || c_n = booltype -> CNames.add c_n acc
      | _ -> acc)
    CNames.empty prog

let check_type_declarations (prog : program) =
  let declared_types = Hashtbl.create 32 in
  List.iter (function
      | _, TypConstr (_, name, _, _, lc) -> declare_type ~prim:false declared_types name lc ()
      | _, PrimTyp (_, name, _, _, lc) -> declare_type ~prim:true declared_types name lc ()
      | _, ValConstr (_, name, _, _, _, parent, _, lc) ->
        check_constructor_result name parent lc
      | _ -> ()) prog

let infer_prog_mockup (prog : program) =
  reset_user_constructors ();
  check_type_declarations prog;
  let declared = Hashtbl.create 32 in
  let family_counts = family_constructor_counts prog in
  let assertion_goals = No_assertion_goals in
  let _, rev_cns = List.fold_left (fun (gamma, acc) item ->
    match item with
    | _, OrderDecl _ -> gamma, ([], VarSet.empty, And []) :: acc
    | _, LatticeDecl _ -> gamma, ([], VarSet.empty, And []) :: acc
    | _, TypConstr _ -> gamma, ([], VarSet.empty, And []) :: acc
    | _, PrimTyp _ -> gamma, ([], VarSet.empty, And []) :: acc
    | _, ValConstr (_, name, vs, phi, args, c_n, c_args, lc) ->
      declare_constructor declared name lc ();
      Hashtbl.replace sigma name (closed_cns_scheme (vs, phi, args, c_n, c_args));
      gamma, ([], VarSet.empty, And []) :: acc
    | _, PrimVal (_docu, x, tsch, _ext_def, _loc) ->
      (x, closed_scheme tsch) :: gamma, ([], VarSet.empty, And []) :: acc
    | new_ex_types,
      (LetRecVal (_docu, x, e, defsig, tests, _loc) as it) ->
      let _bvs, sig_cn, t = match defsig with
        | None ->
          let b = fresh_typ_var () in
          let tb = TVar b in
          [b], [], tb
        | Some { scheme = (vs, phi, t); _ } -> vs, phi, t in
      let preserve = VarSet.union (fvs_typ t) (fvs_formula sig_cn) in
      let nonrecursive_branch = match it with LetVal _ -> true | _ -> false in
      let _chi_id, typ_sch, cn, _e, _tests, _elim_cells, more_preserve =
        constr_gen_letrec ~family_counts ~assertion_goals ~nonrecursive_branch gamma x e sig_cn t tests in
      (x, typ_sch) :: gamma, (new_ex_types, add_vars more_preserve preserve, cn) :: acc
    | new_ex_types,
      (LetVal (_docu, PVar (x, _), e, defsig, _loc) as it) ->
      let _bvs, sig_cn, t = match defsig with
        | None ->
          let b = fresh_typ_var () in
          let tb = TVar b in
          [b], [], tb
        | Some { scheme = (vs, phi, t); _ } -> vs, phi, t in
      let preserve = VarSet.union (fvs_typ t) (fvs_formula sig_cn) in
      let nonrecursive_branch = match it with LetVal _ -> true | _ -> false in
      let _chi_id, typ_sch, cn, _e, _tests, _elim_cells, more_preserve =
        constr_gen_letrec ~family_counts ~assertion_goals ~nonrecursive_branch gamma x e sig_cn t [] in
      (x, typ_sch) :: gamma, (new_ex_types, add_vars more_preserve preserve, cn) :: acc
    | new_ex_types, LetVal (_docu, p, e, defsig, loc) ->
      let sig_vs, sig_cn, t = match defsig with
        | None ->
          let a = fresh_typ_var () in
          [], [], TVar a
        | Some { scheme = sch; _ } -> sch in
      let _is_arm, bs, _exeqs, exphi, env, cn, _cl, _elim_cell, preserve =
        constr_gen_let ~family_counts ~assertion_goals gamma p e t in
      let preserve = add_vars preserve
        (VarSet.union (fvs_typ t)
           (VarSet.union (fvs_formula sig_cn) (fvs_formula exphi))) in
      let cn = impl sig_cn cn in
      let cn =
        if sig_vs <> [] then Ex (vars_of_list sig_vs, cn) else cn in
      let typ_sch_ex =
        if VarSet.is_empty bs && exphi = []
        then fun (x, res) -> x, ([], [], res)
        else fun (x, res) ->
          let vs = VarSet.union (fvs_formula exphi) (fvs_typ res) in
          let resvs = VarSet.elements (VarSet.diff vs bs) in
          let targs = List.map (fun v -> TVar v) resvs in
          let ety_id = incr extype_id; !extype_id in
          let ety_cn = Extype ety_id in
          let ety = TCons (ety_cn, targs) in
          let ex_sch = VarSet.elements vs, exphi, [res], ety_cn, resvs in
          Hashtbl.add sigma ety_cn ex_sch;
          all_ex_types := (ety_id, loc) :: !all_ex_types;
          x, ([], [], ety) in
      map_append typ_sch_ex env gamma, (new_ex_types, preserve, cn) :: acc)
    ([], []) prog in
  let cns = List.rev rev_cns in
  List.fold_right
    (fun (extys, pres, cn) (extys_acc, pres_acc, cn_acc) ->
      live_packages extys @ extys_acc, VarSet.union pres pres_acc, cn_and cn cn_acc)
    cns ([], VarSet.empty, And [])

(* An answer that leaves [delta] unsolved means the definition can have any
   result type, as [let v = any True] does for [any : ∀a. Bool → a]. The
   result is then a fresh variable, named apart from [used], and returned
   as the second component so that the caller can quantify it. *)
let result_type used sb =
  match VarMap.find_opt delta sb with
  | Some (res, _) -> res, []
  | None -> let a = next_var used Type_sort in TVar a, [a]

(* Per-opening scope recorded while annotating an expression: the naming
   substitutions, the annotation names currently in the checker's [st.ren]
   (split between bound scheme variables and free local-scheme variables),
   and the enclosing [Letin] patterns whose bodies contain this opening. *)
type witness_scope = {
  nice_sb : hvsubst;
  elim_sb : subst;
  bound_names : VarSet.t;
  free_names : VarSet.t;
  ren_names : VarSet.t;
  enclosing : pat list;
}

let check_rigid_inhabited loc phi =
  (match List.find_opt (function CFalse _ -> true | _ -> false) phi with
   | Some (CFalse lc) ->
     raise (Contradiction (Type_sort, "The written precondition is false", None, lc))
   | _ -> ());
  let sep = unify ~use_quants:false empty_q phi in
  if sep.cnj_num <> [] then
    NumQuery.check_num_inhabited ~max_rows:!GuardBudget.search_max_rows loc sep.cnj_num;
  if sep.cnj_ord <> [] then ignore (OrderLogic.satisfiable_exn (OrderDefs.current_order ()) sep.cnj_ord);
  if sep.cnj_lat <> [] then ignore (LatticeLogic.satisfiable_exn (LatticeDefs.current_lattice ()) sep.cnj_lat);
  sep

let filter_ground_atoms phi =
  let poset = LatticeDefs.current_lattice () in
  let latticed = map_some (function Terms.A (Lattice_atom a) -> Some a | _ -> None) phi in
  let non_ground_lat_state =
    LatticeLogic.satisfiable_exn poset
      (List.filter (fun a -> not (VarSet.is_empty (LatticeDefs.fvs_atom a))) latticed) in
  List.filter (function
      | CFalse loc ->
        raise (Contradiction (Type_sort, "The written precondition is false", None, loc))
      | Terms.A (Num_atom a) -> not (VarSet.is_empty (NumDefs.fvs_atom a))
      | Terms.A (Order_atom a) -> not (VarSet.is_empty (OrderDefs.fvs_atom a))
      | Terms.A (Lattice_atom a) ->
        not (VarSet.is_empty (LatticeDefs.fvs_atom a))
        || not (LatticeLogic.implies_atom poset non_ground_lat_state a)
      | _ -> true) phi

(* [simplify] prunes an equation whose variable the constraint [cn] mentions
   nowhere else, and then the solution [sb] lacks the variable. Read the types
   of such variables off [cn]. An equation may hold only beneath a premise, so
   the types are for annotations that OCaml checks. An export has no indices, so
   the types keep the indices of [cn]: solving them can overflow. *)
let pruned_types q cn sb =
  let sb = VarMap.filter (fun v _ -> var_sort v = Type_sort) sb in
  let solved =
    VarMap.fold (fun _ (t, _) -> VarSet.union (fvs_typ t)) sb VarSet.empty in
  let is_pruned v =
    var_sort v = Type_sort && not (q.uni_v v || VarSet.mem v solved) in
  (* The types found may mention other variables of [found]. *)
  let rec resolve found = typ_map {typ_id_map with map_tvar = fun v ->
      match VarMap.find_opt v found with
      | Some t -> resolve found t
      | None -> TVar v} in
  let rec head found = function
    | TVar v as t ->
      (match VarMap.find_opt v found with Some t -> head found t | None -> t)
    | t -> t in
  let binds found v t =
    is_pruned v && not (VarSet.mem v (fvs_typ (resolve found t))) in
  let rec learn found t1 t2 =
    match head found t1, head found t2 with
    | TVar v, t when binds found v t -> VarMap.add v t found
    | t, TVar v when binds found v t -> VarMap.add v t found
    | TCons (c1, ts1), TCons (c2, ts2)
      when c1 = c2 && List.length ts1 = List.length ts2 ->
      List.fold_left2 learn found ts1 ts2
    | Fun (a1, r1), Fun (a2, r2) -> learn (learn found a1 a2) r1 r2
    | _ -> found in
  let learn_atom found = function
    | Eqty (t1, t2, _) when typ_is_type t1 ->
      learn found (subst_typ sb t1) (subst_typ sb t2)
    | _ -> found in
  let rec collect found = function
    | A atoms -> List.fold_left learn_atom found atoms
    | And cns -> List.fold_left collect found cns
    | Impl (_, cn) | All (_, cn) | Ex (_, cn) | Or (_, _, cn) -> collect found cn
    | ArmCheck _ | RigidInhab _ -> found in
  resolve (collect VarMap.empty cn)

let annotate_expr_with_scopes ?on_letrec ?(top_elim = VarMap.empty) ?(pruned = lazy Fun.id) q res_sb chi_sb nice_sb top_names (e : iexpr)
  : texpr * (pat * witness_scope) list =
  let scopes = ref [] in
  let typ_sch ren_names nice_sb elim_sb chi_id =
    (* A local [let rec] whose branches were all dead or pruned never entered
       the solver's predicate map; its unconstrained answer is vacuous. *)
    let ans =
      match List.assoc_opt chi_id chi_sb with
      | Some ans -> ans
      | None -> [], [] in
    (*[* Format.printf
      "annotate_expr-typ_sch: ans=@ %a@\n%!" pr_ans ans; *]*)
    (* Reserve free variables in [elim_sb]'s codomain before naming local
       binders so rewriting free occurrences cannot capture an outer target. *)
    let elim_targets =
      VarMap.fold (fun _ (t, _) acc -> VarSet.union acc (fvs_typ t))
        elim_sb VarSet.empty in
    let reserved = VarSet.union ren_names elim_targets in
    let nice_sb, (vs_nice, phi) = nice_ans ~fvs:reserved ~sb:nice_sb ans in
    let bvs = vars_of_list vs_nice in
    (* Apply enclosing scheme eliminations to free occurrences before solving
       local equalities, keeping this scheme's own binders untouched (#542). *)
    let outer_elim = VarMap.filter (fun v _ -> not (VarSet.mem v bvs)) elim_sb in
    let phi = subst_formula outer_elim phi in
    (*[* Format.printf
      "annotate_expr-typ_sch: phi=@ %a@\n%!" pr_formula phi; *]*)
    (* Free variables belong to enclosing scopes: keep them fixed so local
       equations eliminate local binders in favor of outer variables rather
       than dropping the outer link. *)
    let free_outer = VarSet.diff (VarSet.remove delta (fvs_formula phi)) bvs in
    let q_local = {
      q with
      cmp_v = (fun v1 v2 ->
          if v1 = v2 then Same_params
          else if v1 = delta then Right_of
          else if v2 = delta then Left_of
          else
            let f1 = VarSet.mem v1 free_outer and f2 = VarSet.mem v2 free_outer in
            if f1 <> f2 then (if f1 then Left_of else Right_of)
            else q.cmp_v v1 v2);
    } in
    let sb, phi =
      separate_subst ~avoid:free_outer ~keep:free_outer ~bvs ~apply:true q_local phi in
    (*[* Format.printf
      "annotate_expr-typ_sch: sb=@ %a@\n%!" pr_subst sb; *]*)
    (* A fresh result variable is quantified here, and must not shadow a
       name of the enclosing definition, which [nice_sb] and [ren_names]
       give out. *)
    let res, fresh =
      result_type
        (add_vars (vs_nice @ varmap_codom nice_sb)
           (VarSet.union reserved (fvs_formula phi))) sb in
    let vs = VarSet.inter
        (VarSet.union (fvs_formula phi) (fvs_typ res))
        (vars_of_list (fresh @ vs_nice)) in
    vs_nice, outer_elim, sb, vs, nice_sb, (VarSet.elements vs, phi, res) in
  let rec aux ws : iexpr -> (VarSet.t * texpr) = function
    | (Var _ | Num _ | String _) as e -> VarSet.empty, e
    | Cons (n, args, lc) ->
      let evs, args = List.split (List.map (aux ws) args) in
      List.fold_left VarSet.union VarSet.empty evs,
      Cons (n, args, lc)
    | NumAdd (e1, e2, lc) ->
      let evs1, e1 = aux ws e1
      and evs2, e2 = aux ws e2 in
      VarSet.union evs1 evs2,
      NumAdd (e1, e2, lc)
    | NumCoef (x, e, lc) ->
      let evs, e = aux ws e in
      evs, NumCoef (x, e, lc)
    | App (e1, e2, lc) ->
      let evs1, e1 = aux ws e1
      and evs2, e2 = aux ws e2 in
      VarSet.union evs1 evs2,
      App (e1, e2, lc)
    | Lam ((a1, a2), cls, lc) ->
      let evs, cls = List.split (List.map (aux_cl ws) cls) in
      let evs = List.fold_left VarSet.union VarSet.empty evs in
      let ann =
        if annotate_lam_clauses cls || !annotating_fun
        then
          (* An unconstrained representative (e.g. the argument of a packed
             identity function) is absent from the solved substitution. *)
          let spare = not (annotate_lam_clauses cls) in
          let shown ty = subst_typ ws.elim_sb (hvsubst_typ ws.nice_sb ty) in
          let ann_type a = shown (subst_typ res_sb (TVar a)) in
          let solved a = VarMap.mem a res_sb in
          let recover a =
            if solved a then ann_type a else shown (Lazy.force pruned (TVar a)) in
          let recovered =
            if spare && not (solved a1 && solved a2) then Some (recover a1, recover a2)
            else None in
          Some { lam_arg = ann_type a1; lam_ret = ann_type a2; spare; recovered }
        else None in
      evs, Lam (ann, cls, lc)
    | ExLam (k, cls, lc) ->
      let evs, cls = List.split (List.map (aux_cl ws) cls) in
      List.fold_left VarSet.union VarSet.empty evs,
      ExLam (k, cls, lc)
    | Letrec (docu, scheme_ref, x, e1, e2, lc) ->
      let vs_nice, outer_elim, local_sb, vs, nice_sb, tysch, prov = match scheme_ref with
        | Local_chi (chi_id, prov) ->
          let vs_nice, outer_elim, local_sb, vs, nice_sb, tysch =
            typ_sch ws.ren_names ws.nice_sb ws.elim_sb chi_id in
          Option.iter (fun f -> f chi_id tysch outer_elim local_sb nice_sb ws) on_letrec;
          vs_nice, outer_elim, local_sb, vs, nice_sb, tysch, prov
        | Local_rigid (w_vs, w_phi, w_ty) ->
          let w_vs_set = vars_of_list w_vs in
          let outer_only sb = VarMap.filter (fun v _ -> not (VarSet.mem v w_vs_set)) sb in
          let sb_outer_res = outer_only res_sb in
          let nice_outer = outer_only ws.nice_sb in
          let elim_outer = outer_only ws.elim_sb in
          let w_phi =
            subst_formula elim_outer (hvsubst_formula nice_outer (subst_formula sb_outer_res w_phi)) in
          let w_ty =
            subst_typ elim_outer (hvsubst_typ nice_outer (subst_typ sb_outer_res w_ty)) in
          let elim_targets =
            VarMap.fold (fun _ (t, _) acc -> VarSet.union acc (fvs_typ t))
              ws.elim_sb VarSet.empty in
          let reserved = VarSet.union ws.ren_names (VarSet.union elim_targets (fvs_typ w_ty)) in
          let nice_sb, (vs_nice, w_phi_nice) =
            nice_ans ~fvs:reserved ~sb:ws.nice_sb (w_vs, w_phi) in
          let w_ty_nice = hvsubst_typ nice_sb w_ty in
          let vs_nice_set = vars_of_list vs_nice in
          (* Keep enclosing variables fixed when normalizing written equalities
             of the local scheme, even when the enclosing definition is flexible.
             Reachable local schemes are checked for inhabitation in [Search.check];
             a dead arm allowed under [-allow_dead_code] may hold an unsatisfiable
             written guard, so fall back to the unsimplified guard here. *)
          let q_pub = { q with uni_v = fun v -> not (VarSet.mem v vs_nice_set) } in
          let local_sb, phi =
            try
              let sb, phi =
                separate_subst ~bvs:vs_nice_set ~apply:true q_pub w_phi_nice in
              sb, filter_ground_atoms phi
            with Contradiction _ -> VarMap.empty, w_phi_nice in
          let res = subst_typ local_sb w_ty_nice in
          let vs = VarSet.inter (VarSet.union (fvs_formula phi) (fvs_typ res)) vs_nice_set in
          vs_nice, VarMap.empty, local_sb, vs, nice_sb, (VarSet.elements vs, phi, res), Written in
      (* Mirror [Checker.gen] for a local [let rec]: free variables not
         already in scope enter [st.ren] for both [e1] and [e2], while the
         generalized variables [vs] enter [st.ren] only for [e1]. *)
      let outer, _ =
        letrec_scope ~in_scope:(fun v -> VarSet.mem v ws.ren_names) tysch in
      let ren_e2 = VarSet.union ws.ren_names outer in
      let eliminated =
        VarMap.filter (fun v _ ->
            v <> delta && List.mem v vs_nice && not (VarSet.mem v vs))
          local_sb
        |> VarMap.map (fun (t, lc) -> subst_typ outer_elim t, lc) in
      let elim_sb_e2 =
        VarMap.filter (fun v _ -> not (VarSet.mem v outer)) ws.elim_sb in
      let elim_sb_e1 =
        VarMap.union (fun _ a _ -> Some a) eliminated
          (VarMap.filter (fun v _ -> not (VarSet.mem v vs)) elim_sb_e2) in
      let ws_e1 = {
        ws with
        nice_sb;
        elim_sb = elim_sb_e1;
        bound_names = VarSet.union ws.bound_names vs;
        free_names = VarSet.diff (VarSet.union ws.free_names outer) vs;
        ren_names = VarSet.union ren_e2 vs;
      } in
      let ws_e2 = {
        ws with
        nice_sb;
        elim_sb = elim_sb_e2;
        free_names = VarSet.union ws.free_names outer;
        ren_names = ren_e2;
      } in
      let evs1, e1 = aux ws_e1 e1
      and evs2, e2 = aux ws_e2 e2 in
      let evs = VarSet.union evs1 evs2 in
      VarSet.diff evs vs,
      Letrec (docu, (tysch, not (VarSet.is_empty evs), prov), x, e1, e2, lc)
    | Letin (docu, p, e1, e2, lc) ->
      scopes := (p, ws) :: !scopes;
      let evs1, e1 = aux ws e1
      and evs2, e2 = aux {ws with enclosing = p :: ws.enclosing} e2 in
      VarSet.union evs1 evs2,
      Letin (docu, p, e1, e2, lc)
    | AssertFalse lc -> VarSet.empty, AssertFalse lc
    | Hole (req, lc) -> VarSet.empty, Hole (req, lc)
    | RuntimeFailure (e, lc) ->
      let evs, e = aux ws e in
      evs, RuntimeFailure (e, lc)
    | AssertLeq (e1, e2, e3, lc) ->
      let evs1, e1 = aux ws e1
      and evs2, e2 = aux ws e2
      and evs3, e3 = aux ws e3 in
      VarSet.union evs1 (VarSet.union evs2 evs3),
      AssertLeq (e1, e2, e3, lc)
    | AssertEqty (e1, e2, e3, lc) ->
      let evs1, e1 = aux ws e1
      and evs2, e2 = aux ws e2
      and evs3, e3 = aux ws e3 in
      VarSet.union evs1 (VarSet.union evs2 evs3),
      AssertEqty (e1, e2, e3, lc)
  and aux_cl ws (p, guards, e) =
    let evs, e = aux ws e in
    let evs, guards = fold_map
        (fun evs (e1,e2) ->
           let evs1, e1 = aux ws e1
           and evs2, e2 = aux ws e2 in
           VarSet.union evs (VarSet.union evs1 evs2),
           (e1, e2))
        evs guards in
    evs, (p, guards, e) in
  let ws0 = {
    nice_sb;
    elim_sb = top_elim;
    bound_names = top_names;
    free_names = VarSet.empty;
    ren_names = top_names;
    enclosing = [];
  } in
  let _, e = aux ws0 e in
  e, !scopes

let annotate_expr ?on_letrec ?top_elim ?pruned q res_sb chi_sb nice_sb e : texpr =
  fst (annotate_expr_with_scopes ?on_letrec ?top_elim ?pruned q res_sb chi_sb nice_sb VarSet.empty e)

(** {3 Hole reports (#432)} *)

(* Resolve what generation observed at each hole with the committed
   answer: [sb] is its substitution before the naming [nice_sb], and
   [chi_sb] its predicate solutions. A hole whose goal is a variable that
   nothing names has any type, unless a written scheme quantifies it. *)
(* Combine the like summands of a linear term, as substitution leaves
   [n + -1 + 1]. *)
let num_term t = Alien (Num_term t)

let linear_of_term = Contract.linear_of_term
let term_of_linear = Contract.term_of_linear
let norm_num_term = Contract.norm_num_term
let norm_num_typ = Contract.norm_num_typ

let norm_numeric_atom =
  let n = norm_num_term in
  function
  | NumDefs.Eq (t1, t2, lc) -> NumDefs.Eq (n t1, n t2, lc)
  | NumDefs.Leq (t1, t2, lc) -> NumDefs.Leq (n t1, n t2, lc)
  | NumDefs.Opti (t1, t2, lc) -> NumDefs.Opti (n t1, n t2, lc)
  | NumDefs.Subopti (t1, t2, lc) -> NumDefs.Subopti (n t1, n t2, lc)

let norm_num_atom = function
  | Terms.A (Num_atom a) -> Terms.A (Num_atom (norm_numeric_atom a))
  | Eqty (t1, t2, lc) -> Eqty (norm_num_typ t1, norm_num_typ t2, lc)
  | atom -> atom

type cns_decl = {
  c_name : cns_name;
  c_vs : var_name list;
  c_phi : formula;
  c_args : typ list;
  c_parent : cns_name;
  c_res_args : typ list;
}

type constructor_family =
  | Tuple_family
  | Constructors of cns_decl list
  | Unsplittable of string

let builtin_bool_decls = [
  { c_name = CNam "True"; c_vs = []; c_phi = []; c_args = [];
    c_parent = booltype; c_res_args = [] };
  { c_name = CNam "False"; c_vs = []; c_phi = []; c_args = [];
    c_parent = booltype; c_res_args = [] };
]

let val_constrs_of items =
  List.filter_map (function
      | IValConstr (_, (CNam _ as c_name), c_vs, c_phi, c_args, c_parent, c_res_args, _, _) ->
        Some { c_name; c_vs; c_phi; c_args; c_parent; c_res_args }
      | _ -> None) items

let constructors_of ~committed ~all_decls d =
  let family items = List.filter (fun c -> c.c_parent = d) (val_constrs_of items) in
  match d with
  | Extype _ ->
    Unsplittable "cannot split on an existential type; open it with let first"
  | CNam name ->
    if d = tuple then
      if family all_decls <> [] then
        Unsplittable "built-in type Tuple has custom constructors"
      else Tuple_family
    else if d = booltype then
      if family all_decls <> [] then
        Unsplittable "built-in type Bool has custom constructors"
      else Constructors builtin_bool_decls
    else if CNames.mem d init_types then
      Unsplittable ("primitive type " ^ name ^ " cannot be split")
    else
      let is_prim items = List.exists (function
          | IPrimTyp (_, n, _, _, _) -> n = d
          | _ -> false) items in
      if is_prim committed || is_prim all_decls then
        Unsplittable ("primitive type " ^ name ^ " cannot be split")
      else
        let avail = family committed in
        if List.length avail < List.length (family all_decls) then
          Unsplittable ("datatype " ^ name ^ " declares additional constructors later in the file")
        else if avail = [] then
          Unsplittable ("datatype " ^ name ^ " has no constructors")
        else Constructors avail

let pat_premises_of_cns c scrut_var loc =
  let all_vs =
    add_vars c.c_vs
      (VarSet.union (fvs_formula c.c_phi)
         (List.fold_left (fun acc t -> VarSet.union acc (fvs_typ t))
            VarSet.empty (c.c_args @ c.c_res_args))) in
  let fresh_vs, ren = freshening (VarSet.elements all_vs) in
  let cphi = hvsubst_formula ren c.c_phi in
  let cargs = List.map (hvsubst_typ ren) c.c_args in
  let cres = TCons (c.c_parent, List.map (hvsubst_typ ren) c.c_res_args) in
  let eq = Eqty (cres, scrut_var, loc) in
  vars_of_list fresh_vs, eq :: cphi, cargs

let numeric_admission phi = List.map (function
    | Terms.A (Num_atom a) -> a
    | Eqty (a,b,lc) ->
      (match num_term_of a, num_term_of b with
       | Some a, Some b -> NumDefs.Eq (a,b,lc)
       | _ -> raise Not_found)
    | _ -> raise Not_found) phi

(* A committed non-recursive definition is a certified projection accessor when
   it exhaustively matches every constructor of a complete algebraic datatype
   with unguarded flat field patterns and returns either a literal integer or a
   field bound in that arm. *)
let is_safe_projection ~cns_decl ~constructors expr =
  let clauses_opt = match expr with
    | Lam (_, [PVar (param, _), [], App (Lam (_, clauses, _), Var (param', _), _)], _)
      when param = param' -> Some clauses
    | Lam (_, clauses, _) -> Some clauses
    | _ -> None in
  match clauses_opt with
  | None | Some [] -> false
  | Some clauses ->
    let check_arm (pat, guards, body) =
      if guards <> [] then None
      else match pat with
        | PCons ((CNam _ as c_name), ps, _) ->
          (match cns_decl c_name with
           | None -> None
           | Some decl when List.length ps <> List.length decl.c_args -> None
           | Some decl ->
             let fields = List.fold_left (fun acc p ->
                 match acc, p with
                 | None, _ -> None
                 | Some bs, One _ -> Some bs
                 | Some bs, PVar (v, _) -> Some (Strings.add v bs)
                 | Some _, _ -> None) (Some Strings.empty) ps in
             (match fields with
              | None -> None
              | Some bs ->
                let body_ok = match body with
                  | Num _ -> true
                  | Var (y, _) -> Strings.mem y bs
                  | _ -> false in
                if body_ok then Some (decl.c_parent, c_name) else None))
        | _ -> None in
    let rec collect family seen = function
      | [] ->
        (match family with
         | None -> false
         | Some parent ->
           match constructors parent with
           | Constructors all_cs ->
             List.length seen = List.length all_cs
             && List.for_all (fun c -> List.mem c.c_name seen) all_cs
           | Tuple_family | Unsplittable _ -> false)
      | arm :: rest ->
        match check_arm arm with
        | None -> false
        | Some (parent, c_name) ->
          if List.mem c_name seen then false
          else match family with
            | Some prev when prev <> parent -> false
            | _ -> collect (Some parent) (c_name :: seen) rest in
    collect None [] clauses

let safe_projection_accessors ~constructors committed =
  let decls = builtin_bool_decls @ val_constrs_of committed in
  let cns_decl c = List.find_opt (fun d -> d.c_name = c) decls in
  List.fold_left (fun acc item ->
      match item with
      | ILetVal (_, PVar (x, _), body, _, _, _, _, _) ->
        if is_safe_projection ~cns_decl ~constructors body then Strings.add x acc
        else Strings.remove x acc
      | ILetVal (_, pat, _, _, typ_schs, _, _, _) ->
        let acc = List.fold_left (fun s (x, _) -> Strings.remove x s) acc typ_schs in
        List.fold_left (fun s x -> Strings.remove x s) acc (pat_vars [] pat)
      | ILetRecVal (_, x, _, _, _, _, _, _) | IPrimVal (_, x, _, _, _) ->
        Strings.remove x acc
      | IOrderDecl _ | ILatticeDecl _ | ITypConstr _ | IPrimTyp _ | IValConstr _ ->
        acc)
    Strings.empty committed

let recursive_result_msg = "the result differs between recursive calls"

(* Where a constraint holds an atom: asserted under the given premises,
   itself a premise, or one of several alternatives. *)
type position = Asserted of formula | Premise | Alternative

(* What a solved premise leaves to assume. The item's own premises stand in for
   its predicate. *)
let stated_premises = List.filter (function
    | Eqty (t1, t2, _) -> t1 <> t2
    | Terms.A _ -> true
    | _ -> false)

let map_premises f = function
  | Asserted under -> Asserted (f under)
  | Premise | Alternative as pos -> pos

(* [atoms], each paired with its premises, as one clause per premise: an
   equation can then fix an index for the other atoms beneath it. *)
let clauses_by_premise atoms =
  List.map (fun under ->
      impl under (A (List.filter_map (fun (u, a) ->
          if u = under then Some a else None) atoms)))
    (List.sort_uniq compare (List.map fst atoms))

(* What generated an atom of the item: an [assert num], the scheme of a
   function or constructor the program names, or typing alone. *)
type source = Assertion | Scheme_of of string | Typing

(* A caller's use of a local whose result all uses share. *)
type shared_use = {
  formal : typ; (** The local's own type. *)
  actual : typ; (** The use's type, as the search solved it. *)
  required : typ; (** The use's type, its indices left to the item's atoms. *)
}

(* The search's answer for an index outside the hole's scope may already
   meet the obligation that a caller puts on it. So [atoms], the item's
   atoms, keep the structure of the types the search found, but have a fresh
   variable for each index of a variable the hole cannot see. [hosts] maps it
   to the type variable whose place in the prefix it takes. [lets] holds the
   binders of ordinary lets. *)
type shared_uses = {
  uses : shared_use list;
  atoms : (position * (source * atom)) list;
  lets : VarSet.t;
  hosts : var_name VarMap.t;
}

(* The one local loop whose shared result a guard hole returns. [arrow] is
   its type over the hole's own arguments, [params] the variables a call
   instantiates afresh, and [callers] the types of its uses in its scope. *)
type guard_loop = {
  loop_id : int;
  arrow : typ;
  params : VarSet.t;
  callers : typ list;
}

type guard_entry = {
  local_preconds : formula;
  open_result : VarSet.t;
  linked : VarSet.t;
  calls : (int * answer) list;
  use_checks : formula;
  identity_uses : typ list;
  shared_uses : shared_uses Lazy.t;
  caller_atoms : ((position * atom) list * VarSet.t) option;
  instance_vars : VarSet.t;
  loop : guard_loop option;
  unowned : VarSet.t;
}

(* What the arms of a guard that needs no comparison say of the result they
   give, which recursive calls share. *)
type result_users = Branches | Calls

type unguarded_result =
  | Result_shared
  | Result_unknown of string
  | Result_follows_else
  (** The recursive arm checks with the result the [else] arm gives, but only
      under a guard. *)
  | Result_guarded of result_users * string option
  (** It differs between the two arms, or between calls, unless a guard fixes
      it. With a reason, the check only gave up, and nothing shows that it
      differs. *)
  | Result_differs of result_users
  (** It differs under every comparison of the indices in scope, unless it is
      existential. *)

let unshared_result_reason = function
  | Result_shared -> None
  | Result_unknown msg -> Some msg
  | Result_follows_else ->
    Some "the recursive branch needs a guard to return the result of the else branch"
  | Result_guarded (_, (Some _ as gave_up)) -> gave_up
  | Result_guarded (Branches, None) ->
    Some "the result differs between the branches unless a guard or a parameter's type fixes it"
  | Result_guarded (Calls, None) -> Some (recursive_result_msg ^ " unless a guard fixes it")
  | Result_differs Branches ->
    Some "no comparison of the indices in scope lets inference type the definition: \
          the result differs between the branches"
  | Result_differs Calls ->
    Some ("no comparison of the indices in scope lets inference type the loop: "
          ^ recursive_result_msg)

(* [cn] with the body of each inferred definition that [own] accepts in place of
   its calls, so that what the body asks of its argument becomes a requirement
   of the call (#1308). A call inside the body to the definition itself says
   nothing, so the result may miss requirements. A chain of definitions that
   each call the last one twice doubles the copies, and past [limit] of them
   [cn] is returned as it is. *)
let unfold_definitions ?(limit = 64) ~own cn =
  let definitions = ref [] and around = ref [] and copies = ref 0 in
  let call = function
    | PredVarU (i, t, loc) when List.mem_assoc i !definitions ->
      let anchor, body, contained = List.assoc i !definitions in
      copies := !copies + 1 + contained;
      if !copies > limit then raise_notrace Exit;
      let w = freshen_var anchor in
      Either.Right (Ex (VarSet.singleton w,
                        And [A [Eqty (TVar w, t, loc)];
                             freshen_cnstrnt (VarMap.singleton anchor w) body]))
    | PredVarU (i, _, _) when List.mem i !around -> Either.Right (And [])
    | atom -> Either.Left atom in
  let rec unfold = function
    | All (vs, Impl ([PredVarU (i, TVar b, _)], body)) when own i && VarSet.mem b vs ->
      let before = !copies in
      around := i :: !around;
      let body = unfold body in
      around := List.tl !around;
      definitions := (i, (b, body, !copies - before)) :: !definitions;
      And []
    (* A definition has to have some argument. The solver cannot choose one that
       the body then compares, so what this asks is left out too. *)
    | Ex (vs, A [PredVarU (i, TVar a, _)]) when own i && VarSet.mem a vs -> And []
    | A atoms ->
      (match List.partition_map call atoms with
       | _, [] -> A atoms
       | rest, bodies -> And (A rest :: bodies))
    (* A definition comes before its calls. *)
    | And cns -> And (List.rev (List.fold_left (fun acc cn -> unfold cn :: acc) [] cns))
    | Impl (prem, cn) -> Impl (prem, unfold cn)
    | All (vs, cn) -> All (vs, unfold cn)
    | Ex (vs, cn) -> Ex (vs, unfold cn)
    | Or (b0, disjs, cn) ->
      let disjs = List.map (fun (bs, c_cn, entered, tr) ->
          bs, unfold c_cn, entered, tr) disjs in
      Or (b0, disjs, unfold cn)
    | ArmCheck _ | RigidInhab _ as cn -> cn in
  try unfold cn with Exit -> cn

(* [cn] with ordinary lets read that way, so that a let's continuation stays
   in the clause around it. The check that a let's type opens no package is
   dropped. *)
let rec conjoin_lets cn = match ordinary_let cn, cn with
  | Some (b0, _, link, cn), _ ->
    Ex (VarSet.singleton b0, cn_and (A link) (conjoin_lets cn))
  | None, And cns -> And (List.map conjoin_lets cns)
  | None, Impl (prem, cn) -> Impl (prem, conjoin_lets cn)
  | None, All (vs, cn) -> All (vs, conjoin_lets cn)
  | None, Ex (vs, cn) -> Ex (vs, conjoin_lets cn)
  | None, (A _ | Or _ | ArmCheck _ | RigidInhab _) -> cn

(* The witnesses that patterns and package openings bind in the definition of
   predicate [i], which each call of the definition binds afresh. The binder
   of an ordinary let names no witness. *)
let rec pattern_witnesses ?(inside = false) i acc cn =
  let recur = pattern_witnesses ~inside i in
  let bind vs acc = if inside then VarSet.union vs acc else acc in
  match ordinary_let cn, cn with
  | Some (_, _, _, cn), _ -> recur acc cn
  | None, (A _ | ArmCheck _ | RigidInhab _) -> acc
  | None, And cns -> List.fold_left recur acc cns
  | None, Impl (prem, cn) ->
    let inside = inside || List.exists (function
        | PredVarU (j, _, _) -> i = j | _ -> false) prem in
    pattern_witnesses ~inside i acc cn
  | None, All (vs, cn) -> recur (bind vs acc) cn
  | None, Ex (_, cn) -> recur acc cn
  | None, Or (_, disjs, cn) ->
    List.fold_left (fun acc (bs, c_cn, _, _) -> recur (bind bs acc) c_cn) (recur acc cn) disjs

(* What a let gets from the package that it opens. [op_facts] is a premise of
   the let's body. *)
type opening = {
  op_lets : VarSet.t;  (* Type variables that the equations define. *)
  op_equations : formula;
  op_facts : formula;
  op_witnesses : VarSet.t;  (* The variables that only this opening names. *)
}

(* The variables that an opening's equations give to the package's parameters. *)
let package_parameters equations =
  fvs_typs (List.concat_map (function
      | Eqty (TCons (Extype _, ts), _, _) | Eqty (_, TCons (Extype _, ts), _) -> ts
      | _ -> []) equations)

(* The item's atoms, as a hole report reads them. *)
type item_reading = {
  ir_atoms : (position * atom) list;
  ir_lets : VarSet.t;  (* See [positioned_atoms]. *)
  ir_gives : atom -> bool;  (* Whether what a let gets from a package proves it. *)
  ir_opened : formula;
  (* The atoms that only name what a let gets from a package. *)
  ir_conditions : (atom * formula) list;
  (* The atoms that hold only where a package has a value, as the constraint has
     them, each with the condition for the value. *)
  ir_outside : (atom * (formula * (formula * atom) list)) list;
  (* The atoms on a value that a package holds, or beneath premises on it. Each
     comes with those premises, and with what it asks of the indices outside
     beneath further premises instead (#1383). *)
  ir_replaced : ((position * atom) * (position * atom) list) list;
  (* The members of [ir_atoms] that these requirements replace for a hole. *)
}

(* Every atom of [cn] with its position. A rigid inhabitation check counts as
   an alternative. [lets] collects the binders of ordinary lets. A let that may
   open a package counts as one of these where its RHS has a [plain] type.
   [opened] gives what another such let opens, from the type of its RHS and its
   alternatives. *)
let rec positioned_atoms ?(pos = Asserted []) ?(plain = fun _ -> false)
    ?(opened = fun _ _ -> None) ~lets acc cn =
  let recur = positioned_atoms ~plain ~opened ~lets in
  let add pos acc phi = List.fold_left (fun acc a -> (pos, a) :: acc) acc phi in
  let beneath prem = match pos with
    | Asserted under -> Asserted (List.rev_append prem under)
    | Premise | Alternative -> pos in
  let as_plain = match cn, let_opening cn with
    | Or (b0, (_, c_cn, link, _) :: _, cn), Some (rhs, _, _, _) when plain rhs ->
      Some (b0, c_cn, link, cn)
    | _ -> ordinary_let cn in
  let as_opened = match as_plain, cn, let_opening cn with
    | None, Or (b0, _, cn), Some (rhs, _, others, _) ->
      Option.map (fun reading -> b0, reading, cn) (opened rhs others)
    | _ -> None in
  match as_plain, cn with
  | Some (b0, c_cn, link, cn), _ ->
    lets := VarSet.add b0 !lets;
    recur ~pos (recur ~pos (add pos acc link) c_cn) cn
  | None, _ when as_opened <> None ->
    let b0, o, cn = Option.get as_opened in
    lets := VarSet.add b0 (VarSet.union o.op_lets !lets);
    recur ~pos:(beneath o.op_facts)
      (add Premise (add pos acc o.op_equations) o.op_facts) cn
  | None, A phi -> add pos acc phi
  | None, And cns -> List.fold_left (recur ~pos) acc cns
  | None, Impl (prem, cn) -> recur ~pos:(beneath prem) (add Premise acc prem) cn
  | None, (All (_, cn) | Ex (_, cn)) -> recur ~pos acc cn
  | None, Or (_, disjs, cn) ->
    let acc = List.fold_left (fun acc (_, c_cn, entered, _) ->
        recur ~pos:Alternative (add Alternative acc entered) c_cn) acc disjs in
    recur ~pos acc cn
  | None, ArmCheck _ -> acc
  | None, RigidInhab (phi, _) -> add Alternative acc phi

let scheme_fvs (vs, phi, ty) =
  VarSet.diff (VarSet.union (fvs_typ ty) (fvs_formula phi)) (vars_of_list vs)

(* The variables that the report on a guard names, besides those of its scheme. *)
let shown_vars r =
  List.fold_left (fun vars b ->
      if b.Holes.local then VarSet.union vars (scheme_fvs b.scheme) else vars)
    (VarSet.union (fvs_typs (Option.to_list r.Holes.goal)) (fvs_formula (r.given @ r.requires)))
    r.bindings

(* The predicates of the definitions that hold the body of a definition in
   [loops], and its own. *)
let enclosing_predicates loops cn =
  let rec go above = function
    | Impl (prem, cn) ->
      let here = List.filter_map (function
          | PredVarU (i, _, _) -> Some i | _ -> None) prem in
      let above = here @ above in
      if List.exists (fun i -> List.mem i loops) here then Some above else go above cn
    | And cns -> List.find_map (go above) cns
    | All (_, cn) | Ex (_, cn) -> go above cn
    | Or (_, disjs, cn) ->
      List.find_map (go above) (cn :: List.map (fun (_, c_cn, _, _) -> c_cn) disjs)
    | A _ | ArmCheck _ | RigidInhab _ -> None in
  Option.value (go [] cn) ~default:loops

(* What the body of each inferred definition asserts, once more for each call
   from outside the body, so that a requirement on the definition's argument
   becomes one on what the call passes. [known] holds the definitions to leave
   alone. A call instantiates the variables that the definition generalizes,
   which [bound] gives, and those that satisfy [local], unless the item also
   asserts something of them outside the body. Every other variable keeps its
   one value for all calls. [renamed] receives each fresh name with the
   variable it stands for. An atom comes with its position and a [tag], which
   its copies share.
   The body of a nested definition is left out, since its calls carry it.
   The copies need not hold every requirement. Not followed are a call inside
   the definition's own body or in an alternative, and a call whose copy would
   exceed [budget]. [on_limit] receives the predicate and the type of each call
   that the budget leaves out. The copies hold at most [budget] atoms with the
   premises of the body: a chain of definitions that each call the last one
   twice doubles them. *)
let follow_calls ?(budget = 1024) ?(on_limit = fun _ _ -> ())
    ~known ~bound ~local ~renamed atoms =
  let budget = ref budget in
  let rec split i inner = function
    | PredVarU (j, t, _) :: outer when i = j -> Some (List.rev inner, t, outer)
    | a :: outer -> split i (a :: inner) outer
    | [] -> None in
  let calls_of i atoms = List.filter_map (function
      | tag, Asserted under, PredVarU (j, t, loc) when i = j && split i [] under = None ->
        Some (tag, under, t, loc)
      | _ -> None) atoms in
  let body_of i atoms = List.filter_map (function
      | tag, Asserted under, a ->
        Option.map (fun (inner, t, _) -> tag, inner, t, a) (split i [] under)
      | _ -> None) atoms in
  let follow i atoms =
    let body = body_of i atoms in
    let outside = List.fold_left (fun acc -> function
        | _, Asserted under, a when split i [] under = None ->
          VarSet.union acc (fvs_formula (a :: under))
        | _ -> acc) VarSet.empty atoms in
    let bound = match body with
      | (_, _, TVar anchor, _) :: _ -> VarSet.add anchor (bound i)
      | _ -> bound i in
    let own v = (local v || VarSet.mem v bound) && not (VarSet.mem v outside) in
    let body = List.filter (fun (_, inner, _, _) ->
        not (List.exists (function
            | PredVarU (j, _, _) -> not (List.mem j known)
            | _ -> false) inner)) body in
    let cost = List.fold_left (fun n (_, inner, _, _) ->
        n + 1 + List.length inner) 1 body in
    let at_call (tag, under, call, loc) =
      let rec pass sb = function
        | TCons (c, ts), TCons (c', ts') when c = c' && List.compare_lengths ts ts' = 0 ->
          List.fold_left pass sb (List.combine ts ts')
        | Fun (a, r), Fun (a', r') -> pass (pass sb (a, a')) (r, r')
        | t, t' -> match var_of_typ t with
          | Some v when own v && not (VarMap.mem v sb) -> VarMap.add v (t', loc) sb
          | _ -> sb in
      match body with
      | [] -> []
      | (_, _, def, _) :: _ ->
        let vs = List.fold_left (fun acc (_, inner, _, a) ->
            VarSet.union acc (fvs_formula (a :: inner))) (fvs_typ def) body in
        let sb = VarSet.fold (fun v sb ->
            if VarMap.mem v sb || not (own v) then sb else
              let w = freshen_var v in
              renamed v w; VarMap.add v (TVar w, loc) sb) vs (pass VarMap.empty (def, call)) in
        (tag, Asserted under, Eqty (subst_typ sb def, call, loc)) ::
        List.map (fun (tag, inner, _, a) ->
            tag, Asserted (subst_formula sb inner @ under), subst_atom sb a) body in
    List.concat_map (fun call ->
        if cost > !budget then begin
          let _, _, t, _ = call in
          on_limit i t; []
        end else begin
          budget := !budget - cost; at_call call
        end) (calls_of i atoms) in
  (* A definition comes after those that its body calls. *)
  let rec go atoms = function
    | [] -> atoms
    | ids ->
      let ready i = List.for_all (function
          | _, _, _, PredVarU (j, _, _) -> i = j || not (List.mem j ids)
          | _ -> true) (body_of i atoms) in
      let i = Option.value (List.find_opt ready ids) ~default:(List.hd ids) in
      go (atoms @ follow i atoms) (List.filter ((<>) i) ids) in
  go atoms (List.sort_uniq compare (List.filter_map (function
      | _, Premise, PredVarU (i, _, _) when not (List.mem i known) -> Some i
      | _ -> None) atoms))

(* A type equation as equations of its indices, which connect no more than
   the indices they equate. *)
let rec index_equations lc acc = function
  | t1, t2 when t1 = t2 -> acc
  | Fun (a1, r1), Fun (a2, r2) ->
    index_equations lc (index_equations lc acc (a1, a2)) (r1, r2)
  | TCons (c1, ts1), TCons (c2, ts2)
    when c1 = c2 && List.compare_lengths ts1 ts2 = 0 ->
    List.fold_left (index_equations lc) acc (List.combine ts1 ts2)
  | t1, t2 when is_numeric_sort (typ_sort t1) && is_numeric_sort (typ_sort t2) ->
    Terms.A (Num_atom NumDefs.(Eq (NumLogic.num_of t1, NumLogic.num_of t2, lc))) :: acc
  | t1, t2 -> Eqty (t1, t2, lc) :: acc

(* The types at which [cn] calls predicate [i], at any depth. *)
let rec chi_calls i acc = function
  | A atoms ->
    List.fold_left (fun acc -> function
        | PredVarU (j, t, _) when i = j -> t :: acc
        | _ -> acc) acc atoms
  | And cns -> List.fold_left (chi_calls i) acc cns
  | Impl (prem, cn) -> chi_calls i (chi_calls i acc (A prem)) cn
  | All (_, cn) | Ex (_, cn) -> chi_calls i acc cn
  | Or (_, disjs, cn) ->
    List.fold_left (fun acc (_, c_cn, entered, _) ->
        chi_calls i (chi_calls i acc (A entered)) c_cn) (chi_calls i acc cn) disjs
  | ArmCheck _ | RigidInhab _ -> acc

let guard_scope_order rank v w =
  let a = rank v and b = rank w in
  if a < b then Left_of else if a > b then Right_of else Same_quant

(* Discover the structure forced on an otherwise open input, without
   assuming a branch's bounds. Each branch has its own result during this
   projection only. The actual check must still agree on one result.

   The projection reads only type-sort equations, from three sources (#967):
   - those a branch asserts unconditionally;
   - those beneath premises that are all integer comparisons, which is how a
     nested [if] arm is generated: a comparison cannot entail a type
     equation, so the arm's structure does not depend on the guard;
   - the necessary contract of a call to a local definition complete at the
     hole, which summarizes that definition's own body, and those of the
     local definitions it calls (#1037), rather than its solution inferred
     around the hole.
   Premises with any other atom, universal binders and disjunctions stay
   opaque. No numeric atom enters, so neither a comparison nor a bound becomes
   a fact. A written binder stays fixed: should the extended equations bind
   one, or otherwise contradict each other, the shapes from the unconditional
   equations alone stand. *)
let guard_input_shapes ~inputs ~fixed ~result ~solve ~aliases gh =
  let rank v =
    if VarSet.mem v fixed then 0 else if VarSet.mem v inputs then 1 else 2 in
  let q = { empty_q with cmp_v = guard_scope_order rank;
                         uni_v = (fun v -> VarSet.mem v fixed) } in
  let shallow = collect_plain_lets (fun acc atom ->
      if structural_atom atom then atom :: acc else acc) in
  let extended = collect_plain_lets ~under:comparisons_only (fun acc -> function
      | PredVarU (i, t, loc) when List.mem_assoc i gh.gh_contracts ->
        contract_instance ~keep:structural_atom (List.assoc i gh.gh_contracts) t loc acc
      | atom -> if structural_atom atom then atom :: acc else acc) in
  let equations collect cn =
    let _, rename = freshening (VarSet.elements result) in
    close_plain_lets ~use_quants:true q collect cn
      ~solve:(fun facts -> hvsubst_formula rename (solve facts)) in
  let project collect =
    let facts = aliases @ equations collect gh.gh_then_cn @
      (match gh.gh_else with Some (cn, _, false) -> equations collect cn | _ -> []) in
    unify ~use_quants:true q facts in
  let projected =
    try Some (project extended) with Contradiction _ ->
      try Some (project shallow) with Contradiction _ -> None in
  match projected with
  | None -> VarMap.empty
  | Some sep ->
    let shapes = VarMap.filter (fun v _ -> VarSet.mem v inputs) sep.cnj_typ in
    (* A branch's existential binders cannot also bind variables of the
       entry prefix. Keep shared element types, including captured ones. *)
    let private_vs = VarSet.filter (fun v -> rank v = 2 && var_sort v = Type_sort)
        (fvs_formula (to_formula shapes)) in
    let _, rename = freshening (VarSet.elements private_vs) in
    VarMap.map (fun (t, lc) ->
        erase_index_args (ref VarSet.empty) (hvsubst_typ rename t), lc) shapes

(* The index facts of a solved conjunction. *)
let sep_formula sep =
  List.map (fun a -> Terms.A (Num_atom a)) sep.cnj_num
  @ List.map (fun a -> Terms.A (Order_atom a)) sep.cnj_ord
  @ List.map (fun a -> Terms.A (Lattice_atom a)) sep.cnj_lat

(* Whether [facts] imply [phi]. False where a limit leaves it open. *)
let proved facts phi = match Contract.unimplied_checked facts phi with
  | Contract.Unimplied rest -> rest = []
  | Contract.Unsat_premise -> true
  | Contract.Limit _ -> false

(* The next two help [hole_reports] to decide whether a report leaves out an
   obligation (#1153). Where one lacks the information to decide, it answers
   that the report does. A refusal claims nothing false, and a report can. *)

(* Whether a call of the definition with predicate [i] can ask for more than its
   type shows, by the solution [chi_sb]. Only [hole_reports] has the solution of
   an inferred package. *)
let hides_bound chi_sb i = match List.assoc_opt i chi_sb with
  | Some (_, phi) -> List.exists (function Eqty _ | NotEx _ -> false | _ -> true) phi
  | None -> true

(* The premises in [cn], each with the variables of the quantifier directly above
   it. For the premise of an arm these are the variables that its pattern
   binds. For what a let gets from a package that it opens, they are the let's
   own variable and the package's. *)
let rec premise_binders acc = function
  | A _ | ArmCheck _ | RigidInhab _ -> acc
  | And cns -> List.fold_left premise_binders acc cns
  | All (vs, Impl (prem, cn)) ->
    premise_binders (List.fold_left (fun acc a -> (a, vs) :: acc) acc prem) cn
  | All (_, cn) | Ex (_, cn) | Impl (_, cn) -> premise_binders acc cn
  | Or (b0, disjs, cn) ->
    List.fold_left (fun acc (bs, c_cn, entered, _) ->
        let vs = VarSet.add b0 bs in
        premise_binders (List.fold_left (fun acc a -> (a, vs) :: acc) acc entered) c_cn)
      (premise_binders acc cn) disjs

let type_equations = List.filter (function Eqty _ -> true | _ -> false)

let solved_types equations =
  match unify ~use_quants:false empty_q equations with
  | {cnj_typ; _} -> Some cnj_typ
  | exception (Contradiction _ | NoAnswer _) -> None

let erased (t1, t2, loc) =
  let erase = erase_index_args (ref VarSet.empty) in
  Eqty (erase t1, erase t2, loc)

(* Whether the type equations of [atoms], apart from their indices, contradict
   each other. *)
let types_disagree atoms =
  solved_types (List.filter_map (function
      | (Asserted _ | Premise), Eqty (t1, t2, loc) -> Some (erased (t1, t2, loc))
      | _ -> None) atoms) = None

let is_index v = var_sort v <> Type_sort

let is_index_term = function
  | TVar v -> is_index v
  | Alien _ -> true
  | TCons _ | Fun _ -> false

let rec has_index = function
  | Alien _ -> true
  | TVar v -> is_index v
  | TCons (_, ts) -> List.exists has_index ts
  | Fun (a, b) -> has_index a || has_index b

(* The equations between types, and not indices, that are left of [t1 = t2]. *)
let open_types (t1, t2) =
  List.filter_map (function
      | Eqty (t1, t2, _) when typ_sort t1 = Type_sort || typ_sort t2 = Type_sort ->
        Some (t1, t2)
      | _ -> None) (index_equations dummy_loc [] (t1, t2))

(* The [atoms] of a constraint with the type equations in their premises read,
   and the type equations that then hold without a premise. Each atom comes with
   its premises, innermost first, or [None] if it is not asserted. Each premise
   comes with the variables that it binds. Four rules say what
   an equation proves that holds under a condition. The first three read a
   premise that contains a type equation, and [picks_index] is given its atoms
   by the fourth:

   1. The premises [given] enclose the hole. They hold wherever it is evaluated.
   2. An equation asserted under premises that enclose this one holds here.
   3. A type variable that the premise's own pattern binds stands for the type
      that the equation gives it, as [forall a. a = t /\ p ==> c] is
      [p ==> c] with [t] for [a].
   4. A let whose right-hand side is no package in the solved answer is a plain
      binding. A filling that returns a package there has to meet the let's
      uses with every value of the package, so they ask no less of it. Where
      the let opens a package that a function in scope returns, the package's
      facts are a premise of what follows, and the let binds their variables.
      A package can have no value for some arguments, as [0 <= k /\ k <= n]
      has none for a negative [n] (#1318).

   What the rules do not explain proves nothing. An equation that they reduce to
   equations of indices leaves those in the premise. Any other stays as it is,
   and what its arm asserts proves nothing, like an alternative. *)
let rec read_types ~given atoms =
  let atoms = List.map (fun (under, a) ->
      Option.map (List.filter (fun (_, p) -> not (List.mem p given))) under, a) atoms in
  let asserted holds = List.filter_map (function
      | Some under, (Eqty _ as a) when holds under -> Some a
      | _ -> None) atoms in
  let plain = type_equations given
    @ asserted ((=) []) in
  let known = Option.value (solved_types plain) ~default:VarMap.empty in
  let define vs own (t1, t2) = match t1, subst_typ own t2 with
    | TVar v, t when VarSet.mem v vs && not (VarMap.mem v own)
                     && not (VarSet.mem v (fvs_typ t)) ->
      let here = VarMap.singleton v (t, dummy_loc) in
      VarMap.add v (t, dummy_loc)
        (VarMap.map (fun (t, loc) -> subst_typ here t, loc) own)
    | _ -> own in
  let memo = Hashtbl.create 16 in
  (* What is left of a list of premises, innermost first, the types of the
     patterns' variables, and the premises that are read. *)
  let rec read = function
    | [] -> [], VarMap.empty, []
    | premise :: outer as under ->
      match Hashtbl.find_opt memo under with
      | Some result -> result
      | None ->
        let left, own, enclosing = read outer in
        let result = match premise with
          | vs, Eqty (t1, t2, loc) ->
            let known = match asserted (fun under ->
                under <> [] && List.for_all (fun a -> List.mem a enclosing) under) with
              | [] -> known
              | here -> Option.value (solved_types (here @ plain)) ~default:known in
            let sides own =
              subst_typ known (subst_typ own t1), subst_typ known (subst_typ own t2) in
            let own = List.fold_left (define vs) own (List.concat_map (fun (t1, t2) ->
                [t1, t2; t2, t1]) (open_types (sides own))) in
            if open_types (sides own) = []
            then List.map (fun a -> vs, a) (index_equations loc [] (sides own)) @ left,
                 own, premise :: enclosing
            else premise :: left, own, enclosing
          | _ -> premise :: left, own, premise :: enclosing in
        Hashtbl.add memo under result; result in
  let next = List.map (function
      | Some (_ :: _ as under), a ->
        let left, own, _ = read under in
        Some (List.concat_map (fun (vs, a) ->
            List.map (fun a -> vs, a) (subst_formula own [a])) left), subst_atom own a
      | atom -> atom) atoms in
  let unconditional atoms =
    List.length (List.filter (fun (pos, _) -> pos = Some []) atoms) in
  (* An equation whose premise is read away can help to read another. *)
  if unconditional next > unconditional atoms then read_types ~given next
  else next, plain

(* A solution of the equations [plain] that also names the indices of the types
   in [conditional], the equations asserted under a premise. The names are new,
   one for each place in a type, so that they equate no two indices. A type with
   type variables is read only where [partial], and these then have new names
   too. *)
let rec name_indices ?(partial = false) conditional plain =
  let solution = Option.value (solved_types plain) ~default:VarMap.empty in
  let shape shapes = function
    | TVar v, (TCons _ | Fun _ as t)
      when not (VarMap.mem v shapes || VarSet.mem v (fvs_typ t)) ->
      let types = VarSet.elements (VarSet.filter (fun v -> not (is_index v)) (fvs_typ t)) in
      if types <> [] && not partial then shapes else
        let t = hvsubst_typ (snd (freshening types)) t in
        VarMap.add v (erased (TVar v, t, dummy_loc)) shapes
    | _ -> shapes in
  let shapes = List.fold_left (fun shapes (t1, t2) ->
      List.fold_left (fun shapes (t1, t2) -> shape (shape shapes (t1, t2)) (t2, t1)) shapes
        (open_types (subst_typ solution t1, subst_typ solution t2)))
      VarMap.empty conditional in
  let named = List.map snd (VarMap.bindings shapes) @ plain in
  if VarMap.is_empty shapes || solved_types named = None then solution
  else name_indices ~partial conditional named

(* The two types of one value without what is inside its packages. The second
   type says where the packages are. *)
let rec outside_packages = function
  | _, TCons (Extype _, _) -> TCons (CNam "Tuple", []), TCons (CNam "Tuple", [])
  | Fun (a1, b1), Fun (a2, b2) ->
    let a1, a2 = outside_packages (a1, a2) and b1, b2 = outside_packages (b1, b2) in
    Fun (a1, b1), Fun (a2, b2)
  | TCons (c1, ts1), TCons (c2, ts2) when c1 = c2 && List.compare_lengths ts1 ts2 = 0 ->
    let ts1, ts2 = List.split (List.map outside_packages (List.combine ts1 ts2)) in
    TCons (c1, ts1), TCons (c2, ts2)
  | types -> types

(* How often [picks_index] splits on the premise of an arm for one proof. *)
let picks_case_splits = 3

(* Whether the arm with the premises [under] is [outer] or beneath it. *)
let inside outer under = List.for_all (fun a -> List.mem a under) outer

(* [arms] with [arm], without those beneath another. [premises] gives those of an
   arm. *)
let add_outermost premises arm arms =
  if List.exists (fun outer -> inside (premises outer) (premises arm)) arms then arms
  else arm :: List.filter (fun inner -> not (inside (premises arm) (premises inner))) arms

(* What the constraint [atoms] and the answer [sb] say of the indices of the
   variables in scope, which have the types [locals], and of a type beside them.
   [results] are the types of the arms that are read apart. [picks_index]
   describes the reading, and [without_picks] uses it too. *)
type index_reading = {
  ix_sb : subst;  (* The answer, also for the indices that the reading names. *)
  ix_visible : VarSet.t;  (* The indices of the type and of [locals]. *)
  ix_atoms : formula -> formula;  (* The equations and bounds of indices. *)
  ix_clauses : ((VarSet.t * atom) list * formula * formula * (VarSet.t * formula) list) list;
  (* What the arms assert: the premises, their indices, the conclusion, and what
     the patterns say of their own indices. *)
  ix_stated : ((VarSet.t * atom) list * formula) list;
  (* The same before the indices of patterns are read away. *)
  ix_reached : ?fixed:VarSet.t ->
    ((VarSet.t * atom) list * formula * formula * (VarSet.t * formula) list -> formula) ->
    VarSet.t;
  ix_known : formula Lazy.t;  (* What holds of the indices in every arm. *)
  ix_follows : given:formula -> formula -> bool;
  (* Whether indices satisfy a formula wherever [given] holds. *)
}

let read_indices ?partial ~binders ~results atoms sb ~given ~locals =
  let owned = Hashtbl.create 64 in
  List.iter (fun (premise, vs) -> Hashtbl.replace owned premise vs) binders;
  let binds premise =
    Option.value (Hashtbl.find_opt owned premise) ~default:VarSet.empty, premise in
  let stated, plain = read_types ~given (List.map (function
      | Asserted under, a -> Some (List.map binds (stated_premises under)), a
      | (Premise | Alternative), a -> None, a) atoms) in
  let cnj_typ = name_indices ?partial (List.filter_map (function
      | Some (_ :: _), Eqty (t1, t2, _) -> Some (t1, t2)
      | _ -> None) stated) plain in
  (* The answer leaves the variables of a pattern around the hole as they are.
     The facts in scope say what types they stand for. *)
  let opened = VarMap.filter (fun _ (t, _) -> var_of_typ t = None)
      (Option.value ~default:VarMap.empty (solved_types (List.filter (function
           | Eqty _ -> true | _ -> false) (subst_formula sb given)))) in
  let answer_typ t = subst_typ opened (subst_typ sb t) in
  cnj_typ, answer_typ, fun (shown, answer) ->
    let solve = subst_typ cnj_typ in
    let indices ts = VarSet.filter is_index (fvs_typs (List.map solve ts)) in
    let index_atoms = List.concat_map (function
        | Eqty (t1, t2, loc) ->
          List.filter_map (function
              | Terms.A _ as a -> Some a
              | Eqty (t1, t2, lc) when typ_is_order t1 && typ_is_order t2 ->
                Some (Terms.A (Order_atom (OrderDefs.Eq (
                    order_unbox ~t2 lc t1, order_unbox ~t2:t1 lc t2, lc))))
              | Eqty (t1, t2, lc) when typ_is_lattice t1 && typ_is_lattice t2 ->
                Some (Terms.A (Lattice_atom (LatticeDefs.Eq (
                    lattice_unbox ~t2 lc t1, lattice_unbox ~t2:t1 lc t2, lc))))
              | _ -> None) (index_equations loc [] (solve t1, solve t2))
        | Terms.A _ as a -> subst_formula cnj_typ [a]
        | _ -> []) in
    let visible = indices (shown :: locals) in
    (* An index that an arm gives to an open type has a new name in [cnj_typ].
       Its value is at the same place in the answer's type. So is the type that a
       new type variable stands for. *)
    let rec place sb (shown, t) = match var_of_typ shown, shown, t with
      | Some v, _, _ when is_index v || partial = Some true ->
        if VarMap.mem v sb || var_of_typ t = Some v then sb else VarMap.add v (t, dummy_loc) sb
      | _, Fun (a1, r1), Fun (a2, r2) -> place (place sb (a1, a2)) (r1, r2)
      | _, TCons (c1, ts1), TCons (c2, ts2)
        when c1 = c2 && List.compare_lengths ts1 ts2 = 0 ->
        List.fold_left place sb (List.combine ts1 ts2)
      | _ -> sb in
    let sb = List.fold_left (fun placed t ->
        place placed (solve t, answer_typ t)) (place sb (shown, answer)) (results @ locals) in
    let clauses = List.filter_map (function
        | Some under, a -> Some (under, index_atoms (List.map snd under), a, index_atoms [a])
        | _ -> None) stated in
    let clauses = connected_by (fun (_, premise, _, conclusion) ->
        fvs_formula (premise @ conclusion)) (indices [shown]) clauses in
    let stated = List.map (fun (under, _, _, conclusion) -> under, conclusion) clauses in
    (* The premises [under], outermost first, without the indices that their own
       patterns bind and define, and what these stand for. Such an index has
       every value, as a type variable has in rule 3 of [read_types]. Any other
       index stays: the premise can be about an input that comes after the hole,
       or about one that the filling depends on. *)
    let rec eliminate names premise private_facts = function
      | [] -> names, premise, List.rev private_facts
      | (own, _) :: _ as under ->
        let same, inner = List.partition (fun (vs, _) -> VarSet.equal own vs) under in
        let here = List.fold_left (fun phi sb -> subst_formula sb phi)
            (index_atoms (List.map snd same)) names in
        let q = {empty_q with cmp_v = guard_scope_order (fun v ->
            if VarSet.mem v own then 1 else 0)} in
        let sb, here = separate_subst ~keep:(VarSet.diff (fvs_formula here) own)
            ~bvs:own ~apply:true q here in
        let private_facts =
          match List.filter (fun a -> not (VarSet.disjoint own (fvs_atom a))) here with
          | [] -> private_facts
          | phi -> (own, phi) :: private_facts in
        eliminate (names @ [sb]) (premise @ here) private_facts inner in
    let clause (under, premise, a, conclusion) =
      if List.exists (function
          | _, Eqty (t1, t2, _) -> open_types (t1, t2) <> []
          | _ -> false) under
      (* The arm then connects its indices and proves nothing. *)
      then Some (under, premise @ conclusion, [], [])
      else match
          let names, premise, private_facts = eliminate [] [] [] (List.rev under) in
          names, snd (separate_subst ~keep:(fvs_formula premise) ~apply:true empty_q premise),
          private_facts
        with
      (* No value takes such an arm. *)
      | exception Contradiction _ -> None
      | names, premise, private_facts ->
        match a, premise, List.filter_map integer_complement premise with
        | CFalse _, [_], [complement] -> Some ([], [], [Terms.A (Num_atom complement)], [])
        | _ -> Some (under, premise,
                     List.fold_left (fun phi sb -> subst_formula sb phi) conclusion names,
                     private_facts) in
    let clauses = List.filter_map clause clauses in
    let reached ?(fixed = VarSet.empty) parts =
      let parts clause = VarSet.diff (fvs_formula (parts clause)) fixed in
      let start = VarSet.diff (indices [shown]) fixed in
      List.fold_left VarSet.union start
        (connected_by Fun.id start (List.map parts clauses)) in
    (* The facts with what the clauses add whose premises they prove, and the
       clauses that stay open. What a pattern or a package says of its own
       indices needs no proof where they always have a value: what follows then
       holds for that value. The facts say nothing else of these indices, since
       each arm beneath the pattern can be about another value. *)
    let rec settle facts clauses =
      let hold, rest = List.partition_map (fun (_, premise, conclusion, private_facts as clause) ->
          let given = List.fold_left (fun given (own, phi) ->
              Option.bind given (fun given ->
                  if proved given phi then Some given
                  else if VarSet.disjoint own (fvs_formula given)
                       && Contract.has_witnesses ~facts:given ~chosen:VarSet.empty ~inner:own
                         ~later:VarSet.empty (List.map (fun a -> [], a) phi)
                  then Some (phi @ given) else None)) (Some facts) private_facts in
          match given with
          | Some given when proved given premise ->
            Left (conclusion @ List.concat_map snd private_facts)
          | _ -> Right clause) clauses in
      if hold = [] then facts, rest else settle (List.concat hold @ facts) rest in
    (* An equation as two bounds, which have complements. *)
    let halves = List.concat_map (function
        | Terms.A (Num_atom (NumDefs.Eq (a, b, loc))) ->
          [Terms.A (Num_atom (NumDefs.Leq (a, b, loc)));
           Terms.A (Num_atom (NumDefs.Leq (b, a, loc)))]
        | a -> [a]) in
    (* Clauses that each prove [phi] prove it together when one of their premises
       always holds. *)
    let rec by_cases splits (facts, clauses) phi =
      proved facts phi || splits > 0 &&
      match List.find_opt (fun (_, premise, _, _) ->
          Contract.unimplied_checked (premise @ facts) phi <> Contract.Unsat_premise
          && proved (fst (settle (premise @ facts) clauses)) phi) clauses with
      | None -> false
      | Some (_, premise, _, _) -> List.for_all (fun a -> match integer_complement a with
          | None -> false
          | Some other ->
            let other = Terms.A (Num_atom other) in
            by_cases (splits - 1) (settle (other :: facts) clauses) phi)
          (halves premise) in
    let known = lazy (settle (index_atoms given) clauses) in
    let follows ~given phi =
      let facts, clauses as known = Lazy.force known in
      let known = if given = [] then known else settle (given @ facts) clauses in
      proved (fst known) phi ||
      (* Only a clause that [phi] is connected to can help, by facts or by others. *)
      let facts, clauses = known in
      let linked = connected_by (function
          | Either.Left a -> fvs_atom a
          | Right (_, premise, conclusion, _) -> fvs_formula (premise @ conclusion))
          (fvs_formula phi) (List.map Either.left facts @ List.map Either.right clauses) in
      let clauses = List.filter_map Either.find_right linked in
      clauses <> [] && List.for_all (fun a ->
          by_cases picks_case_splits (facts, clauses) [a]) (halves phi) in
    {ix_sb = sb; ix_visible = visible; ix_atoms = index_atoms; ix_clauses = clauses;
     ix_stated = stated; ix_reached = reached; ix_follows = follows;
     ix_known = lazy (fst (Lazy.force known))}

(* Whether the answer [sb] picks an index that the hole's type [goal] depends
   on, where the constraint [atoms] would allow another. A report on such an
   answer excludes the fillings that go with the other choice (#1211).
   Inference picks both numbers and indices of variables in scope, and these
   have the types [locals]. See [read_types] for [given] and [binders].

   The bounds and equations of [atoms] connect the hole's indices to others.
   Among those, the answer may rename an index that nothing in scope shares. It
   may otherwise only state what the constraint proves, as [0 <= x] and
   [x <= 0] prove [x = 0]. What an arm asserts counts only under the arm's
   premise. The index of a filling can depend on the inputs, so [3 - k] suits
   both [k <= 3 ==> 0 <= x] and [4 <= k ==> x <= 0], and [x] need not be 0.

   [packages] says that the definition infers a package. Its contents can then
   have different types, which the package hides. Inference may still give the
   hole the type of another content. So a type that only the answer shows counts
   as picked too.

   [branches] is there when each arm of a packed match is read apart (see
   [separate_arms]). It holds the types of the arms. The answer gives the arms
   one type, which can connect the hole to a variable that the constraint does
   not connect it to:
   - An index of an arm can have the name of the hole's index. A bound on it
     then seems to bind the hole, so the two must be equal by the constraint.
   - The hole's type can have a type variable that the type of a variable in
     scope has. The constraint must prove this too.
   - The hole's type can have one type variable twice, where the constraint has
     two.

   With [contents = false], what is inside the packages of [goal] does not
   count.

   An index in [rigid] belongs to a written type. Where the constraint gives the
   hole's type no other index, there was nothing to pick.

   Whatever this cannot explain counts as picked: a part of the answer with an
   index where the constraint, as [read_types] reads it, shows no type, and what
   lies past a limit of the solvers. *)
let picks_index ?(binders = []) ?(packages = false) ?(rigid = VarSet.empty) ?branches
    atoms sb ~given ~locals =
  let results = Option.value branches ~default:[] in
  let cnj_typ, answer_typ, read = read_indices ~binders ~results atoms sb ~given ~locals in
  (* The types of one hole and of its scope share the reading above. *)
  fun ?(contents = true) goal ->
  let types t = subst_typ cnj_typ t, answer_typ t in
  let shown, answer =
    if contents then types goal else outside_packages (types goal) in
  let connects v w = branches <> None && List.exists (fun t ->
      let shown, answer = outside_packages (types t) in
      VarSet.mem w (fvs_typ answer) && not (VarSet.mem v (fvs_typ shown))) locals in
  let picked = function
    | TVar v, TVar w -> connects v w
    | t1, t2 -> packages || has_index t1 || has_index t2 in
  let shares_index t =
    not (VarSet.disjoint (VarSet.filter is_index (fvs_typ t)) (fvs_typ answer)) in
  let merges = branches <> None &&
    let types = VarSet.elements (VarSet.filter (fun v -> not (is_index v)) (fvs_typ shown)) in
    let values = List.filter (function TVar _ -> true | _ -> false)
        (List.map (fun v -> subst_typ sb (TVar v)) types) in
    List.length (List.sort_uniq compare values) < List.length values in
  if merges
  || List.exists picked
    (open_types (shown, subst_typ sb shown) @ open_types (shown, answer))
  || List.exists (fun t ->
      List.exists (fun (_, answer) -> shares_index answer)
        (open_types (types t))) results then true
  else if VarSet.subset (VarSet.filter is_index (fvs_typ shown)) rigid then false else
  try
    let {ix_sb = sb; ix_visible = visible; ix_atoms = index_atoms; ix_clauses = clauses;
         ix_reached = reached; ix_follows = follows; _} = read (shown, answer) in
    (* The index of a result can be a sum, whose variables have no such place. *)
    let unplaced t =
      shares_index (answer_typ t)
      && not (proved [] (index_atoms [
          Eqty (subst_typ sb (subst_typ cnj_typ t), answer_typ t, dummy_loc)])) in
    let indices ts = VarSet.filter is_index (fvs_typs (List.map (subst_typ cnj_typ) ts)) in
    (* What the answer picks elsewhere does not change an index of the hole that
       has one value. *)
    let fixed = VarSet.filter (fun v -> match VarMap.find_opt v sb with
        | Some (t, loc) when VarSet.is_empty (fvs_typ t) ->
          follows ~given:[] (index_atoms [Eqty (TVar v, t, loc)])
        | _ -> false) (indices [shown]) in
    let related = reached ~fixed (fun (_, premise, conclusion, _) -> premise @ conclusion) in
    (* What the answer states beyond names: an index of its own, which nothing
       here mentions, only renames, and an index that is not in scope is
       replaced by what it stands for. *)
    let q = {empty_q with cmp_v = guard_scope_order (fun v ->
        if VarSet.mem v visible then 0 else if VarSet.mem v related then 1 else 2)} in
    (* The outermost arms that mention [v], each with its index premise. An index
       in scope belongs to no arm. *)
    let arms v = if VarSet.mem v visible then [] else
      let mention = List.filter_map (fun (under, premise, conclusion, _) ->
          if VarSet.mem v (fvs_formula (premise @ conclusion)) then Some (under, premise)
          else None) clauses in
      List.fold_left (fun arms arm -> add_outermost fst arm arms) [] mention in
    let value v = subst_typ sb (TVar v) in
    let names ts = VarSet.diff (VarSet.filter is_index (fvs_typs ts)) visible in
    let shared = names (List.map value (VarSet.elements related)) in
    let in_branches =
      let own = fvs_typs (List.map value (VarSet.elements (indices [shown]))) in
      VarSet.filter (fun v -> not (VarSet.disjoint (fvs_typ (value v)) own)) (indices results) in
    let in_scope = VarSet.filter (fun v ->
        not (VarSet.disjoint (names [value v]) shared)) visible in
    let named = VarSet.elements (VarSet.union related (VarSet.union in_branches in_scope)) in
    (* The answer can give one name to the indices of two arms, which equates
       them only if one arm is inside the other or an index of neither has the
       name too. *)
    let apart = List.fold_left (fun apart x ->
        let users = List.filter (fun v -> VarSet.mem x (fvs_typ (value v))) named in
        let arm v = match arms v with [under, _] -> Some under | _ -> None in
        if List.exists (fun v -> arm v = None) users then apart else
          let nested v w = match arm v, arm w with
            | Some p, Some q -> inside p q || inside q p
            | _ -> true in
          let groups = List.fold_left (fun groups v ->
              let near, far = List.partition (List.exists (nested v)) groups in
              (v :: List.concat near) :: far) [] users in
          List.fold_left (fun apart group ->
              let _, renaming = freshening [x] in
              List.map (fun v -> v, renaming) group @ apart) apart groups)
        [] (VarSet.elements shared) in
    let value v = List.fold_left (fun t (w, renaming) ->
        if v = w then hvsubst_typ renaming t else t) (value v) apart in
    let stated = index_atoms (List.map (fun v ->
        Eqty (TVar v, value v, dummy_loc)) named) in
    let numeric, symbolic = List.partition (function
        | Terms.A (Num_atom _) -> true | _ -> false) stated in
    let defs, rest =
      separate_subst ~bvs:(VarSet.diff (fvs_formula stated) visible) ~apply:true q numeric in
    let _, symbolic = separate_subst ~keep:visible ~apply:true q symbolic in
    let rest = symbolic @ rest in
    (* An index that only one arm mentions means nothing elsewhere, so it can
       have the value everywhere that the arm's equations assert. *)
    let defined ~except w = match arms w with
      | [under, _] ->
        let equations = List.filter (function
            | Terms.A (Num_atom (NumDefs.Eq _)) -> true
            | _ -> false)
            (List.concat_map (fun (outer, _, conclusion, _) ->
                 if inside outer under then conclusion else []) clauses) in
        let own = VarSet.filter (fun w -> w <> except
            && List.map fst (arms w) = [under]) (fvs_formula equations) in
        let keep = VarSet.diff (fvs_formula equations) own in
        let q = {empty_q with cmp_v = guard_scope_order (fun v ->
            if VarSet.mem v own then 1 else 0)} in
        (match separate_subst ~keep ~bvs:own ~apply:true q equations with
         | defs, _ -> index_atoms (to_formula defs)
         | exception (Contradiction _ | NumDefs.Coefficient_overflow _) -> [])
      | _ -> [] in
    (* The answer has to be right about such an index only where the arm's
       premise holds. *)
    let right v =
      match VarMap.find_opt v defs with
      | None -> true
      | Some (t, loc) ->
        let pick = index_atoms [Eqty (TVar v, t, loc)] in
        let others = List.concat_map (defined ~except:v)
            (VarSet.elements (VarSet.remove v (fvs_formula pick))) in
        List.for_all (fun (_, premise) ->
            follows ~given:(premise @ others) pick)
          (match arms v with [] -> [[], []] | arms -> arms) in
    List.exists unplaced results
    || not (follows ~given:[] rest && List.for_all right named)
  with NoAnswer _ | NumLogic.Projection_limit _ | NumLogic.Nonlinear_elimination
     | NumDefs.Coefficient_overflow _ -> true

(* What holds in a part of a constraint, and the matches there. The arms of a
   match have their premises. *)
type arm_facts = {
  mutable af_facts : formula;
  af_matches : (var_name * (formula * arm_facts) list) list;  (* With their values. *)
}

(* The matches of [cn] whose arms are all known. A match has its arms in one place
   of the constraint. An arm without a premise says there what its value is, so
   the arms with a premise are all of them only where nothing else mentions the
   value. An arm that is a hole says nothing, so the value must not have the type
   of a hole either ([holes]). *)
let rec arm_facts ?(guarded = false) ~plain ~holes cn =
  let facts = ref [] and matches = ref [] in
  (* With [guarded], a comparison can be the guard of the arm that [cn] is. Where
     the guard fails, a value goes on to a later arm. *)
  let rec collect ?(guarded = false) = function
    | A phi -> facts := phi @ !facts
    | Ex (vs, And (A [Eqty (Fun (TVar scrutinee, TVar value), _, _) as link] :: arms))
      when VarSet.mem scrutinee vs && VarSet.mem value vs ->
      let arms, rest = List.partition_map (fun cn -> match arm cn with
          | Some arm -> Either.Left arm | None -> Right cn) arms in
      if arms <> [] && not (VarSet.mem value holes) && not (List.exists (fun cn ->
          List.exists (fun (_, a) -> VarSet.mem value (fvs_atom a))
            (positioned_atoms ~lets:(ref VarSet.empty) [] cn)) rest)
      then matches := (value, List.map (fun (prem, cn) ->
          prem, arm_facts ~guarded:true ~plain ~holes cn) arms) :: !matches;
      facts := link :: !facts;
      List.iter collect rest
    | And cns -> List.iter (collect ~guarded) cns
    | Ex (_, cn) | All (_, cn) -> collect ~guarded cn
    | Impl (prem, cn) when guarded && comparisons_only prem ->
      facts := prem @ !facts; collect cn
    | Impl (prem, cn) -> if stated_premises prem = [] then collect cn
    | Or _ as cn ->
      (match ordinary_let cn, let_opening cn, cn with
       | Some (_, c_cn, link, cn), _, _ -> collect (A link); collect c_cn; collect cn
       | None, Some (rhs, _, _, _), Or (_, (_, c_cn, link, _) :: _, cn) when plain rhs ->
         collect (A link); collect c_cn; collect cn
       | _ -> ())
    | ArmCheck _ | RigidInhab _ -> ()
  and arm = function
    | Ex (_, cn) | All (_, cn) -> arm cn
    | Impl (prem, cn) when stated_premises prem <> [] -> Some (prem, cn)
    | _ -> None in
  collect ~guarded cn;
  {af_facts = !facts; af_matches = !matches}

let rec match_values {af_matches; _} = List.concat_map (fun (value, arms) ->
    value :: List.concat_map (fun (_, arm) -> match_values arm) arms) af_matches

(* Those of [claims] that hold in [part], where [around] holds and [index_atoms]
   reads the equations and bounds of indices. The value of a match has the index
   that all its arms give it, also where each arm fixes a type, which leaves no
   other case to a proof about indices. What one match gives, [part] keeps for the
   others. *)
let rec claims_that_hold ~index_atoms ~around claims part =
  let facts = part.af_facts @ around in
  if List.exists (function CFalse _ -> true | _ -> false) facts then claims else
    let held, rest = match Contract.unimplied_checked (index_atoms facts) claims with
      | Contract.Unimplied rest -> List.partition (fun a -> not (List.mem a rest)) claims
      | Contract.Unsat_premise -> claims, []
      | Contract.Limit _ -> [], claims in
    let given = if rest = [] then [] else List.concat_map (fun (_, arms) ->
        List.fold_left (fun claims (prem, arm) ->
            let held = claims_that_hold ~index_atoms ~around:(prem @ facts) rest arm in
            List.filter (fun a -> List.mem a held) claims) rest arms) part.af_matches in
    if given = [] then held else begin
      part.af_facts <- List.sort_uniq compare given @ part.af_facts;
      held @ claims_that_hold ~index_atoms ~around rest part
    end

(* The answer [sb] with a variable in place of each index that it picks for the
   types [locals] of the variables in scope (#1490), or [None] if it picks none.
   An index stays where the constraint proves what the answer says of it: the
   number that it is, or how it depends on the indices before it. [matches] adds
   what the arms of a match prove together. An index that only one arm mentions is
   what the arm's equations make of it. Where a limit of the solvers leaves this
   open, the answer stays as it is. The function gives a type that then changes. *)
let without_picks ~binders ~matches atoms sb ~given ~locals =
  let results = List.map (fun v -> TVar v) (match_values matches) in
  let cnj_typ, answer_typ, read =
    read_indices ~partial:true ~binders ~results atoms sb ~given ~locals in
  let scope = TCons (CNam "Tuple", locals) in
  try
    let {ix_sb; ix_visible = visible; ix_atoms = index_atoms; ix_stated = stated;
         ix_known = known; ix_follows = follows; _} = read (subst_typ cnj_typ scope, answer_typ scope) in
    let holding claims = claims_that_hold ~index_atoms ~around:(Lazy.force known) claims matches in
    let over sb sb' = VarMap.union (fun _ t _ -> Some t) sb sb' in
    (* An index that the reading has only in a sum gets its value from the sum. *)
    let ix_sb =
      let answers = List.map answer_typ locals in
      let known = fvs_typs answers in
      let sums = List.filter (function Terms.A (Num_atom _) -> true | _ -> false)
          (index_atoms (List.map2 (fun t answer ->
               Eqty (subst_typ ix_sb (subst_typ cnj_typ t), answer, dummy_loc)) locals answers)) in
      let q = {empty_q with cmp_v = guard_scope_order (fun v ->
          if VarSet.mem v known then 0 else 1)} in
      let defs, _ = separate_subst ~keep:known
          ~bvs:(VarSet.diff (fvs_formula sums) known) ~apply:true q sums in
      over ix_sb (VarMap.filter (fun v _ -> not (VarSet.mem v known)) defs) in
    let value v = subst_typ ix_sb (TVar v) in
    (* What the answer says of the indices [vs], without its own names. *)
    let relations vs =
      let stated = index_atoms (List.map (fun v -> Eqty (TVar v, value v, dummy_loc)) vs) in
      let private_set = VarSet.diff (fvs_formula stated) (vars_of_list vs) in
      let private_set, stated = Contract.elim_linear_private ~private_set stated in
      snd (Contract.elim_direct_ord_lat ~private_set stated) in
    let follows phi =
      let held = holding phi in
      List.for_all (fun a -> List.mem a held || follows ~given:[] [a]) phi in
    (* What one match gives its value, another can need. *)
    let values = VarSet.filter is_index (fvs_typs (List.map (subst_typ cnj_typ) results)) in
    let indices = VarSet.elements (VarSet.union visible values) in
    ignore (holding (List.sort_uniq compare (List.concat_map (fun v ->
        relations [v] @ if not (VarSet.mem v values) then [] else
          List.concat_map (fun w -> if v = w then [] else relations [v; w]) indices) indices)));
    if follows (relations (VarSet.elements visible)) then None else
      (* The index atoms, each with the arm where it holds. A premise holds
         beneath the ones around it. *)
      let stated_in = List.concat_map (fun (under, conclusion) ->
          let rec premises = function
            | [] -> []
            | (_, a) :: outer as under -> (under, index_atoms [a]) :: premises outer in
          (under, conclusion) :: premises under) stated in
      let arms = List.fold_left (fun arms (under, phi) ->
          VarSet.fold (fun v ->
              VarMap.update v (fun known ->
                  Some (add_outermost Fun.id under (Option.value known ~default:[]))))
            (fvs_formula phi) arms) VarMap.empty stated_in in
      (* What the equations of the arm [under] make of its [own] indices. *)
      let defined under own =
        let equations = List.filter (function
            | Terms.A (Num_atom (NumDefs.Eq _) | Order_atom (OrderDefs.Eq _)
                      | Lattice_atom (LatticeDefs.Eq _)) -> true
            | _ -> false) (List.concat_map (fun (outer, phi) ->
                if inside outer under then phi else []) stated_in) in
        let keep = VarSet.diff (fvs_formula equations) own in
        let q = {empty_q with cmp_v = guard_scope_order (fun v ->
            if VarSet.mem v own then 1 else 0)} in
        match separate_subst ~keep ~bvs:own ~apply:true q equations with
        | defs, _ -> VarMap.filter (fun v _ -> VarSet.mem v own) defs
        | exception (Contradiction _ | NumDefs.Coefficient_overflow _) -> VarMap.empty in
      let private_to under = VarSet.filter (fun v ->
          not (VarSet.mem v visible)) (VarMap.fold (fun v arms vs ->
          if arms = [under] then VarSet.add v vs else vs) arms VarSet.empty) in
      let nested = List.sort (fun a b -> compare (List.length a) (List.length b))
          (List.sort_uniq compare (VarMap.fold (fun _ arms all -> match arms with
               | [under] -> under :: all | _ -> all) arms [])) in
      let own = List.fold_left (fun own under ->
          let defs = defined under (private_to under) in
          VarMap.fold (fun v (t, loc) own ->
              VarMap.add v (subst_typ own t, loc) own) defs own) VarMap.empty nested in
      (* What several arms mention, and what no equation defines. *)
      let open_indices = VarSet.union visible (VarMap.fold (fun v _ vs ->
          if VarMap.mem v own then vs else VarSet.add v vs) arms VarSet.empty) in
      (* An index that gives the answer its name keeps it. *)
      let named, others = List.partition (fun v -> value v = TVar v)
          (VarSet.elements open_indices) in
      let _, freed = List.fold_left (fun (kept, freed) v ->
          if follows (relations (v :: kept)) then v :: kept, freed
          else kept, VarMap.add v (TVar (freshen_var v), dummy_loc) freed)
          ([], VarMap.empty) (named @ others) in
      let opened = over freed ix_sb in
      let opened = over (VarMap.map (fun (t, loc) -> subst_typ opened t, loc) own) opened in
      (* The answer's type [t] with the indices of [read], its reading here. *)
      let rec reread read t = match read, t with
        | _ when typ_sort t <> Type_sort -> subst_typ opened read
        | Fun (a1, r1), Fun (a2, r2) -> Fun (reread a1 a2, reread r1 r2)
        | TCons (c1, ts1), TCons (c2, ts2)
          when c1 = c2 && List.compare_lengths ts1 ts2 = 0 ->
          TCons (c1, List.map2 reread ts1 ts2)
        | _ -> t in
      let open_typ t =
        let read = subst_typ cnj_typ t in
        let t = subst_typ opened read in
        if t = subst_typ ix_sb read then None else Some t in
      Some (VarMap.mapi (fun v (t, loc) -> reread (subst_typ cnj_typ (TVar v)) t, loc) sb,
            open_typ)
  with Contradiction _ | NoAnswer _ | NumLogic.Projection_limit _
     | NumLogic.Nonlinear_elimination | NumDefs.Coefficient_overflow _ -> None

(* [atoms] as they read when each arm of the matches [packed] has a type of its
   own (#1254). Inference first gives such a match one package, so its arms have
   one type. If that fails, [branch_packages] gives each arm a package, and the
   arms can then have different types. So an equation between two arms' types is
   no requirement of the program. Each atom gets its own copy of the results
   that it mentions, which can only prove less than one copy for each arm.
   [copied] receives each copy with the variable it stands for, and whether the
   atom says what an arm returns. The equation that types the match itself does
   not. *)
let separate_arms packed ~copied a =
  let results = vars_of_list (List.map snd packed) in
  let vs = VarSet.elements (VarSet.inter results (fvs_atom a)) in
  if vs = [] then a else
    let of_arm = match a with
      | Eqty (Fun (TVar x, TVar res), _, _) -> not (List.mem (x, res) packed)
      | Eqty _ | PredVarU _ -> true
      | _ -> false in
    let ws, renaming = freshening vs in
    List.iter2 (copied ~of_arm) vs ws;
    List.hd (hvsubst_formula renaming [a])

(* Whether the answer [sb] chose a number for an index of [ty] or of the
   comparisons in [facts]. An index whose value the equations imply is not
   open. The equations are those of [facts] and the ones that [atoms] assert
   under no premise, since another arm of a [match] can contradict them. *)
let chooses_index atoms sb ty facts =
  let equation = function Eqty _ -> true | _ -> false in
  let equations = List.filter equation facts
    @ List.filter_map (function
        | Asserted under, a when equation a && stated_premises under = [] -> Some a
        | _ -> None) atoms in
  match unify ~use_quants:false empty_q equations with
  | exception (Contradiction _ | NoAnswer _) -> true
  | sep ->
    let compared = List.filter (function Terms.A (Num_atom _) -> true | _ -> false) facts in
    let values = VarSet.fold (fun v acc -> match VarMap.find_opt v sb with
        | Some (t, loc) when var_sort v = Int_sort && VarSet.is_empty (fvs_typ t) ->
          index_equations loc acc (TVar v, t)
        | _ -> acc)
        (VarSet.union (fvs_typ (subst_typ sep.cnj_typ ty)) (fvs_formula compared)) [] in
    match Contract.unimplied_checked (sep_formula sep) values with
    | Contract.Unimplied chosen -> chosen <> []
    | Contract.Unsat_premise | Contract.Limit _ -> true

(* How many type constructors and variables [admits_scope] visits through its
   [children] for one hole, as it tries its fillings. No hole of the examples,
   the test suite or the generated programs needs more than 32,000, apart from
   the test of this limit. *)
let scope_types_limit = 1_000_000

(* How many bounds, and how many bounds and equations of arms, [admits_scope]
   copies from a definition to a call. A chain of definitions that each call the
   last one twice can double them. Leaving some out can only miss a
   contradiction. *)
let called_limit = 256

let join_statements limit statements =
  let rec join left = function
    | (key, (eqs, asks)) :: (key', (eqs', asks')) :: rest when key = key' ->
      join left ((key, (List.take left (List.sort_uniq compare (eqs @ eqs')),
                        List.take left (List.sort_uniq compare (asks @ asks')))) :: rest)
    | (key, (eqs, asks)) :: rest when left > 0 ->
      let eqs = List.take left (List.sort_uniq compare eqs) in
      let left = left - List.length eqs in
      let asks = List.take left (List.sort_uniq compare asks) in
      (key, (eqs, asks)) :: join (left - List.length asks) rest
    | _ -> [] in
  join limit (List.stable_sort (fun (a, _) (b, _) -> compare a b) statements)

(* The equations between a filling and its uses have no solution. *)
exception No_common_type

(* What [admits_scope] knows of an arm, or of an arm that a call reaches in the
   definition that it calls. *)
type scope_arm = {
  sa_under : formula;  (* The premises around the arm, or around the call. *)
  sa_facts : formula;  (* The premises of the called definition's arm. *)
  sa_packages : formula;
  (* What the called definition knows there of packages that can be empty. No
     call has to prove it, but the arm is not reached where it is false. *)
  sa_own : (typ * typ) list;  (* The equations that hold there alone. *)
  sa_call : (typ * typ) list;  (* Those that give the inputs of the call. *)
  sa_asks : formula;  (* The bounds that the called definition asserts there. *)
  sa_certain : bool;
  (* Whether some value must reach the arm. Otherwise the arm counts only where
     the call proves [sa_facts]. *)
  sa_optional : bool;
  (* Whether a [let] around the arm opens a package that can be empty, so that
     the arm need not be reached. *)
  sa_openings : (VarSet.t * VarSet.t Lazy.t) list;
  (* The indices that each pattern or [let] around the arm gets from a value,
     with the variables that occur outside it. *)
}

(* An arm that does not fit, unless the package that it lies beneath is empty. *)
type empty_package = {
  em_under : formula;  (* The premises around the package. *)
  em_packages : formula;  (* [sa_packages] of the arm. *)
  em_facts : formula;  (* What the arm knows. *)
  (* What holds around the package, as in {!type:scope_arm}. *)
  em_own : (typ * typ) list;
  em_asks : formula;
}

(* The variables that [cn] binds or mentions outside the parts that [skipped]
   holds of. The inhabitation check of a scheme repeats its precondition outside
   the scheme's binder, so it does not count. *)
let rec outside skipped cn =
  if skipped cn then VarSet.empty else match cn with
    | All (vs, cn) | Ex (vs, cn) -> VarSet.union vs (outside skipped cn)
    | A phi -> fvs_formula phi
    | And cns -> List.fold_left (fun vs cn ->
        VarSet.union vs (outside skipped cn)) VarSet.empty cns
    | Impl (prem, cn) -> VarSet.union (fvs_formula prem) (outside skipped cn)
    | Or (b, disjs, cn) ->
      List.fold_left (fun vs (bs, c_cn, entered, _) ->
          VarSet.union vs (VarSet.union bs
              (VarSet.union (fvs_formula entered) (outside skipped c_cn))))
        (VarSet.add b (outside skipped cn)) disjs
    | ArmCheck _ | RigidInhab _ -> VarSet.empty

(* The same for all that lies outside the binder of [v]. *)
let outside_scheme_of v = outside (function
    | All (vs, _) -> VarSet.mem v vs
    | _ -> false)

(* [h] for one more reading, which does not change what the first one found. *)
let copy_observation h =
  {h with hole_requires = ref !(h.hole_requires);
          hole_arm_requires = ref !(h.hole_arm_requires);
          hole_let_bodies = ref !(h.hole_let_bodies);
          hole_recursive_use = ref !(h.hole_recursive_use);
          hole_obs_unavailable = ref !(h.hole_obs_unavailable);
          hole_unproved = ref !(h.hole_unproved)}

(* [rigid_params] holds the variables of the item's written schemes, at any
   depth. [own_chi] is the predicate of the item's own definition.
   [packed_matches] says that a package of the item holds the result of a whole
   match, and that inference would retry with a package in each branch
   ([branch_packages]). The constraint gives all branches one type, while a
   filling can give them different types. So no report then reads the packages
   that the item infers, and [separate_arms] says what the constraint still proves.
   [hole_goals] has the types of all the item's holes, also those not in
   [observations]. *)
let rec hole_reports ?first ~hole_goals ?guard_solver ?(open_guard_inputs = false)
    ?(solved_packages = []) ?packed_matches ?(recursive = false) ?own_chi ?own_typ ~item_cn
    ?(rigid_params = VarSet.empty)
    ?(pure_accessors = lazy Strings.empty)
    ~top_elim ~item ~scheme ~written ~rigid_top ~constructors q sb chi_sb nice_sb observations =
  (* The reports by another answer, where [first] is the report by this one. *)
  let read_again ~first sb chi_sb = hole_reports ~first ~hole_goals ?guard_solver ~open_guard_inputs
      ~solved_packages ?packed_matches ~recursive ?own_chi ?own_typ ~item_cn ~rigid_params
      ~pure_accessors ~top_elim ~item ~scheme ~written ~rigid_top ~constructors
      q sb chi_sb nice_sb in
  let unread = List.map copy_observation observations in
  let guard_solver = Option.map tuple_solver_indices guard_solver in
  let packs_match = packed_matches <> None in
  (* Whether the reports state what the program asks of the caller's indices
     beyond the uses that the graph reads (#1383). A guard hole can have such a
     requirement as its guard. Another hole can remove one, so this is for one hole
     at a time, and [reports_beside_holes] leaves out what the others can remove. *)
  let states_callers = match observations with
    | [h] -> h.hole_guard = None
    | _ -> false in
  (* Display substitutions run in three stages:
     1. provisional naming ([nice_sb]);
     2. published eliminations ([top_elim]), keeping products factored when a
        displayed coefficient cannot fit in an OCaml [int];
     3. report-local naming ([rename] via [nice_ans], then local polymorphic
        binders). *)
  let scale_num n d = NumDefs.mul (NumDefs.Cst (n, d)) in
  (* [solved_packages] goes by the predicate of a package, not by its type. *)
  let package_arity id = Option.bind (Hashtbl.find_opt ex_type_chi id) (fun i ->
      Option.map (fun (_, _, _, _, params) -> List.length params)
        (List.assoc_opt i solved_packages)) in
  let name_typ t =
    spread_package_indices package_arity (subst_typ ~scale_num top_elim (hvsubst_typ nice_sb t)) in
  let name_formula phi =
    subst_formula ~scale_num top_elim (hvsubst_formula nice_sb phi) in
  (* Derive a local [let rec] scheme from its predicate solution in the raw
     inference-variable space, mirroring [annotate_expr_with_scopes] without
     naming it early, so free variables stay in the hole's scope (#470). *)
  let local_chi phi = List.find_map (function
      | PredVarU (i, _, _) -> Some i
      | _ -> None) phi in
  let raw_local_scheme chi_id =
    let vs_raw, phi_raw =
      match List.assoc_opt chi_id chi_sb with
      | Some ans -> ans
      | None -> [], [] in
    (* Freshen bound variables before [separate_subst] so they stay disjoint
       from [sb], [typ_sb], [nice_sb] and outer free variables, and have
       [q.uni_v = false] as [nice_ans] gives them during annotation. *)
    let vs_fresh, renaming = freshening vs_raw in
    let phi_fresh = hvsubst_formula renaming phi_raw in
    let bvs = vars_of_list vs_fresh in
    let q_local = {
      q with
      cmp_v = (fun v1 v2 ->
          if v1 = v2 then Same_params
          else if v1 = delta then Right_of
          else if v2 = delta then Left_of
          else
            let b1 = VarSet.mem v1 bvs and b2 = VarSet.mem v2 bvs in
            if b1 <> b2 then (if b1 then Right_of else Left_of)
            else q.cmp_v v1 v2);
    } in
    let local_sb, phi = separate_subst ~bvs ~apply:true q_local phi_fresh in
    let res, fresh = match VarMap.find_opt delta local_sb with
      | Some (res, _) -> res, []
      | None -> let a = fresh_typ_var () in TVar a, [a] in
    let vs = VarSet.inter
        (VarSet.union (fvs_formula phi) (fvs_typ res))
        (vars_of_list (fresh @ vs_fresh)) in
    VarSet.elements vs, phi, res in
  let solved_package i = match List.assoc_opt i solved_packages with
    | Some (vs, phi, [res], _, params)
      when not (List.exists (function PredVarB _ -> true | _ -> false) phi) ->
      Some (vs, phi, res, params)
    | _ -> None in
  (* [generalized] collects the copies of a predicate solution's own
     variables, which a local scheme quantifies. *)
  let solution_at ~generalized i t =
    Option.map (fun (vs, phi) ->
        let fresh, renaming = freshening vs in
        generalized := add_vars fresh !generalized;
        sb_phi_unary t (hvsubst_formula renaming phi)) (List.assoc_opt i chi_sb) in
  let inst_pred ?(generalized = ref VarSet.empty) = function
    | PredVarU (i, t, _) -> Option.value ~default:[] (solution_at ~generalized i t)
    | PredVarB (i, t1, t2, loc) ->
      (* The postcondition of a package the definition itself infers. *)
      (match List.assoc_opt i chi_sb, solved_package i with
       | Some (vs, phi), _ ->
         let _, renaming = freshening vs in
         (try sb_phi_binary t1 t2 (hvsubst_formula renaming phi)
          with Assert_failure _ -> [])
       | None, Some package ->
         let fresh, phi = package_instance package t1 t2 loc in
         generalized := add_vars fresh !generalized;
         phi
       | None, None -> [])
    | (Eqty _ | Terms.A _ | CFalse _) as atom -> [atom]
    | NotEx _ | RetType _ -> [] in
  let resolve ?generalized phi =
    tuple_package_indices (concat_map (inst_pred ?generalized) (subst_formula sb phi)) in
  let observed = function
    | Evaluated cn -> shallow_atoms [] cn
    | Entered_let (cn, rhs, plain, packages) ->
      (* As [guard_context] does: the answer says which way the [let] was
         entered, by a plain binding or by opening a package. *)
      let entered = match subst_typ sb rhs with
        | TCons ((Extype _ as tag), _) when List.mem_assoc tag packages ->
          List.assoc tag packages
        | _ -> [plain] in
      shallow_atoms entered cn
    | Rigid _ | Local_precond _ -> [] in
  (* A rigid local's arrow can stay under its precondition and never
     reach the outer substitution. The lambda's type equation recovers
     its argument and result from that arrow, so a split under a curried
     argument sees its scrutinee's written type (#965). *)
  let observed_with_links o = match Lazy.force o with
    | Local_precond ((Eqty _ as link), _) -> [link]
    | obs -> observed obs in
  let nice_names = VarMap.fold (fun v _ acc -> VarSet.add v acc) nice_sb VarSet.empty in
  let _, sch_phi, sch_ty = scheme in
  let scheme_names = VarSet.union (fvs_formula sch_phi) (fvs_typ sch_ty) in
  (* A rigid answer keeps its written names, so [nice_sb] has no keys
     for them. They stay in scope even when no pattern binds the input. *)
  let body_names = if rigid_top then VarSet.union nice_names scheme_names else nice_names in
  (* The variables of the written signatures around the hole, which no filling
     can specialize. *)
  let rigid_around h = List.fold_left (fun acc o -> match Lazy.force o with
      | Rigid {vars; flexible = false} -> VarSet.union vars acc
      | _ -> acc) (if rigid_top then body_names else VarSet.empty) h.hole_scope in
  let numeric phi = map_some (function Terms.A (Num_atom a) -> Some a | _ -> None) phi in
  let others phi = List.filter (function Terms.A (Num_atom _) | Eqty _ -> false | _ -> true) phi in
  (* Prefer keeping outer/scheme variables over fresh constructor variables
     when unifying polymorphic type equations in a split arm. *)
  let make_arm_q fresh_vars =
    if VarSet.is_empty fresh_vars then empty_q
    else
      { empty_q with cmp_v = fun v1 v2 ->
          let f1 = VarSet.mem v1 fresh_vars and f2 = VarSet.mem v2 fresh_vars in
          if f1 = f2 then
            let n1 = VarSet.mem v1 nice_names and n2 = VarSet.mem v2 nice_names in
            if n1 <> n2 then (if n1 then Left_of else Right_of)
            else empty_q.cmp_v v1 v2
          else if f1 then Right_of else Left_of } in
  let refused loc msg =
    {Holes.loc; item; item_scheme = Some scheme;
     status = Holes.Unavailable msg; goal = None;
     any_type = false; given = []; requires = []; conditional = []; incomplete = None;
     bindings = []; split = None; guard = None; proposals = lazy []} in
  (* What refuses one report and leaves the others. *)
  let refuses = function
    | Contradiction _ | NoAnswer _ | Report_toplevel _
    | NumDefs.Projection_limit NumDefs.Expansion | Not_found
    | NumDefs.Coefficient_overflow _ | Failure _ | Invalid_argument _ -> true
    | _ -> false in
  let try_report loc f =
    try f () with exn when refuses exn -> refused loc (Printexc.to_string exn) in
  let drop_reflexive phi =
    List.filter (function
        | Terms.A (Num_atom (NumDefs.Eq (t1, t2, _))) -> norm_num_term t1 <> norm_num_term t2
        | Terms.A (Order_atom (OrderDefs.Eq (t1, t2, _))) -> t1 <> t2
        | Terms.A (Lattice_atom (LatticeDefs.Eq (t1, t2, _))) -> t1 <> t2
        | Eqty (t1, t2, _) -> t1 <> t2
        | _ -> true) (List.map norm_num_atom phi) in
  let unimplied ?max_rows given requires =
    if requires = [] then []
    else
      let state = NumLogic.satisfiable_exn ?max_rows (numeric given) in
      List.filter (function
          | Terms.A (Num_atom a) -> not (NumLogic.implies_cnj ?max_rows state [a])
          | atom ->
            let plain = replace_loc_atom dummy_loc in
            not (List.exists (fun g -> plain g = plain atom) given)) requires in
  (* Replace the variables that [hidden] selects by the equations of [num]
     where they have coefficient 1 or -1. Returns the function that applies
     the definitions to a formula, and the remaining atoms. *)
  let define_away hidden num =
    let defines = function
      | Terms.A (Num_atom (NumDefs.Eq (t1, t2, _))) ->
        (match linear_of_term (NumDefs.Add [t1; NumDefs.scale_term (-1) 1 t2]) with
         | None -> None
         | Some (vars, cst) ->
           List.find_map (fun (v, c) ->
               if not (hidden v) || not (Num.eq_num (Num.abs_num c) (Num.num_of_int 1)) then None
               else
                 let rest = List.remove_assoc v vars in
                 let scale x = Num.div_num (Num.minus_num x) c in
                 let rest = List.map (fun (w, d) -> w, scale d) rest and cst = scale cst in
                 (* An integer variable is replaced only by an integral
                    term, or its integrality would be lost. *)
                 if var_sort v <> Num_sort &&
                    not (Num.is_integer_num cst &&
                         List.for_all (fun (w, d) -> var_sort w <> Num_sort &&
                                                     Num.is_integer_num d) rest)
                 then None
                 else try Some (v, term_of_linear (rest, cst))
                   with NumDefs.Coefficient_overflow _ -> None) vars)
      | _ -> None in
    let rec go defs num =
      match List.find_map (fun a -> Option.map (fun d -> a, d) (defines a)) num with
      | None -> defs, num
      | Some (atom, (v, t)) ->
        let def = VarMap.singleton v (num_term t, dummy_loc) in
        go (def :: defs) (subst_formula def (List.filter (( != ) atom) num)) in
    let defs, num = go [] num in
    (* Combining like terms at each step keeps a chain of definitions small. *)
    (fun phi -> List.fold_right (fun def phi ->
         List.map norm_num_atom (subst_formula def phi)) defs phi), num in
  (* Decide what the arms of a choice require of the hole (#1032). An arm
     whose premise already holds binds the hole as straight-line code does.
     Elsewhere the hole must satisfy an implication. It is dropped when the
     premise proves the conclusion, and is returned beside the plain
     requirements otherwise (#1101). Under [when u <= 10 -> positive x], for
     instance, [x] may be [10 - u]. An implication on the caller's indices
     alone is returned too, since a filling can ask them for the opposite
     (#1364). It is dropped, and does not refuse the hole, where the hole is a
     guard, or where the arm must not run and no plain requirement says so. The
     comparisons that a report suggests for a guard have only operands that the
     facts justify, so they cannot break it.
     An [assert false] arm requires its premise to fail. That is a plain
     requirement where the facts leave one integer comparison of the premise,
     also on the caller's indices for a hole read alone (#1383).
     The negation of more is a disjunction, which no report states.
     [None] refuses the hole: the premise is unknown, the hole decides whether
     such an arm runs in a way that is not stated, or the implication is not
     between index facts on variables that the report shows. [on_settled] takes
     each implication on the caller's indices that is dropped.
     [on_negated] is called for each premise that the hole must falsify. *)
  let settle_arm_requires ?max_rows h given_sep ?(on_settled = ignore)
      ?(on_negated = ignore) requires groups =
    let exception Unstated in
    let contradiction = function CFalse _ -> true | _ -> false in
    (* The equations on types come back apart, as a substitution. *)
    let extend ?(binders = VarSet.empty) typ_sb phi =
      let sep = unify ~use_quants:false (make_arm_q binders) (subst_formula typ_sb phi) in
      let typ_sb = update_sb ~more_sb:sep.cnj_typ typ_sb in
      typ_sb, sep.cnj_typ, subst_formula typ_sb (sep_formula sep @ others phi) in
    let type_equations selected typ =
      VarMap.fold (fun v (t, loc) acc ->
          if selected v then Eqty (TVar v, t, loc) :: acc else acc) typ [] in
    let local_types typ_sb = fvs_typs (List.filter_map (function
        | _, ([], _, ty) -> Some (subst_typ typ_sb (subst_typ sb ty))
        | _ -> None) h.hole_gamma) in
    let goal_vars typ_sb = fvs_typ (subst_typ typ_sb (subst_typ sb h.hole_goal)) in
    let entry requires =
      let typ_sb, _, required = extend given_sep.cnj_typ requires in
      typ_sb, subst_formula typ_sb (sep_formula given_sep) @ required in
    let unproved facts phi =
      try unimplied ?max_rows facts phi with Contradiction _ -> [] in
    (* What [r]'s premise says once its patterns' variables are defined away,
       with the substitution that defines them. [None] if the arm cannot run.
       An equation on the type of an outer variable selects the arm too. *)
    let premise_of (typ_sb, _) r phi =
      match extend ~binders:r.ar_binders typ_sb phi with
      | exception Contradiction _ -> None
      | typ_sb, typ, assumed ->
        let in_pattern v = VarSet.mem v r.ar_binders in
        let defs, num = define_away in_pattern
            (List.map (fun a -> Terms.A (Num_atom a)) (numeric assumed)) in
        let refined = defs (type_equations (fun v -> not (in_pattern v)) typ) in
        Some (typ_sb, typ, defs, refined,
              drop_reflexive (num @ defs (others assumed))) in
    let names = if h.hole_in_body then body_names else nice_names in
    let visible typ_sb =
      let goal_vs = goal_vars typ_sb and local_vs = local_types typ_sb in
      (fun v -> VarSet.mem v goal_vs || VarSet.mem v local_vs || VarSet.mem v names),
      (* The hole can meet an implication by falsifying its premise, so the
         conclusion alone does not tell. Only an index that was in scope at
         the hole is sure not to follow from its value. *)
      VarSet.diff local_vs goal_vs in
    let split phi =
      List.map (fun a -> Terms.A (Num_atom a)) (numeric phi), others phi in
    (* What the premise adds to the facts, over the variables shown. *)
    let shown_premise in_scope facts assumed =
      let context, _ =
        define_away (fun v -> not (in_scope v)) (fst (split facts)) in
      context, drop_reflexive (context (unproved facts assumed)) in
    let negated typ_sb facts assumed =
      let in_scope, settled = visible typ_sb in
      match shown_premise in_scope facts assumed with
      | _, [a] when h.hole_guard = None && VarSet.for_all in_scope (fvs_atom a)
                 && (states_callers || not (VarSet.subset (fvs_atom a) settled)) ->
        Option.map (fun c ->
            let bound = [Terms.A (Num_atom c)] in
            if unproved facts bound = [] then [] else begin
              if not (VarSet.subset (fvs_atom a) settled) then on_negated ();
              bound
            end)
          (integer_complement a)
      | _ -> None in
    let holds (_, facts as entry) r =
      match r.ar_premise with
      | None -> None
      | Some phi ->
        let dead = List.exists contradiction r.ar_atoms in
        match premise_of entry r phi with
        | Some (_, typ, defs, [], assumed) when unproved facts assumed = [] ->
          if dead then raise Unstated;
          Some (defs (subst_formula typ r.ar_atoms))
        | Some (typ_sb, _, _, [], assumed) when dead -> negated typ_sb facts assumed
        | _ -> None in
    let rec bind requires pending =
      let entry = entry requires in
      let held, pending' = List.partition_map (fun r ->
          match holds entry r with
          | Some atoms -> Either.Left (r.ar_binders, atoms)
          | None -> Either.Right r) pending in
      if held = [] then requires, pending
      else begin
        (* No other part of the program can name a pattern's variable. *)
        List.iter (fun (binders, atoms) -> if not (VarSet.is_empty binders) then
            let _, typ, left = extend (fst entry) atoms in
            let left = unproved (snd entry) (drop_reflexive left) in
            if VarMap.exists (fun v _ -> VarSet.mem v binders) typ
            || not (VarSet.disjoint binders (fvs_formula left)) then raise Unstated) held;
        bind (List.concat_map snd held @ requires) pending'
      end in
    let implication (_, facts as entry) r =
      match premise_of entry r (Option.value ~default:[] r.ar_premise) with
      | None -> None
      | Some (typ_sb, _, defs, refined, assumed) ->
        let dead, atoms = List.partition contradiction r.ar_atoms in
        let typ_sb, typ, phi = extend typ_sb (defs (subst_formula typ_sb atoms)) in
        let facts = subst_formula typ_sb facts and assumed = subst_formula typ_sb assumed in
        let in_scope, settled = visible typ_sb in
        (* A premise that the facts contradict proves the dead arm too. *)
        let rest = dead @ drop_reflexive (defs phi) in
        let rest =
          try unimplied ?max_rows (facts @ assumed) rest with Contradiction _ -> [] in
        let shapes = type_equations in_scope typ in
        let sides = fvs_formula (refined @ assumed @ shapes @ rest) in
        if rest = [] && shapes = [] then None
        else if r.ar_premise = None then raise Unstated
        else if VarSet.subset sides settled && (h.hole_guard <> None || dead <> []) then begin
          on_settled {Holes.premise = refined @ assumed; conclusion = shapes @ rest}; None
        end
        else if shapes <> [] || dead <> [] then raise Unstated
        else
          (* What the hole's context defines is replaced on both sides. The
             conclusion may define variables of its own, but the premise may
             not: its equations are conditions. *)
          let hidden v = not (in_scope v) in
          let context, premise = shown_premise in_scope facts assumed in
          let num, other = split (context rest) in
          let premise_vs = fvs_formula premise in
          let own, num = define_away
              (fun v -> hidden v && not (VarSet.mem v premise_vs)) num in
          let conclusion = drop_reflexive (num @ own other) in
          if VarSet.exists hidden (fvs_formula (premise @ conclusion)) then raise Unstated;
          (* A pattern can also fix a type of the callers. The arm's own types
             no longer show that variable. *)
          if refined <> []
          && not (states_callers
                  && VarSet.subset (fvs_formula (refined @ premise @ conclusion))
                    (VarSet.union settled (snd (visible (fst entry))))) then raise Unstated;
          if conclusion = [] then None
          else Some {Holes.premise = refined @ premise; conclusion} in
    try
      let requires, pending = bind requires groups in
      Some (requires, List.filter_map (implication (entry requires)) pending)
    with Unstated | Contradiction _ | NoAnswer _ | NumLogic.Projection_limit _ -> None in
  let report_resolved ?max_rows ?(conditional = []) h ~given ~given_sep ~requires ~extra_scrut =
    let typ_sb = given_sep.cnj_typ in
    let requires_sep = unify ~use_quants:false empty_q (subst_formula typ_sb requires) in
    let typ_sb = update_sb ~more_sb:requires_sep.cnj_typ typ_sb in
    let solve_typ t = subst_typ typ_sb (subst_typ sb t) in
    let solve_formula phi = subst_formula typ_sb (subst_formula sb phi) in
    let unique_atoms phi =
      List.rev (List.fold_left (fun acc a ->
          if List.exists (eq_atom a) acc then acc else a :: acc) [] phi) in
    let simplify_over visible phi =
      let _, num = define_away (fun v -> not (VarSet.mem v visible))
          (List.map (fun a -> Terms.A (Num_atom a))
             (numeric (subst_formula typ_sb phi))) in
      let phi = unique_atoms
          (drop_reflexive (num @ others (subst_formula typ_sb phi))) in
      (* A ground atom, such as a written lattice premise, is kept: no
         variable connects it, yet it may be what decides the hole. *)
      let kept = snd (connected (VarSet.elements visible) ([], phi)) in
      List.filter (fun a -> List.memq a kept || VarSet.is_empty (fvs_atom a)) phi in
    let binding local (name, (vs, phi0, ty0)) =
      (* A local [let rec] keeps the quantifiers of its predicate solution
         while resolving its free variables through the hole's substitutions. *)
      match local_chi phi0 with
      | Some chi_id when local ->
        let vs, phi, ty = raw_local_scheme chi_id in
        let phi = drop_reflexive (solve_formula phi) in
        let ty = solve_typ ty in
        let shown = VarSet.union (fvs_typ ty) (fvs_formula phi) in
        let vs = List.filter (fun v -> VarSet.mem v shown) vs in
        {Holes.name; scheme = vs, phi, ty; local}
      | _ ->
      (* Freshen a local scheme's own binders before resolving enclosing
         substitutions so refining a binder inside its body keeps the
         recursive binding polymorphic (#470). *)
      let vs, phi0, ty0 =
        if local && vs <> [] then
          let vs', ren = freshening vs in
          vs', hvsubst_formula ren phi0, hvsubst_typ ren ty0
        else vs, phi0, ty0 in
      let generalized = ref VarSet.empty in
      let phi = resolve ~generalized phi0 in
      let sep = unify ~use_quants:false empty_q phi in
      let ty = subst_typ sep.cnj_typ (solve_typ ty0) in
      let phi = simplify_over (fvs_typ ty) (sep_formula sep @ others phi) in
      (* A local scheme quantifies the images of its written variables and
         the variables its predicate's solution generalizes. The anchor its
         predicate holds of is not one of them: its image is the whole type,
         which may name variables of the enclosing definition. *)
      let anchors = List.fold_left (fun acc -> function
          | PredVarU (_, t, _) -> VarSet.union acc (fvs_typ t)
          | _ -> acc) VarSet.empty phi0 in
      let image v = fvs_typ (subst_typ sep.cnj_typ (solve_typ (TVar v))) in
      let written_vs = List.filter (fun v -> not (VarSet.mem v anchors)) vs in
      let outer_fvs =
        VarSet.diff (VarSet.union (fvs_typ ty0) (fvs_formula phi0)) (vars_of_list vs) in
      let outer_images =
        VarSet.fold (fun v acc -> VarSet.union acc (image v)) outer_fvs VarSet.empty in
      let images =
        VarSet.diff
          (List.fold_left (fun acc v -> VarSet.union acc (image v))
             VarSet.empty written_vs)
          outer_images in
      let shown = VarSet.union (fvs_typ ty) (fvs_formula phi) in
      let vs = VarSet.inter shown (VarSet.union images !generalized) in
      {Holes.name; scheme = VarSet.elements vs, phi, ty; local} in
    let seen = Hashtbl.create 16 in
    let fresh_name (name, _) =
      not (Hashtbl.mem seen name) && (Hashtbl.add seen name (); true) in
    let locals = List.map (binding true) (List.filter fresh_name h.hole_gamma) in
    let raw_locals = locals in
    (* Only the recursive binding of the definition itself takes the selected
       scheme; a non-recursive [let] shadowing an earlier binding of the same
       name leaves the outer binding untouched. *)
    let self_binding (_, (_, phi, _)) =
      (recursive && written)
      || List.exists (function PredVarU _ -> true | _ -> false) phi in
    (* An earlier definition keeps the scheme it was declared or committed
       with. The builtins the environment starts from are not the program's. *)
    let rec before_builtins = function
      | g when g == builtin_gamma -> []
      | b :: rest -> b :: before_builtins rest
      | [] -> [] in
    let outer_entries = List.filter fresh_name (before_builtins h.hole_outer) in
    let outer = List.map (fun ((name, sch) as b) ->
        if name = item && self_binding b then {Holes.name; scheme; local = false}
        else {Holes.name; scheme = sch; local = false})
        outer_entries in
    (* Exclude the recursive self-binding from accessor candidates so a
       recursive redefinition cannot inherit an earlier pure definition's
       certification. *)
    let raw_outer = List.filter_map (fun ((name, sch) as b) ->
        if name = item && self_binding b then None
        else Some (name, sch))
        outer_entries in
    let goal = solve_typ h.hole_goal in
    let raw_scrut = Option.map solve_typ extra_scrut in
    (* A variable of an enclosing local written scheme is rigid: the hole
       cannot choose it. *)
    let rigid = List.fold_left (fun acc o -> match Lazy.force o with
        | Rigid {vars = vs; _} -> VarSet.fold (fun v acc -> VarSet.union acc
                                      (fvs_typ (solve_typ (TVar v)))) vs acc
        | Evaluated _ | Entered_let _ | Local_precond _ -> acc) VarSet.empty h.hole_scope in
    let goal_rigid = match goal with
      | TVar v -> VarSet.mem v rigid
      | _ -> false in
    let base_visible =
      let names = if h.hole_in_body then body_names else nice_names in
      let vs = VarSet.union names (VarSet.union rigid (fvs_typ goal)) in
      match raw_scrut with
      | None -> vs
      | Some s -> VarSet.union vs (fvs_typ s) in
    let visible = List.fold_left (fun vs b ->
        VarSet.union vs (scheme_fvs b.Holes.scheme))
        base_visible locals in
    (* Eliminate the local variables that equal something visible, such as
       the index a guard operand shares with the value it measures. *)
    let simplify = simplify_over visible in
    let given = simplify (sep_formula given_sep @ others given) in
    let requires = simplify (sep_formula requires_sep @ others requires) in
    (* A requirement that the given facts already imply says nothing. *)
    let requires =
      try unimplied ?max_rows given requires
      with Contradiction _ | NoAnswer _ | NumLogic.Projection_limit _ -> requires in
    let goal = name_typ goal in
    let nice_scrut = Option.map name_typ raw_scrut in
    let nice_binding b =
      let vs, phi, ty = b.Holes.scheme in
      let bound = vars_of_list vs in
      let free sb = VarMap.filter (fun v _ -> not (VarSet.mem v bound)) sb in
      let naming = free nice_sb and elim = free top_elim in
      let phi = hvsubst_formula naming phi and ty = hvsubst_typ naming ty in
      let phi =
        if VarMap.is_empty elim then phi
        else unique_atoms (drop_reflexive (subst_formula ~scale_num elim phi)) in
      {b with Holes.scheme = vs, phi, subst_typ ~scale_num elim ty} in
    let locals = List.map nice_binding locals in
    let given = name_formula given and requires = name_formula requires in
    let given, requires =
      if VarMap.is_empty top_elim then given, requires
      else
        let given = unique_atoms (drop_reflexive given) in
        given, formula_diff (unique_atoms (drop_reflexive requires)) given in
    let map_sides f = List.map (fun {Holes.premise; conclusion} ->
        {Holes.premise = f premise; conclusion = f conclusion}) in
    let sides = List.concat_map (fun {Holes.premise; conclusion} -> premise @ conclusion) in
    let conditional = map_sides name_formula conditional in
    (* Name the free variables the answer left unnamed, such as the indices of
       pattern variables and captured local-scheme variables, away from the
       names already shown. Local polymorphic binders are named in the next
       round so they do not burn names first. *)
    let shown = List.fold_left (fun vs b -> VarSet.union vs (scheme_fvs b.Holes.scheme))
        (VarSet.union
           (match nice_scrut with None -> VarSet.empty | Some s -> fvs_typ s)
           (VarSet.union (fvs_typ goal)
              (fvs_formula (given @ requires @ sides conditional)))) locals in
    let unnamed = VarSet.elements (VarSet.filter (function VNam _ -> false | _ -> true) shown) in
    let named = VarSet.filter (function VNam _ -> true | _ -> false) shown in
    (* Index names stay apart from the names of program variables. *)
    let program_names = List.concat_map (fun b ->
        [VNam (Num_sort, b.Holes.name); VNam (Type_sort, b.Holes.name)]) locals in
    let rename, _ = nice_ans
        ~fvs:(add_vars (unnamed @ program_names)
                (VarSet.union named scheme_names))
        (unnamed, []) in
    let rn_typ t = norm_num_typ (hvsubst_typ rename t) in
    let rn phi = List.map norm_num_atom (hvsubst_formula rename phi) in
    let goal = rn_typ goal and given = rn given and requires = rn requires in
    let conditional = List.fold_left (fun acc c ->
        let plain = map_sides (List.map (replace_loc_atom dummy_loc)) in
        if List.mem (plain [c]) (List.map (fun c -> plain [c]) acc) then acc
        else c :: acc) [] (map_sides (fun phi -> unique_atoms (rn phi)) conditional)
      |> List.rev in
    let scrut_shown = Option.map rn_typ nice_scrut in
    let locals = List.rev_map (fun b ->
        let vs, phi, ty = b.Holes.scheme in
        let bound = vars_of_list vs in
        let rn_free = VarMap.filter (fun v _ -> not (VarSet.mem v bound)) rename in
        {b with Holes.scheme = vs,
                               List.map norm_num_atom (hvsubst_formula rn_free phi),
                               norm_num_typ (hvsubst_typ rn_free ty)}) locals in
    (* The binders of a local polymorphic scheme get names of their own:
       a recursive call can instantiate them apart from the indices in
       scope. *)
    let avoid = ref (List.fold_left (fun acc b ->
        VarSet.union acc (scheme_fvs b.Holes.scheme))
        (add_vars program_names
           (VarSet.union (fvs_typ goal)
              (VarSet.union (fvs_formula (given @ requires @ sides conditional))
                 scheme_names))) locals) in
    let locals = List.map (fun b ->
        match b.Holes.scheme with
        | [], _, _ -> b
        | vs, phi, ty ->
          let ren = List.fold_left (fun ren v ->
              let w = next_var !avoid (var_sort v) in
              avoid := VarSet.add w !avoid;
              VarMap.add v w ren) VarMap.empty vs in
          {b with Holes.scheme = List.map (fun v -> VarMap.find v ren) vs,
                                 hvsubst_formula ren phi, hvsubst_typ ren ty}) locals in
    let any_type = match goal with
      | TVar v when var_sort v = Type_sort ->
        not goal_rigid
        && not (written && VarSet.mem v (fvs_typ sch_ty))
        && not (VarSet.mem v (fvs_formula (given @ requires @ sides conditional)))
        && not (List.exists (fun b -> let _, _, ty = b.Holes.scheme in
                              VarSet.mem v (fvs_typ ty)) locals)
      | _ -> false in
    {Holes.loc = h.hole_loc; item; item_scheme = Some scheme; status = Holes.Goal;
     goal = Some goal; any_type; given; requires; conditional; incomplete = None;
     bindings = locals @ outer; split = None; guard = None; proposals = lazy []},
    raw_scrut, scrut_shown, typ_sb, rename, raw_locals, raw_outer, requires_sep in
  let inv_nice = VarMap.fold (fun k v acc -> VarMap.add v k acc) nice_sb VarMap.empty in
  (* What a let opens in the solution, for [positioned_atoms]. The solver named
     the variables of an opened package after the value that it opens. *)
  let entered_package rhs disjs =
    Option.map (fun (bs, _, entered, _) -> bs, entered)
      (package_alternative (subst_typ sb rhs) disjs) in
  (* Whether the item infers what the package holds. *)
  let infers_contents rhs disjs = match entered_package rhs disjs with
    | Some (_, entered) ->
      List.exists (function PredVarB _ -> true | _ -> false) entered
    | None -> false in
  let opened rhs disjs =
      Option.bind (entered_package rhs disjs) (fun (bs, entered) ->
          let read (lets, witnesses, phi) = function
            | PredVarB (i, (TVar v as t1), t2, loc) ->
              Option.map (fun (vs, solution, res, params) ->
                  let ren = q.b_renaming v in
                  let unnamed, ren' = freshening
                      (List.filter (fun w -> not (VarMap.mem w ren)) vs) in
                  let ren = VarMap.union (fun _ w _ -> Some w) ren ren' in
                  let rename w = Option.value (VarMap.find_opt w ren) ~default:w in
                  let package =
                    [], hvsubst_formula ren solution, hvsubst_typ ren res,
                    List.map rename params in
                  VarSet.add v lets, add_vars (unnamed @ List.map rename vs) witnesses,
                  snd (package_instance package t1 t2 loc) @ phi) (solved_package i)
            | PredVarB _ -> None
            | a -> Some (lets, witnesses, a :: phi) in
          Option.map (fun (op_lets, op_witnesses, phi) ->
              let op_equations, op_facts = List.partition (function
                  | Eqty _ -> true | _ -> false)
                  (tuple_package_indices (subst_formula sb phi)) in
              {op_lets; op_equations; op_facts;
               op_witnesses = VarSet.diff op_witnesses op_lets})
            (List.fold_left (fun acc a -> Option.bind acc (fun acc -> read acc a))
               (Some (VarSet.empty, bs, [])) entered)) in
  let index_facts phi = List.filter (function Terms.A _ -> true | _ -> false)
      (subst_formula sb phi) in
  (* What the solved atoms assert, and what they assert only where a condition on
     indices holds. No such condition changes the structure of a type. *)
  let under_condition phi =
    List.partition (function
        | Eqty (t, _, _) -> typ_sort t = Type_sort
        | Terms.A _ | CFalse _ | PredVarU _ | PredVarB _ -> false
        | NotEx _ | RetType _ -> true)
      (List.concat_map (function
           | Eqty (t1, t2, loc) -> index_equations loc [] (t1, t2)
           | a -> [a]) phi) in
  (* The item's constraint holds every atom on a variable it generated, while
     another hole's observation may carry obligations the constraint lacks.
     Identity accepts a caller it would otherwise refuse, so it recovers a
     caller's obligations only when this guard is the item's one hole. *)
  let constraint_atoms = lazy (
    let lets = ref VarSet.empty in
    let atoms = positioned_atoms ~lets [] item_cn in
    atoms, !lets) in
  (* The same with the packages that the solution opens. A guard cannot rely on
     them, because its branches can lead inference to others. Where inference
     can pack a match branch by branch, only the conditions of written packages
     are read (#1337). The reading is for the holes that have the opened values
     [visible] in the types of their scope. *)
  let read_item = lazy (
    let lets = ref VarSet.empty and openings = ref [] and inferred = ref [] in
    let plain rhs = match subst_typ sb rhs with TCons (Extype _, _) -> false | _ -> true in
    let opened rhs disjs =
      let own = infers_contents rhs disjs in
      if own && packs_match then None else
        let o = opened rhs disjs in
        openings := Option.to_list o @ !openings;
        if own then inferred :=
            List.concat_map (fun o -> o.op_facts) (Option.to_list o) @ !inferred;
        if packs_match then Option.map (fun o -> {o with op_equations = []}) o else o in
    let plain = if packs_match then None else Some plain in
    let atoms = positioned_atoms ?plain ~opened ~lets [] item_cn in
    let ir_opened = List.concat_map (fun o -> o.op_equations) !openings in
    let facts = List.concat_map (fun o -> o.op_facts) !openings
    and witnesses = List.fold_left (fun vs o -> VarSet.union o.op_witnesses vs)
        VarSet.empty !openings in
    (* The facts that share an opened value with [phi]. *)
    let about phi = connected_by (fun a -> VarSet.inter witnesses (fvs_atom (subst_atom sb a)))
        (VarSet.inter witnesses (fvs_formula (subst_formula sb phi))) facts in
    let gives a =
      let about = about [a] in
      about <> [] && proved (index_facts about) [a] in
    witnesses, fun visible ->
    if facts = [] then
      {ir_atoms = atoms; ir_lets = !lets; ir_gives = gives; ir_opened;
       ir_conditions = []; ir_outside = []; ir_replaced = []}
    else
    (* An opening names the package's parameters afresh too. They are what the
       let's right-hand side gives, and not for the package to choose. *)
    let equations_beside written = List.concat_map (fun o ->
        if List.exists (fun a -> List.memq a written) o.op_facts
        then index_facts (snd (under_condition o.op_equations)) else []) !openings in
    (* What the [written] facts and [phi] say without the package's value. *)
    let project ?(visible = visible) written phi =
      let equations = equations_beside written in
      let parameters =
        package_parameters (List.concat_map (fun o -> o.op_equations) !openings) in
      let inner = VarSet.diff (VarSet.diff witnesses visible)
          (VarSet.diff parameters (fvs_formula equations)) in
      Contract.project ~inner (equations @ written @ phi) in
    (* The facts are no premise of what does not speak of the package's value.
       What follows the let then holds where the package has a value. Its
       condition is what the facts say without the value (#1337). A value that
       the hole's scope already has stays in the condition, since a filling can
       compute with it. A package that the item infers adds none, since its
       facts belong to the answer. *)
    let condition =
      let found = ref [] in
      fun dropped ->
        let own, written = List.partition (fun b -> List.memq b !inferred) dropped in
        if written = [] then [] else
          match List.find_opt (fun (facts, _) -> List.equal (==) facts dropped) !found with
          | Some (_, phi) -> phi
          | None ->
            let phi = match project written [] with
              | Some phi -> List.filter (fun a -> not (proved (index_facts own) [a])) phi
              (* The value in them keeps any report from stating them. *)
              | None -> written in
            found := (dropped, phi) :: !found; phi in
    let atoms = List.map (function
        | (Premise | Alternative as pos), a -> pos, [], [], a
        | Asserted under, a ->
          let given, others = List.partition (fun b -> List.memq b facts) under in
          let about = if given = [] then [] else about (a :: others) in
          let dropped = List.filter (fun b -> not (List.memq b about)) given in
          Asserted (List.filter (fun b -> not (List.memq b dropped)) under), under,
          condition dropped, a) atoms in
    (* A condition is met where the item asserts it outside the let. What the
       let's body asserts cannot prove it. *)
    let rec discharge atoms =
      let within under = List.for_all (fun a -> List.memq a under) in
      let holds = List.filter_map (function
          | Asserted under, _, [], (Terms.A _ as a) -> Some (under, a)
          | _ -> None) atoms in
      let left = ref [] in
      let decide under phi =
        match List.find_opt (fun (under', phi', _) ->
            phi' == phi && List.equal (==) under under') !left with
        | Some (_, _, rest) -> rest
        | None ->
          let known = index_facts (List.filter_map (fun (under', a) ->
              if within under under' then Some a else None) holds @ under) in
          let rest = List.filter (fun a -> not (proved known [a])) phi in
          left := (under, phi, rest) :: !left; rest in
      let atoms = List.map (function
          | Asserted under as pos, all, (_ :: _ as phi), a -> pos, all, decide under phi, a
          | atom -> atom) atoms in
      if List.exists (fun (_, phi, rest) -> rest = [] && phi <> []) !left
      then discharge atoms else atoms in
    let atoms = discharge atoms in
    (* An atom beneath the premises [under] has to hold for all values of the
       packages opened around it. So no values may meet the facts and break the
       atom. The projection of both says which indices allow such values, and the
       answer denies it. The premises on such a value, as from a guard, belong to
       the facts. Where the projection has several atoms, one is denied beneath
       the others, which are first of all those that the facts need to have any
       value. An atom that the facts prove asks nothing. An equation
       that only names a package's parameter is not read here, since the package
       may not be open there yet. *)
    let definitions = lazy (List.concat_map (fun o ->
        index_facts (snd (under_condition o.op_equations))) !openings) in
    let index_vars phi = VarSet.filter (fun v -> var_sort v <> Type_sort)
        (fvs_formula (subst_formula sb phi)) in
    (* The packages' values and, for a hole read alone, the indices of the variables
       bound before the first package in its scope is opened. A variable bound
       after that can get the package's value, as [y] does in
         let c = root u in let rec g = fun y -> (fun x -> below c y) ? in g c *)
    let apart_from_hole = lazy (List.fold_left (fun vs h ->
        match unify ~use_quants:false empty_q
                (resolve (List.concat_map observed_with_links h.hole_scope)) with
        | exception (Contradiction _ | NoAnswer _) -> VarSet.empty
        | {cnj_typ; _} ->
          let typ_vars t = fvs_typ (subst_typ cnj_typ (subst_typ sb t)) in
          let before = List.fold_left (fun vs -> function
              | _, ([], _, ty) ->
                let own = typ_vars ty in
                if VarSet.disjoint own visible then VarSet.union vs own else VarSet.empty
              | _ -> vs) VarSet.empty h.hole_gamma in
          VarSet.union vs (VarSet.diff before (typ_vars h.hole_goal))) witnesses observations) in
    let after_let = lazy (List.concat_map (fun h ->
        List.concat_map (fun cn ->
            List.map snd (positioned_atoms ~lets:(ref VarSet.empty) [] cn))
          !(h.hole_let_bodies)) observations) in
    let outside_of under a =
      let exception Unstated in
      (* A filling can compute with a value that the hole's scope has, and so
         meet what relates the two. Where the hole's own index has no part, no
         filling helps, and all values of the package count (#1384). The body of a
         let that binds the hole is different, since the filling can return a
         package that has a value only for some values of this one. *)
      let visible =
        if not (List.mem a (Lazy.force after_let))
        && VarSet.subset (index_vars (a :: under)) (Lazy.force apart_from_hole)
        then VarSet.empty else visible in
      let project = project ~visible in
      let inside phi = VarSet.inter (VarSet.diff witnesses visible)
          (fvs_formula (subst_formula sb phi)) in
      let given, others = List.partition (fun b -> List.memq b facts) under in
      let guards, others = List.partition (fun b ->
          not (VarSet.is_empty (inside [b]))) others in
      let structure, guarded = under_condition (subst_formula sb guards) in
      if VarSet.is_empty (inside (a :: guards)) || structure <> []
         || not (List.for_all (function Terms.A _ -> true | _ -> false) guarded) then None
      else
        let equations = equations_beside given in
        let own, written = List.partition (fun b -> List.memq b !inferred) given in
        let related = connected_by (fun b -> inside [b]) (inside (a :: guards))
            (given @ equations @ guards) in
        let known = index_facts written @ equations @ guarded in
        let dead = match a with CFalse _ -> true | _ -> false in
        let needed = lazy (Option.value ~default:[]
                             (project written (if dead then [] else guarded))) in
        let complement a = match integer_complement a with
          | Some (NumDefs.Leq (l, r, loc)) ->
            let l, r = NumDefs.(leq_zero_sides (add (diff l r) (Cst (0, 1)))) in
            Terms.A (Num_atom (NumDefs.Leq (l, r, loc)))
          | _ -> raise Unstated in
        let ask atom = if proved known [atom] then [] else
            match project written (complement atom :: guarded) with
            (* A lower bound on [k = max (n, 0)] breaks [k <= 3], and what that
               says of [n] is no conjunction. The atom itself then says what some
               value of the package asks of the indices. It is what all of them
               ask where the facts prove the atom from it. *)
            | None ->
              (match project written guarded, project written (atom :: guarded) with
               | Some premise, Some asked when proved (known @ asked) [atom] ->
                 List.filter_map (fun a ->
                     if proved premise [a] then None else Some (premise, a)) asked
               | _ -> raise Unstated)
            | Some breaks ->
              let rec irredundant kept = function
                | [] -> kept
                | b :: rest when proved (rest @ kept) [b] -> irredundant kept rest
                | b :: rest -> irredundant (b :: kept) rest in
              let premise, rest = List.partition (fun b -> proved (Lazy.force needed) [b])
                  (irredundant [] breaks) in
              match rest @ premise with
              | last :: others -> [others, complement last]
              | [] -> raise Unstated in
        let false_atom loc = Terms.A (Num_atom NumDefs.(Leq (Cst (1, 1), Cst (0, 1), loc))) in
        match if dead then [], [false_atom (atom_loc a)]
          else under_condition [subst_atom sb a] with
        | [], indices when not (List.exists (fun b -> List.memq b related) own)
                        && not (proved (Lazy.force definitions) indices) ->
          (match List.concat_map (function
               | Terms.A (Num_atom (NumDefs.Eq (t1, t2, loc))) ->
                 List.concat_map (fun (l, r) -> ask (Terms.A (Num_atom (NumDefs.Leq (l, r, loc)))))
                   [t1, t2; t2, t1]
               | atom -> ask atom) indices with
           | exception Unstated -> None
           | asked -> Some (others, guards, asked))
        | _ -> None in
    let outside = if not states_callers then [] else List.filter_map (function
        | Asserted _, all, _, a -> Option.map (fun asked -> a, asked) (outside_of all a)
        | _ -> None) atoms in
    let read (pos, _, phi, a) = match pos, phi with
      | Asserted under, _ :: _ ->
        let always, conditional = under_condition [subst_atom sb a] in
        List.map (fun a -> pos, a) always
        @ List.map (fun a -> Asserted (phi @ under), a) conditional
      | _ -> [pos, a] in
    (* An equation that only names a parameter does so beneath a condition too. *)
    let replaced = ref [] and named = ref ir_opened in
    let ir_atoms = List.concat_map (fun (_, _, _, a as atom) ->
        let atoms = read atom in
        if List.memq a ir_opened then named := List.map snd atoms @ !named;
        (match List.assq_opt a outside, atoms with
         | Some (others, _, asked), first :: rest ->
           replaced := (first, List.map (fun (premise, b) ->
               Asserted (premise @ others), b) asked)
                       :: List.map (fun atom -> atom, []) rest @ !replaced
         | _ -> ());
        atoms) atoms in
    {ir_atoms; ir_replaced = !replaced;
     ir_outside = List.map (fun (a, (_, guards, asked)) -> a, (guards, asked)) outside;
     ir_lets = !lets; ir_gives = gives; ir_opened = !named;
     ir_conditions = List.filter_map (fun (_, _, phi, a) ->
         if phi = [] then None else Some (a, phi)) atoms}) in
  (* The opened values that a filling of [h] can compute with: those in the types
     of its scope, as the facts there solve them, or equal to an index there. *)
  let opened_in_scope h given_sep =
    let free = List.fold_left (fun vs (_, sch) -> VarSet.union vs (scheme_fvs sch))
        VarSet.empty h.hole_gamma in
    let in_scope = fvs_typs (List.map (fun v ->
        subst_typ given_sep.cnj_typ (tuple_package_typ (subst_typ sb (TVar v))))
        (VarSet.elements free)) in
    let equations = List.filter (function
        | Terms.A (Num_atom (NumDefs.Eq _)) -> true | _ -> false) (sep_formula given_sep) in
    VarSet.inter (fst (Lazy.force read_item))
      (VarSet.union in_scope (fvs_formula (connected_by fvs_atom in_scope equations))) in
  let per_scope read =
    let known = ref [] in
    fun visible ->
      match List.find_opt (fun (vs, _) -> VarSet.equal vs visible) !known with
      | Some (_, reading) -> reading
      | None ->
        let reading = read visible in
        known := (visible, reading) :: !known; reading in
  let item_reading = per_scope (fun visible -> snd (Lazy.force read_item) visible) in
  (* For what does not depend on the conditions of the packages. *)
  let item_atoms = lazy (item_reading VarSet.empty).ir_atoms in
  let solved_atom a = List.hd (tuple_package_indices [subst_atom sb a]) in
  (* Whether what a let gets from a package proves [a]. *)
  let package_gives a = (item_reading VarSet.empty).ir_gives a in
  (* The graph follows the program into the body of a let and does not know that
     the let opens a package. So where the item's constraint puts a condition on
     what the graph read, the requirement moves beneath the condition (#1337).
     Both have the location of an [assert false]. The answer has the solved
     requirements of an arm, some of them beneath conditions. *)
  let beneath_conditions h given_sep =
    let {ir_conditions = conditions; ir_outside; _} =
      item_reading (opened_in_scope h given_sep) in
    let condition a = Option.value ~default:[] (List.assoc_opt a conditions) in
    (* The atoms that need no condition, and the others with theirs. *)
    let rec split = function
      | [] -> [], []
      | (a, []) :: rest -> let plain, groups = split rest in a :: plain, groups
      | (_, phi) :: _ as atoms ->
        let same, rest = List.partition (fun (_, phi') -> phi = phi') atoms in
        let plain, groups = split rest in
        plain, (phi, List.map fst same) :: groups in
    fun r ->
      let outside, atoms = List.partition_map (fun a ->
          match List.assoc_opt a ir_outside with
          | Some asked -> Either.Left asked
          | None -> Either.Right a) r.ar_atoms in
      let plain, groups = split (List.map (fun a -> a, condition a) atoms) in
      let always, conditional = List.split (List.map (fun (phi, atoms) ->
          let always, conditional = under_condition (resolve atoms) in
          (* The opened packages can prove these, as they can on every path. *)
          always, (phi, if h.hole_guard <> None then conditional else
                     List.filter (fun a -> not (package_gives a)) conditional)) groups) in
      let ar_premise = Option.map resolve r.ar_premise in
      let outside = List.concat_map (fun (guards, asked) ->
          List.map (fun (phi, a) -> guards, phi, a) asked) outside in
      let unconditional, outside = List.partition (function
          | [], [], _ -> true | _ -> false) outside in
      {r with ar_premise;
              ar_atoms = List.map (fun (_, _, a) -> a) unconditional
                         @ resolve plain @ List.concat always}
      :: List.map (fun (guards, phi, a) ->
          let ar_premise = Option.map (fun premise ->
              resolve (phi @ List.filter (fun b -> not (List.mem b guards)) premise))
              r.ar_premise in
          {r with ar_premise; ar_atoms = [a]}) outside
      @ List.filter_map (fun (phi, ar_atoms) ->
          if ar_atoms = [] then None else
            Some {r with ar_premise = Option.map (List.append (resolve phi)) ar_premise;
                         ar_atoms}) conditional in
  (* Whether the item's constraint can answer for a hole with a use that the graph
     does not follow. The other refusals of the graph are for what the constraint
     does not say either. *)
  let by_constraint h =
    states_callers && match !(h.hole_obs_unavailable) with
    | Some msg -> List.mem msg
        [obs_ambiguous_msg; obs_later_use_msg; obs_recursive_use_msg; obs_indirect_target_msg]
    | None -> !(h.hole_recursive_use) in
  let definitions_around h =
    Option.to_list own_chi @ List.filter_map (fun o -> match Lazy.force o with
        | Local_precond (PredVarU (i, _, _), _) -> Some i
        | _ -> None) h.hole_scope in
  let requires_of_graph h given_sep =
    let arm = beneath_conditions h given_sep in
    let every_path = arm {ar_premise = Some []; ar_binders = VarSet.empty;
                          ar_atoms = !(h.hole_requires)} in
    (List.hd every_path).ar_atoms,
    List.tl every_path
    @ List.filter (fun r -> r.ar_atoms <> [])
      (List.concat_map arm !(h.hole_arm_requires)) in
  (* The solution of the item's type equations, and the variables that its
     other atoms constrain. The check of a guard's branches enforces [NotEx]. *)
  let item_types = lazy (
    let eqs, rest = List.partition (function Eqty _ -> true | _ -> false)
        (List.map (fun (_, a) -> solved_atom a) (Lazy.force item_atoms)) in
    match unify ~use_quants:false empty_q eqs with
    | exception (Contradiction _ | NoAnswer _) -> None
    | {cnj_typ; _} ->
      let rest = List.filter (function NotEx _ -> false | _ -> true) rest in
      Some ((fun t -> subst_typ cnj_typ (tuple_package_typ (subst_typ sb t))),
            fvs_formula (subst_formula cnj_typ rest))) in
  (* Whether the item names the local definition of predicate [i] nowhere. Its
     constraint still asserts the predicate once, of a variable that no other
     atom mentions, since the definition must have some type. *)
  let uncalled i =
    let atoms = List.map snd (Lazy.force item_atoms) in
    let mentions v a = VarSet.mem v (fvs_atom a) in
    List.for_all (function
        | Asserted _, PredVarU (j, TVar v, _) when i = j ->
          List.length (List.filter (mentions v) atoms) = 1
        | _, PredVarU (j, _, _) when i = j -> false
        | _ -> true) (List.filter (fun (pos, _) -> pos <> Premise)
                        (Lazy.force item_atoms)) in
  let generalized_by i = match List.assoc_opt i chi_sb with
    | Some (vs, _) -> vars_of_list vs
    | None -> VarSet.empty in
  let single_hole h =
    List.for_all (fun o -> o.hole_loc = h.hole_loc) observations in
  (* Whether no typing of the program lets the [then] arm run (#1157). The
     abduction holds the types that the search found without the arms, and the
     arms can lead inference to others, so its failure proves nothing. This
     reads only what every typing must satisfy, off the constraints that the
     search started from, and nothing off its answer:
     - the atoms the item asserts under no premise but the predicate of a
       definition;
     - the facts in scope at the guard. A [let] before it may open a package,
       so its link counts only once these facts give its RHS another type;
     - the atoms the arm asserts unconditionally.
     The structure of the types can say more. It also follows the arm beneath
     comparisons, whichever way these go, and the contracts of the completed
     local definitions the arm calls. The indices in both may hold on one path
     only, so they are erased. A call to a definition around the guard says
     nothing, since the arms help decide what that returns. A written type
     variable stays fixed, unless [_] lets inference specialize its scheme.
     Where an arm may be dead, a guard that never holds excuses all that the
     arm asks of the indices, but not the types it asks for. *)
  let no_guard_types h gh =
    let scope = List.map Lazy.force h.hole_scope in
    let rigid = VarSet.filter (fun v -> var_sort v = Type_sort) (rigid_around h) in
    let q = {empty_q with
             uni_v = (fun v -> VarSet.mem v rigid);
             cmp_v = guard_scope_order (fun v -> if VarSet.mem v rigid then 0 else 1)} in
    let entered = And (List.filter_map (function
        | Evaluated cn | Entered_let (cn, _, _, _) -> Some cn
        | Local_precond ((Eqty _ as link), _) -> Some (A [link])
        | Rigid _ | Local_precond _ -> None) scope) in
    let openings = List.filter_map (function
        | Entered_let (_, rhs, plain, _) -> Some (rhs, plain, [], A [])
        | _ -> None) scope in
    let asserted = List.filter_map (function
        | Asserted under, a when List.for_all (function
            | PredVarU _ -> true | _ -> false) under -> Some a
        | _ -> None) (fst (Lazy.force constraint_atoms)) in
    let facts ?under ?(solve = tuple_package_indices) ?(equations = VarMap.empty) q add cn =
      let known = subst_formula equations in
      let openings = List.map (fun (rhs, plain, others, sub) ->
          subst_typ equations rhs, List.hd (known [plain]), others, sub) openings in
      let normal phi = tuple_package_indices (known phi) in
      close_plain_lets ~use_quants:true ~openings ~solve q
        (collect_plain_lets ?under add)
        (map_asserted ~premise:normal (fun phi -> A (normal phi)) cn) in
    let structure acc atom =
      if structural_atom atom then atom :: acc else acc in
    let erased phi = List.map (function
        | Eqty (a, b, loc) ->
          let extra = ref VarSet.empty in
          Eqty (erase_index_args extra a, erase_index_args extra b, loc)
        | atom -> atom) (tuple_package_indices phi) in
    let all = And [entered; A asserted; gh.gh_then_cn] in
    (* What a pattern around the guard says of a written type variable. *)
    match unify ~use_quants:false empty_q (facts empty_q structure entered) with
    | exception (Contradiction _ | NoAnswer _) -> false
    | {cnj_typ; _} ->
      let equations = VarMap.filter (fun v _ -> VarSet.mem v rigid) cnj_typ in
      try
        ignore (unify ~use_quants:true q
                  (facts ~under:comparisons_only ~solve:erased ~equations q (fun acc -> function
                       | PredVarU (i, t, loc) when List.mem_assoc i gh.gh_contracts ->
                         contract_instance ~keep:structural_atom
                           (List.assoc i gh.gh_contracts) t loc acc
                       | atom -> structure acc atom) all));
        (!nodeadcode || !force_nodeadcode) &&
        let {cnj_num; _} = unify ~use_quants:true q (facts ~equations q (fun acc -> function
            | (Eqty _ | Terms.A (Num_atom _)) as atom -> atom :: acc
            | _ -> acc) all) in
        not (NumLogic.satisfiable_sorted ~max_rows:!GuardBudget.search_max_rows cnj_num)
      with
      | Contradiction _ -> true
      | NoAnswer _ | NumLogic.Projection_limit _ | NumLogic.Nonlinear_elimination
      | NumDefs.Coefficient_overflow _ -> false in
  let plain_entry = {local_preconds = []; open_result = VarSet.empty;
                     linked = VarSet.empty; calls = chi_sb; use_checks = []; identity_uses = [];
                     shared_uses = lazy {uses = []; atoms = []; lets = VarSet.empty; hosts = VarMap.empty};
                     caller_atoms = None; instance_vars = VarSet.empty; loop = None;
                     unowned = VarSet.empty} in
  (* With [open_types], what the branches say of an inferred type counts for the
     goal too, and in every definition. The goal's own indices are then open. *)
  let guard_entry ?(open_types = false) h gh given_sep requires =
    let locals =
      if gh.gh_then_holes || gh.gh_kind <> Guard_if && not open_types then [] else
        List.filter_map (fun o -> match Lazy.force o with
            | Local_precond (PredVarU (i, TVar b, _), Some uses) -> Some (i, (b, uses))
            | _ -> None) h.hole_scope in
    let fresh = ref VarSet.empty in
    let links = resolve ~generalized:fresh (List.concat_map (fun o ->
        match Lazy.force o with Local_precond (a, _) -> [a] | _ -> []) h.hole_scope) in
    (* The solved link of an enclosing lambda states nothing, yet its
       variables count as given, and the branches cannot choose a type that
       mentions one. They may choose the result's type when nothing else in
       the item depends on it: neither an atom, such as a caller's assertion,
       nor another hole, whose branches could choose differently or constrain
       a local that they use (#1102). *)
    let free_result () =
      match subst_typ sb h.hole_goal with
      | TVar v when var_sort v = Type_sort ->
        (match Lazy.force item_types with
         | None -> false
         | Some (solve, fixed) ->
           let dependent o =
             let used = match o.hole_guard with
               | None -> []
               | Some gh -> List.filter_map (fun x ->
                   Option.map (fun (_, _, ty) -> ty) (List.assoc_opt x o.hole_gamma)) gh.gh_uses in
             fvs_typs (List.map solve (o.hole_goal :: used)) in
           match solve (TVar v) with
           | TVar v ->
             not (VarSet.mem v fixed)
             && List.for_all (fun o ->
                 o.hole_loc = h.hole_loc || not (VarSet.mem v (dependent o))) observations
           | _ -> false)
      | _ -> false in
    if locals = [] && not open_types then
      let links = if free_result () then drop_reflexive links else links in
      (given_sep, {plain_entry with local_preconds = links}), None
    else
    (* The search marks the predicate's own generalized variables universal
       too. A hole may determine their structure, but cannot specialize a
       written binder or a pattern witness. Prefer those representatives. *)
    let binders = List.fold_left (fun acc (i, _) ->
        match List.assoc_opt i chi_sb with
        | Some (vs, _) -> add_vars vs acc
        | None -> acc) VarSet.empty locals in
    let rigid = List.fold_left (fun acc o -> match Lazy.force o with
        | Rigid {vars = vs; _} -> VarSet.union vs acc
        | _ -> acc) (if written then body_names else VarSet.empty) h.hole_scope in
    let images sub vs = VarSet.fold (fun v acc ->
        VarSet.union acc (fvs_typ (subst_typ sub (subst_typ sb (TVar v)))))
        vs VarSet.empty in
    let rigid = images given_sep.cnj_typ rigid in
    let inferred = if written then binders else VarSet.union binders nice_names in
    let candidates = VarSet.diff inferred rigid in
    let rank v =
      if VarSet.mem v !fresh then 2
      else if VarSet.mem v candidates then 1 else 0 in
    let entry_q = {empty_q with cmp_v = guard_scope_order rank} in
    match unify ~use_quants:false ~sb:given_sep.cnj_typ entry_q links with
    | exception Contradiction _ ->
      (given_sep, {plain_entry with local_preconds = [CFalse h.hole_loc]}), None
    | entry ->
      let req = unify ~use_quants:false entry_q (subst_formula entry.cnj_typ requires) in
      let context = update_sb ~more_sb:req.cnj_typ entry.cnj_typ in
      let solve t = subst_typ context (subst_typ sb t) in
      let local_types = List.filter_map (function
          | _, ([], _, ty) -> Some (solve ty)
          | _ -> None) h.hole_gamma in
      let in_locals = fvs_typs local_types in
      (* What the entry makes of a rigid variable is as fixed as the variable.
         Leaving these variables out of [inputs] and [owned] fails closed: no
         known program has an entry link that binds a rigid variable to a
         structure with inferred variables. *)
      let rigid_here = images context rigid in
      let visible = VarSet.union rigid_here in_locals in
      let goal = solve h.hole_goal in
      let returning = List.filter_map (fun (i, (b, uses)) ->
          let arrow = solve (TVar b) in
          if return_type arrow = goal then Some (i, arrow, uses) else None) locals in
      let result = match goal with
        | TVar v when var_sort v = Type_sort && VarSet.mem v binders
                      && not (VarSet.mem v visible) && returning <> [] ->
          VarSet.singleton v
        (* No enclosing definition returns this result, as the one of a closure
           whose calls drop it (#1157). *)
        | TVar v when returning = [] && not (VarSet.mem v visible) && free_result () ->
          VarSet.singleton v
        | _ -> VarSet.empty in
      (* An inferred variable stays open wherever it occurs in a local's
         type, also as the element of a structure an earlier call fixed,
         as [c] in [leftPost : Array (c, n)] (#969). A written binder or a
         pattern witness stays fixed, so that a projection that would bind
         one is dropped whole. *)
      let inputs = VarSet.filter (fun v ->
          var_sort v = Type_sort
          && (open_guard_inputs
              || VarSet.mem v candidates && not (VarSet.mem v rigid_here)))
          (if open_types then VarSet.union in_locals (fvs_typ goal) else in_locals) in
      let fixed = VarSet.diff (VarSet.union visible (fvs_typ goal)) inputs in
      (* A call can force the same structure on an open outer argument.
         Erasure below still gives the two inputs independent indices. *)
      let aliases = List.concat_map (fun (_, (b, uses)) ->
          let formal = arg_types (solve (TVar b)) in
          List.concat_map (fun use ->
              let actual = arg_types (solve use) in
              if List.length formal <> List.length actual then [] else
              List.filter_map (function
                  | (TVar formal_v, TVar actual_v)
                    when VarSet.mem formal_v inputs && VarSet.mem actual_v inputs ->
                    Some (Eqty (TVar formal_v, TVar actual_v, h.hole_loc))
                  | _ -> None) (List.combine formal actual)) uses) locals in
      let shapes =
        if VarSet.is_empty inputs then VarMap.empty
        else guard_input_shapes ~inputs ~fixed ~result ~aliases
            ~solve:(fun phi -> subst_formula context (subst_formula sb phi)) gh in
      (* Only a variable that an inferred definition generalizes can take
         its shape by substitution, which leaves the branch check nothing
         to verify. A shape for any other variable, such as a written
         binder or a pattern witness, is an equation the check must prove
         with that variable universal (#1039). [inputs] admits no such
         variable; this test does not rely on that. *)
      let owned v = VarSet.mem v inferred && not (VarSet.mem v rigid_here) in
      let shapes, foreign = VarMap.partition (fun v _ -> owned v) shapes in
      let foreign_eqs = to_formula foreign in
      (* The report lists no shadowed local, but a shape or a call can still
         mention that local's type. *)
      let unowned = VarSet.filter (fun v ->
          var_sort v = Type_sort && not (owned v)) visible in
      (* The shared result remains the first choice. For the identity
         alternative, tie the result to the formal after index erasure so
         each call shares its own argument index with its result. *)
      let hypothesis contract =
        let identity, relate, open_result, uses = match contract with
          | None -> None, Fun.id, result, []
          | Some (i, p, r, uses) ->
            let relate sub = VarMap.add r (VarMap.find p sub) sub in
            Some i, relate, VarSet.empty, uses in
        let cnj_typ = update_sb ~more_sb:(relate shapes) entry.cnj_typ in
        let instance use = subst_typ cnj_typ (subst_typ sb use) in
        let identity_uses = List.map instance uses in
        let solved a = subst_atom cnj_typ (subst_atom sb a) in
        (* The item's atoms, except the predicate of the local whose result
           may follow its arguments, whose uses are equated separately. *)
        let relating = match identity, result with
          | Some _, _ -> identity
          | None, r when VarSet.is_empty r -> None
          | None, _ -> (match returning with [i, _, _] -> Some i | _ -> None) in
        let caller_atoms = match relating with
          | Some i when single_hole h ->
            let atoms, lets = Lazy.force constraint_atoms in
            Some (List.filter_map (fun (pos, a) ->
                match a with
                | PredVarU (j, _, _) when j = i -> None
                | _ -> Some (map_premises (List.map solved) pos, solved a))
                atoms, lets)
          | _ -> None in
        let shared_uses = lazy (
          let loops = if identity <> None || VarSet.is_empty result then [] else returning in
          let atoms, lets = Lazy.force constraint_atoms in
          let in_scope = List.fold_left (fun acc o ->
              VarSet.union acc (match Lazy.force o with
                  | Evaluated cn | Entered_let (cn, _, _, _) ->
                    fvs_formula (shallow_atoms [] cn)
                  | Rigid {vars = vs; _} -> vs
                  | Local_precond (a, _) -> fvs_atom a))
              (List.fold_left (fun acc (_, sch) -> VarSet.union acc (scheme_fvs sch))
                 (fvs_typ h.hole_goal) h.hole_gamma) h.hole_scope in
          let hosts = ref VarMap.empty in
          let structure = VarSet.fold (fun v sb ->
              if VarSet.mem v in_scope then VarMap.add v (instance (TVar v), dummy_loc) sb
              else if var_sort v <> Type_sort then sb
              else
                let fresh = ref VarSet.empty in
                let t = erase_index_args fresh (instance (TVar v)) in
                VarSet.iter (fun w -> hosts := VarMap.add w v !hosts) !fresh;
                VarMap.add v (t, dummy_loc) sb)
              (fvs_formula (List.map snd atoms)) VarMap.empty in
          (* The definitions whose predicate the search solves, other than
             those that hold the hole. Their types are still open, and their
             own equations give the structure. *)
          let known =
            enclosing_predicates (List.map (fun (i, _, _) -> i) loops) item_cn in
          let inferred = function
            | Asserted under ->
              List.filter_map (function
                  | PredVarU (i, t, _) when not (List.mem i known) -> Some t
                  | _ -> None) under
            | Premise | Alternative -> [] in
          let seen = VarSet.fold (fun v acc ->
              VarSet.union acc (fvs_typ (instance (TVar v)))) in_scope VarSet.empty in
          let local v = not (VarSet.mem v seen || q.uni_v v) in
          let structure =
            match unify ~use_quants:false entry_q
                    (List.filter_map (fun (pos, a) -> match a with
                         | Eqty _ when inferred pos <> [] -> Some (subst_atom structure a)
                         | _ -> None) atoms) with
            | exception Contradiction _ -> structure
            | sep -> update_sb ~more_sb:sep.cnj_typ structure in
          let source a = match a with
            | Terms.A _ ->
              let vs = fvs_atom a in
              if not (VarSet.disjoint vs !(gh.gh_asserted)) then Assertion else
                (match List.find_opt (fun (ws, _) -> not (VarSet.disjoint vs ws))
                         !(gh.gh_instances) with
                 | Some (_, x) -> Scheme_of x
                 | None -> Typing)
            | _ -> Typing in
          (* The atoms with their requirements followed to the calls of these
             definitions, both with open indices and as the search solved
             them. *)
          let followed solve ~renamed =
            follow_calls ~known ~bound:generalized_by ~renamed
              ~local:(fun v -> local v || VarSet.mem v lets && not (VarSet.mem v seen)) (List.map (fun (pos, a) ->
                a, map_premises (List.map solve) pos, solve a) atoms) in
          let atoms = List.combine
              (followed (subst_atom structure) ~renamed:(fun v w ->
                   Option.iter (fun host -> hosts := VarMap.add w host !hosts)
                     (VarMap.find_opt v !hosts)))
              (let copied = ref VarSet.empty in
               let atoms = followed solved ~renamed:(fun _ w ->
                   copied := VarSet.add w !copied) in
               (* What a call passes, for the arguments of the copies. *)
               let equations = List.filter_map (function
                   | _, Asserted _, (Eqty _ as a)
                     when not (VarSet.disjoint (fvs_atom a) !copied) -> Some a
                   | _ -> None) atoms in
               match separate_subst ~bvs:!copied ~apply:true (make_arm_q !copied) equations with
               | exception (Contradiction _ | NoAnswer _ | NumLogic.Projection_limit _
                           | NumLogic.Nonlinear_elimination
                           | NumDefs.Coefficient_overflow _) -> atoms
               | passed, _ -> List.map (fun (tag, pos, a) ->
                   tag, map_premises (subst_formula passed) pos, subst_atom passed a) atoms) in
          let uses = List.concat_map (fun (i, arrow, uses) ->
              let formal = subst_typ cnj_typ arrow in
              List.filter_map (function
                  | (PredVarU (j, use, _), Asserted _, PredVarU (_, required, _)),
                    (_, _, PredVarU (_, actual, _)) when i = j && List.mem use uses ->
                    Some {formal; actual; required}
                  | _ -> None) atoms) loops in
          let atoms = List.concat_map (fun ((tag, pos, a), (_, solved_pos, _)) ->
              let source = source tag in
              List.map (fun a -> pos, solved_pos, (source, a))
                (match a with
                 | Eqty (t1, t2, lc) -> index_equations lc [] (t1, t2)
                 | Terms.A _ -> [a]
                 | _ -> [])) atoms in
          (* Such a local can take what it needs of its own arguments as its
             precondition. [own] collects the indices equated with one of
             them. A written binder is not open to a precondition. *)
          let negotiable = VarSet.filter local in
          let rec equated own =
            let own' = List.fold_left (fun own (_, _, (_, a)) -> match a with
                | Terms.A (Num_atom (NumDefs.Eq _))
                  when not (VarSet.disjoint own (fvs_atom a)) ->
                  VarSet.union own (negotiable (fvs_atom a))
                | _ -> own) own atoms in
            if VarSet.equal own own' then own else equated own' in
          let own = equated (negotiable (fvs_typs (List.concat_map (fun (pos, _, _) ->
              List.concat_map arg_types (inferred pos)) atoms))) in
          let atoms = List.filter_map (fun (pos, solved_pos, (source, a)) ->
              if inferred pos <> [] && not (VarSet.disjoint own (fvs_atom a)) then None else
                Some (solved_pos, (source, a))) atoms in
          {uses; atoms; lets; hosts = !hosts}) in
        let calls = List.map (fun (i, (vs, phi)) ->
            if not (List.mem_assoc i locals) then i, (vs, phi) else
            let extra = ref VarSet.empty in
            let shape_sb = VarMap.filter (fun v _ -> List.mem v vs) shapes
                           |> map_in_subst (erase_index_args extra) in
            let shape_sb = if identity = Some i then relate shape_sb else shape_sb in
            let params = VarSet.diff (add_vars vs !extra) result in
            i, (VarSet.elements params, subst_formula shape_sb phi)) chi_sb in
        (* A call at 1 cannot discharge [need_pos k]. The caller's required
           result, including its indices, is an obligation of both arms. *)
        let rec erase_arguments = function
          | Fun (arg, res) -> Fun (erase_index_args (ref VarSet.empty) arg, erase_arguments res)
          | res -> res in
        let use_checks = List.concat_map (fun (i, (_, uses)) ->
            match List.assoc_opt i calls with
            | None -> []
            | Some (vs, phi) ->
              let erase = if identity = Some i then Fun.id else erase_arguments in
              List.concat_map (fun use ->
                  let _, ren = freshening vs in
                  let actual = instance use in
                  sb_phi_unary actual (hvsubst_formula ren phi)
                  |> List.filter_map (function
                      | Eqty (a, b, lc) when typ_is_type a && typ_is_type b ->
                        Some (Eqty (erase a, erase b, lc))
                      | _ -> None)) uses) locals in
        let use_checks = foreign_eqs @ use_checks in
        (* Every recursive call in an arm returns the one shared result,
           so that result cannot depend on what a call instantiates afresh:
           the local's generalized variables other than the result, which
           recovered shapes replace by their per-call index arguments. *)
        let arm_cns = gh.gh_then_cn ::
                      (match gh.gh_else with Some (cn, _, _) -> [cn] | None -> []) in
        (* A call that passes a formal on unchanged, such as a loop bound,
           keeps that formal's variables. This holds only when the type
           equations in the call's scope, recovered shapes included, and the
           numeric facts on entry equate the actual and the formal. *)
        let on_entry = given_sep.cnj_num @ entry.cnj_num in
        (* An exhausted budget leaves an equation unproved. *)
        let entails phi = lazy (
          let max_rows = !GuardBudget.search_max_rows in
          match NumLogic.satisfiable ~max_rows phi with
          | Left _ | exception NumLogic.Projection_limit _ -> fun _ _ -> false
          | Right state -> fun a b ->
            try NumLogic.implies_cnj ~max_rows state
                  [NumDefs.Eq (NumLogic.num_of a, NumLogic.num_of b, dummy_loc)]
            with Contradiction _ | NoAnswer _ | NumLogic.Projection_limit _ -> false) in
        let solve_facts facts =
          unify ~use_quants:false ~sb:cnj_typ entry_q
            (subst_formula context (subst_formula sb facts)) in
        let equations = List.filter (function
            | Eqty _ | Terms.A (Num_atom (NumDefs.Eq _)) -> true
            | _ -> false) in
        (* Each call to [i] with the equations of every enclosing level and of
           its own level, or [None] where a scope is not followed. A level
           takes in the continuation of an ordinary let, as in
           [guard_input_shapes], when the let cannot open a package or once
           its RHS has a known type. Nested implications keep their own
           premises. *)
        let rec scoped_calls i facts cn =
          let unknown c = List.map (fun t -> t, None) (chi_calls i [] c) in
          let rec level (eqs, calls, nested, lets as acc) = function
            | A atoms ->
              List.rev_append (equations atoms) eqs, chi_calls i calls (A atoms), nested, lets
            | And cns -> List.fold_left level acc cns
            | Ex (_, c) | All (_, c) -> level acc c
            | (Impl _ | Or _) as c ->
              (match let_opening c with
               | Some opening -> eqs, calls, nested, (opening, c) :: lets
               | None -> eqs, calls, c :: nested, lets)
            | ArmCheck _ | RigidInhab _ -> acc in
          let rec close (eqs, calls, nested, lets) =
            let known rhs =
              match solve_facts (eqs @ facts) with
              | exception Contradiction _ -> false
              | sep -> known_rhs (subst_typ sep.cnj_typ (solve rhs)) in
            let opened, waiting = List.partition (fun ((rhs, _, others, _), _) ->
                others = [] || known rhs) lets in
            if opened = [] then (eqs, calls, nested), waiting else
              close (List.fold_left (fun acc ((_, link, others, sub), _) ->
                  let eqs, calls, nested, lets = level acc sub in
                  (* A call inside a disjunct itself is not followed. *)
                  let disjuncts = List.map (fun (_, c_cn, entered, _) ->
                      And [c_cn; A entered]) others in
                  link :: eqs, calls, disjuncts @ nested, lets)
                  (eqs, calls, nested, waiting) opened) in
          let (eqs, calls, nested), waiting = close (level ([], [], [], []) cn) in
          let facts = eqs @ facts in
          List.map (fun t -> t, Some facts) calls @
          List.concat_map (fun (_, c) -> unknown c) waiting @
          List.concat_map (function
              | Impl (prem, c) ->
                List.map (fun t -> t, Some facts) (chi_calls i [] (A prem))
                @ scoped_calls i (equations prem @ facts) c
              | c -> unknown c) nested in
        let images vs = fvs_typs (List.map (fun v -> instance (TVar v))
                                    (VarSet.elements vs)) in
        let passed_on i arrow vs uses witnesses =
          let formals = arg_types arrow in
          let calls = List.concat_map (scoped_calls i []) arm_cns in
          (* A formal also has one value when each recursive call passes what
             every other use passes, as [0] in [g (k - 1) 0] and [g x 0]. *)
          let varying = VarSet.union witnesses (images (vars_of_list vs)) in
          let initial = List.filter_map (fun use ->
              if List.exists (fun (call, _) -> call = use) calls then None
              else Some (arg_types (instance use))) uses in
          let common p = match List.map (fun args -> List.nth_opt args p) initial with
            | Some t :: rest when List.for_all ((=) (Some t)) rest
                               && VarSet.disjoint (fvs_typ t) varying -> Some t
            | _ -> None in
          let fixed_at = List.map (fun (call, facts) ->
              match Option.map solve_facts facts with
              | None | exception Contradiction _ -> List.map (fun _ -> false) formals
              | Some sep ->
                let norm t = subst_typ sep.cnj_typ (solve t) in
                (* Index arguments also count as equal when the numeric
                   facts entail it, as for [m + 0], or for the index [j] of
                   an argument matched with [Box j]. *)
                let entailed = entails (on_entry @ sep.cnj_num) in
                let equal actual formal =
                  actual = formal ||
                  match actual, formal with
                  | TCons (c1, args1), TCons (c2, args2)
                    when c1 = c2 && List.compare_lengths args1 args2 = 0 ->
                    let index a = is_numeric_sort (typ_sort a) in
                    List.for_all2 (fun a f ->
                        a = f || (index a && index f && Lazy.force entailed a f)) args1 args2
                  | _ -> false in
                let actuals = arg_types (norm call) in
                List.mapi (fun p formal ->
                    match List.nth_opt actuals p with
                    | Some actual ->
                      equal actual (norm formal)
                      || Option.fold ~none:false ~some:(fun t -> equal actual (norm t)) (common p)
                    | None -> false) formals) calls in
          let keep = List.mapi (fun p _ -> List.for_all (fun f -> List.nth f p) fixed_at)
              formals in
          let vars_where b = List.fold_left2 (fun acc f k ->
              if k = b then VarSet.union acc (fvs_typ f) else acc)
              VarSet.empty formals keep in
          let kept = VarSet.diff (vars_where true) (vars_where false) in
          (* The shape of an argument can name its index apart from the
             local's own variable for it. *)
          let same = entails on_entry in
          let numeric v = is_numeric_sort (var_sort v) in
          VarSet.union kept (vars_of_list (List.filter (fun v ->
              numeric v && VarSet.exists (fun w ->
                  numeric w && Lazy.force same (TVar v) (TVar w)) kept) vs)) in
        let instantiated ~except vs =
          List.fold_left (fun acc u ->
              if VarSet.mem u result || VarSet.mem u except then acc else
              let image = fvs_typ (subst_typ cnj_typ (TVar u)) in
              let image = if VarMap.mem u shapes then
                  VarSet.filter (fun w ->
                      var_sort w <> Type_sort || List.mem w vs) image
                else image in
              VarSet.union acc image) VarSet.empty vs in
        let recursive = if identity <> None || VarSet.is_empty result then [] else
            List.filter_map (fun (i, arrow, uses) ->
                match List.assoc_opt i chi_sb with
                | Some (vs, _) when List.exists (fun cn -> chi_calls i [] cn <> []) arm_cns ->
                  Some (i, arrow, uses, vs)
                | _ -> None) returning in
        (* Each call also matches its own patterns. A witness that the type
           of a binding outside the loop shows is the same at every call. *)
        let instance_vars = List.fold_left (fun acc (i, arrow, uses, vs) ->
            let defines_loop (_, (_, phi, _)) = List.exists (function
                | PredVarU (j, _, _) -> i = j | _ -> false) phi in
            let rec outside = function
              | [] -> []
              | b :: rest -> if defines_loop b then rest else outside rest in
            let outer = List.fold_left (fun acc (_, sch) ->
                VarSet.union acc (scheme_fvs sch)) VarSet.empty (outside h.hole_gamma) in
            let witnesses =
              VarSet.diff (images (pattern_witnesses i VarSet.empty item_cn)) (images outer) in
            let fixed = passed_on i arrow vs uses witnesses in
            VarSet.union acc
              (VarSet.union (VarSet.diff witnesses fixed) (instantiated ~except:fixed vs)))
            VarSet.empty recursive in
        let loop = match recursive with
          | [i, arrow, uses, vs] ->
            Some { loop_id = i; arrow = subst_typ cnj_typ arrow;
                   params = instantiated ~except:VarSet.empty vs;
                   callers = List.map instance uses }
          | _ -> None in
        let linked = fvs_formula (subst_formula cnj_typ links) in
        let open_result = if not open_types then open_result else
            let typed t = fvs_typ (subst_typ cnj_typ t) in
            VarSet.union open_result (VarSet.diff (typed goal)
                (List.fold_left (fun vs t -> VarSet.union vs (typed t))
                   VarSet.empty local_types)) in
        {given_sep with cnj_typ},
        {local_preconds = sep_formula entry @ entry.cnj_so; open_result;
         linked = VarSet.union linked rigid; calls; use_checks; identity_uses;
         shared_uses; caller_atoms; instance_vars; loop; unowned} in
      let alternative = match VarSet.elements result, returning, gh.gh_else with
        | [r], [i, Fun (TVar p, TVar res), uses], Some (_, _, false)
          when res = r && VarMap.mem p shapes ->
          (match List.assoc_opt i chi_sb with
           | Some (vs, _) when List.mem p vs && List.mem r vs ->
             Some (lazy (hypothesis (Some (i, p, r, uses))))
           | _ -> None)
        | _ -> None in
      hypothesis None, alternative in
  (* With [skip_calls], the branch says nothing of the calls of inferred
     definitions from outside it. *)
  let resolve_branch_cn ?(skip_calls = false) ~chi_sb ~typ_sb ~local_chis:(chi_lo, chi_hi) cn =
    let unresolved = ref false in
    let subst_t t = subst_typ typ_sb (subst_typ sb t) in
    let subst_f f = subst_formula typ_sb (subst_formula sb f) in
    let expand_atoms ?(skip_calls = false) atoms =
      let rec go vs_acc atoms_acc = function
        | [] -> vs_acc, List.rev atoms_acc
        | PredVarU (id, t, lc) :: rest ->
          if chi_lo < id && id <= chi_hi then
            (* Keep the local recursive predicate in place so [GuardAbd]
               reports [Undecided] if this branch is reachable, while dead
               branches are discarded first. *)
            go vs_acc (PredVarU (id, t, lc) :: atoms_acc) rest
          else if skip_calls then go vs_acc atoms_acc rest
          else
            (match List.assoc_opt id chi_sb with
             | Some (vs, phi) ->
               let fresh, ren = freshening vs in
               let inst = sb_phi_unary t (hvsubst_formula ren phi) in
               go (add_vars fresh vs_acc) (List.rev_append inst atoms_acc) rest
             | None ->
               go vs_acc (PredVarU (id, t, lc) :: atoms_acc) rest)
        | PredVarB (id, t1, t2, lc) :: rest ->
          let pkg_entry =
            match List.assoc_opt id solved_packages with
            | Some _ as s -> s
            | None ->
              let solved_exty =
                Hashtbl.fold (fun ety_id cid acc ->
                    if cid = id then Some ety_id else acc) ex_type_chi None in
              Option.bind solved_exty (fun eid -> Hashtbl.find_opt sigma (Extype eid)) in
          (match pkg_entry with
           | Some (vs, phi, [res], _, pvs)
             when not (List.exists (function PredVarB _ -> true | _ -> false) phi) ->
             let fresh, inst = package_instance (vs, phi, res, pvs) t1 t2 lc in
             go (add_vars fresh vs_acc) (List.rev_append inst atoms_acc) rest
           | _ ->
             (match List.assoc_opt id chi_sb with
              | Some (vs, phi) ->
                let fresh, ren = freshening vs in
                let inst =
                  try sb_phi_binary t1 t2 (hvsubst_formula ren phi)
                  with Assert_failure _ -> [PredVarB (id, t1, t2, lc)] in
                go (add_vars fresh vs_acc) (List.rev_append inst atoms_acc) rest
              | None ->
                (* Dead [Letin] disjuncts for later items' packages carry
                   unsolved [PredVarB]; keep them so unification discards dead
                   disjuncts while live uses report [Undecided]. *)
                go vs_acc (PredVarB (id, t1, t2, lc) :: atoms_acc) rest))
        | a :: rest -> go vs_acc (a :: atoms_acc) rest in
      go VarSet.empty [] (subst_f atoms) in
    let rec walk = function
      | (ArmCheck _ | RigidInhab _) as c -> c
      | A atoms ->
        let vs, atoms' = expand_atoms ~skip_calls atoms in
        if VarSet.is_empty vs then A atoms' else Ex (vs, A atoms')
      | And cns -> And (List.map walk cns)
      | Ex (vs, c) -> Ex (vs, walk c)
      | All (vs, c) -> All (vs, walk c)
      | Impl (prem, c) ->
        let vs, prem' = expand_atoms prem in
        let body = Impl (prem', walk c) in
        if VarSet.is_empty vs then body else All (vs, body)
      | Or (b0, disjs, sub) ->
        let disjs' = List.map (fun (bs, c_cn, entered, tr) ->
            let vs, entered' = expand_atoms entered in
            VarSet.union bs vs, walk c_cn, entered', tr) disjs in
        Or (b0, disjs', walk sub) in
    let _ = subst_t in
    let cn' = walk cn in
    cn', !unresolved in
  let direct_int_var_of_typ ty =
    match norm_num_typ ty with
    | TCons (n, [TVar v]) when n = integertype && var_sort v = Int_sort -> Some v
    | TCons (n, [Alien (Num_term (NumDefs.Lin (1, 1, v)))])
      when n = integertype && var_sort v = Int_sort -> Some v
    | _ -> None in
  let render_guard_edit ~entry_num ~raw_locals ~raw_outer ~display_index comp_raw =
    let direct_bindings = List.filter_map (fun b ->
        match b.Holes.scheme with
        | [], _, ty ->
          Option.map (fun v -> b.Holes.name, v) (direct_int_var_of_typ ty)
        | _ -> None) raw_locals in
    let entry_st = lazy (
      let charge = NumLogic.row_charge (Some !GuardBudget.search_max_rows) in
      try match NumLogic.satisfiable_charged ~charge entry_num with
        | Right st -> `Sat st
        | Left _ -> `Unsat
      with NumLogic.Projection_limit _ | NumLogic.Nonlinear_elimination -> `Inconclusive) in
    let find_binding_name v =
      match List.find_opt (fun (_, bv) -> bv = v) direct_bindings with
      | Some (name, _) -> Some name
      | None ->
        match Lazy.force entry_st with
        | `Unsat | `Inconclusive -> None
        | `Sat st ->
          let charge = NumLogic.row_charge (Some !GuardBudget.search_max_rows) in
          List.find_map (fun (name, bv) ->
              let eq = NumDefs.Eq (NumDefs.Lin (1, 1, bv), NumDefs.Lin (1, 1, v), dummy_loc) in
              try if NumLogic.implies_cnj_charged ~charge st [eq] then Some name else None
              with NumLogic.Projection_limit _ | NumLogic.Nonlinear_elimination -> None)
            direct_bindings in
    let carriers_raw = List.filter_map (fun b ->
        match b.Holes.scheme with
        | [], [], ty ->
          (match norm_num_typ ty with
           | TCons (Extype _, _) | Fun _ -> None
           | ty -> Some (b.Holes.name, ty))
        | _ -> None) raw_locals in
    let accessor_candidates = lazy (
      let certified = Lazy.force pure_accessors in
      List.filter (fun (name, _) -> Strings.mem name certified) raw_outer) in
    let accessor_charge = NumLogic.row_charge (Some !GuardBudget.search_max_rows) in
    let match_accessor ~f_sch ~x_ty ~target:v =
      if not (VarSet.mem v (fvs_typ x_ty)) then `No_match
      else
        try
          let f_vs', f_phi', f_ty' = freshen_val_scheme f_sch in
          let f_vs_set = vars_of_list f_vs' in
          match f_ty' with
          | Fun (param_ty, ret_ty) ->
            (match param_ty with
             | TVar _ -> `No_match
             | _ ->
               let ret_has_fvs =
                 not (VarSet.is_empty (VarSet.inter (fvs_typ ret_ty) f_vs_set)) in
               if not ret_has_fvs then `No_match
               else
                 let q_match = {
                   empty_q with
                   uni_v = (fun u -> not (VarSet.mem u f_vs_set));
                   cmp_v = (fun u1 u2 ->
                       let uni1 = not (VarSet.mem u1 f_vs_set)
                       and uni2 = not (VarSet.mem u2 f_vs_set) in
                       if uni1 <> uni2 then (if uni1 then Left_of else Right_of)
                       else empty_q.cmp_v u1 u2);
                 } in
                 let sep1 = unify ~use_quants:true q_match [Eqty (param_ty, x_ty, dummy_loc)] in
                 if sep1.cnj_so <> [] then `No_match
                 else
                   let _, _, rem_ord =
                     if sep1.cnj_ord = [] then VarMap.empty, VarMap.empty, []
                     else OrderLogic.separate_subst (OrderDefs.current_order ()) q_match
                            ~keep_uni:false ~apply:true sep1.cnj_ord in
                   let _, _, rem_lat =
                     if sep1.cnj_lat = [] then VarMap.empty, VarMap.empty, []
                     else LatticeLogic.separate_subst (LatticeDefs.current_lattice ()) q_match
                            ~keep_uni:false ~apply:true sep1.cnj_lat in
                   if rem_ord <> [] || rem_lat <> [] then `No_match
                   else
                     let ret_after_typ = norm_num_typ (subst_typ sep1.cnj_typ ret_ty) in
                     (match ret_after_typ with
                      | TCons (c, [_]) when c = integertype ->
                        let phi_num = numeric_admission (subst_formula sep1.cnj_typ f_phi') in
                        let all_num = sep1.cnj_num @ phi_num in
                        let sb_num_typ, _, rem_num =
                          NumLogic.separate_subst_charged ~charge:accessor_charge q_match
                            ~no_csts:true ~keep_uni:false ~apply:true all_num in
                        let inst_ret = subst_typ sb_num_typ ret_after_typ in
                        (match direct_int_var_of_typ inst_ret with
                         | Some w when w = v ->
                           let has_uninst =
                             List.exists (fun a ->
                                 not (VarSet.is_empty (VarSet.inter (NumDefs.fvs_atom a) f_vs_set)))
                               rem_num in
                           if has_uninst then `Unmet_precond
                           else if rem_num = [] then `Ok
                           else
                             (match Lazy.force entry_st with
                              | `Unsat -> `Unmet_precond
                              | `Inconclusive -> `Inconclusive
                              | `Sat st ->
                                if NumLogic.implies_cnj_charged ~charge:accessor_charge st rem_num
                                then `Ok
                                else `Unmet_precond)
                         | _ -> `No_match)
                      | _ -> `No_match))
          | _ -> `No_match
        with
        | Contradiction _ | Not_found -> `No_match
        | NumLogic.Projection_limit _ | NumLogic.Nonlinear_elimination -> `Inconclusive
        | NumDefs.Coefficient_overflow _ -> `Inconclusive in
    let find_accessor_call v =
      let eligible = ref [] in
      let unmet_precond = ref [] in
      let inconclusive = ref [] in
      let candidates = Lazy.force accessor_candidates in
      if candidates <> [] then
        Terms.preserving_fresh_ids (fun () ->
            List.iter (fun (f_name, f_sch) ->
                List.iter (fun (x_name, x_ty) ->
                    match match_accessor ~f_sch ~x_ty ~target:v with
                    | `Ok ->
                      let call = f_name ^ " " ^ x_name in
                      if not (List.mem call !eligible) then eligible := call :: !eligible
                    | `Unmet_precond ->
                      let call = f_name ^ " " ^ x_name in
                      if not (List.mem call !unmet_precond) then
                        unmet_precond := call :: !unmet_precond
                    | `Inconclusive ->
                      let call = f_name ^ " " ^ x_name in
                      if not (List.mem call !inconclusive) then
                        inconclusive := call :: !inconclusive
                    | `No_match -> ())
                  carriers_raw)
              candidates);
      match List.sort String.compare !eligible, List.sort String.compare !inconclusive with
      | [call], [] -> Ok call
      | [call], inc ->
        Error (Format.asprintf "accessor uniqueness could not be verified for index %a (%s; inconclusive: %s)"
                 pr_ty (display_index v) call (String.concat ", " inc))
      | (_ :: _ :: _ as calls), _ ->
        Error (Format.asprintf "ambiguous accessor for index %a: %s"
                 pr_ty (display_index v) (String.concat ", " calls))
      | [], inc ->
        match List.sort String.compare !unmet_precond with
        | _ :: _ as calls ->
          Error (Format.asprintf "accessor precondition not satisfied for index %a (%s)"
                   pr_ty (display_index v) (String.concat ", " calls))
        | [] ->
          match inc with
          | _ :: _ ->
            Error (Format.asprintf "accessor precondition could not be decided for index %a (%s)"
                     pr_ty (display_index v) (String.concat ", " inc))
          | [] ->
            Error (Format.asprintf "index %a is not directly bound as an Integer variable in scope"
                     pr_ty (display_index v)) in
    let resolve_index v =
      match find_binding_name v with
      | Some name -> Ok name
      | None -> find_accessor_call v in
    let render_term t =
      let rec go = function
        | NumDefs.Cst (n, 1) when n >= 0 -> Ok (string_of_int n)
        | NumDefs.Lin (1, 1, v) -> resolve_index v
        | NumDefs.Lin (c, 1, v) when c > 1 ->
          (match resolve_index v with
           | Ok expr -> Ok (Printf.sprintf "%d * %s" c expr)
           | Error _ as e -> e)
        | NumDefs.Add ts ->
          let rec map_ok acc = function
            | [] -> Ok (String.concat " + " (List.rev acc))
            | t :: rest ->
              match go t with
              | Ok s -> map_ok (s :: acc) rest
              | Error _ as e -> e in
          map_ok [] ts
        | _ -> Error "comparison term cannot be written in guard syntax" in
      go (norm_num_term t) in
    match comp_raw with
    | NumDefs.Leq (lhs, rhs, _) ->
      (match render_term lhs, render_term rhs with
       | Ok l, Ok r -> Ok (l ^ " <= " ^ r)
       | Error e, _ | _, Error e -> Error e)
    | _ -> Error "guard atom is not a single comparison" in
  (* [unguarded] receives what the arms say of their result, where the [then]
     arm checks without a guard. [unverified] receives the reason when the
     check cannot settle what the callers of an identity need. The report it
     goes with then supposes that they hold. [proposals], if given, receives
     reports with the comparisons that the branches ask for by themselves, and
     the result says nothing of the guard. *)
  let report_with_entry ?proposals ~plain ~unguarded ?(unverified = ref None)
      ?(result_bounds = fun _ -> []) h base_given
      base_requires conditional (base_given_sep, entry) =
    let extra_scrut = Option.map fst h.hole_cases in
    let max_rows = if plain then None else Some !GuardBudget.search_max_rows in
    let outer_report, raw_scrut_opt, scrut_shown_opt, typ_sb, rename, raw_locals, raw_outer, requires_sep =
      report_resolved ?max_rows ~conditional h ~given:base_given ~given_sep:base_given_sep
        ~requires:base_requires ~extra_scrut in
    match h.hole_guard with
    | Some gh ->
      let {local_preconds; open_result; linked; calls; use_checks; identity_uses;
           shared_uses; caller_atoms; instance_vars; loop; unowned} = entry in
      let item_type =
        let ty = subst_typ typ_sb (subst_typ sb (hvsubst_typ inv_nice sch_ty)) in
        norm_num_typ (hvsubst_typ rename (name_typ ty)) in
      let mk_guard outcome ~comparisons ~carriers ~else_status ~edit ~reason =
        { outer_report with
          Holes.guard = Some {
            Holes.guard_kind = gh.gh_kind;
            guard_outcome = outcome;
            comparisons;
            carriers;
            else_status;
            guard_edit = edit;
            guard_reason = reason;
            item_type;
            scheme_without_guard = None;
          } } in
      (match guard_solver with
       | None ->
         mk_guard Holes.Guard_undecided ~comparisons:[] ~carriers:[]
           ~else_status:None ~edit:None ~reason:(Some "guard solver is unavailable")
       | Some gs ->
         if gh.gh_then_holes then
           mk_guard Holes.Guard_undecided ~comparisons:[] ~carriers:[]
             ~else_status:None ~edit:None
             ~reason:(Some "then branch contains an unresolved hole")
         else
           let sch_prem_raw =
             if h.hole_in_body && not written && sch_phi <> [] then
               hvsubst_formula inv_nice sch_phi
             else [] in
           let entry_prem_raw =
             sch_prem_raw
             @ subst_formula typ_sb (sep_formula base_given_sep @ others base_given @ local_preconds) in
           let base_requires_raw =
             subst_formula typ_sb (sep_formula requires_sep @ others base_requires) in
           let unwritten_eif_unconstrained =
             match gh.gh_ex_link with
             | None -> false
             | Some (ety_id, chi_id, _, _) ->
               let pkg_entry =
                 match List.assoc_opt chi_id solved_packages with
                 | Some _ as s -> s
                 | None -> Hashtbl.find_opt sigma (Extype ety_id) in
               match pkg_entry with
               | Some (_, [], [TVar v], _, pvs) -> not (List.mem v pvs)
               | Some _ -> false
               | None -> true in
           let raw_goal = subst_typ typ_sb (subst_typ sb h.hole_goal) in
           let locals_fvs = List.fold_left (fun acc b ->
               VarSet.union acc (scheme_fvs b.Holes.scheme))
               VarSet.empty raw_locals in
           let use_checks = subst_formula typ_sb use_checks in
           (* An inferred caller may itself return the still-open result.
              A written caller fixes even an index absent from its inputs. *)
           let caller_fixed = VarSet.inter linked (fvs_formula use_checks) in
           let caller_fixed = if written then caller_fixed else
               VarSet.diff caller_fixed nice_names in
           let enclosing_vars =
             VarSet.union (VarSet.union (VarSet.union caller_fixed unowned) locals_fvs)
               (VarSet.union (fvs_typ raw_goal)
                  (VarSet.union (fvs_formula entry_prem_raw) (fvs_formula base_requires_raw))) in
           let rigid_raw = List.fold_left (fun acc o -> match Lazy.force o with
               | Rigid {vars = vs; _} ->
                 VarSet.fold (fun v acc ->
                     VarSet.union acc (fvs_typ (subst_typ typ_sb (subst_typ sb (TVar v)))))
                   vs acc
               | Evaluated _ | Entered_let _ | Local_precond _ -> acc)
               VarSet.empty h.hole_scope in
           let all_enclosing =
             VarSet.filter (fun v ->
                 VarSet.mem v locals_fvs
                 || VarSet.mem v unowned
                 || VarSet.mem v (fvs_formula entry_prem_raw)
                 || VarSet.mem v rigid_raw
                 || ((q.uni_v v || VarSet.mem v linked) && not (VarSet.mem v open_result)))
               enclosing_vars in
           let ex_enclosing = VarSet.diff enclosing_vars all_enclosing in
           (* Use checks retain type equations only. A private index on
              either side could then satisfy identity while violating a
              caller's numeric assertion. An open result type is still
              free to take the actual argument's type. *)
           let known t = VarSet.subset (fvs_typ t) all_enclosing in
           (* A later caller may introduce a rigid binder outside the
              hole's scope. It cannot become a private witness below. *)
           let open_caller_result v =
             var_sort v = Type_sort &&
             (not (q.uni_v v) || (not written && VarSet.mem v nice_names)) in
           (* A private integer result index can take the argument's index
              under identity, provided the caller's obligations on it hold
              there. They are the item's atoms connected to the index through
              the item's existential variables outside the hole's scope. The
              item's constraint holds every atom on such a variable, so the
              connected atoms are complete. A universal or generalized
              variable they mention stays universal. Each atom is one of the
              following:
              - neutral: a reflexive type equation or [NotEx];
              - recovered: a type equation or numeric atom the item asserts,
                with premises that no witness of the caller decides;
              - anything else, which keeps the refusal: a premise, a
                disjunct, another predicate, an order or lattice atom, or an
                atom on an existential of the hole's scope. *)
           let private_results = List.fold_left (fun acc use ->
               match subst_typ typ_sb use with
               | Fun (_, TVar v) when open_caller_result v -> acc
               | Fun (_, res) -> VarSet.union acc (VarSet.diff (fvs_typ res) all_enclosing)
               | _ -> acc) VarSet.empty identity_uses in
           let fixed_beside lets v =
             VarSet.mem v enclosing_vars || VarSet.mem v nice_names
             || (q.uni_v v && not (VarSet.mem v lets)) in
           let fixed = fixed_beside (match caller_atoms with
               | Some (_, lets) -> lets
               | None -> VarSet.empty) in
           (* What [phi] assumes of indices. The item's own premises,
              [sch_prem_raw], stand in for its predicate. *)
           let premises = stated_premises in
           (* [freed] holds what the solution lets an uncalled local's input
              be. It is to be chosen here, although [fixed] keeps it. *)
           let recover ?(freed = VarSet.empty) private_vars =
             let fixed v = fixed v && not (VarSet.mem v freed) in
             if VarSet.is_empty private_vars then Some [] else
             match caller_atoms with
             | Some (atoms, _)
               when VarSet.for_all (fun v ->
                   (var_sort v = Int_sort || VarSet.mem v freed) && not (fixed v))
                   private_vars ->
               let atoms = List.map (fun (pos, a) ->
                   map_premises (subst_formula typ_sb) pos, subst_atom typ_sb a) atoms in
               let settled under = VarSet.for_all fixed (fvs_formula (premises under)) in
               let open_vars (_, a) = VarSet.filter (fun v -> not (fixed v)) (fvs_atom a) in
               List.fold_left (fun acc (pos, a) ->
                   Option.bind acc (fun acc ->
                       if not (VarSet.disjoint (fvs_atom a) ex_enclosing) then None else
                       match pos, a with
                       | _, Eqty (t1, t2, _) when t1 = t2 -> Some acc
                       | _, NotEx _ -> Some acc
                       | Premise, PredVarU (i, _, _)
                         when not (VarSet.is_empty freed) && uncalled i -> Some acc
                       | Asserted under, (Eqty _ | Terms.A (Num_atom _)) when settled under ->
                         Some ((under, a) :: acc)
                       | _ -> None))
                 (Some []) (connected_by open_vars private_vars atoms)
             | _ -> None in
           let recovered = recover private_results in
           let generalized_by locals = List.fold_left (fun acc i ->
               match List.assoc_opt i chi_sb with
               | Some (vs, _) -> VarSet.union acc (VarSet.diff (vars_of_list vs) all_enclosing)
               | None -> acc) VarSet.empty locals in
           (* A caller that nothing calls takes any argument of the local. *)
           let free_callers = lazy (
             generalized_by (List.filter uncalled (List.map fst chi_sb))) in
           let known_argument t =
             known t || VarSet.subset (VarSet.diff (fvs_typ t) all_enclosing)
               (Lazy.force free_callers) in
           let known_use use = match subst_typ typ_sb use with
             | Fun (arg, TVar v) when open_caller_result v -> known_argument arg
             | Fun (arg, res) -> known_argument arg && (known res || recovered <> None)
             | _ -> false in
           let could_not_verify result =
             "could not verify the caller's requirements on " ^ result in
           (* The caller's obligations hold or fail at the call, whatever
              guard the local takes, so they are checked with the identity
              equations and each atom's own premises alone: no premise of the
              hole and no guard. [obligations] pairs atoms with premises. *)
           let check_callers ?(universal = VarSet.empty) ~result equations obligations =
             let predicates = List.map (fun (under, _) ->
                 List.filter_map (function PredVarU (_, t, _) -> Some t | _ -> None) under)
                 obligations in
             (* An index in the type of an enclosing definition is bound
                before anything in its body. *)
             let inputs = fvs_typs (List.concat predicates) in
             (* The obligations with their stated premises, and the variables
                they mention: those given to the caller, except the [freed]
                ones, then its witnesses. *)
             let quantified ?(freed = VarSet.empty) obligations =
               let obligations =
                 List.map (fun (under, a) -> premises under, a) obligations in
               let phi = sch_prem_raw @ equations
                 @ List.concat_map (fun (under, a) -> a :: under) obligations in
               let univ = VarSet.diff
                   (VarSet.union (VarSet.union all_enclosing universal)
                      (VarSet.filter fixed (fvs_formula phi))) freed in
               obligations, phi, univ, VarSet.diff (fvs_formula phi) univ in
             let given_obligations = obligations in
             let obligations, phi, univ, ex = quantified obligations in
             let atoms = List.map snd obligations in
             (* The check puts every witness after every universal. A
                caller's witness bound before a universal it meets, as a
                let before a local's written binder, must not depend on
                it, so recovery declines. *)
             let used = VarSet.diff (VarSet.inter univ (fvs_formula phi)) inputs in
             if VarSet.exists (fun e ->
                 VarSet.exists (fun u -> q.cmp_v e u = Left_of) used)
                 (VarSet.inter ex (fvs_formula atoms))
             then Guard_check_undecided (could_not_verify result)
             else
               let check ?(obligations = obligations) univ ex =
                 let clauses = clauses_by_premise
                     (List.map (fun a -> [], a) equations @ obligations) in
                 gs.gs_check_branch {
                   gb_cn = All (univ, impl sch_prem_raw (Ex (ex, And clauses)));
                   gb_has_unresolved_local_pred = false} in
               (* The outermost predicate of an inferred item is its own. *)
               let in_local, own = List.fold_left (fun (in_local, own) types ->
                   match List.rev types with
                   | t :: inner when not written ->
                     in_local || inner <> [], VarSet.union own (fvs_typ t)
                   | types -> in_local || types <> [], own)
                   (false, VarSet.empty) predicates in
               let own = VarSet.inter univ own in
               match check univ ex with
               | Guard_checks -> Guard_checks
               (* Inference would give the item a precondition that its
                  printed type lacks. This check does not see the later
                  definitions that such a precondition can break. *)
               | Guard_fails _ when not (VarSet.is_empty own)
                                    && check (VarSet.diff univ own) (VarSet.union ex own) = Guard_checks ->
                 Guard_check_undecided
                   ("the caller's requirements would narrow the inferred type of " ^ item)
               (* An inferred local can take a precondition of its own. Only
                  its calls could then break it (#1157). *)
               | Guard_fails _ when in_local ->
                 let locals, types = List.split (List.concat_map (fun (under, _) ->
                     List.filter_map (function
                         | PredVarU (i, t, _) -> Some (i, t) | _ -> None) under)
                     given_obligations) in
                 let freed = VarSet.diff
                     (VarSet.union (fvs_typs types) (generalized_by locals))
                     (VarSet.union own all_enclosing) in
                 (* The precondition must leave the local some input, so all
                    that the item asks of the inputs counts. The input comes
                    before whatever the local's body binds, and after what the
                    guard's own scope does.
                    [recover] refuses a called local through the variables of
                    its type. Those are not in [freed] when the hole stands
                    inside the local, so its calls are looked for here too. *)
                 (match recover ~freed freed with
                  | Some more when List.for_all uncalled locals ->
                    let obligations, phi, univ, ex =
                      quantified ~freed (given_obligations @ more) in
                    if VarSet.subset (VarSet.inter univ (fvs_formula phi)) all_enclosing
                    && check ~obligations univ ex = Guard_checks
                    then Guard_checks
                    else Guard_check_undecided (could_not_verify result)
                  | _ -> Guard_check_undecided (could_not_verify result))
               | verdict -> verdict in
           let caller_verdict =
             let result = "the identity result" in
             if not (List.for_all known_use identity_uses) then
               Guard_check_undecided (could_not_verify result)
             else match recovered with
               | None | Some [] -> Guard_checks
               | Some obligations -> check_callers ~result use_checks obligations in
           match caller_verdict with
           | Guard_fails _ ->
             mk_guard Holes.Guard_failed ~comparisons:[] ~carriers:[]
               ~else_status:None ~edit:None
               ~reason:(Some "a caller's assertion fails on the identity result")
           | Guard_checks | Guard_check_undecided _ ->
           (match caller_verdict with
            | Guard_check_undecided msg -> unverified := Some msg
            | Guard_checks | Guard_fails _ -> ());
           let guard_vars = VarSet.filter (fun v -> var_sort v = Int_sort) locals_fvs in
           let build_body ?(calls = calls) cn chis =
             let resolved_cn, has_unres = resolve_branch_cn ~chi_sb:calls ~typ_sb ~local_chis:chis cn in
             let body_cn =
               if base_requires_raw = [] then resolved_cn
               else cn_and resolved_cn (A base_requires_raw) in
             body_cn, has_unres in
           let in_scope vs = VarSet.inter all_enclosing
               (VarSet.fold (fun v acc ->
                    VarSet.union acc (fvs_typ (subst_typ typ_sb (TVar v))))
                   vs VarSet.empty) in
           let instance_vars = in_scope instance_vars in
           let wrap_body ?(copies = VarSet.empty) ?(use_checks = use_checks) (body_cn, has_unres) =
             let body_cn = match use_checks with
               | [] -> body_cn
               | _ ->
                 let private_vs = VarSet.diff (fvs_formula use_checks) enclosing_vars in
                 Ex (private_vs, cn_and (A use_checks) body_cn) in
             let body_cn =
               if VarSet.is_empty ex_enclosing then body_cn
               else Ex (ex_enclosing, body_cn) in
             let wrapped =
               let inner = Impl (entry_prem_raw, body_cn) in
               let univ = VarSet.union all_enclosing copies in
               if VarSet.is_empty univ then inner
               else All (univ, inner) in
             { gb_cn = wrapped; gb_has_unresolved_local_pred = has_unres } in
           let then_body = build_body gh.gh_then_cn gh.gh_then_chis in
           let then_input = wrap_body then_body in
           let else_body_opt = match gh.gh_else with
             | None -> None
             | Some (_, _, true) -> None
             | Some (e_cn, e_chis, false) -> Some (build_body e_cn e_chis) in
           let else_input_opt = Option.map wrap_body else_body_opt in
           let else_has_holes = match gh.gh_else with
             | Some (_, _, true) -> true
             | _ -> false in
           let ex_typ_enclosing =
             VarSet.filter (fun v -> var_sort v = Type_sort) ex_enclosing in
           let strip_arm_checks cn = drop_arm_checks ~keep_inhabited:false cn in
          (* Two instances at independent arguments must reach the same
              result. A second copy, rather than quantifying the result
              first, also catches an index that a nested existential ties
              to the argument, as in [k + 0]. The flag says that the
              instances alone make the check fail. *)
           let check_shared_result ?use_checks (joint_body, unres) =
             (* A premise variable equated with an argument, which no type in
                scope carries, belongs to the instance. Shared, it would
                equate the two instances' arguments. *)
             let aliases =
               let equations = List.filter (function
                   | Terms.A (Num_atom (NumDefs.Eq _)) -> true
                   | _ -> false) entry_prem_raw in
               VarSet.diff
                 (fvs_formula (connected_undirected instance_vars equations))
                 (VarSet.union (VarSet.union locals_fvs unowned)
                    (VarSet.union rigid_raw (fvs_typ raw_goal))) in
             let single = gs.gs_check_branch (wrap_body ?use_checks (joint_body, unres)) in
             if single <> Guard_checks || VarSet.is_empty instance_vars then single, false
             else
               let copy_vs, ren =
                 freshen_binders VarMap.empty (VarSet.union aliases instance_vars) in
               let copy = Impl (hvsubst_formula ren entry_prem_raw,
                                freshen_cnstrnt ren joint_body) in
               match gs.gs_check_instances
                       (wrap_body ~copies:copy_vs ?use_checks (And [joint_body; copy], unres)) with
               | Guard_checks -> Guard_checks, false
               | Guard_fails _ -> Guard_fails (Some recursive_result_msg), true
               | undecided -> undecided, false in
           (* What a caller requires of the shared result must hold on the
              result the arms give (#1036, #1104). [arms] pairs each arm with
              its side of the guard. The local's arguments are quantified
              outside the result, so checking one arm at a time is exact,
              where the solver would not split on the guard itself. The
              connected atoms are found as for identity, except that each
              keeps its premises: a report offers these edits already, and a
              correct one should survive. For the same reason only an
              undecided assertion withholds the edit. *)
           let check_caller comps_raw arms unres =
             let resolve = subst_typ typ_sb in
             let {uses; atoms; lets; hosts} = Lazy.force shared_uses in
             let fixed = fixed_beside lets in
             let atoms = List.map (fun (pos, (source, a)) ->
                 map_premises (fun under -> premises (subst_formula typ_sb under)) pos,
                 (source, subst_atom typ_sb a)) atoms in
             let open_vars (_, (_, a)) = VarSet.filter (fun v -> not (fixed v)) (fvs_atom a) in
             let indices = VarSet.filter (fun v -> var_sort v = Int_sort && not (fixed v)) in
             (* The equations of the arguments that every recursive call
                passes on unchanged, and the result. *)
             let rec tie args formal actual = match formal, actual with
               | Fun (f, formal), Fun (a, actual) ->
                 tie (if VarSet.disjoint (fvs_typ f) instance_vars
                      then Eqty (f, a, h.hole_loc) :: args else args) formal actual
               | _ -> args, formal in
             (* Uses that one requirement relates are checked together. *)
             let groups = List.fold_left (fun groups {formal; actual; required} ->
                 let result = return_type (resolve required) in
                 let connected = connected_by open_vars (indices (fvs_typ result)) atoms in
                 if List.for_all (fun (pos, _) -> pos = Premise) connected then groups else
                 let args, formal = tie [] (resolve formal) (resolve actual) in
                 let link = Eqty (formal, result, h.hole_loc) in
                 match List.partition (fun (c, _, _) -> c = connected) groups with
                 | (_, args', links) :: _, rest ->
                   (connected, args :: args', link :: links) :: rest
                 | [], _ -> (connected, [args], [link]) :: groups) [] uses in
             let undecided_assertion msg =
               Some (Guard_check_undecided
                       ("a caller's assertion on the shared result is undecided: " ^ msg)) in
             let check_group (connected, args, links) =
               let settled under = VarSet.for_all fixed (fvs_formula under) in
               let asserted p = List.exists (fun (pos, (source, _)) ->
                   source = Assertion && p pos) connected in
               if asserted (function
                   | Asserted under -> not (settled under)
                   | Alternative -> true
                   | Premise -> false)
               then undecided_assertion "it depends on a premise or an alternative"
               else if List.compare_length_with args 1 > 0
                    && List.exists (fun eqs -> eqs <> []) args
               then
                 if asserted (fun pos -> pos <> Premise)
                 then undecided_assertion "it relates several calls" else None
               else
               let args = List.concat args in
               let outer = fvs_formula (args @ sch_prem_raw) in
               (* The arms and the call against [atoms], each under its
                  premises. *)
               let settle atoms =
                 let atoms = List.map (fun link -> [], link) links @ atoms in
                 let vs = List.fold_left (fun acc (under, a) ->
                     VarSet.union acc (fvs_formula (a :: under))) outer atoms in
                 let univ, ex = VarSet.partition fixed (VarSet.diff vs ex_enclosing) in
                 (* The result is chosen before a universal the caller binds
                    later, as a local's written binder, unless an argument
                    passes it to the call. A witness may be bound here after
                    more universals than in the item, which can only make the
                    check pass. *)
                 let inner_univ = VarSet.diff (VarSet.diff univ all_enclosing) outer in
                 let host v = Option.value (VarMap.find_opt v hosts) ~default:v in
                 let inner_ex = VarSet.filter (fun e ->
                     not (VarSet.mem e outer)
                     && VarSet.exists (fun u -> q.cmp_v u (host e) = Left_of) inner_univ) ex in
                 let univ = VarSet.union all_enclosing (VarSet.diff univ inner_univ) in
                 let check univ prem body =
                   gs.gs_check_branch {
                     gb_has_unresolved_local_pred = unres;
                     gb_cn = All (univ, Impl (prem @ sch_prem_raw @ entry_prem_raw,
                                              Ex (VarSet.union ex_enclosing
                                                    (VarSet.diff ex inner_ex), And body)))} in
                 let caller = All (inner_univ, Ex (inner_ex, And (clauses_by_premise atoms))) in
                 (* An arm that checks at every value of the result index, as
                    a bare recursive call does, leaves the requirement to the
                    other arm. *)
                 let leaves_free (side, arm) =
                   let any, ren = freshen_binders VarMap.empty (indices (fvs_formula links)) in
                   check (VarSet.union any univ) side
                     [A (hvsubst_formula ren links); arm] = Guard_checks in
                 let free, giving = List.partition leaves_free arms in
                 (* When the guard is the same at every call, the arm that
                    gives the result must do so without its side of it: the
                    calls behind the free arm return that result too. *)
                 let per_call = List.exists (fun c ->
                     not (VarSet.disjoint (NumDefs.fvs_atom c) instance_vars)) comps_raw in
                 List.fold_left (fun acc (side, arm) ->
                     if acc <> Guard_checks then acc else
                     let side = if free = [] || per_call then side else [] in
                     check univ (args @ side) [arm; caller]) Guard_checks giving in
               (* Atoms this leaves out can only make the check pass. *)
               let atoms = List.filter_map (function
                   | Asserted under, (source, a) when settled under -> Some (source, (under, a))
                   | _ -> None) connected in
               match settle (List.map snd atoms) with
               | Guard_checks -> None
               (* A requirement is to blame only if the calls settle without any. *)
               | _ when settle [] <> Guard_checks -> None
               | together ->
                 (* Each source is tried with the equations of the types alone,
                    so that the report names one that fails by itself. *)
                 let alone = List.map (fun source ->
                     source, settle (List.filter_map (fun (s, a) ->
                         if s = Typing || s = source then Some a else None) atoms))
                     (Typing :: List.sort_uniq compare (List.map fst atoms)) in
                 let fails = function _, Guard_fails _ -> true | _ -> false in
                 let msg = match List.find_opt fails alone, together with
                   | Some (Assertion, _), _ ->
                     Some "a caller's assertion fails on the shared result"
                   | Some (Scheme_of x, _), _ ->
                     Some ("the precondition of " ^ x ^ " fails on the shared result")
                   | Some (Typing, _), _ ->
                     Some "the shared result does not have the type its caller needs"
                   | None, Guard_fails _ ->
                     Some "the caller's requirements on the shared result fail together"
                   | None, _ -> None in
                 match msg, List.assoc_opt Assertion alone with
                 | Some _, _ -> Some (Guard_fails msg)
                 | None, Some (Guard_check_undecided msg) -> undecided_assertion msg
                 | None, _ -> None in
             List.fold_left (fun acc group ->
                 if acc <> None then acc else check_group group) None groups in
           let check_joint_if_result comps_raw =
             match gh.gh_kind, gh.gh_ex_link, else_body_opt with
             | Guard_if, None, Some (else_cn, else_unres)
               when not (VarSet.is_empty ex_typ_enclosing) ->
               let then_cn, then_unres = then_body in
               let comps_terms = List.map (fun a -> Terms.A (Num_atom a)) comps_raw in
               let neg_cs, has_missing =
                 List.fold_left (fun (ns, missing) c ->
                     match NumDefs.int_complement c with
                     | Some neg_c -> (neg_c :: ns), missing
                     | None -> ns, true)
                   ([], false) comps_raw in
               let neg_cs = List.rev neg_cs in
               if neg_cs = [] then
                 Guard_check_undecided "comparison has no integer complement", None
               else
                 (* Arm reachability for [then] and disjunctive arm reachability
                    for [else] have already been verified. Strip [ArmCheck] so
                    one pass verifies the shared result type across the whole
                    conditional without demanding single-complement arm
                    reachability. *)
                 let then_no_arms = strip_arm_checks then_cn in
                 let else_no_arms = strip_arm_checks else_cn in
                 let else_disjuncts =
                   List.map (fun neg_c ->
                       Impl ([Terms.A (Num_atom neg_c)], else_no_arms))
                     neg_cs in
                 let joint_body =
                   And (Impl (comps_terms, then_no_arms) :: else_disjuncts) in
                 let unres = then_unres || else_unres in
                 let v, disagree = check_shared_result (joint_body, unres) in
                 let v, cause =
                   if disagree then
                     v, Some "recursive calls cannot share a result that depends on their argument"
                   else if v <> Guard_checks then v, None else
                   match check_caller comps_raw ((comps_terms, conjoin_lets then_no_arms) ::
                       List.map (fun c -> [Terms.A (Num_atom c)], conjoin_lets else_no_arms)
                         neg_cs) unres with
                   | None -> Guard_checks, None
                   | Some (Guard_check_undecided msg as v) | Some (Guard_fails (Some msg) as v) ->
                     v, Some msg
                   | Some v -> v, None in
                 if has_missing then
                   (match v with
                    | Guard_fails _ as f -> f, cause
                    | _ -> Guard_check_undecided "comparison has no integer complement", None)
                 else v, cause
             | _ -> Guard_checks, None in
           (* What the equations and bounds of an arm fix, given which
              variables the arm cannot choose. A requirement can make them
              inconsistent, so the type equations alone are the fallback. *)
           let solve_facts ~known facts =
             let solve facts =
               let inner = VarSet.diff (fvs_formula facts) known in
               let q = {empty_q with
                        uni_v = (fun v -> not (VarSet.mem v inner));
                        cmp_v = guard_scope_order (fun v ->
                            if VarSet.mem v inner then 1 else 0)} in
               match separate_subst ~bvs:inner ~apply:true q facts with
               | exception (Contradiction _ | NoAnswer _ | NumDefs.Projection_limit _
                           | NumLogic.Nonlinear_elimination
                           | NumDefs.Coefficient_overflow _) -> None
               | arm_sb, _ -> Some arm_sb in
             match solve facts with
             | Some _ as solved -> solved
             | None ->
               solve (List.filter (function Terms.A _ -> false | _ -> true) facts) in
           let arm_facts previous cn =
             let collect = collect_plain_lets (fun acc atom ->
                 match atom with
                 | Eqty (a, b, _) when typ_is_type a && typ_is_type b -> atom :: acc
                 | Terms.A (Num_atom _) -> atom :: acc
                 | _ -> acc) in
             (* The answer has typed every package, so a RHS that is
                still a variable, such as a discarded recursive
                call's, opens none. *)
             let plain = function TCons (Extype _, _) -> false | _ -> true in
             match close_plain_lets ~plain ~use_quants:false ~solve:Fun.id
                     empty_q collect (cn_and (A previous) cn) with
             | exception Contradiction _ -> previous
             | facts -> facts in
           (* The [then] arm checks without a guard, but the arms may give one
              result, and their calls share it, only under some guard. The
              equations of an arm decide this, with the bounds on what the arm
              leaves open, such as a callee's result between two bounds. A
              bound on known indices alone is a requirement of the arm.
              Dropping the requirements that [droppable] admits, or [any] bound
              that it does, weakens the check, so a disagreement that remains
              is real. The unsolved predicates of definitions local to the arm
              stay: nothing else says what these return, and the check is
              undecided where it can reach one. *)
           let outer = VarSet.diff all_enclosing open_result in
           let relax_arm ?(any = false) ~droppable cn =
             let rec scope known previous cn =
               let facts = arm_facts previous cn in
               let arm_sb = Option.value ~default:VarMap.empty (solve_facts ~known facts) in
               let keep = function
                 | Terms.A (Num_atom _) as a
                   when droppable a
                        && (any || VarSet.subset (fvs_atom (subst_atom arm_sb a)) known) -> []
                 | a -> [a] in
               let rec go cn = match ordinary_let cn, cn with
                 | Some _, Or (v, brs, c) -> Or (v, brs, go c)
                 | _, A phi -> A (List.concat_map keep phi)
                 | _, And cs -> And (List.map go cs)
                 | _, Ex (vs, c) -> Ex (vs, go c)
                 | _, Impl ([], c) -> go c
                 | _, Impl (f, c) -> Impl (f, scope known facts c)
                 | _, All (vs, c) -> All (vs, scope (VarSet.union vs known) facts c)
                 | _, Or (v, brs, c) ->
                   let opened = List.fold_left (fun acc (vs, _, _, _) ->
                       VarSet.union vs acc) known brs in
                   Or (v, List.map (fun (vs, c1, f, cb) -> vs, go c1, f, cb) brs,
                       scope opened facts c)
                 | _, (ArmCheck _ | RigidInhab _) -> cn in
               go cn in
             scope outer [] (strip_arm_checks cn) in
           (* What the equations of an arm say, whether asserted, premises or
              alternatives of a let: the types they give type variables, and the
              sets of variables they link. An equation links the indices at each
              position of its two types, and a bound the indices it mentions. *)
           let read_arm cn =
             let links = ref [] and types = ref VarMap.empty in
             let rec resolve t = match t with
               | TVar v when VarMap.mem v !types -> resolve (VarMap.find v !types)
               | TVar _ | Alien _ -> t
               | TCons (c, args) -> TCons (c, List.map resolve args)
               | Fun (a, r) -> Fun (resolve a, resolve r) in
             let link vs = links := vs :: !links in
             let unknown t = function
               | TVar v -> var_sort v = Type_sort && not (VarSet.mem v (fvs_typ t))
               | _ -> false in
             let rec unify a b = match resolve a, resolve b with
               | TVar u, TVar v when u = v -> ()
               | TVar v as a, t when unknown t a -> types := VarMap.add v t !types
               | t, (TVar v as b) when unknown t b -> types := VarMap.add v t !types
               | TCons (c, args), TCons (d, args')
                 when c = d && List.compare_lengths args args' = 0 ->
                 List.iter2 unify args args'
               | Fun (a, r), Fun (a', r') -> unify a a'; unify r r'
               | a, b -> link (VarSet.union (fvs_typ a) (fvs_typ b)) in
             let read = List.iter (function
                 | NotEx _ -> ()
                 | Eqty (a, b, _) -> unify a b
                 | a -> link (fvs_atom a)) in
             let rec walk = function
               | A phi -> read phi
               | And cs -> List.iter walk cs
               | Ex (_, c) | All (_, c) -> walk c
               | Impl (prem, c) -> read prem; walk c
               | Or (_, brs, c) ->
                 List.iter (fun (_, c1, prem, _) -> walk c1; read prem) brs; walk c
               | ArmCheck _ | RigidInhab _ -> () in
             walk cn; resolve, !links in
           let plain_if = match gh.gh_else_open, gh.gh_else, else_body_opt with
             | Some open_cn, Some (_, else_chis, _), Some (else_cn, else_unres)
               (* A constant guard leaves an arm dead, where that is allowed. *)
               when !nodeadcode || !force_nodeadcode ->
               Some ((open_cn, else_chis), else_cn, else_unres)
             | _ -> None in
           (* Which bounds of the [else] arm a comparison of the arms may drop:
              only those that cannot restrict its result, nor the result of a
              recursive call or of a definition that may pass one on. A wrong "no guard needed" misleads, while an undecided
              report claims nothing. The equations and bounds of the arm link
              the indices that a bound can restrict. A bound is found again by
              its location, which the uses of one definition share: it stays if
              any bound there is linked. *)
           let droppable ((result, open_cn), chis) =
             (* The locations of the asserted bounds linked to [start], which
                is given those bounds. *)
             let linked cn start =
               let resolve, links = read_arm cn in
               let opened vs = VarSet.diff
                   (fvs_typs (List.map (fun v -> resolve (TVar v)) (VarSet.elements vs)))
                   outer in
               let links = List.map opened links in
               let rec close reached =
                 let next = List.fold_left (fun acc vs ->
                     if VarSet.disjoint vs acc then acc else VarSet.union vs acc)
                     reached links in
                 if VarSet.equal next reached then reached else close next in
               let bounds = List.filter_map (function
                   | Asserted _, (Terms.A _ as a) -> Some (atom_loc a, fvs_atom a)
                   | _ -> None) (positioned_atoms ~lets:(ref VarSet.empty) [] cn) in
               let reached = close (opened (start bounds)) in
               List.filter_map (fun (loc, vs) ->
                   if VarSet.disjoint (opened vs) reached then None else Some loc) bounds in
             (* First the bounds on the results of calls. The arm is read with
                these results open, since a bound on a result that something
                else fixes reads as one on known indices. A type variable is
                opened as well: a loop of type [r → r] ties its result to its
                argument. *)
             let results = ref [] in
             let rec open_return = function
               | Fun (a, r) -> Fun (a, open_return r)
               | r ->
                 let r = erase_index_args (ref VarSet.empty) r in
                 let _, ren = freshening (VarSet.elements (fvs_typ r)) in
                 let r = hvsubst_typ ren r in
                 results := r :: !results; r in
             (* The calls of an inferred definition share its predicate. The
                type of a written one is at the call itself. *)
             let open_calls = List.map (fun (i, (vs, phi) as call) ->
                 if not (List.mem i gh.gh_passing) then call else
                   i, (vs, List.map (function
                       | Eqty (t, t', loc) when t = tdelta || t' = tdelta ->
                         let arrow = if t = tdelta then t' else t in
                         Eqty (tdelta, open_return (subst_typ typ_sb arrow), loc)
                       | a -> a) phi)) calls in
             let opened_cn = map_asserted (fun phi ->
                 A (List.map (function
                     | Eqty (Fun _ as arrow, t, loc) when List.mem loc !(gh.gh_calls) ->
                       Eqty (open_return arrow, t, loc)
                     | a -> a) phi)) open_cn in
             let on_calls = linked (fst (build_body ~calls:open_calls opened_cn chis))
                 (fun _ -> fvs_typs !results) in
             (* Then those that can restrict the arm's result, or the indices
                of a bound found first: a bound on a call's argument can, once
                the call's own type ties its result to it. [cn] is the arm to
                compare. *)
             fun cn ->
               let kept = on_calls @ linked cn
                   (List.fold_left (fun acc (loc, vs) ->
                        if List.mem loc on_calls then VarSet.union vs acc else acc)
                       (VarSet.singleton result)) in
               fun a -> not (List.mem (atom_loc a) kept) in
           let droppable = lazy (match plain_if with
               | Some (else_arm, _, _) -> droppable else_arm
               | None -> fun _ _ -> false) in
           (* Whether the arms return no index. Only they may give the goal a
              type. *)
           let unindexed_result = lazy (match plain_if with
               | None -> false
               | Some (((result, open_cn), chis), _, _) ->
                 let goal = A [Eqty (raw_goal, TVar result, h.hole_loc)] in
                 let resolve, _ = read_arm
                     (And [goal; fst then_body; fst (build_body open_cn chis)]) in
                 unindexed (resolve raw_goal)) in
           (* The [else] arm at the result of the goal. The bounds on a result
              are kept even where the goal fixes it. *)
           let else_arm_cn ?calls ?(relax = Fun.id) ((result, open_cn), chis) =
             let cn, unres = build_body ?calls open_cn chis in
             map_asserted (fun phi ->
                 A (subst_formula (VarMap.singleton result (raw_goal, dummy_loc)) phi))
               (relax cn), unres in
           (* It without the droppable bounds on known indices, which are only
              requirements on its arguments. The others stay, even where the
              check cannot decide them, unless the arms return no index that a
              bound could restrict. *)
           let relax_else arm =
             else_arm_cn arm ~relax:(fun cn ->
                 relax_arm cn ~any:(Lazy.force unindexed_result)
                   ~droppable:(Lazy.force droppable cn)) in
           (* The result an arm forces on every path through it. *)
           let forced_result r cn =
             Option.bind (solve_facts ~known:outer (arm_facts [] cn)) (fun arm_sb ->
                 let t = subst_typ arm_sb (TVar r) in
                 if VarSet.subset (fvs_typ t) outer then Some t else None) in
           (* Whether the arms give one result under the guard [comps_raw],
              where the hole's type is known up to its indices, and whether that
              result meets [result_bounds]. Inference needs one index for both
              arms, so the solver must find one: a correct edit is lost where it
              does not. The edit stays in two cases. The solver may be undecided
              for another reason, even about the arms alone. And where a
              requirement contains [max] or [min], the search for one index
              cannot tell, and only a definite failure withholds the edit.
              Nothing that goes wrong after the solver's answer changes it. *)
           let check_known_type comps_raw =
             match gh.gh_kind, gh.gh_ex_link, else_body_opt, comps_raw with
             | Guard_if, None, Some (else_cn, else_unres), [comp]
               when VarSet.is_empty ex_typ_enclosing ->
               let then_cn, then_unres = then_body in
               let resolve = subst_formula typ_sb in
               let bounds_on result = List.map (fun (under, a) ->
                   resolve under, List.hd (resolve [a])) (result_bounds result) in
               let requirement result =
                 let bounds = List.filter (fun (under, _) ->
                     VarSet.for_all (fun v -> VarSet.mem v all_enclosing || q.uni_v v)
                       (fvs_formula under)) (bounds_on result) in
                 let later, own = VarSet.partition q.uni_v (VarSet.diff
                     (fvs_formula (List.concat_map (fun (under, a) -> a :: under) bounds))
                     enclosing_vars) in
                 (* An instance that nobody constrains, such as the one a
                    definition must have, says nothing of the result, and the
                    solver may not decide it beside the rest. *)
                 let plain, premised = List.partition (fun (under, _) -> under = []) bounds in
                 let private_set = VarSet.diff own (fvs_formula
                     (List.concat_map (fun (under, a) -> a :: under) premised)) in
                 let _, plain = Contract.elim_linear_private ~private_set
                     (List.map snd plain) in
                 let hidden a = VarSet.inter private_set (fvs_atom a) in
                 let shown, apart = List.partition (fun a ->
                     VarSet.is_empty (fvs_atom a) || not (VarSet.equal (hidden a) (fvs_atom a)))
                     plain in
                 let reached = connected_by hidden
                     (List.fold_left (fun vs a -> VarSet.union vs (hidden a)) VarSet.empty shown)
                     apart in
                 let bounds = List.map (fun a -> [], a) (shown @ reached) @ premised in
                 All (later, Ex (own, And (clauses_by_premise bounds))) in
               let indices = VarSet.elements (VarSet.filter (fun v -> var_sort v = Int_sort)
                   (VarSet.inter ex_enclosing (fvs_typ raw_goal))) in
               let attempt default f = try f () with
                 | Contradiction _ | NoAnswer _ | NumLogic.Projection_limit _
                 | NumLogic.Nonlinear_elimination | NumDefs.Coefficient_overflow _ -> default in
               (* An arm may force some of the indices only. *)
               let results cn = List.filter_map (fun v ->
                   Option.map (fun t -> Eqty (TVar v, t, h.hole_loc))
                     (attempt None (fun () -> forced_result v cn))) indices in
               (* A requirement can make the result a [min] or [max]. *)
               let linear = attempt true (fun () -> List.for_all (function
                   | Terms.A (Num_atom NumDefs.(Opti _ | Subopti _)) -> false
                   | _ -> true) (base_requires_raw @ List.map snd (bounds_on []))) in
               let of_then = results then_cn and of_else = results else_cn in
               let side prem cn result =
                 Impl (prem, And [strip_arm_checks cn; requirement result]) in
               let holds c = [Terms.A (Num_atom c)] in
               let arms then_arm else_arm = then_arm (holds comp) then_cn ::
                                            Option.fold ~none:[] ~some:(fun c ->
                                                [else_arm (holds c) else_cn])
                                              (NumDefs.int_complement comp) in
               (* The arms with the requirement, at the result of each arm or at
                  the one given. *)
               let sides result =
                 let at own prem cn = side prem cn (Option.value result ~default:own) in
                 arms (at of_then) (at of_else) in
               let alone _ =
                 let arm prem cn = Impl (prem, strip_arm_checks cn) in arms arm arm in
               (* The solver tries the terms that the arms give. Where these
                  differ by a constant, a linear result can also lie between
                  them: the one of the [then] arm where the sides of [comp] are
                  equal, and the one of the [else] arm a step beyond. *)
               let between () =
                 let normal t = NumLogic.num_of (norm_num_typ (num t)) in
                 let step l r t e = match normal (NumDefs.diff e t) with
                   | NumDefs.Cst (k, 1) -> Some (num (normal
                       (NumDefs.add t (NumDefs.scale_term k 1 (NumDefs.diff l r)))))
                   | _ -> None in
                 match comp with
                 | NumDefs.Leq (l, r, _) ->
                   List.concat_map (function
                       | Eqty (v, t, lc) -> List.filter_map (function
                           | Eqty (v', e, _) when v = v' ->
                             Option.map (fun t -> Eqty (v, t, lc))
                               (step l r (NumLogic.num_of t) (NumLogic.num_of e))
                           | _ -> None) of_else
                       | _ -> []) of_then
                 | _ -> [] in
               let ask cns = attempt Index_undecided (fun () ->
                   gs.gs_one_index (wrap_body (And (cns ()), then_unres || else_unres))) in
               let agree arms = match ask (fun () -> arms None) with
                 | Index_not_found ->
                   (match attempt [] between with
                    | [] -> Index_not_found
                    | result ->
                      match ask (fun () -> A result :: arms (Some result)) with
                      | One_index -> One_index
                      | _ -> Index_not_found)
                 | answer -> answer in
               let answer = if linear then
                   match agree sides with
                   | Index_undecided -> agree alone
                   | answer -> answer
                 else
                   match ask (fun () -> sides None) with
                   | No_index -> No_index
                   | _ -> Index_undecided in
               let reason other =
                 if List.for_all (fun result ->
                     ask (fun () -> [A result; requirement result]) = No_index) [of_then; of_else]
                 then "neither branch gives a result that meets the requirements on it"
                 else other in
               (match answer with
               | One_index | Index_undecided -> Guard_checks, None
               | No_index ->
                 let msg = reason "the result differs between the branches under this guard" in
                 Guard_fails (Some msg), Some msg
               | Index_not_found ->
                 let msg = reason "no one result was found for both branches under this guard" in
                 Guard_check_undecided msg, Some msg)
             | _ -> Guard_checks, None in
           let forced_msg = "the result the arms force" in
           (* Give the arms the result [t], and let it follow the arguments of
              the loop, if there is one: each call returns [t] at its own
              arguments. Returns the constraints of the [then] arm and of both
              arms, and the callers' verdict. The [else] arm is whole: this
              supports a "no guard needed" that nothing else does. *)
           let follow ?(relax = strip_arm_checks) r t else_arm =
             let returns = VarMap.singleton r (t, dummy_loc) in
             (* An assertion in the loop's body names an argument by a premise
                variable of its own, which the arrow can mention instead. *)
             let contract l =
               let params = in_scope l.params in
               let argument = List.fold_left (fun ren -> function
                   | Terms.A (Num_atom NumDefs.(Eq (Lin (1, 1, a), Lin (1, 1, b), _))) ->
                     (match VarSet.mem a params, VarSet.mem b params with
                      | true, false -> VarMap.add b a ren
                      | false, true -> VarMap.add a b ren
                      | _ -> ren)
                   | _ -> ren) VarMap.empty entry_prem_raw in
               subst_typ returns (hvsubst_typ argument (subst_typ typ_sb l.arrow)) in
             let params l = VarSet.elements (in_scope l.params) in
             let calls = match loop with
               | None -> calls
               | Some l ->
                 (* The loop keeps its other premises, at its own result. *)
                 let vs, phi = Option.value ~default:([], []) (List.assoc_opt l.loop_id calls) in
                 let vs, ren = freshening (r :: vs) in
                 (l.loop_id, (vs @ params l,
                              Eqty (TVar delta, contract l, dummy_loc) :: hvsubst_formula ren phi))
                 :: List.remove_assoc l.loop_id calls in
             let returning cn = And [A [Eqty (TVar r, t, dummy_loc)]; cn] in
             (* As for the identity, a caller's own obligations on the
                indices it leaves private must hold there. A private
                argument index is recovered like a result's. *)
             let callers l =
               let equate use =
                 let _, ren = freshening (params l) in
                 let rec go acc = function
                   | Fun (a, c), Fun (a', c') -> go (Eqty (a, a', dummy_loc) :: acc) (c, c')
                   | TVar v, _ when open_caller_result v -> acc
                   | c, c' -> Eqty (c, c', dummy_loc) :: acc in
                 let eqs = go [] (subst_typ typ_sb use, hvsubst_typ ren (contract l)) in
                 eqs, List.fold_left (fun acc -> function
                     | Eqty (t, _, _) -> VarSet.union acc (fvs_typ t)
                     | _ -> acc) VarSet.empty eqs in
               let equations, used = List.split (List.map equate l.callers) in
               let used = List.fold_left VarSet.union VarSet.empty used in
               let universal, private_vars =
                 VarSet.partition fixed (VarSet.diff used all_enclosing) in
               match recover private_vars with
               | None -> Guard_check_undecided "unresolved caller index"
               | Some obligations ->
                 check_callers ~universal ~result:forced_msg
                   (List.concat equations) obligations in
             let then_cn, u1 =
               let cn, unres = build_body ~calls gh.gh_then_cn gh.gh_then_chis in
               returning (relax cn), unres in
             let else_cn, u2 = else_arm_cn ~calls else_arm in
             (then_cn, u1), (And [then_cn; returning else_cn], u1 || u2),
             lazy (match loop with None -> Guard_checks | Some l -> callers l) in
           let compare (cn, unres) =
             check_shared_result ~use_checks:[] (cn, unres) in
           let check arms = gs.gs_check_branch (wrap_body ~use_checks:[] arms) in
           (* Inference may specialize an inferred parameter's index, but no
              values of the indices make such a constraint hold. *)
           let never_holds (cn, unres) =
             match gs.gs_check_branch {
                 gb_cn = Ex (VarSet.union all_enclosing ex_enclosing, cn);
                 gb_has_unresolved_local_pred = unres} with
             | Guard_fails _ -> true
             | Guard_checks | Guard_check_undecided _ -> false in
           (* A comparison of indices that nothing bounds leaves the [else]
              arm a half-space of arguments. The claim stops at such
              comparisons: an operand can bring a bound of its own, as
              [(assert num k <= 0; k + 1) <= 0] does. A result varying linearly
              with the arguments still varies there, so no other linear result
              types the loop. A relation such as [m = max (k, 1)] could, but
              inference finds one for the existential result of an [eif] only.
              A premise or bound may narrow the arguments until a guard fixes
              the result. [fixed] holds the indices whose bounds do not
              matter. *)
           let unbounded ~fixed cns =
             let lets = ref VarSet.empty in
             let atoms = List.fold_left (positioned_atoms ~lets)
                 (List.map (fun a -> Premise, a) (entry_prem_raw @ base_requires_raw))
                 cns in
             List.for_all (fun (pos, a) ->
                 match pos, a with
                 | _, NotEx _ | Asserted _, Eqty _ -> true
                 | _ -> VarSet.subset (fvs_atom a) fixed) atoms in
           (* No comparison helps two arms that differ at every index. *)
           let differ_everywhere joint else_cn =
             unbounded ~fixed:VarSet.empty [fst then_body; else_cn] && never_holds joint in
           let check_unguarded_result () = match plain_if with
             | None -> Result_shared
             | Some (((result, open_cn), else_chis as else_arm), else_cn, else_unres) ->
               let then_cn, then_unres = then_body in
               let unres = then_unres || else_unres in
               let both = And [strip_arm_checks then_cn; fst (relax_else else_arm)] in
               (* A caller may fix the result. Set aside, it cannot hide that
                  the calls disagree. *)
               let verdict, between_calls = compare (both, unres) in
               (* An undecided check does not say which of the two it is. *)
               let between_calls = between_calls || match verdict with
                 | Guard_check_undecided _ -> not (VarSet.is_empty instance_vars)
                 | Guard_checks | Guard_fails _ -> false in
               (* The check holds the types of inferred parameters fixed, so it
                  refuses an arm that alone gives one its structure, or arms
                  that return two parameters inference gives one type. Every
                  guard leaves both arms in the program, so what their type
                  equations force on a parameter can be assumed, for any
                  index. *)
               let agree_on_shapes () =
                 let erase = erase_index_args (ref VarSet.empty) in
                 let inferred = VarSet.filter (fun v ->
                     var_sort v = Type_sort && not (VarSet.mem v unowned)
                     && not (VarSet.mem v rigid_raw)) outer in
                 let equations acc phi = List.fold_left (fun acc -> function
                     | Eqty (a, b, loc) when typ_is_type a && typ_is_type b ->
                       Eqty (erase a, erase b, loc) :: acc
                     | _ -> acc) acc phi in
                 let rec collect acc = function
                   | A phi -> equations acc phi
                   | And cs -> List.fold_left collect acc cs
                   | Ex (_, c) | All (_, c) -> collect acc c
                   | Impl (prem, c) -> collect (equations acc prem) c
                   (* Only one alternative of a let holds, so none is a fact. *)
                   | Or (_, _, c) -> collect acc c
                   | ArmCheck _ | RigidInhab _ -> acc in
                 match solve_facts ~known:(VarSet.diff outer inferred)
                         (collect [] both) with
                 | None -> false
                 | Some sb ->
                   (* A type that stays unknown can still be that of two
                      parameters. *)
                   let shapes, _ = VarSet.fold (fun v (eqs, unknown) ->
                       let shape t = Eqty (TVar v, t, h.hole_loc) :: eqs in
                       match VarMap.find_opt v sb with
                       | Some (TVar u, _) when not (VarSet.mem u outer) ->
                         (match VarMap.find_opt u unknown with
                          | Some first -> shape first, unknown
                          | None -> eqs, VarMap.add u (TVar v) unknown)
                       | Some (t, _) -> shape (erase t), unknown
                       | None -> eqs, unknown) inferred ([], VarMap.empty) in
                   let own = VarSet.diff (fvs_formula shapes) all_enclosing in
                   shapes <> []
                   && fst (compare (All (own, Impl (shapes, both)), unres))
                      = Guard_checks in
               match verdict with
               | Guard_checks -> Result_shared
               | _ when agree_on_shapes () -> Result_shared
               | _ ->
                 let gave_up = function
                   | Guard_check_undecided msg -> Some msg
                   | Guard_checks | Guard_fails _ -> None in
                 let needs_guard reason =
                   Result_guarded ((if between_calls then Calls else Branches), reason) in
                 let unknown = match gave_up verdict with
                   | Some msg -> Result_unknown msg
                   | None -> needs_guard None in
                 match VarSet.elements open_result with
                 | [r] ->
                   let from_else = forced_result r else_cn in
                   let forced = match from_else with
                     | Some _ -> from_else
                     | None -> forced_result r then_cn in
                   (match Option.map (fun t ->
                       let then_arm, joint, callers = follow r t else_arm in
                       then_arm, joint, check joint, callers) forced with
                    | None -> unknown
                    | Some (_, _, Guard_checks, callers) ->
                      (match Lazy.force callers with
                       | Guard_checks -> Result_shared
                       | Guard_fails _ -> Result_unknown (could_not_verify forced_msg)
                       | Guard_check_undecided msg -> Result_unknown msg)
                    | Some (then_arm, joint, refusal, _) ->
                      match from_else with
                      (* Calls differ only in their arguments. A guard can
                         still pick those at which they agree, as [k = m] does
                         for [if ? then g m k else k]. *)
                      | Some t when between_calls
                                 && not (VarSet.disjoint (fvs_typ t) instance_vars)
                                 && unbounded ~fixed:(VarSet.diff all_enclosing instance_vars)
                                   [then_cn; else_cn]
                                 && never_holds then_arm ->
                        Result_differs Calls
                      | Some _ when not between_calls && differ_everywhere joint else_cn ->
                        Result_differs Branches
                      | _ ->
                        needs_guard (match gave_up refusal with
                            | None -> gave_up verdict
                            | reason -> reason))
                 (* The [else] arm fails to give a result fixed elsewhere. *)
                 | _ ->
                   if not between_calls && differ_everywhere (both, unres) else_cn
                   then Result_differs Branches else unknown in
           (* A [then] arm that cannot return the result of its own recursive
              call, as [g (k - 1) + 1], may still return the one the [else] arm
              gives, once that follows the arguments. *)
           let retry_else_result () = match plain_if, loop, VarSet.elements open_result with
             | Some (else_arm, else_cn, _), Some _, [r] ->
               Option.bind (forced_result r else_cn) (fun t ->
                   let _, joint, callers =
                     follow ~relax:(relax_arm ~droppable:(fun _ -> true)) r t else_arm in
                   if check joint = Guard_checks && Lazy.force callers = Guard_checks then
                     let then_arm, _, _ = follow ~relax:Fun.id r t else_arm in
                     match gs.gs_abduce ~guard_vars ~entry_prem:entry_prem_raw
                             (wrap_body ~use_checks:[] then_arm) with
                     | Guard_no_guard_needed -> Some Result_shared
                     | Guard_abduced _ -> Some Result_follows_else
                     | Guard_abduce_failed _ | Guard_abduce_undecided _ -> None
                   else if differ_everywhere joint else_cn
                   then Some (Result_differs Branches) else None)
             | _ -> None in
           let report_unguarded result =
             unguarded := Some result;
             let outcome = match result with
               | Result_shared -> Holes.Guard_not_needed
               | Result_differs _ -> Holes.Guard_failed
               | Result_unknown _ | Result_follows_else | Result_guarded _ ->
                 Holes.Guard_undecided in
             let else_status =
               if result = Result_shared && gh.gh_else <> None
               then Some Holes.Else_unreachable else None in
             mk_guard outcome ~comparisons:[] ~carriers:[] ~else_status ~edit:None
               ~reason:(unshared_result_reason result) in
           let report_abduced comps_raw ~else_status ~cause =
             let display_index v = norm_num_typ (hvsubst_typ rename (name_typ (TVar v))) in
             let comps_shown = List.map (fun comp ->
                 let named = NumDefs.hvsubst_atom nice_sb comp in
                 let solved = NumDefs.subst_atom ~scale:scale_num num_v_unbox top_elim named in
                 let shown = NumDefs.hvsubst_atom rename solved in
                 if solved = named then shown else norm_numeric_atom shown) comps_raw in
             let shown_locals = List.filter (fun b -> b.Holes.local) outer_report.Holes.bindings in
             let ordered_vars =
               let acc = ref [] in
               List.iter (NumDefs.iter_terms (NumDefs.iter_term_vars (fun v ->
                   if not (List.mem v !acc) then acc := v :: !acc))) comps_shown;
               List.rev !acc in
             let carriers = List.filter_map (fun v ->
                 let bs = List.filter_map (fun b ->
                     let vs, _, ty = b.Holes.scheme in
                     let fvs = VarSet.diff (fvs_typ ty) (vars_of_list vs) in
                     if VarSet.mem v fvs then Some (b.Holes.name, ty) else None)
                     shown_locals in
                 if bs = [] then None
                 else Some { Holes.carrier_var = v; carrier_bindings = bs })
                 ordered_vars in
             let entry_num_raw = numeric entry_prem_raw in
             let edit, reason = match comps_raw with
               | [single_raw] ->
                 (match else_status with
                  | Some (Holes.Else_fails _ | Holes.Else_undecided _) when cause <> None ->
                    None, cause
                  | Some (Holes.Else_fails _) ->
                    None, Some "else branch does not check under the negation"
                  | Some (Holes.Else_undecided msg) ->
                    None, Some ("else branch is undecided under the negation (" ^ msg ^ ")")
                  | Some Holes.Else_unreachable ->
                    None, Some "else branch is unreachable"
                  | None | Some Holes.Else_checks ->
                    (match render_guard_edit ~entry_num:entry_num_raw
                             ~raw_locals ~raw_outer ~display_index single_raw with
                     | Ok s -> Some s, None
                     | Error msg -> None, Some msg))
               | _ ->
                 None, Some (Printf.sprintf
                               "conjunction of %d comparisons; single-comparison edits only"
                               (List.length comps_raw)) in
             mk_guard Holes.Guard_abduced ~comparisons:comps_shown ~carriers
               ~else_status ~edit ~reason in
           let offers_edit = function
             | {Holes.guard = Some {guard_edit = Some _; _}; _} -> true
             | _ -> false in
           (* What a branch asks of the indices in scope, with the calls of
              inferred definitions left out: inference may give these other
              types once the branch is there. A call of the branch's own
              definition asks what its body does. The guard asks this for the
              [then] branch, or denies it for the [else] branch. Only
              inference can tell whether the comparison is enough. *)
           let propose () =
             let asked cn (chi_lo, chi_hi as chis) =
               let cn = unfold_definitions ~own:(fun i -> chi_lo < i && i <= chi_hi) cn in
               let arm = resolve_branch_cn ~skip_calls:true
                   ~chi_sb:calls ~typ_sb ~local_chis:chis cn in
               (* The solver does not follow a definition's argument to the one
                  that the call passes, where the definition compares it. *)
               let types = List.filter (function Eqty _ -> true | _ -> false)
                   (arm_facts [] (fst arm)) in
               let sb = Option.value ~default:VarMap.empty (solve_facts ~known:outer types) in
               let arm = map_asserted ~premise:(subst_formula sb)
                   (fun phi -> A (subst_formula sb phi)) (fst arm), snd arm in
               match gs.gs_abduce ~guard_vars ~entry_prem:entry_prem_raw
                       (wrap_body ~use_checks:[] arm) with
               | Guard_abduced [comp] -> Some comp
               | Guard_abduced _ | Guard_no_guard_needed
               | Guard_abduce_failed _ | Guard_abduce_undecided _ -> None in
             let denied = function
               | NumDefs.Leq (l, r, loc) ->
                 (* [l > r], with the constants together. *)
                 let l, r = NumDefs.(leq_zero_sides (add (diff r l) (Cst (1, 1)))) in
                 NumDefs.Leq (l, r, loc)
               | comp -> comp in
             let from_then = asked gh.gh_then_cn gh.gh_then_chis in
             let from_else, else_status = match gh.gh_else with
               | Some (cn, chis, _) ->
                 Option.map denied (asked cn chis), Some Holes.Else_checks
               | None -> None, None in
             List.filter offers_edit
               (List.map (fun comp -> report_abduced [comp] ~else_status ~cause:None)
                  (Option.to_list from_then @ Option.to_list from_else)) in
           match proposals with
           | Some found -> found := propose (); outer_report
           | None ->
           match gs.gs_abduce ~guard_vars ~entry_prem:entry_prem_raw
                   ?else_input:else_input_opt then_input with
           | Guard_abduce_failed msg ->
             (match retry_else_result () with
              | Some result -> report_unguarded result
              | None ->
                mk_guard Holes.Guard_failed ~comparisons:[] ~carriers:[]
                  ~else_status:None ~edit:None ~reason:(Some msg))
           | Guard_abduce_undecided msg ->
             mk_guard Holes.Guard_undecided ~comparisons:[] ~carriers:[]
               ~else_status:None ~edit:None ~reason:(Some msg)
           | Guard_no_guard_needed ->
             if unwritten_eif_unconstrained then
               mk_guard Holes.Guard_undecided ~comparisons:[] ~carriers:[]
                 ~else_status:None ~edit:None
                 ~reason:(Some "unwritten eif has no written existential result type")
             else
               report_unguarded (check_unguarded_result ())
           | Guard_abduced comps_raw ->
             let else_status, cause = match gh.gh_else, else_input_opt with
               | None, _ -> None, None
               | Some _, None when else_has_holes ->
                 Some (Holes.Else_undecided "else branch contains an unresolved hole"), None
               | Some _, Some ei ->
                 let v_else = gs.gs_check_else_negation ~comparisons:comps_raw ei in
                 let v_final, cause = match v_else with
                   | Guard_checks when unwritten_eif_unconstrained ->
                     Guard_check_undecided "unwritten eif has no written existential result type", None
                   | Guard_checks ->
                     (match check_joint_if_result comps_raw with
                      | Guard_checks, None ->
                        check_known_type comps_raw
                      | verdict -> verdict)
                   | v -> v, None in
                 (match v_final with
                  | Guard_checks -> Some Holes.Else_checks
                  | Guard_fails msg -> Some (Holes.Else_fails msg)
                  | Guard_check_undecided msg -> Some (Holes.Else_undecided msg)), cause
               | Some _, None -> None, None in
             let report = report_abduced comps_raw ~else_status ~cause in
             match else_status with
             (* The branches of an unwritten [eif] have no package here, so this
                check cannot tell what the [eif] returns. [fill_guard] packs
                them, and inference can then test the comparison. *)
             | Some (Holes.Else_undecided _) when unwritten_eif_unconstrained ->
               {report with proposals = lazy (List.filter offers_edit
                   [report_abduced comps_raw ~else_status:(Some Holes.Else_checks)
                      ~cause:None])}
             | _ -> report)
    | None ->
    match h.hole_cases, raw_scrut_opt, scrut_shown_opt with
    | None, _, _ -> outer_report
    | Some (scrut_var, site), Some raw_scrut, Some scrut_shown ->
      let used =
        let add_names = List.fold_left (fun s n -> Strings.add n s) in
        let base =
          add_names (add_names Strings.empty (List.map fst h.hole_gamma))
            (List.map fst h.hole_outer) in
        match site with
        | Holes.Whole _ -> base
        | Holes.Field { pat; _ } -> add_names base (pat_vars [] pat) in
      let local_preconds =
        resolve (List.concat_map (fun o ->
            match Lazy.force o with Local_precond (a, _) -> [a] | _ -> [])
            h.hole_scope) in
      let arm_specs = match raw_scrut with
        | TCons (d, arg_tys) ->
          (match constructors d with
           | Unsplittable msg -> Error msg
           | Tuple_family ->
             let arity = List.length arg_tys in
             if arity = 1 then
               Error "singleton tuple type Tuple cannot be split"
             else
               Ok [tuple, `Tuple arity]
           | Constructors cs ->
             Ok (List.map (fun c -> c.c_name, `Cns c) cs))
        | TVar _ -> Error "the scrutinee's type is not determined"
        | Fun _ -> Error "cannot split on a function type"
        | Alien _ -> Error "cannot split on an index term" in
      let arms, reason = match arm_specs with
        | Error msg -> [], Some msg
        | Ok specs ->
          let build_arm (c_name, spec) =
            let bs, prem, raw_field_tys = match spec with
              | `Tuple arity ->
                let bs, eq, argtys = tuple_premises arity scrut_var h.hole_loc in
                bs, [eq], argtys
              | `Cns c -> pat_premises_of_cns c scrut_var h.hole_loc in
            let pat_given = resolve prem in
            let arm_given = pat_given @ base_given in
            let arm_q = make_arm_q bs in
            let arm_sep_opt =
              if List.exists (function CFalse _ -> true | _ -> false) arm_given then None
              else
                match unify ~use_quants:false arm_q arm_given with
                | exception Contradiction _ -> None
                | arm_sep ->
                  let body_phi = if h.hole_in_body then sch_phi else [] in
                  let sat =
                    if body_phi <> [] || local_preconds <> [] then
                      let extra =
                        subst_formula arm_sep.cnj_typ local_preconds
                        @ sep_formula arm_sep @ others arm_given in
                      let body_atoms = body_phi @ name_formula extra in
                      match check_conjunction_sat ~check_cfalse:true ~bound_base:true
                              empty_q body_atoms with
                      | Ok _ -> true
                      | Error () -> false
                    else
                      match check_sep_sat ~bound_base:true arm_sep with
                      | Ok _ -> true
                      | Error () -> false in
                  if sat then Some arm_sep else None in
            match arm_sep_opt with
            | None ->
              let wilds = List.map (fun _ -> One h.hole_loc) raw_field_tys in
              PCons (c_name, wilds, h.hole_loc), Holes.Impossible
            | Some arm_sep ->
              let resolve_field ty =
                let ty = subst_typ arm_sep.cnj_typ (subst_typ sb ty) in
                let ty = subst_typ requires_sep.cnj_typ ty in
                name_typ (subst_typ arm_sep.cnj_typ ty) in
              let field_tys = List.map resolve_field raw_field_tys in
              let names = Holes.fresh_split_binders ~used field_tys in
              let pat =
                PCons (c_name, List.map (fun n -> PVar (n, h.hole_loc)) names, h.hole_loc) in
              let env = List.combine names raw_field_tys in
              (* [env] is left-to-right; reverse before prepending so [List.rev_map]
                 in [report_resolved] preserves left-to-right field order. *)
              let arm_h = {
                h with
                hole_gamma = List.rev_map typ_to_sch env @ h.hole_gamma;
                hole_cases = None;
              } in
              (* The arm's own facts can prove a premise or a conclusion. *)
              let arm_r = try_report h.hole_loc (fun () ->
                  let groups = List.map (fun {Holes.premise; conclusion} ->
                      {ar_premise = Some premise; ar_binders = VarSet.empty;
                       ar_atoms = conclusion}) conditional in
                  match settle_arm_requires ?max_rows arm_h arm_sep base_requires groups with
                  | None -> refused h.hole_loc obs_ambiguous_msg
                  | Some (requires, conditional) ->
                    let r, _, _, _, _, _, _, _ =
                      report_resolved ?max_rows ~conditional arm_h
                        ~given:arm_given ~given_sep:arm_sep
                        ~requires ~extra_scrut:None in
                    r) in
              pat, Holes.Open arm_r in
          let guard_hole_reason = match site with
            | Holes.Field { guards; _ }
              when List.exists (fun (e1, e2) ->
                  expr_holes e1 <> [] || expr_holes e2 <> []) guards ->
              Some "cannot expand an arm whose when guard contains an unresolved hole"
            | _ -> None in
          (* A nested pattern must fit under [pat_fits] without relying on
             sibling pattern refinements (which [pat_fits] checks independently). *)
          let sibling_refinement_reason = match site, h.hole_split_outer, raw_scrut with
            | Holes.Field { binder; var_loc; pat; _ }, Some (outer_scrut, outer_scope),
              TCons (d, arg_tys) ->
              let outer_given = resolve (List.concat_map observed_with_links outer_scope) in
              let path_pat = prune_pat_to_var var_loc pat in
              let fits =
                try
                  preserving_fresh_ids (fun () ->
                      let _, path_prem, path_env = envfrag_gen_pat 0 path_pat outer_scrut in
                      let path_given = resolve path_prem @ outer_given in
                      let path_sep = unify ~use_quants:false empty_q path_given in
                      let path_ty =
                        subst_typ path_sep.cnj_typ (subst_typ sb (List.assoc binder path_env)) in
                      match path_ty with
                      | TCons (d', arg_tys') ->
                        d' = d && (d <> tuple || List.compare_lengths arg_tys' arg_tys = 0)
                      | _ -> false)
                with Contradiction _ | Not_found | Report_toplevel _ -> false in
              if fits then None
              else
                Some "field's type relies on a sibling pattern refinement, so a nested pattern \
                      cannot fit under pattern-typing rules; use an explicit nested match instead"
            | _ -> None in
          let withhold_reason = match guard_hole_reason with
            | Some _ as r -> r
            | None -> sibling_refinement_reason in
          List.map build_arm specs, withhold_reason in
      { outer_report with
        Holes.split = Some { Holes.scrutinee = scrut_shown; site; arms; reason } }
    | _ -> outer_report in
  (* The solved premises of the arms that inference checks to be reachable, and
     the facts of the packages opened on the way to each. *)
  let arms_to_reach = lazy (
    let opens cn = match let_opening cn with
      | Some (rhs, _, others, _) ->
        Option.fold ~none:[] ~some:(fun o -> o.op_equations @ o.op_facts)
          (opened rhs others)
      | None -> [] in
    let rec go under opened acc = function
      | ArmCheck _ ->
        let solved phi = stated_premises (subst_formula sb phi) in
        (solved under, solved opened) :: acc
      | A _ | RigidInhab _ -> acc
      | And cns -> List.fold_left (go under opened) acc cns
      | All (_, cn) | Ex (_, cn) -> go under opened acc cn
      | Impl (prem, cn) -> go (List.rev_append prem under) opened acc cn
      | Or (_, disjs, sub) as cn ->
        List.fold_left (fun acc (_, c_cn, _, _) -> go under opened acc c_cn)
          (go under (List.rev_append (opens cn) opened) acc sub) disjs in
    if !nodeadcode || !force_nodeadcode
    then List.sort_uniq compare (go [] [] [] item_cn) else []) in
  let solved_position (pos, a) =
    map_premises (fun under -> stated_premises (List.map solved_atom under)) pos,
    solved_atom a in
  let solved_item = per_scope (fun visible ->
    List.map solved_position (item_reading visible).ir_atoms) in
  (* Each inferred definition of the item: the variables it generalizes, the
     formula that gives its type, that type, and its type at each call with the
     call's premise. *)
  let definitions = per_scope (fun visible ->
    let atoms = solved_item visible in
    let calls = Hashtbl.create 8 in
    List.iter (function
        | Asserted under, PredVarU (i, call, _) -> Hashtbl.add calls i (under, call)
        | _ -> ()) atoms;
    List.filter_map (function
        | Premise, PredVarU (i, (TVar anchor as t), _) ->
          let vs, phi = Option.value ~default:([], []) (List.assoc_opt i chi_sb) in
          Some (add_vars vs (VarSet.singleton anchor), sb_phi_unary t phi, t,
                Hashtbl.find_all calls i)
        | _ -> None) atoms) in
  (* A solution like [item_types] where the arms can fix one type in different
     ways, as the arms for [TBool] and [TInt] do (#1358), and the types that the
     arm beneath the given premises fixes. Beneath a premise that gives a
     variable a type with no type variables, that type replaces the variable.
     This is enough for what the arm asserts, since [e] with [Bool] for [a]
     proves [a = Bool ==> e]. Any other premise is an equation, which is enough
     too. *)
  let types_by_arm = lazy (
    let asserted = List.filter_map (function
        | Asserted under, a -> Some (type_equations under, type_equations [a])
        | Alternative, a -> Some ([], type_equations [a])
        | Premise, _ -> None) (solved_item VarSet.empty) in
    let known = Hashtbl.create 8 in
    let rec in_arm = function
      | [] -> VarMap.empty
      | _ :: outer as under ->
        match Hashtbl.find_opt known under with
        | Some fixed -> fixed
        | None ->
          let rec encloses u = function
            | [] -> u = []
            | _ :: rest as under -> u = under || encloses u rest in
          let around = List.concat_map (fun (u, phi) ->
              if encloses u outer then subst_formula (in_arm u) phi else []) asserted in
          let fixed = VarMap.filter (fun v (t, _) ->
              var_sort v = Type_sort
              && VarSet.for_all (fun v -> var_sort v <> Type_sort) (fvs_typ t))
              (unify ~use_quants:false empty_q (around @ under)).cnj_typ in
          Hashtbl.add known under fixed; fixed in
    match unify ~use_quants:false empty_q (List.concat_map (fun (under, phi) ->
        subst_formula (in_arm under) (phi @ under)) asserted) with
    | exception (Contradiction _ | NoAnswer _) -> None
    | {cnj_typ; _} -> Some (
        (fun t -> subst_typ cnj_typ (tuple_package_typ (subst_typ sb t))),
        Some (fun under -> subst_typ (in_arm (type_equations (List.map solved_atom under)))))) in
  (* A type without its indices. *)
  let rec shape = function
    | TCons (c, args) -> TCons (c, List.map shape args)
    | Fun (a, b) -> Fun (shape a, shape b)
    | TVar v as t when var_sort v = Type_sort -> t
    | TVar _ | Alien _ -> num (NumDefs.Cst (0, 1)) in
  (* What the item requires of the hole's value beyond the hole itself
     (#1100). It is read from the item's constraint, so it covers uses that the
     observation graph does not follow:
     - a bound asserted on an index of the value's type;
     - the value's type at each call of a definition that generalizes it, and
       the bounds on that type. A call has a fresh instance of the scheme, so
       its equations do not reach the hole's own type.
     The first list holds plain facts, and the second holds the bounds that
     have a premise, for [settle_arm_requires]. The answer is [`Conflict] when no
     one type states what the calls require together. A bound that is itself a
     premise, or that comes from opening a package, requires nothing.
     Where a limit stops the reading, there is no telling whether the calls
     conflict. The answer is then [`Skipped], which says nothing about the hole,
     while [`Read] with two empty lists says that nothing was found. The answer
     is [`Unread] when a limit left out a call that can vary or have a bound, so
     the hole gets no report (#1334). A hole of any type gets [`Skipped] where
     [at_calls] stops, since [admits_scope] reads its calls. The answer
     is [`Unseen] when the hole's own type has a variable that a caller chooses
     outside the hole's scope.
     The answer is [`Varies], with the reason to give, when a call of a
     definition that holds the hole says something of its result that need not
     hold for the hole (#1267, #1317).
     A report may not narrow a variable that the callers choose: one of a
     written scheme, or one that a constructor pattern opens, since a caller
     packed it. In an item with such a variable, [`Read] also has a function
     that proves, for all that the report would state, that a value for the
     hole exists whatever the callers choose (#1151).
     For a guard, [result] equates the indices of the hole's type with what the
     branches give. The answer [`Bounds] then holds the bounds on the hole's
     type alone, each with its premises (#1156). They include the bounds that
     the calls of an inferred definition put on it. *)
  let item_requires ?max_rows ?(result = []) h given_sep =
    let exception Varies of string in
    let visible = opened_in_scope h given_sep in
    let {ir_atoms; ir_replaced; ir_lets = lets; _} = item_reading visible in
    let atoms = solved_item visible in
    let atoms = if ir_replaced = [] then atoms else
        List.concat (List.map2 (fun read solved ->
            match List.assq_opt read ir_replaced with
            | Some asked -> List.map solved_position asked
            | None -> [solved]) ir_atoms atoms) in
    let solve t = subst_typ given_sep.cnj_typ (tuple_package_typ (subst_typ sb t)) in
    let in_scope = fvs_typs (List.filter_map (function
        | _, ([], _, ty) -> Some (solve ty)
        | _ -> None) h.hole_gamma) in
    (* The hole's type, and its instances at the calls of the inferred
       definitions around the hole. *)
    let instances = ref [solve h.hole_goal] in
    let raw = List.map (fun (pos, a) ->
        (), map_premises (List.map solved_atom) pos, solved_atom a)
        (item_reading visible).ir_atoms in
    (* [added] and the item's atoms, then what the bodies of the definitions
       outside [known] assert at each call. The third list holds the type
       of each call that a limit left out and that can have a bound. *)
    let followed ~known added =
      (* A definition's argument can show its index in the solved type alone. *)
      let types = List.concat_map (function
          | (), Premise, (PredVarU (i, t, _) as def) when List.mem_assoc i chi_sb ->
            List.filter_map (function
                | Eqty _ as a -> Some ((), Asserted [def], a)
                | _ -> None) (sb_phi_unary t (snd (List.assoc i chi_sb)))
          | _ -> []) raw in
      let omitted = ref [] in
      let own = added @ types @ raw in
      let copies = follow_calls ~known ~bound:generalized_by ~renamed:(fun _ _ -> ())
          ~on_limit:(fun i t -> if hides_bound chi_sb i then omitted := t :: !omitted)
          ~local:(fun v -> not (VarSet.mem v in_scope)
                           && (VarSet.mem v lets || not (q.uni_v v))) own in
      own, List.drop (List.length own) copies, !omitted in
    let around = List.filter_map (fun o -> match Lazy.force o with
        | Local_precond (PredVarU (i, _, _), _) -> Some i
        | _ -> None) h.hole_scope in
    (* [at_calls] follows the calls of the definitions that hold the hole or
       generalize its type. A guard hole has its own copies. *)
    let copies, omitted, recursive_calls = if h.hole_guard <> None then [], [], [] else
        let goal_vs = fvs_typ (solve h.hole_goal) in
        let known = List.filter_map (fun (i, _) ->
            if List.mem i around || own_chi = Some i
            || not (VarSet.disjoint (generalized_by i) goal_vs)
            then Some i else None) chi_sb in
        let own, copies, omitted = followed ~known [] in
        let within i = List.exists (function PredVarU (j, _, _) -> i = j | _ -> false) in
        let calls_itself = List.sort_uniq compare (List.filter_map (function
            | (), Asserted under, PredVarU (i, _, _)
              when within i under && hides_bound chi_sb i
                   && not (List.mem i around || own_chi = Some i) -> Some i
            | _ -> None) own) in
        List.map (fun ((), pos, a) -> map_premises stated_premises pos, a) copies, omitted,
        List.filter_map (function
            | (), Asserted under, PredVarU (i, call, _)
              when List.mem i calls_itself && not (within i under) ->
              Some (stated_premises under, i, call)
            | _ -> None) (own @ copies) in
    let atoms = if h.hole_guard = None then atoms else
        let goal = solve h.hole_goal in
        let within = Option.value ~default:[] (List.find_map (function
            | (), Asserted under, _ ->
              let here = List.filter (function
                  | PredVarU (i, _, _) -> List.mem i around | _ -> false) under in
              if List.compare_lengths here around = 0 then Some here else None
            | _ -> None) raw) in
        let here = List.map (fun a -> (), Asserted within, a)
            (Eqty (goal, goal, h.hole_loc) :: result) in
        let own, copies, _ = followed ~known:[] here in
        let copies = own @ copies in
        instances := List.filter_map (function
            | (), Asserted _, Eqty (t, t', loc) when t = t' && loc = h.hole_loc -> Some t
            | _ -> None) copies;
        List.map (fun ((), pos, a) -> map_premises stated_premises pos, a) copies in
    let fixed v = VarSet.mem v in_scope || VarSet.mem v nice_names
                  || q.uni_v v && not (VarSet.mem v lets) in
    (* The equation between a product, or an index of another sort, and an index
       of the hole stays one between types, which a let's own variable can
       stand between. *)
    let index_equations_of a =
      List.filter (function Terms.A _ -> true | _ -> false) (match a with
          | Eqty (t1, t2, loc) -> index_equations loc [] (t1, t2)
          | _ -> []) in
    (* An integer has one index wherever it is used (#1151). The equations that
       do not define a call's own variable are left. *)
    let atoms, copies, definitions, one_index, solve_calls, solve_call =
      let definitions = definitions visible in
      let equations = if h.hole_guard <> None then [] else
          List.concat_map (fun (_, _, _, calls) ->
              match List.filter_map (function
                  | _, (TCons (CNam "Integer", _) as call) -> Some call
                  | _ -> None) calls with
              | [] -> []
              | call :: calls -> List.concat_map (fun call' ->
                  index_equations_of (Eqty (call, call', h.hole_loc))) calls) definitions in
      let bound = List.fold_left (fun vs (bound, _, _, _) -> VarSet.union bound vs)
          (fvs_typ (solve h.hole_goal)) definitions in
      let own v = not (fixed v || VarSet.mem v bound) in
      (* The bounds of a call are read off its own variables, so neither a number
         nor an index that the callers choose replaces them. *)
      let between_calls, others = List.partition (fun a ->
          let vs = fvs_atom a in
          VarSet.cardinal vs > 1 && VarSet.for_all own vs) equations in
      let solve_calls, between_calls = define_away own between_calls in
      let solve_call t = match solve_calls [Eqty (t, t, h.hole_loc)] with
        | [Eqty (t, _, _)] -> t
        | _ -> t in
      let subst = List.map (fun (pos, a) ->
          map_premises solve_calls pos, List.hd (solve_calls [a])) in
      subst atoms, subst copies,
      List.map (fun (bound, phi, def, calls) ->
          let calls = List.map (fun (under, call) ->
              solve_calls under, solve_call call) calls in
          (* So its type at one use holds wherever another use is reached. *)
          bound, phi, def, List.map (function
              | under, (TCons (CNam "Integer", _) as call) ->
                Option.value (List.find_map (function
                    | under', TCons (CNam "Integer", _)
                      when List.compare_lengths under' under < 0
                        && List.for_all (fun a -> List.mem a under) under' ->
                      Some (under', call)
                    | _ -> None) calls) ~default:(under, call)
              | call -> call) calls) definitions,
      between_calls @ others, solve_calls, solve_call in
    let omitted = List.map (fun t -> fvs_typ (solve_call t)) omitted in
    let recursive_calls = List.map (fun (under, i, call) ->
        solve_calls under, i, solve_call call) recursive_calls in
    let asserted = List.filter_map (function
        | Asserted under, (Terms.A _ as a) -> Some (under, a)
        | _ -> None) atoms in
    let plain_equations atoms = List.filter_map (function
        | Asserted [], (Eqty _ as a) -> Some a
        | _ -> None) atoms in
    let asserted = match unify ~use_quants:false empty_q (plain_equations atoms) with
      | exception (Contradiction _ | NoAnswer _) -> asserted
      | sep ->
        List.map (fun a -> [], a) (sep_formula sep)
        @ List.concat_map (function
            | Asserted (_ :: _ as under), (Eqty _ as a) ->
              List.map (fun a -> under, a) (index_equations_of (subst_atom sep.cnj_typ a))
            | _ -> []) atoms
        @ asserted in
    (* What the atoms and their copies assert beyond [asserted] (#1151):
       - what the bodies of other definitions assert at their calls;
       - the index equations beneath a premise, where a variable of an arm, or
         of an arm around it, stands between;
       - the arms that must be dead, which the graph does not read in a closure
         that nothing calls;
       - what [one_index] leaves. *)
    let more = if h.hole_guard <> None then [] else
        let atoms = atoms @ copies in
        let plain = match unify ~use_quants:false empty_q (plain_equations atoms) with
          | exception (Contradiction _ | NoAnswer _) -> None
          | sep -> Some sep in
        let solve_plain phi = match plain with
          | None -> phi
          | Some sep -> subst_formula sep.cnj_typ phi in
        let equations = List.filter_map (function
            | Asserted (_ :: _ as under), (Eqty _ as a) ->
              Some (under, List.hd (solve_plain [a]))
            | _ -> None) atoms in
        let beneath under =
          let here, others = List.partition (fun (under', _) -> under' = under) equations in
          let around = List.filter (fun (under', _) ->
              List.for_all (fun a -> List.mem a under) under') others in
          let here = List.map snd here in
          match unify ~use_quants:false empty_q
                  (subst_formula (unify ~use_quants:false empty_q
                                    (List.map snd around)).cnj_typ here) with
          | exception (Contradiction _ | NoAnswer _) -> List.concat_map index_equations_of here
          | sep -> sep_formula sep in
        List.map (fun a -> [], a)
          (Option.fold ~none:[] ~some:sep_formula plain @ one_index)
        @ List.concat_map (fun under -> List.map (fun a -> under, a) (beneath under))
          (List.sort_uniq compare (List.map fst equations))
        @ List.filter_map (function
            | Asserted (_ :: _ as under), (CFalse _ as a) -> Some (under, a)
            | _ -> None) atoms
        @ List.filter_map (function
            | Asserted under, (Terms.A _ as a) -> Some (under, a)
            | _ -> None) copies in
    (* What an atom speaks of. A dead arm speaks of what makes it dead. *)
    let subjects under = function
      | CFalse _ -> fvs_formula under
      | a -> fvs_atom a in
    (* Two results of a function can differ. Whether the item relates two of
       them, one of which has an index in [hole]: an atom speaks of both, or the
       solution gives one in terms of the other. *)
    let relates_results hole =
      let index_of (_, call) = VarSet.filter (fun v -> var_sort v <> Type_sort && not (fixed v))
          (fvs_typ (return_type call)) in
      let rec some_pair related = function
        | [] -> false
        | vs :: rest ->
          List.exists (fun vs' ->
              not (VarSet.disjoint hole (VarSet.union vs vs')) && related vs vs') rest
          || some_pair related rest in
      List.exists (fun (_, _, _, calls) ->
          let results = List.sort_uniq VarSet.compare (List.filter_map (function
              | _, Fun _ as call -> Some (index_of call)
              | _ -> None) calls) in
          let using vars = List.filter (fun vs -> not (VarSet.disjoint vs vars)) results in
          let shared, _ = List.fold_left (fun (shared, seen) vs ->
              VarSet.union (VarSet.inter vs seen) shared, VarSet.union vs seen)
              (VarSet.empty, VarSet.empty) results in
          some_pair (fun vs vs' -> not (VarSet.disjoint vs vs')) (using shared)
          || List.exists (fun (_, a) ->
              let used = fvs_atom a in
              some_pair (fun vs vs' ->
                  not (VarSet.disjoint (VarSet.diff vs vs') used
                       || VarSet.disjoint (VarSet.diff vs' vs) used)) (using used))
            (asserted @ more)) definitions in
    (* The variables of the written schemes around the hole. *)
    let rigid = List.fold_left (fun acc o -> match Lazy.force o with
        | Rigid {vars = vs; _} -> VarSet.fold (fun v acc ->
            VarSet.union acc (fvs_typ (solve (TVar v)))) vs acc
        | _ -> acc) (if written then body_names else VarSet.empty) h.hole_scope in
    (* A tuple pattern only names the components of a type. *)
    let components = List.fold_left (fun vs -> function
        | Premise, Eqty (TCons (CNam "Tuple", args), _, _) ->
          add_vars (List.filter_map var_of_typ args) vs
        | _ -> vs) VarSet.empty (Lazy.force item_atoms) in
    let generalized v = List.exists (fun (bound, _, _, _) -> VarSet.mem v bound)
        definitions in
    let opened v = q.uni_v v && not (VarSet.mem v lets) && not (VarSet.mem v components)
                   && not (generalized v) in
    (* A variable that the callers choose where the hole cannot see it. *)
    let later =
      let visible = List.fold_left (fun vs (_, (bound, _, ty)) ->
          VarSet.union vs (VarSet.diff (fvs_typ (solve ty)) (vars_of_list bound)))
          (VarSet.union rigid (fvs_formula (sep_formula given_sep))) h.hole_gamma in
      fun v -> opened v && not (VarSet.mem v visible) in
    let callers_choose = not (VarSet.is_empty rigid)
      || List.exists (fun (_, a) -> VarSet.exists opened (fvs_atom a)) atoms in
    (* [passed] holds the variables of the definitions called on the way to
       [ty], where they belong to another instance than the hole's. The
       [conditions] of those definitions are given at the hole, so alone they
       require nothing, but they can relate [ty] to a bound. *)
    let bounds passed conditions equations ty =
      let indices = VarSet.filter (fun v ->
          var_sort v <> Type_sort && not (VarSet.mem v rigid) && not (opened v))
          (fvs_typ ty) in
      if VarSet.is_empty indices then [] else
      let connected atoms = connected_by (fun (under, a) ->
          VarSet.filter (fun v ->
              VarSet.mem v indices || VarSet.mem v passed || not (fixed v)) (subjects under a))
          indices (List.map (fun a -> [], a) (conditions @ equations) @ atoms) in
      let found = connected asserted in
      (* The rest is left out where some values of its own variables always
         meet it. *)
      let found =
        let all = connected (asserted @ more) in
        let added = List.filter (fun b -> not (List.memq b found)) all in
        let vars bounds = List.fold_left (fun vs (under, a) ->
            VarSet.union vs (fvs_formula (a :: under))) VarSet.empty bounds in
        let inner = VarSet.filter (fun v ->
            not (VarSet.mem v indices || VarSet.mem v passed || fixed v))
            (VarSet.diff (vars added) (vars found)) in
        if List.for_all (function _, Terms.A _ -> true | _ -> false) added
        && Contract.has_witnesses
            ~facts:(List.filter_map (function [], a -> Some a | _ -> None) found)
            ~chosen:VarSet.empty ~inner ~later:VarSet.empty added
        then found else all in
      if List.for_all (fun (_, a) -> List.memq a conditions) found then [] else found in
    let generalizing vs = List.filter (fun (bound, _, _, _) ->
        not (VarSet.disjoint bound vs)) definitions in
    (* [ty], the [conditions] and the [equations] as one call instantiates
       them, with what the match with [call] adds to each list. *)
    let at_call passed ty conditions equations (bound, phi, def, call) =
      let fresh, ren = freshening (VarSet.elements bound) in
      let phi = hvsubst_formula ren phi in
      let instance, rest =
        separate_subst ~bvs:(vars_of_list fresh) ~apply:true
          (make_arm_q (vars_of_list fresh))
          (Eqty (hvsubst_typ ren def, call, h.hole_loc) :: phi) in
      (* The match can solve for a caller's index instead of a fresh one. *)
      let callers = List.filter (fun (v, _) ->
          var_sort v <> Type_sort && not (List.mem v fresh))
          (varmap_to_assoc instance) in
      let back, callers = List.fold_left (fun (back, callers) (v, (t, loc)) ->
          match var_of_typ t with
          | Some w when List.mem w fresh && not (VarMap.mem w back) ->
            VarMap.add w v back, callers
          | _ -> back, Eqty (TVar v, t, loc) :: callers) (VarMap.empty, []) callers in
      let index_atoms = List.filter (function Terms.A _ -> true | _ -> false) in
      let instantiate phi = hvsubst_formula back (subst_formula instance phi) in
      let given = instantiate (index_atoms phi) in
      let matched = unimplied ?max_rows given
          (hvsubst_formula back
             (index_atoms rest @ sep_formula (unify ~use_quants:false empty_q callers))) in
      (* The variables that the definition's type does not show also belong to
         the instance. *)
      let _, hidden = freshening (VarSet.elements (VarSet.filter (fun v ->
          not (VarSet.mem v bound || fixed v || VarSet.mem v in_scope))
          (VarSet.union (fvs_typ ty) (fvs_formula conditions)))) in
      let ren = VarMap.union (fun _ v _ -> Some v) ren hidden in
      (* A call that fixes an index restricts the facts about it. *)
      let settled, open_ = VarMap.partition (fun v (t, _) ->
          var_sort v <> Type_sort && List.mem v fresh
          && VarSet.for_all (fun w -> not (VarSet.mem w passed)
                                      && (fixed w || VarSet.mem w in_scope)) (fvs_typ t))
          instance in
      let settled = sep_formula (unify ~use_quants:false empty_q
          (List.map (fun (v, (t, loc)) -> Eqty (TVar v, t, loc)) (varmap_to_assoc settled))) in
      let carried phi =
        hvsubst_formula back (subst_formula open_ (hvsubst_formula ren phi)) in
      List.fold_left (fun vs (_, v) -> VarSet.add v vs) VarSet.empty (varmap_to_assoc ren),
      hvsubst_typ back (subst_typ instance (hvsubst_typ ren ty)),
      given @ carried conditions, settled @ matched @ carried equations in
    (* The solver keeps an equation between two lattice or order variables,
       also when it only defines a variable that nothing else shows. *)
    let rec define_hidden own ty bounds =
      let defined = List.find_map (function
          | [], (Terms.A (Lattice_atom (LatticeDefs.Eq (LatticeDefs.LVar v, LatticeDefs.LVar w, _))
                         | Order_atom (OrderDefs.Eq (OrderDefs.OVar v, OrderDefs.OVar w, _))) as a) ->
            if VarSet.mem v own then Some (a, v, w)
            else if VarSet.mem w own then Some (a, w, v) else None
          | _ -> None) bounds in
      match defined with
      | None -> ty, bounds
      | Some (a, v, w) ->
        let ren = VarMap.singleton v w in
        define_hidden (VarSet.remove v own) (hvsubst_typ ren ty)
          (List.filter_map (fun (under, b) ->
               if b == a then None
               else Some (hvsubst_formula ren under, List.hd (hvsubst_formula ren [b])))
              bounds) in
    (* Give a call's [own] variables the names they have in the hole's type,
       so that a call which fixes nothing gives that type back. Distinct
       variables keep distinct names. *)
    let rec rename own ren ty at_call = match ty, at_call with
      | TCons (c, args), TCons (c', args')
        when c = c' && List.compare_lengths args args' = 0 ->
        List.fold_left2 (rename own) ren args args'
      | Fun (a, b), Fun (a', b') -> rename own (rename own ren a a') b b'
      | _ -> match var_of_typ ty, var_of_typ at_call with
        | Some v, Some w when VarSet.mem w own && not (VarMap.mem w ren)
                              && not (VarMap.exists (fun _ v' -> v' = v) ren) ->
          VarMap.add w v ren
        | _ -> ren in
    (* Whether two types with their atoms differ only in the names of the
       variables private to each. The renaming is one-to-one, since a variable
       that stands for two others, or for one in scope, says more than they
       do. *)
    let same_up_to_private (private1, ty1, atoms1) (private2, ty2, atoms2) =
      let pair (ren, used) v w =
        if VarSet.mem v private1 && VarSet.mem w private2
           && not (VarMap.mem w ren) && not (VarSet.mem v used)
        then VarMap.add w v ren, VarSet.add v used else ren, used in
      let rec types acc = function
        | TCons (_, args1), TCons (_, args2) when List.compare_lengths args1 args2 = 0 ->
          List.fold_left2 (fun acc t1 t2 -> types acc (t1, t2)) acc args1 args2
        | Fun (a1, b1), Fun (a2, b2) -> types (types acc (a1, a2)) (b1, b2)
        | t1, t2 -> match var_of_typ t1, var_of_typ t2 with
          | Some v, Some w -> pair acc v w
          | _ -> acc in
      let atoms (ren, used as acc) a1 a2 =
        let rest1 = VarSet.elements (VarSet.diff (VarSet.inter (fvs_atom a1) private1) used)
        and rest2 = List.filter (fun w -> not (VarMap.mem w ren))
            (VarSet.elements (VarSet.inter (fvs_atom a2) private2)) in
        if List.compare_lengths rest1 rest2 = 0 then List.fold_left2 pair acc rest1 rest2
        else acc in
      List.compare_lengths atoms1 atoms2 = 0 &&
      let ren, _ = List.fold_left2 atoms (types (VarMap.empty, VarSet.empty) (ty1, ty2))
          atoms1 atoms2 in
      let shared = VarSet.filter (fun w -> not (VarMap.mem w ren))
          (VarSet.union (fvs_typ ty2) (fvs_formula atoms2)) in
      VarSet.disjoint shared private1 && VarSet.disjoint shared private2
      && hvsubst_typ ren ty2 = ty1
      && List.equal eq_atom atoms1 (hvsubst_formula ren atoms2) in
    let holds_at_hole phi =
      phi = [] || match Contract.unimplied_checked (sep_formula given_sep) phi with
      | Contract.Unimplied rest -> rest = []
      | Contract.Unsat_premise | Contract.Limit _ -> false in
    let goal = solve h.hole_goal in
    (* Whether [sb] maps the type variables of [vs] to distinct variables. *)
    let stay_apart sb vs =
      let images = List.map (fun v -> var_of_typ (subst_typ sb (TVar v)))
          (VarSet.elements (VarSet.filter (fun v -> var_sort v = Type_sort) vs)) in
      not (List.mem None images)
      && List.compare_lengths images (unique_sorted images) = 0 in
    (* Whether a call leaves every index of the type free, so that only bounds
       with premises of their own restrict it. *)
    let frees_indices own ty bounds =
      let rec indices acc = function
        | TCons (_, args) -> List.fold_left indices acc args
        | Fun (a, b) -> indices (indices acc a) b
        | TVar v when var_sort v = Type_sort -> acc
        | t -> var_of_typ t :: acc in
      let indices = indices [] ty in
      List.for_all (function
          | Some v -> VarSet.mem v own || VarSet.mem v (fvs_typ goal)
          | None -> false) indices
      && List.compare_lengths indices (unique_sorted indices) = 0
      && List.for_all (fun (under, _) -> under <> []) bounds in
    let renames_goal own ty =
      same_up_to_private (own, ty, [])
        (VarSet.diff (fvs_typ goal) (fvs_typ ty), goal, []) in
    (* Whether a premise may equate types that differ at the hole, as a
       constructor pattern can. *)
    let equates_types under =
      match unify ~use_quants:false empty_q
              (subst_formula given_sep.cnj_typ (type_equations under)) with
      | exception (Contradiction _ | NoAnswer _) -> true
      | sep -> not (stay_apart sep.cnj_typ (VarSet.union in_scope rigid)) in
    (* Whether a call under a premise says more than some caller needs. A
       filling has one type for all callers, so a bound on their indices leaves
       the constructors of that type to be stated. Equal types do not: the
       filling can then have either. *)
    let guards_type own ty bounds under =
      not (holds_at_hole under)
      && not (frees_indices own ty bounds
              && (renames_goal own ty || not (equates_types under))) in
    (* The parts in which the types differ, each with what the second has there. *)
    let rec changed acc = function
      | t, t' when t = t' || var_of_typ t <> None && var_of_typ t = var_of_typ t' -> acc
      | TCons (c, args), TCons (c', args')
        when c = c' && List.compare_lengths args args' = 0 ->
        List.fold_left changed acc (List.combine args args')
      | Fun (a, b), Fun (a', b') -> changed (changed acc (a, a')) (b, b')
      | t, t' -> (t, t') :: acc in
    let mentions vs (t, _) = not (VarSet.disjoint vs (fvs_typ t)) in
    (* What the types are built of. Unlike the types, this stays small when each
       call on the way doubles them, as [fun x -> g (x, x)] does. *)
    let built_of types =
      let rec parts acc = function
        | TCons (c, args) -> List.fold_left parts (`Built c :: acc) args
        | Fun (a, b) -> parts (parts (`Function :: acc) a) b
        | TVar v when var_sort v = Type_sort -> `Open v :: acc
        | TVar _ | Alien _ -> `Index :: acc in
      unique_sorted (List.fold_left parts [] types) in
    (* The parts of a definition's type that a filling can have, each with what
       the call has there. A filling gets such a type only from the variables in
       its scope. So these are the parameters of a definition that [holds] the
       hole, and the parts whose variables are in [scoped], since a type in
       scope mentions them. The result can have such parts too: with [k] in the
       hole, [((fun k -> ?), True)] has the type [((b -> b), Bool)]. So can a
       definition that calls the one around the hole, as [a] does in
       [let rec a = g in a 0 + 1]. *)
    let passed_on ~holds scoped (def, call) =
      let rec parameters acc = function
        | Fun (a, b), Fun (a', b') when holds -> parameters (changed acc (a, a')) (b, b')
        | rest -> List.filter (mentions scoped) (changed [] rest) @ acc in
      parameters [] (def, call) in
    (* The variables that a type in scope at the hole mentions. A match around
       the hole can equate one with a type, which [solve] puts in its place. *)
    let mentioned = List.fold_left (fun vs -> function
        | _, ([], _, ty) -> VarSet.union vs (fvs_typ (subst_typ sb ty))
        | _ -> vs) in_scope h.hole_gamma in
    (* Whether a filling can have another type at a call than at the hole, in
       what the call says of the hole (#1267, #1317). Then no goal states what
       the call requires: with [k] in the hole of
       [let rec g = fun k -> let _ = positive (g 0) in ?], only [0] has to be
       positive. [given] says what the types are built of that the calls on the
       way have in place of the parts that [passed_on] finds. A type that the
       call [said] has to be built like one of those, or one of them has to be
       open. An index can also come from any index in them, unless the call
       leaves its own indices free. *)
    let varies given own ty bounds =
      let rec parts acc = function
        | TCons (_, args) as t -> List.fold_left parts (t :: acc) args
        | Fun (a, b) as t -> parts (parts (t :: acc) a) b
        | t -> t :: acc in
      let said = List.fold_left parts [] (List.map snd (changed [] (goal, ty))) in
      let is_index t = typ_sort t <> Type_sort in
      (* The call says nothing of a type that it leaves free. Inference can
         still choose one that nobody at the hole or outside the item has
         chosen, such as the type of the item's own result. *)
      let free v = VarSet.mem v own
                   || not (VarSet.mem v mentioned || VarSet.mem v rigid || opened v) in
      let indices = List.filter is_index said in
      let said = List.filter (function
          | TVar v as t when not (is_index t) && free v ->
            List.compare_length_with (List.filter ((=) t) (parts [] ty)) 1 > 0
          | _ -> true) said in
      (* Whether variables of the call can give its indices any values, as [n]
         does in [n - 1]. *)
      let frees_indices () =
        let atoms = unimplied ?max_rows [] (List.map snd bounds) in
        let numeric, others = List.partition (fun t -> is_numeric_sort (typ_sort t)) indices in
        let values = List.map (fun t ->
            Option.map freshen_var (VarSet.choose_opt (fvs_typ t)), t) numeric in
        let gives v = free v && not (
            List.mem_assoc (Some v) values || VarSet.mem v nice_names
            || VarSet.mem v (fvs_typ goal)) in
        let equations = List.concat_map (function
            | None, _ -> [CFalse h.hole_loc]
            | Some value, t -> index_equations_of (Eqty (TVar value, t, h.hole_loc)))
            values in
        List.for_all (fun (under, _) -> under = []) bounds
        && List.compare_lengths others (unique_sorted others) = 0
        && List.for_all (fun t -> match var_of_typ t with
            | Some v -> gives v && not (VarSet.mem v (fvs_formula atoms))
            | None -> false) others
        && snd (define_away gives (equations @ atoms)) = [] in
      let alike t = List.exists (fun part -> match t, part with
          | TCons (c, _), `Built c' -> c = c'
          | Fun _, `Function -> true
          | TVar _, (`Built _ | `Function) | _, `Open _ -> true
          | _ -> false) given in
      List.exists (fun t -> not (is_index t) && alike t) said
      || List.exists (function `Open _ | `Index -> true | _ -> false) given
         && not (frees_indices ()) in
    (* The type a call fixes under a premise is not known to hold elsewhere. *)
    let guarded_call = ref false in
    (* The recursive calls of the definitions that hold the hole, and whether
       each is a call of the item's own definition. *)
    let holding = Option.to_list own_chi @ around in
    let is_one_of chis def = List.exists (function
        | (), Premise, PredVarU (i, t, _) -> List.mem i chis && t = def
        | _ -> false) raw in
    let calls_around = List.filter_map (function
        | (), Asserted under, PredVarU (i, call, _)
          when List.mem i holding && List.exists (function
              | PredVarU (j, _, _) -> i = j | _ -> false) under ->
          Some (solve_call call, own_chi = Some i)
        | _ -> None) raw in
    (* Whether the body chooses [v], as it does the index of a call's result. A
       recursive call runs the body again, so it can choose another value: in
       [let rec g = fun u -> let a = g True in let _ = a + 1 in ?], [a + 1]
       fits (#1267). [inner] holds from such a call on. *)
    let chosen_here v =
      VarSet.mem v in_scope && not (VarSet.mem v rigid || opened v)
      && not (List.exists (fun i -> VarSet.mem v (generalized_by i)) holding) in
    (* What each call on the way to the hole gives the hole's type: its
       variables, each with the chain of calls that it comes through, and what
       the types are built of that the chain has in place of parameters. Two
       calls with a variable in common need one type at the hole, as
       [Two (g 0, g 1)] does. If the variable comes through two chains, a filling
       can have another type at each (#1317). A goal that is any type is left to
       [admits_scope]. A chain ends where [at_calls] does. It stops at a type of a
       shape that it has met, so recursion adds no chains without end. At the
       limit on visits nothing is compared, and the answer is [`Unread]. *)
    let chains = ref [] in
    let same_chain = List.equal (fun call call' -> changed [] (call, call') = []) in
    let disagrees vs given =
      let found = List.exists (fun (vs', given') ->
          let given = given @ given' in
          let types, indices =
            VarMap.merge (fun _ chain chain' -> match chain, chain' with
                | Some chain, Some chain' when not (same_chain chain chain') -> Some ()
                | _ -> None) vs vs'
            |> VarMap.partition (fun v () -> var_sort v = Type_sort) in
          given <> [] && var_of_typ goal = None && not (VarMap.is_empty types)
          || List.exists (function `Open _ | `Index -> true | _ -> false) given
             && not (VarMap.is_empty indices)) !chains in
      chains := (vs, given) :: !chains;
      found in
    let renamed = ref [] in
    let visited = ref [] in
    (* [reason] is why a call that varies leaves the hole without a report. A
       call from outside the body of a local definition is an invoked closure. *)
    let rec at_calls ~inner ~reason ~scoped ~given ~through path fresh_vars passed
        conditions equations acc ty =
      let defs = generalizing (VarSet.union (fvs_typ ty) (fvs_formula conditions)) in
      (* A recursive call can shift an index at every step, so a path stops at
         a type it has met with any indices. *)
      let key = shape ty, List.map (fun (_, _, def, _) -> def) defs in
      let atoms = conditions @ equations in
      let opened, given_there = List.partition_map (function
          | `Open v -> Either.Left (TVar v)
          | part -> Either.Right part) given in
      let visit = fresh_vars, TCons (tuple, ty :: opened), atoms in
      if defs = [] || List.mem key path
         || List.exists (fun (path', passed', given', visit') ->
             path' = path && VarSet.equal passed' passed && given' = given_there
             && same_up_to_private visit' visit) !visited then acc
      else begin
        visited := (path, passed, given_there, visit) :: !visited;
        if List.compare_length_with !visited 64 > 0 then raise Exit;
        let path = key :: path in
        List.fold_left (fun acc (bound, phi, def, calls) ->
            let passed = VarSet.union bound passed in
            let solved_def =
              subst_typ (unify ~use_quants:false empty_q phi).cnj_typ def in
            List.fold_left (fun acc (call_under, call) ->
                let recursive = List.assoc_opt call calls_around in
                (* Outside its body, the item's own definition has no call, but
                   only the instance that inference makes of it. *)
                let is_call = recursive <> None
                              || not (is_one_of (Option.to_list own_chi) def) in
                let holds = is_call && is_one_of holding def in
                let given =
                  let at_call = List.filter_map (fun (t, t') ->
                      Option.map (fun v -> v, built_of [t']) (var_of_typ t))
                      (changed [] (solved_def, call)) in
                  unique_sorted (List.concat_map (function
                      | `Open v as part -> Option.value (List.assoc_opt v at_call) ~default:[part]
                      | part -> [part]) given
                      @ built_of (List.map snd (passed_on ~holds scoped (solved_def, call)))) in
                let inner = inner || recursive = Some true in
                let reason = if recursive = None then reason else obs_recursive_use_msg in
                let ty_vs = fvs_typ ty in
                let created, ty, conditions, equations =
                  at_call passed ty conditions equations (bound, phi, def, call) in
                (* What the call puts in place of the variables of the hole's
                   type. An equation can stand between them and [ty]. *)
                let given_by_call = List.fold_left
                    (fun vs (_, t) -> VarSet.union (fvs_typ t) vs)
                    (VarSet.diff (fvs_typ ty) (VarSet.diff ty_vs bound))
                    (List.filter (mentions ty_vs) (changed [] (solved_def, call))) in
                let chain = call :: VarSet.fold (fun v chain ->
                    List.fold_left (fun chain call ->
                        if List.memq call chain then chain else call :: chain) chain
                      (Option.value (VarMap.find_opt v through) ~default:[]))
                    (VarSet.inter ty_vs bound) [] in
                let given_by_call = VarSet.fold (fun v -> VarMap.add v chain)
                    given_by_call VarMap.empty in
                if is_call && disagrees given_by_call given then raise (Varies reason);
                let through = VarMap.union (fun _ chain _ -> Some chain)
                    given_by_call through in
                (* The facts at the hole can hold a bound on a variable that
                   the report does not name. Sharing the variable would hide
                   the bound as a requirement. *)
                let own = VarSet.filter (fun v ->
                    VarSet.mem v passed || not (fixed v) || inner && chosen_here v)
                    (VarSet.union (fvs_typ ty) (fvs_formula (conditions @ equations))) in
                (* The body around a local definition can choose an index too, and
                   all calls of the definition share that one. *)
                if recursive = Some false && VarSet.exists chosen_here (fvs_typ ty)
                then raise (Varies reason);
                (* The [own] names below would lose what relates two results. *)
                if inner then begin
                  let vs = VarSet.filter chosen_here (fvs_typ ty) in
                  if List.exists (fun (vs', ty') ->
                      not (VarSet.disjoint vs vs') && ty <> ty') !renamed
                  then raise (Varies reason);
                  renamed := (vs, ty) :: !renamed
                end;
                let _, fresh = freshening (VarSet.elements own) in
                let ren = VarMap.union (fun _ v _ -> Some v)
                    (rename own VarMap.empty goal ty) fresh in
                let raw_bounds = bounds passed conditions equations ty in
                (* So they would for a bound that relates a result to another
                   index that the body chooses. *)
                if inner && List.exists (fun (under, a) ->
                    VarSet.exists (fun v -> chosen_here v && not (VarSet.mem v own))
                      (fvs_formula (a :: under))) raw_bounds then raise (Varies reason);
                let bounds = List.map (fun (under, a) ->
                    (* The premise is about the caller's arguments, which are
                       not those of the hole's instance. It is read as the
                       hole's own only where the hole is under it too. *)
                    let ren =
                      if holds_at_hole under then ren
                      else
                        let callers = VarSet.filter (fun v ->
                            VarSet.mem v passed && not (VarMap.mem v ren))
                            (fvs_formula (a :: under)) in
                        VarMap.union (fun _ v _ -> Some v) ren
                          (snd (freshening (VarSet.elements callers))) in
                    hvsubst_formula ren under, List.hd (hvsubst_formula ren [a]))
                    raw_bounds in
                let hidden = VarSet.of_list (List.map snd (varmap_to_assoc fresh)) in
                let shown, bounds = define_hidden hidden (hvsubst_typ ren ty) bounds in
                if is_call && varies given hidden shown bounds
                then raise (Varies reason);
                (* The call's names for them. *)
                let scoped = List.fold_left (fun vs (_, t) -> VarSet.union vs (fvs_typ t))
                    scoped (List.filter (mentions scoped) (changed [] (solved_def, call))) in
                if callers_choose && guards_type hidden shown bounds call_under
                then guarded_call := true;
                at_calls ~inner ~reason ~scoped ~given ~through path
                  (VarSet.union created fresh_vars) passed conditions equations
                  ((hidden, shown, bounds) :: acc) ty)
                acc calls)
          acc defs
      end in
    let same (private1, ty1, bounds1) (private2, ty2, bounds2) =
      let atoms = List.concat_map (fun (under, a) -> a :: under) in
      List.equal (fun (under, _) (under', _) -> List.compare_lengths under under' = 0)
        bounds1 bounds2
      && same_up_to_private (private1, ty1, atoms bounds1) (private2, ty2, atoms bounds2) in
    (* Whether the hole can meet the requirements together whatever the callers
       choose. A variable that is not known to be free for the hole or for
       inference to choose counts as one of the callers'. [settled] holds the
       implications that the report leaves out.
       What the report asks of the indices of an inferred definition's callers
       is no matter of the hole's value: it becomes a precondition of the
       definition (#1384). So the hole need not meet it. *)
    let spares_callers ~settled requires conditional =
      let asked_of_callers phi =
        let vs = fvs_formula phi in
        states_callers && not (VarSet.is_empty vs)
        && VarSet.for_all (fun v ->
            VarSet.mem v in_scope && not (VarSet.mem v rigid || opened v
              || VarSet.mem v visible || VarSet.mem v (fvs_typ goal))) vs in
      let asked, requires = List.partition (fun a -> asked_of_callers [a])
          (subst_formula given_sep.cnj_typ requires) in
      let conditional = settled @ List.filter (fun {Holes.premise; conclusion} ->
          not (asked_of_callers (premise @ conclusion))) conditional in
      let facts = sep_formula given_sep @ asked in
      (* An inferred function's own caller chooses an index of its type unless
         only the result has it. *)
      let parameter v = List.exists (fun (bound, phi, def, _) ->
          VarSet.mem v bound &&
          let {cnj_typ; _} = unify ~use_quants:false empty_q phi in
          let rec result = function
            | Fun (a, b) -> not (VarSet.mem v (fvs_typ a)) && result b
            | t -> VarSet.mem v (fvs_typ t) in
          not (result (solve (subst_typ cnj_typ def)))) definitions in
      let facts_vs = fvs_formula facts and goal_vs = fvs_typ goal in
      let callers v = VarSet.mem v rigid || opened v || VarSet.mem v facts_vs in
      let choosable v = not (callers v)
                        && if VarSet.mem v goal_vs
                        then not (VarSet.mem v in_scope && parameter v)
                        else if generalized v then not (parameter v)
                        (* A tuple pattern only names the type of a component. *)
                        else not (fixed v)
                             || VarSet.mem v components && var_sort v = Type_sort in
      let sides = List.concat_map (fun {Holes.premise; conclusion} ->
          premise @ conclusion) conditional in
      let free = VarSet.filter choosable (VarSet.union goal_vs
          (VarSet.union (fvs_formula requires) (fvs_formula sides))) in
      match unify ~use_quants:false (make_arm_q free) requires with
      | exception (Contradiction _ | NoAnswer _) -> false
      | sep ->
        let image = fvs_typ (subst_typ sep.cnj_typ goal) in
        let chosen = VarSet.inter free image in
        let atoms = sep_formula sep in
        VarMap.for_all (fun v _ -> VarSet.mem v free) sep.cnj_typ
        && not (VarSet.exists later image)
        && List.for_all (function Terms.A _ -> true | _ -> false) sides
        && Contract.has_witnesses ~facts ~chosen ~inner:(VarSet.diff free chosen)
          ~later:(VarSet.filter later (fvs_formula (atoms @ sides)))
          (List.map (fun a -> [], a) atoms
           @ List.concat_map (fun {Holes.premise; conclusion} ->
               List.map (fun a -> premise, a) conclusion) conditional) in
    (* What the item asks of the hole beyond what a report can state, given the
       [requires] that it states (#1151). [`Refuse] and [`Note] hold the reason
       to refuse the hole, or to say that the requirements are incomplete:
       - an arm has to be reachable for some input. The goal and [requires] hold
         all the same, so this is a note (#1242), unless the arm needs a type
         that the goal does not show. The hole's indices, here and
         at the calls of the definitions that generalize them, are taken as
         given. So are the indices of the variables in scope, since the hole's
         value can depend on them. Any other index can be chosen;
       - an arm that fixes a type can need a type of the hole;
       - a definition that calls itself can ask for more than the body that
         [follow_calls] copies. Its solved precondition has all of it. *)
    let leaves_out requires conditional =
      let own vs = VarSet.filter (fun v ->
          not (VarSet.mem v rigid || opened v)) vs in
      match unify ~use_quants:false empty_q
              (subst_formula given_sep.cnj_typ requires) with
      | exception (Contradiction _ | NoAnswer _) -> Some (`Refuse obs_later_use_msg)
      | sep ->
        let solve_here phi =
          subst_formula sep.cnj_typ (subst_formula given_sep.cnj_typ phi) in
        (* What a package only takes from its context is not the hole's to
           choose. *)
        let rec chosen = function
          | TCons (Extype _, args) ->
            let params = match args with [TCons (c, ts)] when c = tuple -> ts | _ -> args in
            fvs_typs (List.filter (fun t -> typ_sort t = Type_sort) params)
          | TCons (_, args) -> List.fold_left (fun vs t ->
              VarSet.union (chosen t) vs) VarSet.empty args
          | Fun (a, b) -> VarSet.union (chosen a) (chosen b)
          | t -> fvs_typ t in
        let hole = own (chosen (subst_typ sep.cnj_typ goal)) in
        (* A variable whose type is open can get an index at a call. *)
        let visible = VarSet.fold (fun v vs ->
            VarSet.union (fvs_typ (subst_typ sep.cnj_typ (TVar v))) vs)
            in_scope VarSet.empty in
        (* The facts over [vs], and the definitions of the other variables. *)
        let facts_over vs =
          let num, others = List.partition (function
              | Terms.A (Num_atom _) -> true | _ -> false)
              (sep_formula given_sep @ sep_formula sep) in
          let defs, num = define_away (fun v -> not (VarSet.mem v vs)) num in
          List.filter (fun a -> VarSet.subset (fvs_atom a) vs) (num @ defs others), defs in
        (* The parts of a call's type that stand for variables in [vs], and
           those that stand for another numeric term over [vs], as [-n]. *)
        let rec passed vs (sb, terms as acc) = function
          | TCons (c, args), TCons (c', args')
            when c = c' && List.compare_lengths args args' = 0 ->
            List.fold_left (passed vs) acc (List.combine args args')
          | Fun (a, b), Fun (a', b') -> passed vs (passed vs acc (a, a')) (b, b')
          | t, t' -> match var_of_typ t with
            | Some v when VarSet.mem v vs -> VarMap.add v (t', h.hole_loc) sb, terms
            | None when is_numeric_sort (typ_sort t)
                     && not (VarSet.disjoint vs (fvs_typ t)) -> sb, (t, t') :: terms
            | _ -> acc in
        (* The type variables of a call that stand for a part of [t]. Such a
           call is an alias of the hole, or returns the hole's value, and its own
           calls fix the type. An integer keeps its index, and any other type
           gets new ones. *)
        let rec aliased ~own acc = function
          | TCons (c, args), TCons (c', args')
            when c = c' && List.compare_lengths args args' = 0 ->
            List.fold_left (aliased ~own) acc (List.combine args args')
          | Fun (a, b), Fun (a', b') -> aliased ~own (aliased ~own acc (a, a')) (b, b')
          | (TCons _ | Fun _ as t), t' ->
            (match t, var_of_typ t' with
             | _, None -> acc
             | TCons (CNam "Integer", _), Some v -> VarMap.add v (t, h.hole_loc) acc
             | _, Some v ->
               let _, ren = freshening (VarSet.elements (own (fvs_typ t))) in
               VarMap.add v (hvsubst_typ ren t, h.hole_loc) acc)
          | _ -> acc in
        let rec at_calls ~own seen aliases (vs, facts as acc) =
          let aliased_vs = VarMap.fold (fun v _ -> VarSet.add v) aliases VarSet.empty in
          let next = List.find_map (fun (bound, phi, def, calls) ->
              if VarSet.disjoint bound (List.fold_left VarSet.union vs [fvs_typ goal; aliased_vs])
              then None else
                List.find_map (fun (_, call) ->
                    if List.mem (def, call) seen then None
                    else Some (phi, def, call)) calls) definitions in
          match next with
          | None -> acc
          | Some (phi, def, call) ->
            let {cnj_typ; _} = unify ~use_quants:false empty_q phi in
            let def' = subst_typ aliases
                (subst_typ sep.cnj_typ (subst_typ cnj_typ def)) in
            let aliases = aliased ~own aliases (def', call) in
            let sb, terms = passed vs (VarMap.empty, []) (def', subst_typ aliases call) in
            (* Such a term need not give its variables, as [2 n = k] does not
               give [n], so the call has its own ones and an equation. *)
            let _, ren = freshening (VarSet.elements (VarSet.filter (fun v ->
                VarSet.mem v vs && not (VarMap.mem v sb)) (fvs_typs (List.map fst terms)))) in
            let sb = VarMap.fold (fun v w -> VarMap.add v (TVar w, h.hole_loc)) ren sb in
            let vs = VarSet.union vs
                (own (VarSet.union (fvs_sb sb) (fvs_typs (List.map snd terms)))) in
            let equations = List.filter (fun a -> VarSet.subset (fvs_atom a) vs)
                (List.concat_map (fun (t, t') ->
                     index_equations_of (Eqty (subst_typ sb t, t', h.hole_loc))) terms) in
            at_calls ~own ((def, call) :: seen) aliases
              (vs,
               List.filter (fun a -> VarMap.exists (fun v _ ->
                   VarSet.mem v (fvs_atom a)) sb) facts
               |> subst_formula sb |> List.rev_append facts |> List.rev_append equations) in
        (* One input that reaches an arm is enough, so the inputs under which a
           conditional requirement holds can serve. The hole must not decide its
           premise. Only an arm that depends on the hole asks for these. *)
        let worlds, solve_given =
          let vs = VarSet.union hole visible in
          let facts, defs = facts_over vs in
          let solve phi = defs (solve_here phi) in
          lazy (List.map (fun more ->
              at_calls ~own:Fun.id [] VarMap.empty (vs, more @ facts))
            ([] :: List.filter_map (fun {Holes.premise; conclusion} ->
                 let premise = solve premise in
                 if VarSet.disjoint hole (fvs_formula premise)
                 && VarSet.subset (fvs_formula premise) vs
                 && List.for_all (function Terms.A _ -> true | _ -> false) premise
                 then Some (premise @ List.filter (fun a ->
                     VarSet.subset (fvs_atom a) vs) (solve conclusion))
                 else None) conditional)),
          defs in
        let instances, facts = at_calls ~own [] VarMap.empty
            (hole, fst (facts_over hole)) in
        let instances, hole = VarSet.diff instances hole, instances in
        let within under under' = List.for_all (fun a -> List.mem a under) under' in
        let equations_at holds = List.filter_map (function
            | Asserted under, (Eqty _ as a) when holds under -> Some a
            | _ -> None) (atoms @ copies) in
        (* What holds around the arm. *)
        let equations_around under = equations_at (fun under' ->
            within under under' && not (within under' under)) in
        (* The types where the hole is in another arm of the same match, whose
           pattern fixes a type in another way (#1358). There the facts at the
           hole do not hold, but the hole still meets what is required of it. *)
        let types_beside phi =
          solved_types (type_equations (subst_formula given_sep.cnj_typ requires) @ phi) in
        let images types vs = VarSet.fold (fun v vs ->
            VarSet.union (fvs_typ (subst_typ types (TVar v))) vs) vs VarSet.empty in
        let outer = VarSet.union in_scope rigid in
        (* The variables that occur outside the arm. *)
        let elsewhere under = List.fold_left (fun vs -> function
            | Asserted under', a when not (within under' under) ->
              VarSet.union vs (fvs_formula (a :: under'))
            | _ -> vs) outer atoms in
        (* Whether the constraint, and not only the answer, relates the types in
           scope that mention [v], a variable of the solution [types]. If the arm
           for [TBool] has [Two (x, True)] and [s] has the type [Tag a], then
           inference can give [x] the type [a] as well as [Bool]. *)
        let related =
          let in_scope = lazy (
            let known = solved_types (List.filter_map (function
                | Asserted under, (Eqty _ as a) when stated_premises under = [] -> Some a
                | _ -> None) (item_reading visible).ir_atoms) in
            Option.map (fun known -> VarSet.elements (fvs_typs (List.filter_map (function
                | _, ([], _, ty) -> Some (subst_typ known ty)
                | _ -> None) (typ_to_sch ("", h.hole_goal) :: h.hole_gamma)))) known) in
          fun types v -> match Lazy.force in_scope with
            | None -> false
            | Some vs -> List.compare_length_with (List.filter (fun w ->
                VarSet.mem v (fvs_typ (subst_typ types (subst_typ sb (TVar w))))) vs) 1 <= 0 in
        (* Whether only the types in scope at the hole make this arm impossible.
           The answer is no if the arm also has conditions on indices, since
           [types_beside] does not have what is known of these. It is also no if
           the report could be too narrow. In
             fun x -> let m = fun s -> match s with TBool -> Two (?, x) | ...
           nothing uses [m], so inference can give [s] the type [Tag a] where [x]
           has the type [a]. Then [True] fits, though the goal is [a]. The type
           of [s] has to belong to the scheme of a definition, inferred or
           written, unless the hole can have any type. *)
        let reached_beside under there =
          match types_beside (equations_around under) with
          | None -> false
          | Some types ->
            let atoms = subst_formula types there in
            let inner = VarSet.diff (fvs_formula atoms) (images types hole) in
            match unify ~use_quants:false (make_arm_q inner) atoms with
            | exception (Contradiction _ | NoAnswer _) -> false
            | sep ->
              let any_type = match var_of_typ (subst_typ types goal) with
                | Some v -> not (VarSet.mem v (images types outer))
                | None -> false in
              let elsewhere = VarSet.diff (elsewhere under) (rigid_around h) in
              VarMap.for_all (fun v _ ->
                  VarSet.mem v inner
                  && (any_type || generalized v && related types v
                      || not (VarSet.mem v elsewhere)))
                sep.cnj_typ
              && List.for_all (function Eqty _ -> true | _ -> false) (sep_formula sep) in
        let reached (under, opened) =
          let facts_there = List.filter_map (fun (under', a) ->
              if List.for_all (fun a -> List.mem a under) under'
              && (under' = [] || not (List.for_all (fun a -> List.mem a under') under))
              then Some a else None)
              (asserted @ more) in
          let solve_here phi = solve_given (solve_here phi) in
          let atoms = solve_here (under @ opened @ facts_there) in
          let inner = VarSet.diff (fvs_formula atoms) hole in
          match unify ~use_quants:false (make_arm_q inner) atoms with
          | exception (Contradiction (Type_sort, _, _, _) | NoAnswer (Type_sort, _, _, _)) ->
            if reached_beside under (under @ opened @ facts_there) then `Reached
            else `Needs_type
          | exception (Contradiction _ | NoAnswer _) -> `Unreached
          | sep when not (VarMap.for_all (fun v _ -> VarSet.mem v inner) sep.cnj_typ) ->
            `Needs_type
          | sep ->
            let atoms = sep_formula sep in
            let premise = List.concat_map (function
                | Eqty (t1, t2, loc) -> index_equations loc [] (t1, t2)
                | a -> [a]) (subst_formula sep.cnj_typ (solve_here under)) in
            (* What relates the hole to a written index holds for each of its
               values, so it selects none of them. *)
            let decided = List.fold_left (fun vs a -> VarSet.union (own (fvs_atom a)) vs)
                hole (connected_by (fun a -> own (fvs_atom a)) hole atoms) in
            let near = connected_undirected hole atoms in
            (* The arm runs only where the packages opened on the way have
               values. So the hole also decides whether it runs where it has to
               leave one of them a value (#1337). *)
            let packages = fst (Lazy.force read_item) in
            let opens =
              let through vs = VarSet.union (own vs) (VarSet.inter packages vs) in
              let facts = subst_formula sep.cnj_typ (solve_here (List.filter (function
                  | Terms.A _ -> true | _ -> false) opened)) in
              List.exists (fun a -> List.mem a facts)
                (connected_by (fun a -> through (fvs_atom a)) hole atoms) in
            if not opens
               && List.for_all (fun a -> VarSet.disjoint decided (fvs_atom a)) premise
                || let rest = List.filter (fun a -> not (List.memq a near)) atoms in
                let witnesses facts ~inner atoms =
                  Contract.has_witnesses ~facts ~chosen:VarSet.empty ~inner
                    ~later:VarSet.empty (List.map (fun a -> [], a) atoms) in
                List.exists (fun (given, facts) ->
                    witnesses facts near
                      ~inner:(VarSet.diff (fvs_formula near) (VarSet.union hole given))
                    (* Such inputs also have to lead to the arm. *)
                    && let inputs = rest @ List.filter (fun a ->
                        VarSet.disjoint hole (fvs_atom a)) facts in
                    witnesses [] inputs ~inner:(fvs_formula inputs))
                  (Lazy.force worlds)
            then `Reached else `Unreached in
        let hole_types = VarSet.filter (fun v -> var_sort v = Type_sort) hole in
        let needs_type (solve_here, hole_types, under) =
          let solved eqs =
            match unify ~use_quants:false
                    (make_arm_q (VarSet.diff (fvs_formula eqs) (VarSet.union hole_types outer)))
                    (solve_here eqs) with
            | exception (Contradiction _ | NoAnswer _) -> true
            | {cnj_typ; _} ->
              VarMap.exists (fun v (t, _) ->
                  VarSet.mem v hole_types
                  || VarSet.mem v outer && not (VarSet.disjoint hole_types (fvs_typ t)))
                cnj_typ in
          let premise = type_equations under in
          (* A pattern fixes a type unless it only names what it takes apart. *)
          let fixes_type =
            let own = VarSet.diff (fvs_formula premise) (elsewhere under) in
            match unify ~use_quants:false (make_arm_q own)
                    (solve_here premise) with
            | exception (Contradiction _ | NoAnswer _) -> true
            | {cnj_typ; _} -> VarMap.exists (fun v (t, _) ->
                var_sort v = Type_sort && not (VarSet.mem v own)
                && Option.fold ~none:true ~some:(fun w -> not (VarSet.mem w own))
                  (var_of_typ t)) cnj_typ in
          premise <> [] && fixes_type && not (solved premise)
          && solved (premise @ equations_at (within under)) in
        (* The arm with the types that hold there, unless what is asserted
           around it already contradicts its pattern. Then nothing enters the
           arm, as at the call [m TInt] of a function with an arm for [TBool],
           and the arm asks for no type. *)
        let entered under =
          let premise = type_equations under @ equations_around under in
          match unify ~use_quants:false empty_q (solve_here premise) with
          | _ -> Some (solve_here, hole_types, under)
          | exception (Contradiction _ | NoAnswer _) ->
            if types_beside premise = None then None
            else Option.map (fun types ->
                subst_formula types, images types hole_types, under) (types_beside []) in
        let bounds = List.filter (function _, Terms.A _ -> true | _ -> false)
            (asserted @ more) in
        (* An enclosing [let] assumes what its body asks of a call's result.
           That is a requirement on the hole and proves nothing about it. *)
        let given =
          let given = sep_formula given_sep in
          let assumed = connected_undirected instances given in
          List.filter (fun a -> not (List.memq a assumed)) given in
        let states (under, i, call) =
          let vs, phi = List.assoc i chi_sb in
          let fresh, ren = freshening vs in
          match unify ~use_quants:false (make_arm_q (vars_of_list fresh))
                  (sb_phi_unary call (hvsubst_formula ren phi)) with
          | exception (Contradiction _ | NoAnswer _) -> false
          | asked ->
            let bounds = List.map (fun (under, a) -> solve_here under, a) bounds in
            let linked = List.fold_left (fun vs (_, a) -> VarSet.union (fvs_atom a) vs) hole
                (connected_by (fun (_, a) -> fvs_atom a) hole bounds) in
            let num, others = List.partition (function
                | Terms.A (Num_atom _) -> true | _ -> false) (sep_formula asked) in
            let defs, num = define_away (fun v -> List.mem v fresh) num in
            let asked = List.filter (fun a -> not (VarSet.disjoint linked (fvs_atom a)))
                (solve_here (num @ defs others)) in
            let equations = List.filter_map (function
                | [], (Terms.A (Num_atom (NumDefs.Eq _)) as a) -> Some a
                | _ -> None) bounds in
            asked = [] ||
            let facts = solve_here under @ equations @ facts
                        @ given @ sep_formula sep in
            let concluded = List.concat_map (fun {Holes.premise; conclusion} ->
                if proved facts (solve_here premise) then solve_here conclusion else [])
                conditional in
            proved (concluded @ facts) asked in
        if not (VarSet.is_empty hole_types)
           && List.exists needs_type (List.filter_map entered
                (List.sort_uniq compare (List.filter_map (function
                     | Asserted (_ :: _ as under), Eqty _ -> Some under
                     | _ -> None) (atoms @ copies))))
        then Some (`Refuse obs_ambiguous_msg)
        else
          let arms = List.map (fun (under, opened) ->
              reached (solve_calls under, solve_calls opened)) (Lazy.force arms_to_reach) in
          if List.mem `Needs_type arms then Some (`Refuse obs_reachable_msg)
          else if not (List.for_all states recursive_calls)
          then Some (`Refuse obs_ambiguous_msg)
          else if relates_results hole then Some (`Refuse obs_later_use_msg)
          else if List.mem `Unreached arms then Some (`Note obs_incomplete_msg) else None in
    (* Whether a hole of the type [goal] could have another type, because a
       pattern equates two types only beneath it (#1399). In
         fun u s -> (fun x -> match s with TBool -> Two (x, u) | TInt -> ...) ?
       with [u : a] and [s : Tag a], both [Bool] and [a] fit. So the answer is
       yes if the goal still meets each arm that decides a part of it when one
       type takes the place of the other there. The arm for [TInt] would not
       allow this if it had [Two (x, u)] too.
       Inference can give a type that nothing fixes to any variable in scope. If
       it chose the type of [s] here, [s] can have the type [Tag a] whatever
       else it could have.
       A hole beneath the pattern has the pattern's equation among its facts. So
       there only a type that inference chose counts, as that of [s] does in
         fun x -> let m = fun s -> match s with TBool -> Two (?, x) in 0
       and not one that belongs to the scheme of a definition. Nor does a type
       with an index count, since inference does not choose a variable for it. *)
    let has_other_type goal =
      let owned = premise_binders [] item_cn in
      let binds premise =
        Option.value (List.assoc_opt premise owned) ~default:VarSet.empty, premise in
      let raw = (item_reading visible).ir_atoms in
      let read given = read_types ~given (List.map (function
          | Asserted under, a -> Some (List.map binds (stated_premises under)), a
          | (Premise | Alternative), a -> None, a) raw) in
      let written = rigid_around h in
      (* A written type variable stands for the ones that equal it. *)
      let solved eqs =
        match unify ~use_quants:false
                (make_arm_q (VarSet.diff (fvs_formula eqs) written)) eqs with
        | {cnj_typ; _} -> Some cnj_typ
        | exception (Contradiction _ | NoAnswer _) -> None in
      let is_type v = var_sort v = Type_sort in
      let answer t = solve (subst_typ sb t) in
      (* The types that the equations [phi] of a premise fix where [known]
         holds, but for the variables that the pattern binds. *)
      let fixed_by known own phi =
        match solved (subst_formula known phi) with
        | None -> []
        | Some sb -> List.filter_map (fun (v, (t, _)) ->
            if is_type v && not (VarSet.mem v own) then Some (v, t) else None)
            (VarMap.bindings sb) in
      let anchors = List.filter_map (function
          | Premise, PredVarU (_, (TVar _ as t), _) -> Some t
          | _ -> None) raw in
      (* The variables in scope whose types the callers choose. *)
      let callers =
        let chosen = List.fold_left (fun vs t -> VarSet.union vs (fvs_typ (answer t)))
            rigid anchors in
        VarSet.elements (VarSet.filter (fun v -> is_type v && VarSet.mem v chosen)
                           (fvs_typs (List.filter_map (function
                                | _, ([], _, ty) -> Some (answer ty)
                                | _ -> None) h.hole_gamma))) in
      let rec replace t t' u =
        if u = t then t' else match u with
          | TCons (c, args) -> TCons (c, List.map (replace t t') args)
          | Fun (a, b) -> Fun (replace t t' a, replace t t' b)
          | TVar _ | Alien _ -> u in
      let swaps part (w, t) =
        List.filter (( <> ) part) [replace (TVar w) t part; replace t (TVar w) part] in
      let given = List.concat_map observed_with_links h.hole_scope in
      let atoms, plain = read given in
      let beneath =
        match solved plain with
        | None -> false
        | Some known ->
          let arm under =
            let own = List.fold_left (fun vs (vs', _) -> VarSet.union vs vs')
                VarSet.empty under in
            let premise = type_equations (List.map snd under) in
            let asserted = List.filter_map (function
                | Some under', (Eqty _ as a)
                  when List.for_all (fun p -> List.mem p under) under' -> Some a
                | _ -> None) atoms in
            (* What an enclosing arm says links the types of this one. *)
            let links = List.filter_map (function
                | Some under', (Eqty _ as a)
                  when List.compare_lengths under' under < 0
                    && List.for_all (fun p -> List.mem p under) under' -> Some a
                | _ -> None) atoms in
            let around = Option.value (solved (plain @ links)) ~default:known in
            (* A definition with a written type works for each of its types,
               whatever the callers of the item choose. So a variable of that
               type does not count, nor one that equals it. *)
            let schemes = List.map (fun b -> subst_typ around (TVar b))
                (VarSet.elements (VarSet.diff rigid_params rigid)) in
            (* No value outside the arm has a type that the pattern opens. *)
            let fixed = List.filter (fun (v, t) ->
                VarSet.disjoint own (fvs_typ t)
                && not (List.mem (subst_typ around (TVar v)) schemes))
                (fixed_by around own premise) in
            Option.map (fun here -> subst_typ here, fixed)
              (solved (plain @ premise @ asserted)) in
          let arms = lazy (
            let arms = List.sort_uniq compare (List.filter_map (function
                | Some under, Eqty _ -> Some under
                | _ -> None) atoms) in
            if List.exists (fun under -> type_equations (List.map snd under) <> []) arms
            then List.filter_map arm arms else []) in
          let in_scope = VarSet.union written (fvs_typs (List.filter_map (function
              | _, ([], _, ty) -> Some (subst_typ known ty)
              | _ -> None) h.hole_gamma)) in
          (* [v] is a part of the hole's type that only the arms decide, and
             [part] is what the goal has there. *)
          let undecided v part =
            let deciding = List.filter_map (fun (solve, fixed) ->
                if solve (TVar v) = TVar v then None else Some fixed) (Lazy.force arms) in
            let choices = None :: List.map Option.some callers in
            List.exists (fun choice ->
                let equated = List.map (List.filter_map (fun (v, t) ->
                    match answer (TVar v), choice with
                    | TVar w, _ when VarSet.mem w rigid -> Some (w, answer t)
                    | _, Some w -> if var_of_typ t = None then Some (w, answer t) else None
                    | TVar w, None -> Some (w, answer t)
                    | _ -> None)) deciding in
                List.exists (fun part' ->
                    List.for_all (fun pairs ->
                        let here t = List.fold_left (fun t (w, t') ->
                            replace (TVar w) t' t) t pairs in
                        here part = here part') equated)
                  (List.concat_map (List.concat_map (swaps part)) equated)) choices in
          let rec parts = function
            | TVar v, part when is_type v ->
              not (VarSet.mem v in_scope) && undecided v part
            | TCons (_, args), TCons (_, args') when List.compare_lengths args args' = 0 ->
              List.exists parts (List.combine args args')
            | Fun (a, b), Fun (a', b') -> parts (a, a') || parts (b, b')
            | _ -> false in
          parts (subst_typ known h.hole_goal, goal) in
      (* Whether inference chose the type that a pattern around the hole fixes. *)
      let rec chosen = function
        | Eqty _ as premise :: outer ->
          (match solved (snd (read outer)) with
           | None -> false
           | Some known ->
             let fixed v = VarSet.mem v written || opened v
                           || List.exists (fun t -> VarSet.mem v (fvs_typ (subst_typ known t)))
                             anchors in
             List.exists (fun (v, t) ->
                 not (fixed v) && var_of_typ t = None && not (has_index t)
                 && List.exists (fun w -> swaps goal (w, answer t) <> []) callers)
               (fixed_by known (fst (binds premise)) [premise]))
          || chosen outer
        | _ :: outer -> chosen outer
        | [] -> false in
      (* The premises around the hole, innermost first. *)
      let rec around under = function
        | A _ | ArmCheck _ | RigidInhab _ -> under
        | And cns -> deepest under cns
        | All (_, cn) | Ex (_, cn) -> around under cn
        | Impl (prem, cn) ->
          let prem = stated_premises prem in
          if List.for_all (fun a -> List.mem a given) prem
          then around (List.rev_append prem under) cn else under
        | Or (_, disjs, cn) -> deepest under (cn :: List.map (fun (_, cn, _, _) -> cn) disjs)
      and deepest under cns = List.fold_left (fun longest cn ->
          let found = around under cn in
          if List.compare_lengths found longest > 0 then found else longest) under cns in
      beneath || chosen (around [] item_cn) in
    let leaves_out requires conditional = match leaves_out requires conditional with
      | Some (`Refuse _) as refusal -> refusal
      | left_out ->
        match unify ~use_quants:false empty_q
                (subst_formula given_sep.cnj_typ requires) with
        | exception (Contradiction _ | NoAnswer _) -> left_out
        | sep ->
          if has_other_type (subst_typ sep.cnj_typ goal)
          then Some (`Refuse obs_ambiguous_msg) else left_out in
    let rec indices = function
      | TCons (_, args) -> List.fold_left (fun n t -> n + indices t) 0 args
      | Fun (a, b) -> indices a + indices b
      | TVar v when var_sort v = Type_sort -> 0
      | TVar _ | Alien _ -> 1 in
    let reading = if VarSet.exists later (fvs_typ goal) then `Unseen
      else if omitted <> [] &&
              let linked = List.map (fun (_, a) -> fvs_atom a) (atoms @ copies)
                @ List.map (fun (bound, _, _, calls) ->
                    VarSet.union bound (fvs_typs (List.map snd calls)))
                  definitions in
              connected_by Fun.id (fvs_typ goal) (omitted @ linked)
              |> List.exists (fun vs -> List.memq vs omitted)
      then `Unread else
    try
      (* These relate the hole's indices to those of the enclosing
         definition, so a bound on its result can reach the hole. *)
      let own_bounds = bounds VarSet.empty [] [] (match !instances with
          | _ :: _ :: _ as types -> TCons (tuple, types)
          | _ -> goal) in
      (* A guard's branches must meet a bound for every value of the indices
         it mentions. An inferred definition can narrow its own argument
         instead, and the search chooses a witness in scope. *)
      let given = List.fold_left (fun sb -> function
          | Eqty (TVar v, t, loc) -> VarMap.add v (t, loc) sb
          | _ -> sb) VarMap.empty result in
      let in_scope = VarSet.diff (VarSet.union in_scope (fvs_formula result)) (fvs_typ goal) in
      let open_here v = not (VarSet.mem v rigid)
                        && (generalized v || VarSet.mem v in_scope && not (opened v)) in
      if h.hole_guard <> None then
        `Bounds (List.filter (fun (under, a) ->
            not (VarSet.exists open_here (fvs_formula (subst_formula given (a :: under)))))
            own_bounds) else
      let facts = List.filter_map (function [], a -> Some a | _ -> None) own_bounds in
      let calls = List.fold_left (fun calls (_, ty, bounds as call) ->
          if ty = goal && bounds = [] || List.exists (same call) calls then calls
          else call :: calls) []
          (List.rev (at_calls ~inner:false ~reason:obs_indirect_target_msg
                       ~scoped:mentioned ~given:[] ~through:VarMap.empty [] VarSet.empty VarSet.empty
                       facts [] [] goal)) in
      let types = List.map (fun (_, ty, _) -> ty) calls in
      let plain, conditional =
        List.partition (fun (under, _) -> under = [])
          (List.concat (own_bounds :: List.map (fun (_, _, bounds) -> bounds) calls)) in
      let equal_types = List.filter_map (fun ty ->
          if ty = goal then None else Some (Eqty (goal, ty, h.hole_loc))) types in
      (* The bound at a call can imply the bound in the definition. *)
      let rec irredundant kept = function
        | [] -> kept
        | a :: rest ->
          let others = unify ~use_quants:false empty_q
              (equal_types @ List.rev_append rest kept) in
          irredundant (if unimplied ?max_rows (sep_formula others) [a] = [] then kept
                       else a :: kept) rest in
      let requires = equal_types @ List.rev (irredundant [] (List.map snd plain)) in
      match check_conjunction_sat empty_q requires with
      | Error () -> `Conflict
      | Ok (sep, _) ->
        (* A polymorphic value can meet two calls although it does not meet
           their common type, as [fun x -> x] meets [Integer 0 → Integer n]
           and [Integer m → Integer 1]. One call must state the others, and
           calls that relate several indices must agree. *)
        let combined = match types with
          | [] | [_] -> true
          | _ -> List.for_all (fun ty -> indices ty < 2) types
                 && List.exists (fun ty -> stay_apart sep.cnj_typ (fvs_typ ty)) types in
        if not combined then `Conflict
        else
          (* Where a call's variable equals one of the scheme's, the report
             keeps the scheme's name. *)
          let names = VarSet.union rigid nice_names in
          let ren = VarSet.fold (fun v ren ->
              match var_of_typ (subst_typ sep.cnj_typ (TVar v)) with
              | Some w when var_sort v = Type_sort && not (VarSet.mem w names)
                            && not (VarMap.mem w ren) -> VarMap.add w v ren
              | _ -> ren) names VarMap.empty in
          (* Atoms under one premise that share a variable of their own say
             something of the hole only together, as [3 n = k] and [0 ≤ k]. *)
          let shown = VarSet.union in_scope (fvs_typs (goal :: types)) in
          let hidden = VarSet.filter (fun v -> not (fixed v || VarSet.mem v shown)) in
          let rec grouped = function
            | [] -> []
            | (under, a) :: rest ->
              let same, others = List.partition (fun (under', _) -> under' = under) rest in
              let linked = connected_by (fun a -> hidden (fvs_atom a))
                  (hidden (fvs_atom a)) (List.map snd same) in
              (under, a :: linked)
              :: grouped (List.filter (fun (_, a) -> not (List.memq a linked)) same @ others) in
          `Read (hvsubst_formula ren requires,
                List.map (fun (under, phi) ->
                    let under = hvsubst_formula ren under in
                    let outer = VarSet.union in_scope (VarSet.union names
                        (VarSet.union (fvs_typ goal) (fvs_formula (sep_formula given_sep)))) in
                    {ar_premise = Some under;
                     (* These are the components that a tuple pattern names. *)
                     ar_binders = VarSet.diff (fvs_formula under) outer;
                     ar_atoms = hvsubst_formula ren phi}) (grouped conditional),
                if callers_choose
                then Some (fun ~settled requires conditional ->
                    not !guarded_call && spares_callers ~settled requires conditional)
                else None)
    with
    | Varies reason -> `Varies reason
    | Contradiction _ -> `Conflict
    | Exit when var_of_typ goal = None -> `Unread
    | Exit | NoAnswer _ | NumLogic.Projection_limit _ | NumLogic.Nonlinear_elimination
    | NumDefs.Coefficient_overflow _ -> `Skipped in
    reading, leaves_out in
  (* Whether [phi] follows from the facts, the plain requirements [stated], the
     implications [conditional] and the premise [under]. *)
  let follows_from given_sep stated conditional under phi =
    match unify ~use_quants:false empty_q
            (subst_formula given_sep.cnj_typ (stated @ under)) with
    | exception Contradiction _ -> true
    | exception NoAnswer _ -> false
    | sep ->
      let facts = sep_formula given_sep @ sep_formula sep in
      let concluded = List.concat_map (fun {Holes.premise; conclusion} ->
          if proved facts premise then conclusion else []) conditional in
      let atoms = List.concat_map (function
          | Eqty (a, b, loc) -> index_equations loc [] (a, b)
          | a -> [a]) (subst_formula sep.cnj_typ (subst_formula given_sep.cnj_typ phi)) in
      proved (concluded @ facts) atoms in
  (* What the item asks, and what of it a report leaves out (#1251, #1419). Each
     demand has to follow from what the report states, or from what a package
     gives. A [strict] reading serves a report that rests on the item's constraint
     alone. It trusts nothing that inference chose, and any doubt refuses such a
     report. The other reading states what is missing, or leads to a note. So it
     takes the solution of a local definition for a fact in its body, where each use
     asks for what the solution does, and it passes over what no filling can
     break. *)
  let accounting ~strict h given_sep =
    let {ir_atoms; ir_opened; ir_replaced; _} =
      item_reading (opened_in_scope h given_sep) in
    let ir_atoms = if strict then ir_atoms else List.concat_map (fun atom ->
        Option.value ~default:[atom] (List.assq_opt atom ir_replaced)) ir_atoms in
    let solve_type t = subst_typ given_sep.cnj_typ (subst_typ sb t) in
    let solve phi = subst_formula given_sep.cnj_typ (resolve phi) in
    let indices t = VarSet.filter (fun v -> var_sort v <> Type_sort) (fvs_typ t) in
    let own_goal = solve_type h.hole_goal in
    let equate (t1, t2) = Eqty (t1, t2, dummy_loc) in
    let in_scope = fvs_typs (List.filter_map (function
        | _, ([], _, ty) -> Some (solve_type ty)
        | _ -> None) h.hole_gamma) in
    let is_equation = function Eqty _ -> true | _ -> false in
    let is_bound = function Terms.A _ | CFalse _ -> true | _ -> false in
    let around = definitions_around h in
    (* [resolve] gives the solution of a definition for its predicate. *)
    let premises = List.filter (function
        | PredVarU (i, _, _) -> not strict && List.mem_assoc i chi_sb && not (List.mem i around)
        | PredVarB _ -> false
        | _ -> true) in
    let within under under' = List.for_all (fun a -> List.memq a under) under' in
    (* Whether an atom beneath [under] holds wherever the hole has a value. A
       pattern can also fix an index, as [Zero] of the type [Gate 0] does. *)
    let given = sep_formula given_sep in
    let unconditional under = List.for_all (function
        | Eqty (t1, t2, loc) ->
          List.for_all (function
              | Eqty (t, _, _) -> typ_sort t = Type_sort
              | a -> proved given [a]) (index_equations loc [] (t1, t2))
        | PredVarU _ -> true
        | a -> proved given [a]) (solve (premises under)) in
    (* A use of a local definition asks for what the definition does, at the type
       of the use. After [let rec g = fun x -> 2 * x in], the use of [g] in
       [Two (g u, 3 * v)] is what relates [u] to [v]. Each atom comes with whether
       the body needs it, since inference can ask for more in the solution. *)
    let unread_use = ref false and copied = ref VarSet.empty in
    let solution i t = solution_at ~generalized:copied i (subst_typ sb t) in
    let needed = Hashtbl.create 4 in
    let rec uses_of ir_atoms = List.concat_map (function
        (* Outside its body, the item only has some type. *)
        | Asserted under, PredVarU (i, use, _)
          when own_chi <> Some i
            || List.exists (function PredVarU (j, _, _) -> i = j | _ -> false) under ->
          (match solution i use with
           | None -> unread_use := true; []
           | Some phi -> List.map2 (fun a needed -> (Asserted under, a), needed) phi (needs i))
        | _ -> []) ir_atoms
    (* Which atoms of the solution of [i] its body asks for. *)
    and needs i = match Hashtbl.find_opt needed i with
      | Some needs -> needs
      | None ->
        let phi = snd (List.assoc i chi_sb) in
        let all = List.map (fun a -> strict || not (is_bound a)) phi in
        Hashtbl.replace needed i all;
        if not (List.mem false all) then all else
          let rec inside inner = function
            | PredVarU (j, _, _) :: _ when i = j -> unconditional (List.rev inner)
            | PredVarU _ :: _ | [] -> false
            | a :: outer -> inside (a :: inner) outer in
          let body = List.filter (function
              | Asserted under, _ -> inside [] under | _ -> false) ir_atoms in
          let body = body @ List.filter_map (fun (atom, needed) ->
              if needed then Some atom else None) (uses_of body) in
          let own = List.concat_map (function
              | Premise, PredVarU (j, t, _) when i = j ->
                Option.value ~default:[] (solution i t)
              | _ -> []) ir_atoms in
          let needs = if List.compare_lengths own phi <> 0 then all else
              match unify ~use_quants:false empty_q
                      (solve (List.filter is_equation own
                              @ List.filter_map (function
                                  | _, (Eqty _ | Terms.A _ as a) -> Some a | _ -> None) body)) with
              | exception (Contradiction _ | NoAnswer _) -> all
              | sep -> List.map2 (fun a known ->
                  known || proved (given @ sep_formula sep)
                    (subst_formula sep.cnj_typ (solve [a]))) own all in
          Hashtbl.replace needed i needs; needs in
    let uses = uses_of ir_atoms in
    let doubtful = List.filter_map (fun ((_, a), needed) -> if needed then None else Some a) uses in
    let ir_atoms = ir_atoms @ List.map fst uses in
    (* The types that inference finds for the definitions. The bodies have to
       have them, so these are among what the item asks. *)
    let definitions = List.concat_map (function
        | Premise, PredVarU (i, t, _) when own_chi <> Some i ->
          (match List.assoc_opt i chi_sb with
           | None -> []
           | Some (_, phi) ->
             List.filter is_equation (sb_phi_unary (subst_typ sb t) phi))
        | _ -> []) ir_atoms in
    (* Each use of a definition around the hole has an instance of the hole's
       type. These are the equations between the goal's index and the index at
       the uses in the positions that [here] accepts, with the types solved by
       [typ]. *)
    let at_uses ~here typ goal_vs =
      let of_goal t = let vs = indices t in
        not (VarSet.is_empty vs) && VarSet.subset vs goal_vs in
      let rec pairs acc = function
        | TCons (CNam "Integer", [t1]) as own, (TCons (CNam "Integer", [t2]) as use) ->
          if of_goal t1 || of_goal t2 then equate (own, use) :: acc else acc
        | TCons (c1, ts1), TCons (c2, ts2) when c1 = c2 && List.compare_lengths ts1 ts2 = 0 ->
          List.fold_left pairs acc (List.combine ts1 ts2)
        | Fun (a1, b1), Fun (a2, b2) -> pairs (pairs acc (a1, a2)) (b1, b2)
        | t1, t2 when typ_sort t1 <> Type_sort && (of_goal t1 || of_goal t2) ->
          equate (t1, t2) :: acc
        | _ -> acc in
      let defined = List.filter_map (function
          | Premise, PredVarU (i, t, _) when List.mem i around -> Some (i, t)
          | _ -> None) ir_atoms in
      List.concat_map (function
          | Asserted under, PredVarU (i, use, _) when here under ->
            List.concat_map (fun (j, own) ->
                if i <> j then [] else
                  let typ t = subst_typ typ (solve_type t) in
                  pairs [] (typ own, typ use)) defined
          | _ -> []) ir_atoms
      |> List.concat_map (function
          | Eqty (t1, t2, loc) -> index_equations loc [] (t1, t2)
          | a -> [a]) in
    let always = lazy (List.filter_map (function
        | Asserted under, (Eqty _ as a) when unconditional under -> Some a
        | _ -> None) ir_atoms) in
    (* An index of the goal that is in scope, or a number, has to follow from what
       holds whatever the indices are. In
         let rec h = ? in match u with y when u <= 1 -> Two (h, u) | …
       [h] is [u] in the first arm, and [1] fits as well. *)
    let goal_follows ~goal scope =
      let shown = List.fold_left (fun vs (_, t) -> VarSet.union vs (indices t))
          VarSet.empty scope in
      (* The goal with a variable for each such index, and the pairs of the two. *)
      let found = ref [] in
      let rec opened = function
        | TCons (c, ts) -> TCons (c, List.map opened ts)
        | Fun (t1, t2) -> let t1 = opened t1 in Fun (t1, opened t2)
        | t when typ_sort t <> Type_sort && VarSet.subset (indices t) shown ->
          let v = TVar (VNam (typ_sort t, sprintf "index %d of the goal" (List.length !found))) in
          found := (v, t) :: !found; v
        | t -> t in
      let opened = opened goal in
      !found = [] ||
      let {cnj_typ; _} as sep = unify ~use_quants:false empty_q
          (equate (own_goal, opened) :: List.map equate scope @ solve (Lazy.force always)) in
      let typ = subst_typ cnj_typ in
      proved (at_uses ~here:unconditional cnj_typ (indices (typ own_goal)) @ sep_formula sep)
        (List.concat_map (fun (v, t) -> index_equations dummy_loc [] (typ v, typ t)) !found) in
    (* An index that only inference chooses, as that of what a call or a
       definition gives. The inputs, the goal, the arguments of local definitions
       and the contents of packages have indices of their own. *)
    let chosen ~goal scope =
      let rec arguments vs = function
        | Fun (a, r) -> arguments (results vs a) r
        | TCons (_, ts) -> List.fold_left arguments vs ts
        | _ -> vs
      and results vs = function
        | Fun (a, r) -> results (arguments vs a) r
        | TCons (_, ts) -> List.fold_left results vs ts
        | t -> VarSet.union vs (fvs_typ t) in
      let types = List.concat_map (function
          | Eqty (t1, t2, _) -> [t1; t2] | _ -> []) (solve definitions) in
      let binders = lazy (List.fold_left (fun vs (_, own) -> VarSet.union vs own)
          (fst (Lazy.force read_item)) (premise_binders [] item_cn)) in
      let fix vs = function
        | PredVarU (_, t, _) -> arguments vs (solve_type t)
        | a when strict -> VarSet.union vs (fvs_formula (solve [a]))
        (* What a premise only compares, inference has still chosen. *)
        | a -> VarSet.union vs (VarSet.inter (Lazy.force binders) (fvs_formula (solve [a]))) in
      let own = List.fold_left (fun vs (_, t) -> VarSet.union vs (fvs_typ t))
          (VarSet.union in_scope (fvs_typs [own_goal; goal])) scope in
      let fixed = List.fold_left (fun vs -> function
          | Premise, a -> fix vs a
          | Asserted under, _ -> List.fold_left fix vs under
          | Alternative, _ -> vs) (List.fold_left arguments own types) ir_atoms in
      (* A filling also chooses the indices of what the item gives. *)
      let given_back = if strict then [] else
          Option.to_list own_typ @ List.filter_map (function
              | Premise, PredVarU (i, t, _) when own_chi = Some i -> Some t
              | _ -> None) ir_atoms
          |> List.concat_map (fun t -> match solve_type t with
              (* The solution can leave out the type of a value. *)
              | TVar _ as t ->
                (match unify ~use_quants:false empty_q (solve (Lazy.force always)) with
                 | exception (Contradiction _ | NoAnswer _) -> []
                 | {cnj_typ; _} -> [subst_typ cnj_typ t])
              | t -> [t]) in
      let defined = List.fold_left results VarSet.empty (given_back @ types) in
      fun v -> var_sort v <> Type_sort && not (VarSet.mem v fixed)
               && (VarSet.mem v defined || not (q.uni_v v)
                   || not strict && VarSet.mem v !copied) in
    (* What [atoms] ask of the other indices so that the indices [inner], which
       inference chooses, have values. An atom such as [k = max (n, 0)] gives [k] a
       value where no conjunction says what the atoms ask without [k]. Such atoms
       are the first part of the answer. *)
    let without_chosen ~inner atoms =
      let orders, atoms = List.partition (function
          | Terms.A (Order_atom _ | Lattice_atom _) -> true | _ -> false) atoms in
      (* The least element meets all bounds from above, and the greatest one all
         from below. *)
      let bounded v = List.filter (fun a -> VarSet.mem v (fvs_atom a)) orders in
      let from_above v = List.for_all (function
          | Terms.A (Order_atom (OrderDefs.Leq (OrderDefs.OVar w, _, _))
                    | Lattice_atom (LatticeDefs.Leq (LatticeDefs.LVar w, _, _))) -> v = w
          | _ -> false) (bounded v)
      and from_below v = List.for_all (function
          | Terms.A (Order_atom (OrderDefs.Leq (_, OrderDefs.OVar w, _))
                    | Lattice_atom (LatticeDefs.Leq (_, LatticeDefs.LVar w, _))) -> v = w
          | _ -> false) (bounded v) in
      let met v = VarSet.mem v inner && (from_above v || from_below v) in
      let orders = List.filter (fun a -> not (VarSet.exists met (fvs_atom a))) orders in
      (* The index that an extremum gives a value of its sort, whatever the
         indices are that [known] accepts. *)
      let defined known = function
        | Terms.A (Num_atom (NumDefs.Opti (t1, t2, _))) as a ->
          (match linear_of_term t1, linear_of_term t2 with
           | Some (vars1, _), Some (vars2, _) ->
             List.find_map (fun (v, c) ->
                 if not (known v) && VarSet.for_all (fun w -> w = v || known w) (fvs_atom a)
                    && Num.eq_num (Num.abs_num c) (Num.num_of_int 1)
                    && (match List.assoc_opt v vars2 with
                        | Some d -> Num.eq_num c d | None -> false)
                    && (var_sort v <> Int_sort
                        || Contract.integral_bounds ~inner:(VarSet.singleton v) [a])
                 then Some (v, a) else None) vars1
           | _ -> None)
        | _ -> None in
      (* Each definition uses only the indices defined before it. *)
      let rec define inner definitions atoms =
        match List.find_map (defined (fun v -> not (VarSet.mem v inner))) atoms with
        | Some (v, a) ->
          define (VarSet.remove v inner) (a :: definitions) (List.filter ((!=) a) atoms)
        | None -> inner, definitions, atoms in
      if not (VarSet.disjoint inner (fvs_formula orders)) then None else
        match Contract.project ~inner atoms with
        | Some atoms -> Some ([], orders @ atoms)
        | None ->
          let inner, definitions, atoms = define inner [] atoms in
          if definitions = [] then None else
            Option.map (fun atoms -> definitions, orders @ atoms)
              (Contract.project ~inner atoms) in
    (* What the item asks, by the premises beneath which it does. The body of a
       definition is on every path here. Its equations go with those outside it,
       since they can define together what inference chooses. Only its bounds can
       need the facts of the solution. *)
    let grouped atoms = List.fold_left (fun groups -> function
        | _, a when List.memq a ir_opened -> groups
        | Asserted under, (Eqty _ | Terms.A _ | CFalse _ as a) ->
          let premise = List.filter (function
              | PredVarU _ -> not (is_equation a) | _ -> true) (premises under) in
          let same, others = List.partition (fun (premise', _) ->
              List.equal (==) premise premise') groups in
          (premise, a :: List.concat_map snd same) :: others
        | _ -> groups) [] (List.map (fun a -> Asserted [], a) definitions @ atoms) in
    let demands = grouped (List.filter (fun (_, a) -> not (List.memq a doubtful)) ir_atoms) in
    let read_all () = not !unread_use && List.for_all (function
        | (Asserted _ | Premise), _ -> true
        (* The reading does not say which alternative holds. The precondition of
           a local signature is one too, and concerns only its own variables. *)
        | Alternative, a -> VarSet.disjoint in_scope (fvs_formula (solve [a]))) ir_atoms in
    (* What the item asks beneath each premise and does not follow from the
       report. An equation can say that two inputs are related, and it must not
       prove itself. So the facts are the premise and the equations asked beneath
       a part of it, which are checked on their own. The equations asked here then
       define what inference chooses for nothing else, and the rest of them have
       to follow. The second part of the answer is false where the reading cannot
       tell whether that is all. *)
    let missing ~goal scope requires conditional =
      let chosen = chosen ~goal scope in
      let demand_vars = List.map (fun (premise, asked) ->
          premise, lazy (fvs_formula (solve asked))) demands in
      let left (premise, asked) =
        let outer = List.concat_map (fun (premise', asked) ->
            if within premise premise' && not (within premise' premise)
            then List.filter is_equation asked else []) demands in
        let opened = List.filter_map (function
            | Asserted under, a when List.memq a ir_opened
              && within premise (List.filter (fun a -> strict || not (is_bound a))
                                   (premises under)) -> Some a
            | _ -> None) ir_atoms in
        (* A value that is used as the package it is was not opened. In
             let bound : Integer 0 → ∃n[0 ≤ n]. Integer n = fun u -> let p = ? in p
           an equation still gives [p] the type of the contents. *)
        let fits opened = match unify ~use_quants:false empty_q
            (solve (opened @ outer @ List.filter is_equation asked)) with
          | exception Contradiction (Type_sort, _, _, _) -> false
          | exception (Contradiction _ | NoAnswer _) | _ -> true in
        let opened = if strict || opened = [] || fits opened then opened
          else List.filter (fun a -> fits [a]) opened in
        let assumed = solve premise in
        let known = List.map equate ((own_goal, goal) :: scope)
                    @ solve (opened @ outer) @ List.filter is_equation assumed in
        match unify ~use_quants:false empty_q known with
        (* No value reaches the arm. *)
        | exception Contradiction _ -> []
        | facts ->
          let {cnj_typ; _} as sep = unify ~use_quants:false empty_q
              (known @ solve (List.filter is_equation asked)) in
          let asked_unless met = List.fold_left (fun vs (premise', own) ->
              if met premise' then vs else VarSet.union vs (Lazy.force own))
              VarSet.empty demand_vars in
          let elsewhere = asked_unless (fun premise' -> within premise' premise) in
          (* What defines an index in scope would hide it from the report. *)
          let define_inner, facts = define_away
              (fun v -> not (VarSet.mem v in_scope)) (sep_formula facts) in
          let define_scope, facts = define_away (fun _ -> true) facts in
          let define_known phi = define_scope (define_inner phi) in
          let own v = chosen v && not (VarSet.mem v elsewhere) in
          (* What is asked beneath more premises is checked with the equations
             asked here. *)
          let apart = if strict then elsewhere else asked_unless (fun premise' ->
              within premise' premise || within premise premise') in
          let define, rest = define_away
              (fun v -> chosen v && not (VarSet.mem v apart)) (define_known (sep_formula sep)) in
          let define_all phi = define (define_known (subst_formula cnj_typ phi)) in
          let settle phi = define_all (solve phi) in
          (* The types of an item can be large, and only its bounds have to follow. *)
          let bounds phi = define_all (List.filter is_bound (solve phi)) in
          let goal_vs = VarSet.union (indices (subst_typ cnj_typ own_goal))
              (indices (subst_typ cnj_typ goal)) in
          let facts =
            define (define_known (at_uses ~here:(fun under' ->
                within premise (premises under') || unconditional under') cnj_typ goal_vs))
            @ bounds (given @ assumed) @ define facts in
          let conditional = List.map (fun {Holes.premise; conclusion} ->
              {Holes.premise = settle premise; conclusion = settle conclusion}) conditional in
          let follows under a =
            package_gives a
            || follows_from given_sep (settle requires) conditional under [a] in
          let unproved under = List.filter (fun a -> is_bound a && not (follows under a)) in
          let shown = settle [Eqty (goal, goal, dummy_loc)] @ settle (List.map equate scope)
                      |> fvs_formula |> VarSet.union
                        (fvs_typs (List.map (subst_typ cnj_typ) (goal :: List.map snd scope))) in
          (* A filling cannot break a demand that nothing links to what the hole
             shows. The facts of a package can be what links it. A bound on an index
             that inference chooses asks of the others that the index has a value. *)
          let without_own under atoms =
            if strict then unproved under atoms else
              let linked = connected_by fvs_atom shown (under @ atoms) in
              let atoms = List.filter (fun a ->
                  List.memq a linked || VarSet.is_empty (fvs_atom a)) atoms in
              let inner = VarSet.filter own (fvs_formula (unproved under atoms)) in
              if VarSet.is_empty inner then unproved under atoms else
                match without_chosen ~inner atoms with
                | None -> raise Exit
                | Some (definitions, atoms) -> unproved (definitions @ under) atoms in
          (* [settle] would solve away the equations that say when an arm runs. *)
          let shown_premise phi =
            List.filter is_equation phi @ bounds phi in
          List.filter (fun (_, atoms) -> atoms <> [])
            ((shown_premise assumed, without_own facts (List.filter is_bound rest))
             :: List.map (fun arm ->
                 let under = solve (Option.value ~default:[] arm.ar_premise) in
                 shown_premise under,
                 without_own (facts @ bounds under) (bounds arm.ar_atoms))
               (beneath_conditions h given_sep
                  {ar_premise = Some premise; ar_atoms = asked;
                   ar_binders = VarSet.diff (fvs_formula (resolve premise)) in_scope})) in
      let sure = ref true in
      let left group = try left group with Exit | Contradiction _ | NoAnswer _ ->
        sure := false; [] in
      let asked = List.concat_map left demands in
      (* Where the reading does not follow all of the item, the type that inference
         finds for the item says what the rest can ask of numbers. *)
      let typed = if strict || read_all () then [] else
          List.filter (function Eqty _ | Terms.A (Num_atom _) -> true | _ -> false)
            (List.concat_map (function
                 | Premise, PredVarU (i, t, _) when own_chi = Some i ->
                   Option.value ~default:[] (solution i t)
                 | _ -> []) ir_atoms) in
      let doubtful = List.filter is_bound typed @ doubtful in
      if doubtful <> [] && List.exists (fun (_, asked as group) ->
          List.exists (fun a -> List.memq a doubtful) asked && left group <> [])
          (grouped (List.map (fun a -> Asserted [], a) typed @ ir_atoms))
      then sure := false;
      asked, !sure && (not strict || read_all ()) in
    solve_type, goal_follows, missing in
  (* What the item asks of the caller's indices, beyond what the report states
     already (#1383, #1419). It holds wherever the hole has a value: a filling asks
     the callers for it, or returns a package whose facts prove it. The graph and
     [item_requires] read what is asked of the hole's own value, and only they can
     refuse the hole, so this leaves out what no report can state. [report] then
     finds that it is missing. *)
  let requires_of_callers ?max_rows h given_sep requires conditional =
    let typ_vars t =
      fvs_typ (subst_typ given_sep.cnj_typ (tuple_package_typ (subst_typ sb t))) in
    let in_scope = List.fold_left (fun vs -> function
        | _, ([], _, ty) -> VarSet.union vs (typ_vars ty)
        | _ -> vs) VarSet.empty h.hole_gamma in
    let callers = VarSet.diff in_scope (typ_vars h.hole_goal) in
    let shown phi =
      let vs = fvs_formula phi in
      not (VarSet.is_empty vs) && VarSet.subset vs callers in
    let outer = VarSet.union in_scope (VarSet.union nice_names
        (VarSet.union (fvs_typ (subst_typ sb h.hole_goal))
           (fvs_formula (sep_formula given_sep)))) in
    let left = try
        let solve_type, _, missing = accounting ~strict:false h given_sep in
        let scope = List.filter_map (function
            | _, ([], _, ty) -> let ty = solve_type ty in Some (ty, ty)
            | _ -> None) h.hole_gamma in
        fst (missing ~goal:(solve_type h.hole_goal) scope requires conditional)
      (* The goal can still be right. [report] adds the note. *)
      with Contradiction _ | NoAnswer _ -> [] in
    let inside = VarSet.diff (fst (Lazy.force read_item)) (opened_in_scope h given_sep) in
    let arms = List.map (fun (under, atoms) ->
        {ar_premise = Some under;
         ar_atoms = List.filter (fun a -> VarSet.disjoint inside (fvs_atom a)) atoms;
         ar_binders = VarSet.diff (fvs_formula under) outer}) left in
    (* [3 n = 2 i] for [3 n + -2 i = 0]. *)
    let balanced = function
      | Terms.A (Num_atom (NumDefs.Eq (l, r, loc))) ->
        let l, r = NumDefs.(leq_zero_sides (diff l r)) in
        Terms.A (Num_atom (NumDefs.Eq (l, r, loc)))
      | a -> a in
    (* What [r] asks beyond the requirements [plain] and the implications
       [implied]. *)
    let beyond plain implied r =
      let stated = plain @ requires in
      match settle_arm_requires ?max_rows h given_sep stated [r] with
      | None -> [], []
      | Some (all, implications) ->
        let own = List.filter (fun a -> not (List.memq a stated)) all in
        let own = match unify ~use_quants:false empty_q (subst_formula given_sep.cnj_typ own) with
          | exception (Contradiction _ | NoAnswer _) -> []
          | sep -> snd (define_away (fun v -> not (VarSet.mem v callers)) (sep_formula sep)) in
        let follows = follows_from given_sep stated (implied @ conditional) in
        (* One of two atoms that say the same is enough. *)
        List.rev (List.fold_left (fun kept a ->
            if shown [a] && not (follows kept [a]) then a :: kept else kept) []
            (List.map balanced own)),
        List.filter (fun {Holes.premise; conclusion} ->
            shown (premise @ conclusion) && not (follows premise conclusion)) implications in
    (* A plain requirement can prove a part of an earlier arm's premise. *)
    let rec settled plain =
      let plain' = List.fold_left (fun plain r -> plain @ fst (beyond plain [] r)) plain arms in
      if List.compare_lengths plain plain' = 0 then plain else settled plain' in
    let plain = settled [] in
    plain, List.fold_left (fun implied r -> implied @ snd (beyond plain implied r)) [] arms in
  (* What the finished report [r] leaves out. *)
  let left_out ~strict h r =
    let given_sep = unify ~use_quants:false empty_q
        (resolve (List.concat_map observed_with_links h.hole_scope)) in
    let solve_type, goal_follows, missing = accounting ~strict h given_sep in
    let goal = Option.get r.Holes.goal in
    (* The report has names of its own, and one can be the name of another index in
       the item. The types of the variables in scope tie them to the item's. *)
    let scope = List.filter_map (fun (x, sch) ->
        match sch, List.find_opt (fun b -> b.Holes.name = x) r.bindings with
        | ([], _, ty), Some {Holes.scheme = [], _, shown; _}
          when List.assoc x h.hole_gamma == sch -> Some (solve_type ty, shown)
        | _ -> None) h.hole_gamma in
    let _, renaming = freshening (VarSet.elements (fvs_typs (goal :: List.map snd scope))) in
    let named phi = hvsubst_formula renaming phi in
    let goal = hvsubst_typ renaming goal
    and scope = List.map (fun (own, shown) -> own, hvsubst_typ renaming shown) scope in
    if strict && not (goal_follows ~goal scope) then [], false
    else missing ~goal scope (named r.requires) (List.map (fun {Holes.premise; conclusion} ->
        {Holes.premise = named premise; conclusion = named conclusion}) r.conditional) in
  (* Whether the report [r], which rests on the item's constraint alone, accounts
     for all that the item asks. A demand that is lost without a trace would make
     the report wrong, so any that does not follow refuses the report. That
     includes one on the goal's own index, and one that no report can state. *)
  let accounts_for h r =
    try left_out ~strict:true h r = ([], true) with Contradiction _ | NoAnswer _ -> false in
  let report_observed h =
    let refuse = refused h.hole_loc in
    let plain = h.hole_cases = None && h.hole_guard = None in
    (* Guards use the lambda links separately. *)
    let facts o =
      if h.hole_guard = None then observed_with_links o else observed (Lazy.force o) in
    let base_given = resolve (List.concat_map facts h.hole_scope) in
    let base_given_sep = unify ~use_quants:false empty_q base_given in
    (* What the graph read before it met a use that it cannot follow is only a
       part, and the constraint has it too. *)
    let base_requires, arm_requires =
      if by_constraint h then [], [] else requires_of_graph h base_given_sep in
    let base_requires = if h.hole_guard <> None then base_requires else
        List.filter (fun a -> not (package_gives a)) base_requires in
    let max_rows = if plain then None else Some !GuardBudget.search_max_rows in
    let result_bounds result =
      match fst (item_requires ?max_rows ~result h base_given_sep) with
      | `Bounds bounds -> bounds
      | `Conflict | `Varies _ | `Unseen | `Unread | `Skipped | `Read _ -> [] in
    let reading, leaves_out =
      if h.hole_guard = None then item_requires ?max_rows h base_given_sep
      else `Read ([], [], None), fun _ _ -> None in
    match reading with
    | `Conflict -> refuse obs_later_use_msg
    | `Varies reason -> refuse reason
    | `Unseen -> refuse obs_callers_msg
    | `Unread -> refuse obs_ambiguous_msg
    (* [report] then gives the reason for its refusal. *)
    | `Skipped when !(h.hole_recursive_use) || !(h.hole_obs_unavailable) <> None ->
      refuse obs_recursive_use_msg
    | (`Skipped | `Bounds _ | `Read _) as reading ->
    let requires, premised, spares_callers = match reading with
      | `Skipped | `Bounds _ -> [], [], None
      | `Read found -> found in
    let is_dead r = List.exists (function CFalse _ -> true | _ -> false) r.ar_atoms in
    let premise r = Option.value ~default:[] r.ar_premise in
    (* The graph has read most of the dead arms that the item states. *)
    let premised = List.filter (fun r ->
        not (is_dead r && List.exists (fun r' ->
            is_dead r' && r'.ar_premise <> None
            && follows_from base_given_sep [] [] (premise r) (premise r')) arm_requires))
        premised in
    let on_negated () = h.hole_unproved := true in
    let settle ?on_settled =
      settle_arm_requires ?max_rows h base_given_sep ?on_settled ~on_negated in
    let stated = match spares_callers with
      | None ->
        Option.to_result ~none:obs_ambiguous_msg
          (settle (requires @ base_requires) (arm_requires @ premised))
      | Some spares ->
        match settle base_requires arm_requires with
        | None -> Error obs_ambiguous_msg
        | Some (_, conditional) as graph ->
          let follows = follows_from base_given_sep base_requires conditional in
          let requires = List.filter (fun a -> not (follows [] [a])) requires
          and premised = List.filter (fun r ->
              not (follows (premise r) r.ar_atoms)) premised in
          (* The graph's report stays where the item adds nothing to it, unless
             it rests on what #1153 added. *)
          if requires = [] && premised = [] && not !(h.hole_unproved) then
            Option.to_result ~none:obs_ambiguous_msg graph
          else
            let settled = ref [] in
            match settle (requires @ base_requires) (arm_requires @ premised)
                    ~on_settled:(fun implication -> settled := implication :: !settled) with
            | Some (requires, conditional) as stated
              when spares ~settled:!settled requires conditional ->
              Option.to_result ~none:obs_ambiguous_msg stated
            | _ -> Error obs_callers_msg in
    let stated = Result.bind stated (fun (requires, conditional) ->
        match leaves_out requires conditional with
        | Some (`Refuse msg) -> Error msg
        | Some (`Note msg) -> Ok (requires, conditional, Some msg)
        | None -> Ok (requires, conditional, None)) in
    let stated = if not states_callers then stated else
        Result.map (fun (requires, conditional, incomplete) ->
            let plain, implied = requires_of_callers ?max_rows h base_given_sep requires conditional in
            requires @ plain, conditional @ implied, incomplete) stated in
    match stated with
    | Error msg -> refuse msg
    (* Then the constraint has not confirmed what #1153 added. *)
    | Ok _ when !(h.hole_unproved)
             && (match reading with `Skipped -> true | `Bounds _ | `Read _ -> false) ->
      refuse obs_ambiguous_msg
    (* A guard that ignores the implication could break it, and taking the
       conclusion for a fact would demand too much of the branches. *)
    | Ok (_, _ :: _, _) when h.hole_guard <> None -> refuse obs_ambiguous_msg
    | Ok (base_requires, conditional, incomplete) ->
    (* So [report] keeps "any type" only where [admits_scope] confirms it (#1334). *)
    if reading = `Skipped then h.hole_unproved := true;
    Option.fold ~none:Fun.id ~some:Holes.mark_incomplete incomplete @@
    let primary, alternative = match h.hole_guard with
      | Some gh -> guard_entry h gh base_given_sep base_requires
      | None -> (base_given_sep, plain_entry), None in
    let run ?unverified entry =
      let unguarded = ref None in
      let r = report_with_entry ~plain ~unguarded ?unverified ~result_bounds h base_given base_requires
          conditional entry in
      r, !unguarded in
    let first, first_result = run primary in
    let chosen = match first.guard, first_result, alternative with
    | Some {guard_outcome = Guard_failed; _}, _, Some retry
    | Some {guard_outcome = Guard_abduced; else_status = Some (Else_fails _); _}, _, Some retry
    | _, Some Result_follows_else, Some retry ->
      let second_result = ref None and unverified = ref None in
      let second = try_report h.hole_loc (fun () ->
          let second, result = run ~unverified (Lazy.force retry) in
          second_result := result; second) in
      (match second.guard, !second_result, first_result with
       | Some ({guard_outcome = Guard_not_needed; _}
              | {guard_outcome = Guard_abduced; else_status = Some Else_checks; _} as g), _, _ ->
         (match !unverified, first.guard with
          | None, _ -> second
          (* That no guard was found would then say too much. A failure that
             [first] names stands. *)
          | reason, Some {guard_outcome = Guard_failed; _} ->
            {second with guard = Some
                 {g with guard_outcome = Guard_undecided; comparisons = []; carriers = [];
                         else_status = None; guard_edit = None; guard_reason = reason}}
          | _ -> first)
       (* The identity types the [then] arm but not the [else] arm. Another
          result may type both, unless the arms provably differ. *)
       | Some g, Some (Result_guarded (Branches, _) | Result_differs Branches as differs),
         (None | Some (Result_shared | Result_unknown _ | Result_guarded _)) ->
         let gave_up = match differs with
           | Result_guarded (_, reason) -> reason
           | _ -> None in
         {second with guard = Some {g with
              guard_outcome = Guard_undecided;
              guard_reason = unshared_result_reason (Result_guarded (Branches, gave_up))}}
       (* A guard may type what the retry leaves undecided. *)
       | Some {guard_outcome = Guard_undecided; _}, Some (Result_unknown _), None -> second
       | _ -> first)
    | _ -> first in
    let proposing r = match r.Holes.guard, h.hole_guard with
      | Some _, Some gh
        when gh.gh_then_holes
          || (match gh.gh_else with Some (_, _, holes) -> holes | None -> false)
          (* Inference would not see what the branches of another guard ask. *)
          || List.exists (fun o -> o.hole_guard <> None && o.hole_loc <> h.hole_loc)
            observations ->
        {r with proposals = lazy []}
      | Some {guard_outcome = Guard_undecided | Guard_not_needed; _}, Some gh ->
        {r with proposals = lazy (preserving_fresh_ids @@ fun () ->
             let found = ref [] in
             ignore (try_report h.hole_loc (fun () ->
                 let entry, _ =
                   guard_entry ~open_types:true h gh base_given_sep base_requires in
                 report_with_entry ~proposals:found ~plain ~unguarded:(ref None)
                   h base_given base_requires conditional entry));
             !found)}
      | _ -> r in
    proposing @@
    match chosen.guard, first_result, h.hole_guard with
    | Some ({guard_outcome = Guard_failed; guard_reason; _} as g), None, Some gh
      when not (no_guard_types h gh) ->
      let reason = "the branch does not check at the types inferred without it"
                   ^ Option.fold ~none:"" ~some:(fun msg -> ": " ^ msg) guard_reason in
      {chosen with guard = Some
           {g with guard_outcome = Guard_undecided; guard_reason = Some reason}}
    | _ -> chosen in
  (* Whether a hole whose type is a variable can take a value of any type, and
     the variables in its scope (#1152). A call gives the hole's type at the
     call's arguments, so [let _ = Two (g True, g 0) in ?] admits [0] but not
     the parameter of [g].
     The check fills the hole with a new type, then with a tuple of the new
     type and the types of these variables. The hole's type must equal the
     filling's in each definition around the hole, and at each call of one,
     where the definition's variables have the types that the call gives them.
     A type that a call leaves open may be solved for, as inference would, but
     a variable of a written scheme stays itself, also where the scheme belongs
     to a caller, and does not leave its scheme. A type that a constructor
     pattern opens counts as open, and inference gives up on such a filling.
     The check first ignores indices. If it succeeds, it runs again and solves
     the equations between them, since [let _ = Two (g 0, g 1) in 0] does not
     admit the parameter of [g] (#1399). The second run spares a call that gives
     a definition its own result, as in [if m <= i then ? else loop (i + 1)].
     The type of [i] has another index there, and refusing the hole would lose
     the report for most loops. That run also reads what a definition asks of its
     inputs at each call, and keeps the index of an opened package apart from
     every index outside (#1420).
     The answer is [None] when the item's equations cannot tell. Without any
     filling, they can have no common solution where two patterns give one type
     shapes that contain type variables (see [types_by_arm]).
     An unmarked hole then keeps its report, which is nearly always right.
     Where the arms contradict each other, their indices cannot be solved for.
     So a filling that fits must give one type the same indices everywhere, or
     the answer is [None].
     A filling's type can grow exponentially in the program, as it can in
     inference. A definition that calls another one on its own result squares
     what it holds. The answer is [Some false] past [scope_types_limit], which
     counts the visits of [children]. Only the second run then keeps the first
     one's answer, since the fillings have fitted but for their indices. Two
     kinds of copies are not counted. The
     program's own types are as large as inference made them. A call renames
     the equations of a definition after [vars_in] has visited them. *)
  let admits_scope h =
    let new_type = TCons (CNam "a new type", []) in
    let walked = ref 0 in
    (* The equations of a filling are solved through this function, so their
       solution cannot grow past the limit. *)
    let children t =
      incr walked;
      if !walked > scope_types_limit then raise Exit;
      match t with
      | TCons (_, args) -> args
      | Fun (a, b) -> [a; b]
      | TVar _ | Alien _ -> [] in
    let rec mentions types t =
      List.mem t types || List.exists (mentions types) (children t) in
    (* Solves equations between types. [unify] would apply the
       substitution to itself, and the types could then grow before they are
       counted. The variables of [hidden] are replaced first. The result
       applies the solution to a type. *)
    let solution ~indices hidden eqs =
      let sb = Hashtbl.create 16 and left = ref [] in
      let rec root = function
        | TVar v as t -> Option.fold ~none:t ~some:root (Hashtbl.find_opt sb v)
        | t -> t in
      let rec occurs v t = match root t with
        | TVar w -> v = w
        | t -> List.exists (occurs v) (children t) in
      let rec equate t1 t2 = match root t1, root t2 with
        | TVar v, TVar w when v = w -> ()
        | t, t' when indices <> `Ignored && (is_index_term t || is_index_term t') ->
          if t <> t' then
            if indices = `Solved then left := (t, t') :: !left
            else raise No_common_type
        | TVar v, (TVar _ as t) when VarSet.mem v hidden -> Hashtbl.replace sb v t
        | t, TVar v | TVar v, t ->
          if occurs v t then raise No_common_type else Hashtbl.replace sb v t
        | (TCons (c, ts) as t), (TCons (c', ts') as t')
          when c = c' && List.compare_lengths ts ts' = 0 ->
          List.iter2 equate (children t) (children t')
        | (Fun _ as t), (Fun _ as t') -> List.iter2 equate (children t) (children t')
        | Alien _, Alien _ -> ()
        | _ -> raise No_common_type in
      List.iter (fun (t1, t2) -> equate t1 t2) eqs;
      let rec apply t =
        let t = root t in
        match t, List.map apply (children t) with
        | TCons (c, _), args -> TCons (c, args)
        | Fun _, [a; b] -> Fun (a, b)
        | t, _ -> t in
      sb, apply, !left in
    let equations_of = List.concat_map (fun types ->
        List.filter (function Terms.A (Num_atom _) -> true | _ -> false)
          (index_equations h.hole_loc [] types)) in
    (* What the let whose RHS has the type [rhs] opens, as the constraint has it.
       A package that the item infers belongs to the answer. *)
    let opened_by rhs others =
      if infers_contents rhs others then None
      else Option.map (fun (vs, entered) ->
          let op_witnesses = VarSet.diff vs (package_parameters entered) in
          let op_equations, op_facts = List.partition (function
              | Eqty _ -> true | _ -> false) entered in
          {op_lets = VarSet.empty; op_equations; op_facts; op_witnesses})
          (entered_package rhs others) in
    (* [item_atoms] puts what follows the opening of a package that can be empty
       beneath a condition, and so loses the types of the calls there. *)
    let atoms_beneath_openings, always_open, can_be_empty =
      let always = ref [] and at_times = ref [] in
      let atoms = lazy (
        let plain rhs = match subst_typ sb rhs with TCons (Extype _, _) -> false | _ -> true in
        let opened rhs others =
          let o = opened_by rhs others in
          Option.iter (fun o ->
              let kind = if Contract.project ~inner:o.op_witnesses o.op_facts = Some []
                then always else at_times in
              kind := o :: !kind) o;
          o in
        positioned_atoms ~plain ~opened ~lets:(ref VarSet.empty) [] item_cn) in
      let whose openings = fun p -> ignore (Lazy.force atoms);
        List.find_opt (fun o -> List.mem p o.op_facts) !openings in
      (* The opening that has the premise [p], if it always has a value, or if it
         can be empty. *)
      atoms, whose always, whose at_times in
    let check ~indices (solve_all, in_arm) =
      let item_atoms = if indices = `Solved then atoms_beneath_openings else item_atoms in
      let shape = if indices = `Ignored then shape else Fun.id in
      let raw_atom a = List.hd (tuple_package_indices [a]) in
      let number_equation = function
        | Terms.A (Num_atom (NumDefs.Eq _)) -> true
        | _ -> false in
      (* What premises say of indices. *)
      let index_facts ?(define = Fun.id) solve = List.concat_map (fun a -> match raw_atom a with
          | Eqty (a, b, _) -> equations_of [solve a, solve b]
          | Terms.A (Num_atom _) as a -> define [a]
          | _ -> []) in
      (* Whether a premise equates indices where all of [under] hold. The guard
         [u <= 0] does so in a function that takes only [0 <= u]. *)
      let equates_indices under =
        let facts = lazy (index_facts ~define:(List.map solved_atom) solve_all under) in
        List.exists (function
            | Eqty (a, b, _) -> equations_of [solve_all a, solve_all b] <> []
            | Terms.A (Num_atom (NumDefs.Eq (a, b, _))) -> norm_num_term a <> norm_num_term b
            | Terms.A (Num_atom (NumDefs.Leq (a, b, loc))) as bound ->
              not (VarSet.is_empty (fvs_atom bound))
              && proved (Lazy.force facts)
                [solved_atom (Terms.A (Num_atom (NumDefs.Leq (b, a, loc))))]
            | _ -> false) in
      let optional = List.exists (fun p -> can_be_empty p <> None) in
      (* Whether equations between indices that hold beneath [prem], a part of
         [under], may not hold outside. What a package that always has a value
         says of the value is no condition. *)
      let conditional under prem =
        optional prem
        || equates_indices under (List.filter (fun p -> always_open p = None) prem) in
      (* With [let p = g u in let q = g 0 in match s with Zero -> Two (p, q)]
         and [Zero : Gate 0], where [u : Integer n] and [s : Gate n], [p] and [q]
         have one index only in the arm. Inference has given them one type
         already. So this reads the constraint and not the answer, and leaves
         what is asserted beneath such a condition to [at_calls]. *)
      let solve, define, left_over =
        if indices <> `Solved then solve_all, Fun.id, []
        else
          let eqs, rest = List.partition (function Eqty _ -> true | _ -> false)
              (List.filter_map (fun (pos, a) ->
                   let guarded = match pos with
                     | Asserted under -> conditional under under
                     | Premise | Alternative -> equates_indices [a] [a] in
                   if guarded then None else Some (raw_atom a)) (Lazy.force item_atoms)) in
          let sep = unify ~use_quants:false empty_q eqs in
          let written = VarSet.union (rigid_around h) rigid_params in
          let define, left_over = define_away (fun v -> not (VarSet.mem v written))
              (List.filter number_equation (rest @ sep_formula sep)) in
          (fun t ->
             let t = subst_typ sep.cnj_typ (tuple_package_typ t) in
             match define [Eqty (t, t, h.hole_loc)] with
             | [Eqty (t, _, _)] -> t
             | _ -> t), define, left_over in
      (* What the item asks of its indices where [under] holds, besides the
         equations that [solve] applies. The bound of [positive u] is one, and
         so is [2 * n = 0], which defines no integer. *)
      let numeric prem = index_facts solve_all prem <> [] in
      let all_bounds = lazy (List.filter_map (fun (pos, a) -> match pos, raw_atom a with
          | Asserted under, (Terms.A (Num_atom _) as a) when not (number_equation a) ->
            (* What holds beneath a package that always has a value, and does not
               speak of the value, holds outside too. *)
            let apart p = match always_open p with
              | None -> false
              | Some o ->
                let others = List.filter (fun p -> not (List.mem p o.op_facts)) under in
                VarSet.disjoint o.op_witnesses (fvs_formula (a :: others)) in
            Some (List.filter (fun p -> not (apart p)) under, a)
          | _ -> None) (Lazy.force item_atoms)) in
      let bounds = lazy (List.map (fun (under, a) ->
          List.filter (fun p -> numeric [p]) under, a) (Lazy.force all_bounds)) in
      (* The same for what a definition asks of its inputs, at each of its calls. *)
      let called = ref [] in
      let asked under =
        left_over @ define (List.filter_map (fun (under', a) ->
            if List.for_all (fun p -> List.mem p under) under' then Some a else None)
            (!called @ Lazy.force bounds)) in
      Option.bind (var_of_typ (solve h.hole_goal)) @@ fun goal ->
      let solution = solution ~indices in
      let vars_of vs = fvs_typs (List.map (fun v -> solve (TVar v)) (VarSet.elements vs)) in
      (* The type that [phi] gives to [ty], and those of its variables that
         are generalized with [bound]. *)
      let resolved bound phi ty =
        let {cnj_typ; _} = unify ~use_quants:false empty_q phi in
        let vars_in vs = fvs_typs (List.map (fun v ->
            solve (subst_typ cnj_typ (TVar v))) (VarSet.elements vs)) in
        let outer = VarSet.diff (fvs_formula phi) bound in
        VarSet.diff (vars_in bound) (vars_in outer), shape (solve (subst_typ cnj_typ ty)) in
      let types = VarSet.filter (fun v -> var_sort v = Type_sort) in
      let with_indices = if indices = `Solved then Fun.id else types in
      let rigid_vars = vars_of (VarSet.union (rigid_around h) rigid_params) in
      let rigid = types rigid_vars in
      let written_type v = TCons (CNam ("written " ^ var_str v), []) in
      let fixed = List.map (fun v -> TVar v, written_type v) (VarSet.elements rigid) in
      (* The variables that occur outside the scheme, or the definition, that
         binds [v]. *)
      let outer_of v = with_indices (vars_of (with_indices (outside_scheme_of v item_cn))) in
      (* Each definition's variable, its type, and the variables that all its
         instances share. *)
      let defs = List.filter_map (fun (bound, phi, def, _) ->
          Option.map (fun v ->
              let bound, ty =
                if indices = `Solved then VarSet.empty, solve def else resolved bound phi def in
              v, (ty, VarSet.union (with_indices rigid_vars) (VarSet.diff (outer_of v) bound)))
            (var_of_typ def)) (definitions VarSet.empty) in
      let vars_in eqs =
        let rec add vs t = match t, children t with
          | TVar v, _ -> VarSet.add v vs
          | Alien _, _ -> VarSet.union (fvs_typ t) vs
          | _, ts -> List.fold_left add vs ts in
        List.fold_left (fun vs (t1, t2) -> add (add vs t1) t2) VarSet.empty eqs in
      (* What the equations say about the variables other than [hidden], and the
         functions that apply the solution to a type and to a formula. *)
      let solved hidden eqs =
        let sb, apply, left = solution hidden eqs in
        let eqs = Hashtbl.fold (fun v t eqs ->
            if VarSet.mem v hidden then eqs else (TVar v, apply t) :: eqs) sb [] in
        if left = [] then eqs, apply, Fun.id else
          let define, left = define_away (fun v -> VarSet.mem v hidden) (equations_of left) in
          let eqs = List.filter_map (function Eqty (a, b, _) -> Some (a, b) | _ -> None)
              (define (List.map (fun (a, b) -> Eqty (a, b, h.hole_loc)) eqs)) in
          (* What is left of the hidden indices alone relates no two calls, but
             an equation of two numbers can show that a call does not fit. *)
          let shown = VarSet.union (vars_in eqs) (VarSet.diff (fvs_formula left) hidden) in
          let constant, left = List.partition (fun a -> VarSet.is_empty (fvs_atom a)) left in
          eqs @ List.filter_map (function
              | Terms.A (Num_atom (NumDefs.Eq (a, b, _))) -> Some (num a, num b)
              | _ -> None) (List.sort_uniq compare (constant @ connected_undirected shown left)),
          apply, define in
      (* The equations, if they agree with each other and the written schemes. *)
      let consistent eqs = ignore (solution VarSet.empty (fixed @ eqs)); eqs in
      let written v = VarSet.mem v rigid_vars in
      (* Past a limit, the first run's answer stays. *)
      let implied facts a = match Contract.unimplied_checked facts [a] with
        | Contract.Unimplied rest -> rest = []
        | Contract.Unsat_premise -> true
        | Contract.Limit _ -> raise Exit in
      (* Fails if the equations between indices have no solution where [facts]
         hold with what the item asks beneath [under], and [asks]. The callers
         choose the indices of the written schemes, so [facts] must prove an
         equation between those. *)
      let agree ?(asks = []) under facts left =
        let define, left = define_away (fun v -> not (written v)) (equations_of left) in
        let contradict phi = Result.is_error (check_conjunction_sat empty_q phi) in
        let known = facts @ asks @ asked under in
        if contradict left
        || contradict (left @ define known) && not (contradict known)
        || List.exists (fun a ->
            VarSet.for_all written (fvs_atom a) && not (implied (define facts) a)) left
        then raise No_common_type in
      (* Fails if the equations give an index that a pattern or a [let] opens one
         value, or give it to a variable outside. In
         [match b with Packed u -> Two (h u, h 0)], [u] can be any integer. An
         index that [facts] relate to one that inference chooses says nothing,
         since that choice can fix it. *)
      let keep_openings openings facts sb apply left =
        let witness v = List.exists (fun (own, _) -> VarSet.mem v own) openings in
        let rec index_terms acc t =
          if is_index_term t then t :: acc else List.fold_left index_terms acc (children t) in
        List.iter (fun (own, outside) ->
            let outside = Lazy.force outside in
            let define, left = define_away (fun v ->
                not (VarSet.mem v own || written v || VarSet.mem v outside)) (equations_of left) in
            let given = Hashtbl.fold (fun v _ acc ->
                if VarSet.mem v outside then index_terms acc (apply (TVar v)) else acc) sb [] in
            let given = define (equations_of (List.map (fun t -> t, num (NumDefs.Cst (0, 1)))
                                                (List.sort_uniq compare given))) in
            let facts = define facts in
            let fix, _ = define_away (fun v -> VarSet.mem v own) (List.filter number_equation facts) in
            List.iter (function
                | Terms.A (Num_atom (NumDefs.Eq (a, b, loc))) as eq ->
                  let mentioned = VarSet.inter own (fvs_atom eq) in
                  if not (VarSet.is_empty mentioned)
                  && VarSet.for_all (fun v -> written v || witness v)
                       (fvs_formula (connected_undirected mentioned facts)) then
                    let other = hvsubst_formula (snd (freshening (VarSet.elements own))) in
                    let difference = NumDefs.(Add [a; scale_term (-1) 1 b]) in
                    let same = match other [Terms.A (Num_atom (NumDefs.Eq (difference, difference, loc)))] with
                      | [Terms.A (Num_atom (NumDefs.Eq (d, _, _)))] ->
                        Terms.A (Num_atom (NumDefs.Eq (difference, d, loc)))
                      | _ -> assert false in
                    if not (implied (facts @ other facts) same) then raise No_common_type
                | _ -> ()) (fix (left @ given))) openings in
      let opened_indices = ref VarSet.empty in
      (* The equations of the item when [start] holds at the hole. As in
         inference, a definition is solved and each call takes an instance of
         the solution. A recursive call takes it from the previous pass. The
         second pass thus relates two instances of a definition, and the third
         relates them at the other recursive calls too. The work is one
         instance for each call in each pass.
         A call also gets what the definition asks of its inputs: its bounds,
         and the equations of the arms that the call reaches (#1420). The
         openings leave the indices in [free] alone, and [opened_indices] collects
         all that they get. *)
      let at_calls ~free start =
        let solutions = Hashtbl.create 16 and all = ref start in
        called := [];
        (* The arms whose premises speak of indices, or that open a package,
           until their definition's equations are known. *)
        let arms = ref [] and in_index_arm = ref false in
        let openings = ref [] and entering = ref false in
        (* The arms that do not fit and lie beneath a package that can be empty,
           since the rest of the item can still show that it is. Each has what is
           known to hold outside the package. *)
        let unless_empty = ref [] in
        let arm under own =
          {sa_under = under; sa_facts = []; sa_packages = []; sa_own = own; sa_call = []; sa_asks = [];
           sa_certain = true; sa_optional = optional under; sa_openings = !openings} in
        let within under under' = under == under' || List.for_all (fun p -> List.mem p under') under in
        (* What holds beneath [under] where [facts] hold too: the equations, the
           bounds that calls ask for, and [facts] with the premises. The calls and
           the arms around give the first equations. They can prove the premises
           of an arm that a call reaches, and what holds in that arm can prove
           those of another one. *)
        let gathered ?(own = []) ?(asks = []) arms eqs under facts =
          let around = List.filter (fun a -> within a.sa_under under) arms in
          let at_once, pending = List.partition (fun a ->
              a.sa_facts = [] && a.sa_packages = []) around in
          let calls = List.fold_left (fun calls a ->
              if List.memq a.sa_call calls then calls else a.sa_call :: calls) [] around in
          let own_of = List.concat_map (fun a -> a.sa_own)
          and asks_of = List.concat_map (fun a -> a.sa_asks) in
          let rec reach own asks pending =
            let sb, apply, left = solution VarSet.empty (fixed @ own @ eqs) in
            let facts = index_facts ~define (fun t -> apply (solve t)) under @ facts in
            let known = lazy (equations_of left @ facts @ asks @ asked under) in
            let holds a = List.mem a facts ||
                          match Contract.unimplied_checked
                                  (connected_undirected (fvs_atom a) (Lazy.force known)) [a] with
                          | Contract.Unimplied rest -> rest = []
                          | Contract.Unsat_premise | Contract.Limit _ -> false in
            let tried = Hashtbl.create 16 in
            let reached, pending = List.partition (fun a ->
                let needed = a.sa_facts @ a.sa_packages in
                match Hashtbl.find_opt tried needed with
                | Some answer -> answer
                | None ->
                  let answer = List.for_all holds needed in
                  Hashtbl.add tried needed answer; answer) pending in
            if reached = [] then (own, asks, facts), pending, (sb, apply, left)
            else reach (own_of reached @ own) (asks_of reached @ asks) pending in
          reach (own_of at_once @ List.concat calls @ own) (asks_of at_once @ asks) pending in
        let place_facts place = place.sa_facts @ place.sa_packages in
        (* Each place that [arms] tell apart, with an arm there. An arm that a
           call may miss counts for the place of the call. *)
        let places arms =
          let seen = Hashtbl.create 16 in
          List.filter_map (fun a ->
              let place = if a.sa_certain then a else
                  {a with sa_facts = []; sa_certain = true;
                          sa_optional = a.sa_packages <> [] || optional a.sa_under} in
              let key = place.sa_under, place_facts place in
              if Hashtbl.mem seen key then None
              else (Hashtbl.add seen key (); Some place)) arms in
        (* The premises around the innermost package of [under] that can be
           empty. *)
        let rec around_package = function
          | [] -> []
          | p :: under -> match can_be_empty p with
            | None -> around_package under
            | Some o -> List.filter (fun p -> not (List.mem p o.op_facts)) under in
        (* Adds what [arms] say outside the package of [e]. Its facts can prove
           premises there too, since only a package with a value matters. *)
        let outside_package eqs e =
          let arms = if e.em_packages = [] then !arms else
              List.map (fun a -> if a.sa_packages <> e.em_packages then a
                         else {a with sa_own = []; sa_asks = []}) !arms in
          let (em_own, em_asks, _), _, _ =
            gathered ~own:e.em_own ~asks:e.em_asks arms eqs e.em_under e.em_facts in
          {e with em_own; em_asks} in
        let judge_arms eqs =
          unless_empty := List.map (outside_package eqs) !unless_empty;
          List.iter (fun place ->
              let (_, asks, facts), _, (sb, apply, left) =
                gathered !arms eqs place.sa_under (place_facts place) in
              let openings = List.fold_left (fun openings a ->
                  if a.sa_under <> place.sa_under then openings else
                    List.fold_left (fun openings o ->
                        if List.memq o openings then openings else o :: openings)
                      openings a.sa_openings) [] !arms in
              try
                agree ~asks place.sa_under facts left;
                keep_openings openings facts sb apply left
              with No_common_type when place.sa_optional ->
                (* The package is one of the definition called, or one around. *)
                let em_under =
                  if place.sa_packages <> [] then place.sa_under
                  else around_package place.sa_under in
                unless_empty := outside_package eqs
                    {em_under; em_packages = place.sa_packages; em_facts = facts;
                     em_own = []; em_asks = []} :: !unless_empty) (places !arms);
          arms := [] in
        (* An arm can fix types that a call beneath it needs. [`Alone] gives them
           only to a call that cannot be typed without them, and [`Together] to
           every call. *)
        let rec arguments = function
          | Fun (a, b), Fun (a', b') -> (a, a') :: arguments (b, b')
          | _ -> [] in
        let rec unindexed_result = function
          | Fun (a, b) -> Fun (a, unindexed_result b)
          | t -> erase_index_args (ref VarSet.empty) t in
        (* Whether the definition returns the result of its own call. In
           [if m <= i then ? else loop (i + 1)], the type of [i] has another
           index at the call, and refusing the hole would lose the report for
           most loops. *)
        let loops under i call = List.exists (function
            | PredVarU (j, TVar v, _) when i = j ->
              (match List.assoc_opt v defs with
               | Some (ty, _) -> return_type (solve_all ty) = return_type (solve_all call)
               | None -> false)
            | _ -> false) under in
        let rec binds_definition = function
          | Ex (_, cn) -> binds_definition cn
          | Impl (prem, _) -> List.exists (function PredVarU _ -> true | _ -> false) prem
          | _ -> false in
        let numeric_premises = List.filter (fun p -> numeric [p]) in
        (* What the definition of predicate [i], beneath [outer], asks of its
           inputs: the bounds that always hold, and the statements that need
           the premises of an arm. [eqs], [apply] and [rewrite] are what
           [solved] gives for the definition, and [before] is [called] before
           its body. *)
        let asked_by i outer (ty, shared) ~eqs ~apply ~rewrite ~before ~whole own_arms =
          let own_premises = List.filter (fun p -> not (List.mem p outer)) in
          let rec added acc = function
            | rest when rest == before -> acc
            | (under, a) :: rest -> added ((own_premises under, [a]) :: acc) rest
            | [] -> acc in
          let stated = List.filter_map (fun (under, a) ->
              if List.exists (function PredVarU (j, _, _) -> i = j | _ -> false) under
              then Some (own_premises (numeric_premises under), define [a]) else None)
              (Lazy.force all_bounds) in
          let always, beneath = List.partition (fun (under, _) -> under = [])
              (([], left_over) :: added [] !called @ stated) in
          let plain = List.map (replace_loc_atom dummy_loc) in
          let visible = VarSet.union shared (vars_in ((ty, ty) :: eqs)) in
          (* A bound on shared variables alone holds at the definition too,
             unless it is [conditional] on the premises of an arm. *)
          let relevant ?(own = []) ~conditional phi =
            List.filter (fun a -> conditional || not (VarSet.subset (fvs_atom a) shared))
              (connected_undirected (VarSet.union visible (vars_in own)) phi) in
          let always = List.take called_limit (List.sort_uniq compare
              (relevant ~conditional:false (plain (rewrite (List.concat_map snd always))))) in
          let index_premises apply = index_facts ~define (fun t -> apply (solve t)) in
          (* A premise equates the index in a pattern with the scrutinee's, which
             is the one that a call gives. *)
          let statement a facts packages own asks =
            let define, _ = define_away (fun v ->
                VarSet.mem v !opened_indices && not (VarSet.mem v visible))
                (plain (facts @ packages)) in
            let telling phi = List.filter (function
                | Terms.A (Num_atom (NumDefs.Eq (a, b, _))) -> norm_num_term a <> norm_num_term b
                | _ -> true) (define (plain phi)) in
            let own = List.filter_map (function
                | Eqty (a, b, _) when a <> b -> Some (a, b) | _ -> None)
                (define (List.map (fun (a, b) -> Eqty (a, b, dummy_loc)) own)) in
            let asks = plain (define asks) in
            if own = [] && asks = [] then None else
              Some {a with sa_under = []; sa_facts = telling facts;
                           sa_packages = telling packages; sa_own = own; sa_call = [];
                           sa_asks = asks; sa_openings = []} in
          let beneath = List.concat_map (fun (under, asks) ->
              List.map (fun a -> under, a) asks) beneath in
          let stated_at place =
            let (own, asks, facts), missed, _ =
              gathered own_arms whole place.sa_under (place_facts place) in
            let own_facts = own_premises place.sa_under in
            let asks = asks @ List.filter_map (fun (under, a) ->
                if within under own_facts then Some a else None) beneath in
            missed, if own = [] && asks = [] then None else
              let all = own @ whole in
              match solved (VarSet.diff (vars_in all) (VarSet.union shared (fvs_typ ty))) all with
              (* The premises then hold at no call. *)
              | exception No_common_type -> None
              | own, apply, rewrite ->
                let own = List.filter (fun eq -> not (List.mem eq eqs)) own in
                let conditional =
                  place_facts place <> [] || numeric_premises own_facts <> [] in
                let packages, premises = List.partition (fun p -> can_be_empty p <> None) own_facts in
                statement place (rewrite (index_premises apply premises @ place.sa_facts))
                  (rewrite (index_premises apply packages @ place.sa_packages)) own
                  (List.filter (fun a -> not (List.mem a always))
                     (relevant ~own ~conditional (plain (rewrite asks)))) in
          (* The callers may prove what this definition does not. *)
          let at_places = List.map (fun place ->
              let missed, statement = stated_at place in
              List.filter (fun a -> a.sa_under = place.sa_under) missed, statement)
              (places own_arms) in
          let missed = List.sort_uniq compare (List.concat_map (fun (missed, _) ->
              List.map (fun a ->
                  {a with sa_own = []; sa_call = []; sa_asks = []; sa_openings = []}) missed)
              at_places) in
          let statements = List.filter_map snd at_places
                           @ List.filter_map (fun a -> snd (stated_at a)) missed in
          (* What needs the same premises holds together. *)
          let joined = join_statements called_limit (List.map (fun a ->
              {a with sa_own = []; sa_asks = []}, (a.sa_own, a.sa_asks)) statements) in
          always, List.map (fun (a, (sa_own, sa_asks)) -> {a with sa_own; sa_asks}) joined in
        let instance ~real calls under i call = match Hashtbl.find_opt solutions i with
          | None -> []
          | Some (ty, shared, eqs, (always, statements)) ->
            let own = VarSet.diff
                (List.fold_left (fun vs a ->
                     VarSet.union vs (VarSet.union (vars_in a.sa_own)
                                        (fvs_formula (a.sa_facts @ a.sa_packages @ a.sa_asks))))
                    (VarSet.union (fvs_formula always) (vars_in ((ty, ty) :: eqs))) statements)
                shared in
            let vs, renaming = freshening (VarSet.elements own) in
            let ren = hvsubst_typ renaming in
            let both = List.map (fun (a, b) -> ren a, ren b) in
            let ty = ren ty and call = shape (solve call) and eqs = both eqs in
            let ty =
              if indices = `Solved && loops under i call then
                let _, apply, _ = solution VarSet.empty (arguments (ty, call) @ eqs) in
                unindexed_result (apply ty)
              else begin
                let rename = hvsubst_formula renaming in
                if real && always <> [] then begin
                  let _, _, rewrite = solved (vars_of_list vs) ((ty, call) :: eqs) in
                  called := List.fold_left (fun called a ->
                      (numeric_premises under, a) :: called) !called (rewrite (rename always))
                end;
                let sa_call = (ty, call) :: eqs in
                (* The bounds in [called] are about the arguments of a call. *)
                if not real && always <> [] then
                  arms := {(arm under []) with sa_call; sa_asks = rename always} :: !arms;
                arms := List.map (fun a ->
                    {sa_under = under; sa_facts = rename a.sa_facts;
                     sa_packages = rename a.sa_packages; sa_own = both a.sa_own;
                     sa_call; sa_asks = rename a.sa_asks;
                     sa_certain = a.sa_certain && not real;
                     sa_optional = a.sa_optional || optional under;
                     sa_openings = !openings}) statements @ !arms;
                ty
              end in
            let typed ty call =
              let eqs, _, _ = solved (vars_of_list vs) ((ty, call) :: eqs) in eqs in
            match in_arm with
            | None -> typed ty call
            | Some in_arm ->
              match
                if calls = `Together then raise No_common_type;
                consistent (typed ty call)
              with
              | alone -> alone
              | exception No_common_type ->
                (* The call needs what its arm fixes. What the definition's type
                   shares with the arm then has the arm's types too. The
                   definition's equations also say something about variables
                   outside the arm, so they stay as they are.
                   In [match s with TBool -> g 1 | TInt -> g 1], where
                   [s : Tag a], neither call needs it. Both then have one type
                   when the hole in [g] is filled with [s]. *)
                let here t = shape (in_arm under t) in
                let _, apply, _ = solution VarSet.empty eqs in
                typed (here (apply ty)) (here call) in
        let rec body calls under cn = match ordinary_let cn, cn with
          | Some (_, c_cn, link, cn), _ ->
            let eqs = body calls under (And [c_cn; A link]) in eqs @ body calls under cn
          | None, And cns -> List.concat_map (body calls under) cns
          (* The call that the item adds for each definition passes no inputs, and
             every arm must be reachable there. *)
          | None, Ex (vs, A [PredVarU (i, (TVar v as call), _)]) when VarSet.mem v vs ->
            instance ~real:false calls under i call
          | None, (All (_, sub) | Or (_, _, sub)) when indices = `Solved ->
            let vs, sub = match cn, let_opening cn with
              | All (vs, _), _ when not (binds_definition sub) -> vs, sub
              | _, Some (rhs, _, others, _) ->
                (match opened_by rhs others with
                 | Some o -> o.op_witnesses,
                             And [A o.op_equations; Impl (o.op_facts, sub)]
                 | None -> VarSet.empty, sub)
              | _ -> VarSet.empty, sub in
            let own = VarSet.filter (fun v ->
                var_sort v <> Type_sort && solve (TVar v) = TVar v && not (written v)) vs in
            opened_indices := VarSet.union own !opened_indices;
            let own = VarSet.diff own free in
            if VarSet.is_empty own then body calls under sub else begin
              let around = !openings in
              openings := (own, lazy (vars_of (outside (fun part -> part == cn) item_cn))) :: around;
              entering := true;
              let eqs = body calls under sub in
              openings := around;
              eqs
            end
          | None, (All (_, cn) | Ex (_, cn) | Or (_, _, cn)) -> body calls under cn
          | None, Impl (prem, cn) ->
            let outer = under and enters = !entering in
            entering := false;
            let under = List.rev_append prem under in
            (match List.find_map (function
                | PredVarU (i, TVar v, _) ->
                  Option.map (fun def -> i, def) (List.assoc_opt v defs)
                | _ -> None) prem with
             | None when in_arm <> None && calls = `Alone && type_equations prem <> [] ->
               (* Two calls of an arm can need its types only together, as when
                  one result has the type [a] and the other [Bool]. *)
               let around = !all in
               let arm calls =
                 all := [];
                 let eqs = body calls under cn in
                 ignore (consistent (eqs @ !all));
                 all := !all @ around;
                 eqs in
               (try arm `Alone with No_common_type -> arm `Together)
             | None when indices = `Solved
                         && conditional under prem ->
               (* With [Zero : Gate 0] and [One : Gate 1], the arms of
                  [match u with Zero -> h 0 | One -> h 1] both return the index
                  of [u]. So what an arm says of an index holds there alone. The
                  same goes for what follows a package that can be empty. *)
               let around = !all and other_arms = !arms and inside = !in_index_arm in
               all := [];
               arms := [];
               in_index_arm := true;
               let eqs = body calls under cn in
               let own = eqs @ !all in
               arms := arm under own :: !arms @ other_arms;
               in_index_arm := inside;
               all := around;
               []
             | None ->
               if indices = `Solved && (enters || numeric prem) then arms := arm under [] :: !arms;
               body calls under cn
             | Some (i, (ty, shared)) ->
               let other_arms = !arms and before = !called in
               arms := [];
               let whole = body calls under cn in
               let whole = if VarSet.subset (vars_in start) shared then whole else start @ whole in
               let own_arms = !arms in
               judge_arms whole;
               arms := other_arms;
               all := whole @ !all;
               let hidden = VarSet.diff (vars_in whole) (VarSet.union shared (fvs_typ ty)) in
               let eqs, apply, rewrite = solved hidden whole in
               let asked = if indices <> `Solved then [], [] else
                   asked_by i outer (ty, shared) ~eqs ~apply ~rewrite ~before ~whole own_arms in
               Hashtbl.replace solutions i (ty, shared, eqs, asked);
               (* The item calls each definition after its body, also when the
                  program does not, and that call says the rest. *)
               [])
          | None, A atoms -> List.concat_map (function
              | PredVarU (i, call, _) -> instance ~real:true calls under i call
              | a when !in_index_arm ->
                (match raw_atom a with
                 | Eqty (a, b, _) -> [solve a, solve b]
                 | Terms.A (Num_atom (NumDefs.Eq (a, b, _))) -> [solve (num a), solve (num b)]
                 | _ -> [])
              | _ -> []) atoms
          | None, (ArmCheck _ | RigidInhab _) -> [] in
        let item () =
          called := [];
          unless_empty := [];
          let eqs = body `Alone [] item_cn in
          judge_arms (eqs @ !all);
          if List.exists (fun e ->
              let _, _, left = solution VarSet.empty (fixed @ e.em_own @ eqs @ !all) in
              Result.is_ok (check_conjunction_sat empty_q
                              (equations_of left @ e.em_asks @ asked e.em_under @ e.em_facts)))
              !unless_empty
          then raise No_common_type;
          eqs in
        ignore (item ());
        ignore (item ());
        let eqs = item () in
        eqs @ !all in
      (* Each written scheme's outer variables, with the types that they may
         not mention. A type that also occurs outside is not private to the
         scheme. It can come from a precondition such as [b = (a, a)] with an
         outer [a]. *)
      let outside = List.map (fun v ->
          let outer = outer_of v in
          let own = types (vars_of (VarSet.singleton v)) in
          outer, List.map written_type (VarSet.elements (VarSet.diff own outer)))
          (VarSet.elements (types rigid_params)) in
      let fill ?(free = VarSet.empty) filling =
        let start = [TVar goal, filling] in
        match
          let _, apply, left = solution VarSet.empty (fixed @ at_calls ~free start) in
          if left <> [] then agree [] [] left;
          apply
        with
        | apply ->
          not (List.exists (fun (vs, inner) -> VarSet.exists (fun v ->
              mentions inner (apply (TVar v))) vs) outside)
        | exception No_common_type -> false in
      if not (fill (TVar goal)) then None
      else if not (fill new_type) then if indices = `Solved then None else Some false
      else
        let in_scope = List.filter_map (fun (x, (vs, phi, ty as sch)) ->
            if List.assoc x h.hole_gamma != sch then None
            else
              (* A local function's scheme can mention the parameters of
                 the definitions around it. *)
              let vs, phi = List.fold_left (fun (vs, phi) -> function
                  | PredVarU (i, t, _) ->
                    let vs', phi' = Option.value ~default:([], []) (List.assoc_opt i chi_sb) in
                    vs' @ vs, sb_phi_unary t phi' @ phi
                  | a -> vs, a :: phi) (vs, []) phi in
              let bound, ty = resolved (vars_of_list vs) phi ty in
              Some (hvsubst_typ (snd (freshening (VarSet.elements bound))) ty))
            h.hole_gamma in
        let fits ?free types = fill ?free (TCons (tuple, new_type :: types)) in
        if indices <> `Solved then Some (fits in_scope) else
          (* The value of a package that is opened around the hole need not fit
             where the hole's value leaves the package. The report stays, as
             other values fit. *)
          let free = VarSet.inter !opened_indices (fvs_typs in_scope) in
          let around t = not (VarSet.disjoint free (fvs_typ t)) in
          Some (fits ~free in_scope
                && (not (List.exists around in_scope)
                    || fits (List.filter (fun t -> not (around t)) in_scope))) in
    let admits ~indices types =
      try check ~indices types with
      | Contradiction _ | NoAnswer _ | NumLogic.Projection_limit _
      | NumLogic.Nonlinear_elimination | NumDefs.Coefficient_overflow _ -> None
      | Exit -> if indices = `Solved then None else Some false in
    match Lazy.force item_types with
    | Some (solve, _) ->
      let types = solve, None in
      (match admits ~indices:`Ignored types with
       | Some true when admits ~indices:`Solved types = Some false -> Some false
       | answer -> answer)
    | None ->
      Option.bind (Lazy.force types_by_arm) (fun types ->
          if admits ~indices:`Same types = Some true then Some true
          else match admits ~indices:`Ignored types with
            | Some true -> None
            | answer -> answer) in
  (* Where the graph cannot follow a use of the hole (#1153), or the use is of
     a recursive call's result, which has its own instance of the hole's type
     (#1099), the item's constraint still holds that use. It clears only a hole
     of any type. No constraint holds a guard's detached branches. *)
  let detached_uses = has_detached_uses observations in
  (* What inference chose with the hole open, a filling can make it choose
     otherwise (#1211). *)
  (* The type of the definition with the predicate [i], as its body has it. *)
  let definition_type i = List.find_map (function
      | Premise, PredVarU (j, t, _) when i = j -> Some t | _ -> None)
      (Lazy.force item_atoms) in
  let picks_index, without_picks =
    let binders = lazy (premise_binders [] item_cn) in
    let plain rhs = known_rhs (subst_typ sb rhs) in
    let holes = vars_of_list (List.filter_map var_of_typ hole_goals) in
    let atoms = lazy (
      (* The facts of a package that the item infers belong to the answer. They
         prove nothing here, and are no premise either. *)
      let opened rhs disjs =
        Option.bind (entered_package rhs disjs) (fun (bs, entered) ->
            if List.exists (function PredVarB _ -> true | _ -> false) entered then None
            else Some {op_lets = VarSet.empty; op_equations = [];
                       op_facts = entered; op_witnesses = bs}) in
      List.map (fun (pos, a) -> (), pos, a)
        (positioned_atoms ~plain ~opened ~lets:(ref VarSet.empty) [] item_cn)) in
    let in_scope h k =
      let locals = List.filter_map (function
          | _, ([], _, ty) -> Some ty
          | _ -> None) h.hole_gamma in
      let in_scope = fvs_typs locals in
      let around = List.filter_map (fun o -> match Lazy.force o with
          | Local_precond (PredVarU (i, _, _), _) -> Some i
          | _ -> None) h.hole_scope in
      (* The body of a local definition can prove an index at its calls. Its
         solution would not do, since that belongs to the answer. *)
      let given = List.concat_map observed_with_links h.hole_scope in
      let called atoms = List.map (fun ((), pos, a) -> pos, a)
          (follow_calls ~known:around ~bound:generalized_by
             ~renamed:(fun _ _ -> ())
             ~local:(fun v -> not (VarSet.mem v in_scope)) atoms) in
      k ~binders:(Lazy.force binders) ~called ~given ~locals in
    (fun h -> in_scope h @@ fun ~binders ~called ~given ~locals ->
      let picks ?branches atoms sb given =
        let picks = picks_index ~binders ~packages:(solved_packages <> [])
            ~rigid:(rigid_around h) ?branches (called atoms) sb ~given ~locals in
        fun ~contents ty -> picks ~contents ty in
      let one_type = lazy (picks (Lazy.force atoms) sb given) in
      let apart = lazy (Option.map (fun packed ->
          let results = ref [] and own_sb = ref sb in
          let copied ~of_arm v w =
            own_sb := VarMap.add w (subst_typ sb (TVar v), dummy_loc) !own_sb;
            if of_arm then results := TVar w :: !results in
          let separate = separate_arms packed ~copied in
          let atoms = List.map (fun ((), pos, a) -> (), pos, separate a) (Lazy.force atoms)
          and given = List.map separate given in
          picks atoms !own_sb given ~branches:!results) packed_matches) in
      fun ~contents ty ->
        Lazy.force one_type ~contents ty
        || match Lazy.force apart with
        | None -> false
        | Some picks -> picks ~contents ty),
    fun h -> in_scope h @@ fun ~binders ~called ~given ~locals ->
      (* The report shows the answer after [top_elim], which can replace an index
         by a number that only the definition's inferred type gives it. *)
      let raw v = Option.value (VarMap.find_opt v inv_nice) ~default:v in
      let raw_typ t = hvsubst_typ inv_nice t in
      let elim = VarMap.fold (fun v (t, loc) elim ->
          VarMap.add (raw v) (raw_typ t, loc) elim) top_elim VarMap.empty in
      let sb = VarMap.union (fun _ t _ -> Some t)
          (VarMap.map (fun (t, loc) -> subst_typ elim t, loc) sb) elim in
      (* The types of the definition and of the local ones in scope can have such an
         index too. One that has none says what its calls give. *)
      let defined = List.filter_map (fun i ->
          Option.map (fun t -> i, t) (definition_type i))
          (List.sort_uniq compare (Option.to_list own_chi
                                   @ List.filter_map (fun (_, (_, phi, _)) -> local_chi phi)
                                     h.hole_gamma)) in
      (* The answer can have the type of a definition in its solution alone. *)
      let alone = List.fold_left (fun alone -> function
          | i, TVar v when not (VarMap.mem v sb) ->
            Option.fold (List.assoc_opt i chi_sb) ~none:alone ~some:(fun (_, phi) ->
                match List.find_map (function
                    | Eqty (TVar d, t, _) when d = delta -> Some t | _ -> None) phi with
                | Some t -> VarMap.add v (subst_typ sb t, dummy_loc) alone
                | None -> alone)
          | _ -> alone) VarMap.empty defined in
      let sb = VarMap.union (fun _ t _ -> Some t) sb alone in
      let without_picks calls =
        Option.map (fun (open_sb, open_typ) ->
            VarMap.filter (fun v _ -> not (VarMap.mem v alone)) open_sb, open_typ) @@
        without_picks ~binders ~matches:(arm_facts ~plain ~holes item_cn)
          (calls @ called (Lazy.force atoms)) sb ~given ~locals:(List.map snd defined @ locals) in
      match without_picks [] with
      | None -> None
      | Some (_, open_typ) as opened ->
        let settled = List.filter (fun (_, t) -> open_typ t = None) defined in
        let calls = List.concat_map (function
            | Asserted _ as pos, PredVarU (i, t, _) when List.mem_assoc i settled ->
              List.map (fun a -> pos, a) (type_equations (Option.value ~default:[]
                  (solution_at ~generalized:(ref VarSet.empty) i t)))
            | _ -> []) (Lazy.force item_atoms) in
        if calls = [] then opened else without_picks calls in
  (* What inference puts in one package, in one piece or arm by arm, gets one
     type that the program does not ask for (#1254, #1318). *)
  let infers_package = packs_match || solved_packages <> [] in
  (* Whether the item opens a package that has no value for some arguments. What
     follows then holds only for the other ones, but the answer has it in the
     types of the variables in scope (#1337). The answer can already have used
     it, so it is no proof here that there is a value. *)
  let may_open_nothing = lazy (
    let rec opens = function
      | A _ | ArmCheck _ | RigidInhab _ -> false
      | And cns -> List.exists opens cns
      | All (_, cn) | Ex (_, cn) | Impl (_, cn) -> opens cn
      | Or (_, disjs, sub) as cn ->
        opens sub || List.exists (fun (_, c_cn, _, _) -> opens c_cn) disjs
        || match let_opening cn with
        | None -> false
        | Some (rhs, _, others, _) ->
          not (infers_contents rhs others)
          && match entered_package rhs others with
          | None -> false
          | Some (vs, entered) ->
            let facts = List.filter (function Terms.A _ -> true | _ -> false) entered in
            Contract.project ~inner:(VarSet.diff vs (package_parameters entered)) facts
            <> Some [] in
    opens item_cn) in
  let packages_decide = lazy (infers_package || Lazy.force may_open_nothing) in
  (* Whether a package decides the type that a split takes apart, and with it the
     arms that seem dead. *)
  let picks_scrutinee h picks = match h.hole_cases with
    | Some (scrutinee, _) ->
      Lazy.force packages_decide && picks ~contents:true scrutinee
    | None -> false in
  (* Whether a package decides the type of a variable in scope. The
     report then excludes the fillings that use the variable at another type,
     whatever the goal is. What a package contains is always the answer's, and
     no filling can compute with it. *)
  let picks_local h picks =
    Lazy.force packages_decide && List.exists (function
        | x, ([], _, ty as sch) ->
          List.assoc x h.hole_gamma == sch && picks ~contents:false ty
        | _ -> false) h.hole_gamma in
  (* The patterns of the item can contradict each other's types. What an arm
     asks of the hole's type then shows in no solution. *)
  let types_disagree = lazy (types_disagree (Lazy.force item_atoms)) in
  (* Whether the item calls a definition for whose bounds neither the graph nor
     [item_requires] answers (#1153). These are a package whose solution was not
     read, and the call of a definition in its own body. *)
  let unread_obligation = lazy (List.exists (function
      | Asserted under, PredVarU (i, _, _) ->
        not (List.mem_assoc i chi_sb || not packs_match && solved_package i <> None)
        || hides_bound chi_sb i && List.exists (function
            | PredVarU (j, _, _) -> i = j | _ -> false) under
      | _ -> false) (Lazy.force item_atoms)) in
  (* The report of a hole of any type, unless a package decides the type of a
     variable in scope. *)
  let any_type_report h r =
    if picks_local h (picks_index h) then refused h.hole_loc obs_picked_msg else r in
  (* Whether a report that only the constraint confirms stays in doubt (#1153). *)
  let in_doubt r =
    let open_type = Option.fold r.Holes.goal ~none:false ~some:(fun t ->
        VarSet.exists (fun v -> var_sort v = Type_sort) (fvs_typ t)) in
    Lazy.force unread_obligation || open_type || Lazy.force types_disagree in
  let picked h =
    let picks = picks_index h in
    picks ~contents:true h.hole_goal || picks_scrutinee h picks || picks_local h picks in
  (* A filling of an arm can make inference find another index for the split's
     scrutinee, one at which the arm is dead. The arm then takes any value. *)
  let splits_found_index h = match h.hole_cases with
    | None -> false
    | Some (scrutinee, _) ->
      match subst_typ sb scrutinee with
      | TCons (_, ts) as t when List.exists (fun t -> typ_sort t <> Type_sort) ts ->
        let vs = VarSet.filter (fun v -> var_sort v <> Type_sort) (fvs_typ t) in
        VarSet.is_empty vs || not (VarSet.subset vs (rigid_around h))
      | _ -> false in
  (* Where the item's equations cannot tell, the first report has settled that the
     hole can have any type. The next answer only leaves indices open. *)
  let admits_scope h = match admits_scope h, first with
    | None, Some {Holes.any_type = true; _} -> Some true
    | admitted, _ -> admitted in
  let report_goal h =
    let unread = match !(h.hole_obs_unavailable) with
      | None when !(h.hole_recursive_use) -> Some obs_recursive_use_msg
      | unavailable -> unavailable in
    match unread with
    | _ when detached_uses && h.hole_guard = None ->
      refused h.hole_loc obs_detached_guard_msg
    | None ->
      let r = report_observed h in
      let scope = if r.any_type then admits_scope h else None in
      if scope = Some false && h.hole_guard = None
      then refused h.hole_loc obs_later_use_msg
      else if r.status <> Holes.Goal || h.hole_guard <> None then r
      else if scope = Some true then any_type_report h r
      else if !(h.hole_unproved) && in_doubt r
      then refused h.hole_loc obs_ambiguous_msg
      else if picked h then refused h.hole_loc obs_picked_msg else r
    | Some msg ->
      let refusal = refused h.hole_loc msg in
      if h.hole_guard <> None then refusal
      else match try_report h.hole_loc (fun () ->
          let by_constraint = by_constraint h in
          (* Then nothing but the constraint confirms the report. *)
          if by_constraint then h.hole_unproved := true;
          let r = report_observed h in
          if r.any_type then
            if admits_scope h = Some true then r else refusal
          else if by_constraint && r.status = Holes.Goal
               && not (splits_found_index h || in_doubt r || picked h)
               && accounts_for h r
          then r else refusal) with
        | {Holes.status = Holes.Goal; any_type = true; _} as r -> any_type_report h r
        | {Holes.status = Holes.Goal; _} as r -> r
        | _ -> refusal in
  (* The report states what the item asks of its inputs, or says that it does not
     (#1419). [accounts_for] has checked one that rests on the constraint alone. *)
  let report h =
    let r = report_goal h in
    if r.status <> Holes.Goal || not states_callers
       || by_constraint h && not r.any_type then r
    else match left_out ~strict:false h r with
      | [], true -> r
      | _ | exception (Contradiction _ | NoAnswer _) ->
        Holes.mark_incomplete obs_left_out_msg r in
  (* The solution of a definition where [open_typ] has a variable for an index that
     inference picked, and whether a call then asks less than it did. The bounds
     of the solution can rest on the index, so none of them stays. An index of a
     variable around the definition is the same at each call. *)
  let open_solution h open_typ (i, _ as solution) =
    let calls = List.exists (function
        | Asserted under, PredVarU (j, _, _) ->
          i = j && (own_chi <> Some i || List.exists (function
              | PredVarU (j, _, _) -> i = j | _ -> false) under)
        | _ -> false) (Lazy.force item_atoms) in
    let rec around = function
      | [] -> []
      | (_, (_, phi, _)) :: outer when local_chi phi = Some i -> outer
      | _ :: outer -> around outer in
    let outer = fvs_typs (List.filter_map (function
        | _, ([], _, ty) -> Some (Option.value (open_typ ty) ~default:(subst_typ sb ty))
        | _ -> None) (around h.hole_gamma)) in
    match Option.bind (definition_type i) open_typ with
    | Some t ->
      let own = VarSet.elements (VarSet.diff (fvs_typ t) outer) in
      (i, (own, [Eqty (TVar delta, t, dummy_loc)])), calls
    | None -> solution, false in
  (* The report by an answer without the indices that inference picked (#1490),
     where [first] is the one with them. That one decides whether the hole has a
     report. Where what the program asks cannot be stated by this answer, as in a
     recursive definition whose type changes, only the goal and the types stay,
     with the note. *)
  let report_again h first =
    if first.Holes.status <> Holes.Goal then first else
      let r = try_report h.hole_loc (fun () -> report h) in
      if r.Holes.status = Holes.Goal && r.any_type = first.any_type then r else
        let given = resolve (List.concat_map observed_with_links h.hole_scope) in
        Holes.mark_incomplete obs_left_out_msg
          (report_with_entry ~plain:(h.hole_cases = None) ~unguarded:(ref None) h given [] []
             (unify ~use_quants:false empty_q given, plain_entry)) in
  (* A refusal concerns what the hole must be. The arms of a split depend only
     on the type of its scrutinee and on the facts in scope, so they are listed
     all the same, and each has the refusal in place of a goal (#1206). So does
     the split, which keeps its facts and the variables in scope. An arm
     that contradicts the facts is dead only while they hold, and a filling can
     change what inference chose with the hole open. So an inferred
     precondition does not count here, and where the facts have an index whose
     value was a choice, every arm stays open. *)
  let with_arms h r = match r.Holes.status, h.hole_cases with
    | Holes.Unavailable _, Some (scrutinee, _) ->
      let facts = List.concat_map observed_with_links h.hole_scope in
      let chosen = lazy (picks_scrutinee h (picks_index h)
                         || chooses_index (Lazy.force item_atoms) sb scrutinee facts) in
      let without_goal report =
        {report with Holes.status = r.status; goal = None; any_type = false;
                     requires = []; conditional = []} in
      let refused_arm = function
        | pat, Holes.Open arm -> pat, Holes.Open (without_goal arm)
        | _, Holes.Impossible as arm when not (Lazy.force chosen) -> arm
        | pat, Holes.Impossible -> pat, Holes.Open r in
      let listed = try_report h.hole_loc (fun () ->
          let given = resolve facts in
          (* [facts] has the written precondition of a local definition. *)
          let h = {h with
                   hole_in_body = h.hole_in_body && rigid_top;
                   hole_scope = List.filter (fun o -> match Lazy.force o with
                       | Local_precond (PredVarU _, _) -> false
                       | _ -> true) h.hole_scope} in
          report_with_entry ~plain:false ~unguarded:(ref None) h given [] []
            (unify ~use_quants:false empty_q given, plain_entry)) in
      {(without_goal listed) with split = Option.map (fun s ->
           {s with Holes.arms = List.map refused_arm s.Holes.arms}) listed.split}
    | _ -> r in
  (* An index of a variable in scope that inference picked is no fact about the
     program (#1490). The report then reads the constraint again with an index
     that has any value, and states or notes what the program asks of it. A package
     that decides an index has refused the report already ([picks_local]). *)
  let without_picked_indices h r =
    let goal = r.Holes.status = Holes.Goal in
    if first <> None || h.hole_guard <> None || not (goal || h.hole_cases <> None)
       || Lazy.force packages_decide then None
    else Option.bind (without_picks h) (fun (open_sb, open_typ) ->
        let chi_sb, opened = List.split (List.map (open_solution h open_typ) chi_sb) in
        match read_again ~first:r open_sb chi_sb unread with
        | [r'] when r'.Holes.status = r.status && r'.any_type = r.any_type ->
          Some (if goal && List.mem true opened
                then Holes.mark_incomplete obs_left_out_msg r' else r')
        | _ -> None) in
  let seen = Hashtbl.create 8 in
  let elsewhere h = match first with
    | Some first -> first.Holes.loc <> h.hole_loc
    | None -> false in
  List.filter_map (fun h ->
      if Hashtbl.mem seen h.hole_loc || elsewhere h then None else (
        Hashtbl.add seen h.hole_loc ();
        let r = try_report h.hole_loc (fun () -> match first with
            | Some first -> report_again h first
            | None -> report h) in
        match without_picked_indices h r with
        | Some _ as again -> again
        | None -> Some (with_arms h r)
        | exception exn when refuses exn -> Some (with_arms h r)))
    (List.rev observations)

(* Whether the package that an alternative of a [let] opens can have no value.
   For what inference has to find inside a package, nothing says that it has one. *)
let can_be_empty (vs, _, entered, _) =
  List.exists (function PredVarB _ -> true | _ -> false) entered
  || Contract.project ~inner:(VarSet.diff vs (package_parameters entered))
    (List.filter (function Terms.A _ -> true | _ -> false) entered) <> Some []

(* Whether the contents of the package that an alternative of a [let] with the
   binder [b0] opens can be a package too. *)
let can_nest b0 (_, _, entered, _) = List.exists (function
    | PredVarB _ -> true
    | Eqty (t1, t2, _) when t1 = TVar b0 || t2 = TVar b0 ->
      (match if t1 = TVar b0 then t2 else t1 with
       | TVar _ | TCons (Extype _, _) -> true
       | _ -> false)
    | _ -> false) entered

(* The binders of the [let]s in [cn] that a hole of a type in [goals] can turn
   into the opening of a package without a value (#1421). What follows such a
   [let] is then asked of fewer inputs. An example is [root u] for the hole in
     fun u -> (fun x -> let b = ? in positive u) 0
   where [root u] has a value only for [0 <= n]. The [let]s of [around] hold the
   reported hole, which is evaluated only where they have a value.
   The type of the right-hand side decides. It has to be open, and [goals] have
   to reach it. These are the types of the other holes and the open types in
   their scopes, since the filling [Two (g, root)] fixes the type of [g]. A [let]
   that opens a known package is not one of these: in [let b = root ? in], what
   follows has the condition for a value as its premise. The argument of a
   function is never a package ([NotEx]), nor is the binder of a [let], unless a
   package can hold another. Without a solution of the equations, every [let]
   counts.
   Only the packages that the program declares are considered. A filling can
   declare another one, with a signature that a loop satisfies. *)
let removing_lets ~goals ~around cn =
  let found = ref VarSet.empty and definitions = ref [] and calls = ref []
  and ordinary = ref [] in
  let count (b0, _, _, _) =
    if not (VarSet.mem b0 around) then found := VarSet.add b0 !found in
  let equations = List.filter_map (function
      | Eqty (t1, t2, loc) -> Some (erased (t1, t2, loc)) | _ -> None) in
  (* An arm of a [match] can give a variable a type that it has only there, by a
     constraint of its constructor. So each such arm is read with what holds
     around it. The other arms say no less of the structure of types than code on
     every path. With [all], so do these, without the constraint. *)
  let rec collect ~all (facts, lets, arms as acc) = function
    | A atoms ->
      List.iter (function
          | NotEx (t, _) -> ordinary := t :: !ordinary
          | PredVarU (i, t, _) -> calls := (i, t) :: !calls
          | _ -> ()) atoms;
      equations atoms @ facts, lets, arms
    | And cns -> List.fold_left (collect ~all) acc cns
    | Ex (_, cn) | All (_, cn) -> collect ~all acc cn
    | Impl (prem, cn) ->
      let special, plain = List.partition (function
          | Eqty (t, _, loc) -> typ_sort t = Type_sort && loc.stated_by <> None
          | _ -> false) prem in
      List.iter (function
          | PredVarU (i, t, _) -> definitions := (i, t) :: !definitions
          | _ -> ()) prem;
      if special <> [] && not all then facts, lets, (prem, cn) :: arms
      else collect ~all (equations plain @ facts, lets, arms) cn
    | Or (b0, _, _) as cn ->
      (match ordinary_let cn, let_opening cn with
       | Some (_, _, link, cn), _ -> collect ~all acc (cn_and (A link) cn)
       | None, Some (rhs, link, others, cn) ->
         collect ~all (facts, (b0, rhs, link, others) :: lets, arms) cn
       | None, None -> acc)
    | ArmCheck _ | RigidInhab _ -> acc in
  (* What [goals] reach, through the calls of the definitions whose type they
     are in and through the binders of [lets]. *)
  let reached typ lets =
    let steps = List.map (fun (i, t) -> List.filter_map (fun (j, t') ->
        if i = j then Some (typ t') else None) !definitions, [typ t]) !calls
      @ List.map (fun (b0, rhs, _, _) -> [typ rhs], [typ (TVar b0)]) lets in
    let rec close vs =
      let vs' = List.fold_left (fun vs (from, into) ->
          if VarSet.disjoint vs (fvs_typs from) then vs
          else VarSet.union vs (fvs_typs into)) vs steps in
      if VarSet.equal vs vs' then vs else close vs' in
    close (fvs_typs (List.map typ goals)) in
  let rec read ~all (facts, lets, arms) =
    match unify ~use_quants:false empty_q facts with
    | exception (Contradiction _ | NoAnswer _) -> if not all then List.iter count lets
    | {cnj_typ; _} ->
      let typ = subst_typ cnj_typ in
      let is_open = function TVar _ -> true | _ -> false in
      let unsettled, settled = List.partition (fun (_, rhs, _, _) -> is_open (typ rhs)) lets in
      if settled <> [] then
        read ~all (List.fold_left (fun facts (_, rhs, link, others) ->
            equations (Option.fold (package_alternative (typ rhs) others) ~none:[link]
                         ~some:(fun (_, _, entered, _) -> entered)) @ facts)
            facts settled, unsettled, arms)
      else begin
        (* A binder can have the contents of a package, so here nothing ties its
           type to that of the right-hand side. *)
        let reached = lazy (reached typ unsettled)
        and never = lazy (fvs_typs (List.filter is_open
            (List.map typ (List.filter_map (fun (b0, _, _, others) ->
                 if List.exists (can_nest b0) others then None else Some (TVar b0))
                 unsettled @ !ordinary)))) in
        List.iter (fun (_, rhs, _, others as l) ->
            let vs = fvs_typ (typ rhs) in
            if List.exists can_be_empty others && VarSet.disjoint vs (Lazy.force never)
               && not (VarSet.disjoint vs (Lazy.force reached))
            then count l) unsettled;
        List.iter (fun (premise, cn) ->
            read ~all (collect ~all (equations premise @ facts, unsettled, []) cn)) arms
      end in
  let _, _, arms as whole = collect ~all:false ([], [], []) cn in
  read ~all:false whole;
  (* Two arms can together lead from a hole to a [let]. *)
  if arms <> [] then read ~all:true (collect ~all:true ([], [], []) cn);
  !found

(* [cn] without what the bodies of the [let]s that bind [lets] ask. [dropped]
   receives their bounds. Of each body, only the equations on every path stay,
   with nothing of the indices in them. They give the types their structure, so
   that a type which only the body fixes does not seem to be inference's choice. *)
let rec without_let_bodies ~dropped lets cn =
  let recur = without_let_bodies ~dropped lets in
  match cn with
  | Or (b0, disjs, cn) when VarSet.mem b0 lets ->
    let atoms = positioned_atoms ~lets:(ref VarSet.empty) [] cn in
    dropped := List.filter_map (function
        | Asserted _, (Terms.A _ | CFalse _ as a) -> Some a
        | _ -> None) atoms @ !dropped;
    Or (b0, disjs, A (List.filter_map (function
        | Asserted under, Eqty (t1, t2, loc)
          when typ_sort t1 = Type_sort && List.for_all (function
              | PredVarU _ -> true | a -> comparisons_only [a]) under ->
          Some (erased (t1, t2, loc))
        | _ -> None) atoms))
  | Or (b0, disjs, cn) ->
    Or (b0, List.map (fun (vs, c_cn, entered, tr) -> vs, recur c_cn, entered, tr) disjs, recur cn)
  | And cns -> And (List.map recur cns)
  | Impl (prem, cn) -> Impl (prem, recur cn)
  | All (vs, cn) -> All (vs, recur cn)
  | Ex (vs, cn) -> Ex (vs, recur cn)
  | A _ | ArmCheck _ | RigidInhab _ -> cn

(* The reports of an item's holes, where [reports] gives those for a constraint
   and the holes in it. A report of one hole among several states what the item
   asks whatever fills the others (#1421). So it reads the constraint without
   what a filling of another hole can remove, as if the hole were the only one.
   Whether the hole has a report at all is decided with everything that the item
   asks, and so is the report of a guard hole. *)
let reports_beside_holes ~reports ~item_cn observations =
  let same h h' = h.hole_loc = h'.hole_loc in
  let reports = reports ~hole_goals:(List.map (fun h -> h.hole_goal) observations) in
  let holes = List.fold_left (fun holes h ->
      if List.exists (same h) holes then holes else h :: holes) [] observations in
  match holes with
  | [] | [_] -> reports ~item_cn observations
  | _ ->
    let copy = copy_observation in
    let alone = List.map copy observations in
    let arms r = match r.Holes.split with
      | None -> []
      | Some {Holes.arms; _} -> List.filter_map (function
          | _, Holes.Open arm -> Some arm | _, Holes.Impossible -> None) arms in
    (* What a report shows, apart from its notes and from the names of variables. *)
    let shown r =
      let rec all r = r :: List.concat_map all (arms r) in
      let parts = List.map (fun r ->
          let types = List.filter_map (fun b ->
              let vs, phi, ty = b.Holes.scheme in
              if b.local then Some (b.name, vs, phi, ty) else None) r.Holes.bindings in
          r.Holes.goal, types, r.given, r.requires,
          List.map (fun {Holes.premise; conclusion} -> premise, conclusion) r.conditional) (all r) in
      let rec vars = function
        | TVar v -> [v]
        | TCons (_, args) -> List.concat_map vars args
        | Fun (a, b) -> vars a @ vars b
        | Alien _ as t -> VarSet.elements (fvs_typ t) in
      let named = List.concat_map (fun (goal, types, given, requires, conditional) ->
          List.concat_map vars (Option.to_list goal @ List.map (fun (_, _, _, ty) -> ty) types)
          @ VarSet.elements (fvs_formula (given @ requires
                                          @ List.concat_map (fun (p, c) -> p @ c) conditional)))
          parts in
      let names, _ = List.fold_left (fun (names, i) v ->
          if VarMap.mem v names then names, i
          else VarMap.add v (VId (var_sort v, -i)) names, i + 1) (VarMap.empty, 1) named in
      let plain phi = List.map (fun a -> norm_num_atom (replace_loc_atom dummy_loc a))
          (hvsubst_formula names phi) in
      List.map (fun (goal, types, given, requires, conditional) ->
          Option.map (hvsubst_typ names) goal,
          List.map (fun (x, _, phi, ty) -> x, plain phi, hvsubst_typ names ty) types,
          plain given, plain requires,
          List.map (fun (p, c) -> plain p, plain c) conditional) parts in
    (* The goals without their indices. A variable is numbered where it first occurs. *)
    let structure t =
      let numbers = Hashtbl.create 4 in
      let rec structure = function
        | TVar v ->
          if not (Hashtbl.mem numbers v) then Hashtbl.add numbers v (Hashtbl.length numbers);
          TVar (VId (Type_sort, Hashtbl.find numbers v))
        | TCons (c, args) ->
          TCons (c, List.map structure (List.filter (fun t -> typ_sort t = Type_sort) args))
        | Fun (a, b) -> let a = structure a in Fun (a, structure b)
        | Alien _ as t -> t in
      structure t in
    let rec structures r =
      Option.map structure r.Holes.goal :: List.concat_map structures (arms r) in
    let rec map_lines f r =
      let r = f r in
      {r with Holes.split = Option.map (fun s -> {s with Holes.arms = List.map (function
           | pat, Holes.Open arm -> pat, Holes.Open (map_lines f arm)
           | arm -> arm) s.Holes.arms}) r.Holes.split} in
    (* The item's constraint leaves out the branches of a guard hole, which say
       what type the choice has. *)
    let branches = List.concat_map (fun h -> match h.hole_guard with
        | None -> []
        | Some gh -> gh.gh_then_cn :: Option.to_list
                       (Option.map (fun (cn, _, _) -> cn) gh.gh_else)) holes in
    (* Whether what [cn] asks on every path proves an atom of [r]. The types of the
       variables in scope tie the names in [r] to the indices of [cn]. *)
    let asks cn h r =
      let known = lazy (
        let scope = List.filter_map (fun (x, sch) ->
            match sch, List.find_opt (fun b -> b.Holes.name = x) r.Holes.bindings with
            | ([], _, ty), Some {Holes.scheme = [], _, shown; _}
              when List.assoc x h.hole_gamma == sch -> Some (ty, shown)
            | _ -> None) h.hole_gamma in
        let scope = Option.fold r.goal ~none:scope ~some:(fun t -> (h.hole_goal, t) :: scope) in
        let _, renaming = freshening (VarSet.elements (fvs_typs (List.map snd scope))) in
        let scope = List.map (fun (own, shown) ->
            Eqty (own, hvsubst_typ renaming shown, dummy_loc)) scope in
        let read plain =
          let asked = List.filter_map (function
              | Asserted under, (Eqty _ | Terms.A _ as a) when List.for_all (function
                  | PredVarU _ -> true | _ -> false) under -> Some a
              | _ -> None)
              (positioned_atoms ~plain:(fun _ -> plain) ~lets:(ref VarSet.empty) [] cn) in
          match unify ~use_quants:false empty_q (scope @ asked) with
          | exception (Contradiction _ | NoAnswer _) -> None
          | sep -> Some (sep_formula sep) in
        (* A [let] that opens a package does not give its binder the type of its
           right-hand side. *)
        renaming, match read true with None -> read false | known -> known) in
      fun a ->
        let renaming, known = Lazy.force known in
        Option.fold known ~none:false ~some:(fun known ->
            Contract.unimplied_checked known (hvsubst_formula renaming [a])
            = Contract.Unimplied []) in
    let beside r h =
      let goals = List.concat_map (fun h' ->
          if same h h' then [] else h'.hole_goal :: List.filter_map (fun v ->
              if var_sort v = Type_sort then Some (TVar v) else None)
              (VarSet.elements (List.fold_left (fun vs (_, sch) ->
                   VarSet.union vs (scheme_fvs sch)) VarSet.empty h'.hole_gamma))) observations
      and around = List.fold_left (fun vs o -> match Lazy.force o with
          | Entered_let (_, _, Eqty (TVar b0, _, _), _) -> VarSet.add b0 vs
          | _ -> vs) VarSet.empty h.hole_scope in
      let lets = removing_lets ~goals ~around (And (item_cn :: branches)) in
      let report item_cn h = match reports ~item_cn [h] with
        | [{Holes.status = Holes.Goal; _} as r] -> Some r
        | _ -> None in
      if VarSet.is_empty lets then Option.value ~default:r (report item_cn h)
      else begin
        let dropped = ref [] in
        let rest = without_let_bodies ~dropped lets item_cn in
        let stays a = not (List.mem a !dropped) in
        let h' = copy h in
        h'.hole_requires := List.filter stays !(h.hole_requires);
        h'.hole_arm_requires := List.map (fun arm ->
            {arm with ar_atoms = List.filter stays arm.ar_atoms}) !(h.hole_arm_requires);
        h'.hole_let_bodies := List.map
            (without_let_bodies ~dropped:(ref []) lets) !(h.hole_let_bodies);
        let whole = report item_cn (copy h) in
        let keep p r =
          let asked = asks rest h r in
          map_lines (fun r ->
              {r with Holes.requires = List.filter (p asked) r.Holes.requires}) r in
        match report rest h' with
        (* No filling of another hole changes the structure of the goal. A removed
           body can have the only uses of a [let rec] name, which are not equations.
           The goal would then seem to be any type. *)
        | Some r' when structures r' = structures r ->
          (* An equation can come from the solution, which has one index for two
             equal ones, also where only a removed body makes them equal. *)
          let r' = keep (fun asked -> function
              | Terms.A (Num_atom (NumDefs.Eq _)) as a -> asked a
              | _ -> true) r' in
          (match whole with
           | Some whole when shown r' = shown whole -> whole
           | _ ->
             (* A removed body can have the arm that a filling makes unreachable. *)
             let warned = List.exists (fun r -> Option.fold r.Holes.incomplete ~none:false
                 ~some:(fun s -> s <> obs_left_out_msg)) (r :: r' :: Option.to_list whole) in
             let r' = map_lines (fun r -> {r with incomplete = None}) r' in
             Holes.mark_incomplete obs_left_out_msg
               (if warned then Holes.mark_incomplete obs_incomplete_msg r' else r'))
        | _ -> Holes.mark_incomplete obs_left_out_msg
                 (keep Fun.id (map_lines (fun r -> {r with conditional = []}) r))
      end in
    List.map (fun r ->
        match List.find_opt (fun h -> h.hole_loc = r.Holes.loc) (List.rev alone) with
        | Some ({hole_guard = None; _} as h) when r.status = Holes.Goal -> beside r h
        | _ -> r) (reports ~item_cn observations)

(* The path to [v] in [solved], restricted to steps that [Terms.var_at_path]
   can take through the opened pattern's type [opened]. *)
let rec path_to v opened solved =
  match opened, solved with
  | TCons (c1, o_args), TCons (c2, s_args)
    when c1 = c2 && List.compare_lengths o_args s_args = 0 ->
    let rec find i = function
      | [], [] -> None
      | o :: os, s :: ss ->
        (match path_to v o s with
         | Some path -> Some (i :: path)
         | None -> find (i + 1) (os, ss))
      | _ -> None in
    find 0 (o_args, s_args)
  | Fun (oa, or_), Fun (sa, sr) ->
    (match path_to v oa sa with
     | Some path -> Some (0 :: path)
     | None -> Option.map (fun path -> 1 :: path) (path_to v or_ sr))
  | _ ->
    if var_of_typ solved = Some v && Option.is_some (var_of_typ opened)
    then Some [] else None

(* An opened value's type can be the package's predicate variable. Its solution
   gives the type then, over the copies of the solution's variables made for
   this opening. *)
let opened_type q i value =
  match value, Hashtbl.find_opt sigma (Extype i) with
  | TVar b, Some (_, _, [ty], _, _) ->
    let renaming = q.b_renaming b in
    if VarMap.is_empty renaming then value else hvsubst_typ renaming ty
  | _ -> value

(* The type variables of each package that [elim] opens, as [pattern_copies]
   has those of constructor patterns. [declared] gives a package's fields. *)
let opened_copies ~declared package_openings q elim =
  let rec copies acc decl ty =
    match decl, ty with
    | TVar v, TVar w -> (v, w) :: acc
    | TCons (_, decls), TCons (_, tys) when List.length decls = List.length tys ->
      List.fold_left2 copies acc decls tys
    | Fun (a, b), Fun (c, d) -> copies (copies acc a c) b d
    | _ -> acc in
  List.filter_map (function
      | p, Some i ->
        (match List.assq_opt p package_openings, declared (Extype i) with
         | Some (j, _, value), Some (_, _, [field], _, _) when i = j ->
           Some (p, Extype i, copies [] field (opened_type q i value))
         | _ -> None)
      | _, None -> None) elim

(* The parameters of each package the definition opens, as the search
   solved them: over the enclosing definitions' indices and the indices of
   the packages opened before. A site with any other variable exports nothing. *)
let package_witnesses package_openings q res_sb scopes elim =
  preserving_fresh_ids @@ fun () ->
  let selected = List.filter_map (function
      | p, Some i ->
        (match List.assq_opt p scopes, List.assq_opt p package_openings with
         | Some ws, Some (j, package, value) when i = j ->
           let opened = opened_type q i value in
           Some (p, i, subst_typ res_sb package, opened, subst_typ res_sb opened, ws)
         | _ -> None)
      | _ -> None) elim in
  List.filter_map (fun (p, i, package_sb, _, _, ws) ->
      let solve t = subst_typ ws.elim_sb (hvsubst_typ ws.nice_sb t) in
      match solve package_sb with
      | TCons (Extype k, ts) when k = i ->
        (try
           let refs = ref [] and ph = ref VarMap.empty in
           let placeholder v =
             if not (VarMap.mem v !ph) then (
               let w = freshen_var v in
               ph := VarMap.add v w !ph;
               let r =
                 if VarSet.mem v ws.bound_names then WScope v
                 else match List.find_map (fun (q, _, _, opened, value_sb, _) ->
                     match q with
                     | PVar (x, _) when List.memq q ws.enclosing ->
                       Option.map (fun path -> WOpened (q, x, path))
                         (path_to v opened (solve value_sb))
                     | _ -> None) selected with
                 | Some r -> r
                 | None when VarSet.mem v ws.free_names -> WScope v
                 | None -> raise Not_found in
               refs := (w, r) :: !refs) in
           List.iter (fun t -> VarSet.iter placeholder (fvs_typ t)) ts;
           Some (p, (WParams (List.map (hvsubst_typ !ph) ts), !refs))
         with Not_found -> None)
      | _ -> None) selected
    
let atoms_over vs phi =
  List.filter
    (fun a ->
       let avs = fvs_atom a in
       not (VarSet.disjoint vs avs)
       || (match a with
           | Terms.A (Lattice_atom _) -> VarSet.is_empty avs
           | _ -> false))
    phi

(* What [phi] asks of the indices [vs], directly or through other indices. *)
let reachable_guard vs phi =
  atoms_over (VarSet.union vs (fvs_formula (connected_undirected vs phi))) phi

(* The scheme of [res] under a guard [phi] whose atoms all reach its indices.
   [phi] can bound an index of [res] through one that [res] does not mention,
   as in [k = (1/2) n ∧ n ≤ 7] for [Cell k → Bool] (#1353). State the bound
   without that index where the integers allow it, and keep the index
   otherwise. An index in [keep] always stays. *)
let reached_scheme ?(keep=VarSet.empty) phi res =
  let rvs = fvs_typ res in
  let through, direct = List.partition (function
      | Terms.A (Num_atom _) as a -> not (VarSet.subset (fvs_atom a) rvs)
      | _ -> false) phi in
  let inner = VarSet.diff (fvs_formula through) (VarSet.union keep rvs) in
  let phi =
    if VarSet.is_empty inner then phi else
      match Contract.project ~inner through with
      | None -> phi
      | Some bounds ->
        let bounds = match Contract.unimplied_checked ~round_int:true direct bounds with
          | Contract.Unimplied bounds -> bounds
          | Contract.Unsat_premise | Contract.Limit _ -> bounds in
        round_published_bounds [res] (direct @ bounds) in
  VarSet.union (fvs_formula phi) rvs, phi

(* The scheme of one variable of a pattern with the guard [phi]. *)
let field_scheme phi res = reached_scheme (reachable_guard (fvs_typ res) phi) res

(* The indices that a definition's constraint asks for whatever its arguments
   are. An arm whose premise mentions an index asks for its own only where that
   holds. The written guard and type, [entry], are a premise of the whole body. *)
let unconditional_indices ~entry:(sig_cn, t) cn =
  let mentions_index = function
    | a when List.mem a sig_cn -> false
    | Eqty (_, t', _) when t' = t -> false
    | Eqty (t1, t2, _) -> has_index t1 || has_index t2
    | PredVarU _ -> false
    | _ -> true in
  let rec collect acc = function
    | A _ | ArmCheck _ | RigidInhab _ -> acc
    | And cns -> List.fold_left collect acc cns
    | Ex (vs, cn) -> collect (VarSet.union (VarSet.filter is_index vs) acc) cn
    | All (_, cn) | Or (_, _, cn) -> collect acc cn
    | Impl (prem, cn) -> if List.exists mentions_index prem then acc else collect acc cn in
  collect VarSet.empty cn

(* An answer states what its private integers ask of the published indices after
   eliminating them over the rationals: [n <= 17] for [∃k. 2 k <= n, n <= 2 k + 1,
   3 k <= n + 7], which has no integer [k] at 16 (#1246). The [residual] still
   relates them. The answer leaves rational values for them, and integer ones
   where the atoms have [integral_bounds] or [has_witnesses] finds them. Where
   neither shows it, the scheme quantifies the integers too, with all their atoms.
   Only [unconditional] indices qualify. Atoms of another index can rest on the
   premise of an arm. *)
let restore_private_integers ~unconditional ~written bvs residual (vs, phi as answer) =
  if VarSet.is_empty unconditional then answer else
  preserving_fresh_ids @@ fun () ->
  let published = add_vars bvs (add_vars vs (fvs_formula phi)) in
  let hidden a = VarSet.diff (fvs_atom a) published in
  let is_numeric = function Terms.A (Num_atom _) -> true | _ -> false in
  let rec groups = function
    | [] -> []
    | a :: rest when VarSet.is_empty (hidden a) -> groups rest
    | a :: _ as atoms ->
      let group = connected_by hidden (hidden a) atoms in
      group :: groups (List.filter (fun a -> not (List.memq a group)) atoms) in
  let facts = List.filter is_numeric (phi @ written) in
  let rounded group =
    let vs = fvs_formula group in
    let inner = VarSet.diff vs published in
    VarSet.exists (fun v -> var_sort v = Int_sort) inner
    && VarSet.subset inner unconditional
    && not (VarSet.disjoint vs published)
    && not (Contract.integral_bounds ~inner group)
    && not (Contract.has_witnesses ~facts ~chosen:VarSet.empty ~inner ~later:VarSet.empty
              (List.map (fun a -> [], a) group)) in
  match List.concat (List.filter rounded (groups (List.filter is_numeric residual))) with
  | [] -> answer
  | restored ->
    let bounds, rest = List.partition is_numeric phi in
    let bounds = match Contract.unimplied_checked ~max_rows:4096 ~round_int:false restored bounds with
      | Contract.Unimplied remaining -> remaining
      | Contract.Unsat_premise | Contract.Limit _ -> bounds in
    (* The published indices are named first. *)
    vs @ VarSet.elements (VarSet.diff (fvs_formula restored) published),
    rest @ bounds @ restored

let rec recursive_answer_full ?(written=[]) ?(drop_implied_written=false) ?(rigid_params=VarSet.empty) ?(rigid_preconds=[])
    ?(unconditional=VarSet.empty) bvs loc chi_id (q,residual,predicates) =
  let answer = restore_private_integers ~unconditional ~written bvs residual
      (List.assoc chi_id predicates) in
  let nice_sb,(vs,phi) = nice_ans answer in
  let bound = vars_of_list (vs @ bvs) in
  let sb_res, residual_eqs, residual =
    separate_subst_classified ~bvs:bound ~apply:true q residual in
  if not (VarSet.is_empty rigid_params) then (
    let rigid_atoms = connected_undirected rigid_params residual in
    if rigid_atoms <> [] then (
      let rec collect_preconds vs =
        let more = List.filter_map (fun (lvs, pre) ->
            if VarSet.disjoint lvs vs then None else Some (lvs, pre)) rigid_preconds in
        let next_vs = List.fold_left (fun s (lvs, pre) ->
            VarSet.union s (VarSet.union lvs (fvs_formula pre))) vs more in
        if VarSet.equal next_vs vs then concat_map snd more
        else collect_preconds next_vs in
      let local_pres = collect_preconds (fvs_formula rigid_atoms) in
      let all_written = VarSet.union bound rigid_params in
      ignore (discharge_rigid_residual ~written_vs:all_written
                ~sig_cn:(phi @ local_pres) ~loc q rigid_atoms)));
  let written = subst_formula sb_res written in
  let shape, _ = result_type bound sb_res in
  let shape_fvs = fvs_typ shape in
  let interface = VarSet.union shape_fvs (fvs_formula written) in
  (* An affine equation that could not substitute for an integer index, or a
     held nonlinear equation, still constrains the published interface when
     its variables stay in that interface. Use the normalized classification
     from [separate_subst_classified] so residual equations are not
     re-expanded under [NumDefs.max_poly_monomials]. *)
  let integer_equations = List.filter_map (fun (kind, na) ->
      let atom = Terms.A (Num_atom na) in
      let vs = fvs_atom atom in
      if not (VarSet.subset vs interface) then None
      else match kind with
        | NumLogic.Nonlinear_eq ->
          if not (VarSet.is_empty (VarSet.inter vs shape_fvs)) then Some atom
          else None
        | NumLogic.Held_int_eq v ->
          if VarSet.mem v shape_fvs then Some atom else None
        | NumLogic.Linear_eq -> None) residual_eqs in
  let lposet = LatticeDefs.current_lattice () in
  let ground_lattice = List.filter (function
      | Terms.A (Lattice_atom a) ->
        VarSet.is_empty (LatticeDefs.fvs_atom a) &&
        not (LatticeLogic.implies_atom lposet LatticeLogic.empty_state a)
      | _ -> false) residual in
  let written = written @ formula_diff (integer_equations @ ground_lattice) written in
  (* A local scheme can still refer to a summand or a join operand even
     when the written guard no longer mentions it. Keep those names free
     when naming the answer, including indices that occur only in the
     image of a residual substitution (#594). *)
  let surviving_names =
    add_vars bvs (VarSet.union (fvs_formula residual) (fvs_sb sb_res))
    |> VarSet.filter (function
        | VNam _ as v -> not (VarMap.mem v sb_res)
        | VId _ -> false) in
  let reserved = VarSet.union surviving_names (fvs_formula written) in
  let nice_sb,(vs,phi) =
    if VarSet.is_empty reserved then nice_sb,(vs,phi)
    else nice_ans ~fvs:reserved answer in
  (* The body used these atoms as premises. Solve them with the inferred
     constraints so the published type and its callers enforce both. *)
  let bound = vars_of_list (vs @ bvs) in
  let written = hvsubst_formula nice_sb written in
  let extra = formula_diff written phi in
  let numeric = map_some (function Terms.A (Num_atom a) -> Some a | _ -> None) in
  let ordered = map_some (function Terms.A (Order_atom a) -> Some a | _ -> None) in
  let latticed = map_some (function Terms.A (Lattice_atom a) -> Some a | _ -> None) in
  let extra =
    if not drop_implied_written || extra = [] then extra else
    (* Recursive inference already constrains the predicate by the written
       domain. Keep any bounds the answer did not retain. *)
    match Contract.unimplied_checked ~max_rows:4096 ~round_int:false phi extra with
    | Contract.Unimplied remaining -> remaining
    | Contract.Unsat_premise | Contract.Limit _ -> extra in
  let phi = phi @ extra in
  let more_sb,phi = separate_subst ~bvs:bound ~apply:true q phi in
  let phi =
    if written = [] then phi else (
      (* A satisfiable inferred guard can become empty when restricted
         by the written guard. Check their conjunction, including extrema. *)
      ignore (NumLogic.satisfiable_exn (numeric phi));
      ignore (OrderLogic.satisfiable_exn (OrderDefs.current_order ()) (ordered phi));
      ignore (LatticeLogic.satisfiable_exn lposet (latticed phi));
      let non_ground_lat_state =
        LatticeLogic.satisfiable_exn lposet
          (List.filter (fun a -> not (VarSet.is_empty (LatticeDefs.fvs_atom a))) (latticed phi)) in
      List.filter (function
          | CFalse loc -> raise (Contradiction (Type_sort, "The written precondition is false", None, loc))
          | Terms.A (Num_atom a) -> not (VarSet.is_empty (NumDefs.fvs_atom a))
          | Terms.A (Order_atom a) -> not (VarSet.is_empty (OrderDefs.fvs_atom a))
          | Terms.A (Lattice_atom a) ->
            not (VarSet.is_empty (LatticeDefs.fvs_atom a))
            || not (LatticeLogic.implies_atom lposet non_ground_lat_state a)
          | _ -> true) phi) in
  (* [nice_ans] can reuse a substituted input's name for the result. An
     elimination under that name belongs after renaming and must not
     overwrite the original input's binding in [sb_res] (#594). *)
  let before_renaming =
    VarMap.fold (fun _ name sb -> VarMap.remove name sb) nice_sb more_sb in
  let sb = update_sb ~more_sb:before_renaming sb_res in
  let res, _ = result_type (add_vars vs (fvs_formula phi)) sb in
  let phi = round_published_bounds [res] phi in
  let free = VarSet.elements (VarSet.union (fvs_formula phi) (fvs_typ res)) in
  let escaping,gvs = List.partition (fun v -> not (List.mem v vs) && q.uni_v v) free in
  if escaping <> [] then raise (Report_toplevel
      ("Escaping local variables "^String.concat ", " (List.map var_str escaping),Some loc));
  nice_sb,sb_res,more_sb,sb,(gvs,phi,res)

and recursive_answer ?written ?drop_implied_written ?unconditional bvs loc chi_id solution =
  let nice_sb, sb_res, _, sb, sch =
    recursive_answer_full ?written ?drop_implied_written ?unconditional bvs loc chi_id solution in
  nice_sb, sb_res, sb, sch

(* Prove that every obligation surviving in [residual] after solving a rigid
   definition is entailed by its written precondition [sig_cn] (or, for
   disconnected test atoms, is sort-satisfiable). *)
and discharge_rigid_residual ~written_vs ~sig_cn ~loc q residual =
  let w_sep = check_rigid_inhabited loc sig_cn in
  let sb_res, rem = separate_subst ~bvs:written_vs ~apply:true q residual in
  let check_eqty t1 t2 lc =
    let s1 = Contract.norm_num_typ (subst_typ w_sep.cnj_typ t1)
    and s2 = Contract.norm_num_typ (subst_typ w_sep.cnj_typ t2) in
    if s1 <> s2 then
      raise (NoAnswer (Type_sort, "Residual type equality not implied by written scheme",
                       Some (t1, t2), lc)) in
  let written_atoms = ref [] and ex_num = ref [] and ex_ord = ref [] and ex_lat = ref [] in
  List.iter (function
      | CFalse lc ->
        raise (Contradiction (Type_sort, "Contradiction in rigid definition residual", None, lc))
      | Eqty (t1, t2, lc) ->
        if not (VarSet.is_empty (VarSet.inter written_vs (VarSet.union (fvs_typ t1) (fvs_typ t2)))) then
          check_eqty t1 t2 lc
      | (Terms.A a) as atom ->
        if VarSet.subset (fvs_atom atom) written_vs then
          written_atoms := atom :: !written_atoms
        else (match a with
            | Num_atom na -> ex_num := na :: !ex_num
            | Order_atom oa -> ex_ord := oa :: !ex_ord
            | Lattice_atom la -> ex_lat := la :: !ex_lat)
      | PredVarU _ | PredVarB _ | NotEx _ | RetType _ -> ()) rem;
  (* Per-branch witness obligations (order crowns, lattice complements, and
     integer divisibility) are verified against each branch's originating
     premise in [SearchChecks.check_rigid_branches]. Here we check only the
     public consequences over [written_vs] so branch-local constructor
     witnesses (e.g. a crown or parity witness introduced by a pattern match)
     are not falsely rejected against the flat top-level guard. *)
  let proj_lat =
    if !ex_lat = [] then []
    else
      let elim = VarSet.diff (LatticeDefs.fvs_formula !ex_lat) written_vs in
      if VarSet.is_empty elim then []
      else
        List.map (fun a -> Terms.A (Lattice_atom a))
          (LatticeLogic.project_consequences (LatticeDefs.current_lattice ()) ~vars:elim !ex_lat) in
  let proj_ord =
    if !ex_ord = [] then []
    else
      let elim = VarSet.diff (OrderDefs.fvs_formula !ex_ord) written_vs in
      if VarSet.is_empty elim then []
      else
        List.map (fun a -> Terms.A (Order_atom a))
          (OrderLogic.project_exists (OrderDefs.current_order ()) ~vars:elim !ex_ord) in
  let proj_num =
    if !ex_num = [] then []
    else
      let ex_num_terms = List.map (fun a -> Terms.A (Num_atom a)) !ex_num in
      let connected_terms =
        if VarSet.is_empty written_vs then []
        else connected_undirected written_vs ex_num_terms in
      let connected_num =
        map_some (function Terms.A (Num_atom a) -> Some a | _ -> None) connected_terms in
      let disconnected_num =
        List.filter (fun a -> not (List.memq a connected_num)) !ex_num in
      if disconnected_num <> [] &&
         not (NumLogic.satisfiable_sorted ~max_rows:!GuardBudget.search_max_rows disconnected_num) then
        raise (Contradiction (Num_sort, "Unsatisfiable residual numeric constraint", None, loc));
      if connected_num = [] then []
      else
        let elim = VarSet.diff (NumDefs.fvs_formula connected_num) written_vs in
        if VarSet.is_empty elim then connected_terms
        else
          try
            match NumLogic.project_exists ~max_rows:!GuardBudget.search_max_rows ~round_int:true
                    ~exact:true ~vars:elim connected_num with
            | [] ->
              raise (Contradiction (Num_sort, "Unsatisfiable residual numeric constraint", None, loc))
            | [cnj] -> List.map (fun a -> Terms.A (Num_atom a)) cnj
            | disjs ->
              let prem_num =
                map_some (function Terms.A (Num_atom a) -> Some a | _ -> None) sig_cn in
              let disj_entailed disjs =
                let all_int_neg =
                  List.for_all (List.for_all (function
                      | NumDefs.Leq _ as a -> NumDefs.int_complement a <> None
                      | NumDefs.Eq (a, b, lc) ->
                        NumDefs.int_complement (NumDefs.Leq (a, b, lc)) <> None
                        && NumDefs.int_complement (NumDefs.Leq (b, a, lc)) <> None
                      | _ -> false)) disjs in
                if all_int_neg then
                  let max_rows = !GuardBudget.search_max_rows in
                  let budget = ref max_rows in
                  let negs = function
                    | NumDefs.Leq _ as a -> Option.to_list (NumDefs.int_complement a)
                    | NumDefs.Eq (a, b, lc) ->
                      Option.to_list (NumDefs.int_complement (NumDefs.Leq (a, b, lc)))
                      @ Option.to_list (NumDefs.int_complement (NumDefs.Leq (b, a, lc)))
                    | _ -> [] in
                  let rec has_ce acc = function
                    | [] -> NumLogic.satisfiable_sorted ~max_rows acc
                    | d :: rest ->
                      List.exists (fun atom ->
                          List.exists (fun neg ->
                              decr budget;
                              if !budget < 0 then
                                raise (NumDefs.Projection_limit NumDefs.Expansion);
                              let next = neg :: acc in
                              match NumLogic.satisfiable ~max_rows next with
                              | Left _ -> false
                              | Right _ -> has_ce next rest)
                            (negs atom)) d in
                  not (has_ce prem_num disjs)
                else
                  let impossible = [NumDefs.Leq (NumDefs.Cst (1, 1), NumDefs.Cst (0, 1), loc)] in
                  not (NumQuery.conditional_satisfiable ~max_rows:!GuardBudget.search_max_rows
                         prem_num (List.map (fun d -> d, impossible) disjs)) in
              let entailed =
                List.exists (fun d ->
                    match Contract.unimplied_checked ~max_rows:!GuardBudget.search_max_rows
                            ~round_int:true sig_cn (List.map (fun a -> Terms.A (Num_atom a)) d) with
                    | Contract.Unimplied [] -> true
                    | _ -> false) disjs
                || disj_entailed disjs in
              if entailed then []
              else
                raise (NoAnswer (Num_sort, "Residual constraint not implied by written scheme",
                                 None, loc))
          with
          | NumDefs.Projection_limit _ | NumLogic.Nonlinear_elimination ->
            raise (NoAnswer (Num_sort, "Residual numeric constraint exceeded projection limit",
                             None, loc)) in
  let to_check = !written_atoms @ proj_lat @ proj_ord @ proj_num in
  if to_check <> [] then (
    match Contract.unimplied_checked ~max_rows:!GuardBudget.search_max_rows ~round_int:true
            sig_cn to_check with
    | Contract.Unimplied [] -> ()
    | Contract.Unimplied (a :: _) ->
      raise (NoAnswer (atom_sort a, "Residual constraint not implied by written scheme",
                       None, atom_loc a))
    | Contract.Unsat_premise ->
      raise (Contradiction (Type_sort, "The written precondition is false", None, loc))
    | Contract.Limit msg ->
      raise (NoAnswer (Num_sort, msg, None, loc)));
  sb_res

let rigid_answer ~w_vs ~sig_cn ~tb loc (q, residual, _predicates) =
  let written_vs = add_vars w_vs (VarSet.union (fvs_typ tb) (fvs_formula sig_cn)) in
  let sb_res = discharge_rigid_residual ~written_vs ~sig_cn ~loc q residual in
  let q_pub = { q with uni_v = fun v -> q.uni_v v && not (VarSet.mem v written_vs) } in
  let more_sb, phi = separate_subst ~bvs:written_vs ~apply:true q_pub sig_cn in
  let sb = update_sb ~more_sb sb_res in
  let res = subst_typ more_sb tb in
  let phi = round_published_bounds [res] (filter_ground_atoms phi) in
  let gvs = VarSet.elements (VarSet.union (fvs_formula phi) (fvs_typ res)) in
  VarMap.empty, sb_res, more_sb, sb, (gvs, phi, res)

(* Build lightweight [Satisfied] verdicts for rigid written schemes on a
   successful native solve without invoking [Contract.check_item] or carrying
   PR #522's binder-image bookkeeping. *)
let satisfied_written_verdicts source items =
  let collect_local_rigid exprs =
    let tbl = Hashtbl.create 4 in
    let rec walk_cl (_, guards, body) =
      List.iter (fun (a, b) -> walk a; walk b) guards;
      walk body
    and walk = function
      | Var _ | Num _ | String _ | AssertFalse _ | Hole _ -> ()
      | Letrec (_, Some w, x, e1, e2, loc) ->
        if not w.flexible then Hashtbl.replace tbl (loc, x) w.scheme;
        walk e1; walk e2
      | Letrec (_, None, _, e1, e2, _) | NumAdd (e1, e2, _)
      | App (e1, e2, _) | Letin (_, _, e1, e2, _) -> walk e1; walk e2
      | NumCoef (_, e, _) | RuntimeFailure (e, _) -> walk e
      | AssertLeq (e1, e2, e3, _) | AssertEqty (e1, e2, e3, _) ->
        walk e1; walk e2; walk e3
      | Cons (_, args, _) -> List.iter walk args
      | Lam (_, cls, _) | ExLam (_, cls, _) -> List.iter walk_cl cls in
    List.iter walk exprs;
    tbl in
  let source_def = match source with
    | LetRecVal (_, x, e, w_opt, tests, loc) ->
      Some (x, loc, w_opt, e :: tests)
    | LetVal (_, p, e, w_opt, loc) ->
      Some (item_name_of_pat p, loc, w_opt, [e])
    | OrderDecl _ | LatticeDecl _ | TypConstr _ | PrimTyp _
    | ValConstr _ | PrimVal _ -> None in
  match source_def with
  | None -> []
  | Some (top_name, top_loc, top_w_opt, source_exprs) ->
    let annot_def = List.find_map (function
        | ILetRecVal (_, _, e, sch, tests, _, _, _) -> Some (e, tests, sch)
        | ILetVal (_, _, e, sch, _, _, _, _) -> Some (e, [], sch)
        | _ -> None) items in
    match annot_def with
    | None -> []
    | Some (annot_e, annot_tests, annot_sch) ->
      let local_tbl = collect_local_rigid source_exprs in
      let verdicts = ref [] in
      let rec walk_annot_cl (_, guards, body) =
        List.iter (fun (a, b) -> walk_annot a; walk_annot b) guards;
        walk_annot body
      and walk_annot = function
        | Var _ | Num _ | String _ | AssertFalse _ | Hole _ -> ()
        | Letrec (_, (sch, _, _), x, e1, e2, loc) ->
          walk_annot e1;
          (match Hashtbl.find_opt local_tbl (loc, x) with
           | Some written ->
             verdicts := {
               Contract.name = x; loc; local = true;
               written; published = sch; flexible = false;
               origin = Contract.Source;
               outcome = Contract.Satisfied;
             } :: !verdicts
           | None -> ());
          walk_annot e2
        | NumAdd (e1, e2, _) | App (e1, e2, _) | Letin (_, _, e1, e2, _) ->
          walk_annot e1; walk_annot e2
        | NumCoef (_, e, _) | RuntimeFailure (e, _) -> walk_annot e
        | AssertLeq (e1, e2, e3, _) | AssertEqty (e1, e2, e3, _) ->
          walk_annot e1; walk_annot e2; walk_annot e3
        | Cons (_, args, _) -> List.iter walk_annot args
        | Lam (_, cls, _) | ExLam (_, cls, _) -> List.iter walk_annot_cl cls in
      walk_annot annot_e;
      List.iter walk_annot annot_tests;
      (match top_w_opt with
       | Some w when not w.flexible ->
         verdicts := {
           Contract.name = top_name; loc = top_loc; local = false;
           written = w.scheme; published = annot_sch; flexible = false;
           origin = Contract.Source;
           outcome = Contract.Satisfied;
         } :: !verdicts
       | _ -> ());
      List.rev !verdicts

(* Resolve enclosing pattern, guard, and [let] observations in scope at a local
   written [let rec] into atoms over the enclosing published variables
   ([ws.ren_names]), for rigid-scheme checking (#468). *)
let resolve_local_branch_facts ~res_sb ~chi_sb ~ws observations =
  if observations = [] || VarSet.is_empty ws.ren_names then []
  else
    preserving_fresh_ids @@ fun () ->
    let inst_pred = function
      | PredVarU (i, t, _) ->
        (match List.assoc_opt i chi_sb with
         | Some (vs, phi) ->
           let _, ren = freshening vs in
           sb_phi_unary t (hvsubst_formula ren phi)
         | None -> [])
      | PredVarB (i, t1, t2, _) ->
        (match List.assoc_opt i chi_sb with
         | Some (vs, phi) ->
           let _, ren = freshening vs in
           (try sb_phi_binary t1 t2 (hvsubst_formula ren phi)
            with Assert_failure _ -> [])
         | None -> [])
      | (Eqty _ | Terms.A _ | CFalse _) as atom -> [atom]
      | NotEx _ | RetType _ -> [] in
    let observed = function
      | Evaluated cn -> shallow_atoms [] cn
      | Entered_let (cn, rhs, plain, packages) ->
        let entered = match subst_typ res_sb rhs with
          | TCons ((Extype _ as tag), _) when List.mem_assoc tag packages ->
            List.assoc tag packages
          | _ -> [plain] in
        shallow_atoms entered cn
      | Rigid _ | Local_precond _ -> [] in
    let raw = List.concat_map (fun o -> observed (Lazy.force o)) observations in
    let raw = concat_map inst_pred (subst_formula res_sb raw) in
    match unify ~use_quants:false empty_q raw with
    | exception Contradiction _ -> [CFalse dummy_loc]
    | sep ->
      let typ_sb = sep.cnj_typ in
      let all =
        List.map (fun a -> Terms.A (Num_atom a)) sep.cnj_num
        @ List.map (fun a -> Terms.A (Order_atom a)) sep.cnj_ord
        @ List.map (fun a -> Terms.A (Lattice_atom a)) sep.cnj_lat in
      let all =
        hvsubst_formula ws.nice_sb (subst_formula typ_sb all)
        |> List.map (fun a -> norm_num_atom (subst_atom ws.elim_sb a)) in
      let visible = ws.ren_names in
      let hidden = VarSet.diff (fvs_formula all) visible in
      let _, all = Contract.elim_linear_private ~private_set:hidden all in
      let raw_typ_eqs =
        VarMap.fold (fun v (t, lc) acc ->
            let lhs = norm_num_typ (subst_typ ws.elim_sb (hvsubst_typ ws.nice_sb (TVar v))) in
            let rhs = norm_num_typ (subst_typ ws.elim_sb (hvsubst_typ ws.nice_sb t)) in
            if lhs = rhs then acc else (lhs, rhs, lc) :: acc)
          typ_sb [] in
      let direct_typ_eqs =
        List.filter_map (fun (lhs, rhs, lc) ->
            if VarSet.subset (VarSet.union (fvs_typ lhs) (fvs_typ rhs)) visible then
              Some (Eqty (lhs, rhs, lc))
            else None) raw_typ_eqs in
      let hidden_reps = Hashtbl.create 4 in
      let indirect_typ_eqs =
        List.filter_map (fun (lhs, rhs, lc) ->
            match lhs, rhs with
            | TVar v, TVar u when VarSet.mem v visible && not (VarSet.mem u visible) ->
              (match Hashtbl.find_opt hidden_reps u with
               | None -> Hashtbl.add hidden_reps u v; None
               | Some v0 -> Some (Eqty (TVar v0, TVar v, lc)))
            | _ -> None) raw_typ_eqs in
      direct_typ_eqs @ indirect_typ_eqs
      @ List.filter (fun a -> VarSet.subset (fvs_atom a) visible) all

(* Build a recorder for [annotate_expr_with_scopes]'s [~on_letrec] hook that
   collects per-local binder images and resolved branch facts for rigid
   written-scheme checks (#468). *)
let make_local_solved_collector ~res_sb ~chi_sb local_entries =
  match local_entries with
  | None -> None, fun () -> []
  | Some entries_ref ->
    let collected = ref [] in
    let on_letrec chi_id (s_vs, _, _) outer_elim local_sb nice_sb_local ws =
      match List.find_opt (fun e -> e.lw_chi_id = chi_id) !entries_ref with
      | None -> ()
      | Some entry ->
        let s_set = vars_of_list s_vs in
        let nice_codom =
          VarMap.fold (fun _ v acc -> VarSet.add v acc) nice_sb_local VarSet.empty in
        let valid_pre_var u =
          VarMap.mem u nice_sb_local
          || (not (VarSet.mem u nice_codom)
              && (VarSet.mem u s_set || VarMap.mem u local_sb || VarMap.mem u outer_elim)) in
        let binder_images = List.filter_map (fun (idx, w_fresh) ->
            let t1 = subst_typ res_sb (TVar w_fresh) in
            if not (VarSet.for_all valid_pre_var (fvs_typ t1)) then None
            else
              let img =
                subst_typ local_sb (subst_typ outer_elim (hvsubst_typ nice_sb_local t1)) in
              if VarSet.subset (fvs_typ img) s_set then Some (idx, img)
              else None) entry.lw_binders in
        let branch_facts =
          resolve_local_branch_facts ~res_sb ~chi_sb ~ws entry.lw_scope in
        collected :=
          ((entry.lw_loc, entry.lw_name),
           Contract.{ ls_binder_images = binder_images;
                      ls_branch_facts = branch_facts })
          :: !collected in
    Some on_letrec, fun () -> !collected

let top_binder_images ~sb_pre ~nice_sb ~sb_post (w_vs, w_phi, w_ty) (s_vs, _, _) =
  let s_set = vars_of_list s_vs in
  let nice_codom =
    VarMap.fold (fun _ v acc -> VarSet.add v acc) nice_sb VarSet.empty in
  let valid_pre_var u =
    VarMap.mem u nice_sb
    || (not (VarSet.mem u nice_codom)
        && (VarSet.mem u s_set || VarMap.mem u sb_post)) in
  let written_vars =
    VarSet.elements (add_vars w_vs (VarSet.union (fvs_formula w_phi) (fvs_typ w_ty))) in
  List.filter_map (fun w ->
      let t1 = subst_typ sb_pre (TVar w) in
      if not (VarSet.for_all valid_pre_var (fvs_typ t1)) then None
      else
        let img = subst_typ sb_post (hvsubst_typ nice_sb t1) in
        if VarSet.subset (fvs_typ img) s_set then Some (w, img)
        else None) written_vars

(* Pack tight-opening definitions into witness terms and resolved references. *)
let export_defs ~resolve ~skip ~name defs =
  let refs = ref [] in
  let refer t =
    VarSet.iter (fun v ->
        if not (List.mem_assoc v !refs) then
          refs := (v,resolve v) :: !refs) (NumDefs.fvs_term t) in
  let valid = ref true in
  let ws = List.filter_map (fun (v,d) ->
      if skip v then None else
        let wvar = name v in
        let t, wdef = match d with
          | NumLinear.Opening_eq t -> t, WEq (num t)
          | NumLinear.Opening_abs t -> t, WAbs t in
        if not (subsort (NumDefs.term_sort t) (var_sort wvar)) then (
          valid := false; None)
        else (
          refer t;
          Some {wvar; wdef})) defs in
  if not !valid || ws=[] then None else Some (ws,!refs)

(* The witnesses for the hidden indices of [scheme] at an instance whose
   result indices are [args], under [premise]: the constraint of the
   enclosing scheme, whose variables [outer] the witnesses may mention.
   They are the search's tight opening, exported only when it satisfies
   the instance on the whole premise. *)
let opening_witnesses ~premise ~outer scheme args loc =
  preserving_fresh_ids @@ fun () ->
  let vs,phi,ty = closed_scheme scheme in
  match ty with
  | TCons (_,ts) when List.length ts=List.length args &&
      List.for_all typ_is_numeric (ts @ args) ->
    (try
       let fvs,ren = freshening vs in
       let phi' = hvsubst_formula ren phi and ts' = List.map (hvsubst_typ ren) ts in
       let eqs = List.map2 (fun t a -> NumDefs.Eq (NumLogic.num_of t,NumLogic.num_of a,loc)) ts' args in
       let original = varmap_of_assoc (List.map2 (fun v w -> w,v) vs fvs) in
       match NumLinear.instance_opening ~premise:(numeric_admission premise)
               ~hidden:(vars_of_list fvs) (eqs @ numeric_admission phi') loc with
       | None -> None
       | Some defs ->
         let params = fvs_typs ts' and outer = vars_of_list outer in
         let resolve v =
           if VarMap.mem v original then WScheme (VarMap.find v original)
           else if VarSet.mem v outer then WScope v
           else raise Not_found in
         export_defs ~resolve ~skip:(fun v -> VarSet.mem v params)
           ~name:(fun v -> VarMap.find v original) defs
     with Not_found -> None)
  | _ -> None

let index_variable = function
  | TVar v | Alien (Num_term (NumDefs.Lin (1, 1, v)))
  | Alien (Order_term (OrderDefs.OVar v))
  | Alien (Lattice_term (LatticeDefs.LVar v)) -> Some v
  | _ -> None

(* Whether some integer index of a scheme is nowhere an argument of its type
   on its own: it is private, or occurs only within a sum or a multiple. The
   search eliminates such an index over the rationals, so for
   [∀n, k[n = 2 k]. Cell n] it answers [∀n. Cell n], odd [n] included. *)
let eliminates_integer scheme =
  let vs,_,ty = closed_scheme scheme in
  let argument t = match index_variable t with
    | Some v -> VarSet.singleton v
    | None -> VarSet.empty in
  let arguments = typ_fold
      { (typ_make_fold VarSet.union VarSet.empty) with
        fold_tvar = (fun v -> argument (TVar v));
        fold_alien = (fun a -> argument (Alien a)) } ty in
  List.exists (fun v -> var_sort v = Int_sort && not (VarSet.mem v arguments)) vs

(* Whether two index terms, types or constraints are equal up to the order and
   grouping of summands and the side of a relation they stand on. The printer
   of an interface changes these. *)
let same_term t u =
  t = u ||
  try NumDefs.same_poly t u
  with NumDefs.Projection_limit NumDefs.Expansion -> false

let rec same_typ t u = match t, u with
  | TCons (a, ts), TCons (b, us) ->
    a = b && List.compare_lengths ts us = 0 && List.for_all2 same_typ ts us
  | Fun (a, b), Fun (c, d) -> same_typ a c && same_typ b d
  | _ when typ_is_numeric t && typ_is_numeric u ->
    same_term (NumLogic.num_of t) (NumLogic.num_of u)
  | _ -> t = u

let same_atom (a : Terms.atom) (b : Terms.atom) =
  let same_sum ts us = same_term (NumDefs.Add ts) (NumDefs.Add us) in
  match a, b with
  | A (Num_atom (Leq (t1, t2, _))), A (Num_atom (Leq (u1, u2, _))) ->
    same_sum [t1; u2] [u1; t2]
  | A (Num_atom (Eq (t1, t2, _))), A (Num_atom (Eq (u1, u2, _))) ->
    same_sum [t1; u2] [u1; t2] || same_sum [t1; u1] [t2; u2]
  | A (Num_atom (Opti (t1, t2, _))), A (Num_atom (Opti (u1, u2, _)))
  | A (Num_atom (Subopti (t1, t2, _))), A (Num_atom (Subopti (u1, u2, _))) ->
    same_term t1 u1 && same_term t2 u2 || same_term t1 u2 && same_term t2 u1
  | _ -> eq_atom a b

(* The renaming of [actual]'s binders, taken in order, that turns it into
   [written], whose constraints can stand in another order and repeat. An
   interface repeats the scheme of a source for its alias. Ten private indices,
   as in [folded_quadratic_cycle], are too many to project. *)
let numeric_scheme_renaming actual written =
  let vs,phi,result = closed_scheme actual
  and ws,premise,expected = closed_scheme written in
  if List.compare_lengths vs ws = 0 &&
     List.for_all2 (fun v w -> var_sort v = var_sort w) vs ws then
    let renaming = varmap_of_assoc (List.combine vs ws) in
    let phi = hvsubst_formula renaming phi in
    let within phi psi = List.for_all (fun a -> List.exists (same_atom a) psi) phi in
    if same_typ (hvsubst_typ renaming result) expected &&
       within phi premise && within premise phi
    then Some renaming else None
  else None

(* The identity witness of a scheme's hidden variables at a use whose
   enclosing definition has the same scheme, with [v] named [enclosing v].
   A written scheme can quantify a variable twice, and the checker takes one
   definition for each. *)
let identity_witnesses ?(enclosing = Fun.id) scheme =
  preserving_fresh_ids @@ fun () ->
  let vs,_,ty = closed_scheme scheme in
  let hidden = VarSet.elements (VarSet.diff (vars_of_list vs) (fvs_typ ty)) in
  if hidden = [] then None else
  let placeholders, _ = freshening hidden in
  Some (List.map2 (fun v p -> { wvar = v; wdef = WEq (TVar p) }) hidden placeholders,
        List.map2 (fun v p -> p, WScope (enclosing v)) hidden placeholders)

let covers_numeric_alias actual written loc =
  let renames = numeric_scheme_renaming actual written <> None in
  let vs,phi,result = freshen_val_scheme (closed_scheme actual) in
  let _,premise,expected = freshen_val_scheme (closed_scheme written) in
  let inhabited premise = NumLinear.Linear.(cycle_point (cycle_rows premise)) <> None in
  match result,expected with
  | _ when renames && eliminates_integer actual ->
    (try inhabited (numeric_admission premise) with Not_found -> false)
  | TCons (name,ts),TCons (head,us) when head=name && List.length ts=List.length us &&
      List.for_all typ_is_numeric (ts @ us) &&
      not (VarSet.subset (fvs_formula phi) (fvs_typ result)) ->
    (try
       let premise = numeric_admission premise in
       if renames then inhabited premise else
       let eqs = List.map2 (fun t u -> NumDefs.Eq (NumLogic.num_of t,NumLogic.num_of u,loc)) ts us in
       NumLinear.cycle_alias ~budget:!GuardBudget.abd_timeout_count
         ~premise ~hidden:(vars_of_list vs)
         (eqs @ numeric_admission phi) loc
     with Not_found -> false)
  | _ -> false

(* A first-order input with constructor heads and bare index variables
   determines a ground substitution for every hole it exposes. Align those
   holes bijectively before comparing the two complete public contracts. *)
let strictly_broader_guard (vs,old_guard,old_ty) (ws,new_guard,new_ty) =
  let rec align (forward,backward as maps) a b =
    match index_variable a, index_variable b, a, b with
    | Some v, Some w, _, _ when var_sort v = var_sort w ->
      if (VarMap.mem w forward && VarMap.find w forward <> v) ||
         (VarMap.mem v backward && VarMap.find v backward <> w) then raise Not_found;
      VarMap.add w v forward, VarMap.add v w backward
    | _,_,TCons (CNam c,args),TCons (CNam d,other)
      when c=d && List.length args=List.length other ->
      List.fold_left2 align maps args other
    | _,_,Alien (Num_term (NumDefs.Cst _)),_ when a=b -> maps
    | _ -> raise Not_found in
  try
    let a = arg_types old_ty and b = arg_types new_ty in
    if a=[] || List.length a<>List.length b then false else
    let forward,backward = List.fold_left2 align (VarMap.empty,VarMap.empty) a b in
    VarSet.equal (vars_of_list vs) (varmap_domain backward) &&
    VarSet.equal (vars_of_list ws) (varmap_domain forward) &&
    VarSet.subset (fvs_formula old_guard) (vars_of_list vs) &&
    VarSet.subset (fvs_formula new_guard) (vars_of_list ws) &&
    hvsubst_typ forward (return_type new_ty) = return_type old_ty &&
    let old = numeric_admission old_guard
    and fresh = numeric_admission (hvsubst_formula forward new_guard) in
    match NumLogic.satisfiable old, NumLogic.satisfiable fresh with
    | Right old_state, Right new_state ->
      NumLogic.implies_cnj old_state fresh && not (NumLogic.implies_cnj new_state old)
    | _ -> false
  with Not_found | Contradiction _ -> false

(* A recursive occurrence instantiates the quantified variables of the written
   scheme. When their projection fits in a scheme predicate, give that domain
   directly to the abducer. Replay still checks the original signature. *)
let project_call_signature bound signature arrow =
  let vars = VarSet.diff (VarSet.inter (vars_of_list bound) (fvs_formula signature))
      (fvs_typ arrow) in
  if VarSet.is_empty vars then signature else
  try match NumLogic.project_exists ~exact:false ~vars (numeric_admission signature) with
    | [phi] -> NumLogic.formula_of_sort phi
    | _ -> signature
  with Not_found -> signature
     | NumDefs.Coefficient_overflow _ -> signature

let rec has_num_sort = function
  | t when typ_is_numeric t -> true
  | Fun (a, b) -> has_num_sort a || has_num_sort b
  | TCons (_, ts) -> List.exists has_num_sort ts
  | _ -> false

let unindexed_constructor tag =
  match Hashtbl.find_opt sigma tag with
  | Some (_, [], _, _, pvs) -> List.for_all (fun v -> not (is_numeric_sort (var_sort v))) pvs
  | _ -> false

let rec const_int = function
  | Num (c, _) -> Some c
  | NumCoef (k, e, _) -> Option.map (fun c -> k * c) (const_int e)
  | _ -> None

(* Expressions whose continuation constraint generation discards. *)
let rec diverges = function
  | AssertFalse _ | RuntimeFailure _ -> true
  | Letin (_, _, a, b, _) -> diverges a || diverges b
  | AssertLeq (_, _, b, _) | AssertEqty (_, _, b, _) -> diverges b
  | _ -> false

(* Structural recognisers for exact plain-order key refutations.
   Recognised forms (fail-closed — every other shape stays [Unavailable]):
   - Outer parameters through an unguarded first variable/wildcard arm or
     distinct unguarded constructors of an unindexed datatype; never skips
     guarded arms or indexed constructors.
   - One recursive call binding [let x = f args in ...] with every
     numeric-bearing argument kept unchanged, followed by aliases and
     leading guarded [assert false] arms before any live arm, stopping at
     non-returning initializers. Band endpoints are literals or unchanged
     outer Integer arguments. Concrete tests can pin the latter.
   - Unconditional non-recursive base arms packing a constant integer or a
     direct call to a known [gamma] function (not shadowed by any parameter
     or constructor-pattern binding) returning [Num] on outer parameters or
     constants.
   - Direct, unconditionally evaluated calls to [f] in [tests] with
     concrete integer, tuple, or nullary indexed-constructor arguments,
     stopping before continuations of [AssertFalse] / [RuntimeFailure]. *)
let iter_unconditional_arms written body visit =
  let arg_tys = arg_types written in
  let rec walk params outer_bound constructors tys expr = match tys, expr with
    | [], e -> visit (List.rev params) outer_bound constructors e
    | ty :: rest_tys, (Lam (_, arms, _) | ExLam (_, arms, _)) ->
      let rec try_arms seen_tags = function
        | [] -> ()
        | (p, [], rhs) :: rest_arms ->
          let pnames = pat_vars [] p in
          let outer_bound' = pnames @ outer_bound in
          let mask_params = List.map (fun (t, opt) ->
              match opt with
              | Some v when List.mem v pnames -> t, None
              | _ -> t, opt) params in
          (match p with
           | PVar (v, _) when seen_tags = [] ->
             walk ((ty, Some v) :: mask_params) outer_bound' constructors rest_tys rhs
           | One _ when seen_tags = [] ->
             walk ((ty, None) :: mask_params) outer_bound' constructors rest_tys rhs
           | PCons (tag, ps, _)
             when unindexed_constructor tag && not (List.mem tag seen_tags)
                  && List.for_all (function PVar _ | One _ -> true | _ -> false) ps ->
             let matched = List.length params,ty,tag in
             walk ((ty, None) :: mask_params) outer_bound' (matched :: constructors) rest_tys rhs;
             try_arms (tag :: seen_tags) rest_arms
           | _ -> ())
        | _ :: _ -> () in
      try_arms [] arms
    | _ -> () in
  walk [] [] [] arg_tys body

(* Both the conditional key and its induction check need a direct opening in an
   unconditional arm, with unchanged numeric arguments. The package has a
   numeric payload and at most one parameter, the numeric [key]. The
   continuation matches that payload with leading guarded assertions and one
   live affine return. *)
let iter_package_steps ~gamma ~name ~scheme ~body ~opening visit =
  let open NumDefs in
  let num_index = function
    | TCons (n,[t]) when n=integertype && typ_is_numeric t -> NumLogic.num_of t
    | _ -> raise Not_found in
  let bare = function
    | Lin (1,1,v) when is_numeric_sort (var_sort v) -> v
    | _ -> raise Not_found in
  let substitution loc pairs =
    varmap_of_assoc (List.map (fun (v,t) -> v,(t,loc)) pairs) in
  let substitute loc pairs = NumLogic.subst_num_formula (substitution loc pairs) in
  let vs,admission,arrow = scheme in
  let scope = vars_of_list vs in
  iter_unconditional_arms arrow body (fun params bound constructors -> function
      | Letin (_, (PVar (prior,_) as p), rhs, continuation, loc)
        when not (List.mem name bound) ->
        (try
           let i = opening p in
           let tag = Extype i in
           let key = match return_type arrow with
             | TCons (t,[]) when t=tag -> None
             | TCons (t,[k]) when t=tag && typ_is_numeric k -> Some (bare (NumLogic.num_of k))
             | _ -> raise Not_found in
           let keys = vars_of_list (Option.to_list key) in
           let _,phi,fields,_,formals = freshen_cns_scheme (Hashtbl.find sigma tag) in
           let result = match fields with
             | [t] -> bare (num_index t)
             | _ -> raise Not_found in
           if List.mem result formals then raise Not_found;
           let actuals = match key,formals with
             | Some key,[formal] -> [formal,Lin (1,1,key)]
             | None,[] -> []
             | _ -> raise Not_found in
           let result_term = Lin (1,1,result) in
           let post = substitute loc actuals (numeric_admission phi) in
           if not (VarSet.subset (fvs_formula post) (VarSet.add result keys)) then
             raise Not_found;
           let unchanged (ty,param) arg =
             VarSet.is_empty (VarSet.inter keys (fvs_typ ty)) &&
             (not (has_num_sort ty) || match param,arg with
              | Some a, Var (b,_) -> a=b
              | _ -> false) in
           (match unwind_app rhs with
            | Var (f,_),args when f=name && List.length args=List.length params &&
                                  List.for_all2 unchanged params args -> ()
            | _ -> raise Not_found);
           let outer v =
             if v=prior then raise Not_found;
             match List.find_map (fun (ty,param) ->
                 if param=Some v then Some (num_index ty) else None) params with
             | Some t -> t
             | None -> raise Not_found in
           let endpoint = function Literal n -> Cst (n,1) | Bound_value (v,_) -> outer v in
           let guard arm =
             match Option.map (map_band endpoint) (guard_band arm) with
             | Some (At_least l) -> [Leq (l,result_term,loc)]
             | Some (At_most u) -> [Leq (result_term,u,loc)]
             | Some (Between (l,u)) -> [Leq (l,result_term,loc); Leq (result_term,u,loc)]
             | None -> raise Not_found in
           let rec arms bands = function
             | (PVar _, _ :: _, AssertFalse _ as arm) :: rest -> arms (guard arm::bands) rest
             | [PVar (payload,_), [], live] when bands<>[] -> bands,payload,live
             | _ -> raise Not_found in
           let bands,payload,live = match continuation with
             | Letin (_,PVar (x,_),App (Lam (_,cls,_),Var (a,_),_),Cons (t,[Var (y,_)],_),_)
               when x=y && t=tag && a=prior -> arms [] cls
             | _ -> raise Not_found in
           let operand = function
             | Var (v,_) when v=payload -> result_term
             | Var (v,_) -> outer v
             | e -> (match const_int e with Some n -> Cst (n,1) | None -> raise Not_found) in
           let required,output = match unwind_app live with
             | Var (v,_),[] when v=payload -> [],result_term
             | Var (f,_),args when f<>name && f<>prior && f<>payload && not (List.mem f bound) ->
               let _,phi,ty = freshen_val_scheme (List.assoc f gamma) in
               let formals = List.map (fun t -> bare (num_index t)) (arg_types ty) in
               if List.length formals<>List.length args ||
                  VarSet.cardinal (vars_of_list formals)<>List.length formals then raise Not_found;
               let output = num_index (return_type ty) and pre = numeric_admission phi in
               if not (VarSet.subset (VarSet.union (fvs_term output) (fvs_formula pre))
                         (vars_of_list formals)) then raise Not_found;
               let sb = substitution loc (List.combine formals (List.map operand args)) in
               NumLogic.subst_num_formula sb pre, NumDefs.subst_term (fun _ _ t -> t) sb output
             | _ -> raise Not_found in
           let successor = substitute loc [result,output] post in
           let admission = numeric_admission admission in
           if not (VarSet.subset (fvs_formula admission) scope) then raise Not_found;
           visit p ~constructors ~rhs ~live ~scope ~key ~result ~admission ~post
             ~bands ~required ~successor loc
         with Not_found | Contradiction _ -> ()
            | NumDefs.Coefficient_overflow _ -> ())
      | _ -> ())

let conditional_package_witness ~gamma ~name ~scheme ~body ~opened paired =
  if paired=[] then [] else
  preserving_fresh_ids @@ fun () ->
  let found = ref [] in
  let opening p =
    let i = List.assq p paired in
    if List.assq p opened <> Some i then raise Not_found;
    i in
  let indices = let _,_,arrow = scheme in fvs_typ arrow in
  iter_package_steps ~gamma ~name ~scheme ~body ~opening
    (fun p ~constructors:_ ~rhs:_ ~live:_ ~scope ~key ~result ~admission ~post
        ~bands ~required ~successor loc ->
       let key = match key with Some key -> key | None -> raise Not_found in
       if not (VarSet.subset (NumDefs.fvs_formula admission) indices) then raise Not_found;
       let required = required @ successor in
       match NumQuery.conditional_key ~scope ~key ~result ~admission ~post ~bands ~required loc with
       | None -> ()
       | Some witness ->
         let refs = VarSet.elements scope |> List.map (fun v -> v,WScope v) in
         found := (p,(witness,refs)) :: !found);
  !found

(* Tests can pick a fixed key for a concrete call when the opened value
   only reaches an unconstrained numeric observer. Each test is a chain of
   those opens and observations, with no payload used as a call argument. *)
let fixed_test_packages ~gamma ~name (_,admission,arrow) opened tests =
  preserving_fresh_ids @@ fun () ->
  let open NumDefs in
  let zero = Cst (0,1) in
  let rec data_literal = function
    | Cons (_,args,_) -> List.for_all data_literal args
    | _ -> false in
  let observed values = function
    | App (Var (f,_),Var (x,_),_) when f<>name && not (List.mem f values) &&
                                       List.mem x values ->
      (match List.assoc_opt f gamma with
       | Some ([i],[],Fun (TCons (n,[t]),TCons (b,[]))) when n=integertype && b=booltype ->
         (match NumLogic.num_of t with Lin (1,1,v) -> v=i | _ -> false)
       | _ -> false)
    | _ -> false in
  let rec scan i integer key admission values = function
    | Letin (_, (PVar (v,_) as p), rhs, rest, loc)
      when List.assq_opt p opened=Some (Some i) && v<>name ->
      (match unwind_app rhs with
       | Var (f,_),args when f=name && List.length args=List.length (arg_types arrow) ->
         let matches = List.concat (List.map2 (fun ty arg -> match ty,arg with
             | TCons (n,[t]),Num (k,_) when n=integertype -> [Eq (NumLogic.num_of t,Cst (k,1),loc)]
             | ty,arg when not (has_num_sort ty) && data_literal arg -> []
             | _ -> raise Not_found) (arg_types arrow) args) in
         let facts = matches @ admission in
         let sample facts = NumQuery.constant_witness ~max_rows:2000 ~integer key facts loc in
         let selected =
           let preferred = try sample (Eq (key,zero,loc) :: facts)
             with NumLogic.Projection_limit _ -> None in
           match preferred with
           | Some c -> c
           | None ->
             (match sample facts with
              | Some c -> c
              | None -> raise Not_found) in
         (p,(WParams [num selected],[])) :: scan i integer key admission (v::values) rest
       | _ -> raise Not_found)
    | Letin (_,One _,value,rest,_) when observed values value ->
      scan i integer key admission values rest
    | value when observed values value -> []
    | _ -> raise Not_found in
  match return_type arrow with
  | TCons (Extype i,[t]) when typ_is_numeric t ->
    (try
       let admission = numeric_admission admission and key = NumLogic.num_of t in
       List.concat_map (fun e ->
           try scan i (typ_sort t = Int_sort) key admission [] e
           with Not_found | NumLogic.Projection_limit _ -> []) tests
     with Not_found | Contradiction _ -> []
        | NumDefs.Coefficient_overflow _ -> [])
  | _ -> []

(* Necessary constraints projected onto [slot_vars] from unconditional
   non-recursive base arms that pack a constant or a direct [gamma] call. *)
let base_return_cells ~gamma ~name ~written ~body ~tag ~align ~eq ~same_inputs
    ~inhabits_arm ~value ~post ~slot_vars =
  let open NumDefs in
  let acc = ref [] in
  let pack_expr = function
    | Letin (_, PVar (x, _), rhs, Cons (t', [Var (y, _)], _), _)
      when t' = tag && x = y -> Some rhs
    | Cons (t', [rhs], _) when t' = tag -> Some rhs
    | _ -> None in
  let param_of_var params v =
    List.find_map (fun (ty, opt) ->
        match opt with Some p when p = v -> Some ty | _ -> None) params in
  iter_unconditional_arms written body (fun params outer_bound constructors e ->
      if List.for_all inhabits_arm constructors then
      match pack_expr e with
      | None -> ()
      | Some rhs ->
        let facts = match const_int rhs with
          | Some c -> Some (eq value (Cst (c, 1)) :: post)
          | None ->
            (match unwind_app rhs with
             | Var (f, _), args when f <> name && not (List.mem f outer_bound) ->
               (match List.assoc_opt f gamma with
                | None -> None
                | Some sch ->
                  let _, f_phi, f_ty = freshen_val_scheme sch in
                  let f_args = arg_types f_ty in
                  match return_type f_ty with
                  | TCons (n, [ret_t]) when n = integertype && List.length f_args = List.length args ->
                    (try
                       let arg_eqs = concat_map (fun (f_ty, arg) ->
                           match arg with
                           | Var (v, _) ->
                             (match param_of_var params v with
                              | Some p_ty ->
                                List.map (fun (a, b) -> eq a b) (align f_ty p_ty)
                              | None -> if has_num_sort f_ty then raise Not_found else [])
                           | _ ->
                             match f_ty, const_int arg with
                             | TCons (m, [t]), Some c when m = integertype ->
                               [eq (NumLogic.num_of t) (Cst (c, 1))]
                             | _ when not (has_num_sort f_ty) -> []
                             | _ -> raise Not_found)
                           (List.combine f_args args) in
                       let f_num = numeric_admission f_phi in
                       Some (f_num @ arg_eqs @ same_inputs @ (eq value (NumLogic.num_of ret_t) :: post))
                     with Not_found -> None)
                  | _ -> None)
             | _ -> None) in
        match facts with
        | None -> ()
        | Some facts ->
          let hidden = VarSet.diff (NumDefs.fvs_formula facts) slot_vars in
          acc := NumLogic.project_exists ~exact:false ~vars:hidden facts :: !acc);
  !acc

(* Collect guards from each recursive opening with unchanged numeric
   arguments. The concrete proof follows direct openings and aliases so
   its premises need no refinements from intervening bindings. *)
let unconditional_call_bands ?(direct=false) name written body =
  let open NumDefs in
  let band_of_arm params shadowed arm =
    let endpoint = function
      | Literal n -> Cst (n,1)
      | Bound_value (x,_) when not (List.mem x shadowed) ->
        (match List.find_opt (fun (_, p) -> p = Some x) params with
         | Some (TCons (n,[t]),_) when n = integertype -> NumLogic.num_of t
         | _ -> raise Not_found)
      | Bound_value _ -> raise Not_found in
    try Option.map (map_band endpoint) (guard_band arm) with Not_found -> None in
  let rec guarded_assert_bands params shadowed aliases = function
    | Letin (_, _, AssertFalse _, _, _) -> []
    | Letin (_, _, (RuntimeFailure _ as rhs), _, _) ->
      guarded_assert_bands params shadowed aliases rhs
    | Letin (_, PVar (a, _), Var (src, _), rest, _) when List.mem src aliases ->
      guarded_assert_bands params (a :: shadowed) (a :: aliases) rest
    | Letin (_, p, rhs, rest, _) ->
      let from_rhs = guarded_assert_bands params shadowed aliases rhs in
      if direct || diverges rhs then from_rhs else
        let bound = pat_vars [] p in
        let remaining = List.filter (fun v -> not (List.mem v bound)) aliases in
        from_rhs @ guarded_assert_bands params (bound @ shadowed) remaining rest
    | App (Lam (_, arms, _), Var (scrut, _), _) when List.mem scrut aliases ->
      let rec walk acc = function
        | [] -> acc
        | ((_, (_ :: _), AssertFalse _) as arm) :: rest ->
          let acc = match band_of_arm params shadowed arm with Some b -> b :: acc | None -> acc in
          walk acc rest
        | (One _, [], rhs) :: _ -> acc @ guarded_assert_bands params shadowed aliases rhs
        | (PVar (x, _), [], rhs) :: _ ->
          acc @ guarded_assert_bands params (x :: shadowed) (x :: aliases) rhs
        | _ -> acc in
      walk [] arms
    | _ -> [] in
  let rec scan_body params shadowed = function
    | Letin (_, _, AssertFalse _, _, _) | Letin (_, _, RuntimeFailure _, _, _) -> []
    | Letin (_, p, rhs, rest, _) ->
      if diverges rhs then [] else
        let found = match p with
          | PVar (res, _) ->
            (match unwind_app rhs with
             | Var (fn, _), args when fn = name && not (List.mem name shadowed)
                 && List.length args = List.length params ->
               let same_num = List.for_all2 (fun (ty, param_opt) arg ->
                   if not (has_num_sort ty) then true else
                     match param_opt, arg with
                     | Some v, Var (a, _) -> v = a && not (List.mem v shadowed)
                     | _ -> false) params args in
               if same_num then
                 (match guarded_assert_bands params (res :: shadowed) [res] rest with
                  | [] -> []
                  | bands -> [expr_loc rhs, unique_sorted bands])
               else []
             | _ -> [])
          | _ -> [] in
        if direct then found else found @ scan_body params (pat_vars [] p @ shadowed) rest
    | (AssertLeq (_, _, rest, _) | AssertEqty (_, _, rest, _)) when not direct ->
      scan_body params shadowed rest
    | _ -> [] in
  let found = ref [] in
  iter_unconditional_arms written body (fun params outer_bound constructors e ->
      let shadowed = if List.mem name outer_bound then [name] else [] in
      found := List.map (fun (call,bands) -> constructors,call,bands) (scan_body params shadowed e) @ !found);
  !found

(* Collects tuples of concrete integer indices from direct, unconditionally
   evaluated calls to [name] in [tests]. Discards continuations after
   [AssertFalse] and [RuntimeFailure] initializers to match constraint
   generation. *)
let concrete_test_calls name written tests =
  let open NumDefs in
  let arg_tys = arg_types written in
  let constructor_indices tag c ts =
    match Hashtbl.find_opt sigma c with
    | Some (vs, phi, [], c_n, pvs) when c_n = tag && List.length pvs = List.length ts ->
      let sb, rest = constructor_subst ~apply:true vs phi in
      if rest <> [] then None else
        let parts = List.map2 (fun t v ->
            if not (typ_is_numeric t) then Some [] else
              match VarMap.find_opt v sb with
              | Some (Alien (Num_term (Cst (n, 1))), _) -> Some [Cst (n, 1)]
              | _ -> None) ts pvs in
        if List.exists ((=) None) parts then None
        else Some (concat_map (function Some xs -> xs | None -> []) parts)
    | _ -> None in
  let rec arg_constants ty expr = match ty, expr with
    (* [Integer] is the argument type. [const_int] reads a [Num] literal
       or a literal scaled by [NumCoef]. *)
    | TCons (n, [t]), e when n = integertype && typ_is_numeric t ->
      Option.map (fun c -> [Cst (c, 1)]) (const_int e)
    | TCons (n, ts), Cons (m, es, _)
      when n = tuple && m = tuple && List.length ts = List.length es ->
      let parts = List.map2 arg_constants ts es in
      if List.exists ((=) None) parts then None
      else Some (concat_map (function Some xs -> xs | None -> []) parts)
    | TCons (tag, ts), Cons (c, [], _) when has_num_sort ty ->
      constructor_indices tag c ts
    | t, _ when not (has_num_sort t) -> Some []
    | _ -> None in
  let extract_call args =
    if List.length args <> List.length arg_tys then None else
      let parts = List.map2 arg_constants arg_tys args in
      if List.exists ((=) None) parts then None
      else Some (concat_map (function Some xs -> xs | None -> []) parts) in
  let rec collect acc = function
    | Letin (_, _, AssertFalse _, _, _) -> acc
    | Letin (_, _, (RuntimeFailure _ as a), _, _) -> collect acc a
    | Letin (_, p, a, b, _) ->
      let acc = collect acc a in
      if diverges a || List.mem name (pat_vars [] p) then acc else collect acc b
    | App _ as expr ->
      let head, args = unwind_app expr in
      let acc = match head with
        | Var (fn, _) when fn = name ->
          (match extract_call args with Some csts -> (csts,args) :: acc | None -> acc)
        | Lam _ | ExLam _ -> acc
        | _ -> collect acc head in
      List.fold_left collect acc args
    | Cons (_, xs, _) -> List.fold_left collect acc xs
    | NumAdd (a, b, _) -> collect (collect acc a) b
    | NumCoef (_, a, _) | RuntimeFailure (a, _) -> collect acc a
    | AssertLeq (a, b, c, _) | AssertEqty (a, b, c, _) ->
      collect (collect (collect acc a) b) c
    | Var _ | Num _ | String _ | AssertFalse _ | Hole _ | Lam _ | ExLam _ | Letrec _ -> acc in
  List.fold_left collect [] tests

(* Both proofs need a constructor tree with closed, index-free types. *)
let closed_constructor = function
  | [],[],fields,parent,[] -> Some (fields,parent)
  | _ -> None

let closed_fields c = Option.bind (Hashtbl.find_opt sigma c) closed_constructor

let rec constructor_value ty expr = match ty,expr with
  | TCons (tag,fields), Cons (c,args,_) when tag = tuple && c = tuple ->
    List.length fields = List.length args && List.for_all2 constructor_value fields args
  | TCons (tag,[]), Cons (c,args,_) ->
    (match closed_fields c with
     | Some (fields,parent) when parent = tag && List.length fields = List.length args ->
       List.for_all2 constructor_value fields args
     | _ -> false)
  | _ -> false

let matches_arm args (position,ty,tag) =
  match List.nth_opt args position with
  | Some (Cons (c,_,_) as arg) when c = tag -> constructor_value ty arg
  | _ -> false

let rec inhabited known = function
  | TCons (tag,fields) when tag = tuple -> List.for_all (inhabited known) fields
  | TCons (tag,[]) -> CNames.mem tag known
  | _ -> false

(* Start with the empty set so a cycle of constructors needs a finite
   base value before it counts as inhabited. *)
let inhabited_types () = lazy (
  let rec close known =
    let next = Hashtbl.fold (fun _ scheme types ->
        match closed_constructor scheme with
        | Some (fields,parent) when List.for_all (inhabited known) fields ->
          CNames.add parent types
        | _ -> types) sigma known in
    if CNames.equal known next then known else close next in
  close CNames.empty)

let inhabits_arm known (_,ty,c) = match ty,closed_fields c with
  | TCons (tag,[]),Some (fields,parent) when tag = parent ->
    List.for_all (inhabited (Lazy.force known)) fields
  | _ -> false

(* A test witnesses the input and arm. When no test refutes the step, an
   admitted integer tuple and a finite constructor tree for every other
   argument witness it instead: a test can miss the arm or reach it only at
   inputs where the step holds. [NumQuery.refuted_package_bound] bounds how
   many such tuples it tries. Tests go first, in every arm, so the
   diagnostic names the program's own call. The live arm must pack its own result even if
   [branch_packages] moves the introduction inside the match. *)
let refute_package_step ?witness ~gamma ~name ~scheme:((_,_,arrow) as scheme) ~body tests =
  preserving_fresh_ids @@ fun () ->
  let open NumDefs in
  let exception Refuted_step of string * loc in
  let calls = lazy (concrete_test_calls name arrow tests) in
  (* Sampling waits until the tests' calls have met every arm, so a test
     reaching a later arm still names the diagnostic. The calls wait too:
     [iter_package_steps] skips an arm on [Not_found], and must not take a
     lookup that fails in a query for one. *)
  let tested = ref [] and sampled = ref [] in
  let inputs = arg_types arrow in
  let known = inhabited_types () in
  let integer_index = function
    | TCons (n,[t]) when n=integertype && typ_is_numeric t -> Some (NumLogic.num_of t)
    | _ -> None in
  let opening _ = match return_type arrow with
    | TCons (Extype i,_) -> i
    | _ -> raise Not_found in
  (* A test can pass an unindexed argument by name. Only a constructor
     tree witnesses its type here, so keep looking at the other calls. *)
  let fixed_inputs loc args =
    try
      Some (List.fold_right2 (fun ty arg acc ->
          match integer_index ty,arg with
          | Some t, Num (c,_) -> Eq (t,Cst (c,1),loc) :: acc
          | _ when constructor_value ty arg -> acc
          | _ -> raise Not_found) inputs args [])
    with Not_found -> None in
  try
    iter_package_steps ~gamma ~name ~scheme ~body ~opening
      (fun _ ~constructors ~rhs ~live ~scope ~key ~result ~admission ~post
          ~bands ~required ~successor loc ->
         let variable = function Var _ -> true | _ -> false in
         if not (Option.fold ~none:true ~some:(fun key -> VarSet.mem key scope) key &&
                 VarSet.subset (vars_of_map fvs_typ inputs) scope &&
                 List.for_all variable (snd (unwind_app rhs)) &&
                 List.for_all variable (snd (unwind_app live))) then raise Not_found;
         let check inputs fixed =
           match NumQuery.refuted_package_bound ~max_rows:!GuardBudget.search_max_rows ?witness ~inputs
                   ~result ~admission:(fixed @ admission) ~post ~bands ~required ~successor loc with
           | None -> ()
           | Some (sampled,payload,bound) ->
             let at ppf = function
               | [] -> ()
               | inputs -> Format.fprintf ppf " at %a" NumDefs.pr_formula inputs in
             let msg = Format.asprintf "%s%a for recursive result %a%a"
                 successor_bound_msg NumDefs.pr_atom bound NumDefs.pr_term payload
                 at (fixed @ sampled) in
             raise (Refuted_step (msg,expr_loc live)) in
         List.iter (fun (_,args) ->
             if List.for_all (matches_arm args) constructors then
               Option.iter (fun fixed -> tested := (fun () -> check [] fixed) :: !tested)
                 (fixed_inputs loc args)) (Lazy.force calls);
         if List.for_all (inhabits_arm known) constructors then
           let terms = List.filter_map (fun ty ->
               match integer_index ty with
               | Some _ as t -> t
               | None when inhabited (Lazy.force known) ty -> None
               | None -> raise Not_found) inputs in
           sampled := (fun () -> check terms []) :: !sampled);
    List.iter (fun query -> query ()) (List.rev (!sampled @ !tested));
    None
  with Refuted_step (msg,loc) -> Some (Contradiction (Num_sort,msg,None,loc))
     | NumLogic.Projection_limit _ | NumLogic.Nonlinear_elimination -> None

(* A fresh typing must match every numeric position of the arrow. Each scheme
   may choose its own quantified witnesses for that tuple. *)
let check_key_admission ~enabled ~peek_enabled ~gamma ~name ~body ~tests bound signature written inferred loc =
  if inferred = None && not (peek_enabled Strategy.exclude_bands) then Unavailable else
  let open NumDefs in
  let eq a b = Eq (a,b,loc) and v x = Lin (1,1,x) in
  let rec align left right = match left,right with
    | _ when typ_is_numeric left && typ_is_numeric right ->
      [NumLogic.num_of left,NumLogic.num_of right]
    | Fun (a,b),Fun (c,d) -> align a c @ align b d
    | TCons (a,xs),TCons (b,ys) when a=b && List.length xs=List.length ys ->
      List.concat (List.map2 align xs ys)
    | TVar a,TVar b when var_sort a=var_sort b -> []
    | _ -> raise Not_found in
  let max_rows = 8192 in
  try
    let decl = numeric_admission signature in
    let inferred = Option.map (fun (bands,scheme) -> bands,freshen_val_scheme scheme) inferred in
    let arrow = match inferred with Some (_,(_,_,arrow)) -> arrow | None -> written in
    let args t = TCons (tuple,arg_types t) in
    let package = return_type written in
    let inputs = align (args arrow) (args written) and outputs = align (return_type arrow) package in
    let positions = inputs @ outputs in
    let tag = match package with
      | TCons ((Extype _ as tag),ts) when List.for_all typ_is_numeric ts -> tag
      | _ -> raise Not_found in
    let vars,phi,fields,_,output_slots = freshen_cns_scheme (Hashtbl.find sigma tag) in
    if List.length output_slots <> List.length outputs then raise Not_found;
    let keys = vars_of_list output_slots in
    let witnesses = VarSet.diff (vars_of_list vars) keys in
    let value = match fields with
      | [TCons (n,[t])] when n = integertype -> NumLogic.num_of t
      | _ -> raise Not_found in
    let post = numeric_admission phi in
    let input_slots = List.map (fun (_,term) -> fresh_var (term_sort term)) inputs in
    let slots = input_slots @ output_slots in
    let domain ?max_rows bound terms phi =
      let bound = vars_of_list bound in
      let aliases = List.fold_left2 (fun sb term slot -> match term with
          | Lin (1,1,x) when var_sort x = var_sort slot &&
                             VarSet.mem x bound && not (VarMap.mem x sb) ->
            VarMap.add x slot sb
          | _ -> sb) VarMap.empty terms slots in
      let matches = List.fold_left2 (fun phi term slot ->
          let term = hvsubst_term aliases term in
          if term=v slot then phi else eq term (v slot) :: phi) [] terms slots in
      NumLogic.project_exists ?max_rows
        ~vars:(VarSet.diff bound (varmap_domain aliases))
        (matches @ List.map (hvsubst_atom aliases) phi) in
    let inferred_terms,written_terms = List.split positions in
    let same_inputs = List.map2 (fun slot (_,term) -> eq (v slot) term) input_slots inputs in
    let inside value = function
      | At_least lo -> [Leq (lo,value,loc)]
      | At_most hi -> [Leq (value,hi,loc)]
      | Between (lo,hi) -> [Leq (lo,value,loc); Leq (value,hi,loc)] in
    let point_integer_band = function
      | Between (Cst (lo, 1), Cst (hi, 1)) -> lo = hi
      | _ -> false in
    let test_premises csts =
      List.map2 (fun (_, term) c -> eq term c) inputs csts @ decl @ same_inputs in
    let zero = Cst (0,1) in
    (* The rational premise can have points even when its integer indices
       leave no admitted input. A sampling miss leaves the proof open. *)
    let admitted_input pre =
      try Option.is_some (NumQuery.constant_witness ~max_rows ~integer:true zero pre loc)
      with NumLogic.Projection_limit _ | NumLogic.Nonlinear_elimination -> false in
    let inhabits_arm = inhabits_arm (inhabited_types ()) in
    let calls = lazy (concrete_test_calls name written tests) in
    let witnesses_arm constructors (csts,args) =
      List.length csts = List.length inputs && List.for_all (matches_arm args) constructors in
    match inferred with
    | None ->
      let calls = Lazy.force calls in
      let band_sets = unconditional_call_bands ~direct:true name written body
          |> List.filter (fun (_,_,bands) -> not (List.for_all point_integer_band bands)) in
      if calls = [] || band_sets = [] then Unavailable else
      (* Pin the payload before projecting private witnesses. *)
      let result = match value with
        | Lin (1,1,r) when var_sort r = Int_sort && VarSet.mem r witnesses -> r
        | _ -> raise Not_found in
      let witnesses = VarSet.inter (VarSet.remove result witnesses) (fvs_formula post) in
      if VarSet.exists (fun v -> var_sort v <> Num_sort) witnesses then Unavailable else
      let written_cells = domain ~max_rows bound written_terms decl in
      let impossible = [Leq (Cst (1,1),zero,loc)] in
      let refutes constructors bands ((csts,_) as call) =
        witnesses_arm constructors call &&
        try
          let observed = List.map2 (fun (_,term) c -> term,c) inputs csts in
          let at_input = function Cst _ as t -> t | t -> List.assoc t observed in
          let alternatives = List.map (fun band -> inside value (map_band at_input band) @ post) bands in
          let pre = test_premises csts in
          admitted_input pre &&
          let admitted = concat_map (fun cell ->
              let facts = pre @ cell in
              let hidden = VarSet.diff (fvs_formula facts) keys in
              NumLogic.project_exists ~max_rows ~vars:hidden facts) written_cells in
          let points = NumQuery.bounded_integer_points ~max_rows ~max_points:32 value
              (concat_map (fun facts -> List.map (fun alt -> facts @ alt) alternatives) admitted) loc in
          let guarded = concat_map (fun p ->
              let sb = VarMap.singleton result (p,loc) in
              concat_map (fun alt -> NumLogic.project_exists ~max_rows ~vars:witnesses
                  (NumLogic.subst_num_formula sb alt)) alternatives) points in
          admitted <> [] && List.for_all (fun facts ->
              let openings = List.filter_map (fun cell ->
                  match NumLogic.satisfiable ~max_rows (facts @ cell) with
                  | Left _ -> None
                  | Right state -> Some (NumLogic.formula_of_state state,impossible)) guarded in
              not (NumQuery.conditional_satisfiable ~max_rows facts openings)) admitted
        with Not_found | NumLogic.Projection_limit _ | NumLogic.Nonlinear_elimination -> false in
      (match List.find_opt (fun (constructors,_,bands) ->
           List.exists (refutes constructors bands) calls) band_sets with
       | Some (_,call,_) -> ignore (enabled Strategy.exclude_bands); Refuted call
       | None -> Unavailable)
    | Some (bands,(inferred_bound,actual,_)) ->
      let actual = numeric_admission actual in
      let written_cells = domain bound written_terms decl in
      let actual_cells = domain inferred_bound inferred_terms actual in
      let cells = concat_map (fun a -> List.map (fun b -> a @ b) written_cells) actual_cells in
      let original = List.map (fun (a,b) -> eq a b) positions @ actual @ decl in
      (* One typing of the call must exclude every band. For each admitted
         input there must be one key, of the inputs alone, at which no
         result the package admits lies in any band:
           ∀x. F(x) → ∃k. adm(x,k) ∧ ∀r,w. post(k,r,w) → r ∉ ∪B.
         The result is therefore a witness under the key, never an
         observation fixed before it (#38). *)
      ignore (NumLogic.satisfiable_exn original);
      let alternatives = List.map (fun band -> inside value band @ post) bands in
      if alternatives = [] then Unavailable else
      match NumQuery.common_result_check ~max_rows:!GuardBudget.search_max_rows ~alternatives
          ~keys ~witnesses ~admissions:cells ~post:[] (original @ same_inputs) with
      | NumQuery.Covered -> Admitted
      | NumQuery.Uncovered _ ->
        (* A point pins the payload. Only sort-preserving definitions can
           eliminate further private integer witnesses for a refusal. *)
        let guarded = List.map (function
            | Between (Cst (lo,1), Cst (hi,1)) when lo = hi ->
              let facts = eq value (Cst (lo,1)) :: post in
              let keep = VarSet.diff (fvs_formula facts) witnesses in
              (try
                 let _,_,residual = NumLogic.separate_subst empty_q ~keep ~apply:true facts in
                 let remaining = VarSet.inter witnesses (fvs_formula residual) in
                 if VarSet.exists (fun v -> var_sort v = Int_sort) remaining then raise Not_found;
                 residual
               with Terms.Contradiction _ -> [Leq (Cst (1,1),zero,loc)])
            | _ -> raise Not_found) bands in
        (* A tentative typing cannot serve as a premise for a refusal. *)
        let slot_vars = vars_of_list slots in
        let domain_refuted constructors =
          if not (List.for_all inhabits_arm constructors) then false else
          let base_cells = base_return_cells ~gamma ~name ~written ~body ~tag
              ~align ~eq ~same_inputs ~inhabits_arm ~value ~post ~slot_vars in
          let necessary_cells = List.fold_left (fun cur base ->
              concat_map (fun a -> List.map (fun b -> a @ b) base) cur)
              written_cells base_cells in
          let saw_admitted = ref false in
          let all_refuted = List.for_all (fun cell ->
              let fresh_out = List.fold_left (fun sb slot ->
                  VarMap.add slot (freshen_var slot) sb) VarMap.empty output_slots in
              let outer_cell = List.map (hvsubst_atom fresh_out) cell in
              let outer_pre = outer_cell @ decl @ same_inputs in
              match NumLogic.satisfiable outer_pre with
              | Left _ -> true
              | Right _ ->
                if not !saw_admitted then saw_admitted := admitted_input outer_pre;
                match NumQuery.common_result_check ~max_rows:!GuardBudget.search_max_rows
                    ~alternatives:guarded
                    ~keys ~witnesses ~admissions:necessary_cells ~post:[] outer_pre with
                | NumQuery.Uncovered { exact = true; none_covered = true } -> true
                | _ -> false) necessary_cells in
          !saw_admitted && all_refuted in
        let test_refuted constructors =
          List.exists (fun ((csts,_) as call) ->
              witnesses_arm constructors call &&
              let test_pre = test_premises csts in
              admitted_input test_pre &&
              match NumQuery.common_result_check ~max_rows:!GuardBudget.search_max_rows
                  ~alternatives:guarded
                  ~keys ~witnesses ~admissions:written_cells ~post:[] test_pre with
              | NumQuery.Uncovered { exact = true; none_covered = true } -> true
              | _ -> false) (Lazy.force calls) in
        match List.find_opt (fun (constructors,_,found) ->
            List.for_all (fun band -> List.mem band found) bands &&
            (test_refuted constructors || domain_refuted constructors))
            (unconditional_call_bands name written body) with
        | Some (_,call,_) -> Refuted call
        | None -> Unavailable
  with Not_found | Terms.Contradiction _ | NumLogic.Projection_limit _ | NumLogic.Nonlinear_elimination -> Unavailable
     | NumDefs.Coefficient_overflow _ -> Unavailable

let convert_val_constr docu name vs phi args c_n c_args lc =
  NumDefs.locate_size_limit (cns_str name) lc @@ fun () ->
  (* Solving the guard's equations scales coefficients, also those of a
     package in a field, which the printer opens with its arguments (#974). *)
  try
    let sb, phi = constructor_subst ~loc:lc ~apply:true vs phi in
    let args = List.map (subst_typ sb) args in
    let c_args = List.map
        (fun v -> try fst (VarMap.find v sb) with Not_found -> TVar v)
        c_args in
    let vs = VarSet.inter (vars_of_list vs)
        (fvs_formula
           (Eqty (TCons (tuple, args),
                  TCons (tuple, c_args), dummy_loc) :: phi)) in
    let item = IValConstr (docu, name, VarSet.elements vs, phi,
                           args, c_n, c_args, Written, lc) in
    ignore (Format.asprintf "%a" pr_sig_item item);
    item
  with NumDefs.Coefficient_overflow _ ->
    raise (Report_toplevel
             ("a number exceeds the source coefficient range in the definition of "
              ^ cns_str name, Some lc))

let program_declarations (prog : program) =
  LatticeDefs.with_lattice LatticeDefs.empty_poset @@ fun () ->
  List.filter_map (function
      | _, OrderDecl (docu, chains, lc) -> Some (IOrderDecl (docu, chains, lc))
      | _, LatticeDecl (_, chains, lc) ->
        (match LatticeDefs.extend_poset (LatticeDefs.current_lattice ()) chains with
         | Ok p -> LatticeDefs.set_lattice p
         | Error msg -> raise (Report_toplevel (msg, Some lc)));
        (* Lattice declarations are incremental and emitted in source order by
           [infer_one], so [Checker.open_session] starts from the empty lattice
           and commits each [ILatticeDecl] at its declaration point. *)
        None
      | _, TypConstr (docu, n, sorts, inv, lc) -> Some (ITypConstr (docu, n, sorts, inv, lc))
      | _, PrimTyp (docu, n, sorts, expansion, lc) ->
        Some (IPrimTyp (docu, n, sorts, expansion, lc))
      | _, ValConstr (docu, name, vs, phi, args, c_n, c_args, lc) ->
        Some (convert_val_constr docu name vs phi args c_n c_args lc)
      | _ -> None) prog

let written_result_is_package defsig =
  match defsig with
  | Some { scheme = (_, _, ty); _ } ->
    (match return_type ty with TCons (Extype _, _) -> true | _ -> false)
  | None -> false

type item_context = {
  source : (int * Defs.loc) list * Terms.struct_item;
  remaining : program;
  gamma : (string * Terms.typ_scheme) list;
  reusable_cycle_schemes : Terms.typ_scheme list;
  enabled : Strategy.t -> bool;
  peek_enabled : Strategy.t -> bool;
  check_guards : bool;
  value_families : (Terms.cns_name * (Defs.sort list * (int option * int option) list)) list Lazy.t;
  rigid_without_chi : bool;
}

type problem = {
  ctx : item_context;
  expr : Terms.uexpr;
  tests : Terms.uexpr list;
  fits : NumDefs.fits;
  lets : NumDefs.search_mode;
  functions : NumDefs.search_mode;
  indices : NumDefs.search_mode;
  bounds : guard_bounds;
  assertion_goals : assertion_goals;
  calls : call_policy;
  value_patterns :
    (Terms.pat * (Terms.cns_name * Defs.sort list * (int option * int option) list)) list;
  contract : (Terms.formula * Terms.typ) option;
  guard_budget : GuardBudget.guard_search_budget Lazy.t option;
}

type answer =
  | Direct of Proposer.finished_candidate * Contract.item_solved
  | Solved_letrec of {
      packages : (int * Defs.loc) list;
      scheme : Terms.typ_scheme Lazy.t;
      used_combined : bool;
      finished : (Proposer.finished_candidate * Contract.item_solved) Lazy.t;
      holes : Holes.report list Lazy.t;
      (** Forced only for the candidate selected (#432). *)
    }
  | Solved_letval of {
      finish : unit -> Proposer.finished_candidate *
                       Holes.report list Lazy.t *
                       Contract.item_solved;
    }

let problem_source p = p.ctx.source
let problem_remaining p = p.ctx.remaining
let problem_gamma p = p.ctx.gamma
let problem_reusable_cycles p = p.ctx.reusable_cycle_schemes
let problem_enabled p s = p.ctx.enabled s
let problem_peek_enabled p s = p.ctx.peek_enabled s
let problem_value_bounds_computed p = Lazy.is_val p.ctx.value_families
let problem_rigid_without_chi p = p.ctx.rigid_without_chi
let problem_with_contract contract p = { p with contract }

let direct_answer ?(solved = Contract.empty_item_solved) fc = Direct (fc, solved)

let answer_packages = function
  | Solved_letrec r -> r.packages
  | Direct _ | Solved_letval _ -> []

let answer_scheme = function
  | Solved_letrec r -> Some (Lazy.force r.scheme)
  | Direct ({ bindings = [_, sch]; _ }, _) -> Some sch
  | Direct _ | Solved_letval _ -> None

(* The exceptions the pre-#24 [improve] caught (cf. [Proposer.is_search_failure]);
   a failed improvement keeps the incumbent. *)
let safe_scheme ans =
  try answer_scheme ans with
  | NoAnswer _ | Contradiction _ | Report_toplevel _
  | NumDefs.Projection_limit NumDefs.Expansion | NumDefs.Guard_search_limit _ -> None
  | NumDefs.Coefficient_overflow _ -> None

let answer_used_combined = function
  | Solved_letrec r -> r.used_combined
  | Direct _ | Solved_letval _ -> false

(* A toplevel [let] generalizes only a value (#261). A toplevel scheme is
   closed, so every variable left in the type of a non-value would be
   generalized. The error is not a search failure: no retry follows it. *)
let refuse_generalization loc (x, (_, _, ty)) =
  let vs = VarSet.elements (fvs_typ ty) in
  if vs <> [] then
    raise (Report_toplevel (non_value_generalized_msg x vs, Some loc))

(* The interface writes a package as its content, so no published type can
   mention a package that contains itself. A local definition, or a part that
   a pattern drops, can have such a package: the checker and the generated
   OCaml refer to it by name (#1289). *)
let refuse_recursive_package sch =
  Option.iter (fun i ->
      raise (Contradiction (Type_sort, recursive_package_msg, None,
                            List.assoc i !all_ex_types)))
    (recursive_package sch)

(* The proposer forces a solved answer after its leaf has returned. Give
   both stages the same range diagnostic before the proposer handles a
   failed candidate. *)
let with_numeric_range_error expr f =
  try f () with
  | NumDefs.Coefficient_overflow source ->
    raise (NoAnswer (Num_sort, NumDefs.located_range_error_msg source, None,
                     expr_loc expr))

let finish_with_meta = function
  | Direct (fc, solved) -> fc, lazy [], solved
  | Solved_letrec r ->
    let fc, solved = Lazy.force r.finished in
    fc, r.holes, solved
  | Solved_letval r -> r.finish ()

let finish_answer ans =
  let fc, _, _ = finish_with_meta ans in
  fc

let build_alias_candidate ?witness ?(reusable = false) docu pat y lc written loc x scheme =
  let uses = match witness with None -> [] | Some w -> [(y, lc), w] in
  let prov = if written <> None then Written else Inferred in
  Proposer.{
    bindings = [x, scheme];
    items = [ILetVal (docu, pat, Var (y, lc), scheme, [x, scheme],
                      { no_choices with uses }, prov, loc)];
    reusable_schemes = if reusable then [scheme] else [];
  }

let update_new_ex_types q new_ex_types _sb _sb_chi =
  let more_items = ref [] in
  List.iter
    (fun (ety_id, loc) ->
       let vs, phi, ty, ety_n, pvs =
         Hashtbl.find sigma (Extype ety_id) in
       let nice_sb, (vs, phi) =
         nice_ans ~fvs:(add_vars pvs (fvs_typ (TCons (tuple, ty)))) (vs, phi) in
       let pvs = List.map
           (fun v -> try VarMap.find v nice_sb with Not_found -> v)
           pvs in
       let ty = List.map (hvsubst_typ nice_sb) ty in
       let extydec =
         ITypConstr (None, ety_n, List.map var_sort pvs, None, loc) in
       let sb, phi =
         try separate_subst ~bvs:(vars_of_list vs) ~apply:true q phi
         with NumDefs.Coefficient_overflow _ ->
           (* Keep an already-writable existential constraint when inlining
              its equalities would overflow a min_int coefficient. *)
           VarMap.empty, phi in
       let ty = List.map (subst_typ sb) ty in
       let pvs = List.map
           (fun v -> try fst (VarMap.find v sb) with Not_found -> TVar v)
           pvs in
       let vs = VarSet.inter
           (VarSet.union (fvs_formula phi) (fvs_typ (TCons (tuple, ty @ pvs))))
           (vars_of_list vs) in
       let extydef = IValConstr
           (None, ety_n, VarSet.elements vs, phi, ty, ety_n, pvs, Inferred, loc) in
       more_items := extydec :: extydef :: !more_items)
    new_ex_types;
  !more_items

(* Whether another attempt can follow [fail]. *)
let retryable fail =
  fail.Proposer.refuted
  || (match fail.exn with NoAnswer _ | Contradiction _ -> true | _ -> false)

type returned = {
  value : uexpr;
  is_needed : bool;  (* Otherwise its number is bound to the type. *)
  direct : bool;  (* Not the value of an arm of a nested [match]. *)
}

(* The arms of the innermost [function], [match] or [if] of which two or more
   return one of the numbers in [clash], with what each of them returns. The
   contradiction needs these numbers, so no single type fits them.

   A place counts only if it is the value of the arm. A call does not count,
   because its place also stands for what the function asks of its arguments. A
   variable can have any type, so one of the arms has to compute a number.

   All direct values of the arms have one type. If one of them clashes with the
   number bound to its type, the bound number is that of the direct value that
   gives it. Elsewhere, a bound number can belong to another type. *)
let rec arms_returning clash e =
  let rec returned ~direct = function
    | Letin (_, _, _, e, _) | Letrec (_, _, _, _, e, _)
    | AssertLeq (_, _, e, _) | AssertEqty (_, _, e, _) -> returned ~direct e
    | App (Lam (_, arms, _), _, _) -> List.concat_map (of_arm ~direct:false) arms
    | Num _ | Var _ | NumAdd _ | NumCoef _ as value ->
      let is_needed = List.mem (span value) clash.needed in
      if is_needed || direct && List.mem (span value) clash.bound
      then [{value; is_needed; direct}] else []
    | _ -> []
  and of_arm ~direct (_, _, body) = returned ~direct body
  and span e = let loc = expr_loc e in loc.beg_pos, loc.end_pos in
  let inner = ref None in
  let visit e =
    if !inner = None then inner := arms_returning clash e;
    e in
  ignore (map_subexprs visit e);
  match !inner, e with
  | None, Lam (_, arms, _) ->
    let arms = List.map (of_arm ~direct:true) arms in
    let type_clashes = List.exists (List.exists (fun r -> r.is_needed && r.direct)) arms in
    let found = List.filter ((<>) []) (List.map
        (List.filter (fun r -> r.is_needed || type_clashes)) arms) in
    let values = List.map (fun r -> r.value) (List.concat found) in
    let places = List.sort_uniq compare (List.map (fun e ->
        span e, match e with Num (n, _) -> Some n | _ -> None) values) in
    if List.compare_length_with found 2 >= 0 && List.compare_length_with places 2 >= 0
       && List.exists (function Var _ -> false | _ -> true) values
    then Some places else None
  | inner, _ -> inner

let different_numbers_msg =
  "The arms return different numbers. \
   Write efunction, ematch or eif for a type that covers them all"

let clash_msg = "The numeric requirements contradict each other"

(* Words a refusal for which the search proved that no answer exists. No arm is
   at fault, so the error covers those that disagree. When they cannot be named,
   the error still does not speak of dead code (#1478). *)
let explain_clash e exn =
  let named loc =
    match Option.bind loc.clash (fun clash -> arms_returning clash e) with
    | None -> None
    | Some places ->
      let reasons = List.map (fun (place, number) ->
          place, match number with
          | Some n -> Printf.sprintf "This arm returns %d." n
          | None -> "This arm returns this number.") places in
      let both = List.fold_left (fun loc ((beg_pos, end_pos), _) ->
          loc_union loc (make_loc beg_pos end_pos)) dummy_loc places in
      Some {loc with shown = Some {both with reasons}} in
  match exn with
  | Contradiction (Num_sort, msg, tys, loc)
    when msg = NumLogic.discarded_arm_msg && loc.clash <> None ->
    (match named loc with
     | Some loc -> Contradiction (Num_sort, different_numbers_msg, tys, loc)
     | None -> Contradiction (Num_sort, clash_msg, tys, loc))
  | NoAnswer (Num_sort, msg, tys, loc)
    when msg = NumLogic.abduction_failed_msg ->
    (match named loc with
     | Some loc -> NoAnswer (Num_sort, different_numbers_msg, tys, loc)
     | None -> exn)
  | _ -> exn

(* Layers 1..5 shared by named bindings ([LetRecVal], [LetVal (PVar _)]) and
   general pattern bindings ([LetVal (p, ...)]). *)
let solve_item_layers ~propose_call ~refutation ~admitted ?(refute_call = fun _ -> None) () =
  let exception Key_refuted of loc in
  let open Proposer in
  (* Layer 1: assertion goals (Collect_assertion_goals -> Check_assertion_goals
     subsets), gated by [Strategy.guard_erasure].
     Peek before collecting so items without an opened-package guarded assert
     or an intervening guard budget leave [guard_erasure] unreached. Budget
     interventions are marked by [run_solver] as the budgeted solve exits,
     before [Proposer.check_found] can raise [Undecided_stop]. *)
  let layer1 =
    make_layer [
        {
          switch = None;
          ask = Instead (fun p ->
              if not p.ctx.check_guards || not (p.ctx.peek_enabled Strategy.guard_erasure)
              then None
              else Some (fun () ->
                  let pending = ref [] in
                  Problem ({ p with assertion_goals = Collect_assertion_goals (pending, p.bounds) }, function
                      | Ok ans -> Keep ans
                      | Error ({ exn = (NoAnswer (_, msg, _, _) | Contradiction (_, msg, _, _)); _ } as original)
                        when msg <> "Answers do not converge" ->
                        let observed_before = match p.bounds with
                          | Observe_comparisons seen | Prove_complements (seen, _) -> !seen
                          | Probe_boundaries _ -> false in
                        let proposals = List.fold_right (fun (arm, check) rest ->
                            match check () with
                            | Check_with_postconditions i -> (arm, i) :: rest
                            | No_assertion_goal -> rest) !pending [] in
                        let observed_after = match p.bounds with
                          | Observe_comparisons seen | Prove_complements (seen, _) -> !seen
                          | Probe_boundaries _ -> false in
                        if (not observed_before && observed_after) || proposals <> [] then
                          ignore (p.ctx.enabled Strategy.guard_erasure);
                        let unresolved = List.map fst proposals in
                        (match p.bounds with
                         | Prove_complements (_, bands) | Probe_boundaries bands ->
                           bands := unique_sorted (map_some guard_band unresolved @ !bands)
                         | _ -> ());
                        let choices = match unresolved with
                          | [] -> []
                          | [_] -> [unresolved]
                          | _ -> unresolved :: List.map (fun guard -> [guard]) unresolved in
                        let rec retry = function
                          | [] -> Fail original
                          | checked :: rest ->
                            let comparisons = map_some (fun arm -> match List.assq arm proposals with
                                | Some i -> Some (arm, i) | None -> None) checked in
                            let repeated = match p.bounds with
                              | Observe_comparisons _ -> false
                              | Prove_complements _ -> comparisons = []
                              | Probe_boundaries _ ->
                                comparisons = [] &&
                                not (List.exists (function _, _, AssertFalse _ -> true | _ -> false) checked) in
                            if repeated then retry rest
                            else
                              Problem ({ p with assertion_goals = Check_assertion_goals (checked, comparisons) }, function
                                  | Ok ans -> Keep ans
                                  | Error { exn = (NoAnswer (_, _, _, loc) | Contradiction (_, _, _, loc)); _ } ->
                                    let keep = List.filter (fun (_, _, e) -> not (same_loc (expr_loc e) loc)) checked in
                                    if List.length keep > 1 && List.length keep < List.length checked
                                    then retry (keep :: rest) else retry rest
                                  | Error { refuted = true; _ } ->
                                    retry rest
                                  | Error e -> Fail e) in
                        retry choices
                      | Error original -> Fail original)));
        };
      ] in
  (* Layer 2: source rewrites chained via [fail.last]. Compute each pure AST
     rewrite before returning [Some thunk] so [Proposer] marks the switch
     reached only when a rewrite applies. *)
  let rewrite_retry ~fail rewrite ~on_error =
    match rewrite fail.last.expr fail.last.tests with
    | None -> None
    | Some (e', tests') ->
      Some (fun () ->
          let p' = { fail.last with expr = e'; tests = tests' } in
          Problem (p', function
              | Ok ans -> Keep ans
              | Error retry_fail -> on_error p' retry_fail)) in
  let layer2 =
    make_layer [
      {
        switch = Some Strategy.branch_packages;
        ask = On_failure (fun _p fail ->
            (* Also after an attempt that did not converge: [affine_quarters]
               gets its type this way (#1471). *)
            if retryable fail then
              rewrite_retry ~fail branch_packages ~on_error:(fun p' retry_fail ->
                  Fail { (prefer_unreachable ~fail retry_fail) with last = p' })
            else None);
      };
      {
        switch = Some Strategy.name_consumed_matches;
        ask = On_failure (fun _p fail ->
            if retryable fail then
              rewrite_retry ~fail name_consumed_matches ~on_error:(fun _p' retry_fail ->
                  Fail (prefer_unreachable ~fail retry_fail))
            else None);
      };
    ] in
  (* Layer 3: affine_retry, fresh Observe unless already Recover from joint_retry. *)
  let layer3 =
    make_layer
      ~on_enter:(fun p ->
          match p.fits.affine with
          | NumDefs.Ordinary ->
            { p with fits = { p.fits with affine = NumDefs.Observe (ref NumDefs.Unseen) } }
          | NumDefs.Observe _ | NumDefs.Recover -> p)
      [
        {
          switch = Some Strategy.affine_retry;
          ask = On_failure (fun p fail ->
              match p.fits.affine with
              | NumDefs.Observe seen when !seen <> NumDefs.Unseen && retryable fail
                                   && (not fail.refuted || !seen = NumDefs.Possible) ->
                Some (fun () ->
                    Problem ({ p with fits = { p.fits with affine = NumDefs.Recover } },
                             function
                             | Ok ans -> Keep ans
                             | Error retry_fail -> Fail (prefer_unreachable ~fail retry_fail)))
              | _ -> None);
        };
      ] in
  (* Layer 4: comparison proofs, boundary probes, and call-typing proposals. *)
  let layer4 =
    make_layer
      ~on_enter:(fun p ->
          match p.bounds with
          | Observe_comparisons _ -> { p with bounds = Observe_comparisons (ref false) }
          | _ -> p)
      [
        {
          switch = None;
          ask = On_failure (fun p fail ->
              match fail.exn with
              | NoAnswer _ | Contradiction _ ->
                Some (fun () ->
                    match Lazy.force refutation with
                    | Some call -> Refuse (Key_refuted call)
                    | None -> match p.bounds with
                      | Observe_comparisons seen when !seen ->
                        let ambiguous = ref false and bands = ref [] in
                        let try_proposals () =
                          let rec try_keys candidates groups =
                            match candidates, groups with
                            | [], [] -> Fail fail
                            | [], (strat, next) :: rest ->
                              let next_cands =
                                if not (p.ctx.peek_enabled strat) then []
                                else
                                  match next () with
                                  | [] -> []
                                  | cands ->
                                    ignore (p.ctx.enabled strat);
                                    cands in
                              try_keys next_cands rest
                            | call_constraints :: rest, _ ->
                              let p' = { p with calls = call_constraints;
                                                bounds = Observe_comparisons (ref false) } in
                              Tentative (p', function
                                  | Error _ ->
                                    (match refute_call call_constraints with
                                     | Some call -> Refuse (Key_refuted call)
                                     | None -> try_keys rest groups)
                                  | Ok ans ->
                                    match admitted call_constraints (found_value ans) with
                                    | Admitted -> Check_or (ans, fun _ -> try_keys rest groups)
                                    | Unavailable -> try_keys rest groups
                                    | Refuted call -> Refuse (Key_refuted call)) in
                          try_keys [] (propose_call !bands) in
                        let after_complement () =
                          if not (!ambiguous && p.ctx.enabled Strategy.boundary_probes) then
                            try_proposals ()
                          else
                            Problem ({ p with bounds = Probe_boundaries bands }, function
                                | Ok ans -> Keep ans
                                | Error { exn = (NoAnswer _ | Contradiction _); _ } ->
                                  try_proposals ()
                                | Error e -> Fail e) in
                        if p.ctx.enabled Strategy.complement_proofs then
                          Problem ({ p with bounds = Prove_complements (ambiguous, bands) }, function
                              | Ok ans -> Keep ans
                              | Error { exn = (NoAnswer _ | Contradiction _); _ } ->
                                after_complement ()
                              | Error e -> Fail e)
                        else
                          after_complement ()
                      | _ -> Nothing)
              | _ -> None);
        };
      ] in
  (* Layer 5: joint_retry + solve_item boundary for Key_refuted and Guard_search_limit. *)
  let layer5 =
    make_layer
      ~on_enter:(fun p ->
          match p.fits.joint with
          | NumDefs.Ordinary ->
            { p with fits = { p.fits with joint = NumDefs.Observe (ref NumDefs.Unseen) } }
          | NumDefs.Observe _ | NumDefs.Recover -> p)
      ~on_escape:(fun p exn ->
          match exn with
          | Key_refuted call ->
            Defs.clear_solver_flags ();
            Some { exn = unavailable_key ~call p.expr;
                   flags = Defs.empty_solver_flags;
                   last = p;
                   refuted = false }
          | NumDefs.Guard_search_limit _ ->
            Defs.clear_num_abd_flags ();
            let saved = Defs.save_solver_flags () in
            (match Lazy.force refutation with
            | Some call ->
              Defs.clear_solver_flags ();
              Some { exn = unavailable_key ~call p.expr;
                     flags = Defs.empty_solver_flags;
                     last = p;
                     refuted = false }
            | None ->
              Defs.restore_solver_flags saved;
              None)
          | _ -> None)
      [
        {
          switch = Some Strategy.joint_retry;
          ask = On_failure (fun p fail ->
              match p.fits.joint with
              | NumDefs.Observe seen when !seen <> NumDefs.Unseen && retryable fail ->
                Some (fun () ->
                    Problem ({ p with fits = { p.fits with joint = NumDefs.Recover;
                                                           affine = NumDefs.Recover } },
                             function
                             | Ok ans -> Keep ans
                             | Error retry_fail -> Fail (prefer_unreachable ~fail retry_fail)))
              | _ -> None);
        };
      ] in
  [layer1; layer2; layer3; layer4; layer5]

(* Derive single-term order witnesses and lattice-term witnesses at [Var] and
   [Cons] use sites and at local [Letrec] definition sites from solved typing
   equations and instantiation maps, so the checker can discharge them without
   bare SMT existentials. Order and lattice witnesses at the same [(key, loc)]
   site are merged into one [(ws, refs)] record under [uses] or [definitions].

   How it works:
   - Generates exact typing constraints and instantiation maps over the solved
     annotated item ([e] and [tests]) against the same published schemes,
     normalized [IValConstr] constructors (via [Terms.constructor_parameters]),
     guarded clauses, local [Letrec] inhabitation obligations, and package
     openings ([elim_extypes], [pkg_ws]) that [Checker.gen] checks.
   - Runs one-point unification per existential scope (mirroring
     [Checker.simplify]), prunes unreachable numeric guard arms via bounded
     [NumLogic.satisfiable_sorted], propagates child constraints on outer
     existentials across [Letin]/[Lam]/[Letrec] scopes, and solves connected
     components of surviving [Order_sort] and [Lattice_sort] variables jointly
     via [OrderLogic.find_witness] and [SearchConfig.find_lattice_witness].
   - With [bound = (p, schs, loc)], also witnesses the instance of [scheme]
     that gives each variable of a toplevel pattern [p] its scheme, as
     [Checker.bound_schemes] asks.
   - Emits only references accepted by [Checker.resolve_refs]: [WScope] for
     variables in [st.ren], [WOpened] for the bindings of enclosing package
     openings and match arms, and [WScheme] for unwitnessed parameters of a
     single-owner use site.

   Boundary (fail closed and loud):
   - Witnessing [Checker]'s private [constructor_parameters] variable for a
     discarded constructor with a compound result index is outside [uses].
   - When no term over legal references and constants satisfies the constraints
     (or [OrderLogic.find_witness]/[SearchConfig.find_lattice_witness] returns [None]), no
     witness is emitted and [Checker] rejects with
     [Checker.Rejected { refuted = true; _ }]. *)
let program_has_index_sorts (prog : program) =
  let is_idx s = s = Order_sort || s = Lattice_sort in
  let has_idx_var vs = VarSet.exists (fun v -> is_idx (var_sort v)) vs in
  let rec has_idx_typ = function
    | TVar v -> is_idx (var_sort v)
    | Alien (Order_term _ | Lattice_term _) -> true
    | Alien (Num_term _) -> false
    | Fun (a, b) -> has_idx_typ a || has_idx_typ b
    | TCons (_, args) -> List.exists has_idx_typ args in
  let has_idx_atom = function
    | Terms.A (Order_atom _ | Lattice_atom _) -> true
    | Eqty (t1, t2, _) | PredVarB (_, t1, t2, _) | RetType (t1, t2, _) ->
      has_idx_typ t1 || has_idx_typ t2
    | PredVarU (_, t, _) | NotEx (t, _) -> has_idx_typ t
    | Terms.A (Num_atom _) | CFalse _ -> false in
  let has_idx_sch (vs, phi, ty) =
    List.exists (fun v -> is_idx (var_sort v)) vs
    || List.exists has_idx_atom phi
    || has_idx_typ ty in
  let rec has_idx_expr = function
    | Letrec (_, Some { scheme = sch; _ }, _, e1, e2, _) ->
      has_idx_sch sch || has_idx_expr e1 || has_idx_expr e2
    | Letrec (_, None, _, e1, e2, _) | Letin (_, _, e1, e2, _)
    | App (e1, e2, _) | NumAdd (e1, e2, _) ->
      has_idx_expr e1 || has_idx_expr e2
    | AssertLeq (e1, e2, e3, _) | AssertEqty (e1, e2, e3, _) ->
      has_idx_expr e1 || has_idx_expr e2 || has_idx_expr e3
    | Cons (_, es, _) -> List.exists has_idx_expr es
    | NumCoef (_, e, _) | RuntimeFailure (e, _) -> has_idx_expr e
    | Lam (_, cls, _) | ExLam (_, cls, _) ->
      List.exists (fun (_, gs, b) ->
          List.exists (fun (a, c) -> has_idx_expr a || has_idx_expr c) gs
          || has_idx_expr b) cls
    | Var _ | Num _ | String _ | AssertFalse _ | Hole _ -> false in
  List.exists (fun (_, item) ->
      match item with
      | OrderDecl _ | LatticeDecl _ -> true
      | TypConstr (_, _, sorts, _, _) | PrimTyp (_, _, sorts, _, _) ->
        List.exists is_idx sorts
      | ValConstr (_, _, vs, phi, args, _, c_args, _) ->
        List.exists (fun v -> is_idx (var_sort v)) vs
        || has_idx_var (vars_of_list c_args)
        || List.exists has_idx_atom phi
        || List.exists has_idx_typ args
      | PrimVal (_, _, sch, _, _) -> has_idx_sch sch
      | LetVal (_, _, e, sch_opt, _) ->
        Option.fold ~none:false ~some:(fun w -> has_idx_sch w.scheme) sch_opt || has_idx_expr e
      | LetRecVal (_, _, e, sch_opt, tests, _) ->
        Option.fold ~none:false ~some:(fun w -> has_idx_sch w.scheme) sch_opt
        || has_idx_expr e || List.exists has_idx_expr tests) prog

type witness_site_kind =
  | Use_site
  | Def_site

type witness_site = {
  ws_id : int;
  ws_kind : witness_site_kind;
  ws_key : string;
  ws_loc : loc;
  ws_orig_vs : var_name list;
  ws_orig_params : VarSet.t;
  ws_inst_sb : hvsubst;
  ws_phi : formula;
}

type witness_env_entry =
  | WMono of typ
  | WPoly of typ_scheme

type witness_formula =
  | WAtoms of formula
  | WConj of witness_formula list
  | WEx of var_name list * witness_site list * witness_formula
  | WAll of var_name list * formula * (pat * (string * typ) list) option * witness_formula
  | WScope_frame of var_name VarMap.t * witness_formula

let solved_index_witnesses ~typ_sorts ~cns_table ~extra_items ~gamma
    ~elim_extypes ~pkg_ws ~scheme ~e ?(tests = []) ?bound ?on_guarded_trial () =
  let extra_sorts = Hashtbl.create 4 and extra_cns = Hashtbl.create 4 in
  List.iter (function
      | ITypConstr (_, n, sorts, _, _) | IPrimTyp (_, n, sorts, _, _) ->
        Hashtbl.replace extra_sorts n sorts
      | IValConstr (_, name, vs, phi, args, c_n, c_args, _, _) ->
        Hashtbl.replace extra_cns name (vs, phi, args, c_n, c_args)
      | _ -> ()) extra_items;
  let lookup_sorts n =
    match Hashtbl.find_opt extra_sorts n with
    | Some _ as s -> s
    | None -> Hashtbl.find_opt typ_sorts n in
  let find_cns_raw k =
    match Hashtbl.find_opt extra_cns k with
    | Some _ as c -> c
    | None -> Hashtbl.find_opt cns_table k in
  let fresh_id = ref 0 in
  let fresh sort =
    incr fresh_id;
    VNam (sort, "_iw" ^ string_of_int !fresh_id) in
  let next_site_id = ref 0 in
  let fresh_site_id () = incr next_site_id; !next_site_id in
  let renaming vs =
    let ws = List.map (fun v -> fresh (var_sort v)) vs in
    ws, varmap_of_assoc (List.combine vs ws) in
  let close (vs, phi, ty) = closed_vars vs phi [ty], phi, ty in
  let is_idx_sort s = s = Order_sort || s = Lattice_sort in
  let scheme_has_idx (vs, _, _) =
    List.exists (fun v -> is_idx_sort (var_sort v)) vs in
  let typ_of_order = function
    | OrderDefs.OVar v -> TVar v
    | t -> Alien (Order_term t) in
  let typ_of_lattice = function
    | LatticeDefs.LVar v -> TVar v
    | t -> Alien (Lattice_term t) in
  let cns_cache = Hashtbl.create 16 in
  let lookup_cns k loc =
    match Hashtbl.find_opt cns_cache k with
    | Some entry -> Some entry
    | None ->
      match find_cns_raw k with
      | None -> None
      | Some (vs, phi, args, c_n, c_args) ->
        let orig_vs = closed_vars vs phi (args @ c_args) in
        let ps, eqs = constructor_parameters lookup_sorts fresh c_n c_args loc in
        let params = List.map (fun v -> TVar v) ps in
        let all_vs = closed_vars vs phi (args @ c_args @ params) in
        let orig_params = fvs_typs (params @ args) in
        let entry = all_vs, orig_vs, orig_params, eqs @ phi, args, c_n, params in
        Hashtbl.replace cns_cache k entry;
        Some entry in
  let resolve_pkg_refs ren opened_envs refs =
    try
      Some (List.fold_left (fun sb (ph, r) ->
          let v = match r with
            | WScope v -> VarMap.find_opt v ren
            | WOpened (p, x, path) ->
              (match List.assq_opt p opened_envs with
               | None -> None
               | Some penv ->
                 Option.bind (List.assoc_opt x penv) (fun ty -> var_at_path ty path))
            | WScheme _ -> None in
          match v with
          | Some v when var_sort v = var_sort ph -> VarMap.add ph v sb
          | _ -> raise Not_found) VarMap.empty refs)
    with Not_found -> None in
  let rec single_af = function
    | AssertFalse _ -> true
    | Letin (_, _, AssertFalse _, _, _) -> true
    | Lam (_, [_, _, e], _) -> single_af e
    | _ -> false in
  let rec pat_fits p t =
    match p with
    | Zero _ | One _ | PVar _ -> WConj []
    | PAnd (p1, p2, _) -> WConj [pat_fits p1 t; pat_fits p2 t]
    | PCons (CNam "Tuple", args, loc) ->
      let vs = List.map (fun _ -> fresh Type_sort) args in
      let tys = List.map (fun v -> TVar v) vs in
      WEx (vs, [], WConj (WAtoms [Eqty (TCons (tuple, tys), t, loc)]
                          :: List.map2 pat_fits args tys))
    | PCons (k, args, loc) ->
      (match lookup_cns k loc with
       | None -> WConj []
       | Some (all_vs, _, _, phi, argtys, c_n, c_args)
         when List.compare_lengths argtys args = 0 ->
         let ws, sb = renaming all_vs in
         let phi = hvsubst_formula sb phi in
         let argtys = List.map (hvsubst_typ sb) argtys in
         let c_args = List.map (hvsubst_typ sb) c_args in
         let avs = VarSet.inter (vars_of_list ws) (fvs_typs c_args) in
         let bvs = VarSet.diff (vars_of_list ws) avs in
         let inner = WAll (VarSet.elements bvs, phi, None,
                           WConj (List.map2 pat_fits args argtys)) in
         WEx (VarSet.elements avs, [],
              WConj [WAtoms [Eqty (TCons (c_n, c_args), t, loc)]; inner])
       | Some _ -> WConj []) in
  let rec pat_binds p t =
    match p with
    | Zero _ | One _ -> [], [], []
    | PVar (x, _) -> [], [], [x, t]
    | PAnd (p1, p2, _) ->
      let vs1, prem1, env1 = pat_binds p1 t
      and vs2, prem2, env2 = pat_binds p2 t in
      vs1 @ vs2, prem1 @ prem2, env1 @ env2
    | PCons (CNam "Tuple", args, loc) ->
      let vs = List.map (fun _ -> fresh Type_sort) args in
      let tys = List.map (fun v -> TVar v) vs in
      List.fold_left2 (fun (vs, prem, env) p t ->
          let vs', prem', env' = pat_binds p t in
          vs @ vs', prem @ prem', env @ env')
        (vs, [Eqty (TCons (tuple, tys), t, loc)], []) args tys
    | PCons (k, args, loc) ->
      (match lookup_cns k loc with
       | None -> [], [], []
       | Some (all_vs, _, _, phi, argtys, c_n, c_args)
         when List.compare_lengths argtys args = 0 ->
         let ws, sb = renaming all_vs in
         let phi = hvsubst_formula sb phi in
         let argtys = List.map (hvsubst_typ sb) argtys in
         let c_args = List.map (hvsubst_typ sb) c_args in
         List.fold_left2 (fun (vs, prem, env) p t ->
             let vs', prem', env' = pat_binds p t in
             vs @ vs', prem @ prem', env @ env')
           (ws, Eqty (TCons (c_n, c_args), t, loc) :: phi, []) args argtys
       | Some _ -> [], [], []) in
  let num_var v = TCons (integertype, [TVar v]) in
  let rec gen ren opened_envs env e t =
    match e with
    | Var (x, loc) ->
      (match List.assoc_opt x env with
       | None -> WConj []
       | Some (WMono ty) -> WAtoms [Eqty (ty, t, loc)]
       | Some (WPoly ((vs, phi, ty) as sch)) ->
         let ws, sb = renaming vs in
         let phi' = replace_loc loc (hvsubst_formula sb phi) in
         let ty' = hvsubst_typ sb ty in
         let sites =
           if scheme_has_idx sch then
             [{ ws_id = fresh_site_id (); ws_kind = Use_site; ws_key = x; ws_loc = loc;
                ws_orig_vs = vs;
                ws_orig_params = VarSet.inter (vars_of_list vs) (fvs_typ ty);
                ws_inst_sb = sb; ws_phi = phi' }]
           else [] in
         WEx (ws, sites, WAtoms (Eqty (ty', t, loc) :: phi')))
    | Num (i, loc) ->
      WAtoms [Eqty (TCons (integertype, [num (NumDefs.Cst (i, 1))]), t, loc)]
    | NumAdd (e1, e2, loc) ->
      let a1 = fresh Int_sort and a2 = fresh Int_sort in
      WEx ([a1; a2], [],
           WConj [gen ren opened_envs env e1 (num_var a1);
                  gen ren opened_envs env e2 (num_var a2);
                  WAtoms [Eqty (t, TCons (integertype, [Alien (Num_term NumDefs.(
                      Add [Lin (1, 1, a1); Lin (1, 1, a2)]))]), loc)]])
    | NumCoef (c, e1, loc) ->
      let a = fresh Int_sort in
      WEx ([a], [],
           WConj [gen ren opened_envs env e1 (num_var a);
                  WAtoms [Eqty (t, TCons (integertype, [Alien (Num_term NumDefs.(
                      Lin (c, 1, a)))]), loc)]])
    | String (_, loc) -> WAtoms [Eqty (ty_string, t, loc)]
    | Cons (CNam "Tuple", args, loc) ->
      let vs = List.map (fun _ -> fresh Type_sort) args in
      let tys = List.map (fun v -> TVar v) vs in
      WEx (vs, [], WConj (WAtoms [Eqty (t, TCons (tuple, tys), loc)]
                          :: List.map2 (gen ren opened_envs env) args tys))
    | Cons (k, args, loc) ->
      (match lookup_cns k loc with
       | None -> WConj []
       | Some (all_vs, orig_vs, orig_params, phi, argtys, c_n, c_args)
         when List.compare_lengths argtys args = 0 ->
         let ws, sb = renaming all_vs in
         let phi' = replace_loc loc (hvsubst_formula sb phi) in
         let argtys' = List.map (hvsubst_typ sb) argtys in
         let c_args' = List.map (hvsubst_typ sb) c_args in
         let has_idx = List.exists (fun v -> is_idx_sort (var_sort v)) orig_vs in
         let sites =
           if has_idx then
             [{ ws_id = fresh_site_id (); ws_kind = Use_site; ws_key = cns_str k; ws_loc = loc;
                ws_orig_vs = orig_vs;
                ws_orig_params = orig_params; ws_inst_sb = sb; ws_phi = phi' }]
           else [] in
         WEx (ws, sites,
              WConj (WAtoms (Eqty (TCons (c_n, c_args'), t, loc) :: phi')
                     :: List.map2 (gen ren opened_envs env) args argtys'))
       | Some _ -> WConj [])
    | App (e1, e2, _) ->
      let a = fresh Type_sort in
      WEx ([a], [],
           WConj [gen ren opened_envs env e1 (Fun (TVar a, t));
                  gen ren opened_envs env e2 (TVar a)])
    | Lam (_, cls, loc) | ExLam (_, cls, loc) ->
      let a1 = fresh Type_sort and a2 = fresh Type_sort in
      let t1 = TVar a1 and t2 = TVar a2 in
      WEx ([a1; a2], [],
           WConj (WAtoms [Eqty (Fun (t1, t2), t, loc)]
                  :: List.map (gen_clause ren opened_envs env t1 t2) cls))
    | AssertFalse _ | Hole _ -> WConj []
    | RuntimeFailure (e1, _) -> gen ren opened_envs env e1 ty_string
    | Letin (_, _, AssertFalse _, _, _) -> WConj []
    | Letin (_, _, (RuntimeFailure _ as e1), _, _) ->
      gen ren opened_envs env e1 t
    | AssertLeq (e1, e2, e3, _) ->
      let a1 = fresh Int_sort and a2 = fresh Int_sort in
      WEx ([a1; a2], [],
           WConj [gen ren opened_envs env e1 (num_var a1);
                  gen ren opened_envs env e2 (num_var a2);
                  gen ren opened_envs env e3 t])
    | AssertEqty (e1, e2, e3, loc) ->
      let a1 = fresh Type_sort and a2 = fresh Type_sort in
      WEx ([a1; a2], [],
           WConj [WAtoms [Eqty (TVar a1, TVar a2, loc)];
                  gen ren opened_envs env e1 (TVar a1);
                  gen ren opened_envs env e2 (TVar a2);
                  gen ren opened_envs env e3 t])
    | Letrec (_, (sch0, _, _), x, e1, e2, loc) ->
      let { lr_witnesses = witnesses; lr_witness_sb = witness_sb;
            lr_ren_e2 = ren_e2; lr_ren_def = ren_def;
            lr_sch = sch; lr_ws = ws; lr_phi_def = phi_def; lr_ty_def = ty_def } =
        letrec_bind ~renaming ren sch0 in
      let env' = (x, WPoly sch) :: env in
      let def_sites =
        let idx_orig_vs =
          VarMap.fold (fun orig_v _ acc ->
              if is_idx_sort (var_sort orig_v) then orig_v :: acc else acc)
            witness_sb [] in
        if idx_orig_vs = [] then []
        else
          [{ ws_id = fresh_site_id (); ws_kind = Def_site; ws_key = x; ws_loc = loc;
             ws_orig_vs = List.rev idx_orig_vs; ws_orig_params = VarSet.empty;
             ws_inst_sb = witness_sb; ws_phi = [] }] in
      (* Include a fresh copy of [sch]'s inhabitation obligation so any
         order or lattice witness introduced here satisfies [inhabited],
         including index equalities represented as [Eqty]. *)
      let inhab_wf =
        let sch_vs, sch_phi, _ = sch in
        let has_idx_phi = List.exists (function
            | Terms.A (Order_atom _ | Lattice_atom _) -> true
            | Eqty (t1, t2, _) ->
              (typ_is_order t1 && typ_is_order t2)
              || (typ_is_lattice t1 && typ_is_lattice t2)
            | _ -> false) sch_phi in
        if not has_idx_phi then []
        else
          let ws_inh, sb_inh = renaming sch_vs in
          let phi_inh = replace_loc loc (hvsubst_formula sb_inh sch_phi) in
          [WAll ([], [], None, WEx (ws_inh, [], WAtoms phi_inh))] in
      let body =
        WConj (WScope_frame (ren_def,
                             WAll (ws, phi_def, None,
                                   gen ren_def opened_envs env' e1 ty_def))
               :: inhab_wf
               @ [gen ren_e2 opened_envs env' e2 t]) in
      let framed = if witnesses = [] then body else WScope_frame (ren_e2, body) in
      WEx (witnesses, def_sites, framed)
    | Letin (_, p, e1, e2, loc) ->
      let opened = match List.assq_opt p elim_extypes with
        | Some (Some i) -> Some i
        | _ -> None in
      let p' = match opened with
        | Some i -> PCons (Extype i, [p], loc)
        | None -> p in
      let outer_ex, t1 =
        match opened, List.assq_opt p pkg_ws with
        | Some i, Some (WParams params, refs) ->
          (match resolve_pkg_refs ren opened_envs refs with
           | Some ph -> [], TCons (Extype i, List.map (hvsubst_typ ph) params)
           | None -> let a = fresh Type_sort in [a], TVar a)
        | _ -> let a = fresh Type_sort in [a], TVar a in
      let f1 = gen ren opened_envs env e1 t1 in
      let f2 = gen_clause ~opening:(Option.map (fun _ -> p) opened)
          ren opened_envs env t1 t (p', [], e2) in
      WEx (outer_ex, [], WConj [f1; f2])
  and gen_clause ?opening ren opened_envs env t1 t2 (p, guards, e) =
    let fits = if single_af e && guards = [] then WConj [] else pat_fits p t1 in
    let bs, prem, penv = pat_binds p t1 in
    let package = Option.join opening in
    let binds = Option.value package ~default:p, penv in
    let opened_envs' = binds :: opened_envs in
    let env' = List.map (fun (x, ty) -> x, WMono ty) penv @ env in
    let gvs, g_fs, conds = List.fold_right (fun (e1, e2) (gvs, fs, conds) ->
        let a1 = fresh Int_sort and a2 = fresh Int_sort in
        a1 :: a2 :: gvs,
        gen ren opened_envs' env' e1 (num_var a1)
        :: gen ren opened_envs' env' e2 (num_var a2) :: fs,
        Terms.A (Num_atom (NumDefs.Leq (NumDefs.Lin (1, 1, a1),
                                        NumDefs.Lin (1, 1, a2), expr_loc e1))) :: conds)
        guards ([], [], []) in
    let body = gen ren opened_envs' env' e t2 in
    let inner =
      if gvs = [] && g_fs = [] then body
      else WEx (gvs, [], WConj (g_fs @ [WAll ([], conds, None, body)])) in
    if bs = [] && prem = [] && package = None then
      WConj [fits; inner]
    else
      WConj [fits; WAll (bs, prem, Some binds, inner)] in

  let subst_site sb s = { s with ws_phi = subst_formula sb s.ws_phi } in
  let rec subst_wf sb = function
    | WAtoms phi -> WAtoms (subst_formula sb phi)
    | WConj fs -> WConj (List.map (subst_wf sb) fs)
    | WEx (vs, sites, f) ->
      WEx (vs, List.map (subst_site sb) sites, subst_wf sb f)
    | WAll (bs, prem, binds, f) ->
      WAll (bs, subst_formula sb prem, binds, subst_wf sb f)
    | WScope_frame (ren, f) -> WScope_frame (ren, subst_wf sb f) in
  let rec fvs_wf = function
    | WAtoms phi -> fvs_formula phi
    | WConj fs ->
      List.fold_left (fun acc f -> VarSet.union acc (fvs_wf f)) VarSet.empty fs
    | WEx (vs, sites, f) ->
      let s_fvs = List.fold_left (fun acc s ->
          VarSet.union acc (fvs_formula s.ws_phi)) VarSet.empty sites in
      VarSet.diff (VarSet.union s_fvs (fvs_wf f)) (vars_of_list vs)
    | WAll (bs, prem, _, f) ->
      VarSet.diff (VarSet.union (fvs_formula prem) (fvs_wf f)) (vars_of_list bs)
    | WScope_frame (_, f) -> fvs_wf f in

  let drop_num_bindings sb =
    VarMap.fold (fun v (t, loc) (sb', eqs) ->
        if is_numeric_sort (var_sort v) then
          let eqs = match num_term_of t with
            | Some n -> Terms.A (Num_atom (NumDefs.Eq (NumDefs.Lin (1, 1, v), n, loc))) :: eqs
            | None -> eqs in
          sb', eqs
        else VarMap.add v (t, loc) sb', eqs) sb (VarMap.empty, []) in

  let apply_sb_safe sb sites children rem_atoms =
    try sb, List.map (subst_site sb) sites, List.map (subst_wf sb) children, rem_atoms
    with NumDefs.Coefficient_overflow _ ->
      let sb', restored = drop_num_bindings sb in
      sb', List.map (subst_site sb') sites, List.map (subst_wf sb') children, restored @ rem_atoms in

  let compose_sb outer inner =
    if VarMap.is_empty inner then outer
    else if VarMap.is_empty outer then inner
    else
      let outer', inner' =
        try VarMap.map (fun (u, l) -> subst_typ inner u, l) outer, inner
        with NumDefs.Coefficient_overflow _ ->
          let inner' = fst (drop_num_bindings inner) in
          let outer' =
            try VarMap.map (fun (u, l) -> subst_typ inner' u, l) outer
            with NumDefs.Coefficient_overflow _ -> fst (drop_num_bindings outer) in
          outer', inner' in
      VarMap.union (fun _ b _ -> Some b) inner' outer' in

  let one_point ~priority flex atoms =
    let flex = ref flex and sb = ref VarMap.empty
    and blocked = ref VarSet.empty and residual = ref [] in
    let bindable v t =
      (((var_sort v = Type_sort || is_idx_sort (var_sort v)) && var_sort v = typ_sort t)
       || (is_numeric_sort (var_sort v) && subsort (typ_sort t) (var_sort v)))
      && VarSet.mem v !flex
      && not (VarSet.mem v !blocked)
      && not (VarSet.mem v (fvs_typ t)) in
    let back_out_nums () =
      let sb', restored = drop_num_bindings !sb in
      VarMap.iter (fun v _ ->
          if is_numeric_sort (var_sort v) then begin
            flex := VarSet.add v !flex;
            blocked := VarSet.add v !blocked
          end) !sb;
      sb := sb';
      residual := restored @ !residual in
    let eliminate v t loc =
      let one = VarMap.singleton v (t, loc) in
      match
        try Some (VarMap.add v (t, loc)
                    (VarMap.map (fun (u, l) -> subst_typ one u, l) !sb))
        with NumDefs.Coefficient_overflow _ -> None
      with
      | Some sb' ->
        sb := sb';
        flex := VarSet.remove v !flex;
        true
      | None ->
        if is_numeric_sort (var_sort v) then blocked := VarSet.add v !blocked;
        false in
    let subst_typ_safe t =
      try subst_typ !sb t
      with NumDefs.Coefficient_overflow _ ->
        back_out_nums ();
        subst_typ !sb t in
    let rec eq loc t1 t2 =
      let t1 = subst_typ_safe t1 and t2 = subst_typ_safe t2 in
      if t1 = t2 then () else
      match var_of_typ t1, var_of_typ t2 with
      | Some v1, Some v2 ->
        let b1 = bindable v1 (TVar v2) and b2 = bindable v2 (TVar v1) in
        let eliminated =
          if b1 && b2 then
            let p1 = priority v1 and p2 = priority v2 in
            if p1 < p2 || (p1 = p2 && compare v1 v2 > 0) then eliminate v1 (TVar v2) loc
            else eliminate v2 (TVar v1) loc
          else if b1 then eliminate v1 (TVar v2) loc
          else if b2 then eliminate v2 (TVar v1) loc
          else false in
        if not eliminated then keep_eq loc t1 t2
      | Some v, None when bindable v t2 ->
        if not (eliminate v t2 loc) then keep_eq loc t1 t2
      | None, Some v when bindable v t1 ->
        if not (eliminate v t1 loc) then keep_eq loc t1 t2
      | _ ->
        match t1, t2 with
        | TCons (c1, a1), TCons (c2, a2)
          when c1 = c2 && List.compare_lengths a1 a2 = 0 ->
          List.iter2 (eq loc) a1 a2
        | Fun (a1, r1), Fun (a2, r2) -> eq loc a1 a2; eq loc r1 r2
        | _ -> keep_eq loc t1 t2
    and keep_eq loc t1 t2 =
      if typ_is_order t1 && typ_is_order t2 then
        residual := Terms.A (Order_atom (OrderDefs.Eq (
            order_unbox ~t2 loc t1, order_unbox ~t2:t1 loc t2, loc))) :: !residual
      else if typ_is_lattice t1 && typ_is_lattice t2 then
        residual := Terms.A (Lattice_atom (LatticeDefs.Eq (
            lattice_unbox ~t2 loc t1, lattice_unbox ~t2:t1 loc t2, loc))) :: !residual
      else if typ_is_numeric t1 && typ_is_numeric t2 then
        (match num_term_of t1, num_term_of t2 with
         | Some a, Some b ->
           residual := Terms.A (Num_atom (NumDefs.Eq (a, b, loc))) :: !residual
         | _ -> ())
      else if typ_is_type t1 && typ_is_type t2 then
        residual := Eqty (t1, t2, loc) :: !residual
    in
    let rec pass ls =
      let before = VarSet.cardinal !flex in
      residual := [];
      List.iter (function
          | Eqty (t1, t2, loc) -> eq loc t1 t2
          | Terms.A (Num_atom (NumDefs.Eq (a, b, loc))) ->
            eq loc (Alien (Num_term a)) (Alien (Num_term b))
          | Terms.A (Order_atom (OrderDefs.Eq (a, b, loc))) ->
            eq loc (typ_of_order a) (typ_of_order b)
          | Terms.A (Lattice_atom (LatticeDefs.Eq (a, b, loc))) ->
            eq loc (typ_of_lattice a) (typ_of_lattice b)
          | (Terms.A (Num_atom _ | Order_atom _ | Lattice_atom _)) as a ->
            residual := a :: !residual
          | _ -> ()) ls;
      let next =
        try List.rev_map (subst_atom !sb) !residual
        with NumDefs.Coefficient_overflow _ ->
          back_out_nums ();
          List.rev_map (subst_atom !sb) !residual in
      if VarSet.cardinal !flex < before then pass next else next in
    let rem = pass atoms in
    !flex, !sb, rem in

  let num_sat cnj =
    cnj = [] ||
    NumLogic.satisfiable_sorted ~max_rows:!GuardBudget.search_max_rows cnj in
  let extend_num prem_num extra =
    if extra = [] then prem_num
    else
      let combined = extra @ prem_num in
      if num_sat combined then combined else prem_num in
  let order_atoms phi = map_some (function
      | Terms.A (Order_atom a) -> Some a
      | Eqty (t1, t2, lc) when typ_is_order t1 && typ_is_order t2 ->
        Some (OrderDefs.Eq (order_unbox ~t2 lc t1, order_unbox ~t2:t1 lc t2, lc))
      | _ -> None) phi in
  let lattice_atoms phi = map_some (function
      | Terms.A (Lattice_atom a) -> Some a
      | Eqty (t1, t2, lc) when typ_is_lattice t1 && typ_is_lattice t2 ->
        Some (LatticeDefs.Eq (lattice_unbox ~t2 lc t1, lattice_unbox ~t2:t1 lc t2, lc))
      | _ -> None) phi in

  (* Splits the premise by sort. An equation can eliminate an index of [bs],
     unless [keep] has it. *)
  let decompose_prem ?(keep = VarSet.empty) bs prem =
    let bs_set = vars_of_list bs in
    let q_bs = {
      empty_q with
      cmp_v = (fun v1 v2 ->
          let b1 = VarSet.mem v1 bs_set and b2 = VarSet.mem v2 bs_set in
          if b1 = b2 then Same_quant else if b1 then Right_of else Left_of);
    } in
    try
      let solved = solve ~use_quants:false q_bs prem in
      let ty_sb = VarMap.filter (fun v _ -> VarSet.mem v bs_set) solved.cnj_typ in
      let idx_bs = VarSet.filter (fun v ->
          is_idx_sort (var_sort v) && not (VarSet.mem v keep)) bs_set in
      if VarSet.is_empty idx_bs then
        Some (ty_sb, solved.cnj_num, solved.cnj_ord, solved.cnj_lat)
      else
        let idx_atoms =
          OrderLogic.formula_of_sort solved.cnj_ord @ LatticeLogic.formula_of_sort solved.cnj_lat in
        let _, idx_sb, rem = one_point ~priority:(fun _ -> 0) idx_bs idx_atoms in
        Some (compose_sb ty_sb idx_sb, solved.cnj_num, order_atoms rem, lattice_atoms rem)
    with Contradiction _ -> None in

  let rec flatten_ex vs sites atoms children = function
    | WAtoms ls -> vs, sites, ls @ atoms, children
    | WConj fs ->
      List.fold_left (fun (vs, sites, atoms, children) f ->
          flatten_ex vs sites atoms children f) (vs, sites, atoms, children) fs
    | WEx (vs', sites', f) ->
      flatten_ex (vs' @ vs) (sites' @ sites) atoms children f
    | (WAll _ | WScope_frame _) as child ->
      vs, sites, atoms, child :: children in

  let iter_live_children ~prem_num ~prem_ord ~prem_lat f children =
    List.iter (function
        | WAll (bs, prem, _, body) ->
          (match decompose_prem bs prem with
           | None -> ()
           | Some (ty_sb, n_p, o_p, l_p) ->
             let n_p = n_p @ prem_num and o_p = o_p @ prem_ord and l_p = l_p @ prem_lat in
             if num_sat n_p
                && is_right (OrderLogic.satisfiable (OrderDefs.current_order ()) o_p)
                && is_right (LatticeLogic.satisfiable (LatticeDefs.current_lattice ()) l_p) then
               f n_p o_p l_p (subst_wf ty_sb body))
        | WScope_frame (_, body) -> f prem_num prem_ord prem_lat body
        | _ -> ()) children in

  let rec match_forced_eqs loc t1 t2 =
    match t1, t2 with
    | _ when typ_is_order t1 && typ_is_order t2 ->
      [Terms.A (Order_atom (OrderDefs.Eq (
           order_unbox ~t2 loc t1, order_unbox ~t2:t1 loc t2, loc)))]
    | _ when typ_is_lattice t1 && typ_is_lattice t2 ->
      [Terms.A (Lattice_atom (LatticeDefs.Eq (
           lattice_unbox ~t2 loc t1, lattice_unbox ~t2:t1 loc t2, loc)))]
    | TCons (c1, a1), TCons (c2, a2)
      when c1 = c2 && List.compare_lengths a1 a2 = 0 ->
      concat_map2 (match_forced_eqs loc) a1 a2
    | Fun (a1, r1), Fun (a2, r2) ->
      match_forced_eqs loc a1 a2 @ match_forced_eqs loc r1 r2
    | _ -> [] in

  let rec skeleton_of skel_idx = function
    | TCons (c, args) -> TCons (c, List.map (skeleton_of skel_idx) args)
    | Fun (a, b) -> Fun (skeleton_of skel_idx a, skeleton_of skel_idx b)
    | t when typ_is_order t ->
      let v = fresh Order_sort in
      skel_idx := VarSet.add v !skel_idx;
      TVar v
    | t when typ_is_lattice t ->
      let v = fresh Lattice_sort in
      skel_idx := VarSet.add v !skel_idx;
      TVar v
    | t -> TVar (fresh (typ_sort t)) in

  let probe_shapes ~prem_num ~prem_ord ~prem_lat flex_ty flex_idx children =
    let skel_idx = ref VarSet.empty in
    let skel_sb = ref VarMap.empty in
    let rec probe prem_num prem_ord prem_lat f =
      let vs, _, atoms, sub = flatten_ex [] [] [] [] f in
      let inner_vs = vars_of_list vs in
      let all_flex = VarSet.union inner_vs (VarSet.union flex_ty flex_idx) in
      let prio v = if VarSet.mem v inner_vs then 0 else 1 in
      let _, sb, rem = one_point ~priority:prio all_flex atoms in
      let _, _, sub', rem = apply_sb_safe sb [] sub rem in
      VarSet.iter (fun a ->
          if not (VarMap.mem a !skel_sb) then
            match VarMap.find_opt a sb with
            | Some ((TCons _ | Fun _ as shape), loc) ->
              skel_sb := VarMap.add a (skeleton_of skel_idx shape, loc) !skel_sb
            | _ -> ()) flex_ty;
      let eff_num = extend_num prem_num (numeric_guard rem) in
      iter_live_children ~prem_num:eff_num ~prem_ord ~prem_lat probe sub' in
    iter_live_children ~prem_num ~prem_ord ~prem_lat probe children;
    !skel_sb, !skel_idx in

  let probe_child_reqs ~outer_allowed probe_idx prem_num prem_ord prem_lat children =
    let guarded_ord = ref [] and guarded_lat = ref [] in
    let rec probe branch_univ cur_num branch_o branch_l f =
      let vs, _, atoms, sub = flatten_ex [] [] [] [] f in
      let inner_vs = vars_of_list vs in
      let all_flex = VarSet.union inner_vs probe_idx in
      let prio v = if VarSet.mem v inner_vs then 0 else 1 in
      let _, sb, rem = one_point ~priority:prio all_flex atoms in
      let _, _, sub', rem = apply_sb_safe sb [] sub rem in
      let local_ord = ref (order_atoms rem) and local_lat = ref (lattice_atoms rem) in
      VarSet.iter (fun v ->
          match VarMap.find_opt v sb with
          | Some (t, loc) ->
            if var_sort v = Order_sort then
              local_ord := OrderDefs.Eq (OrderDefs.OVar v, order_unbox ~t2:(TVar v) loc t, loc) :: !local_ord
            else if var_sort v = Lattice_sort then
              local_lat := LatticeDefs.Eq (LatticeDefs.LVar v, lattice_unbox ~t2:(TVar v) loc t, loc) :: !local_lat
          | None -> ()) probe_idx;
      let allowed = VarSet.union outer_allowed branch_univ in
      let ord_bp_fvs = OrderDefs.fvs_formula branch_o in
      let ord_bp_touches_probe = not (VarSet.is_empty (VarSet.inter ord_bp_fvs probe_idx)) in
      let ok_ord_fvs fvs =
        VarSet.subset fvs allowed
        && (ord_bp_touches_probe || not (VarSet.is_empty (VarSet.inter fvs probe_idx))) in
      let lat_bp_fvs = LatticeDefs.fvs_formula branch_l in
      let lat_bp_touches_probe = not (VarSet.is_empty (VarSet.inter lat_bp_fvs probe_idx)) in
      let ok_lat_fvs fvs =
        VarSet.subset fvs allowed
        && (lat_bp_touches_probe || not (VarSet.is_empty (VarSet.inter fvs probe_idx))) in
      (* Project only child-local existential indices ([inner_vs]) before
         filtering to [allowed], so enclosing GADT pattern variables and
         child universal binders are never projected away as existentials. *)
      let proj_ord =
        let elim = VarSet.filter (fun v ->
            var_sort v = Order_sort && VarSet.mem v inner_vs && not (VarSet.mem v allowed))
            (OrderDefs.fvs_formula !local_ord) in
        let projected =
          if VarSet.is_empty elim then !local_ord
          else
            try OrderLogic.project_exists (OrderDefs.current_order ()) ~vars:elim !local_ord
            with Contradiction _ -> !local_ord in
        List.filter (fun a -> ok_ord_fvs (OrderDefs.fvs_atom a)) projected in
      let proj_lat =
        let elim = VarSet.filter (fun v ->
            var_sort v = Lattice_sort && VarSet.mem v inner_vs && not (VarSet.mem v allowed))
            (LatticeDefs.fvs_formula !local_lat) in
        let projected =
          if VarSet.is_empty elim then !local_lat
          else
            try LatticeLogic.project_consequences (LatticeDefs.current_lattice ()) ~vars:elim !local_lat
            with Contradiction _ -> !local_lat in
        List.filter (fun a -> ok_lat_fvs (LatticeDefs.fvs_atom a)) projected in
      if proj_ord <> [] then guarded_ord := (branch_o, proj_ord) :: !guarded_ord;
      if proj_lat <> [] then guarded_lat := (branch_l, proj_lat) :: !guarded_lat;
      let eff_num = extend_num cur_num (numeric_guard rem) in
      List.iter (function
          | WAll (bs, prem, _, body) ->
            (match decompose_prem bs prem with
             | None -> ()
             | Some (ty_sb, n_p, o_p, l_p) ->
               let cur_num' = n_p @ eff_num in
               let branch_o' = o_p @ branch_o and branch_l' = l_p @ branch_l in
               if num_sat cur_num'
                  && is_right (OrderLogic.satisfiable (OrderDefs.current_order ()) (branch_o' @ prem_ord))
                  && is_right (LatticeLogic.satisfiable (LatticeDefs.current_lattice ()) (branch_l' @ prem_lat)) then
                 probe (add_vars bs branch_univ) cur_num' branch_o' branch_l' (subst_wf ty_sb body))
          | WScope_frame (_, body) -> probe branch_univ eff_num branch_o branch_l body
          | _ -> ()) sub' in
    List.iter (function
        | WAll (bs, prem, _, body) ->
          (match decompose_prem bs prem with
           | None -> ()
           | Some (ty_sb, n_p, o_p, l_p) ->
             let cur_num' = n_p @ prem_num in
             if num_sat cur_num'
                && is_right (OrderLogic.satisfiable (OrderDefs.current_order ()) (o_p @ prem_ord))
                && is_right (LatticeLogic.satisfiable (LatticeDefs.current_lattice ()) (l_p @ prem_lat)) then
               probe (vars_of_list bs) cur_num' o_p l_p (subst_wf ty_sb body))
        | WScope_frame (_, body) -> probe VarSet.empty prem_num [] [] body
        | _ -> ()) children;
    !guarded_ord, !guarded_lat in

  let collect_opened_refs sort opened_envs =
    let rec walk_ty acc path = function
      | TVar v | Alien (Order_term (OrderDefs.OVar v))
      | Alien (Lattice_term (LatticeDefs.LVar v)) ->
        if var_sort v = sort then (v, List.rev path) :: acc else acc
      | TCons (_, args) ->
        let _, acc = List.fold_left (fun (i, acc) a ->
            i + 1, walk_ty acc (i :: path) a) (0, acc) args in
        acc
      | Fun (a, r) ->
        let acc = walk_ty acc (0 :: path) a in
        walk_ty acc (1 :: path) r
      | Alien (Lattice_term (LatticeDefs.(Join (a, b) | Meet (a, b)))) ->
        let acc = walk_ty acc (0 :: path) (Alien (Lattice_term a)) in
        walk_ty acc (1 :: path) (Alien (Lattice_term b))
      | Alien _ -> acc in
    List.fold_left (fun acc (p, penv) ->
        List.fold_left (fun acc (x, ty) ->
            List.fold_left (fun acc (v, path) ->
                if VarMap.mem v acc then acc
                else VarMap.add v (WOpened (p, x, path)) acc)
              acc (walk_ty [] [] ty))
          acc penv)
      VarMap.empty opened_envs in

  let connected_components ~atom_fvs ~formula_fvs hidden_vars req branches =
    let hidden_set = vars_of_list hidden_vars in
    let rel_uncond = List.filter (fun a ->
        not (VarSet.is_empty (VarSet.inter hidden_set (atom_fvs a)))) req in
    let rel_branches = List.filter_map (fun (bp, br) ->
        let bp_fvs = formula_fvs bp in
        let bp_h = VarSet.inter hidden_set bp_fvs in
        let br' =
          if not (VarSet.is_empty bp_h) then br
          else
            List.filter (fun a ->
                not (VarSet.is_empty (VarSet.inter hidden_set (atom_fvs a)))) br in
        if br' = [] then None else Some (bp_h, bp, br')) branches in
    let merge groups avs add_u add_b =
      let joined, apart = List.partition (fun (gvs, _, _) ->
          not (VarSet.is_empty (VarSet.inter gvs avs))) groups in
      let gvs, gu, gb = List.fold_left (fun (vs, us, bs) (vs', us', bs') ->
          VarSet.union vs vs', us' @ us, bs' @ bs) (avs, add_u, add_b) joined in
      (gvs, gu, gb) :: apart in
    let groups = List.fold_left (fun groups a ->
        merge groups (VarSet.inter hidden_set (atom_fvs a)) [a] []) [] rel_uncond in
    let groups = List.fold_left (fun groups (bp_h, bp, br) ->
        let avs = List.fold_left (fun acc a ->
            VarSet.union acc (VarSet.inter hidden_set (atom_fvs a))) bp_h br in
        merge groups avs [] [(bp, br)]) groups rel_branches in
    let covered = List.fold_left (fun acc (gvs, _, _) -> VarSet.union acc gvs)
        VarSet.empty groups in
    let isolated = List.filter_map (fun v ->
        if VarSet.mem v covered then None else Some (VarSet.singleton v, [], []))
        hidden_vars in
    groups @ isolated in

  let order_bounds lo hi =
    let open OrderDefs in
    let edge s t loc = Leq (osubst_term lo s, osubst_term hi t, loc) in
    function
    | Leq (s, t, loc) -> [edge s t loc]
    | Eq (s, t, loc) -> [edge s t loc; edge t s loc] in
  let lattice_bounds lo hi =
    let open LatticeDefs in
    let edge s t loc = Leq (lsubst_term lo s, lsubst_term hi t, loc) in
    function
    | Leq (s, t, loc) -> [edge s t loc]
    | Eq (s, t, loc) -> [edge s t loc; edge t s loc] in

  let search_guarded ~step_limit ?(reorder=false) ?(seed_assignments=[]) ~atom_fvs ~formula_fvs
      ~subst_atom ~bounds ~bot ~top ~sat ~implies ~candidates ~premise ~uncond ~branches comp_vars =
    let comp_set = vars_of_list comp_vars in
    let static_branches, dynamic_branches =
      List.partition (fun (bp, _) ->
          VarSet.is_empty (VarSet.inter comp_set (formula_fvs bp))) branches in
    let static_sts = List.filter_map (fun (bp, br) ->
        match sat (bp @ premise) with
        | Right st -> Some (st, br)
        | Left _ -> None) (([], uncond) :: static_branches) in
    (* Keep the original [comp_vars] order by default so the first pass
       dominates the unpruned search. When [reorder] is enabled on fallback,
       assign dynamic-premise variables first so branch premises instantiate
       early and prune failing partial assignments. *)
    let ordered_vars =
      if not reorder then comp_vars
      else
        let dyn_bp_vars = List.fold_left (fun acc (bp, _) ->
            VarSet.union acc (VarSet.inter comp_set (formula_fvs bp)))
            VarSet.empty dynamic_branches in
        let bp_first, bp_rest = List.partition (fun v -> VarSet.mem v dyn_bp_vars) comp_vars in
        bp_first @ bp_rest in
    let check ~guard ~goals =
      let entails st br =
        let req = goals br in
        req = [] || implies st req in
      List.for_all (fun (st, br) -> entails st br) static_sts
      && List.for_all (fun (bp, br) ->
          match guard bp with
          | None -> true
          | Some bp ->
            match sat (bp @ premise) with
            | Left _ -> true
            | Right st -> entails st br) dynamic_branches in
    let check_partial assigned sb =
      let ready fvs = VarSet.subset (VarSet.inter comp_set fvs) assigned in
      check
        ~guard:(fun bp ->
            if ready (formula_fvs bp) then Some (List.map (subst_atom sb) bp) else None)
        ~goals:(fun br ->
            List.filter_map (fun a ->
                if ready (atom_fvs a) then Some (subst_atom sb a) else None) br) in
    (* With v fixed, every completion lies between lo and hi. Monotonicity
       weakens a goal s ≤ t to s[lo] ≤ t[hi]. Reversing the bounds in a guard
       restricts the test to cases where every completion enters the arm. *)
    let domains () =
      let extreme t = varmap_of_assoc (List.map (fun v -> v, (t, dummy_loc)) comp_vars) in
      let low = extreme bot and high = extreme top in
      (* Share each trial across prefixes. Large pools can contain many unused
         constants, so stop filtering at the cap and search the rest as is. *)
      let trials_left = ref step_limit in
      List.map (fun v ->
          let possible t =
            if !trials_left = 0 then true
            else begin
              decr trials_left;
              Option.iter (fun observe -> observe v) on_guarded_trial;
              let lo = VarMap.add v (t, dummy_loc) low in
              let hi = VarMap.add v (t, dummy_loc) high in
              check ~guard:(fun bp -> Some (List.concat_map (bounds hi lo) bp))
                ~goals:(List.concat_map (bounds lo hi))
            end in
          v, Seq.memoize (Seq.filter possible (List.to_seq candidates))) ordered_vars in
    let steps = ref 0 in
    let rec go assigned sb = function
      | [] ->
        incr steps;
        if check_partial assigned sb then Some sb else None
      | (v, domain) :: remaining ->
        let assigned' = VarSet.add v assigned in
        let rec try_cands ts =
          if !steps >= step_limit then None else
          match ts () with
          | Seq.Nil -> None
          | Seq.Cons (t, rest) ->
            let sb' = VarMap.add v (t, dummy_loc) sb in
            let next =
              if remaining <> [] && not (check_partial assigned' sb') then (
                incr steps;
                None)
              else go assigned' sb' remaining in
            match next with
            | Some _ as ans -> ans
            | None -> try_cands rest in
        try_cands domain in
    let check_seed defs =
      let sb = List.fold_left (fun acc (v, t) ->
          if VarSet.mem v comp_set then VarMap.add v (t, dummy_loc) acc else acc)
          VarMap.empty defs in
      if List.for_all (fun v -> VarMap.mem v sb) comp_vars
         && check_partial comp_set sb
      then Some sb
      else None in
    let found =
      match List.find_map check_seed seed_assignments with
      | Some _ as ans -> ans
      | None when step_limit = 0 -> None
      | None ->
        let ds = domains () in
        if List.exists (fun (_, ts) -> Seq.is_empty ts) ds then None
        else go VarSet.empty VarMap.empty ds in
    Option.map (fun sb ->
        List.map (fun v -> v, fst (VarMap.find v sb)) comp_vars)
      found in

  let uses = ref [] in
  let definitions = ref [] in

  let rec solve_wf ~ren ~opened_envs ~univ_vars ~prem_num ~prem_ord ~prem_lat
      ~sb_outer ~forced_ty f =
    let vs, sites, atoms, children = flatten_ex [] [] [] [] f in
    if sites = [] && children = [] then () else begin
    let owner = Hashtbl.create 16 in
    let hidden_site_vars = ref VarSet.empty in
    List.iter (fun s ->
        List.iter (fun orig_v ->
            if is_idx_sort (var_sort orig_v) then
              match VarMap.find_opt orig_v s.ws_inst_sb with
              | Some fv ->
                Hashtbl.replace owner fv (s, orig_v);
                if not (VarSet.mem orig_v s.ws_orig_params) then
                  hidden_site_vars := VarSet.add fv !hidden_site_vars
              | None -> ()) s.ws_orig_vs) sites;
    let priority v =
      if var_sort v = Type_sort then 0
      else if not (Hashtbl.mem owner v) then 1
      else if VarSet.mem v !hidden_site_vars then 2
      else 3 in
    let flex0 = vars_of_list vs in
    let flex_rem, sb_local, rem_atoms = one_point ~priority flex0 atoms in
    let sb_local, sites, children, rem_atoms =
      apply_sb_safe sb_local sites children rem_atoms in
    let sb_all = compose_sb sb_outer sb_local in
    let eff_num = extend_num prem_num (numeric_guard rem_atoms) in

    (* Extract index requirements from [forced_ty] without eliminating local
       index variables via [one_point]. *)
    let forced_reqs =
      if VarMap.is_empty forced_ty then []
      else
        List.concat_map (function
            | Eqty (t1, TVar a, loc) when VarMap.mem a forced_ty ->
              match_forced_eqs loc t1 (fst (VarMap.find a forced_ty))
            | Eqty (TVar a, t2, loc) when VarMap.mem a forced_ty ->
              match_forced_eqs loc (fst (VarMap.find a forced_ty)) t2
            | _ -> []) rem_atoms in

    let flex_ty, flex_idx =
      VarSet.partition (fun v -> var_sort v = Type_sort)
        (VarSet.filter (fun v -> var_sort v = Type_sort || is_idx_sort (var_sort v)) flex_rem) in

    (* Probe [children] for outer [flex_ty] constructor heads and constraints on
       outer [flex_idx] / skeleton index variables. *)
    let skel_sb, skel_idx =
      if children <> [] && not (VarSet.is_empty flex_ty) then
        probe_shapes ~prem_num:eff_num ~prem_ord ~prem_lat flex_ty flex_idx children
      else VarMap.empty, VarSet.empty in
    let probe_idx = VarSet.union flex_idx skel_idx in
    let guarded_child_ord, guarded_child_lat =
      if children <> [] && not (VarSet.is_empty probe_idx) then
        let children_for_probe =
          if VarMap.is_empty skel_sb then children
          else List.map (subst_wf skel_sb) children in
        let outer_allowed =
          let ren_vs = VarMap.fold (fun _ v acc -> VarSet.add v acc) ren VarSet.empty in
          let opened_o = collect_opened_refs Order_sort opened_envs in
          let opened_l = collect_opened_refs Lattice_sort opened_envs in
          let opened_vs =
            VarMap.fold (fun v _ acc -> VarSet.add v acc) opened_o
              (VarMap.fold (fun v _ acc -> VarSet.add v acc) opened_l VarSet.empty) in
          let prem_vs = VarSet.union (OrderDefs.fvs_formula prem_ord)
              (LatticeDefs.fvs_formula prem_lat) in
          VarSet.union probe_idx
            (VarSet.union univ_vars
               (VarSet.union ren_vs (VarSet.union opened_vs prem_vs))) in
        probe_child_reqs ~outer_allowed probe_idx eff_num prem_ord prem_lat children_for_probe
      else [], [] in
    let uncond_ord, branch_ord =
      List.fold_left (fun (u, b) (bp, br) ->
          if bp = [] then br @ u, b else u, (bp, br) :: b) ([], []) guarded_child_ord in
    let uncond_lat, branch_lat =
      List.fold_left (fun (u, b) (bp, br) ->
          if bp = [] then br @ u, b else u, (bp, br) :: b) ([], []) guarded_child_lat in

    let all_req_ord = order_atoms rem_atoms @ order_atoms forced_reqs @ uncond_ord in
    let all_req_lat = lattice_atoms rem_atoms @ lattice_atoms forced_reqs @ uncond_lat in
    let branch_ord_fvs = List.fold_left (fun acc (_, br) ->
        VarSet.union acc (OrderDefs.fvs_formula br)) VarSet.empty branch_ord in
    let branch_lat_fvs = List.fold_left (fun acc (_, br) ->
        VarSet.union acc (LatticeDefs.fvs_formula br)) VarSet.empty branch_lat in
    let live_fvs =
      let eq_fvs = fvs_formula rem_atoms in
      let ch_fvs = List.fold_left (fun acc c -> VarSet.union acc (fvs_wf c))
          VarSet.empty children in
      VarSet.union eq_fvs
        (VarSet.union ch_fvs
           (VarSet.union (OrderDefs.fvs_formula all_req_ord)
              (VarSet.union (LatticeDefs.fvs_formula all_req_lat)
                 (VarSet.union branch_ord_fvs
                    (VarSet.union branch_lat_fvs skel_idx))))) in
    let need_ord = VarSet.elements (VarSet.filter (fun v ->
        var_sort v = Order_sort && VarSet.mem v live_fvs) probe_idx) in
    let need_lat = VarSet.elements (VarSet.filter (fun v ->
        var_sort v = Lattice_sort && VarSet.mem v live_fvs) probe_idx) in

    let base_refs sort =
      let m = collect_opened_refs sort opened_envs in
      VarMap.fold (fun orig_v scope_v acc ->
          if var_sort scope_v = sort then VarMap.add scope_v (WScope orig_v) acc
          else acc) ren m in
    (* Keep every unwitnessed parameter of [s] available as a [WScheme]
       reference. When the parameter solved to a compound term (e.g. [g ⊔ A]
       where [g] is a GADT pattern variable not independently in scope), keep
       the instantiated variable [fv] itself in [ref_map] alongside its
       defining equation [fv = solved] in the component premise. *)
    let site_scheme_refs sort hidden_set s =
      VarSet.fold (fun orig_v (acc, eqs_o, eqs_l) ->
          if var_sort orig_v = sort then
            match VarMap.find_opt orig_v s.ws_inst_sb with
            | Some fv when not (VarSet.mem fv hidden_set) ->
              let solved = subst_typ sb_all (TVar fv) in
              (match index_variable solved with
               | Some u when var_sort u = sort ->
                 let acc = if VarMap.mem u acc then acc else VarMap.add u (WScheme orig_v) acc in
                 acc, eqs_o, eqs_l
               | _ when typ_sort solved = sort ->
                 let acc = if VarMap.mem fv acc then acc else VarMap.add fv (WScheme orig_v) acc in
                 if sort = Order_sort then
                   let eq = OrderDefs.Eq (OrderDefs.OVar fv, order_unbox ~t2:(TVar fv) s.ws_loc solved, s.ws_loc) in
                   acc, eq :: eqs_o, eqs_l
                 else
                   let eq = LatticeDefs.Eq (LatticeDefs.LVar fv, lattice_unbox ~t2:(TVar fv) s.ws_loc solved, s.ws_loc) in
                   acc, eqs_o, eq :: eqs_l
               | _ -> acc, eqs_o, eqs_l)
            | _ -> acc, eqs_o, eqs_l
          else acc, eqs_o, eqs_l) s.ws_orig_params (VarMap.empty, [], []) in

    let witness_sb = ref VarMap.empty in
    let site_ord_ws : (int, (var_name * OrderDefs.term * wref VarMap.t) list) Hashtbl.t =
      Hashtbl.create 8 in
    let site_lat_ws : (int, (var_name * LatticeDefs.term * wref VarMap.t) list) Hashtbl.t =
      Hashtbl.create 8 in
    let add_site_w tbl site entry =
      let prev = Option.value ~default:[] (Hashtbl.find_opt tbl site.ws_id) in
      Hashtbl.replace tbl site.ws_id (entry :: prev) in
    let single_owner_site comp_vars =
      let rec check found = function
        | [] -> found
        | v :: rest ->
          match Hashtbl.find_opt owner v with
          | None -> None
          | Some (s, _) when s.ws_kind <> Use_site -> None
          | Some (s, _) ->
            match found with
            | None -> check (Some s) rest
            | Some s0 when s0.ws_id = s.ws_id -> check found rest
            | Some _ -> None in
      check None comp_vars in

    (* Solve order components. *)
    if need_ord <> [] then begin
      let base_ord = base_refs Order_sort in
      let all_hidden_ord = vars_of_list need_ord in
      List.iter (fun (comp_set, comp_req, comp_branches) ->
          let comp_vars = VarSet.elements comp_set in
          let ref_map, extra_prem = match single_owner_site comp_vars with
            | Some s ->
              let s_refs, eqs_o, _ = site_scheme_refs Order_sort all_hidden_ord s in
              VarMap.union (fun _ a _ -> Some a) base_ord s_refs, eqs_o
            | None -> base_ord, [] in
          let search_scope = varmap_domain ref_map in
          let comp_prem = extra_prem @ prem_ord in
          let result =
            if comp_branches = [] then
              OrderLogic.find_witness (OrderDefs.current_order ()) ~premise:comp_prem
                ~scope:search_scope ~hidden:comp_vars comp_req
            else
              let poset = OrderDefs.current_order () in
              let scope_terms = List.map (fun v -> OrderDefs.OVar v) (VarSet.elements search_scope) in
              let const_terms = List.init (OrderDefs.poset_size poset) (OrderDefs.poset_term_of_id poset) in
              let run_ord ~reorder =
                search_guarded ~step_limit:4096 ~reorder
                  ~atom_fvs:OrderDefs.fvs_atom
                  ~formula_fvs:OrderDefs.fvs_formula
                  ~subst_atom:OrderDefs.osubst_atom
                  ~bounds:order_bounds ~bot:OrderDefs.Bot ~top:OrderDefs.Top
                  ~sat:(OrderLogic.satisfiable poset)
                  ~implies:(OrderLogic.implies_cnj poset)
                  ~candidates:(scope_terms @ const_terms)
                  ~premise:comp_prem ~uncond:comp_req ~branches:comp_branches comp_vars in
              match run_ord ~reorder:false with
              | Some _ as ans -> ans
              | None ->
                if List.exists (fun (bp, _) ->
                    not (VarSet.is_empty (VarSet.inter comp_set (OrderDefs.fvs_formula bp))))
                    comp_branches
                then run_ord ~reorder:true
                else None in
          match result with
          | None -> ()
          | Some defs ->
            List.iter (fun (v, t) ->
                witness_sb := VarMap.add v (typ_of_order t, dummy_loc) !witness_sb;
                match Hashtbl.find_opt owner v with
                | Some (s, orig_v) -> add_site_w site_ord_ws s (orig_v, t, ref_map)
                | None -> ()) defs)
        (connected_components ~atom_fvs:OrderDefs.fvs_atom
           ~formula_fvs:OrderDefs.fvs_formula need_ord all_req_ord branch_ord)
    end;

    (* Solve lattice components. *)
    if need_lat <> [] then begin
      let base_lat = base_refs Lattice_sort in
      let all_hidden_lat = vars_of_list need_lat in
      List.iter (fun (comp_set, comp_req, comp_branches) ->
          let comp_vars = VarSet.elements comp_set in
          let ref_map, extra_prem = match single_owner_site comp_vars with
            | Some s ->
              let s_refs, _, eqs_l = site_scheme_refs Lattice_sort all_hidden_lat s in
              VarMap.union (fun _ a _ -> Some a) base_lat s_refs, eqs_l
            | None -> base_lat, [] in
          let search_scope = varmap_domain ref_map in
          let comp_prem = extra_prem @ prem_lat in
          let result =
            if comp_branches = [] then
              SearchConfig.find_lattice_witness ~premise:comp_prem ~scope:search_scope
                ~hidden:comp_vars comp_req
            else
              let poset = LatticeDefs.current_lattice () in
              let scope_terms = List.map (fun v -> LatticeDefs.LVar v) (VarSet.elements search_scope) in
              let k = LatticeDefs.poset_const_count poset in
              let const_terms =
                LatticeDefs.Bot :: LatticeDefs.Top
                :: List.init k (fun i -> LatticeDefs.Const (LatticeDefs.poset_name_of_id poset (i + 1))) in
              let run_search ?(step_limit=4096) ?(seed_assignments=[]) ~reorder candidates =
                search_guarded ~step_limit ~reorder ~seed_assignments
                  ~atom_fvs:LatticeDefs.fvs_atom
                  ~formula_fvs:LatticeDefs.fvs_formula
                  ~subst_atom:LatticeDefs.lsubst_atom
                  ~bounds:lattice_bounds ~bot:LatticeDefs.Bot ~top:LatticeDefs.Top
                  ~sat:(LatticeLogic.satisfiable poset)
                  ~implies:(LatticeLogic.implies_cnj poset)
                  ~candidates
                  ~premise:comp_prem ~uncond:comp_req ~branches:comp_branches comp_vars in
              let from_uncond_defs = SearchConfig.find_lattice_witness ~poset ~premise:comp_prem
                  ~scope:search_scope ~hidden:comp_vars comp_req in
              let from_b1_defs = match comp_branches with
                | (bp1, br1) :: _ ->
                  SearchConfig.find_lattice_witness ~poset ~premise:(bp1 @ comp_prem)
                    ~scope:search_scope ~hidden:comp_vars (comp_req @ br1)
                | [] -> None in
              let terms_of = function Some defs -> List.map snd defs | None -> [] in
              (* Stage 1 matches the base variable order and first-branch
                 candidate pool with substituted-premise validation and
                 monotone partial pruning. Stages 2-3 are bounded 4,096-step
                 fallbacks for complete branch-solver assignments,
                 dynamic-premise reordering, multi-branch solving, and scoped
                 subterm seeds; components needing more than 4,096 steps per
                 stage exhaust and leave the existential unwitnessed. *)
              let orig_candidates =
                List.sort_uniq Stdlib.compare
                  (scope_terms @ terms_of from_uncond_defs @ terms_of from_b1_defs @ const_terms) in
              match run_search ~reorder:false orig_candidates with
              | Some _ as ans -> ans
              | None ->
                let scope_and_comp = VarSet.union comp_set search_scope in
                let extra_solved_defs = List.filter_map (fun (bp, br) ->
                    let static_bp = List.filter (fun a ->
                        VarSet.is_empty (VarSet.inter comp_set (LatticeDefs.fvs_atom a))) bp in
                    let br_prem = static_bp @ comp_prem in
                    let full_req = comp_req @ br in
                    match SearchConfig.find_lattice_witness ~poset ~premise:br_prem
                            ~scope:search_scope ~hidden:comp_vars full_req with
                    | Some _ as ans -> ans
                    | None ->
                      let scoped_req = List.filter (fun a ->
                          VarSet.subset (LatticeDefs.fvs_atom a) scope_and_comp) full_req in
                      if scoped_req = [] || List.length scoped_req = List.length full_req then None
                      else
                        SearchConfig.find_lattice_witness ~poset ~premise:br_prem
                          ~scope:search_scope ~hidden:comp_vars scoped_req) comp_branches in
                let seed_assignments =
                  Option.to_list from_uncond_defs @ Option.to_list from_b1_defs @ extra_solved_defs in
                let extra_solved = List.concat_map (List.map snd) extra_solved_defs in
                let has_dyn_bp = List.exists (fun (bp, _) ->
                    not (VarSet.is_empty (VarSet.inter comp_set (LatticeDefs.fvs_formula bp))))
                    comp_branches in
                let solved_candidates =
                  List.sort_uniq Stdlib.compare (orig_candidates @ extra_solved) in
                let stage2 =
                  if not has_dyn_bp && List.length solved_candidates = List.length orig_candidates then
                    if seed_assignments = [] then None
                    else run_search ~step_limit:0 ~seed_assignments ~reorder:false []
                  else run_search ~seed_assignments ~reorder:true solved_candidates in
                match stage2 with
                | Some _ as ans -> ans
                | None ->
                  let branch_atoms = List.concat_map (fun (bp, br) -> bp @ br) comp_branches in
                  let subterm_seeds =
                    List.filter (fun t -> VarSet.subset (LatticeDefs.fvs_term t) search_scope)
                      (LatticeLogic.subterms_of_formula (comp_req @ branch_atoms)) in
                  let expanded_candidates =
                    List.sort_uniq Stdlib.compare (solved_candidates @ subterm_seeds) in
                  if List.length expanded_candidates = List.length solved_candidates then None
                  else run_search ~reorder:true expanded_candidates in
          match result with
          | None -> ()
          | Some defs ->
            List.iter (fun (v, t) ->
                witness_sb := VarMap.add v (typ_of_lattice t, dummy_loc) !witness_sb;
                match Hashtbl.find_opt owner v with
                | Some (s, orig_v) -> add_site_w site_lat_ws s (orig_v, t, ref_map)
                | None -> ()) defs)
        (connected_components ~atom_fvs:LatticeDefs.fvs_atom
           ~formula_fvs:LatticeDefs.fvs_formula need_lat all_req_lat branch_lat)
    end;

    (* Emit witnesses per site, also covering any hidden variable of a use
       site that [one_point] eliminated from [ws_phi] whenever that site
       exports any hidden witness (since [Checker.gen] wraps [phi] under
       [all defined]). *)
    let base_ord_refs = lazy (base_refs Order_sort) in
    let base_lat_refs = lazy (base_refs Lattice_sort) in
    let all_hidden_ord = vars_of_list need_ord in
    let all_hidden_lat = vars_of_list need_lat in
    List.iter (fun s ->
        let target = match s.ws_kind with Use_site -> uses | Def_site -> definitions in
        let ord_entries = Option.value ~default:[] (Hashtbl.find_opt site_ord_ws s.ws_id) in
        let lat_entries = Option.value ~default:[] (Hashtbl.find_opt site_lat_ws s.ws_id) in
        if (ord_entries <> [] || lat_entries <> [])
           && not (List.mem_assoc (s.ws_key, s.ws_loc) !target) then begin
          let has_hidden =
            s.ws_kind = Use_site &&
            (List.exists (fun (v, _, _) -> not (VarSet.mem v s.ws_orig_params)) ord_entries
             || List.exists (fun (v, _, _) -> not (VarSet.mem v s.ws_orig_params)) lat_entries) in
          let ord_entries, lat_entries =
            if not has_hidden then ord_entries, lat_entries
            else
              let phi_fvs = fvs_formula s.ws_phi in
              let ord_ref_map = lazy (
                let s_refs, _, _ = site_scheme_refs Order_sort all_hidden_ord s in
                VarMap.union (fun _ a _ -> Some a) (Lazy.force base_ord_refs) s_refs) in
              let lat_ref_map = lazy (
                let s_refs, _, _ = site_scheme_refs Lattice_sort all_hidden_lat s in
                VarMap.union (fun _ a _ -> Some a) (Lazy.force base_lat_refs) s_refs) in
              List.fold_left (fun (oe, le) orig_v ->
                  if not (is_idx_sort (var_sort orig_v))
                     || VarSet.mem orig_v s.ws_orig_params
                     || List.exists (fun (v, _, _) -> v = orig_v) oe
                     || List.exists (fun (v, _, _) -> v = orig_v) le then oe, le
                  else
                    match VarMap.find_opt orig_v s.ws_inst_sb with
                    | Some fv when VarSet.mem fv phi_fvs || VarMap.mem fv sb_all ->
                      let solved = subst_typ !witness_sb (subst_typ sb_all (TVar fv)) in
                      if var_sort orig_v = Order_sort then
                        let rm = Lazy.force ord_ref_map in
                        if VarSet.for_all (fun v -> VarMap.mem v rm) (fvs_typ solved) then
                          (orig_v, order_unbox ~t2:(TVar orig_v) s.ws_loc solved, rm) :: oe, le
                        else oe, le
                      else
                        let rm = Lazy.force lat_ref_map in
                        if VarSet.for_all (fun v -> VarMap.mem v rm) (fvs_typ solved) then
                          oe, (orig_v, lattice_unbox ~t2:(TVar orig_v) s.ws_loc solved, rm) :: le
                        else oe, le
                    | _ -> oe, le) (ord_entries, lat_entries) s.ws_orig_vs in
          let refs = ref [] and ph_map = ref VarMap.empty in
          let placeholder rm v =
            match VarMap.find_opt v !ph_map with
            | Some ph -> ph
            | None ->
              let ph = fresh (var_sort v) in
              ph_map := VarMap.add v ph !ph_map;
              refs := (ph, VarMap.find v rm) :: !refs;
              ph in
          let build_ord (orig_v, t, rm) =
            let wdef = match t with
              | OrderDefs.OVar v -> WEq (TVar (placeholder rm v))
              | c -> WEq (Alien (Order_term c)) in
            VarSet.mem orig_v s.ws_orig_params, { wvar = orig_v; wdef } in
          let build_lat (orig_v, t, rm) =
            let rec subst_lat = function
              | LatticeDefs.LVar v -> LatticeDefs.LVar (placeholder rm v)
              | LatticeDefs.Join (a, b) -> LatticeDefs.Join (subst_lat a, subst_lat b)
              | LatticeDefs.Meet (a, b) -> LatticeDefs.Meet (subst_lat a, subst_lat b)
              | (LatticeDefs.Bot | LatticeDefs.Top | LatticeDefs.Const _) as c -> c in
            let t' = subst_lat t in
            let wdef = match t' with
              | LatticeDefs.LVar ph -> WEq (TVar ph)
              | _ -> WEq (Alien (Lattice_term t')) in
            VarSet.mem orig_v s.ws_orig_params, { wvar = orig_v; wdef } in
          let all_built =
            List.map build_ord ord_entries @ List.map build_lat lat_entries in
          let p_ws, h_ws = List.partition fst all_built in
          let ws = List.map snd p_ws @ List.map snd h_ws in
          if ws <> [] then
            target := ((s.ws_key, s.ws_loc), (ws, List.rev !refs)) :: !target
        end) sites;

    (* Build substitution to push into [children]: include only witnessed
       site-owned [flex_idx] variables (never skeleton [skel_idx]), and pass
       resolved [skel_sb] entries via [forced_ty]. *)
    let owned_witness_sb =
      VarMap.filter (fun v _ -> not (VarSet.mem v skel_idx)) !witness_sb in
    let forced_ty' =
      VarMap.fold (fun a (skel, loc) acc ->
          let resolved = subst_typ !witness_sb skel in
          if VarSet.is_empty (VarSet.inter skel_idx (fvs_typ resolved)) then
            VarMap.add a (resolved, loc) acc
          else acc) skel_sb forced_ty in
    let sb_down = compose_sb sb_all owned_witness_sb in
    List.iter (function
        | WAll (bs, prem, binds, body) ->
          let prem = subst_formula owned_witness_sb prem in
          (* The checker can name these indices. Eliminating one could leave no
             name for its value, such as [f ⊔ A] when no type shows [f] alone. *)
          let binds = Option.to_list binds in
          let keep = varmap_domain
              (varmap_merge (collect_opened_refs Order_sort binds)
                 (collect_opened_refs Lattice_sort binds)) in
          (match decompose_prem ~keep bs prem with
           | None -> ()
           | Some (ty_sb, n_p, o_p, l_p) ->
             let prem_num' = n_p @ eff_num
             and prem_ord' = o_p @ prem_ord and prem_lat' = l_p @ prem_lat in
             if num_sat prem_num'
                && is_right (OrderLogic.satisfiable (OrderDefs.current_order ()) prem_ord')
                && is_right (LatticeLogic.satisfiable (LatticeDefs.current_lattice ()) prem_lat') then
               let body' = subst_wf (compose_sb owned_witness_sb ty_sb) body in
               solve_wf ~ren ~opened_envs:(binds @ opened_envs)
                 ~univ_vars:(add_vars bs univ_vars)
                 ~prem_num:prem_num' ~prem_ord:prem_ord' ~prem_lat:prem_lat'
                 ~sb_outer:(compose_sb sb_down ty_sb) ~forced_ty:forced_ty' body')
        | WScope_frame (ren', body) ->
          solve_wf ~ren:ren' ~opened_envs ~univ_vars ~prem_num:eff_num ~prem_ord ~prem_lat
            ~sb_outer:sb_down ~forced_ty:forced_ty' (subst_wf owned_witness_sb body)
        | _ -> ()) children
    end in

  let solve_closed = solve_wf ~ren:VarMap.empty ~opened_envs:[]
      ~univ_vars:VarSet.empty ~prem_num:[] ~prem_ord:[] ~prem_lat:[]
      ~sb_outer:VarMap.empty ~forced_ty:VarMap.empty in
  let base_env = List.map (fun (x, sch) -> x, WPoly (close sch)) gamma in
  let (vs, phi, ty) as closed = close scheme in
  let ws, own = renaming vs in
  let phi' = hvsubst_formula own phi and ty' = hvsubst_typ own ty in
  let body_wf = WScope_frame (own, WAll (ws, phi', None, gen own [] base_env e ty')) in
  solve_closed body_wf;
  List.iter (fun test ->
      let test_wf = WScope_frame (VarMap.empty,
                                  gen VarMap.empty [] base_env test (TCons (booltype, []))) in
      solve_closed test_wf) tests;
  (* The obligations of [Checker.bound_schemes]. *)
  Option.iter (fun (p, schs, loc) ->
      let schs = List.map (fun (x, s) -> x, close s) schs in
      if scheme_has_idx closed then
        List.iter (fun (x, (xvs, xphi, xty)) ->
            let xws, xsb = renaming xvs and us, usb = renaming vs in
            let bs, prem, penv = pat_binds p (hvsubst_typ usb ty) in
            let site = { ws_id = fresh_site_id (); ws_kind = Def_site; ws_key = x; ws_loc = loc;
                         ws_orig_vs = vs; ws_orig_params = VarSet.empty;
                         ws_inst_sb = usb; ws_phi = [] } in
            Option.iter (fun xt ->
                let instance = WConj [
                    WAtoms (hvsubst_formula usb phi);
                    WAll (bs, prem, None, WAtoms [Eqty (xt, hvsubst_typ xsb xty, loc)])] in
                solve_closed
                  (WScope_frame (xsb, WAll (xws, hvsubst_formula xsb xphi, None,
                                            WEx (us, [site], instance)))))
              (List.assoc_opt x penv))
          (nonidentity_bound_schemes p closed schs)) bound;
  { opened = elim_extypes; packages = pkg_ws; uses = !uses; definitions = !definitions;
    views = []; copies = [] }

type item_kind =
  | Item_letrec
  | Item_let_var
  | Item_let_pat

type item_event =
  | Item_declarations of Terms.annot_item list
  | Item_enter of {
      ordinal : int;
      name : string;
      kind : item_kind;
      loc : Defs.loc;
      has_written : bool;
      has_rigid_written : bool;
      diagnostic_retry : bool;
    }
  | Item_done of {
      ordinal : int;
      name : string;
      diagnostic_retry : bool;
      committed : bool;
      error : string option;
    }

(* The numbers that inference gives to variables and packages guide the search,
   so a definition gets the same type again only if it starts from the same
   ones. *)
let save_fresh_names () =
  let restore_names = Terms.save_fresh_names () and packages = Proposer.save ()
  and chi = !fresh_chi_id and expr_var = !fresh_expr_var_id in
  fun () ->
    restore_names ();
    Proposer.restore packages;
    fresh_chi_id := chi;
    fresh_expr_var_id := expr_var

let package_view ((_, premise, _) as scheme) args decl =
  try
    Option.bind (package_body scheme args decl) (Contract.simplify_package ~premise)
  with NumDefs.Projection_limit _ -> None
     | NumDefs.Coefficient_overflow _ -> None

let infer_prog ?check_excluded ?(enabled = Strategy.default_enabled)
    ?(check = !Checker.enabled) ?accept ?on_commit ?on_holes ?on_hole_commit ?on_hole_obs
    ?on_item_event ?drop_written
    ?guard_solver ?open_guard_inputs
    ?(on_written_schemes = fun vs -> Contract.refuse vs)
    ?(extra_layers = []) solver prog =
  (* Refuse a [let rec] of a non-value before typing anything: a generalized
     non-value can be used at two instances of its type (#261). *)
  List.iter (fun (_, item) ->
      Option.iter (fun (msg, lc) -> raise (Report_toplevel (msg, Some lc)))
        (item_non_value item)) prog;
  (* Typing drops code it skips, such as the continuation of a [let] over
     [assert false], so a hole there would vanish from the annotated
     program. A program with a hole is typed only for its reports (#432). *)
  if on_holes = None then
    (match List.concat_map (fun (_, item) -> struct_item_holes item) prog with
     | loc :: _ ->
       raise (Report_toplevel
                ("typed hole: the program is incomplete; only a request for \
                  hole reports types it", Some loc))
     | [] -> ());
  OrderDefs.with_order (order_of_struct_items (List.map snd prog)) @@ fun () ->
  LatticeDefs.with_lattice LatticeDefs.empty_poset @@ fun () ->
  let has_index_sorts = program_has_index_sorts prog in
  reset_user_constructors ();
  check_type_declarations prog;
  let declarations = program_declarations prog in
  let run_with accept on_commit =
    let declared = Hashtbl.create 32 in
    let family_counts = family_constructor_counts prog in
    let shadowed_scalars = shadowed_builtin_scalars prog in
    let typ_sorts = Hashtbl.create 32 in
    Hashtbl.replace typ_sorts booltype [];
    Hashtbl.replace typ_sorts integertype [Int_sort];
    Hashtbl.replace typ_sorts numtype [Num_sort];
    Hashtbl.replace typ_sorts stringtype [];
    let cns_table = Hashtbl.create 32 in
    Hashtbl.replace cns_table (CNam "True") ([], [], [], booltype, []);
    Hashtbl.replace cns_table (CNam "False") ([], [], [], booltype, []);
    let record_typ_sorts items =
      List.iter (function
          | ITypConstr (_, n, sorts, _, _) | IPrimTyp (_, n, sorts, _, _) ->
            Hashtbl.replace typ_sorts n sorts
          | _ -> ()) items in
    let record_decls items =
      List.iter (function
          | ITypConstr (_, n, sorts, _, _) | IPrimTyp (_, n, sorts, _, _) ->
            Hashtbl.replace typ_sorts n sorts
          | IValConstr (_, name, vs, phi, args, c_n, c_args, _, _) ->
            Hashtbl.replace cns_table name (vs, phi, args, c_n, c_args)
          | _ -> ()) items in
    Option.iter (fun emit -> emit (Item_declarations declarations)) on_item_event;
    record_typ_sorts declarations;
    let on_commit items =
      record_decls items;
      on_commit items in
    let value_families = lazy (try constructor_value_bounds declarations with
        NumDefs.Coefficient_overflow _ -> []) in
    let check_guards = not !force_nodeadcode && can_use_assertion_goals prog in
    let ntime = ref (Sys.time ()) in
    let start_time = !ntime in
    let declared_constructor items tag =
      let current = List.find_map (function
          | IValConstr (_, k, vs, phi, fields, cn, params, _, _) when k = tag ->
            Some (vs, phi, fields, cn, params)
          | _ -> None) items in
      match current with
      | Some _ -> current
      | None -> Hashtbl.find_opt cns_table tag in
    let with_views prov items bindings choices =
      let instance scheme = function
        | TCons ((Extype _ as tag), args) as ty ->
          let decl = declared_constructor items tag in
          (* [package_view] can encounter coefficient overflow during
             substitution, before [Contract.simplify_package] sees the guard. *)
          Option.bind decl (package_view scheme args)
          |> Option.map (fun body -> ty, body)
        | _ -> None in
      let choices =
        if prov = Written then choices else
        let views = List.filter_map (fun (x, ((_, _, ty) as scheme)) ->
            match List.filter_map (instance scheme) (package_instances ty) with
            | [] -> None
            | views -> Some (x, views)) bindings in
        { choices with views } in
      (* The printer opens each package that no view covers, nested packages
         included, and the overflow that withheld a view would escape from
         writing the interface (#974). A written binding is published as
         solved, so its package arguments can be scaled too. Printing here
         lets [with_numeric_range_error] report the overflow at the item. *)
      List.iter (fun (x, scheme) ->
          ignore (Format.asprintf "%a" (pr_binding choices.views x) scheme)) bindings;
      choices in
    let report_value items x scheme =
      if !inform_toplevel then (
        let views = List.concat_map (function
            | ILetRecVal (_, _, _, _, _, choices, _, _)
            | ILetVal (_, _, _, _, _, choices, _, _) -> choices.views
            | _ -> []) items in
        Format.printf "@[<2>val@ %s :@ %a@]@\n%!"
          x (pr_binding views x) scheme);
      if !inform_toplevel && !time_toplevel then (
        let time = Sys.time () in
        Format.printf "(t=%.3fs)@\n" (time -. !ntime);
        ntime := time) in
    let driver = Proposer.create
        ~initial_gamma:builtin_gamma
        ~enabled
        ~accept
        ~on_commit
        ~report:report_value
        () in
    let run_solver ~driver ~guard_budget ~mode ~packages ~written ?rigid_params ~preserve cn =
      let packages = live_packages packages in
      let solver = match mode, check_excluded with
        | Check_assertion_goals ((_ :: _ as checked), _), Some check ->
          check (List.map (fun (_, _, body) -> expr_loc body) checked)
        | _ -> solver in
      let solve () = solver ?written ?rigid_params ~uses_pos_assertions:!uses_pos_assertions
          ~new_ex_types:packages ~preserve cn in
      let run_budgeted budget =
        let budget = Lazy.force budget in
        Fun.protect
          ~finally:(fun () ->
              if GuardBudget.guard_budget_intervened budget then
                ignore (Proposer.is_enabled driver Strategy.guard_erasure))
          (fun () -> GuardBudget.with_guard_search_budget budget solve) in
      let solution = match guard_budget, mode with
        | Some budget, Collect_assertion_goals (pending, _) when !pending <> [] ->
          run_budgeted budget
        | Some budget, Check_assertion_goals _ ->
          run_budgeted budget
        | _ -> solve () in
      List.iter (fun (i, _) -> round_package i) packages;
      packages, solution in
    (* The latest definition of each unavailable name was skipped. Even an
       independent hole must not offer an older binding of that name. *)
    let unavailable = ref Strings.empty in
    let rec visible_gamma = function
      | g when g == builtin_gamma -> g  (* hole_reports recognizes this tail *)
      | [] -> []
      | (x, _) :: rest when Strings.mem x !unavailable -> visible_gamma rest
      | b :: rest -> b :: visible_gamma rest in
    let make_base_problem ~driver ~rigid_without_chi ~check_guards source remaining expr tests guard_budget =
      let gamma = Proposer.gamma driver in
      let ctx = {
        source;
        remaining;
        gamma = if Strings.is_empty !unavailable then gamma else visible_gamma gamma;
        reusable_cycle_schemes = Proposer.reusable_cycle_schemes driver;
        enabled = Proposer.is_enabled driver;
        peek_enabled = Proposer.peek_enabled driver;
        check_guards;
        value_families;
        rigid_without_chi;
      } in
      {
        ctx;
        expr;
        tests;
        fits = NumDefs.ordinary_fits;
        lets = NumDefs.Ordinary;
        functions = NumDefs.Ordinary;
        indices = NumDefs.Ordinary;
        bounds = Observe_comparisons (ref false);
        assertion_goals = No_assertion_goals;
        calls = No_call_policy;
        value_patterns = [];
        contract = None;
        guard_budget;
      } in
    let rec has_rigid_local (e : uexpr) =
      let has_cl (_, guards, body) =
        List.exists (fun (a, b) -> has_rigid_local a || has_rigid_local b) guards
        || has_rigid_local body in
      match e with
      | Var _ | Num _ | String _ | AssertFalse _ | Hole _ -> false
      | Letrec (_, Some { flexible = false; _ }, _, _, _, _) -> true
      | Letrec (_, _, _, a, b, _) | NumAdd (a, b, _) | App (a, b, _)
      | Letin (_, _, a, b, _) -> has_rigid_local a || has_rigid_local b
      | NumCoef (_, a, _) | RuntimeFailure (a, _) -> has_rigid_local a
      | AssertLeq (a, b, c, _) | AssertEqty (a, b, c, _) ->
        has_rigid_local a || has_rigid_local b || has_rigid_local c
      | Cons (_, args, _) -> List.exists has_rigid_local args
      | Lam (_, cls, _) | ExLam (_, cls, _) -> List.exists has_cl cls in
    let item_has_rigid_written source =
      let is_rigid = function Some { flexible = false; _ } -> true | _ -> false in
      match snd source with
      | LetRecVal (_, _, e, w_opt, tests, _) ->
        is_rigid w_opt || List.exists has_rigid_local (e :: tests)
      | LetVal (_, _, e, w_opt, _) ->
        is_rigid w_opt || has_rigid_local e
      | _ -> false in
    let item_has_written source =
      match snd source with
      | LetRecVal (_, _, e, w_opt, tests, _) ->
        w_opt <> None || List.exists has_written_local (e :: tests)
      | LetVal (_, _, e, w_opt, _) ->
        w_opt <> None || has_written_local e
      | _ -> false in
    let infer_one ~ordinal ~driver ~rigid_without_chi ~run
        ~on_written_schemes ~on_holes source remaining =
      let diagnostic_retry = run <> Trace.Item_itself in
      let def_meta = match snd source with
        | LetRecVal (_, x, _, _, _, loc) -> Some (x, Item_letrec, loc)
        | LetVal (_, PVar (x, _), _, _, loc) -> Some (x, Item_let_var, loc)
        | LetVal (_, p, _, _, loc) -> Some (item_name_of_pat p, Item_let_pat, loc)
        | OrderDecl _ | LatticeDecl _ | TypConstr _ | PrimTyp _ | ValConstr _ | PrimVal _ -> None in
      let wrap_def body = match on_item_event, def_meta with
        | Some emit, Some (name, kind, loc) ->
          emit (Item_enter {
              ordinal;
              name;
              kind;
              loc;
              has_written = item_has_written source;
              has_rigid_written = item_has_rigid_written source;
              diagnostic_retry;
            });
          (try
             body ();
             emit (Item_done {
                 ordinal; name; diagnostic_retry; committed = true; error = None;
               })
           with exn ->
             emit (Item_done {
                 ordinal; name; diagnostic_retry; committed = false;
                 error = Some (Printexc.to_string exn);
               });
             raise exn)
        | _ -> body () in
      wrap_def @@ fun () ->
      let make_base_problem = make_base_problem ~driver ~rigid_without_chi ~check_guards in
      (* A definition with a hole reports it from the selected candidate,
         when the caller asked for reports (#432). Without that request a
         hole is typed like any other code. Written-scheme checking (#468)
         also runs on the selected candidate after [on_holes] and before
         commit so the search is unchanged. *)
      let reports_holes =
        on_holes <> None && Terms.struct_item_holes (snd source) <> [] in
      let reports_split =
        on_holes <> None &&
        Terms.struct_item_holes
          ~filter:(function Cases _ | Field_split _ | Guard _ -> true | Fill -> false) (snd source) <> [] in
      let checks_written =
        if rigid_without_chi then item_has_rigid_written source
        else item_has_written source in
      (* Validate top-level rigid written-scheme inhabitation at one shared
         boundary before direct (cycle, alias) or solved candidates run. *)
      if rigid_without_chi then
        (match snd source with
         | LetRecVal (_, _, _, Some { scheme = (_, sig_cn, _); flexible = false }, _, loc)
         | LetVal (_, _, _, Some { scheme = (_, sig_cn, _); flexible = false }, loc) ->
           ignore (check_rigid_inhabited loc sig_cn)
         | _ -> ());
      (* These two layers follow every strategy above. They change the type of
         a definition that one of them types only where
         [unguarded_functions] finds a broader guard. *)
      let last_retry switch ~observe ~mode ~recover =
        Proposer.(make_layer ~on_enter:observe
          [
            {
              switch = Some switch;
              ask = On_failure (fun p fail ->
                  match mode p with
                  | NumDefs.Observe { contents = NumDefs.Possible } when retryable fail ->
                    Some (fun () ->
                        Problem (recover p,
                                 function
                                 | Ok ans -> Keep ans
                                 | Error retry_fail -> Fail (prefer_unreachable ~fail retry_fail)))
                  | _ -> None);
            };
          ]) in
      let plain_lets_layer = last_retry Strategy.plain_lets
          ~observe:(fun p -> { p with lets = NumDefs.Observe (ref NumDefs.Unseen) })
          ~mode:(fun p -> p.lets)
          ~recover:(fun p -> { p with lets = NumDefs.Recover })
      and unguarded_functions_layer = last_retry Strategy.unguarded_functions
          ~observe:(fun p -> { p with functions = NumDefs.Observe (ref NumDefs.Unseen) })
          ~mode:(fun p -> p.functions)
          ~recover:(fun p -> { p with functions = NumDefs.Recover }) in
      (* The guard on the body of a [let] can also make a precondition stronger
         than its function needs (#1423). *)
      let broader_function_guard = Proposer.{
          switch = Some Strategy.unguarded_functions;
          ask = On_answer (fun p incumbent ->
              let unpackaged found =
                let ans = found_value found in
                if answer_packages ans = [] then safe_scheme ans else None in
              match p.functions, p.contract, unpackaged incumbent with
              | NumDefs.Observe { contents = NumDefs.Possible }, None, Some ((_, _ :: _, _) as old) ->
                Some (fun () ->
                    Tentative ({ p with functions = NumDefs.Recover }, function
                        | Ok cand ->
                          (match unpackaged cand with
                           | Some scheme when strictly_broader_guard old scheme ->
                             Check_or (cand, fun _ -> Keep incumbent)
                           | _ -> Keep incumbent)
                        | Error _ -> Keep incumbent))
              | _ -> None) } in
      let unguarded_functions_layer = Proposer.{ unguarded_functions_layer with
          strategies = broader_function_guard :: unguarded_functions_layer.strategies } in
      (* Outermost layer: [integer_parameters]. It narrows a type, so it runs
         only when all the others, these two included, leave the definition
         refused and the checker refuted an answer. An undecided answer starts
         no attempt: that verdict can depend on the load (#39). *)
      let integer_parameters_layer =
        Proposer.(make_layer
          ~on_enter:(fun p ->
              if problem_peek_enabled p Strategy.integer_parameters
              then { p with indices = NumDefs.Observe (ref NumDefs.Unseen) } else p)
          [
            {
              switch = Some Strategy.integer_parameters;
              ask = On_refutation (fun p ->
                  match p.indices with
                  | NumDefs.Observe { contents = NumDefs.Possible } ->
                    Some (fun () -> Retry { p with indices = NumDefs.Recover })
                  | _ -> None);
            };
          ]) in
      let item_reporting ~leaf ~layers p =
        let layers = layers @ [plain_lets_layer; unguarded_functions_layer; integer_parameters_layer] in
        try
        if reports_holes || checks_written then (
          let produced = ref [] in
          let finish ans =
            let fc, holes, solved = finish_with_meta ans in
            produced := (fc, (holes, solved)) :: !produced;
            fc in
          let selected fc =
            let holes, solved = match List.assq_opt fc !produced with
              | Some pair -> pair
              | None -> lazy [], Contract.empty_item_solved in
            let contract_verdicts =
              if not checks_written then []
              else if rigid_without_chi then
                satisfied_written_verdicts (snd source) fc.Proposer.items
              else
                Contract.check_item ~solved (snd source) fc.Proposer.items in
            let has_rigid_violation =
              List.exists (fun (v : Contract.verdict) ->
                  not v.flexible &&
                  match v.outcome with
                  | Contract.Satisfied -> false
                  | Contract.Strengthened _ | Contract.Undetermined _ -> true)
                contract_verdicts in
            (match on_holes with
             | Some report when reports_holes ->
               let rs = Lazy.force holes in
               (* A verdict on the item before its guard hole is filled. An
                  [if] only adds to what the item needs, so a written type
                  that already fails still does. *)
               let refusal = function
                 | Guard_when when has_rigid_violation ->
                   Some "enclosing written scheme is not satisfied by the other branches; \
                         a when guard does not add a complement to later arms"
                 | Guard_when -> None
                 | Guard_if | Guard_eif ->
                   List.find_map (fun (v : Contract.verdict) ->
                       match v.outcome with
                       | Contract.Strengthened _ when not v.flexible ->
                         Some ("the written type of " ^ v.name ^ " fails whatever fills the hole")
                       | _ -> None) contract_verdicts in
               let rs = List.map (fun r ->
                   match r.Holes.guard with
                   | Some { Holes.guard_edit = Some _; guard_kind; _ } ->
                     (match refusal guard_kind with
                      | None -> r
                      | Some reason -> Holes.withhold_edit reason r)
                   | Some { Holes.guard_outcome = Guard_not_needed; guard_kind; _ } ->
                     (match refusal guard_kind with
                      | None -> r
                      | Some reason -> Holes.withdraw_not_needed reason r)
                   | _ -> r) rs in
               report rs
             | _ -> ());
            if checks_written then
              on_written_schemes contract_verdicts in
          Proposer.item ~selected driver ~finish ~leaf ~layers p)
        else Proposer.item driver ~finish:finish_answer ~leaf ~layers p
        with Contradiction _ | NoAnswer _ as exn ->
          (* A hole report quotes the refusal of such a run, and there a guard
             can also be the repair. *)
          raise (if run = Trace.Guard_confirmation then exn else explain_clash p.expr exn) in
      if Trace.any_enabled () then (match snd source with
        | LetRecVal (_, x, _, _, _, _)
        | LetVal (_, PVar (x, _), _, _, _) -> Trace.item ~run x
        | LetVal (_, p, _, _, _) -> Trace.item ~run (item_name_of_pat p)
        | OrderDecl _ | LatticeDecl _ | TypConstr _ | PrimTyp _ | ValConstr _ | PrimVal _ -> ());
      match source with
      | _, OrderDecl (docu, chains, lc) ->
        let p = make_base_problem source remaining (Num (0, lc)) [] None in
        let leaf _ = direct_answer Proposer.{
            bindings = [];
            items = [IOrderDecl (docu, chains, lc)];
            reusable_schemes = [];
          } in
        Proposer.item driver ~finish:finish_answer ~leaf ~layers:[] p
      | _, LatticeDecl (docu, chains, lc) ->
        (match LatticeDefs.extend_poset (LatticeDefs.current_lattice ()) chains with
         | Ok lat -> LatticeDefs.set_lattice lat
         | Error msg -> raise (Report_toplevel (msg, Some lc)));
        let p = make_base_problem source remaining (Num (0, lc)) [] None in
        let leaf _ = direct_answer Proposer.{
            bindings = [];
            items = [ILatticeDecl (docu, chains, lc)];
            reusable_schemes = [];
          } in
        Proposer.item driver ~finish:finish_answer ~leaf ~layers:[] p
      | _, TypConstr (docu, n, sorts, inv, lc) ->
        let p = make_base_problem source remaining (Num (0, lc)) [] None in
        let leaf _ = direct_answer Proposer.{
            bindings = [];
            items = [ITypConstr (docu, n, sorts, inv, lc)];
            reusable_schemes = [];
          } in
        Proposer.item driver ~finish:finish_answer ~leaf ~layers:[] p
      | _, PrimTyp (docu, n, sorts, expansion, lc) ->
        let p = make_base_problem source remaining (Num (0, lc)) [] None in
        let leaf _ = direct_answer Proposer.{
            bindings = [];
            items = [IPrimTyp (docu, n, sorts, expansion, lc)];
            reusable_schemes = [];
          } in
        Proposer.item driver ~finish:finish_answer ~leaf ~layers:[] p
      | _, ValConstr (docu, name, vs, phi, args, c_n, c_args, lc) ->
        declare_constructor declared name lc ();
        let val_item = convert_val_constr docu name vs phi args c_n c_args lc in
        let p = make_base_problem source remaining (Num (0, lc)) [] None in
        let leaf _ = direct_answer Proposer.{
            bindings = [];
            items = [val_item];
            reusable_schemes = [];
          } in
        Proposer.item driver ~finish:finish_answer ~leaf ~layers:[] p;
        Hashtbl.replace sigma name (closed_cns_scheme (vs, phi, args, c_n, c_args))
      | _, PrimVal (docu, x, tsch, ext_def, lc) ->
        let p = make_base_problem source remaining (Num (0, lc)) [] None in
        let leaf _ = direct_answer Proposer.{
            (* The item keeps the declaration as written, for the interface. *)
            bindings = [x, closed_scheme tsch];
            items = [IPrimVal (docu, x, tsch, ext_def, lc)];
            reusable_schemes = [];
          } in
        Proposer.item driver ~finish:finish_answer ~leaf ~layers:[] p
      | new_ex_types,
        (LetRecVal (docu, x, e, defsig, _, loc) as it)
      | new_ex_types,
        (LetVal (docu, PVar (x, _), e, defsig, loc) as it) ->
        let tests = match it with
          | LetRecVal (_, _, _, _, tests, _) -> tests
          | LetVal _ -> []
          | _ -> assert false in
        let guard_budget =
          if tests = [] then None else Some (lazy (GuardBudget.make_guard_search_budget ())) in
        let defsig_sch = Option.map (fun w -> w.scheme) defsig in
        let bvs, sig_cn, t = match defsig_sch with
          | None ->
            let b = fresh_typ_var () in
            let tb = TVar b in
            [b], [], tb
          | Some (vs, phi, t) -> vs, phi, t in
        let pat_loc = match it with
          | LetVal (_, PVar (_, lc), _, _, _) -> Some lc
          | _ -> None in
        let written = sig_cn in
        (* A toplevel [let] generalizes only a value. The source expression
           decides, since [p.expr] may be a rewriting of it. *)
        let generalizes = pat_loc = None || is_value e in
        let is_rigid_top =
          rigid_without_chi &&
          (match defsig with Some { flexible = false; _ } -> true | _ -> false) in
        let answer_fn =
          if is_rigid_top then
            (fun _ sol -> rigid_answer ~w_vs:bvs ~sig_cn ~tb:t loc sol)
          else
            recursive_answer_full ~written ~drop_implied_written:(pat_loc = None) bvs loc in
        let base_p = make_base_problem source remaining e tests guard_budget in
        let call_signature = lazy (project_call_signature bvs sig_cn t) in
        let propose_call bands = match pat_loc, defsig with
          | None, Some _ -> interval_call_key t e bands
          | _ -> [] in
        let key_admission inferred =
          check_key_admission ~enabled:base_p.ctx.enabled ~peek_enabled:base_p.ctx.peek_enabled
            ~gamma:base_p.ctx.gamma ~name:x ~body:e ~tests bvs sig_cn t inferred loc in
        let refutation = lazy (
          if not (pat_loc = None && defsig <> None && check_guards && tests <> [] &&
                  base_p.ctx.peek_enabled Strategy.guard_erasure) then None
          else preserving_fresh_ids (fun () ->
              match key_admission None with
              | Refuted call ->
                ignore (base_p.ctx.enabled Strategy.guard_erasure);
                Some call
              | Admitted | Unavailable -> None)) in
        let successor_layer =
          if not (is_rigid_top && pat_loc = None && check_guards &&
                  new_ex_types = [] && written_result_is_package defsig &&
                  struct_item_holes it = []) then []
          else
            let open Proposer in
            [make_layer [{
                switch = Some Strategy.exclude_bands;
                ask = Instead (fun p ->
                    if not (p.ctx.peek_enabled Strategy.guard_erasure &&
                            p.ctx.peek_enabled Strategy.exclude_bands) then None
                    else match refute_package_step ~gamma:p.ctx.gamma ~name:x
                                 ~scheme:(bvs,sig_cn,t) ~body:e tests with
                      | None -> None
                      | Some exn ->
                        Some (fun () ->
                            ignore (p.ctx.enabled Strategy.guard_erasure);
                            match Lazy.force refutation with
                            | Some call -> Refuse (unavailable_key ~call e)
                            | None -> Refuse exn))
              }]] in
        let admitted policy ans = match policy with
          | No_call_policy -> Admitted
          | Exclude_bands bands ->
            (try
               match answer_scheme ans with
               | Some scheme -> key_admission (Some (bands, scheme))
               | None -> Unavailable
             with Report_toplevel _ | NumDefs.Projection_limit NumDefs.Expansion
                | NoAnswer _ | Contradiction _ -> Unavailable) in
        let refute_call policy =
          if not is_rigid_top then None
          else match policy with
            | No_call_policy -> None
            | Exclude_bands bands ->
              (match key_admission (Some (bands, (bvs, sig_cn, t))) with
               | Refuted call -> Some call
               | Admitted | Unavailable -> None
               | exception (Report_toplevel _ | NumDefs.Projection_limit NumDefs.Expansion
                           | NoAnswer _ | Contradiction _) -> None) in
        let leaf p =
          Proposer.with_fits p.fits @@ fun () ->
          Proposer.with_let_reading p.lets @@ fun () ->
          Proposer.with_function_binding p.functions @@ fun () ->
          Proposer.with_index_reading p.indices @@ fun () ->
          with_numeric_range_error p.expr @@ fun () ->
            uses_pos_assertions := false;
            let sig_cn, t = match p.contract with
              | Some contract -> contract
              | None -> sig_cn, t in
            let assume_precondition = defsig <> None in
            let call_signature = match p.calls with
              | Exclude_bands _ -> Some (Lazy.force call_signature)
              | No_call_policy -> None in
            let paired_openings = ref [] in
            let package_openings = ref [] in
            let pattern_copies = ref [] in
            let holes = if reports_holes then Some (ref []) else None in
            let has_local_w = List.exists has_written_local (p.expr :: p.tests) in
            let local_written =
              if not rigid_without_chi && has_local_w then Some (ref []) else None in
            let rigid_params =
              if rigid_without_chi then Some (ref VarSet.empty) else None in
            let rigid_preconds =
              if rigid_without_chi then Some (ref []) else None in
            let chi_id, _, cn, e, tests, elim_cells, preserve =
              constr_gen_letrec ~paired_openings ~package_openings ~pattern_copies ?holes ?on_hole_obs ?local_written ~family_counts ~shadowed_scalars
                ~rigid_without_chi ~rigid_top:is_rigid_top ~w_vs:bvs ?rigid_params ?rigid_preconds
                ?call_signature ~assume_precondition
                ~value_patterns:p.value_patterns ~call_constraints:p.calls
                ~assertion_goals:p.assertion_goals ~nonrecursive_branch:(pat_loc <> None)
                p.ctx.gamma x p.expr sig_cn t p.tests in
            let packed = lazy (packed_matches p.expr p.tests e tests) in
            let preserve = add_vars preserve
                (VarSet.union (fvs_typ t) (fvs_formula sig_cn)) in
            let written_opt =
              if is_rigid_top then None
              else if written <> [] then Some (chi_id, t, written) else None in
            let rigid_params_arg = match rigid_params with
              | Some rp when is_rigid_top || not (VarSet.is_empty !rp) -> Some !rp
              | _ -> None in
            let packages, ((q, phi_res, sb_chi) as solution) =
              run_solver ~driver ~guard_budget:p.guard_budget ~mode:p.assertion_goals
                ~packages:new_ex_types ~written:written_opt
                ?rigid_params:rigid_params_arg ~preserve cn in
            let solved_packages = List.filter_map (fun (eid, _) ->
                Option.bind (Hashtbl.find_opt ex_type_chi eid) (fun cid ->
                    Option.map (fun s -> cid, s) (Hashtbl.find_opt sigma (Extype eid))))
                packages in
            (* A tentative cycle can inspect [scheme] before [finished]. *)
            let answer_tuple = lazy (with_numeric_range_error p.expr @@ fun () ->
              if is_rigid_top then answer_fn chi_id solution
              else
                let rp = match rigid_params with Some r -> !r | None -> VarSet.empty in
                let rpre = match rigid_preconds with Some r -> !r | None -> [] in
                (* The flexible retry only explains why a written type failed.
                   A restored index would hide that reason behind another one. *)
                let unconditional =
                  if defsig_sch <> None && not rigid_without_chi then VarSet.empty
                  else unconditional_indices ~entry:(sig_cn, t) cn in
                recursive_answer_full ~written ~drop_implied_written:(pat_loc = None)
                  ~rigid_params:rp ~rigid_preconds:rpre
                  ~unconditional bvs loc chi_id solution) in
            let scheme = lazy (let _, _, _, _, typ_sch = Lazy.force answer_tuple in typ_sch) in
            let top_naming = lazy (
              let _, _, more_sb, _, (vs, phi, ty) = Lazy.force answer_tuple in
              let names = add_vars vs (VarSet.union (fvs_formula phi) (fvs_typ ty)) in
              let elim =
                if is_rigid_top then VarMap.empty
                else VarMap.filter (fun v _ -> v <> delta && not (VarSet.mem v names)) more_sb in
              names, elim) in
            let finished = lazy (with_numeric_range_error p.expr @@ fun () ->
              let elim_extypes = concat_map (!) elim_cells in
              let nice_sb, sb_res, more_sb, sb, typ_sch = Lazy.force answer_tuple in
              (* Report-only inference for an item with a split retains an
                 unresolved result variable; plain holes and completed code
                 keep #261 unchanged. *)
              if not generalizes && not reports_split then refuse_generalization loc (x, typ_sch);
              refuse_recursive_package typ_sch;
              let top_names, top_elim = Lazy.force top_naming in
              let paired_packages = conditional_package_witness ~gamma:p.ctx.gamma ~name:x
                  ~scheme:typ_sch ~body:e ~opened:elim_extypes !paired_openings in
              let test_packages = if paired_packages = [] then [] else
                  fixed_test_packages ~gamma:p.ctx.gamma ~name:x typ_sch elim_extypes tests in
              let on_letrec, get_locals =
                if rigid_without_chi then None, (fun () -> [])
                else make_local_solved_collector ~res_sb:sb ~chi_sb:sb_chi local_written in
              let pruned = lazy (pruned_types q cn sb) in
              let e, scopes =
                annotate_expr_with_scopes ?on_letrec ~top_elim ~pruned q sb sb_chi nice_sb top_names e in
              let pkg_ws = package_witnesses !package_openings q sb scopes elim_extypes in
              let pkg_ws = paired_packages @ pkg_ws @ test_packages in
              let tests =
                List.map (annotate_expr ?on_letrec ~top_elim ~pruned q sb sb_chi nice_sb) tests in
              let ex_items =
                update_new_ex_types q packages (if is_rigid_top then sb else sb_res) sb_chi in
              let prov = if defsig <> None then Written else Inferred in
              let choices =
                if not has_index_sorts then
                  { no_choices with opened = elim_extypes; packages = pkg_ws }
                else
                  let gamma_item =
                    if pat_loc = None then (x, typ_sch) :: p.ctx.gamma
                    else p.ctx.gamma in
                  solved_index_witnesses ~typ_sorts ~cns_table ~extra_items:ex_items
                    ~gamma:gamma_item ~elim_extypes ~pkg_ws ~scheme:typ_sch ~e ~tests () in
              let copies = opened_copies ~declared:(declared_constructor ex_items)
                  !package_openings q elim_extypes @ !pattern_copies in
              let choices = with_views prov ex_items [x, typ_sch] {choices with copies} in
              let annot_item = match pat_loc with
                | Some lc ->
                  ILetVal (docu, PVar (x, lc), e, typ_sch, [x, typ_sch],
                           choices, prov, loc)
                | None ->
                  ILetRecVal (docu, x, e, typ_sch, tests,
                              choices, prov, loc) in
              let solved =
                if rigid_without_chi || (defsig_sch = None && not has_local_w) then
                  Contract.empty_item_solved
                else
                  let binder_images = match defsig_sch with
                    | Some wsch ->
                      top_binder_images ~sb_pre:sb_res ~nice_sb ~sb_post:more_sb wsch typ_sch
                    | None -> [] in
                  Contract.{ published_scheme = None;
                             binder_images;
                             locals = get_locals () } in
              Proposer.{
                bindings = [x, typ_sch];
                items = ex_items @ [annot_item];
                reusable_schemes = [];
              }, solved) in
            let holes = lazy (with_numeric_range_error p.expr @@ fun () ->
                match holes with
                | None -> []
                | Some recorded ->
                  let nice_sb, _, _, sb, typ_sch = Lazy.force answer_tuple in
                  let _, top_elim = Lazy.force top_naming in
                  let _, committed = Proposer.results driver in
                  let constructors =
                    constructors_of ~committed ~all_decls:declarations in
                  let pure_accessors = lazy (safe_projection_accessors ~constructors committed) in
                  reports_beside_holes ~item_cn:cn !recorded ~reports:(fun ~hole_goals ~item_cn recorded ->
                  hole_reports ~hole_goals ?guard_solver ?open_guard_inputs ~solved_packages
                    ?packed_matches:(Lazy.force packed) ~pure_accessors ~item_cn ?rigid_params:(Option.map (!) rigid_params) ~top_elim ~recursive:(pat_loc = None) ~own_chi:chi_id ~item:x ~scheme:typ_sch ~written:(defsig <> None)
                    ~rigid_top:is_rigid_top ~constructors q sb sb_chi nice_sb recorded)) in
            Solved_letrec {
              packages;
              scheme;
              used_combined = (p.fits.guard = NumDefs.Recover);
              finished;
              holes;
            } in
        let open Proposer in
        let base_layers = solve_item_layers ~propose_call ~refutation ~admitted ~refute_call () in
        let has_value_pattern_layers =
          new_ex_types = [] && not (written_result_is_package defsig) && lambda_depth e > 0 in
        (* Layer 6: value_patterns on failure. *)
        let layer6 =
          if not has_value_pattern_layers then []
          else [
            make_layer [
              {
                switch = Some Strategy.value_patterns;
                ask = On_failure (fun p fail ->
                    (* Check [peek_enabled] without marking reached so [-disable value_patterns]
                       skips forcing [value_families]. *)
                    match defsig_sch, fail.exn with
                    | Some (_, _, ty), (NoAnswer _ | Contradiction _)
                      when p.ctx.peek_enabled Strategy.value_patterns ->
                      (match value_patterns (Lazy.force p.ctx.value_families)
                               (fvs_typ ty) p.expr ty with
                       | [] -> None
                       | patterns ->
                         Some (fun () ->
                             Problem ({ p with value_patterns = patterns }, function
                                 | Ok ans -> Keep ans
                                 | Error retry_fail ->
                                   Fail (prefer_unreachable ~fail retry_fail))))
                    | _ -> None);
              };
            ];
          ] in
        (* Layer 7: combined_guards and value_patterns on answer in one layer
           over layers 1..6, so value_patterns never re-enters improvement. *)
        let layer7 =
          if not has_value_pattern_layers || is_rigid_top then []
          else [
            make_layer
              ~on_enter:(fun p ->
                  if pat_loc <> None && defsig = None then
                    { p with fits = { p.fits with guard = NumDefs.Observe (ref NumDefs.Unseen) } }
                  else p)
              [
                {
                  switch = Some Strategy.combined_guards;
                  ask = On_answer (fun p incumbent ->
                      let ans = found_value incumbent in
                      match p.fits.guard, answer_packages ans, answer_scheme ans with
                      | NumDefs.Observe seen, [], Some ((_, _ :: _, _) as old_scheme) when !seen = NumDefs.Possible ->
                        Some (fun () ->
                            let trial_p = { p with fits = { p.fits with guard = NumDefs.Recover } } in
                            Tentative (trial_p, function
                                | Ok cand ->
                                  let cand_ans = found_value cand in
                                  (match answer_packages cand_ans, safe_scheme cand_ans with
                                   | [], Some new_scheme
                                     when strictly_broader_guard old_scheme new_scheme ->
                                     Keep cand
                                   | _ -> Keep incumbent)
                                | Error _ -> Keep incumbent))
                      | _ -> None);
                };
                {
                  switch = Some Strategy.value_patterns;
                  ask = On_answer (fun p incumbent ->
                      (* Check [peek_enabled] without marking reached so [-disable value_patterns]
                         skips [Contract.covers_written_domain] and forcing [value_families]. *)
                      if not (p.ctx.peek_enabled Strategy.value_patterns) then None
                      else
                        let ans = found_value incumbent in
                        match answer_packages ans, answer_scheme ans with
                        | [], Some ((_, (_ :: _ as guard), ty) as best_scheme) ->
                          let covered = match defsig_sch with
                            | Some ((_, _ :: _, _) as written_scheme) ->
                              Contract.covers_written_domain written_scheme best_scheme
                            | _ -> false in
                          if covered then None
                          else
                            (match value_patterns (Lazy.force p.ctx.value_families)
                                     (fvs_formula guard) p.expr ty with
                             | [] -> None
                             | patterns ->
                               Some (fun () ->
                                   let guard_mode =
                                     if answer_used_combined ans then NumDefs.Recover else NumDefs.Ordinary in
                                   let trial_p = { p with value_patterns = patterns;
                                                          fits = { p.fits with guard = guard_mode } } in
                                   Tentative (trial_p, function
                                       | Ok cand ->
                                         let cand_ans = found_value cand in
                                         (match answer_packages cand_ans, safe_scheme cand_ans with
                                          | [], Some new_scheme
                                            when strictly_broader_guard best_scheme new_scheme ->
                                            Keep cand
                                          | _ -> Keep incumbent)
                                       | Error _ -> Keep incumbent)))
                        | _ -> None);
                };
              ];
          ] in
        (* Outer named-binding boundary: convert escaping Guard_search_limit to NoAnswer. *)
        let guard_limit_boundary =
          make_layer
            ~on_escape:(fun p exn ->
                match exn with
                | NumDefs.Guard_search_limit msg ->
                  Some { exn = NoAnswer (Num_sort, msg, None, expr_loc p.expr);
                         flags = Defs.save_solver_flags ();
                         last = p;
                         refuted = false }
                | _ -> None)
            [] in
        (* General plain-alias layer: written numeric alias opening (always
           available even with -no_cycles) and non-cyclic alias_reuse fallback. *)
        let alias_layer = match source with
          | [], LetVal (docu, (PVar (x, _) as pat), Var (y, lc), written, loc) ->
            let written_sch = Option.map (fun w -> w.scheme) written in
            let reuse old = Answer (direct_answer
                (build_alias_candidate ?witness:(identity_witnesses old)
                   docu pat y lc written_sch loc x old)) in
            [
              make_layer [
                {
                  switch = None;
                  ask = Instead (fun p ->
                      match List.assoc_opt y p.ctx.gamma, written_sch with
                      | Some old, Some s when covers_numeric_alias old s loc ->
                        Some (fun () ->
                            let (svs, _, _) as closed = closed_scheme s in
                            let witness = match numeric_scheme_renaming old s, closed with
                              | Some renaming, _ ->
                                identity_witnesses old
                                  ~enclosing:(fun v -> VarMap.find v renaming)
                              | None, (_, sphi, TCons (_, us)) ->
                                (try opening_witnesses ~premise:sphi ~outer:svs old us lc
                                 with Not_found -> None)
                              | None, _ -> None in
                            let solved =
                              if rigid_without_chi then Contract.empty_item_solved
                              else
                                Contract.{ empty_item_solved with
                                           binder_images = List.map (fun v -> v, TVar v) svs } in
                            Answer (direct_answer ~solved
                                      (build_alias_candidate ?witness docu pat y lc written_sch loc x s)))
                      | _ -> None);
                };
                {
                  switch = Some Strategy.alias_reuse;
                  ask = Instead (fun p ->
                      match List.assoc_opt y p.ctx.gamma, written_sch with
                      | Some old, None when eliminates_integer old ->
                        Some (fun () -> reuse old)
                      | _ -> None);
                };
                {
                  switch = Some Strategy.alias_reuse;
                  ask = On_failure (fun p fail ->
                      match List.assoc_opt y p.ctx.gamma, written_sch, fail.exn with
                      | Some old, None, NoAnswer _ -> Some (fun () -> reuse old)
                      | _ -> None);
                };
              ];
            ]
          | _ -> [] in
        let layers =
          base_layers @ layer6 @ layer7 @ [guard_limit_boundary] @
          alias_layer @ successor_layer @ extra_layers in
        Fun.protect
          ~finally:(fun () ->
              Option.iter (fun b ->
                  if Lazy.is_val b then GuardBudget.trace_guard_search_budget (Lazy.force b))
                guard_budget)
          (fun () -> item_reporting ~leaf ~layers base_p)
      | new_ex_types, LetVal (docu, p_pat, e, defsig, loc) ->
        let generalizes = is_value e in
        let defsig_sch = Option.map (fun w -> w.scheme) defsig in
        let is_rigid_top =
          rigid_without_chi &&
          (match defsig with Some { flexible = false; _ } -> true | _ -> false) in
        let vs, sig_cn, t = match defsig_sch with
          | None ->
            let a = fresh_typ_var () in
            [a], [], TVar a
          | Some sch -> sch in
        let written_vs =
          if is_rigid_top then add_vars vs (VarSet.union (fvs_typ t) (fvs_formula sig_cn))
          else VarSet.empty in
        let base_p = make_base_problem source remaining e [] None in
        let leaf p =
          Proposer.with_fits p.fits @@ fun () ->
          Proposer.with_let_reading p.lets @@ fun () ->
          Proposer.with_function_binding p.functions @@ fun () ->
          Proposer.with_index_reading p.indices @@ fun () ->
          with_numeric_range_error p.expr @@ fun () ->
            uses_pos_assertions := false;
            let package_openings = ref [] in
            let pattern_copies = ref [] in
            let holes = if reports_holes then Some (ref []) else None in
            let has_local_w = has_written_local p.expr in
            let local_written =
              if not rigid_without_chi && has_local_w then Some (ref []) else None in
            let rigid_params =
              if rigid_without_chi then Some (ref written_vs) else None in
            let is_arm, bs, exeqs, exphi, env, cn, (pat, e), elim_cell, preserve =
              constr_gen_let ~package_openings ~pattern_copies ?holes ?on_hole_obs ?local_written ~family_counts ~shadowed_scalars
                ~rigid_without_chi ?rigid_params ~written:sig_cn
                ~assertion_goals:p.assertion_goals p.ctx.gamma p_pat p.expr t in
            let packed = lazy (packed_matches p.expr [] e []) in
            let preserve = add_vars preserve
                (VarSet.union (fvs_typ t)
                   (VarSet.union (fvs_formula sig_cn) (fvs_formula exphi))) in
            let cn = impl sig_cn cn in
            let cn =
              if is_rigid_top then
                if VarSet.is_empty written_vs then cn else All (written_vs, cn)
              else
                (* Inference can specialize the written indices, just as it can
                   for a named binding. The resulting scheme generalizes them. *)
                if vs = [] then cn else Ex (vars_of_list vs, cn) in
            let rigid_params_arg = match rigid_params with
              | Some rp when is_rigid_top || not (VarSet.is_empty !rp) -> Some !rp
              | _ -> None in
            let packages, (q, phi, sb_chi) =
              run_solver ~driver ~guard_budget:None ~mode:p.assertion_goals
                ~packages:new_ex_types ~written:None
                ?rigid_params:rigid_params_arg ~preserve cn in
            let solved_packages = List.filter_map (fun (eid, _) ->
                Option.bind (Hashtbl.find_opt ex_type_chi eid) (fun cid ->
                    Option.map (fun s -> cid, s) (Hashtbl.find_opt sigma (Extype eid))))
                packages in
            let finish () =
              with_numeric_range_error p.expr @@ fun () ->
              let elim_extypes = !elim_cell in
              let nice_sb, sb_raw, sb, gvs, phi, res =
                if is_rigid_top then
                  let sb_res = discharge_rigid_residual ~written_vs ~sig_cn ~loc q phi in
                  let q_pub = { q with uni_v = fun v -> q.uni_v v && not (VarSet.mem v written_vs) } in
                  let more_sb, phi_pub = separate_subst ~bvs:written_vs ~apply:true q_pub sig_cn in
                  let sb_raw = update_sb ~more_sb sb_res in
                  let res = subst_typ more_sb t in
                  let phi_pub = round_published_bounds [res] (filter_ground_atoms phi_pub) in
                  let gvs = VarSet.elements (VarSet.union (fvs_formula phi_pub) (fvs_typ res)) in
                  VarMap.empty, sb_raw, sb_raw, gvs, phi_pub, res
                else
                  (* The body used the written guard as a premise. Its atoms can
                     fix an index even when the residual leaves it free. *)
                  let sb, phi = separate_subst ~bvs:preserve ~apply:true q
                      (phi @ formula_diff sig_cn phi) in
                  let res = subst_typ sb t in
                  let phi = round_published_bounds [res] phi in
                  let gvs = VarSet.elements (VarSet.union (fvs_formula phi) (fvs_typ res)) in
                  let nice_sb, (gvs, phi) = nice_ans ~fvs:(fvs_typ res) (gvs, phi) in
                  let sb_raw = sb in
                  let sb = hvsubst_sb nice_sb sb in
                  let res = hvsubst_typ nice_sb res in
                  nice_sb, sb_raw, sb, gvs, phi, res in
              let top_sch = gvs, phi, res in
              let pre_pack_top_sch = top_sch in
              let top_names = add_vars gvs (VarSet.union (fvs_formula phi) (fvs_typ res)) in
              let on_letrec, get_locals =
                if rigid_without_chi then None, (fun () -> [])
                else make_local_solved_collector ~res_sb:sb_raw ~chi_sb:sb_chi local_written in
              let pruned = lazy (pruned_types q cn sb) in
              let e, scopes = annotate_expr_with_scopes ?on_letrec ~pruned q sb sb_chi nice_sb top_names e in
              let exphi = subst_formula sb exphi in
              let exsb, exphi =
                try separate_subst ~bvs:(add_vars gvs preserve) ~apply:true q exphi
                with Contradiction (sort, _, _, _) when is_arm && sort <> Type_sort ->
                  (* An unreachable refutable pattern allowed through by
                     [-allow_dead_code] or [on_unreachable_arm] still needs
                     structural bindings for its pattern variables. The fallback
                     solves only [exeqs], the constructor-result equations
                     that bind them. [constr_gen_let]'s [type_cn] separately
                     checks that the scrutinee's type fits the pattern, with
                     indices erased, over fresh variables. Constraints the
                     constructors put on existential fields are dropped. *)
                  separate_subst ~bvs:(add_vars gvs preserve) ~apply:true q
                    (subst_formula sb exeqs) in
              let exsb = update_sb ~more_sb:exsb sb in
              let ex_items = update_new_ex_types q packages sb sb_chi in
              let more_items = ref [] in
              (* The facts of the pattern about the indices of a variable's type.
                 They keep each parameter of the package, whose value is known
                 where the package is used. A definition that is not a value has
                 no parameters, so its facts reach no further through one. *)
              let parameters = VarSet.diff (fvs_formula exphi) bs in
              let package_facts res =
                reachable_guard (fvs_typ res)
                  (if generalizes then exphi else
                     List.filter (fun a ->
                         let vs = fvs_atom a in
                         VarSet.disjoint vs parameters
                         || not (VarSet.disjoint vs (fvs_typ res))) exphi) in
              let fields = List.map (fun (x, res) ->
                  let res = subst_typ exsb res in
                  let facts = package_facts res in
                  x, (res, facts, reached_scheme ~keep:parameters facts res)) env in
              let hides (_, (res, _, (_, exphi))) =
                not (VarSet.is_empty (VarSet.inter bs (fvs_typ res)))
                || exphi <> [] in
              let packed_vars = List.map fst (List.filter hides fields) in
              let guard_scheme = field_scheme phi in
              let plain (x, (res, _, _)) =
                let gvs, phi = guard_scheme res in
                x, (VarSet.elements gvs, phi, res) in
              let pack (x, (res, facts, scheme)) =
                let gvs, phi = guard_scheme res in
                (* The type states the equations that this solves, except those
                   of the parameters, which every use of the package names. *)
                let solved (exvs, exphi) =
                  let more_sb, exphi =
                    separate_subst ~avoid:parameters ~bvs:(VarSet.union exvs gvs)
                      ~apply:true q exphi in
                  let res = subst_typ more_sb res in
                  exvs, more_sb, res, round_published_bounds [res] exphi in
                let exvs, more_sb, res, exphi =
                  try solved scheme
                  with Contradiction _ | NumDefs.Coefficient_overflow _ ->
                    (* A bound without its hidden index can fix an index of [res]
                       to a value that overflows there, or show that no integers
                       meet the facts. State the facts as they are. *)
                    VarSet.union (fvs_formula facts) (fvs_typ res), VarMap.empty, res,
                    round_published_bounds [res] facts in
                let sb = update_sb ~more_sb sb in
                let exvs = VarSet.diff exvs (vars_of_list [delta; delta']) in
                let gvs = VarSet.diff gvs (vars_of_list [delta; delta']) in
                let pvs = VarSet.diff exvs bs in
                let pvs = VarSet.filter (fun v -> VarSet.mem v written_vs || not (q.uni_v v)) pvs in
                let gvs = VarSet.elements (VarSet.diff gvs (VarSet.diff exvs pvs)) in
                let exvs = VarSet.elements exvs in
                let pvs = VarSet.elements pvs in
                let exvs = List.filter (fun v -> not (VarMap.mem v more_sb)) exvs in
                let hidden = List.filter (fun v -> not (List.mem v pvs)) exvs in
                let nice_ex, (_, exphi) =
                  nice_ans ~fvs:(add_vars pvs (fvs_typ res)) (hidden, exphi) in
                let res = hvsubst_typ nice_ex res in
                let exvs = List.map
                    (fun v -> try VarMap.find v nice_ex with Not_found -> v)
                    exvs in
                let ety_id = incr extype_id; !extype_id in
                let ety_n = Extype ety_id in
                let extydec = ITypConstr (None, ety_n, List.map var_sort pvs, None, loc) in
                let pts = List.map
                    (fun v -> try fst (VarMap.find v sb) with Not_found -> TVar v)
                    pvs in
                let extydef = IValConstr
                    (None, ety_n, exvs, exphi, [res], ety_n, pts, Inferred, loc) in
                more_items := extydef :: extydec :: !more_items;
                let ex_sch = exvs, exphi, [res], ety_n, pvs in
                Hashtbl.add sigma ety_n ex_sch;
                all_ex_types := (ety_id, loc) :: !all_ex_types;
                let ety = TCons (ety_n, List.map (fun v -> TVar v) pvs) in
                let pgvs, pphi = guard_scheme ety in
                let gvs = VarSet.elements (add_vars gvs pgvs) in
                let phi = phi @ List.filter (fun a -> not (List.mem a phi)) pphi in
                x, (gvs, phi, ety) in
              let typ_sch_ex field = if hides field then pack field else plain field in
              let typ_schs = List.map typ_sch_ex fields in
              let pat, e, top_sch =
                if packed_vars = [] then pat, e, top_sch else
                  let packed = List.map (fun (x, (_, _, ty)) ->
                      match ty with
                      | TCons ((Extype _ as k), _) when List.mem x packed_vars ->
                        Cons (k, [Var (x, loc)], loc)
                      | _ -> Var (x, loc)) typ_schs in
                  let gvs = List.fold_left (fun gvs (_, (vs, _, _)) -> add_vars vs gvs)
                      VarSet.empty typ_schs in
                  (* [phi] can relate the indices of two variables, which their
                     own schemes need not mention. An index that no variable
                     reaches stays out: the checker would need a witness for it. *)
                  let phi = reachable_guard gvs phi in
                  let gvs = VarSet.union gvs (fvs_formula phi) in
                  let tys = List.map (fun (_, (_, _, ty)) -> ty) typ_schs in
                  let vars = List.map (fun (x, _) -> PVar (x, loc)) typ_schs in
                  let p', body, ty = match vars, packed, tys with
                    | [v], [b], [ty] -> v, b, ty
                    | _ -> PCons (tuple, vars, loc), Cons (tuple, packed, loc),
                           TCons (tuple, tys) in
                  p', App (Lam (None, [pat, [], body], loc), e, loc),
                  (VarSet.elements gvs, phi, ty) in
              (* The definition's scheme is the one the checker tests, after
                 any hidden type has been packed. *)
              if not generalizes && not reports_split then
                List.iter (refuse_generalization loc)
                  ((item_name_of_pat p_pat, top_sch) :: typ_schs);
              List.iter (fun (_, sch) -> refuse_recursive_package sch) typ_schs;
              let pkg_ws =
                if packed_vars = [] then package_witnesses !package_openings q sb_raw scopes elim_extypes
                else [] in
              let choices =
                if not has_index_sorts then
                  { no_choices with opened = elim_extypes; packages = pkg_ws }
                else
                  solved_index_witnesses ~typ_sorts ~cns_table
                    ~extra_items:(ex_items @ List.rev !more_items)
                    ~gamma:p.ctx.gamma ~elim_extypes ~pkg_ws ~scheme:top_sch ~e
                    ~bound:(pat, typ_schs, loc) () in
              let prov = if defsig <> None then Written else Inferred in
              let items = ex_items @ List.rev !more_items in
              let copies = opened_copies ~declared:(declared_constructor items)
                  !package_openings q elim_extypes @ !pattern_copies in
              let choices = with_views prov items typ_schs {choices with copies} in
              let hole_reports = lazy (with_numeric_range_error p.expr @@ fun () ->
                  match holes with
                  | None -> []
                  | Some recorded ->
                    let _, committed = Proposer.results driver in
                    let constructors =
                      constructors_of ~committed ~all_decls:declarations in
                    let pure_accessors = lazy (safe_projection_accessors ~constructors committed) in
                    reports_beside_holes ~item_cn:cn !recorded ~reports:(fun ~hole_goals ~item_cn recorded ->
                  hole_reports ~hole_goals ?guard_solver ?open_guard_inputs ~solved_packages
                      ?packed_matches:(Lazy.force packed) ~pure_accessors ~own_typ:t ~item_cn ?rigid_params:(Option.map (!) rigid_params) ~top_elim:VarMap.empty ~item:(item_name_of_pat p_pat) ~scheme:top_sch
                      ~written:(defsig <> None) ~rigid_top:is_rigid_top ~constructors
                      q sb_raw sb_chi nice_sb recorded)) in
              let solved =
                if rigid_without_chi || (defsig_sch = None && not has_local_w) then
                  Contract.empty_item_solved
                else
                  let binder_images = match defsig_sch with
                    | Some wsch ->
                      top_binder_images ~sb_pre:sb_raw ~nice_sb ~sb_post:VarMap.empty
                        wsch pre_pack_top_sch
                    | None -> [] in
                  Contract.{ published_scheme = Some pre_pack_top_sch;
                             binder_images;
                             locals = get_locals () } in
              Proposer.{
                bindings = typ_schs;
                items = ex_items @ List.rev !more_items @
                        [ILetVal (docu, pat, e, top_sch, typ_schs,
                                  choices,
                                  prov, loc)];
                reusable_schemes = [];
              }, hole_reports, solved in
            Solved_letval { finish } in
        let layers =
          solve_item_layers
            ~propose_call:(fun _ -> [])
            ~refutation:(lazy None)
            ~admitted:(fun _ _ -> Admitted) () in
        item_reporting ~leaf ~layers base_p in
    let skip_diag_resolve = function
      | Contradiction (_, ("The written precondition is false"
                          | "Unsatisfiable integer precondition"), _, _) -> true
      | NoAnswer (_, "Could not witness satisfiability of numeric precondition", _, _) -> true
      | Contradiction (_, msg, _, _) when msg = unavailable_key_msg -> true
      (* Inferring the written constraint cannot make the arm's own agree. *)
      | Contradiction (_, msg, _, _) when msg = NumLogic.contradictory_arm_msg -> true
      | Contradiction (Num_sort, msg, _, _) when String.starts_with ~prefix:successor_bound_msg msg -> true
      | NoAnswer (_, msg, _, _) when msg = NumDefs.guard_search_limit_msg -> true
      | _ -> false in
    let prog_has_holes =
      on_holes <> None
      && List.exists (fun (_, item) -> struct_item_holes item <> []) prog in
    let pending_rigid_failure = ref None in
    let hole_diag_driver = ref None in
    let hole_saved_state = ref None in
    let ensure_hole_diag_driver () =
      match !hole_diag_driver with
      | Some d -> d
      | None ->
        hole_saved_state :=
          Some (Proposer.save ~include_constructors:true (),
                LatticeDefs.current_lattice (), Defs.save_solver_flags (),
                !Defs.deadcode_flag, !uses_pos_assertions);
        let d = Proposer.fork_for_diagnostics driver in
        hole_diag_driver := Some d;
        d in
    let bound_names = function
      | LetRecVal (_, x, _, _, _, _) | PrimVal (_, x, _, _, _) -> [x]
      | LetVal (_, p, _, _, _) -> pat_vars [] p
      | OrderDecl _ | LatticeDecl _ | TypConstr _ | PrimTyp _ | ValConstr _ -> [] in
    (* Follow the continuations [constr_gen_expr_with_arities] discards after
       [assert false] and [runtime_failure], keeping dependencies in the
       failure argument itself. *)
    let rec expr_uses_typed_var names = function
      | Var (x, _) -> Strings.mem x names
      | Num _ | String _ | AssertFalse _ | Hole _ -> false
      | NumCoef (_, a, _) | RuntimeFailure (a, _) -> expr_uses_typed_var names a
      | App (a, b, _) | NumAdd (a, b, _) ->
        expr_uses_typed_var names a || expr_uses_typed_var names b
      | Cons (_, args, _) -> List.exists (expr_uses_typed_var names) args
      | AssertLeq (a, b, c, _) | AssertEqty (a, b, c, _) ->
        expr_uses_typed_var names a || expr_uses_typed_var names b
        || expr_uses_typed_var names c
      | Letin (_, _, AssertFalse _, _, _) -> false
      | Letin (_, _, RuntimeFailure (a, _), _, _) -> expr_uses_typed_var names a
      | Letin (_, p, e1, e2, _) ->
        expr_uses_typed_var names e1
        || let names = List.fold_right Strings.remove (pat_vars [] p) names in
           not (Strings.is_empty names) && expr_uses_typed_var names e2
      | Letrec (_, _, x, e1, e2, _) ->
        let names = Strings.remove x names in
        not (Strings.is_empty names)
        && (expr_uses_typed_var names e1 || expr_uses_typed_var names e2)
      | Lam (_, cls, _) | ExLam (_, cls, _) ->
        List.exists (fun (p, guards, body) ->
            let names = List.fold_right Strings.remove (pat_vars [] p) names in
            not (Strings.is_empty names)
            && (List.exists (fun (a, b) ->
                    expr_uses_typed_var names a || expr_uses_typed_var names b) guards
                || expr_uses_typed_var names body)) cls in
    let item_uses names = function
      | _ when Strings.is_empty names -> false
      | LetRecVal (_, x, e, _, tests, _) ->
        let names = Strings.remove x names in
        not (Strings.is_empty names)
        && List.exists (expr_uses_typed_var names) (e :: tests)
      | LetVal (_, _, e, _, _) ->
        expr_uses_typed_var names e
      | OrderDecl _ | LatticeDecl _ | TypConstr _ | PrimTyp _ | ValConstr _ | PrimVal _ ->
        false in
    (* The items up to the last one that uses one of [names], directly or
       through a definition between them. *)
    let through_last_use names items =
      let _, _, kept = List.fold_left (fun (names, seen, kept) source ->
          let item = snd source in
          let seen = source :: seen in
          if item_uses names item then add_strings (bound_names item) names, seen, seen
          else List.fold_right Strings.remove (bound_names item) names, seen, kept)
          (names, [], []) items in
      List.rev kept in
    (* Runs [f] with a private driver and undoes what it does to the state. *)
    let diagnose ?bindings driver f =
      let saved_flags = Defs.save_solver_flags () in
      let saved_deadcode = !Defs.deadcode_flag in
      let saved_packages = Proposer.save () in
      let saved_uses_pos = !uses_pos_assertions in
      let saved_pass = !SearchConfig.last_solve_pass in
      Fun.protect
        ~finally:(fun () ->
            SearchConfig.last_solve_pass := saved_pass;
            Proposer.restore saved_packages;
            Defs.restore_solver_flags saved_flags;
            Defs.deadcode_flag := saved_deadcode;
            uses_pos_assertions := saved_uses_pos)
        (fun () ->
           fst (Strategy.preserving_reached (fun () ->
               f (Proposer.fork_for_diagnostics ?bindings driver)))) in
    (* Undoes the declarations that [f] makes among later items. *)
    let undeclaring f =
      let saved = Proposer.save ~include_constructors:true () in
      let saved_lattice = LatticeDefs.current_lattice () in
      let saved_declared = Hashtbl.copy declared in
      Fun.protect
        ~finally:(fun () ->
            Hashtbl.reset declared;
            Hashtbl.replace_seq declared (Hashtbl.to_seq saved_declared);
            LatticeDefs.set_lattice saved_lattice;
            Proposer.restore saved)
        f in
    (* Why inference refuses an item when it tests a claim, if it does. *)
    let confirming ?limit ~driver ordinal source rest =
      match GuardBudget.counting_charges ?limit (fun () ->
          infer_one ~ordinal ~driver ~rigid_without_chi:true
            ~run:Trace.Guard_confirmation ~on_written_schemes:Contract.refuse
            ~on_holes:(Some ignore) source rest) with
      | Some () -> None
      | None -> Some (`Out_of_budget, "the search stopped at this test's limit on numeric work")
      | exception (NoAnswer (_, msg, _, _) | Contradiction (_, msg, _, _)
                  | Report_toplevel (msg, _)) -> Some (`Refused, msg)
      | exception (NumDefs.Projection_limit _ | NumDefs.Guard_search_limit _
                  | NumDefs.Coefficient_overflow _) -> Some (`Refused, "numeric limit") in
    (* Many proposals are wrong, and inference then runs several searches to
       their limits. A definition that types with one needs far fewer steps. *)
    let with_fewer_steps f =
      let steps = !GuardBudget.abd_timeout_count in
      GuardBudget.abd_timeout_count := (steps + 9) / 10;
      Fun.protect ~finally:(fun () -> GuardBudget.abd_timeout_count := steps) f in
    let does_not_type name guard (why, msg) =
      (* The later lines of a message show types of the second run. *)
      why, Printf.sprintf "inference does not type %s with %s: %s"
        name guard (List.hd (String.split_on_char '\n' msg)) in
    (* The first of the items that inference refuses, with its refusal. *)
    let rec first_refused ?limit ~driver ordinal = function
      | [] -> None
      | source :: rest ->
        match confirming ?limit ~driver ordinal source rest with
        | None -> first_refused ?limit ~driver (ordinal + 1) rest
        | Some refusal -> Some (fst (struct_item_name_loc (snd source)), refusal) in
    let has_goals = lazy (check_guards && has_assert_false prog
                          && Proposer.peek_enabled driver Strategy.guard_erasure) in
    (* The comparison of the branches reads some requirements of the callers and
       of the branches, and not others. So a report that no guard is needed
       stands only when inference types the item with a guard that says nothing
       (#1200) and asks no more of the indices of the arguments (#1239), and an
       edit is offered only when inference types the item with it (#1199). The
       search may give up on such an item, so its refusal does not show that a
       guard is needed, or that the edit is wrong.
       [before] is the state that the item's own inference started from. That
       inference has solved the item's packages by the time of the report.
       An undecided report first gives way to the first of its proposals that
       inference accepts and that asks no more of the indices of the arguments
       (#1201). The proposal can still give an argument a narrower type, such as
       an integer where any type would do. Many right guards do, so it must leave
       the later definitions that use the item well typed.
       Then inference is asked whether a guard is needed at all (#1155, #1240).
       The comparison may not have settled that, since it reads the branches at
       the types that inference finds without them, and does not know what a
       recursive function that a branch defines returns.
       Nothing has then shown that the branches agree, and inference alone can
       accept two that differ. So the claim also needs the checker, which takes
       no other hole. Without the checker there is nothing to ask. A definition
       can type without a guard and still leave a local function with a
       requirement that a proposal removes, so a report can hold both the claim
       and the proposal's edit (#1308, #1385).
       A report on an unwritten [eif] that withholds its comparison proposes
       that comparison, as nothing before this has seen what the [eif] returns
       (#1385). *)
    let confirm_claim ~driver ~before ordinal (packages, item) rest r =
      let first_line msg = List.hd (String.split_on_char '\n' msg) in
      (* [typed] gets the values in scope of the item, and the driver that has
         inferred it. It runs before the state is restored. *)
      let infer_filled ?(proposed = false) ~typed guard filling item =
        (* The filling can bring arithmetic into a program without any, and that
           turns assertion goals off. Any definition can need them, before or
           after this one, and nothing here infers them all again (#1238). *)
        if not (can_use_assertion_goals [packages, item]) && Lazy.force has_goals then
          Error (`Refused, guard ^ " brings the first arithmetic into the program, and that turns off \
                                    the assertion goals that its assert false arms may need")
        else
        let bindings = match filling with
          | Says_nothing -> [unknown_guard, ([], [], TCons (booltype, []))]
          | Comparison _ -> [] in
        let answer = match item_non_value item with
          (* The edit can call a function in a definition that must be a value. *)
          | Some (msg, _) -> Error (`Refused, msg)
          | None -> preserving_fresh_ids @@ fun () ->
          diagnose ~bindings driver (fun driver ->
              Proposer.restore (Lazy.force before);
              let scope = Proposer.gamma driver in
              (* The item's other holes stay open, and their reports are not
                 needed. *)
              (* Only the question whether a guard is needed has a limit.
                 Refusing an edit would lose a guard that may be right, and a
                 proposal has fewer steps already. *)
              let limit = match filling, r.Holes.guard with
                | Comparison _, _ -> None
                | Says_nothing, Some { Holes.guard_outcome = Guard_undecided; _ } ->
                  Some !GuardBudget.undecided_confirmation_limit
                | Says_nothing, _ -> Some !GuardBudget.confirmation_limit in
              let infer () = confirming ?limit ~driver ordinal (packages, item) rest in
              match if proposed then with_fewer_steps infer else infer () with
              | None -> Ok (typed scope driver)
              | Some refusal -> Error refusal) in
        Result.map_error (does_not_type r.Holes.item guard) answer in
      (* [typed] can object to the type that inference finds. *)
      let unless_refused ?(typed = fun _ -> None) guard filling withdraw =
        match infer_filled ~typed:(fun _ driver -> typed driver) guard filling
                (fill_guard filling r.Holes.loc item) with
        | Ok None -> r
        | Ok (Some reason) | Error (_, reason) -> withdraw reason r in
      let unknown = function
        | Guard_if | Guard_eif -> "an unknown Boolean for the guard"
        | Guard_when -> "a guard that always holds" in
      let comparison edit =
        (* Parsing gives inference what an editor would put in the program, at
           the same place. *)
        let lexbuf = Lexing.from_string edit in
        Lexing.set_position lexbuf r.loc.beg_pos;
        let lhs, rhs = Parser.comparison Lexer.token lexbuf in
        Comparison (lhs, rhs) in
      let inferred driver =
        let values, committed = List.partition (function
            | ILetRecVal _ | ILetVal _ | IPrimVal _ -> true | _ -> false)
            (snd (Proposer.results driver)) in
        match List.rev values with
        | (ILetRecVal (_, _, _, scheme, _, _, _, _)
          | ILetVal (_, _, _, scheme, _, _, _, _) as item) :: _ ->
          Some (scheme, item, committed)
        | _ -> None in
      (* No filling changes a written type. *)
      let has_written_type = match item with
        | LetRecVal (_, _, _, Some { flexible = false; _ }, _, _)
        | LetVal (_, _, _, Some { flexible = false; _ }, _) -> true
        | _ -> false in
      let refused_later_use ?limit driver = undeclaring (fun () ->
          first_refused ?limit ~driver (ordinal + 1)
            (through_last_use (strings_of_list (bound_names item)) rest)) in
      (* An item without a written type can type at fewer arguments, where
         another guard might allow them all. A package in its type can also say
         less of the result than under another guard. And the hole hides the arms
         of an unwritten [eif] from inference, so an argument can get a narrower
         type once the hole is filled, even if the package never leaves the item.
         In both cases the later definitions that use the item decide. The checker
         sees only the types of the earlier values, whose definitions can have
         holes. *)
      let holds_without_guard kind opened scope driver = match inferred driver with
        | Some (filled, item, committed) ->
          let earlier = List.rev_map (fun (x, sch) ->
              IPrimVal (None, x, sch, Left "", dummy_loc)) scope in
          let later_uses_decide =
            not has_written_type
            && (kind = Guard_eif || Contract.scheme_has_extype filled) in
          if not (keeps_domain ~opened filled) then Ok false
          else
            let refused =
              if later_uses_decide then
                refused_later_use ~limit:!GuardBudget.undecided_confirmation_limit driver
              else None in
            (match refused with
             | Some (name, refusal) -> Error (does_not_type name (unknown kind) refusal)
             | None ->
               Result.map_error (fun msg -> `No_check, msg)
                 (Proposer.checker_agrees ~declarations (committed @ earlier @ [item])))
        | None -> Ok false in
      let keeps_arguments driver =
        has_written_type
        || match r.item_scheme, inferred driver with
        | Some opened, Some (filled, _, _) -> keeps_domain ~opened filled
        | _ -> false in
      (* Why the type that inference finds with a guard is no good to the
         callers, if it is not. *)
      let fails_callers guard _ driver =
        if has_written_type then None
        else if not (keeps_arguments driver) then
          Some (guard ^ " may narrow the inferred type of " ^ r.item)
        else Option.map (fun (name, refusal) -> snd (does_not_type name guard refusal))
            (refused_later_use driver) in
      (* Adds to a report the type that inference without a guard has found. The
         packages of that type exist only in the state of that inference. *)
      let with_type_of driver = match inferred driver with
        | None -> Fun.id
        | Some (filled, _, _) ->
          let state = Proposer.save () in
          fun r -> match r.Holes.item_scheme, r.guard with
            | None, _ | _, None -> r
            | Some opened, Some { Holes.item_type; _ } ->
              undeclaring (fun () ->
                  Proposer.restore state;
                  Holes.with_scheme_without_guard
                    (Holes.one_line pr_typscheme
                       (named_like ~opened ~at_hole:item_type ~used:(shown_vars r) filled)) r) in
      (* The proposal [p], or why it is not offered. *)
      let tested p = match p.Holes.guard with
        | Some { Holes.guard_edit = Some edit; _ } ->
          let guard = "this guard" and filling = comparison edit in
          (match infer_filled ~proposed:true ~typed:(fails_callers guard) guard filling
                   (fill_guard filling r.loc item) with
           | Ok None -> Ok p
           | Ok (Some reason) | Error (_, reason) -> Error reason)
        | _ -> Error "the proposal has no edit" in
      let proposal r =
        List.find_map (fun p -> Result.to_option (tested p)) (Lazy.force r.Holes.proposals) in
      let ask_undecided kind own_reason =
        match fill_guard Says_nothing r.Holes.loc item, r.item_scheme with
        | item, Some opened when !Checker.enabled && struct_item_holes item = [] ->
          (match Result.join (infer_filled ~typed:(holds_without_guard kind opened)
                                (unknown kind) Says_nothing item) with
           | Ok true -> Holes.claim_not_needed r
           (* The item types without a guard, and only the checker could still
              object. *)
           | Error (`No_check, msg) -> Holes.withdraw_not_needed (first_line msg) r
           (* The comparison's reason still says why no guard is offered. *)
           | Error (`Out_of_budget, reason) ->
             Holes.withdraw_not_needed
               (String.concat "; " (Option.to_list own_reason @ [reason])) r
           | Ok false | Error (`Refused, _) -> r)
        | _ -> r in
      match r.Holes.guard with
      | Some { Holes.guard_outcome = Guard_not_needed; guard_kind; _ } ->
        (* Another guard might allow the arguments that the item loses. The
           comparison of the two types can also be inconclusive. *)
        let show_type = ref Fun.id in
        let typed driver =
          if keeps_arguments driver then None
          else (
            show_type := with_type_of driver;
            Some (unknown guard_kind ^ " may narrow the inferred type of " ^ r.item)) in
        let r = unless_refused ~typed (unknown guard_kind) Says_nothing
            Holes.withdraw_not_needed in
        !show_type (match r.guard, proposal r with
         | _, None -> r
         | Some { Holes.guard_outcome = Guard_not_needed; _ }, Some proposed ->
           Holes.claim_not_needed proposed
         | _, Some proposed -> proposed)
      | Some { Holes.guard_outcome = Guard_undecided; guard_kind; guard_reason; _ } ->
        (match proposal r with
         | None -> ask_undecided guard_kind guard_reason
         | Some proposed ->
           match (ask_undecided guard_kind guard_reason).guard with
           | Some { Holes.guard_outcome = Guard_not_needed; _ } ->
             Holes.claim_not_needed proposed
           | _ -> proposed)
      | Some { Holes.guard_edit = Some edit; _ } ->
        unless_refused "this guard" (comparison edit) Holes.withhold_edit
      | Some { Holes.guard_outcome = Guard_abduced; _ } ->
        (* At most one proposal, the comparison that the report shows. *)
        (match Lazy.force r.Holes.proposals with
         | [] -> r
         | p :: _ -> match tested p with
           | Ok proposed -> proposed
           | Error reason -> Holes.withhold_edit reason r)
      | _ -> r in
    let current_prog = ref prog in
    (* A definition without its written type, if inference can go on from here
       with it. The definitions before it must not have used that type. They can
       in three ways: a package in it is known from the start, a recursive value
       looks at the written types of its later aliases ([Cycles.cycle_callers]),
       and a program with order or lattice sorts asks for more witnesses, which
       [program_with] checks. *)
    let without_written (packages, item) = match item with
      | LetRecVal (docu, x, e, Some { scheme; _ }, tests, loc)
        when not (Contract.scheme_has_extype scheme) ->
        Some (packages, LetRecVal (docu, x, e, None, tests, loc))
      | LetVal (_, PVar _, Var _, _, _) -> None
      | LetVal (docu, (PVar _ as p), e, Some { scheme; _ }, loc)
        when not (Contract.scheme_has_extype scheme) ->
        Some (packages, LetVal (docu, p, e, None, loc))
      | _ -> None in
    let program_with source dropped =
      let prog = List.map (fun s -> if s == source then dropped else s) !current_prog in
      if program_has_index_sorts prog <> has_index_sorts then None else Some prog in
    let rec run_item ordinal source rest =
      let active_driver = Option.value !hole_diag_driver ~default:driver in
      let before = lazy (Proposer.save ()) in
      if on_holes <> None && struct_item_holes (snd source) <> [] then
        ignore (Lazy.force before);
      let on_holes driver = Option.map (fun report rs ->
          report (List.map (confirm_claim ~driver ~before ordinal source rest) rs))
          on_holes in
      let infer () =
        infer_one ~ordinal ~driver:active_driver ~rigid_without_chi:true
          ~run:Trace.Item_itself ~on_written_schemes
          ~on_holes:(on_holes active_driver) source rest;
        true in
      (* The same definition without its written type, after [exn]. *)
      let retry_without_written () = match drop_written, without_written source with
        | None, _ | _, None -> fun _ -> None
        | Some agrees, Some dropped ->
          let restore_names = save_fresh_names () and flags = Defs.save_solver_flags () in
          fun exn ->
            Option.bind (program_with source dropped) (fun prog ->
                if not (agrees (snd source) exn) then None
                else Some (fun () ->
                    current_prog := prog;
                    restore_names ();
                    Defs.restore_solver_flags flags;
                    run_item ordinal dropped rest)) in
      if not (item_has_rigid_written source) then infer ()
      else
        let retry_without_written = retry_without_written () in
        match infer () with
        | committed -> committed
        | exception exn ->
          let backtrace = Printexc.get_raw_backtrace () in
          match retry_without_written exn with
          | Some retry -> retry ()
          | None ->
          if not (match exn with NoAnswer _ | Contradiction _ -> true | _ -> false)
          || is_unreachable_arm exn then
            Printexc.raise_with_backtrace exn backtrace
          else
          if prog_has_holes then (
            (* Report-only hole mode continues past a failing rigid item so
               later items' holes are still reported before the deferred
               rigid refusal fires (#432, #468). Keep diagnostic commits on a
               private driver and restore full [sigma]/[Proposer] state on exit.
               When [skip_diag_resolve exn] holds (e.g. an uninhabited or
               inconclusive precondition), skip the flexible retry for this
               item and still continue to later independent items. *)
            if !pending_rigid_failure = None then
              pending_rigid_failure := Some exn;
            let diag_driver = ensure_hole_diag_driver () in
            if skip_diag_resolve exn then false else (
              try
                infer_one ~ordinal ~driver:diag_driver
                  ~rigid_without_chi:false ~run:Trace.Flexible_retry
                  ~on_written_schemes ~on_holes:(on_holes diag_driver) source rest;
                true
              with NoAnswer _ | Contradiction _ | Report_toplevel _
                 | NumDefs.Projection_limit _ | NumDefs.Guard_search_limit _ ->
                raise exn))
          else if skip_diag_resolve exn then
            raise exn
          else (
            (* Diagnostic-only flexible re-solve on native rigid failure: names
               missing atoms via [Contract.check_item] without committing,
               polluting solver flags, mutating [sigma], or marking strategies
               reached. *)
            let diag_verdicts = ref [] in
            let diag_ok = diagnose driver (fun diag_driver ->
                try
                  infer_one ~ordinal ~driver:diag_driver
                    ~rigid_without_chi:false ~run:Trace.Flexible_retry
                    ~on_written_schemes:(fun vs -> diag_verdicts := !diag_verdicts @ vs)
                    ~on_holes:None source rest;
                  true
                with NoAnswer _ | Contradiction _ | Report_toplevel _
                   | NumDefs.Projection_limit _ | NumDefs.Guard_search_limit _ ->
                  false) in
            if diag_ok && !diag_verdicts <> [] then
              on_written_schemes !diag_verdicts;
            raise exn) in
    let rec infer_items ordinal = function
      | [] -> ()
      | source :: rest ->
        let item = snd source in
        let name, loc = struct_item_name_loc item in
        (* A size limit that escapes the item's search names the item. *)
        let committed =
          not (item_uses !unavailable item) &&
          try NumDefs.locate_size_limit name loc (fun () -> run_item ordinal source rest)
          with Not_found ->
            let backtrace = Printexc.get_raw_backtrace () in
            raise (Internal_inference_error (name, loc, backtrace)) in
        if not committed then unavailable := add_strings (bound_names item) !unavailable
        else (
          if not (Strings.is_empty !unavailable) then
            unavailable := List.fold_right Strings.remove (bound_names item) !unavailable;
          match on_hole_commit with
          | Some notify when prog_has_holes && struct_item_holes item <> [] -> notify loc
          | _ -> ());
        infer_items (ordinal + 1) rest in
    Fun.protect
      ~finally:(fun () ->
          match !hole_saved_state with
          | None -> ()
          | Some (saved, saved_lat, flags, dc, up) ->
            Proposer.restore saved;
            LatticeDefs.set_lattice saved_lat;
            Defs.restore_solver_flags flags;
            Defs.deadcode_flag := dc;
            uses_pos_assertions := up)
      (fun () ->
         infer_items 0 prog;
         Option.iter raise !pending_rigid_failure);
    if !time_toplevel then
      Format.printf "@\nTotal time %.3fs@\n" (Sys.time () -. start_time);
    Proposer.results driver in
  let extra_commit = Option.value on_commit ~default:ignore in
  match accept with
  | Some accept -> run_with accept extra_commit
  | None when check ->
    Checker.with_session ~declarations (fun session ->
        let on_commit items =
          Checker.commit_items session items;
          extra_commit items in
        let res = run_with (Proposer.checker_accept session) on_commit in
        Checker.finish_session session;
        res)
  | None -> run_with (fun _ -> Proposer.Accepted) extra_commit


(** {2 Normalization} *)

type branch = Terms.formula * Terms.formula
type arm_premise = Terms.formula * Terms.formula * Defs.loc
type rigid_inhab = Terms.formula * Terms.formula * Terms.formula * Defs.loc

let rec remove_qns = function
  | All (_, cn) | Ex (_, cn) -> remove_qns cn
  | (A _ | ArmCheck _ | RigidInhab _) as cn -> cn
  | And cns -> And (List.map remove_qns cns)
  | Or (b0, disjs, cn) ->
    Or (b0, List.map
          (fun (bs, c_cn, d, tr) -> bs, remove_qns c_cn, d, tr) disjs,
        remove_qns cn)
  | Impl (prem, concl) -> Impl (prem, remove_qns concl)

let prenexize_with_prefix cn =
  let quant = Hashtbl.create 64 in
  let upward = Hashtbl.create 64 in
  let univars = Hashtbl.create 32 in
  let allvars = Hashtbl.create 64 in
  let parent_param = Hashtbl.create 32 in
  let find_parent v =
    try Hashtbl.find parent_param v with Not_found -> v in
  let copy_quant ~src ~dst =
    Hashtbl.replace parent_param dst (find_parent src);
    Hashtbl.replace quant dst (Hashtbl.find quant src);
    if Hashtbl.mem univars src
    then Hashtbl.replace univars dst (Hashtbl.find univars src)
    else Hashtbl.remove univars dst in
  let same_as v1 v2 =
    if Hashtbl.mem quant v1 then copy_quant ~src:v1 ~dst:v2
    else if Hashtbl.mem quant v2 then copy_quant ~src:v2 ~dst:v1
    else (
      (*[* Format.printf "same_as: unknown vars %s, %s@\n%!"
        (var_str v1) (var_str v2); *]*)
      assert false) in
  let cmp_v v1 v2 =
    if find_parent v1 = find_parent v2 then Same_params
    else
      match Hashtbl.find_opt quant v1, Hashtbl.find_opt quant v2 with
      | Some id1, Some id2 ->
        if id1 < id2 then Left_of
        else if id1 = id2 then Same_quant
        else Right_of
      | None, None -> Same_quant
      | None, Some _ -> Right_of
      | Some _, None -> Left_of in
  let uni_v v =
    try Hashtbl.find univars v with Not_found -> false in
  let upward_of v1 v2 =
    try Hashtbl.find upward (v1, v2) with Not_found -> false in
  let current_id = ref 0
  and blocks = ref []
  and block_vs = ref VarSet.empty
  and change = ref true and at_uni = ref true in
  let q_add_vars upvs vs =
    let fresh = VarSet.filter (fun v -> not (Hashtbl.mem allvars v)) vs in
    if not (VarSet.is_empty fresh) then (
      if !at_uni then VarSet.iter (fun v -> Hashtbl.add univars v true) fresh;
      let v_id = !current_id in
      VarSet.iter (fun v ->
          Hashtbl.add quant v v_id; Hashtbl.add allvars v ();
          VarSet.iter (fun up -> Hashtbl.add upward (up, v) true)
            upvs)
        fresh;
      block_vs := VarSet.union fresh !block_vs;
      change := true) in
  let alternate () =
    incr current_id;
    change := false; at_uni := not !at_uni in
  let rec aux upvs = function
    | (All (vs, cn) | Ex (vs, cn))
      when VarSet.is_empty vs ->
      aux upvs cn
    | (All (vs, cn) | Ex (vs, cn))
      when Hashtbl.mem allvars (VarSet.choose vs) ->
      aux (VarSet.union vs upvs) cn
    | All (vs, cn) when !at_uni ->
      (* A variable of the same block can still enclose the ones below it. *)
      q_add_vars upvs vs; aux (VarSet.union vs upvs) cn
    | Ex (vs, cn) when not !at_uni -> q_add_vars upvs vs; aux upvs cn
    | (All _ | Ex _ | A _ | ArmCheck _ | RigidInhab _) -> ()
    | And cns -> List.iter (aux upvs) cns
    | Or (v, disjs, subcn) ->
      let skip = Hashtbl.mem allvars v in
      if not skip && !at_uni then q_add_vars upvs (VarSet.singleton v);
      let upvs = List.fold_left
          (fun acc (bs, cn, prem, tr) ->
             aux upvs cn;
             if not skip && !at_uni then q_add_vars upvs bs;
          VarSet.union bs acc)
          (VarSet.add v upvs) disjs in
      if skip || !at_uni then aux upvs subcn
    | Impl (prem, concl) -> aux upvs concl in
  let pass () =
    alternate ();
    block_vs := VarSet.empty;
    aux VarSet.empty cn;
    if not (VarSet.is_empty !block_vs) then
      let blk = if !at_uni then NumQuery.Forall !block_vs
        else NumQuery.Exists !block_vs in
      blocks := blk :: !blocks in
  let rec loop () = pass (); if !change then loop () in
  (* An empty initial existential block can precede an outer universal. *)
  pass ();
  loop ();
  (* The tables that [same_as] changes. *)
  let checkpoint () =
    let quant = hashtbl_checkpoint quant
    and univars = hashtbl_checkpoint univars
    and parent_param = hashtbl_checkpoint parent_param in
    fun () -> quant (); univars (); parent_param () in
  {cmp_v; uni_v; same_as; checkpoint; upward_of;
   b_renaming = (fun _ -> VarMap.empty)},
  List.rev !blocks,
  remove_qns cn

let prenexize cn =
  let q, _, cn = prenexize_with_prefix cn in
  q, cn

(* Step IDs in a [guard_premise] follow a signed convention that both guard
   analysis ([record_guard]) and numeric reachability depend on: implication
   and source-arm IDs are positive ([next_arm_id]), while [let]-opening and
   synthetic entry-clash step IDs are negative ([fresh_step]). *)
type guard_premise = (int * formula) list

type arm_step = int * formula * formula * formula * formula * VarSet.t

type 'a guarded_br = {
  steps : guard_premise;
  guard_cnj : formula;
  prem : formula;
  concl : 'a;
  entry_clash : formula -> (int * atom * formula) option;
  arm_opens : formula;
  arm_facts : formula;
  arm_prems : arm_step list;
}

(* Inherit a parent clash (evaluated without this implication's own premise
   atoms so a live ancestor never claims a child's self-contradictory
   pattern) or find an intrinsic clash between the enclosing entry guard and
   [prem]. Each implication allocates a fresh id so branches discharged by
   the same dead arm are validated together. Excluding clashes that unify on
   their own skips non-intrinsic pairs such as "Should not be existential". *)
let make_entry_clash q ~next_arm_id ~own_prem parent_clash entry_guard =
  let unify = solve ~use_quants:false q in
  let unifies cnj =
    match unify cnj with
    | _ -> true
    | exception Contradiction _ -> false in
  let id = incr next_arm_id; !next_arm_id in
  id, fun prem ->
    let parent_prem =
      List.filter (fun a -> not (List.exists (fun o -> o == a) own_prem)) prem in
    match parent_clash parent_prem with
    | Some _ as clash -> clash
    | None ->
      if prem = [] || not (unifies entry_guard) then None
      else
        match unify (entry_guard @ prem) with
        | _ -> None
        | exception Contradiction (_, _, Some (t1, t2), loc) ->
          let clash = Eqty (t1, t2, loc) in
          if unifies [clash] then None else Some (id, clash, entry_guard)
        | exception Contradiction _ -> None

(* The place to blame for the clash of the arm whose premise is [own]: the
   nested patterns that do not fit [entry_guard] and the rest of [prem]. If two
   patterns disagree and the body allows either to go, it covers both. There is
   none when the [body] of the arm fails without them. There is also none when
   the code around the arm gives a type to a universal variable, which a written
   type has, and no enclosing pattern gives it one. That code can be what is
   wrong, whatever the arm says. *)
let clashing_pattern q ~entry_guard ~prem ~body own =
  let types cnj = match solve ~use_quants:false q cnj with
    | {cnj_typ; _} -> Some cnj_typ
    | exception Contradiction _ -> None in
  let own, outer = List.partition (fun a -> List.memq a own) prem in
  (* The type of a definition under inference is universal too, but open. *)
  let inferred = fvs_formula (List.filter (function
      | PredVarU _ | PredVarB _ -> true | _ -> false) prem) in
  let sound around = match types outer with
    | None -> false
    | Some known ->
      VarMap.for_all (fun v (t, _) ->
          not (q.uni_v v) || VarSet.mem v inferred || VarMap.mem v known
          || match t with TVar w -> not (q.uni_v w) | _ -> false) around in
  (* A wide pattern has too many pairs of places to try them all. *)
  let tries = ref 1000 in
  let exception Too_many in
  let try_out f cnj =
    if !tries = 0 then raise Too_many;
    decr tries;
    f cnj in
  let fits cnj = try_out (fun cnj -> types cnj <> None) (entry_guard @ outer @ cnj) in
  (* The search for a model of an order or a lattice has no bound but the
     number of variables. *)
  let possible = try_out (fun cnj ->
      match solve ~use_quants:false q cnj with
      | sep ->
        if VarSet.cardinal (fvs_formula
            (OrderLogic.formula_of_sort sep.cnj_ord
             @ LatticeLogic.formula_of_sort sep.cnj_lat)) > 12 then raise Too_many;
        Result.is_ok (check_sep_sat sep)
      | exception Contradiction _ -> false) in
  (* The facts and what the body asks of every branch, if it can hold with some
     reading of every [let]. Two branches that can be entered together have to
     agree. *)
  let rec allowed facts cns =
    let rec split (cnj, impls, lets) = function
      | [] -> cnj, impls, lets
      | A atoms :: cns -> split (atoms @ cnj, impls, lets) cns
      | (ArmCheck _ | RigidInhab _) :: cns -> split (cnj, impls, lets) cns
      | And more :: cns -> split (cnj, impls, lets) (more @ cns)
      | (Impl ([], cn) | All (_, cn) | Ex (_, cn)) :: cns -> split (cnj, impls, lets) (cn :: cns)
      | Impl (prem, cn) :: cns -> split (cnj, (prem, cn) :: impls, lets) cns
      | Or (_, disjs, cn) :: cns -> split (cnj, impls, (disjs, cn) :: lets) cns in
    let cnj, impls, lets = split ([], [], []) cns in
    let facts = cnj @ facts in
    let reading facts (disjs, cn) =
      List.find_map (fun (_, choice, link, _) -> allowed (link @ facts) [choice; cn]) disjs in
    let rec all_read facts = function
      | [] -> Some facts
      | cns :: lets -> Option.bind (reading facts cns) (fun facts -> all_read facts lets) in
    let rec all_agree earlier = function
      | [] -> true
      | (prem, cn) :: impls ->
        possible (prem @ facts) &&
        match allowed (prem @ facts) [cn] with
        | None -> false
        | Some asked ->
          List.for_all (fun (prem', asked') ->
              not (possible (prem @ prem' @ facts)) || possible (asked @ asked')) earlier
          && all_agree ((prem, asked) :: earlier) impls in
    if List.exists (function CFalse _ -> true | _ -> false) cnj then Some facts
    else if possible facts && all_agree [] impls then all_read facts lets
    else None in
  let body_allows cnj = allowed (cnj @ entry_guard @ outer) [body] <> None in
  let blame () =
    let place a = Option.value (atom_loc a).stated_by ~default:(atom_loc a) in
    let size {beg_pos; end_pos; _} = end_pos.pos_cnum - beg_pos.pos_cnum in
    (* From the outside in, and what a constructor declares before its type, so
       that a binder keeps the type that its place gives it. *)
    let order a = - size (place a), (atom_loc a).stated_by = None in
    let kept, culprits = List.fold_left (fun (kept, culprits) a ->
        if fits (a :: kept) then a :: kept, culprits else kept, a :: culprits)
        ([], []) (List.stable_sort (fun a b -> compare (order a) (order b)) own) in
    if culprits = [] || not (body_allows kept) then None else
      let within outer inner = same_loc (loc_union outer inner) (loc_union outer outer) in
      let instead_of culprit = List.filter (fun a ->
          not (within (place a) (place culprit))
          && body_allows (culprit :: List.filter (fun b ->
              not (same_loc (place b) (place a))) kept)) kept in
      match List.map place (culprits @ List.concat_map instead_of culprits) with
      | [] -> None
      | first :: rest -> Some (List.fold_left loc_union first rest) in
  if not (Option.fold ~none:false ~some:sound (types entry_guard)) then None
  else try blame () with Too_many -> None

type live_arm_branch = {
  live_scope : Ints.t;
  live_premise : formula;
  live_conclusion : formula;
}

type dead_arm_group_branch = {
  scope : Ints.t;
  arm_path : arm_step list;
  openings : formula;
  obligations : formula;
  conclusion : formula;
}

type dead_arm_branch = {
  arm_id : int;
  entry_guard : formula;
  premise : formula;
  branch : dead_arm_group_branch;
}

type dead_arm_entry = {
  guard : formula;
  own_premise : formula;
  link : formula;
  returns : VarSet.t;
  premise : formula;
  branch : dead_arm_group_branch;
}

let check_dead_arms ?dead_arm_obl_max q ~bvs ~ordinary_let_bvs ~chi_rec ~live_arm_brs ~dead_arm_brs =
  (* Validate each discharged dead arm as a unit after all [let] disjuncts
     have settled. Refuse unresolved local recursive
     calls and body obligations that specialize or escape universal
     witnesses; preserve nonconflicting entry bindings (substituting before
     constructor/arrow decomposition) while dropping the dead match's own
     enclosing return-type variable; validate against compatible enclosing
     live branches (refusing when multiple enclosing branches jointly
     specialize the dead body); accumulate jointly compatible live inner
     branches in groups; and recurse on nested dead inner arms grouped by
     step id. Strip [NotEx] atoms, which [solve_dsj] checks and
     [simplify_brs] drops. *)
  let strip_notex = List.filter (function NotEx _ -> false | _ -> true) in
  let strip_ret ret_vars atoms =
    if VarSet.is_empty ret_vars then atoms
    else
      List.filter (fun a -> VarSet.is_empty (VarSet.inter ret_vars (fvs_atom a)))
        atoms in
  let is_rigid v = q.uni_v v && not (VarSet.mem v bvs) in
  let find_lat_witness poset ~premise ~scope ~hidden req =
    SearchConfig.find_lattice_witness ~poset ~premise ~scope ~hidden req in
  let module State = struct
    type t = {
      sb : subst;
      ord : OrderLogic.state;
      ord_assumptions : OrderLogic.state;
      ord_obligations : OrderDefs.formula;
      lat : LatticeLogic.state;
      lat_assumptions : LatticeLogic.state;
      lat_obligations : LatticeDefs.formula;
      assumptions : NumDefs.formula;
      obligations : NumDefs.formula;
    }
    let numeric st = st.assumptions @ st.obligations
  end in
  let open State in
  let max_rows = !GuardBudget.search_max_rows in
  let dedup eq atoms =
    List.rev
      (List.fold_left (fun acc a ->
           if List.exists (eq a) acc then acc else a :: acc)
         [] atoms) in
  let append_unique eq atoms existing =
    List.fold_left (fun acc a ->
        if List.exists (eq a) acc then acc else a :: acc)
      existing atoms in
  let non_sort_atoms atoms =
    List.filter (function Terms.A _ -> false | _ -> true) atoms in
  let empty_ord = OrderLogic.satisfiable_exn (OrderDefs.current_order ()) [] in
  let empty_lat = LatticeLogic.satisfiable_exn (LatticeDefs.current_lattice ()) [] in
  let empty_state = {
    sb = VarMap.empty;
    ord = empty_ord; ord_assumptions = empty_ord; ord_obligations = [];
    lat = empty_lat; lat_assumptions = empty_lat; lat_obligations = [];
    assumptions = []; obligations = [];
  } in
  let extend_state_info ?(use_quants = false) ?(as_obligation = false)
      ~check_body st atoms =
    let {sb; ord = ord_st; lat = lat_st; _} = st in
    let {cnj_typ; cnj_num; cnj_ord; cnj_lat; cnj_so} =
      if use_quants || check_body then
        solve ~use_quants:true ~bvs ~sb q atoms
      else solve ~use_quants:false ~sb q atoms in
    if check_body then
      List.iter (function
          | PredVarU (id, t, lc) when Hashtbl.mem chi_rec id ->
            let is_unused_anchor = match t with
              | TVar v -> not (VarMap.mem v cnj_typ)
              | _ -> false in
            if not is_unused_anchor then
              raise (Report_toplevel
                       ("Dead-arm validation cannot decide unresolved local recursive call",
                        Some lc))
          | _ -> ())
        cnj_so;
    let is_obl = check_body || as_obligation in
    let ord_poset = OrderDefs.current_order () in
    let ord_new =
      List.filter (fun a -> not (OrderLogic.implies_atom ord_poset ord_st a)) cnj_ord in
    let ord_st' =
      if ord_new = [] then ord_st
      else OrderLogic.satisfiable_exn ord_poset ~state:ord_st ord_new in
    let ord_assumptions' =
      if is_obl || cnj_ord = [] then st.ord_assumptions
      else
        let a_new =
          List.filter
            (fun a -> not (OrderLogic.implies_atom ord_poset st.ord_assumptions a))
            cnj_ord in
        if a_new = [] then st.ord_assumptions
        else OrderLogic.satisfiable_exn ord_poset ~state:st.ord_assumptions a_new in
    let ord_obligations' =
      if is_obl then append_unique OrderDefs.eq_atom cnj_ord st.ord_obligations
      else st.ord_obligations in
    let lat_poset = LatticeDefs.current_lattice () in
    let lat_new =
      List.filter (fun a -> not (LatticeLogic.implies_atom lat_poset lat_st a)) cnj_lat in
    let lat_st' =
      if lat_new = [] then lat_st
      else LatticeLogic.satisfiable_exn lat_poset ~state:lat_st lat_new in
    let lat_assumptions' =
      if is_obl || cnj_lat = [] then st.lat_assumptions
      else
        let a_new =
          List.filter
            (fun a -> not (LatticeLogic.implies_atom lat_poset st.lat_assumptions a))
            cnj_lat in
        if a_new = [] then st.lat_assumptions
        else LatticeLogic.satisfiable_exn lat_poset ~state:st.lat_assumptions a_new in
    let lat_obligations' =
      if is_obl then append_unique LatticeDefs.eq_atom cnj_lat st.lat_obligations
      else st.lat_obligations in
    let num_has_new =
      List.exists (fun a -> not (List.exists (NumDefs.eq_atom a) (numeric st))) cnj_num in
    let st' = {
      sb = cnj_typ;
      ord = ord_st'; ord_assumptions = ord_assumptions'; ord_obligations = ord_obligations';
      lat = lat_st'; lat_assumptions = lat_assumptions'; lat_obligations = lat_obligations';
      assumptions =
        if is_obl then st.assumptions
        else append_unique NumDefs.eq_atom cnj_num st.assumptions;
      obligations =
        if is_obl then append_unique NumDefs.eq_atom cnj_num st.obligations
        else st.obligations;
    } in
    let numeric_check f =
      let loc = match List.find_opt (fun a -> NumDefs.atom_loc a <> dummy_loc) cnj_num with
        | Some a -> NumDefs.atom_loc a
        | None -> formula_loc atoms in
      let undecided () =
        raise (Report_toplevel
                 ("Dead-arm validation does not discharge numeric constraints", Some loc)) in
      try f loc with
      | NoAnswer _ | NumLogic.Projection_limit _ | NumLogic.Nonlinear_elimination -> undecided ()
      | NumDefs.Coefficient_overflow _ -> undecided () in
    if num_has_new then
      numeric_check (fun loc -> NumQuery.check_num_inhabited ~max_rows loc (numeric st'));
    if check_body then (
      (* An ordinary [let] introduces a universal binder [b0] equated to its
         RHS type; when [b0] is lexically inside [r]'s scope, that local
         alias does not let a fresh result index escape [r]. Every outer
         binding and every other universal still puts its free variables in
         [escaped]. *)
      let escaped_vars sb_cur r =
        let is_local_let_alias v =
          VarSet.mem v ordinary_let_bvs && q.upward_of r v in
        VarMap.fold (fun v (t, _) acc ->
            if (q.uni_v v && not (is_local_let_alias v))
               || q.cmp_v v r <> Right_of then
              VarSet.union acc (fvs_typ t)
            else acc)
          sb_cur VarSet.empty in
      let can_elim ~universal r =
        let escaped = escaped_vars cnj_typ r in
        fun w ->
          not (universal w)
          && q.cmp_v w r = Right_of
          && not (VarSet.mem w escaped) in
      (* Revalidate earlier order/lattice obligations when a later type
         substitution exposes one of their variables to an outer binding. *)
      let newly_escaped_in state_vs obl_vs =
        let rigids = VarSet.filter is_rigid state_vs in
        not (VarSet.is_empty rigids)
        && VarSet.exists (fun r ->
               let new_esc = VarSet.diff (escaped_vars cnj_typ r) (escaped_vars sb r) in
               not (VarSet.is_empty (VarSet.inter new_esc obl_vs)))
             rigids in
      (* A visible package input can depend on an earlier result, as
         when a second [filter] consumes the list returned by the first. *)
      let can_elim_num = can_elim ~universal:is_rigid in
      let can_elim = can_elim ~universal:q.uni_v in
      if st'.obligations <> [] then
        numeric_check (fun loc ->
            if NumQuery.specializes_rigid ~max_rows q ~is_rigid ~can_elim:can_elim_num
                 st'.assumptions st'.obligations then
              raise (Report_toplevel
                       ("Dead-arm validation cannot specialize opened existential witness",
                        Some loc)));
      if (cnj_ord <> []
          && OrderLogic.specializes_rigid
               ~is_rigid ~can_elim ord_st cnj_ord ord_st')
         || (st.ord_obligations <> []
             && newly_escaped_in (OrderLogic.state_vars ord_st')
                  (OrderDefs.fvs_formula st'.ord_obligations)
             && OrderLogic.specializes_rigid
                  ~is_rigid ~can_elim st'.ord_assumptions st'.ord_obligations ord_st') then
        raise (Report_toplevel
                 ("Dead-arm validation cannot specialize opened existential witness",
                  Some (formula_loc atoms)));
      if (cnj_lat <> []
          && LatticeLogic.specializes_rigid (LatticeDefs.current_lattice ())
               ~find_witness:find_lat_witness
               ~is_rigid ~can_elim lat_st cnj_lat lat_st')
         || (st.lat_obligations <> []
             && newly_escaped_in (LatticeLogic.state_vars lat_st')
                  (LatticeDefs.fvs_formula st'.lat_obligations)
             && LatticeLogic.specializes_rigid (LatticeDefs.current_lattice ())
                  ~find_witness:find_lat_witness
                  ~is_rigid ~can_elim st'.lat_assumptions st'.lat_obligations lat_st') then
        raise (Report_toplevel
                 ("Dead-arm validation cannot specialize opened existential witness",
                  Some (formula_loc atoms))));
    let has_sort = cnj_num <> [] || cnj_ord <> [] || cnj_lat <> [] in
    st', has_sort in
  let extend_state ?use_quants ?as_obligation ~check_body st atoms =
    fst (extend_state_info ?use_quants ?as_obligation ~check_body st atoms) in
  let unify_consistent_state ?(as_obligation = false) st atoms =
    let rec add st = function
      | [] -> st
      | a :: rest ->
        let sb = st.sb in
        let st =
          try extend_state ~as_obligation ~check_body:false st [a]
          with Contradiction _ ->
            match a with
            | Eqty (t1, t2, lc) ->
              (match subst_typ sb t1, subst_typ sb t2 with
               | TCons (c1, ts1), TCons (c2, ts2)
                 when c1 = c2 && List.length ts1 = List.length ts2 ->
                 add st (List.map2 (fun u1 u2 -> Eqty (u1, u2, lc)) ts1 ts2)
               | Fun (a1, r1), Fun (a2, r2) ->
                 add st [Eqty (a1, a2, lc); Eqty (r1, r2, lc)]
               | _ -> st)
            | _ -> st in
        add st rest in
    add st atoms in
  let unify_entry ~own_prem ~link ~ret_vars ?(obls = []) facts =
    let st0 = unify_consistent_state empty_state (own_prem @ link) in
    let aliases, rest =
      List.partition (function Eqty (TVar _, TVar _, _) -> true | _ -> false)
        facts in
    let st1 = unify_consistent_state st0 aliases in
    let st2 = unify_consistent_state st1 rest in
    let st = unify_consistent_state ~as_obligation:true st2 obls in
    let sb_all = st.sb in
    let sb_clean =
      if VarSet.is_empty ret_vars then sb_all
      else
        VarMap.filter (fun v (t, _) ->
            not (VarSet.mem v ret_vars)
            && VarSet.is_empty (VarSet.inter ret_vars (fvs_typ t)))
          sb_all in
    {st with sb = sb_clean} in
  let state_vars st =
    let sb_vs =
      VarMap.fold (fun v (t, _) acc ->
          VarSet.add v (VarSet.union (fvs_typ t) acc))
        st.sb (NumDefs.fvs_formula (numeric st)) in
    VarSet.union sb_vs
      (VarSet.union (OrderLogic.state_vars st.ord) (LatticeLogic.state_vars st.lat)) in
  let state_atoms st =
    to_formula st.sb
    @ NumLogic.formula_of_sort (numeric st)
    @ OrderLogic.formula_of_sort (OrderLogic.state_formula st.ord)
    @ LatticeLogic.formula_of_sort (LatticeLogic.state_formula st.lat) in
  let state_entails_extension ~obs_vars st st' =
    let keep_vars = VarSet.union obs_vars (state_vars st) in
    VarMap.for_all (fun v (t', _) ->
        not (VarSet.mem v keep_vars)
        || match VarMap.find_opt v st.sb with
           | Some (t, _) -> t = t'
           | None -> false)
      st'.sb
    && NumQuery.implies_projected ~max_rows ~keep_vars (numeric st) (numeric st')
    && OrderLogic.implies_projected ~keep_vars st.ord st'.ord
    && LatticeLogic.implies_projected (LatticeDefs.current_lattice ())
         ~find_witness:find_lat_witness ~keep_vars st.lat st'.lat in
  let add_compat_group ~obs_vars ~splits groups ~st_live ~flat_prems
      ~opens ~body ~st_body =
    let subsumed = ref false in
    let next_groups =
      List.fold_left (fun acc ((g_prems_st, g_all_st) as grp) ->
          match extend_state ~check_body:false g_prems_st flat_prems with
          | g_prems'_st ->
            let g_all_open =
              extend_state ~check_body:false g_all_st (flat_prems @ opens) in
            let g_all'_st =
              extend_state ~check_body:true g_all_open body in
            let live_with_g =
              extend_state ~check_body:false st_live
                (state_atoms g_prems_st) in
            if state_entails_extension ~obs_vars st_live live_with_g then
              subsumed := true;
            if state_entails_extension ~obs_vars g_prems_st g_prems'_st then
              (g_prems_st, g_all'_st) :: acc
            else (
              incr splits;
              if !splits > 256 then
                raise (Report_toplevel
                         ("Dead-arm validation exceeded compatibility group limit",
                          None));
              (g_prems'_st, g_all'_st) :: grp :: acc)
          | exception Contradiction _ -> grp :: acc)
        [] !groups in
    groups :=
      if !subsumed then List.rev next_groups
      else (st_live, st_body) :: List.rev next_groups in
  let check_outer_live ~st_base ~body_atoms ret_vars outer_live st =
    (* A numeric relation such as [n = i + j] links a use of [n] in
       the dead arm to enclosing branches that constrain [i] or [j]. *)
    let relations =
      VarMap.fold (fun v (t, _) acc -> VarSet.add v (fvs_typ t) :: acc)
        st_base.sb (List.map NumDefs.fvs_atom (numeric st_base)) in
    let close_rels rels cur =
      let rec loop cur =
        let next =
          List.fold_left (fun acc vs ->
              if VarSet.is_empty (VarSet.inter acc vs) then acc
              else VarSet.union acc vs)
            cur rels in
        if VarSet.cardinal next = VarSet.cardinal cur then cur
        else loop next in
      loop cur in
    let close_equiv = close_rels relations in
    let base_vs = close_equiv (fvs_formula body_atoms) in
    let compat_outer =
      List.filter_map (fun (b_prem, b_concl) ->
          match extend_state ~check_body:false st b_prem with
          | st_prem ->
            let body = strip_ret ret_vars b_concl in
            (* Preserve each premise atom as an individual relation and close
               the conclusion over only the premise relations it reaches, so
               local [let] aliases used by [body] stay connected while unused
               enclosing openings never link independent branches. *)
            let prem_rels = List.map fvs_atom b_prem in
            let b_vs = close_rels (prem_rels @ relations) (fvs_formula body) in
            Some (st_prem, body, b_vs)
          | exception Contradiction _ -> None)
        outer_live in
    let rec expand_deps dep_vs =
      let next =
        List.fold_left (fun acc (_, _, b_vs) ->
            if VarSet.is_empty (VarSet.inter acc b_vs) then acc
            else VarSet.union acc b_vs)
          dep_vs compat_outer in
      if VarSet.cardinal next = VarSet.cardinal dep_vs then dep_vs
      else expand_deps next in
    let _, live_shared_vs =
      List.fold_left (fun (seen, shared) (_, _, b_vs) ->
          VarSet.union seen b_vs, VarSet.union shared (VarSet.inter seen b_vs))
        (VarSet.empty, VarSet.empty) compat_outer in
    let shared_vs =
      List.fold_left VarSet.union (VarSet.union base_vs live_shared_vs) relations in
    let dep_vs = VarSet.inter shared_vs (expand_deps base_vs) in
    let kept = ref [] in
    let non_subsumable = ref 0 in
    let refuse_multi () =
      raise (Report_toplevel
               ("Dead-arm validation cannot combine multiple enclosing branches",
                Some (formula_loc body_atoms))) in
    (* A pure type-equality branch whose changes on [dep_vs] are all ground
       and already established by another compatible branch adds no joint
       constraint (for example, an agreeing [False -> True] alongside a
       numeric [True -> le_zero x1]). *)
    let is_subsumable (has_sort, pure_eqty, diff) =
      not has_sort
      && pure_eqty
      && List.for_all (fun (_, t) -> VarSet.is_empty (fvs_typ t)) diff in
    let subsumes (_, _, diff_a) spec_b =
      is_subsumable spec_b
      && let _, _, diff_b = spec_b in
         List.for_all (fun (v, t_b) -> List.assoc_opt v diff_a = Some t_b) diff_b in
    List.iter (fun (st_prem, body, b_vs) ->
        let sb_prem = st_prem.sb in
        let touches_dep = not (VarSet.is_empty (VarSet.inter dep_vs b_vs)) in
        let st_body, body_has_sort =
          extend_state_info ~check_body:false st_prem body in
        let has_sort = body_has_sort && touches_dep in
        let type_diff =
          VarSet.fold (fun v acc ->
              let t_before = subst_typ sb_prem (TVar v) in
              let t_after = subst_typ st_body.sb (TVar v) in
              if t_before = t_after then acc
              else (v, t_after) :: acc)
            dep_vs [] in
        if has_sort || type_diff <> [] then (
          let pure_eqty =
            not body_has_sort
            && List.for_all (function Eqty _ -> true | _ -> false) body
            && not (VarSet.exists (fun v ->
                   not (VarSet.mem v dep_vs)
                   && subst_typ sb_prem (TVar v) <> subst_typ st_body.sb (TVar v))
                 shared_vs) in
          let spec = has_sort, pure_eqty, type_diff in
          if not (is_subsumable spec) then (
            incr non_subsumable;
            if !non_subsumable >= 2 then refuse_multi ());
          if not (List.exists (fun prev -> subsumes prev spec) !kept) then
            kept := spec :: List.filter (fun prev -> not (subsumes spec prev)) !kept))
      compat_outer;
    if List.length !kept >= 2 then refuse_multi () in
  let top_live_all =
    List.map (fun br ->
        {br with live_premise = strip_notex br.live_premise;
                 live_conclusion = strip_notex br.live_conclusion})
      live_arm_brs in
  let intersect_scopes = function
    | [] -> Ints.empty
    | s :: rest -> List.fold_left Ints.inter s rest in
  let rec split_at_arm arm_id = function
    | [] -> [], [], VarSet.empty, []
    | (sid, sp, _, _, sl, sr) :: rest when sid = arm_id -> sp, sl, sr, rest
    | _ :: rest -> split_at_arm arm_id rest in
  let by_arm = Hashtbl.create 4 in
  List.iter (fun {arm_id; entry_guard; premise; branch} ->
      let all_steps =
        List.map (fun (sid, sp, so, sf, sl, sr) ->
            sid, strip_notex sp, strip_notex so, strip_notex sf, sl, sr)
          branch.arm_path in
      let own_premise, link, returns, arm_path = split_at_arm arm_id all_steps in
      let branch =
        {branch with arm_path;
                     openings = strip_notex branch.openings;
                     obligations = strip_notex branch.obligations;
                     conclusion = strip_notex branch.conclusion} in
      let entry =
        {guard = strip_notex entry_guard; own_premise; link; returns;
         premise = strip_notex premise; branch} in
      let prev = try Hashtbl.find by_arm arm_id with Not_found -> [] in
      Hashtbl.replace by_arm arm_id (entry :: prev))
    dead_arm_brs;
  let rec check_group ~st_entry ~outer_facts ~outer_obls ~outer_live ~own_ret group_brs =
    let uncond_brs, cond_brs =
      List.partition (fun br -> br.arm_path = []) group_brs in
    let uncond_opens =
      List.concat_map (fun br -> br.openings) uncond_brs in
    let uncond_body =
      List.concat_map (fun br -> br.conclusion @ br.obligations) uncond_brs in
    let st_assume =
      extend_state ~use_quants:true ~check_body:false
        st_entry uncond_opens in
    let st_uncond =
      extend_state ~check_body:true st_assume uncond_body in
    Option.iter (fun r ->
        let count =
          List.length st_uncond.obligations
          + List.length st_uncond.ord_obligations
          + List.length st_uncond.lat_obligations in
        if count > !r then r := count)
      dead_arm_obl_max;
    let sb_entry = st_entry.sb in
    (* [outer_facts] and [outer_obls] carry only non-sort equations; sort
       assumptions and obligations are carried once via [st_entry] so nested
       dead arms do not double inherited sort atoms at each level. *)
    let uncond_assumptions =
      dedup eq_atom
        (uncond_opens @ to_formula sb_entry
         @ NumLogic.formula_of_sort st_entry.assumptions
         @ OrderLogic.formula_of_sort (OrderLogic.state_formula st_entry.ord_assumptions)
         @ LatticeLogic.formula_of_sort (LatticeLogic.state_formula st_entry.lat_assumptions)
         @ outer_facts) in
    let uncond_obls =
      dedup eq_atom
        (uncond_body
         @ NumLogic.formula_of_sort st_entry.obligations
         @ OrderLogic.formula_of_sort st_entry.ord_obligations
         @ LatticeLogic.formula_of_sort st_entry.lat_obligations
         @ outer_obls) in
    let live_groups = ref [] in
    let live_brs = ref [] in
    let split_groups = ref 0 in
    let nested_dead = Hashtbl.create 2 in
    let obs_vars =
      let outer_vs =
        List.fold_left (fun acc (b_prem, b_concl) ->
            VarSet.union acc
              (VarSet.union (fvs_formula b_prem) (fvs_formula b_concl)))
          (state_vars st_uncond) outer_live in
      let _, shared_vs =
        List.fold_left (fun (seen, shared) br ->
            let br_vs =
              List.fold_left (fun acc (_, sp, _, _, _, _) ->
                  VarSet.union acc (fvs_formula sp))
                VarSet.empty br.arm_path in
            VarSet.union seen br_vs,
            VarSet.union shared (VarSet.inter seen br_vs))
          (VarSet.empty, VarSet.empty) cond_brs in
      VarSet.union outer_vs shared_vs in
    let rec walk_steps st_prem st_facts acc_prems acc_opens acc_facts = function
      | [] -> `Live (st_prem, acc_prems, acc_opens, acc_facts)
      | (sid, sp, so, sf, sl, sr) :: rest ->
        let st_open =
          extend_state ~use_quants:true ~check_body:false
            st_facts so in
        let st_before =
          extend_state ~check_body:true st_open sf in
        match extend_state ~check_body:false st_before sp with
        | st_facts' ->
          let st_prem' =
            extend_state ~check_body:false st_prem sp in
          walk_steps st_prem' st_facts'
            (sp @ acc_prems) (so @ acc_opens) (sf @ acc_facts) rest
        | exception Contradiction _ ->
          `Dead (sid, sp, sl, sr, so @ acc_opens, sf @ acc_facts,
                 acc_prems, rest) in
    let cond_bodies = ref [] in
    List.iter (fun br ->
        match walk_steps st_uncond st_uncond [] [] [] br.arm_path with
        | `Live (st_live, flat_prems, step_opens, step_facts) ->
          let opens = br.openings @ step_opens in
          let body = br.conclusion @ br.obligations @ step_facts in
          let st_open =
            extend_state ~use_quants:true ~check_body:false
              st_live opens in
          let st_body =
            extend_state ~check_body:true st_open body in
          cond_bodies := body :: !cond_bodies;
          live_brs := {live_scope = br.scope; live_premise = flat_prems;
                       live_conclusion = br.conclusion @ br.obligations}
                      :: !live_brs;
          add_compat_group ~obs_vars ~splits:split_groups live_groups ~st_live
            ~flat_prems ~opens ~body ~st_body
        | `Dead (sid, dead_prem, step_link, step_ret, prior_opens, prior_facts,
                 prior_prems, rest) ->
          let prev_prem, prev_link, prev_ret, prev_opens, prev_facts, prev_brs =
            try Hashtbl.find nested_dead sid
            with Not_found ->
              dead_prem @ prior_prems, step_link, step_ret,
              prior_opens, prior_facts, [] in
          Hashtbl.replace nested_dead sid
            (prev_prem, prev_link, prev_ret, prev_opens, prev_facts,
             {br with arm_path = rest} :: prev_brs))
      cond_brs;
    check_outer_live ~st_base:st_entry ~body_atoms:uncond_body
      own_ret outer_live st_uncond;
    let all_cond_body = List.concat !cond_bodies in
    List.iter (fun (_, g_all_st) ->
        check_outer_live ~st_base:st_entry
          ~body_atoms:(all_cond_body @ uncond_body)
          own_ret outer_live g_all_st)
      !live_groups;
    Hashtbl.iter
      (fun sid (dead_prem, step_link, step_ret, prior_opens, prior_facts, nested_brs) ->
         (* Excluding [sid] ensures a descendant-only step inside [sid] can
            never qualify as an enclosing ancestor, because every step inside
            [sid] also carries [sid]. *)
         let nested_scope =
           Ints.remove sid
             (intersect_scopes
                (List.map (fun br -> br.scope) nested_brs)) in
         let nested_live =
           List.filter_map (fun br ->
               if Ints.subset br.live_scope nested_scope then None
               else Some (br.live_premise, br.live_conclusion))
             !live_brs
           @ outer_live in
         let outer = dedup eq_atom (prior_opens @ uncond_assumptions) in
         let obls = dedup eq_atom (prior_facts @ uncond_obls) in
         let st_nested =
           unify_entry ~own_prem:dead_prem ~link:step_link
             ~ret_vars:step_ret ~obls outer in
         let all_rets = VarSet.union step_ret own_ret in
         check_group ~st_entry:st_nested
           ~outer_facts:(non_sort_atoms (strip_ret step_ret outer))
           ~outer_obls:(non_sort_atoms (strip_ret step_ret obls))
           ~outer_live:nested_live ~own_ret:all_rets nested_brs)
      nested_dead in
  Hashtbl.iter (fun arm_id arm_brs ->
      let uncond_brs, cond_brs =
        List.partition (fun entry -> entry.branch.arm_path = []) arm_brs in
      let entry_guard, own_prem, own_link, own_ret, entry_prem =
        let pick = function
          | [] -> [], [], [], VarSet.empty, []
          | first :: rest ->
            let best =
              List.fold_left (fun best entry ->
                  let len = List.length entry.premise
                  and best_len = List.length best.premise in
                  if len < best_len
                     || (len = best_len
                         && Ints.cardinal entry.branch.scope < Ints.cardinal best.branch.scope)
                  then entry else best)
                first rest in
            best.guard, best.own_premise, best.link, best.returns, best.premise in
        if uncond_brs <> [] then pick uncond_brs else pick cond_brs in
      let entry_facts = entry_guard @ entry_prem in
      let st_entry =
        unify_entry ~own_prem ~link:own_link ~ret_vars:own_ret entry_facts in
      (* Excluding [arm_id] ensures only strict ancestors of the discharged
         implication are dropped; every step introduced inside [arm_id] also
         carries [arm_id]. *)
      let enclosing_scope =
        Ints.remove arm_id
          (intersect_scopes
             (List.map (fun entry -> entry.branch.scope) arm_brs)) in
      let top_live =
        List.filter_map (fun br ->
            if Ints.subset br.live_scope enclosing_scope then None
            else Some (br.live_premise, br.live_conclusion))
          top_live_all in
      let group_brs = List.map (fun entry -> entry.branch) arm_brs in
      check_group ~st_entry
        ~outer_facts:(dedup eq_atom (non_sort_atoms (strip_ret own_ret entry_facts)))
        ~outer_obls:[] ~outer_live:top_live ~own_ret group_brs)
    by_arm

(* Flatten [cn] and settle its [let]-opening disjunctions ([dsj_brs]) in a
   fixpoint loop: each pass resolves uniquely valid disjuncts first, forcing
   the first surviving disjunct only when a pass settles none, until [dsj_brs]
   is empty. Under [allow_dead], entry-clashing arms are collected during
   simplification and validated together in [check_dead_arms] once all
   disjunctions have settled. *)
let normalize_with_arms_inner ~allow_dead ~run_triggers ~project ~pr_prem
    ?(keep_notex=false) ?dead_arm_obl_max ~dead_hint q cn =
  let _ = pr_prem in
  let unify ?sb cnj = solve ~use_quants:false ?sb q cnj in
  (* Accumulate every equality in [atoms] that stays consistent with [sb],
     decomposing matching type constructors and arrows so a clash in one field
     does not discard bindings in sibling fields. *)
  let unify_consistent sb atoms =
    let rec add sb = function
      | [] -> sb
      | Eqty (t1, t2, loc) :: rest ->
        (match subst_typ sb t1, subst_typ sb t2 with
         | TCons (f, xs), TCons (g, ys)
           when f = g && List.length xs = List.length ys ->
           add sb (List.map2 (fun x y -> Eqty (x, y, loc)) xs ys @ rest)
         | Fun (a1, b1), Fun (a2, b2) ->
           add sb (Eqty (a1, a2, loc) :: Eqty (b1, b2, loc) :: rest)
         | t1', t2' ->
           let sb =
             try (unify ~sb [Eqty (t1', t2', loc)]).cnj_typ
             with Contradiction _ -> sb in
           add sb rest)
      | (RetType _ as a) :: rest ->
        let sb =
          try (unify ~sb [a]).cnj_typ
          with Contradiction _ -> sb in
        add sb rest
      | _ :: rest -> add sb rest in
    add sb atoms in
  let next_arm_id = ref 0 in
  (* Openings and clause-local clashes must not renumber the implications
     used to group dead arms. *)
  let next_extra_id = ref 0 in
  let fresh_step () = decr next_extra_id; !next_extra_id in
  let arm_bodies = Hashtbl.create 8 in
  let dead_arm_brs = ref [] in
  let live_arm_brs = ref [] in
  let visible_bvs = ref VarSet.empty in
  let ordinary_let_bvs = ref VarSet.empty in
  let visible_pattern_vars scrut_vs raw_prem =
    let rec expand seen frontier =
      let next =
        List.fold_left (fun acc -> function
            | Eqty (TCons (c, args), TVar v, _)
            | Eqty (TVar v, TCons (c, args), _)
              when VarSet.mem v frontier ->
              let arg_vs =
                List.fold_left (fun s t -> VarSet.union s (fvs_typ t))
                  VarSet.empty args in
              if c = tuple then VarSet.union acc arg_vs
              else acc
            | _ -> acc)
          VarSet.empty raw_prem in
      let added = VarSet.diff next seen in
      if VarSet.is_empty added then seen
      else expand (VarSet.union seen added) added in
    let reachable = expand scrut_vs scrut_vs in
    List.fold_left (fun acc -> function
        | Eqty (TCons (_, args), TVar v, _)
        | Eqty (TVar v, TCons (_, args), _)
          when VarSet.mem v reachable ->
          List.fold_left (fun s t -> VarSet.union s (fvs_typ t)) acc args
        | _ -> acc)
      VarSet.empty raw_prem in
  (* Predicate variables for invariants of recursive definitions (some
     positive occs of unary pred vars are for postconditions). *)
  let chi_rec = Hashtbl.create 2 in
  let collect_chi_rec prem = List.iter
      (function
        | PredVarU (i, t, _) ->
          Hashtbl.replace chi_rec i ();
          visible_bvs := VarSet.union (fvs_typ t) !visible_bvs
        | _ -> ()) prem in
  (* From unary predicate variable to the existential type of its
     result (if any), as in [v_exty]. It comes from the definition only: a
     polymorphic definition can return a package in one use and a number in
     another. *)
  let chi_exty = Hashtbl.create 2 in
  (* Inverse of [chi_exty]. *)
  let exty_res_chi = Hashtbl.create 2 in
  (* Existential type compatible with the variable, and the number of
     arguments before it. A function returning a package can itself be named
     or passed to a function: only a variable with no arguments left is a
     package. The number is unknown while the type of an [efunction] can still
     hide a returned function, and the variable then counts as a package. *)
  let v_exty = Hashtbl.create 8 in
  let learn packages x package =
    match Hashtbl.find_opt packages x with
    | None -> Hashtbl.add packages x package
    | Some (_, None) when snd package <> None -> Hashtbl.replace packages x package
    | Some _ -> () in
  let arity t = List.length (arg_types t) in
  (* Predicate variable whose definition's result is the result of the
     variable, the number of arguments that the definition has taken before it
     has the type of the variable, and whether the variable belongs to the
     definition itself. Otherwise it belongs to a use, which is one instance. *)
  let v_chi = Hashtbl.create 8 in
  (* A definition whose result is the result of a use of another one, as an
     alias of a local definition is (#1203), the other definition, and how many
     more arguments the first takes. The first returns the package of the other,
     which can be found in a later branch. It takes the package only once the
     number of arguments is known, because the search cannot undo an opening. *)
  let same_result = ref [] in
  let dead_guards = Hashtbl.create 8 in
  let record_guard (steps, prem, guard, _) =
    (* Let openings prepend negative IDs. The first implication owns the
       arm, even if deduplication left it with no premise of its own. *)
    match List.find_opt (fun (id, _) -> id > 0) steps with
    | None | Some (_, []) -> ()
    | Some (id, _ :: _) ->
      (* The guard's operands belong to the enclosing conjunction. The
         arm's own obligations cannot establish its unreachability. *)
      match unify (guard @ prem) with
      | exception Contradiction _ -> ()
      | entry ->
        if entry.cnj_num <> [] &&
           not (NumLogic.satisfiable_sorted ~max_rows:!GuardBudget.search_max_rows
                  entry.cnj_num)
        then Hashtbl.replace dead_guards id entry.cnj_typ in
  (* Raises [Contradiction] *)
  let simplify_brs = List.map
      (fun {steps; guard_cnj; prem; concl; entry_clash; arm_opens; arm_facts; arm_prems} ->
         (*[* Format.printf
           "simplify_brs:@\nguard_cnj=%a@\nprem=%a@\nconcl=%a@\n%!"
           pr_formula guard_cnj pr_formula prem pr_formula concl; *]*)
         (* Skipping here leaves [guard_cnj] unchecked in this branch. If a
            disjunction carries that guard, [solve_dsj] unifies it and can be
            the first place a contradiction surfaces. *)
         if concl=[] ||
            List.exists (function CFalse _ -> true | _ -> false) concl
         then project steps prem, concl
         else
           (* 1 *)
           let dead, sb, prem, steps =
             try false, (unify (guard_cnj @ prem @ concl)).cnj_typ, prem, steps
             with Contradiction _ as e ->
               let clash = entry_clash prem in
               if not allow_dead then (
                 if Option.is_some clash then dead_hint := true;
                 let named = name_both_places (guard_cnj @ prem @ concl) e in
                 match e, clash with
                 | Contradiction (sort, msg, tys, loc), Some (arm_id, _, entry_guard) ->
                   (* The arms after this one belong to its body. *)
                   let rec split inner = function
                     | (id, own) :: _ when id = arm_id -> inner, own
                     | (id, step) :: outer ->
                       split (if id > 0 then step @ inner else inner) outer
                     | [] -> inner, [] in
                   let inner, own = split [] steps in
                   let prem = List.filter (fun a -> not (List.memq a inner)) prem in
                   let body = Hashtbl.find arm_bodies arm_id in
                   (match clashing_pattern q ~entry_guard ~prem ~body own with
                    | None -> raise named
                    | shown -> raise (Contradiction (sort, msg, tys, {loc with shown})))
                 | _ -> raise named)
               else
                 (* Make a dead-at-entry premise self-contradictory so search
                    drops it while keeping predicate-variable registrations.
                    Record the branch so [check_dead_arms] validates the whole
                    dead arm after all [let] disjuncts have been selected. *)
                 let prem, steps = match clash with
                   | Some (arm_id, atom, entry_guard) ->
                     let br_sids = ints_of_list (List.map fst steps) in
                     dead_arm_brs :=
                       {arm_id; entry_guard; premise = prem;
                        branch = {scope = br_sids; arm_path = List.rev arm_prems;
                                  openings = arm_opens;
                                  obligations = arm_facts; conclusion = concl}}
                       :: !dead_arm_brs;
                     atom :: prem, (fresh_step (), [atom]) :: steps
                   | None -> prem, steps in
                 true, VarMap.empty, prem, steps in
           if not dead && steps <> [] then (
             let sids = ints_of_list (List.map fst steps) in
             live_arm_brs := {live_scope = sids; live_premise = prem;
                              live_conclusion = concl} :: !live_arm_brs);
           let {cnj_typ=concl_typ; cnj_num=concl_num; cnj_ord=concl_ord;
                cnj_lat=concl_lat; cnj_so=concl_so} =
             try unify concl with Contradiction _ as e -> raise (name_both_places concl e) in
           (*[* Format.printf "simplify_brs: passed unify@\n%!"; *]*)
           (* FIXME: only filter out if known to hold *)
           let concl_so =
             if keep_notex then concl_so
             else List.filter (function NotEx _ -> false | _ -> true) concl_so in
           (* 2 *)
           VarMap.iter (fun v (t, _) ->
               match return_type t with
               | TCons (Extype i, _) ->
                 (*[* Format.printf
                   "dsj-chi-exty: [2] v=%s i=%d@\n%!"
                   (var_str v) i; *]*)
                 learn v_exty v (i, Some (arity t))
               | _ -> ())
             sb;
           (* 3 *)
           (* A contradictory branch under -allow_dead_code leaves [sb] empty;
              skip publishing its packages into the shared [v_exty] table so an
              unreachable arm cannot poison an enclosing live binding. *)
           if not dead then
             List.iter
               (function
                 | RetType (t, TVar a, _) ->
                   let i, _ =
                     try Hashtbl.find v_exty a
                     with Not_found -> assert false in
                   (*[* Format.printf
                     "dsj-chi-exty: [3] t=%a a=%s i=%d@\n%!"
                     pr_ty t (var_str a) i; *]*)
                   (* A result that is no variable is the package itself: [unify]
                      above has equated the two, and (2) has recorded the
                      variables bound to such types. *)
                   List.iter (fun t ->
                       match return_type t with
                       | TVar v -> learn v_exty v (i, None)
                       | _ -> ()) [t; subst_typ sb t]
                 | _ -> ()) concl;
           (* 4 *)
           List.iter
             (function
               | PredVarU (i, TVar b, _)
                 when Hashtbl.mem chi_rec i && not (Hashtbl.mem v_chi b) ->
                 (*[* Format.printf
                   "dsj-chi-exty: [4] b=%s i=%d@\n%!"
                   (var_str b) i; *]*)
                 let defines = List.exists (function
                     | PredVarU (_, TVar a, _) -> a = b
                     | _ -> false) prem in
                 Hashtbl.add v_chi b (i, 0, defines)
               (* | NotEx _ -> assert false *)
               | _ -> ()) (prem @ concl);
           (* 5 *)
           VarMap.iter (fun v (t, _) ->
               match return_type t with
               | TVar w when Hashtbl.mem v_chi v ->
                 let i, taken, defines = Hashtbl.find v_chi v in
                 let taken = taken + arity t in
                 (*[* Format.printf
                   "dsj-chi-exty: [5] v=%s w=%s i=%d@\n%!"
                   (var_str v) (var_str w) i; *]*)
                 (match Hashtbl.find_opt v_chi w with
                  | None -> Hashtbl.add v_chi w (i, taken, defines)
                  | Some (j, taken', defines') ->
                    let link =
                      if defines then i, j, taken - taken'
                      else j, i, taken' - taken in
                    if i <> j && defines <> defines' &&
                       not (List.mem link !same_result) then
                      same_result := link :: !same_result)
               | _ -> ())
             sb;
           (* 6 *)
           Hashtbl.iter
             (fun b (i, taken, defines) ->
                match Hashtbl.find_opt v_exty b with
                | Some (exty, left) when defines ->
                  (*[* Format.printf
                    "dsj-chi-exty: [6] b=%s i=%d->j=%d@\n%!"
                    (var_str b) i exty; *]*)
                  if not (List.mem i (Hashtbl.find_all exty_res_chi exty)) then
                    Hashtbl.add exty_res_chi exty i;
                  learn chi_exty i (exty, Option.map ((+) taken) left)
                | _ -> ())
             v_chi;
           let rec share () =
             let give (i, j, more) =
               match Hashtbl.find_opt chi_exty j, Hashtbl.find_opt chi_exty i with
               | _, Some (_, Some _) -> false
               | Some (exty, Some args), _ ->
                 learn chi_exty i (exty, Some (args + more));
                 true
               | _ -> false in
             if List.exists give !same_result then share () in
           share ();
           (* 7 *)
           Hashtbl.iter
             (fun b (i, taken, _) ->
                match Hashtbl.find_opt chi_exty i with
                | Some (exty, args) ->
                  (*[* Format.printf
                    "dsj-chi-exty: [7] b=%s i=%d->j=%d@\n%!"
                    (var_str b) i exty; *]*)
                  learn v_exty b (exty, Option.map (fun args -> args - taken) args)
                | None -> ())
             v_chi;
           project steps prem,
           match List.find_map
                   (fun (id, _) -> Hashtbl.find_opt dead_guards id) steps with
           | Some entry when not dead ->
             (* Real code still determines types (#9). Keep the structural
                equations left after applying the entry bindings. Abstract
                their indices so a sibling cannot recreate a dead equality
                such as Level P against Level Q during term abduction. *)
             let body = unify (subst_formula entry (to_formula concl_typ)) in
             to_formula (map_in_subst (erase_index_args (ref VarSet.empty)) body.cnj_typ)
             @ concl_so
           | _ ->
             (* TODO: keep [sep_formula] *)
             to_formula concl_typ @
               NumLogic.formula_of_sort concl_num @
               OrderLogic.formula_of_sort concl_ord @
               LatticeLogic.formula_of_sort concl_lat @ concl_so) in
  (* Produces: a formula, formula-constraint pairs,
     disjuncts list list, real-code arm locations, and local rigid
     inhabitation obligations at this entry. *)
  let rec flat_and = function
    | A cns -> cns, [], [], [], []
    | ArmCheck lc -> [], [], [], [lc], []
    | RigidInhab (phi, lc) -> [], [], [], [], [phi, lc]
    | And cns ->
      let cnj, impls, dsjs, arm_locs, inhabs =
        List.fold_right (fun cn (c, i, d, a, r) ->
            let c', i', d', a', r' = flat_and cn in
            c' @ c, i' @ i, d' @ d, a' @ a, r' @ r)
          cns ([], [], [], [], []) in
      cnj, impls, dsjs, arm_locs, inhabs
    | Impl ([], concl) -> flat_and concl
    | Impl (prem, concl) ->
      collect_chi_rec prem; [], [prem, concl], [], [], []
    | Or (b0, disjs, cn) ->
      visible_bvs := VarSet.add b0 !visible_bvs;
      [], [], [b0, disjs, cn], [], []
    | All _ | Ex _ -> assert false in
  (* Produces: normal branches, disjunction branches, and unsplit source-arm
     entry checks paired with local rigid inhabitation entries (captured
     before adding each arm's own body [cnj]). *)
  let rec flat_cn ?(steps = []) ?(entry_clash = fun _ -> None) ?(arm_opens = [])
      ?(arm_facts = []) ?(arm_prems = []) prem entry_guard cn =
    let cnj, impls, dsjs, arm_locs, inhabs = flat_and cn in
    let arms0 = List.map (fun lc -> steps, prem, entry_guard, lc) arm_locs in
    let inhabs0 = List.map (fun (phi, lc) -> prem, entry_guard, phi, lc) inhabs in
    let guard_cnj = cnj @ entry_guard in
    let next_arm_facts = cnj @ arm_facts in
    let br0 =
      {steps; guard_cnj; prem; concl=cnj; entry_clash; arm_opens; arm_facts; arm_prems} in
    let dsj_brs1 = List.map
        (fun dsjs ->
           {steps; prem; guard_cnj; concl=dsjs; entry_clash;
            arm_opens; arm_facts=next_arm_facts; arm_prems},
           cnj, entry_guard, []) dsjs in
    let brs, dsj_brs2, checks_sub = split3
        (List.map
           (fun (raw_prem, concl) ->
              let more_prem = List.filter
                  (function
                    | Eqty (t1, t2, _) when t1=t2 -> false
                    | a -> not (List.exists (eq_atom a) cnj
                                || List.exists (eq_atom a) guard_cnj))
                  raw_prem in
              let child_id, child_clash =
                make_entry_clash q ~next_arm_id ~own_prem:more_prem
                  entry_clash guard_cnj in
              Hashtbl.add arm_bodies child_id concl;
              (* Capture the enclosing lambda's scrutinee link and result type
                 variable from [raw_prem] before [eq_atom] deduplication drops
                 zero-index constructor equalities like [Pair = a1]. *)
              let raw_vs = fvs_formula raw_prem in
              let scrut_vs, step_link, step_ret_vars =
                List.fold_left (fun (scruts, links, rets) -> function
                    | Eqty (Fun (TVar a1, TVar a2), other, lc)
                      when VarSet.mem a1 raw_vs ->
                      let links = match other with
                        | Fun (t_arg, _) -> Eqty (TVar a1, t_arg, lc) :: links
                        | _ -> links in
                      VarSet.add a1 scruts, links, VarSet.add a2 rets
                    | Eqty (other, Fun (TVar a1, TVar a2), lc)
                      when VarSet.mem a1 raw_vs ->
                      let links = match other with
                        | Fun (t_arg, _) -> Eqty (TVar a1, t_arg, lc) :: links
                        | _ -> links in
                      VarSet.add a1 scruts, links, VarSet.add a2 rets
                    | _ -> scruts, links, rets)
                  (VarSet.empty, [], VarSet.empty) guard_cnj in
              if not (VarSet.is_empty scrut_vs) then
                visible_bvs :=
                  VarSet.union (visible_pattern_vars scrut_vs raw_prem)
                    !visible_bvs;
              (* Record each implication step's id, premise, opening
                 assumptions, prior body facts, scrutinee link, and result
                 variable so [check_dead_arms] can split at whichever step
                 discharges the branch. *)
              let child_prems =
                (child_id, more_prem, arm_opens, next_arm_facts,
                 step_link, step_ret_vars)
                :: arm_prems in
              (* A redundant premise still introduces a distinct body. *)
              flat_cn ~steps:((child_id, more_prem) :: steps)
                ~entry_clash:child_clash ~arm_opens:[] ~arm_facts:[]
                ~arm_prems:child_prems
                (more_prem @ prem) guard_cnj concl)
           impls) in
    let arms_sub, inhabs_sub = List.split checks_sub in
    br0 :: List.concat brs, List.concat (dsj_brs1 :: dsj_brs2),
    (arms0 @ List.concat arms_sub, inhabs0 @ List.concat inhabs_sub) in
  (* Produces: enclosing premise, local RHS guard, outer entry guard, full
     guard formula, arm extra guard, enclosing implication depth, disjuncts,
     body branches, body disjunctions, and body source-arm/inhabitation checks. *)
  let flat_dsj
      ({steps; prem=more_prem; guard_cnj; concl=(b0, disjs, e_dsj); entry_clash;
        arm_opens; arm_facts; arm_prems},
       let_cnj, outer_guard, arm_extra) =
    let let_depth = List.length arm_prems in
    let e_impls, e_disjs, e_arms =
      flat_cn ~steps ~entry_clash ~arm_opens ~arm_facts ~arm_prems
        more_prem guard_cnj e_dsj in
    b0, more_prem, let_cnj, outer_guard, guard_cnj, arm_extra, let_depth, List.map
      (fun (bs, cn, prem, trigger) ->
         let c_impls, c_disj, (c_arms, c_inhabs) =
           flat_cn ~steps ~entry_clash ~arm_opens ~arm_facts ~arm_prems
             more_prem guard_cnj cn in
         assert (c_disj = []);
         assert (c_arms = []);
         assert (c_inhabs = []);
         bs, cn, c_impls, prem, trigger)
      disjs,
    e_impls, e_disjs, e_arms in
  let check_chi_exty =
    VarMap.for_all
      (fun v -> function
        | (TCons (cn, _), _) when Hashtbl.mem v_exty v ->
          let exty, _ = Hashtbl.find v_exty v in
          (*[* Format.printf "dsj-test: ex case =%s v=%s v_chi=%d@\n%!"
            (cns_str cn) (var_str v) exty; *]*)
          cn = Extype exty
        | _ -> true) in
  (* The package that [v] stands for. Without [aliases] only what [v_exty] has
     of [v] itself counts, and the disjunction can wait for more. A choice that
     is forced cannot wait. It then counts what is known of any variable that
     [sb] equates with [v]: the result of a use of an [efunction] is equal to
     the result of the [efunction], and only the latter may be known (#1355).
     Some definitions type only when the package stays closed, so [plain_lets]
     can turn this off (#1395). *)
  let package_of ~aliases sb v =
    let package = function
      | Some (i, (None | Some 0)) -> Some i
      | _ -> None in
    match Hashtbl.find_opt v_exty v with
    | None when aliases && !Proposer.let_reading <> NumDefs.Recover ->
      let t = subst_typ sb (TVar v) in
      let found = Hashtbl.fold (fun w known found ->
          if found = None && subst_typ sb (TVar w) = t
          then package (Some known) else found) v_exty None in
      (* A dry run ([run_triggers] off) makes no choice that a retry could undo. *)
      (match !Proposer.let_reading with
       | NumDefs.Observe seen when run_triggers && found <> None -> seen := NumDefs.Possible
       | _ -> ());
      found
    | known -> package known in
  (* Takes the result of [flat_dsj], returns the [sol] part of one
     of the disjuncts as Left (calls trigger first), or the filtered
     disjuncts as Right. *)
  let solve_dsj forced
      (b0, more_prem, let_cnj, outer_guard, guard_cnj, arm_extra, let_depth, dsjs,
       e_impls, e_disjs, e_arms) =
    let more_prem_len = List.length more_prem in
    let guard_cnj_len = List.length guard_cnj in
    let sb_opt =
      (* TODO: optimize by precomputing unifiers for guard_cnj and
         e_cnj separately, before calling [solve_dsj]. *)
      try Some (unify guard_cnj).cnj_typ
      with Contradiction _ as e ->
        (* For a live branch, every disjunct includes [guard_cnj], so under
           -allow_dead_code [check_dsj] refutes them all. The flag cannot
           help, and this handler leaves [deadcode_flag] alone (#440). *)
        if not allow_dead then raise e
        else None in
    let sb = Option.value sb_opt ~default:VarMap.empty in
    (* For a dead-at-entry retry under -allow_dead_code, keep all nonconflicting
       bindings from [more_prem] (and from [let_cnj] before [outer_guard] when
       [guard_cnj] itself clashed via the dead refinement) so sibling pattern
       bindings and package RHS types still govern [NotEx] and pattern checks. *)
    let sb_dead = lazy (
      match sb_opt with
      | Some sb -> unify_consistent sb more_prem
      | None ->
        let sb0 =
          try (unify let_cnj).cnj_typ
          with Contradiction _ -> VarMap.empty in
        unify_consistent sb0 (outer_guard @ more_prem)) in
    (*[* Format.printf "dsj-checking: init #dsjs=%d@ sb=%a@\n%!"
      (List.length dsjs) pr_subst sb; *]*)
    let first_exn = ref None in
    let check_branch sb cnj =
      let forced = !forced in
      let {cnj_typ=sb'; cnj_so=so; _} = unify ~sb cnj in
      (*[* Format.printf "dsj-test: br@ sb'=%a@\n%!"
        pr_subst sb'; *]*)
      List.iter
        (function
          | NotEx (TCons (Extype _, _) as t, loc) ->
            raise (Contradiction
                     (Type_sort, "Should not be existential",
                      Some (t, t), loc))
          | NotEx (TVar v as t, loc) ->
            (match package_of ~aliases:forced sb' v with
             | Some i ->
               raise (Contradiction
                        (Type_sort, "Should not be existential",
                         Some (t, TCons (Extype i, [])), loc))
             | None -> ())
          | _ -> ())
        so;
      (*[* let res = *]*) check_chi_exty sb' (*[* in
       Format.printf
        "tested disjunct! branch above, res=%b@\n%!"
        res; res *]*) in
    let check_dsj (_bs, cn, c_impls, disj_prem, trigger) =
      (*[* Format.printf "dsj-test: starting case.@\n%!"; *]*)
      try
        let sb = (unify ~sb disj_prem).cnj_typ in
        List.for_all
          (fun {guard_cnj=c_guard; prem; concl; entry_clash; _} ->
             List.exists (function CFalse _ -> true | _ -> false) concl
             || (
               (*[* Format.printf "dsj-test: br@ prem=%a@ concl=%a@\n%!"
                 pr_formula prem pr_formula concl; *]*)
               try
                 check_branch sb (c_guard @ prem @ concl)
               with Contradiction _ as e ->
                 (*[* Format.printf
                   "test rejected a disjunct! branch above@\nexn=%a@\n%!"
                   pr_exception e; *]*)
                 (* Refuting a wrong disjunct is ordinary search, so it sets no
                    [deadcode_flag] (#440). Under -allow_dead_code, a branch dead
                    at entry is retested against [sb_dead], keeping nonconflicting
                    enclosing bindings, candidate-local guard equations (such as
                    the package-parameter root equation), and any pattern-internal
                    premise prefix. *)
                 if not allow_dead then raise e
                 else if Option.is_none (entry_clash prem) then false
                 else
                   (* [flat_cn] suffixes each [c_impls] guard with [guard_cnj]
                      and its premise with [more_prem]; keep the candidate-local
                      prefixes of both (where [local_guard] already starts with
                      [concl]). *)
                   let local_guard =
                     List.take (List.length c_guard - guard_cnj_len) c_guard in
                   let local_prem =
                     List.take (List.length prem - more_prem_len) prem in
                   try
                     let sb_retry =
                       (unify ~sb:(Lazy.force sb_dead) disj_prem).cnj_typ in
                     check_branch sb_retry (local_guard @ local_prem)
                   with Contradiction _ -> false)
          ) c_impls
      with Contradiction _ as e ->
        (*[* Format.printf "test rejected a disjunct!@\nr-cn=%a@\nexn=%a@\n%!"
          pr_cnstrnt cn pr_exception e; *]*)
        if !first_exn = None then first_exn := Some e;
        false in
    let dsjs = List.filter check_dsj dsjs in
    (*[* Format.printf "checking: result #dsjs=%d; #e_disjs=%d@\n%!"
      (List.length dsjs) (List.length e_disjs); *]*)
    let select (bs, cn, c_impls, prem, trigger) =
      forced := false; if run_triggers then trigger ();
      (match cn, prem with
       | A [NotEx (rhs, _)], [Eqty (TVar x, t, _)]
         when VarSet.is_empty bs && x = b0 && t = rhs ->
         ordinary_let_bvs := VarSet.add b0 !ordinary_let_bvs
       | _ -> ());
      if not (VarSet.is_empty bs) then (
        (* Record only visible [Extype] head arguments as non-rigid; variables
           in [bs] absent from the head stay rigid existential witnesses. *)
        let visible =
          List.fold_left (fun acc -> function
              | Eqty (TCons (Extype _, args), _, _)
              | Eqty (_, TCons (Extype _, args), _) ->
                List.fold_left (fun s t -> VarSet.union s (fvs_typ t)) acc args
              | _ -> acc)
            VarSet.empty prem in
        visible_bvs := VarSet.union visible !visible_bvs);
      Left (guard_cnj, arm_extra, let_depth, c_impls, prem, e_impls, e_disjs, e_arms) in
    match dsjs with
    | [] ->
      (*[* Format.printf "checking-Or: none passes@\n%!"; *]*)
      (match !first_exn with
       | Some e -> raise e
       | None ->
         raise
           (Report_toplevel
              ("No valid disjunct, check existential type use",
               Some (formula_loc guard_cnj))))
    | [(_, cn, _, _, _) as disj] ->
      (*[* Format.printf "dsj-test: selected\n%a@\n%!"
        pr_cnstrnt cn; *]*)
      ignore cn;
      select disj
    | ((_, cn, _, _, _) as disj)::_ when !forced ->
      (*[* Format.printf "dsj-test: forced selected\n%a@\n%!"
        pr_cnstrnt cn; *]*)
      ignore cn;
      select disj
    | _ ->
      Right (b0, more_prem, let_cnj, outer_guard, guard_cnj, arm_extra, let_depth, dsjs,
             e_impls, e_disjs, e_arms) in
  let rec prepend_step_opens idx opens = function
    | [] -> []
    | (sid, sp, so, sf, sl, sr) :: rest when idx = 0 ->
      (sid, sp, opens @ so, sf, sl, sr) :: rest
    | step :: rest -> step :: prepend_step_opens (idx - 1) opens rest in
  let add_let_prem ~let_depth ((_, more_prem) as step) br =
    let br = {br with prem = more_prem @ br.prem; steps = step :: br.steps} in
    let inner = List.length br.arm_prems - let_depth in
    if inner <= 0 then
      {br with arm_opens = more_prem @ br.arm_opens}
    else
      {br with arm_prems = prepend_step_opens (inner - 1) more_prem br.arm_prems} in
  let concat_brs more_brs =
    List.fold_left
      (fun (brs, dsj_brs, (arms, inhabs))
           (guard_cnj, arm_extra, let_depth, c_impls, more_prem, e_impls, e_disjs, (e_arms, e_inhabs)) ->
         (* Root equations of the selected disjunct link the scrutinee type to
            the opened package parameters for arms inside the body. *)
         let c_root = match c_impls with {concl; _} :: _ -> concl | [] -> [] in
         let arm_extra = c_root @ arm_extra in
         let step = fresh_step (), more_prem in
         let more_brs =
           c_impls @ List.map (add_let_prem ~let_depth step) e_impls in
         let more_arms = List.map
             (fun (steps, arm_prem, arm_guard, arm_loc) ->
                step :: steps, more_prem @ arm_prem, arm_extra @ arm_guard, arm_loc)
             e_arms in
         let more_inhabs = List.map
             (fun (arm_prem, arm_guard, sig_cn, loc) ->
                more_prem @ arm_prem, arm_extra @ arm_guard, sig_cn, loc)
             e_inhabs in
         more_brs @ brs,
         List.map (fun (br, let_cnj, outer_guard, inner_extra) ->
             add_let_prem ~let_depth step br,
             let_cnj, outer_guard, arm_extra @ inner_extra)
           e_disjs @ dsj_brs,
         (arms @ more_arms, inhabs @ more_inhabs))
      ([], [], ([], [])) more_brs in
  let prepare_brs (brs, dsjs, checks) =
    let dsjs = List.map flat_dsj dsjs in
    if allow_dead && run_triggers && not !force_nodeadcode then
      List.iter record_guard (fst checks);
    let brs = simplify_brs brs in
    brs, dsjs, checks in
  let rec loop (brs, dsj_brs, (arms, inhabs)) =
    (*[* Format.printf
      "normalize-loop: init #brs=%d #dsj_brs=%d@\n%!"
      (List.length brs) (List.length dsj_brs);
    *]*)
    let more_brs, dsj_brs = partition_map (solve_dsj (ref false)) dsj_brs in
    (*[* if more_brs = [] then Format.printf
      "normalize-loop: forcing #dsj_brs'=%d@\n%!" (List.length dsj_brs);
    *]*)
    let more_brs, dsj_brs =
      if more_brs = [] then partition_map (solve_dsj (ref true)) dsj_brs
      else more_brs, dsj_brs in
    let more_brs, more_dsj, (more_arms, more_inhabs) = prepare_brs (concat_brs more_brs) in
    let dsj_brs =
      more_dsj @ dsj_brs in
    let checks = arms @ more_arms, inhabs @ more_inhabs in
    (*[* let pr_proj_brs ppf brs =
      pr_line_list "| " (fun ppf (prem, concl) ->
          fprintf ppf "@[<2>%a@ ⟹@ %a@]" pr_prem prem pr_formula concl) ppf brs in
    Format.printf
      "normalize-loop: completed #brs=%d #dsj_brs=%d \
       brs=@\n%a@\nmore_brs=@\n%a@\n%!"
      (List.length brs) (List.length dsj_brs) pr_proj_brs brs pr_proj_brs more_brs;
    *]*)
    if more_brs = [] || dsj_brs = [] then more_brs @ brs, dsj_brs, checks
    else loop (more_brs @ brs, dsj_brs, checks) in
  let sol0 = flat_cn [] [] cn in
  let brs, dsj_brs, (arms, inhabs) = loop (prepare_brs sol0) in
  assert (dsj_brs = []);
  if allow_dead && !dead_arm_brs <> [] then
    check_dead_arms ?dead_arm_obl_max q ~bvs:!visible_bvs
      ~ordinary_let_bvs:!ordinary_let_bvs
      ~chi_rec ~live_arm_brs:!live_arm_brs ~dead_arm_brs:!dead_arm_brs;
  (*[* Format.printf "normalize: done@\n%!"; *]*)
  let arms = List.map (fun (steps, prem, guard, lc) ->
      project steps prem, guard, lc) arms in
  exty_res_chi, brs, arms, inhabs

let normalize_with_arms ?(allow_dead=not !nodeadcode) ?rigid_inhabs
    ?dead_arm_obl_max q cn =
  let project _ prem = prem in
  let dead_hint = ref false in
  try
    let exty_res_chi, brs, arms, inhabs =
      normalize_with_arms_inner ~project ~pr_prem:pr_formula ~allow_dead
        ~run_triggers:true ?dead_arm_obl_max ~dead_hint q cn in
    Option.iter (fun r -> r := inhabs) rigid_inhabs;
    exty_res_chi, brs, arms
  with Contradiction _ as e ->
    (* Under default flags, emit the [-allow_dead_code] hint only when a pure
       dry run with [allow_dead:true] clears deferred disjunct patterns and
       continuations as well. *)
    if not allow_dead && !dead_hint then (
      let ok =
        try
          ignore (normalize_with_arms_inner ~project ~pr_prem:pr_formula
                    ~allow_dead:true ~run_triggers:false ~dead_hint:(ref false) q cn);
          true
        with Contradiction _ | Report_toplevel _ -> false in
      if ok then deadcode_flag := true);
    raise e

let normalize q cn =
  let exty_res_chi, brs, _ = normalize_with_arms q cn in
  exty_res_chi, brs

let pr_guard_premise ppf steps =
  pr_line_list "; " (fun ppf (id, prem) ->
      fprintf ppf "#%d:%a" id pr_formula prem) ppf steps

let normalize_guard_cnstrnt q cn =
  let _, brs, arms, _ =
    normalize_with_arms_inner ~allow_dead:true ~run_triggers:false
      ~project:(fun steps _ -> steps) ~pr_prem:pr_guard_premise
      ~keep_notex:true ~dead_hint:(ref false) q cn in
  brs, arms

let vs_hist_alien_term increase = function
  | Num_term t -> NumDefs.iter_term_vars increase t
  | Order_term t -> OrderDefs.iter_term_vars increase t
  | Lattice_term t -> LatticeDefs.iter_term_vars increase t

let vs_hist_typ increase =
  typ_fold {(typ_make_fold (fun _ _ -> ()) ())
            with fold_tvar = (fun v -> increase v);
                 fold_alien = vs_hist_alien_term increase}

let vs_hist_alien_atom increase = function
    | Num_atom a -> NumDefs.iter_terms
                      (NumDefs.iter_term_vars increase) a
    | Order_atom a -> OrderDefs.iter_terms
                      (OrderDefs.iter_term_vars increase) a
    | Lattice_atom a -> LatticeDefs.iter_terms
                      (LatticeDefs.iter_term_vars increase) a

let vs_hist_atom increase = function
  | Eqty (t1, t2, _) ->
    vs_hist_typ increase t1; vs_hist_typ increase t2
  | CFalse _ -> ()
  | PredVarU (_, t, _) -> vs_hist_typ increase t
  | PredVarB (_, t1, t2, _) ->
    vs_hist_typ increase t1; vs_hist_typ increase t2
  | NotEx (t, _) -> vs_hist_typ increase t
  | RetType (t1, t2, _) ->
    vs_hist_typ increase t1; vs_hist_typ increase t2
  | Terms.A a -> vs_hist_alien_atom increase a

let vs_hist_sb increase sb =
  List.iter (fun (v,(t,_)) -> increase v; vs_hist_typ increase t) sb

(* Solved premises without their locations, each sort's atoms sorted. *)
module SolvedMap = Map.Make (struct
    type t = (var_name * typ) list * NumDefs.formula * OrderDefs.formula
             * LatticeDefs.formula * formula
    let compare = Stdlib.compare
  end)

let simplify preserve q brs =
  (* Prune "implies true" branches. *)
  let brs = List.filter
      (function _, [] -> false | _ -> true) brs in
  (* Predicate variables for invariants of recursive definitions (some
     positive occs of unary pred vars are for postconditions). *)
  let chi_rec = Hashtbl.create 2 in
  let collect_chi_rec (prem, _) = List.iter
      (function PredVarU (i, _, _) -> Hashtbl.replace chi_rec i ()
              | _ -> ()) prem in
  List.iter collect_chi_rec brs;
  (* Prune uninformative variables. *)
  let ht = Hashtbl.create 255 in
  let increase v =
    try
      let n = Hashtbl.find ht v in
      Hashtbl.replace ht v (n+1)
    with Not_found -> Hashtbl.add ht v 1 in
  let count v =
    try Hashtbl.find ht v with Not_found -> 0 in
  List.iter
    (fun (prem,concl) ->
       List.iter (vs_hist_atom increase) prem;
       List.iter (vs_hist_atom increase) concl)
    brs;
  let redundant_atom in_prem = function
    | Eqty (TVar v, _, _)
    | Eqty (_, TVar v, _) ->
      not (VarSet.mem v preserve) && count v = 1
      && (in_prem || not (q.uni_v v))       (* FIXME: use cmp_v? *)
    | _ -> false in                         (* FIXME: check other sorts? *)
  let nonred_pr_atom a = not (redundant_atom true a) in
  let nonred_atom a = not (redundant_atom false a) in
  (* FIXME: should branch merging and invariant search use the same
     classification of nonrecursive branches? *)
  let is_nonrec prem concl =
    not (List.exists (function
        | PredVarU (i, _, _) -> Hashtbl.mem chi_rec i
        | _ -> false) concl) &&
    not (List.exists (function
        | PredVarB (i, _, _, _) -> true(* Hashtbl.mem chiK_res i *)
        | _ -> false) prem) in
  let brs = List.map
      (fun (prem,concl) ->
         List.filter nonred_pr_atom prem,
         List.filter nonred_atom concl)
      brs in
  (* Merge branches with the same premise. Optionally,
     do not merge branches when
     one is non-recursive and the other is recursive. *)
  (* Roughly like [map_reduce (@) [] brs] *)
  (* Premises are equivalent when they have the same number. A contradictory
     premise has none, and is equivalent to no premise. A premise is solved
     only when there is another to compare it with. *)
  let solved = ref SolvedMap.empty and next = ref 0 in
  let number prem =
    match unify ~use_quants:false q prem with
    | exception Contradiction _ -> None
    | {cnj_typ; cnj_num; cnj_ord; cnj_lat; cnj_so} ->
      let sorted cnj = List.sort compare cnj in
      (* TODO: use entailment to compare branch premises? *)
      let key =
        sorted (List.map (fun (v,(t,_)) -> v,t) (varmap_to_assoc cnj_typ)),
        sorted (NumDefs.replace_loc dummy_loc cnj_num),
        sorted (OrderDefs.replace_loc dummy_loc cnj_ord),
        sorted (LatticeDefs.replace_loc dummy_loc cnj_lat),
        sorted (replace_loc dummy_loc cnj_so) in
      (*[* Format.printf "simplify: premise %d=%a@\n%!"
        (match SolvedMap.find_opt key !solved with
         | Some n -> n | None -> !next)
        pr_formula prem; *]*)
      match SolvedMap.find_opt key !solved with
      | Some _ as n -> n
      | None ->
        let n = !next in
        incr next;
        solved := SolvedMap.add key n !solved;
        Some n in
  let equiv n1 n2 =
    match Lazy.force n1 with
    | None -> false
    | n1 -> n1 = Lazy.force n2 in
  let rec meet (nonrec1, n1, prem, concl as br1) = function
    | [] -> raise Not_found
    | (nonrec2, n2, _, concl2 as br2) :: brs ->
      if (nonrec1=nonrec2 || !merge_rec_nonrec) && equiv n1 n2
      then
        let concl = concl @ concl2 in
        (is_nonrec prem concl, n1, prem, concl) :: brs
      else br2 :: meet br1 brs in
  let rec merge acc = function
    | [] -> List.rev acc
    | (_, _, prem, concl as br) :: brs ->
      match meet br brs with
      | brs -> merge acc brs
      | exception Not_found -> merge ((prem, concl)::acc) brs in
  let brs = List.map (fun (prem, concl) ->
      is_nonrec prem concl, lazy (number prem), prem, concl) brs in
  let brs = merge [] brs in
  (*[* Format.printf
    "simplify: ended phase 1; start solving RetType. brs=@\n%a@\n%!"
    pr_brs brs; *]*)
  let retypes, brs = fold_map
      (fun retypes (prem, concl) ->
         let concl = solve ~use_quants:false q concl in
         let more, cnj_so = partition_map
           (function
             | RetType (TVar v1, t2, lc) -> Left (v1, t2, lc)
             | RetType _ -> assert false
             | a -> Right a)
           concl.cnj_so in
         more @ retypes, (prem, {concl with cnj_so}))
      [] brs in
  let brs = List.map
      (fun (prem, concl) ->
         let more = map_some
           (fun (v1, t2, lc2) ->
             try
               let t1, lc1 = VarMap.find v1 concl.cnj_typ in
               let t1 = return_type t1 in
               Some (Eqty (t1, t2, loc_union lc1 lc2))
             with Not_found -> None)
           retypes in
         prem, more @ unsep_formulas concl)
      brs in
  List.stable_sort
    (fun (prem1,_) (prem2,_) -> List.length prem1 - List.length prem2)
    brs

(** {2 Postprocessing and printing} *)

let reset_state () =
  Hashtbl.clear phantom_enumeration;
  Hashtbl.clear phantom_enumeration_arg;
  fresh_expr_var_id := 0; fresh_chi_id := 0
