(** Substitution separation, transitive closure, and solved form for the
    native numeric sort ({!NumSort}, #349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Defs
open NumDefs
open Num
open Aux
open NumLogic

let separate_subst = NumLogic.separate_subst

let unexpand_cst lhs rhs loc =
  let unpack = function
    | Cst (i, j) -> [], !/i // !/j
    | (Lin _ | Mul _) as t -> [t], !/0
    | Add ts ->
      match List.rev ts with
      | Cst (i, j) :: vars -> vars, !/i // !/j
      | vars -> vars, !/0 in
  let lhs_vars, lhs_cst = unpack lhs in
  let rhs_vars, rhs_cst = unpack rhs in
  let lhs = if lhs_vars = [] then Cst (0, 1) else Add lhs_vars in
  let rhs = if rhs_vars = [] then Cst (0, 1) else Add rhs_vars in
  lhs, rhs, lhs_cst -/ rhs_cst, loc

let add_cst t j k =
  assert (k > 0);
  match t with
  | Add ts -> Add (ts @ [Cst (j, k)])
  | t -> Add [t; Cst (j, k)]

let expand_of_cst_opt lhs rhs cst =
  let left () =
    Option.map (fun (j, k) -> add_cst lhs j k, rhs) (source_fraction_opt cst)
  and right () =
    Option.map (fun (j, k) -> lhs, add_cst rhs j k)
      (source_fraction_opt (minus_num cst)) in
  match sign_num cst with
  | 0 -> Some (lhs, rhs)
  | s when s > 0 ->
    (match left () with
     | Some _ as r -> r
     | None -> right ())
  | _ ->
    (match right () with
     | Some _ as r -> r
     | None -> left ())

let transitive_cl q cnj =
  let cmp_v = make_cmp q in
  let eqs, ineqs, other =
    List.fold_left (fun (eqs, ineqs, other) a ->
        match a with
        | Eq (t1, t2, loc) ->
          let (_, _, cst, _ as e1) = unexpand_cst t1 t2 loc in
          let e2 = unexpand_cst t2 t1 loc in
          let other = if num_fits_atom cst then other else a :: other in
          e2 :: e1 :: eqs, ineqs, other
        | Leq (t1, t2, loc) ->
          let (_, _, cst, _ as e) = unexpand_cst t1 t2 loc in
          let other = if num_fits_atom cst then other else a :: other in
          eqs, e :: ineqs, other
        | a -> eqs, ineqs, a :: other)
      ([], [], []) cnj in
  let eqs = List.rev eqs and ineqs = List.rev ineqs and other = List.rev other in
  let eqs = ineq_transitive_cl ~cmp_v eqs in
  let cmp_v v1 v2 = Stdlib.compare v1 v2 in
  let ineqs = ineq_transitive_cl ~cmp_v ineqs in
  let cnj = Hashtbl.fold
      (fun (i, j) (cst, lc) cnj ->
         if i < j then
           match expand_of_cst_opt i j cst with
           | Some (lhs, rhs) -> Eq (lhs, rhs, lc) :: cnj
           | None -> cnj
         else cnj)
      eqs [] in
  let cnj = Hashtbl.fold
      (fun (i, j) (cst, lc) cnj ->
         match expand_of_cst_opt i j cst with
         | Some (lhs, rhs) -> Leq (lhs, rhs, lc) :: cnj
         | None ->
           match representable_lower_bound cst with
           | Some rcst ->
             (match expand_of_cst_opt i j rcst with
              | Some (lhs, rhs) -> Leq (lhs, rhs, lc) :: cnj
              | None -> cnj)
           | None -> cnj)
      ineqs cnj in
  other @ cnj

let solved_form (env : NumEnv.t) q ~keep ~bvs f =
  (* Substitution can make either arm zero. Recover the bound from
     max (0, t) = 0 before discarding undirected extrema. *)
  let collapse_opti = function
    | Opti (l, r, lc) as a ->
      (match NumDefs.opti_leq_sides l r with
       | Some (lhs, rhs) -> Leq (lhs, rhs, lc)
       | None -> a)
    | a -> a in
  let finish sb rem =
    sb, List.filter (fun a -> not (NumDefs.taut_atom_or_undir_opti a)) rem in
  try
    let sb, nsb, rem =
      separate_subst q ~no_csts:true ~keep ~bvs ~apply:false (transitive_cl q f) in
    let rest_vs = NumDefs.fvs_formula rem in
    let keep_binding v vs =
      not env.knobs.drop_csts || not (VarSet.is_empty vs) || not (VarSet.mem v rest_vs) in
    let sb = VarMap.filter (fun v (t, _) -> keep_binding v (Terms.fvs_typ t)) sb in
    let nsb = VarMap.filter (fun v t -> keep_binding v (NumDefs.fvs_term t)) nsb in
    finish sb (List.map (fun a -> collapse_opti (NumDefs.nsubst_atom nsb a)) rem)
  with Failure msg when msg = "int_of_big_int" ->
    (* Repivoting or applying a substitution can push a writable min_int term
       past the source coefficient range. Keep the incoming formula as-is
       with an empty substitution rather than failing export. *)
    finish VarMap.empty (List.map collapse_opti f)
