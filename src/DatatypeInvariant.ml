(** The invariant of a datatype, an abbreviation shared by its constructors
    (#983). *)

open Defs
open Terms

let error loc fmt = Printf.ksprintf (fun msg -> raise (Report_toplevel (msg, Some loc))) fmt

let has_package =
  typ_fold {(typ_make_fold ( || ) false) with fold_exty = (fun _ _ -> true)}

let parameters name result loc =
  let args = match result with
    | TCons (c, args) when c = name ->
      (* The parser takes a tuple for one argument when the context of an
         interface declares the datatype so. An index is never a tuple. *)
      (match args with
       | [TCons (c, (_ :: _ :: _ as args))] when c = tuple -> args
       | args -> args)
    | _ ->
      error loc "The declaration of datatype %s must end in %s applied to its indices"
        (cns_str name) (cns_str name) in
  let params = List.map (fun arg -> match var_of_typ arg with
      | Some v -> v
      | None ->
        error loc "The declaration of datatype %s must name each index by a variable"
          (cns_str name)) args in
  let _ = List.fold_left (fun seen v ->
      if VarSet.mem v seen then
        error loc "The declaration of datatype %s names two indices %s"
          (cns_str name) (var_str v);
      VarSet.add v seen) VarSet.empty params in
  params

let declared name (vs, phi, result) loc =
  let params = parameters name result loc in
  List.iter (fun atom ->
      (match atom with
       | Eqty (a, b, _) when has_package a || has_package b ->
         error (atom_loc atom) "The invariant of datatype %s cannot use an existential type"
           (cns_str name)
       | _ -> ());
      match VarSet.elements (VarSet.diff (fvs_atom atom) (vars_of_list params)) with
      | [] -> ()
      | v :: _ ->
        error (atom_loc atom) "The invariant of datatype %s uses %s, which is no index of it"
          (cns_str name) (var_str v)) phi;
  List.iter (fun v ->
      if not (List.mem v params) then
        error loc "The declaration of datatype %s lists %s, which is no index of it"
          (cns_str name) (var_str v)) vs;
  params, if phi = [] then None else Some (params, phi)

let instance name (params, phi) = function
  | TCons (c, args) when c = name && List.compare_lengths params args = 0
                         && List.for_all2 (fun v t -> typ_fits_sort t (var_sort v)) params args ->
    let sb = List.fold_left2 (fun sb v t -> VarMap.add v (t, dummy_loc) sb)
        VarMap.empty params args in
    List.map2 (fun written atom ->
        let {beg_pos; end_pos; _} as loc = atom_loc written in
        replace_loc_atom
          {loc with invariant_of = Some (cns_str name, (beg_pos, end_pos))} atom)
      phi (subst_formula ~scale_num:(fun n d -> NumDefs.mul (NumDefs.Cst (n, d))) sb phi)
  | _ -> []

let reflexive = function
  | Eqty (a, b, _) -> a = b
  | A (Order_atom OrderDefs.(Eq (a, b, _) | Leq (a, b, _))) -> a = b
  | A (Lattice_atom LatticeDefs.(Eq (a, b, _) | Leq (a, b, _))) -> a = b
  | _ -> false

(* A constraint that contradicts itself implies everything, so a constructor
   without a value for its own reasons is reported for these alone. *)
let implied known atom =
  reflexive atom || List.exists (eq_atom atom) known
  || match numeric_guard_atom atom with
  | Some (Guard_num atom) ->
    let max_rows = 1024 in
    let known = List.filter_map (fun a -> match numeric_guard_atom a with
        | Some (Guard_num a) -> Some a
        | _ -> None) known in
    (try
       match NumLogic.satisfiable ~max_rows known with
       | Aux.Left _ -> true
       | Aux.Right state -> NumLogic.implies_cnj ~max_rows state [atom]
     with NumLogic.Projection_limit _ | NumLogic.Nonlinear_elimination
        | NumDefs.Coefficient_overflow _ | Contradiction _ -> false)
  | _ -> false

(* What the invariant says of each field. An equation can give a field its type,
   and an instance can bring such an equation, so the search goes on until it
   finds no other value of the datatype. *)
let rec field_instances name invariant found fields phi =
  let equations = List.filter (function Eqty _ -> true | _ -> false)
      (phi @ List.concat_map snd found) in
  let solved = try (unify ~use_quants:false empty_q equations).cnj_typ
    with Contradiction _ -> VarMap.empty in
  let values, others = List.partition_map (fun (i, field) ->
      match subst_typ solved field with
      | TCons (c, _) as t when c = name ->
        Left (i, instance name invariant (match field with TCons _ -> field | _ -> t))
      | _ -> Right (i, field)) fields in
  if values = [] then List.concat_map snd (List.sort (fun (i, _) (j, _) -> compare i j) found)
  else field_instances name invariant (values @ found) others phi

let constructor_atoms name invariant ~fields ~result phi =
  let of_result = instance name invariant result in
  field_instances name invariant [] (List.mapi (fun i t -> i, t) fields) (phi @ of_result)
  @ of_result
  |> List.fold_left (fun added atom ->
      if implied (phi @ added) atom then added else added @ [atom]) []
