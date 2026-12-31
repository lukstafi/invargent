(** Term abduction and disjunction elimination over the registered index sorts.
    Released under the GNU General Public Licence (version 2 or higher).
    (C) Lukasz Stafiniak 2013–2026. *)

open Aux
open Defs
open Terms

module Make
    (L : sig val sorts : Sort.packed list end)
    (Env : sig val phantom_family : cns_name -> cns_name list end) : Sort.HOST = struct
  module Term = TermAbd.Make (L)
  module MS = Sorts.Make (L)
  module Disj = TermDisjElim.Make (L)

  type discard = {
    terms : (var_name list * subst) list;
    indices : (sort * formula) list;
  }

  let no_discard = { terms = []; indices = [] }
  let is_empty_discard d = d = no_discard

  let sort_discards sort d =
    List.filter_map (fun (s, f) ->
        if s = sort || (is_numeric_sort s && is_numeric_sort sort) then Some f else None)
      d.indices

  let cut sort atoms d =
    let sep = sep_formulas atoms in
    if sort = Type_sort && not (VarMap.is_empty sep.cnj_typ) then
      Some (sort, { d with terms = ([], sep.cnj_typ) :: d.terms })
    else List.find_map (fun (Sort.Sort (module S)) ->
        if sort <> Type_sort && not (S.handles_sort sort) then None
        else match S.part sep with
          | [] -> None
          | f ->
            let key = if sort = Type_sort then S.sort else sort in
            Some (key, { d with indices = (key, S.formula_of_sort f) :: d.indices }))
        L.sorts

  let early_sorts, late_sorts =
    List.partition (fun (Sort.Sort (module S)) -> S.check_premise) L.sorts

  let check sorts sep =
    List.iter (fun (Sort.Sort (module S)) ->
        match S.satisfiable (S.part sep) with Right _ -> () | Left exn -> raise exn)
      sorts

  type branch = {
    input : Problem.abd_branch;
    premise : sep_formula;
    conclusion : sep_formula;
  }

  let prepare q ~nodeadcode ~flags input =
    let premise =
      try
        let p = unify ~use_quants:false q input.Problem.prem in
        if List.exists (function CFalse _ -> true | _ -> false) p.cnj_so then None
        else (check early_sorts p; Some p)
      with Contradiction _ as exn ->
        if nodeadcode then (flags := { !flags with deadcode = true }; raise exn);
        None in
    Option.bind premise (fun premise ->
        let conclusion = solve ~use_quants:false q input.concl in
        assert (conclusion.cnj_so = []);
        try check late_sorts premise; Some { input; premise; conclusion }
        with Contradiction _ -> None)

  let validation q br =
    try
      let both = combine_sbs q [br.premise.cnj_typ; br.conclusion.cnj_typ] in
      (* Equalities induced by unification precede the original index facts. *)
      let facts = update_sep ~typ_updated:true ~more:both
          (update_sep ~typ_updated:true ~more:br.premise br.conclusion) in
      Some (fvs_formula (unsep_formulas br.conclusion), MS.extend MS.empty_state facts)
    with Contradiction _ -> None

  let negatives solve_guard project guards =
    List.filter_map (fun (g : formula Sort.negative) ->
        try
          let cell = solve_guard g.cell in
          check early_sorts cell;
          Some (project g cell)
        with Contradiction _ -> None) guards

  let term_exclusions q bvs states guards =
    let candidates p =
      List.filter_map (function
          | v, (TCons (name, _), loc) when VarSet.mem v bvs ->
            let names = List.filter (fun n ->
                try ignore (Term.validate q states (VarSet.singleton v) v (TCons (n, [])) loc);
                    true
                with Contradiction _ -> false) (Env.phantom_family name) in
            if names = [] then None else Some (v, (names, loc))
          | _ -> None) (varmap_to_assoc p.cnj_typ) in
    collect (concat_map candidates guards)
    |> List.filter_map (function
        | v, (names, loc) :: rest ->
          (match List.fold_left list_inter names (List.map fst rest) with
           | [name] -> Some (v, (TCons (name, []), loc))
           | _ -> None)
        | _ -> assert false)
    |> varmap_of_assoc

  let run_sorts ~settings q (call : Sort.abd_call) ~discard ~flags branches guards =
    let empty sep = List.for_all (fun (Sort.Sort (module S)) -> S.part sep = []) L.sorts in
    let rec loop first vs answers guards = function
      | [] -> vs, List.concat (List.rev answers)
      | Sort.Sort (module S) :: tail ->
        let negatives = List.filter_map (fun Sort.{cell; premise; loc} ->
            let f = S.part cell in
            if f <> [] || (first && empty cell) then
              Some Sort.{cell = f; premise = S.part premise; loc}
            else None) guards in
        let brs = List.map (fun (br, (p, c)) ->
            br.input.is_nonrec, br.input.chi_pos,
            S.part p @ S.part br.premise, S.part c @ S.part br.conclusion) branches in
        let cuts = List.map S.sort_formula (sort_discards S.sort discard) in
        match S.abd ~settings q call ~discard:cuts ~negatives brs with
        | Error (exn, more) -> flags := Problem.merge_flags !flags more; raise exn
        | Ok ((new_vs, answer), more) ->
          flags := Problem.merge_flags !flags more;
          let guards = if tail = [] then [] else List.filter (fun Sort.{cell = sep; _} ->
              let needed = List.exists (fun (Sort.Sort (module Next)) ->
                  Next.part sep <> []) tail in
              needed && (let part = S.part sep in
                         part = [] || is_right (S.satisfiable (answer @ part)))) guards in
          loop false (new_vs @ vs) (S.formula_of_sort answer :: answers) guards tail in
    loop true [] [] guards L.sorts

  (* Calls instantiate polymorphic inputs independently. Each call sample gets
     its own consistency state on the candidate, matching [Abduction.ml:1613]. *)
  let sample_validation sample =
    try
      Some (fvs_formula (unsep_formulas sample), MS.extend MS.empty_state sample)
    with Contradiction _ -> None

  (* Unification gives a variable the index of its first equation, and turns
     each later one into a numeric equation of its own. So one of two numbers
     that clash can be left in an equation between types. *)
  let with_bound_numbers inputs exn =
    let extend loc = match loc.clash with
      | None -> loc
      | Some clash ->
        let bound = concat_map (fun (input : Problem.abd_branch) ->
            let sides = concat_map (function
                | A (Num_atom (NumDefs.Eq (t1, t2, at)))
                  when List.mem (at.beg_pos, at.end_pos) clash.needed -> [t1; t2]
                | _ -> []) input.concl in
            List.filter_map (function
                | Eqty (TVar _, TCons (name, [Alien (Num_term t)]), at)
                  when name = integertype && at <> dummy_loc && List.mem t sides ->
                  Some (at.beg_pos, at.end_pos)
                | _ -> None) input.concl) inputs in
        {loc with clash = Some {clash with bound}} in
    match exn with
    | Contradiction (sort, msg, tys, loc) -> Contradiction (sort, msg, tys, extend loc)
    | NoAnswer (sort, msg, tys, loc) -> NoAnswer (sort, msg, tys, extend loc)
    | exn -> exn

  let abd ~settings ~sort_negatives ~call_inputs q (call : Sort.abd_call) ~discard inputs guards =
    let flags = ref empty_solver_flags in
    try
      let branches = List.filter_map (prepare q ~nodeadcode:settings.Settings.nodeadcode ~flags) inputs in
      let call_states = List.filter_map sample_validation call_inputs in
      let states = call_states @ List.filter_map (validation q) branches in
      let prior = if call.neg_before_abd then
          negatives (unify ~use_quants:false q) (fun _ p -> p) guards
        else [] in
      let neg_validate (_, ans) =
        List.fold_left (fun count p ->
            try ignore (combine_sbs ~use_quants:false q [p.cnj_typ; ans]); count + 1
            with Contradiction _ -> count) 0 prior in
      let excluded = term_exclusions q call.bvs states prior in
      let terms = List.map (fun br -> br.premise, br.conclusion.cnj_typ) branches in
      let cand, aliens, tvs, ans, residuals =
        Term.abd_typ settings q ~bvs:call.bvs ~settle_types:call.settle_types
          ~dissociate:call.dissociate
          ~validation:states ~neg_validate ~discard:discard.terms ~flags
          ((sep_formulas [], excluded) :: terms) in
      let guards = if sort_negatives then
          let solve_guard f = combine_sbs ~use_quants:false q ~more_phi:f [ans] in
          negatives solve_guard (fun g cell ->
              (* The term answer can link a pattern local to an index parameter.
                 A failed projection must never discard the full guard. *)
              let premise =
                if g.cell == g.premise then cell
                else try solve_guard g.premise with Contradiction _ -> sep_formulas [] in
              Sort.{cell; premise; loc = g.loc}) guards
        else [] in
      let vs, atoms = run_sorts ~settings q call ~discard ~flags
          (List.combine branches (List.tl residuals)) guards in
      Ok ((cand, aliens, (vs @ tvs, to_formula ans @ atoms)), !flags)
    with (Contradiction _ | NoAnswer _ | Suspect _) as exn ->
      Error (with_bound_numbers inputs exn, !flags)

  let disjelim = Disj.disjelim
end
