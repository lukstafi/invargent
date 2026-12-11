(** Preparation, candidate validation, and joint abduction shared by the
    finite sorts ({!OrderSort} and {!LatticeSort}) (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

let abd ~satisfiable ~subformula ~negation_elim ~abduct ~dissociate ~negatives brs =
  if dissociate then [], [] else
  let verif_cns = List.filter_map (fun (_, _, prem, _) ->
      let concl = List.concat_map (fun (_, _, p, c) ->
          if subformula p prem then c else []) brs in
      match satisfiable (prem @ concl) with
      | Aux.Right st -> Some st
      | Aux.Left (Terms.Contradiction _) -> None
      | Aux.Left exn -> raise exn) brs in
  let neg = if negatives = [] then [] else negation_elim ~verif_cns negatives in
  let positive = List.filter (fun (_, _, _, c) -> c <> []) brs in
  if positive = [] && neg = [] then [], []
  else abduct ~verif_cns ((true, [], [], neg) :: positive)

let validate ~implies_discard ~satisfiable ~fvs ~refuses_foreign
    q ~bvs ?(discard = []) ?(verif_cns = []) ?(validation = []) ans =
  if implies_discard ans discard then None else
  match satisfiable ?state:None ans with
  | Aux.Left _ -> None
  | Aux.Right st_ans ->
    (* Reject a candidate whose closure gives a universal outside [bvs] the
       last word, such as an opened package's variable, so the search
       backtracks here instead of failing later in the split. *)
    let has_foreign_uni =
      Defs.VarSet.exists (fun v -> q.Defs.uni_v v && not (Defs.VarSet.mem v bvs))
        (fvs ans) in
    if has_foreign_uni && refuses_foreign st_ans then None else
    if not (List.for_all (fun st -> Aux.is_right (satisfiable ?state:(Some st) ans)) verif_cns)
    then None else
    let rec check_val acc = function
      | [] -> Some (List.rev acc)
      | (vs, st) :: rest ->
        match satisfiable ?state:(Some st) ans with
        | Aux.Left _ -> None
        | Aux.Right st' -> check_val ((vs, st') :: acc) rest in
    check_val [] validation

let joint ~sort ~name ~limit ~observe ~note ~satisfiable ~fvs ~formula_of_sort
    ~implies_discard ~branch_implies ~collapse ~attempt ~discard ~verif_cns brs =
  let branches = List.map (fun (_, _, prem, concl) -> prem, concl) brs in
  let live = List.filter (fun (_, concl) -> concl <> []) branches in
  if live = [] then [], [] else
  let validation = List.filter_map (fun (prem, concl) ->
      match satisfiable ?state:None (prem @ concl) with
      | Aux.Right st -> Some (Defs.VarSet.union (fvs prem) (fvs concl), st)
      | Aux.Left _ -> None) branches in
  let refuse culprit =
    let concl = match culprit with
      | Some (_, concl) -> formula_of_sort concl
      | None -> [] in
    let lc = List.fold_left Defs.loc_union Defs.dummy_loc (List.map Terms.atom_loc concl) in
    Terms.NoAnswer (sort, name ^ " abduction failed", None, lc) in
  let ans =
    JointAbd.run ~sort ~limit ~observe ~note
      ~taut:(fun ans -> ans = []) ~cut:Fun.id
      ~attempt ~refuse ~discard ~validation [] live in
  let preserves atoms =
    not (implies_discard atoms discard) &&
    Aux.is_right (satisfiable ?state:None atoms) &&
    List.for_all (fun st -> Aux.is_right (satisfiable ?state:(Some st) atoms)) verif_cns &&
    List.for_all (fun (prem, concl) -> branch_implies atoms prem concl) live in
  let rec trim kept = function
    | [] -> List.rev kept
    | a :: rest ->
      let others = List.rev_append kept rest in
      if preserves others then trim kept rest
      else trim (a :: kept) rest in
  [], trim [] (collapse ans)
