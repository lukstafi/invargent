(** Preparation shared by the finite sorts' abduction stages (#349).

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
