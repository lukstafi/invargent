(** Quantifier-prefix ownership and scope checks shared by the finite sorts
    ({!OrderSort} and {!LatticeSort}) (#349, #385).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Defs

type ownership =
  | Unchecked
  | Permitted
  | Refused

let later q v w =
  match q.cmp_v w v with
  | Right_of -> true
  | Left_of -> false
  | Same_quant | Same_params -> v <> w && q.upward_of v w

let ownership q ~permitted vs =
  let elems = VarSet.elements vs in
  let maximal = List.filter (fun v ->
      not (List.exists (later q v) elems)) elems in
  match List.filter q.uni_v maximal with
  | [] -> Unchecked
  | unis ->
    if List.for_all (fun v -> VarSet.mem v permitted) unis then Permitted
    else Refused

let var_ok q ~bvs w =
  VarSet.mem w bvs || not (q.uni_v w)

let pair_ok q ~bvs ~upward_of v1 v2 =
  let b1 = VarSet.mem v1 bvs and b2 = VarSet.mem v2 bvs in
  if b1 && b2 then
    let right, left =
      if q.cmp_v v1 v2 = Right_of then v1, v2 else v2, v1 in
    upward_of left right
    || q.cmp_v right left = Same_params
    || q.cmp_v right left = Same_quant
  else
    let ok1 = var_ok q ~bvs v1 and ok2 = var_ok q ~bvs v2 in
    if ok1 && ok2 then true
    else if ok1 && q.uni_v v2 then
      upward_of v2 v1
    else if ok2 && q.uni_v v1 then
      upward_of v1 v2
    else false

let vars_ok q ~bvs ~upward_of vs =
  match VarSet.elements vs with
  | [] -> true
  | [v] -> var_ok q ~bvs v
  | elems ->
    let rec check = function
      | [] -> true
      | v1 :: rest ->
        List.for_all (pair_ok q ~bvs ~upward_of v1) rest && check rest in
    check elems
