(* Counterpart to Binary.lean. Exercise the production decision kernel
   and the independent SMT checker on the same closed requirement. *)
open Defs
open Terms
open LatticeDefs

let test name chains expected =
  let p = match build_poset chains with
    | Ok p -> p
    | Error msg -> failwith msg in
  let atom = Leq (Const "A", Join (Const "B", Join (Const "C", Const "D")), dummy_loc) in
  let inference = match LatticeLogic.satisfiable p [atom] with
    | Aux.Right _ -> true
    | Aux.Left (Terms.Contradiction (Lattice_sort, _, _, _)) -> false
    | Aux.Left e -> raise e in
  let leaf = Checker.mk_leaf ~kind:Checker.Inhabitation ~what:name
      (A (Lattice_atom atom)) in
  let query = Checker.SatEx ([], Checker.Atoms [leaf]) in
  let checked = match Checker.check_items_by_lattice [name, query, p] with
    | () -> true
    | exception Checker.Rejected {refuted = true; _} -> false in
  Printf.printf "%s  inference=%b  checked=%b\n%!" name inference checked;
  if inference <> expected || checked <> expected then failwith name

let () =
  test "four unrelated generators" [["A"]; ["B"]; ["C"]; ["D"]] false;
  test "A below B" [["A"; "B"]; ["C"]; ["D"]] true;
  test "A below D" [["A"; "D"]; ["B"]; ["C"]] true
