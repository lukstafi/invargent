(* Current-HEAD numeric oracle for thesis-review-41 (post-#147/#349).
   Speaks the same tab-separated wire protocol as thesis-review-41-numeric.ml:
   observed term, premise, package, then one field per admission cell.
   j,k are keys and m,n are witnesses. All parsed variables are cast to
   Num_sort so the first column matches NumQuery.common_result_possible over
   the rationals, while the second column equates a fresh Int_sort coordinate
   to the observed term so NumQuery.common_result_check dispatches to
   integer_observation_possible. *)
open Defs

let to_num_var = function
  | VNam (Int_sort, s) -> VNam (Num_sort, s)
  | VId (Int_sort, i) -> VId (Num_sort, i)
  | v -> v

let to_num_formula phi =
  let sb =
    VarSet.fold (fun v acc ->
        let v' = to_num_var v in
        if v' = v then acc else VarMap.add v v' acc)
      (NumDefs.fvs_formula phi) VarMap.empty in
  if VarMap.is_empty sb then phi
  else List.map (NumDefs.hvsubst_atom sb) phi

let names xs = vars_of_list (List.map (fun s -> VNam (Num_sort, s)) xs)

let formula s =
  to_num_formula
    (NumLogic.sort_formula (Parser.formula Lexer.token (Lexing.from_string s)))

let term s = match formula ("0=" ^ s) with
  | [NumDefs.Eq (_, t, _)] -> t
  | _ -> failwith "expected a numeric term"

let query value pre post cells =
  let keys = names ["j"; "k"] and witnesses = names ["m"; "n"] in
  let admissions = List.map formula cells and post = formula post in
  let pre = formula pre in
  let obs = term value in
  let rat =
    NumQuery.common_result_possible ~keys ~witnesses ~admissions ~post pre in
  (* Use a named Int_sort coordinate matching source-program Integer indices
     (distinct from any parser-accepted identifier, which starts with a letter). *)
  let r = VNam (Int_sort, "_obs") in
  let int_pre = NumDefs.Eq (NumDefs.Lin (1, 1, r), obs, dummy_loc) :: pre in
  rat, NumQuery.common_result_check ~max_rows:8192
    ~keys ~witnesses ~admissions ~post int_pre

(* The two-column protocol cannot distinguish no coverage from partial
   coverage. With only the first midpoint, 1 escapes and 0 is covered. *)
let test_fractional_cell () =
  let post =
    "-1≤l ∧ l≤1 ∧ min(l+1,-l)≤0 ∧ min(l+i + -k,k+i + -l)≤0 ∧ min(k + -1,l+1)≤0" in
  match query "l" "3 i=1 ∧ 0≤l ∧ l≤1" post ["4 k=1"] with
  | true, NumQuery.Uncovered { exact = true; none_covered = false } -> ()
  | _, NumQuery.Uncovered { exact = true; none_covered = true } ->
    failwith "fractional cell: exact but none_covered=true"
  | _ -> failwith "fractional cell: expected exact partial coverage"

let run line = match String.split_on_char '\t' line with
  | value :: pre :: post :: cells ->
    let rat, result = query value pre post cells in
    let int_ok = match result with
      | NumQuery.Covered -> false
      | NumQuery.Uncovered { exact = true; _ } -> true
      | NumQuery.Uncovered { exact = false; _ } ->
        failwith "inexact common_result_check result" in
    let verdict b = if b then "sat" else "unsat" in
    Printf.printf "%s %s\n" (verdict rat) (verdict int_ok)
  | _ -> failwith "expected an observation, premise and package"

let () =
  match Array.to_list Sys.argv with
  | [_; "--test-fractional-cell"] -> test_fractional_cell ()
  | _ -> try while true do run (read_line ()) done with End_of_file -> ()
