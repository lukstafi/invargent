let fixture_dir dir probe =
  let local = Filename.concat "." dir in
  if Sys.file_exists (Filename.concat local probe) then local
  else Filename.concat ".." dir

let fixture_path ?(check_file=false) dir name =
  let probe = if check_file then name ^ ".gadt" else "" in
  Filename.concat (fixture_dir dir probe) name

let example_path = fixture_path ~check_file:true "examples"

(** Replaces every occurrence of [sub] in [text], failing if there is none.
    Use this for fixture edits so a stale fragment does not pass silently. *)
let replace_all text ~sub ~by =
  let n = String.length text and m = String.length sub in
  if m = 0 then invalid_arg "TestFixtures.replace_all: empty pattern";
  let buf = Buffer.create n in
  let rec go i found =
    if i + m > n then (
      Buffer.add_string buf (String.sub text i (n - i));
      if not found then failwith ("no " ^ sub))
    else if String.sub text i m = sub then (Buffer.add_string buf by; go (i + m) true)
    else (Buffer.add_char buf text.[i]; go (i + 1) found) in
  go 0 false;
  Buffer.contents buf

(** Replaces every occurrence of [sub] in [s], allowing [sub] to be absent.
    Use this for normalizing output; fixture edits must use {!replace_all}. *)
let substitute_all ~sub ~by s =
  let n = String.length sub in
  let buf = Buffer.create (String.length s) in
  let rec go i =
    if i > String.length s - n then Buffer.add_string buf (String.sub s i (String.length s - i))
    else if String.sub s i n = sub then (Buffer.add_string buf by; go (i + n))
    else (Buffer.add_char buf s.[i]; go (i + 1)) in
  if n = 0 then s else (go 0; Buffer.contents buf)

(** Runs [f ()] under [Strategy.without []] (clearing and restoring the
    reached-strategy log while preserving any enclosing disabled set) and
    returns its result together with the strategies reached during [f ()]. *)
let reached_during f =
  Strategy.without [] (fun () ->
      let res = f () in
      res, Strategy.reached ())

(** Each 46 × 46 index fits by itself. Comparing the two disjoint products
    exceeds the 4,096-monomial cap. *)
let oversized_invariant_pair lc2 =
  let open Defs in
  let open Terms in
  let make_int_prod_term p1 p2 n =
    let vs1 = List.init n (fun i -> VNam (Int_sort, Printf.sprintf "%s%d" p1 i))
    and vs2 = List.init n (fun j -> VNam (Int_sort, Printf.sprintf "%s%d" p2 j)) in
    vs1 @ vs2,
    NumDefs.Mul [
      NumDefs.Add (List.map (fun v -> NumDefs.Lin (1, 1, v)) vs1);
      NumDefs.Add (List.map (fun v -> NumDefs.Lin (1, 1, v)) vs2);
    ] in
  let inv_vs1, inv_p1 = make_int_prod_term "n" "m" 46 in
  let inv_vs2, inv_p2 = make_int_prod_term "k" "l" 46 in
  let pair_cns = CNam "Pair" in
  [
    ITypConstr (None, pair_cns, [Int_sort; Int_sort], dummy_loc);
    (* The impossible premise clears the single-index bounds so invariant
       derivation reaches the comparison of the two products. *)
    IValConstr (None, CNam "MkPair", inv_vs1 @ inv_vs2,
                [A (Num_atom (NumDefs.Leq (NumDefs.Cst (1, 1), NumDefs.Cst (0, 1), lc2)))],
                [], pair_cns,
                [Alien (Num_term inv_p1); Alien (Num_term inv_p2)],
                Written, lc2);
  ]
