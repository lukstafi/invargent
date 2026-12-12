(* Read closed terms produced by Replay.lean. Validate req2 in the
   production inference kernel and with equation pins in the checker. *)
open Defs
open Terms
open LatticeDefs

let decode word =
  let rec tree = function
    | '0' :: rest -> Bot, rest
    | '1' :: rest -> Top, rest
    | ('A' | 'B' | 'C' | 'D' | 'X' | 'U' | 'V' as g) :: rest ->
      Const (String.make 1 g), rest
    | ('&' | '|' as op) :: rest ->
      let a, rest = tree rest in
      let b, rest = tree rest in
      (if op = '&' then Meet (a, b) else Join (a, b)), rest
    | _ -> invalid_arg word in
  match tree (List.of_seq (String.to_seq word)) with
  | t, [] -> t
  | _ -> invalid_arg word

let p = match build_poset [
    ["A"; "U"]; ["A"; "V"]; ["B"; "U"]; ["B"; "V"]; ["C"; "U"]; ["C"; "V"];
    ["D"]; ["X"]] with
  | Ok p -> p
  | Error msg -> failwith msg

let h = VNam (Lattice_sort, "h1")
let k = VNam (Lattice_sort, "h2")
let le a b = Leq (a, b, dummy_loc)
let req =
  let lower = Join (Join (LVar h, LVar k), Const "X") in
  let upper = Meet (Const "X", LVar h) in
  List.map (fun a -> le (Const a) lower) ["A"; "B"; "C"; "D"] @
  [le upper (Const "U"); le upper (Const "V"); le (LVar k) (Const "D")]
let forced =
  le (Meet (LVar h, LVar k))
    (Join (Const "A", Join (Meet (Const "B", LVar k), Const "C"))) :: req

let atom a = A (Lattice_atom a)

let check req name expected a b =
  let subst = VarMap.(empty |> add h (a, dummy_loc) |> add k (b, dummy_loc)) in
  let state = LatticeLogic.satisfiable_exn p [] in
  let inferred = LatticeLogic.implies_cnj p state (List.map (lsubst_atom subst) req) in
  let pin x t = atom (Eq (LVar x, t, dummy_loc)) in
  let goal = Checker.Atoms (List.map (fun e -> Checker.mk_leaf ~what:name (atom e)) req) in
  let query = Checker.All ([h; k], Checker.Imp ([pin h a; pin k b], goal)) in
  let checked = match Checker.check_items_by_lattice [name, query, p] with
    | () -> true
    | exception Checker.Rejected {refuted = true; _} -> false in
  Format.printf "%s  (%a, %a)  inference=%b  checked=%b@."
    name pr_term a pr_term b inferred checked;
  if inferred <> expected || checked <> expected then failwith name

let read req name =
  let a = decode (read_line ()) in
  let b = decode (read_line ()) in
  check req name true a b

let try_forced cap =
  let pool = ref 0 in
  let result = LatticeLogic.find_witness p ~premise:[] ~scope:VarSet.empty
      ~hidden:[h; k] ~pool_limit:cap ~on_pool_size:(fun n -> pool := n) forced in
  Printf.printf "OCaml forced  cap=%d  pool=%d  found=%b\n%!" cap !pool (Option.is_some result);
  match result with
  | None -> ()
  | Some terms -> check forced "OCaml forced" true (List.assoc h terms) (List.assoc k terms)

let () =
  set_lattice p;
  read req "Lean low";
  read req "Lean high";
  check req "missing C" false (Join (Const "A", Const "B")) (Const "D");
  check req "missing V" false (Const "U") (Const "D");
  (match LatticeLogic.find_witness p ~premise:[] ~scope:VarSet.empty ~hidden:[h; k] req with
   | None -> failwith "bounded search missed req2"
   | Some terms -> check req "OCaml" true (List.assoc h terms) (List.assoc k terms));
  read forced "Lean forced";
  check forced "old upper endpoint" false (Meet (Const "U", Const "V")) (Const "D");
  try_forced LatticeLogic.default_witness_pool_limit;
  if Array.length Sys.argv > 1 then try_forced (int_of_string Sys.argv.(1))
