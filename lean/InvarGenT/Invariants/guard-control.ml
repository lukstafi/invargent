(* Counterpart to Guard.lean. Like CheckerTest #80 this calls the checker
   on an inferred annotation directly. No inference or surface syntax is
   involved in the local binding. Run from the repository root as in README. *)
open Defs
open Terms

let declarations () =
  Terms.reset_state ();
  Parser.program Lexer.token (Lexing.from_string {|
datatype Packet : int
datacons Pack : ∀n[0≤n]. Integer n ⟶ Packet n
external need : ∀n[0≤n]. Packet n → Bool = "fun _ -> true"
|})
  |> List.map (function
  | TypConstr (d, n, sorts, inv, l) -> ITypConstr (d, n, sorts, inv, l)
  | ValConstr (d, name, vs, phi, args, c_n, c_args, l) ->
    IValConstr (d, name, vs, phi, args, c_n, List.map (fun v -> TVar v) c_args, Written, l)
  | PrimVal (d, x, sch, ext, l) -> IPrimVal (d, x, sch, ext, l)
  | _ -> assert false)

let num_v name =
  let sort = if String.contains (var_letters Num_sort) name.[0] then Num_sort else Int_sort in
  VNam (sort, name)

let packet v = TCons (CNam "Packet", [TVar v])
let boolean = TCons (booltype, [])
let k = num_v "k"
let n = num_v "n"
let loc = dummy_loc
let wrap body =
  declarations () @ [ILetRecVal (None, "bad", body, ([], [], boolean), [], no_choices,
                                    Inferred, loc)]
let bad_fun = Lam (None, [One loc, [], AssertFalse loc], loc)
let run expected name body =
  let accepted = match Checker.check_program (wrap body) with
    | () -> true
    | exception Checker.Rejected {msg; refuted = true; _}
      when Aux.contains msg "assert false is reachable" -> false
    | exception Checker.Rejected {msg; _} -> failwith msg in
  Printf.printf "%s: %s\n%!" name (if accepted then "accepted" else "refuted");
  if accepted <> expected then failwith ("unexpected verdict for " ^ name)

let test expected name params guard y =
  let scheme = params, guard, Fun (packet y, boolean) in
  let body = Letrec (None, (scheme, false, Inferred), "h", bad_fun,
                     Cons (CNam "True", [], loc), loc) in
  run expected name body

let nested expected name guard =
  let integer = TCons (integertype, [TVar n]) in
  let outer = [n], guard, Fun (integer, integer) in
  let inner = [], [], Fun (packet n, boolean) in
  let local = Letrec (None, (inner, false, Inferred), "h", bad_fun, Var ("y", loc), loc) in
  let identity = Lam (None, [PVar ("y", loc), [], local], loc) in
  let body = Letrec (None, (outer, false, Inferred), "f", identity,
                     Cons (CNam "True", [], loc), loc) in
  run expected name body

let witness_only () =
  let test = A (Num_atom
      (NumDefs.Leq (NumDefs.Cst (0, 1), NumDefs.Lin (1, 1, k), loc))) in
  let scheme = [n], [test], Fun (packet n, boolean) in
  let call = App (Var ("need", loc), Var ("x", loc), loc) in
  let using_need = Lam (None, [PVar ("x", loc), [], call], loc) in
  let body = Letrec (None, (scheme, false, Inferred), "h", using_need,
                     Cons (CNam "True", [], loc), loc) in
  run true "0 ≤ k, call need" body

let eq a b = A (Num_atom (NumDefs.Eq (a, b, loc)))
let var x = NumDefs.Lin (1, 1, x)
let const x = NumDefs.Cst (x, 1)
let () =
  test false "direct" [] [] k;
  test false "all n" [n] [] n;
  test true "n = k" [n] [eq (var n) (var k)] n;
  test true "n = -1" [n] [eq (var n) (const (-1))] n;
  test false "n = 2" [n] [eq (var n) (const 2)] n;
  test false "n = k, k = 2" [n] [eq (var n) (var k); eq (var k) (const 2)] n;
  nested false "outer all n" [];
  nested true "outer n = k" [eq (var n) (var k)];
  nested false "outer n = k, k = 2" [eq (var n) (var k); eq (var k) (const 2)];
  witness_only ()
