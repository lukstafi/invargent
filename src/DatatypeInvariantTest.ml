(** The invariant of a datatype (#983): a program that has one against the same
    program with the constraint written in every constructor.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2026
*)

open OUnit
open Defs
open Terms
open InvarGenTTest

let list = {|datatype List : ∀a, n [0 ≤ n]. List (a, n)
datacons LNil : ∀a. List (a, 0)
datacons LCons : ∀n, a. a * List (a, n) ⟶ List (a, n + 1)
|}

let list_written_out = {|datatype List : type * int
datacons LNil : ∀a. List (a, 0)
datacons LCons : ∀n, a [0 ≤ n]. a * List (a, n) ⟶ List (a, n + 1)
|}

(* The declarations with an invariant, the same written out, and definitions
   that build and open the values. *)
let pairs = [
  "an int index, which a field and the result have", list, list_written_out,
  {|let rec append = function LNil -> (fun l -> l)
  | LCons (x, xs) -> (fun l -> LCons (x, append xs l))
let cons x l = LCons (x, l)|};
  "the ASCII spelling",
  "datatype List : all a n [0 <= n]. List (a, n)\n\
   datacons LNil : all a. List (a, 0)\n\
   datacons LCons : all n a. a * List (a, n) --> List (a, n + 1)\n",
  list_written_out, "let one = LCons (1, LNil)";
  "the form with two dots",
  {|type List = .. : ∀a, n [0 ≤ n]. List (a, n)
type List += LNil : ∀a. List (a, 0)
type List += LCons : ∀n, a. a * List (a, n) ⟶ List (a, n + 1)
|}, list_written_out, "let one = LCons (1, LNil)";
  "a constructor before its datatype",
  {|datacons LNil : ∀a. List (a, 0)
datacons LCons : ∀n, a. a * List (a, n) ⟶ List (a, n + 1)
datatype List : ∀a, n [0 ≤ n]. List (a, n)
|},
  {|datacons LNil : ∀a. List (a, 0)
datacons LCons : ∀n, a [0 ≤ n]. a * List (a, n) ⟶ List (a, n + 1)
datatype List : type * int
|}, "let one = LCons (1, LNil)";
  "a constructor that repeats the invariant",
  {|datatype List : ∀a, n [0 ≤ n]. List (a, n)
datacons LNil : ∀a. List (a, 0)
datacons LCons : ∀n, a [0 ≤ n]. a * List (a, n) ⟶ List (a, n + 1)
|}, list_written_out, "let cons x l = LCons (x, l)";
  "a constructor that says more",
  {|datatype T : ∀n [0 ≤ n]. T n
datacons A : ∀n [1 ≤ n]. Integer n ⟶ T n
|},
  {|datatype T : int
datacons A : ∀n [1 ≤ n]. Integer n ⟶ T n
|}, "let f = function A n -> n";
  "a bound that a maximum implies",
  {|datatype T : ∀n [0 ≤ n]. T n
datacons A : T 0
datacons B : ∀i, j, k [k = max (i, j)]. T i * T j ⟶ T (k + 1)
|},
  {|datatype T : int
datacons A : T 0
datacons B : ∀i, j, k [k = max (i, j) ∧ 0 ≤ i ∧ 0 ≤ j]. T i * T j ⟶ T (k + 1)
|}, "let f x y = B (x, y)";
  "indices in another order, and the names of the constructor",
  {|datatype T : ∀k, n [n ≤ k]. T (n, k)
datacons A : ∀k, n. Integer k * Integer n ⟶ T (k, n)
datacons B : ∀k, n. T (k, n) ⟶ T (k, n + 1)
|},
  {|datatype T : int * int
datacons A : ∀k, n [k ≤ n]. Integer k * Integer n ⟶ T (k, n)
datacons B : ∀k, n [k ≤ n]. T (k, n) ⟶ T (k, n + 1)
|}, "let f = function A (i, j) -> i | B _ -> 0\nlet x = B (A (1, 2))";
  "one variable for two indices",
  {|datatype T : ∀k, n [n ≤ k]. T (n, k)
datacons A : ∀k. Integer k ⟶ T (k, k)
|},
  {|datatype T : int * int
datacons A : ∀k. Integer k ⟶ T (k, k)
|}, "let x = A 3";
  "a rational index", {|datatype T : ∀x [0 ≤ x]. T x
datacons A : ∀x. Num x ⟶ T x
datacons B : ∀n. Integer n ⟶ T n
|},
  {|datatype T : num
datacons A : ∀x [0 ≤ x]. Num x ⟶ T x
datacons B : ∀n [0 ≤ n]. Integer n ⟶ T n
|}, "let x = B 3";
  "an order", {|order Low <= Mid <= High
datatype T : ∀o, p [o ≤ p]. T (o, p)
datacons A : ∀p. T (Low, p)
datacons B : ∀o, p, q. T (o, p) ⟶ T (o, q)
|},
  {|order Low <= Mid <= High
datatype T : order * order
datacons A : ∀p [Low ≤ p]. T (Low, p)
datacons B : ∀o, p, q [o ≤ p ∧ o ≤ q]. T (o, p) ⟶ T (o, q)
|}, "external let a : T (Low, Mid) = \"A\"\nlet f x = match x with A -> 1 | B y -> 1";
  "a lattice", {|lattice IO, Exn
datatype T : ∀e [IO ≤ e]. T e
datacons A : ∀e. T e
datacons B : T IO
datacons C : ∀e, f. T e * T f ⟶ T (e ⊔ f)
|},
  {|lattice IO, Exn
datatype T : lattice
datacons A : ∀e [IO ≤ e]. T e
datacons B : T IO
datacons C : ∀e, f [IO ≤ e ∧ IO ≤ f ∧ IO ≤ e ⊔ f]. T e * T f ⟶ T (e ⊔ f)
|}, "let x = C (B, B)";
  "a type", {|datatype T : ∀a, b [a = List b]. T (a, b)
datatype List : type
datacons A : ∀a, b. a * b ⟶ T (a, b)
datacons Nil : ∀a. List a
|},
  {|datatype T : type * type
datatype List : type
datacons A : ∀a, b [a = List b]. a * b ⟶ T (a, b)
datacons Nil : ∀a. List a
|}, "let f = function A (x, y) -> x\nlet x = A (Nil, True)";
  "a field that an equation makes a value of the datatype",
  {|datatype T : ∀n [1 ≤ n]. T n
datacons A : ∀n. Integer n ⟶ T n
datacons B : ∀a, n [a = T n]. a ⟶ T 1
|},
  {|datatype T : int
datacons A : ∀n [1 ≤ n]. Integer n ⟶ T n
datacons B : ∀a, n [a = T n ∧ 1 ≤ n]. a ⟶ T 1
|}, "let f x = B x\nlet g = function A _ -> 1 | B _ -> 1";
  "a field that the invariant of the result makes a value of the datatype",
  {|datatype T : ∀a, b [a = b]. T (a, b)
datacons A : ∀a, b. b * a ⟶ T (a, T (b, Int))
datacons B : T (Int, Int)
|},
  {|datatype T : type * type
datacons A : ∀a, b [b = Int ∧ a = T (b, Int)]. b * a ⟶ T (a, T (b, Int))
datacons B : T (Int, Int)
|}, "external let one : Int = \"1\"\nlet x = A (one, B)";
  "a field that the invariant of another field makes a value of the datatype",
  {|datatype T : ∀a, b [a = b]. T (a, b)
datacons A : ∀a, b. b * a * T (a, T (b, Int)) ⟶ T (Int, Int)
datacons B : T (Int, Int)
|},
  {|datatype T : type * type
datacons A : ∀a, b [b = Int ∧ a = T (b, Int)]. b * a * T (a, T (b, Int)) ⟶ T (Int, Int)
datacons B : T (Int, Int)
|}, "let f = function A (x, y, z) -> y | B as y -> y";
  "a product beyond the range of a coefficient",
  {|datatype T : ∀n [0 ≤ 3000000000 n]. T n
datacons A : T 3000000000
|},
  {|datatype T : int
datacons A : T 3000000000
|}, "let x = A";
  "a field inside another type, of which nothing is said",
  {|datatype T : ∀n [1 ≤ n]. T n
datatype Box : type
datacons A : ∀k, n. Box (T k) * (T k, Int) * (T k → Int) * Integer n ⟶ T n
|},
  {|datatype T : int
datatype Box : type
datacons A : ∀k, n [1 ≤ n]. Box (T k) * (T k, Int) * (T k → Int) * Integer n ⟶ T n
|}, "let f = function A (_, _, _, n) -> n";
  "names for the indices and no constraint",
  {|datatype List : ∀a, n. List (a, n)
datacons LNil : ∀a. List (a, 0)
|},
  {|datatype List : type * int
datacons LNil : ∀a. List (a, 0)
|}, "let x = LNil";
]

let parse source =
  reset_state ();
  Parser.program Lexer.token (Lexing.from_string source)

let constructors = List.filter (function ValConstr _ -> true | _ -> false)

let printed items = pr_to_str pr_program items

let values_of (items, _) =
  String.concat "\n" (List.map (fun (x, sch) -> x ^ " : " ^ pr_to_str pr_typscheme sch) items)

let same_as_written_out (label, declared, written_out, definitions) =
  label >:: (fun () ->
      (* Numeric, order and lattice constraints are compared as they are given to
         inference, before anything solves them. *)
      assert_equal ~printer:Fun.id
        (printed (constructors (parse written_out)))
        (printed (constructors (parse declared)));
      let results source = infer_source (source ^ definitions ^ "\n") in
      let annot = results declared and expected = results written_out in
      assert_equal ~printer:Fun.id (values_of expected) (values_of annot);
      ignore (compile_exported_ml (snd annot));
      (* The constructors of the interface already say all of it, so the
         invariant adds nothing when they are read back. *)
      let read items =
        let interface = pr_to_str pr_signature items in
        printed (constructors (Parser.signature Lexer.token (Lexing.from_string interface))) in
      let without_invariants = List.map (function
          | ITypConstr (doc, name, sorts, _, loc) -> ITypConstr (doc, name, sorts, None, loc)
          | item -> item) (snd annot) in
      assert_equal ~printer:Fun.id (read without_invariants) (read (snd annot)))

(* Each with its error, and with a neighbour that is accepted. *)
let refused_declarations = [
  "another type", "∀a, n [0 ≤ n]. List (a, n)", "must end in T applied to its indices", "∀a, n [0 ≤ n]. T (a, n)";
  "a function", "∀n. T n → T n", "must end in T applied to its indices", "∀n. T n";
  "a term for an index", "∀n [0 ≤ n]. T (n + 1)", "must name each index by a variable", "∀n [0 ≤ n + 1]. T n";
  "a constant for an index", "∀a. T (a, Int)", "must name each index by a variable", "∀a, b [b = Int]. T (a, b)";
  "a listed variable that is no index", "∀a, n. T n", "lists a, which is no index of it", "∀a, n. T (a, n)";
  "a repeated name", "∀n. T (n, n)", "names two indices n", "∀n, k [n = k]. T (n, k)";
  "a variable that is no index", "∀n, k [n = 2 k]. T n", "uses k, which is no index of it", "∀n, k [n = 2 k]. T (n, k)";
  "an unlisted variable", "∀n [n ≤ k]. T n", "uses k, which is no index of it", "∀n [n ≤ 1]. T n";
  "an existential type", "∀a [a = (∃n. Integer n)]. T a", "cannot use an existential type", "∀a, n [a = Integer n]. T (a, n)";
  "an underscore", "∀n [_ ∧ 0 ≤ n]. T n", "_ in a precondition needs a definition with a body", "∀n [0 ≤ n]. T n";
  "unlike sorts", "∀a, n [a = n]. T (a, n)", "Sort mismatch in equality", "∀a, b [a = b]. T (a, b)";
  "an undeclared element", "∀o [o ≤ Lwo]. T o", "Undeclared order element Lwo", "∀o [o ≤ Low]. T o";
  "a list of sorts", "∀n [0 ≤ n]. int", "expected T applied to its indices", "int";
]

let refused_declaration (label, declared, error, accepted) =
  label >:: (fun () ->
      let source declared = "order Low <= High\ndatatype T : " ^ declared ^ "\n" in
      (match parse (source declared) with
       | _ -> assert_failure "accepted"
       | exception Report_toplevel (msg, Some loc) ->
         assert_bool msg (contains msg error);
         assert_equal ~printer:string_of_int 2 loc.beg_pos.Lexing.pos_lnum
       | exception Report_toplevel (msg, None) -> assert_failure ("no place: " ^ msg));
      ignore (parse (source accepted)))

let refused_program ~line error source =
  match parse source with
  | _ -> assert_failure "accepted"
  | exception Report_toplevel (msg, Some loc) ->
    assert_bool msg (contains msg error);
    assert_equal ~msg ~printer:string_of_int line loc.beg_pos.Lexing.pos_lnum
  | exception Report_toplevel (msg, None) -> assert_failure ("no place: " ^ msg)

let positive = "datatype T : ∀n [1 ≤ n]. T n\n"
let no_num = "No answer in num: numerical abduction failed"

(* [bad] is refused at [span], with one note for each of [invariants] and
   [constraints], and [good] is accepted. *)
let blames ?constraints ?(text = no_num) ~invariants ~span bad good () =
  assert_cli_blames ~guards:[] ?constraints ~invariants ~span ~text bad;
  assert_cli_accepts good

let blame = [
  "a call" >:: (
    let source n = positive ^ "datacons A : ∀n. Integer n ⟶ T n\nlet x = A " ^ n ^ "\n" in
    blames ~invariants:["line 1, characters 19-26"] ~span:"line 3, characters 8-11"
      (source "0") (source "1"));
  "a call with a field and a result, whose instances have one note" >:: (
    let source n = positive ^ "datacons A : ∀n. Integer n * T n ⟶ T (3 - n)\n\
                               external let t : ∀n. Integer n → T n = \"fun _ -> assert false\"\n\
                               let x = A (" ^ n ^ ", t (" ^ n ^ "))\n" in
    blames ~invariants:["line 1, characters 19-26"] ~span:"line 4, characters 8-20"
      (source "3") (source "2"));
  "an equation" >:: (
    let source x = "datatype T : ∀a [a = Int]. T a\ndatacons A : ∀a. a ⟶ T a\n\
                    external i : Int = \"1\"\nlet x = A " ^ x ^ "\n" in
    blames ~text:"Contradiction in type: Type mismatch"
      ~invariants:["line 1, characters 19-26"] ~span:"line 4, characters 8-14"
      (source "True") (source "i"));
  "a constraint of the constructor's own keeps its note" >:: (
    let source n = positive ^ "datacons A : ∀n [n ≤ 5]. Integer n ⟶ T n\nlet x = A " ^ n ^ "\n" in
    blames ~invariants:[] ~constraints:["line 2, characters 19-26"] ~span:"line 3, characters 8-11"
      (source "6") (source "5"));
  "a repeated constraint has the constructor's note alone" >:: (
    let source n = positive ^ "datacons A : ∀n [1 ≤ n]. Integer n ⟶ T n\nlet x = A " ^ n ^ "\n" in
    blames ~invariants:[] ~constraints:["line 2, characters 19-26"] ~span:"line 3, characters 8-11"
      (source "0") (source "1"));
  "a constructor without a value" >:: (
    let source n = positive ^ "datacons A : ∀n. Integer n ⟶ T n\ndatacons B : T " ^ n ^ "\n" in
    blames ~text:"Contradiction in num: Failed numeric inequality (cst=1)"
      ~invariants:["line 1, characters 19-26"] ~span:"line 3, characters 0-16"
      (source "0") (source "1"));
  "a constructor without a value, for a constraint of its own" >:: (
    let source n = positive ^ "datacons A : ∀k, n [k ≤ " ^ n ^ " ∧ n ≤ k]. Integer n ⟶ T n\n" in
    blames ~text:"Contradiction in num: Failed numeric inequality"
      ~invariants:["line 1, characters 19-26"] ~span:"line 2, characters 0-61"
      (source "0") (source "1"));
  "a constructor without a value, for two parts of the invariant" >:: (
    let source k = "datatype T : ∀n, k [0 ≤ n ∧ k ≤ 0]. T (n, k)\ndatacons A : ∀n. T (n, " ^ k ^ ")\n" in
    blames ~text:"Contradiction in num: Failed numeric inequality"
      ~invariants:["line 1, characters 22-41"] ~span:"line 2, characters 0-31"
      (source "n + 1") (source "n + 0"));
  "a constructor without a value, for its type" >:: (
    let source a = "datatype T : ∀a [a = Int]. T a\ndatacons A : T " ^ a ^ "\n" in
    blames ~text:"Contradiction in type: Type mismatch"
      ~invariants:["line 1, characters 19-26"] ~span:"line 2, characters 0-19"
      (source "Bool") (source "Int"));
  "a constructor whose own equation contradicts the invariant" >:: (
    let source a = "datatype T : ∀a [a = Int]. T a\ndatacons A : ∀a [a = " ^ a ^ "]. T a\n" in
    blames ~text:"Contradiction in type: Type mismatch"
      ~invariants:["line 1, characters 19-26"] ~span:"line 2, characters 0-33"
      (source "Bool") (source "Int"));
  "a constructor whose own equations contradict each other" >:: (
    let source a b = "datatype T : ∀a [a = Int]. T a\ndatacons A : ∀a [a = " ^ a ^ " ∧ a = " ^ b ^ "]. T a\n" in
    blames ~text:"Contradiction in type: Type mismatch"
      ~invariants:[] ~span:"line 2, characters 19-27" (source "Bool" "String") (source "Int" "Int"));
  "a constructor whose field and result cannot both have the invariant" >:: (
    let source a = "datatype T : ∀a, b [a = b]. T (a, b)\ndatacons A : ∀a. a ⟶ T (a, T (Int, " ^ a ^ "))\n" in
    blames ~text:"Contradiction in type: Type mismatch"
      ~invariants:["line 1, characters 22-27"] ~span:"line 2, characters 0-45"
      (source "Bool") (source "Int"));
  (* As for a constraint written out, only a use shows that this one has no
     value. *)
  "a constructor without a value, for its order" >:: (
    let source use = "order Low <= High\ndatatype T : ∀o [High ≤ o]. T o\n\
                      datacons A : T Low\ndatacons B : T High\nlet x = " ^ use ^ "\n" in
    blames ~text:"No answer in order: order abduction failed"
      ~invariants:["line 2, characters 19-29"] ~span:"line 5, characters 8-9"
      (source "A") (source "B"));
  "a false invariant" >:: (fun () ->
      let source = "datatype V : ∀[FALSE]. V\ndatacons A : V\n" in
      assert_cli_blames ~guards:[] ~text:"No answer in type: assert false is reachable"
        ~invariants:["line 1, characters 17-22"] ~span:"line 3, characters 8-9"
        (source ^ "let x = A\n");
      assert_cli_accepts source);
  "a function that never matches" >:: (fun () ->
      let source body =
        positive ^ "datacons A : ∀n. Integer n ⟶ T n\n\
                    external let need : ∀n [1 ≤ n]. T n → Bool = \"fun _ -> true\"\n\
                    let f : ∀n. T n → Bool = " ^ body ^ "\n" in
      assert_cli_rejects_without_hint ["-no_ml"] (source "fun x -> need x")
        ~expect:"The written type of f is a contract, and the inferred type needs more:\n  1 ≤ n";
      assert_cli_accepts (source "function A _ as x -> need x"));
]

(* The declarations as inference gives them to the checker, which are solved,
   and the definitions with their written types. *)
let solved source =
  let declarations = List.filter_map (function
      | (TypConstr _ | ValConstr _ | OrderDecl _ | LatticeDecl _) as item -> Some ([], item)
      | _ -> None) (parse source) in
  let declarations = Infer.program_declarations declarations in
  let lattice, others = List.partition (function ILatticeDecl _ -> true | _ -> false)
      (CheckerTest.annotated source) in
  lattice @ declarations @ List.filter (function ILetRecVal _ -> true | _ -> false) others

let refutes_solved ~line ?(named = true) requirement source =
  match Checker.check_program (solved source) with
  | () -> assert_failure "accepted"
  | exception Checker.Rejected { refuted; msg; loc } ->
    assert_bool msg refuted;
    assert_equal ~printer:string_of_int line loc.beg_pos.Lexing.pos_lnum;
    assert_bool msg (contains msg requirement && contains msg "invariant of" = named)

(* Calls that the checker refuses without a word of the invariant, each beside
   one that it accepts. An equation of the invariant is solved into the
   constructor's types, so the checker sees these alone. *)
let solved_equations = [
  "of a field's type", "", "∀a [a = Int]. T a", "∀a. a ⟶ T a", ("T Int", "A True"), ("T Int", "A x");
  "of the result's type", "", "∀a [a = Int]. T a", "∀a. T a", ("T Bool", "A"), ("T Int", "A");
  "of an int", "", "∀n [n = 1]. T n", "∀n. Integer n ⟶ T n", ("T 0", "A 0"), ("T 1", "A 1");
  "of an int, by its two bounds", "", "∀n [1 ≤ n ∧ n ≤ 1]. T n", "∀n. Integer n ⟶ T n",
  ("T 0", "A 0"), ("T 1", "A 1");
  "of a rational", "", "∀x [x = 1]. T x", "∀n. Integer n ⟶ T n", ("T 0", "A 0"), ("T 1", "A 1");
  "of an order", "order Low <= High", "∀o [o = Low]. T o", "∀o. T o", ("T High", "A"), ("T Low", "A");
  "of a lattice", "lattice IO, Exn", "∀e [e = IO]. T e", "∀e. T e", ("T Exn", "A"), ("T IO", "A");
  "of the type of an argument with arms", "", "∀a [a = Int]. T a", "∀a. a ⟶ T a",
  ("T Int", "A (match x with y -> True)"), ("T Int", "A (match x with y -> y)");
  "beside a field of another type", "", "∀a [a = Int]. T a", "∀a. Bool ⟶ T a",
  ("T Int", "A x"), ("T Int", "A True");
  "beside another index", "", "∀a, b [a = Int]. T (a, b)", "∀a. T (a, Bool)",
  ("T (Int, Int)", "A"), ("T (Int, Bool)", "A");
  "beside a bound of the constructor", "", "∀k, n [k = n]. T (k, n)",
  "∀k, n [k ≤ 5]. Integer n ⟶ T (k, n)", ("T (6, 6)", "A 6"), ("T (5, 5)", "A 5");
  "beside another bound of the constructor", "", "∀k, n [k = n]. T (k, n)",
  "∀k, n [n ≤ 5]. Integer k ⟶ T (k, n)", ("T (6, 6)", "A 6"), ("T (5, 5)", "A 5");
]

let solved_equation (label, header, invariant, constructor, bad, good) =
  "an equation " ^ label >:: (fun () ->
      let source (result, body) = String.concat "\n" [
          header; "datatype T : " ^ invariant; "datacons A : " ^ constructor;
          "let rec f : Int → " ^ result ^ " = fun x -> " ^ body; ""] in
      refutes_solved ~line:4 ~named:false "in the definition of f" (source bad);
      Checker.check_program (solved (source good)))

(* The checker alone, on programs whose types are written. *)
let checked = List.map solved_equation solved_equations @
  let refutes source requirement accepted () =
    CheckerTest.refutes_annotated source requirement ();
    CheckerTest.accepts_annotated accepted () in
  let build result n =
    positive ^ "datacons A : ∀n. Integer n ⟶ T " ^ result
    ^ "\nlet rec f : Int → T " ^ n ^ " = fun x -> A " ^ n ^ "\n" in [
    "a call names the datatype and its place" >::
    refutes (build "n" "0")
      "requirement of A, by the invariant of T at line 1, column 19" (build "n" "1");
    "the origin survives the solving of the constructor" >:: (fun () ->
        List.iter (fun (result, n, accepted) ->
            let source n t = positive ^ "datacons A : ∀n. Integer n ⟶ T " ^ result
                             ^ "\nlet rec f : Int → T (" ^ t ^ ") = fun x -> A (" ^ n ^ ")\n" in
            let source (n, t) = source n t in
            refutes_solved ~line:3 "requirement of A, by the invariant of T at line 1, column 19"
              (source n);
            Checker.check_program (solved (source accepted)))
          ["n", ("0", "0"), ("1", "1");
           "(n + 1)", ("0 - 1", "0"), ("0", "1");
           "(2 n)", ("0", "0"), ("1", "2")]);
    "a constraint of the constructor's own does not name the datatype" >:: (fun () ->
        let source n = positive ^ "datacons A : ∀n [n ≤ 5]. Integer n ⟶ T n\n\
                                   let rec f : Int → T " ^ n ^ " = fun x -> A " ^ n ^ "\n" in
        (match CheckerTest.annotated_verdict (source "6") with
         | Some (true, msg) ->
           assert_bool msg (contains msg "requirement of A)" && not (contains msg "invariant of"))
         | _ -> assert_failure "not refuted");
        CheckerTest.accepts_annotated (source "5") ());
    "a match gives the invariant, and a function without one does not" >::
    (let source body = positive ^ "datacons A : ∀n. Integer n ⟶ T n\n\
                                   external need : ∀n [1 ≤ n]. T n → Bool = \"fun _ -> true\"\n\
                                   let rec f : ∀n. T n → Bool = " ^ body ^ "\n" in
     refutes (source "fun x -> need x") "requirement of need" (source "function A _ as x -> need x"));
    (* The checker derives [0 ≤ n] from the constructors by itself (#37). *)
    "a bound that the checker derives too" >::
    (let append declarations = declarations ^
       "let rec append : ∀k, n, a. List (a, k) → List (a, n) → List (a, n + k) =\n\
       \  function LNil -> (fun l -> l)\n\
       \  | LCons (x, xs) -> (fun l -> LCons (x, append xs l))\n" in
     fun () ->
       List.iter (fun declarations -> CheckerTest.accepts_annotated (append declarations) ())
         [list; list_written_out]);
  ]

let id = "let id x = x\n" and val_id = "val id : ∀a. a → a\n"
let list_line = "datatype List : ∀a, n[0 ≤ n]. List (a, n)"

(* Runs [-verify] and [-update] on a program and an interface. *)
let interfaces =
  let with_files program interface f =
    with_export_dir ~prefix:"invargent_983_" (fun dir ->
        let path name = Filename.concat dir name in
        write_text_file (path "p.gadt") program;
        write_text_file (path "p.gadti") interface;
        let run mode = run_invargent_cli [mode; "-no_ml"; path "p.gadt"] in
        f run (fun () -> input_file (path "p.gadti"))) in
  let ends expected (status, out) =
    assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED expected) status in
  let accepted label program interface =
    label >:: (fun () ->
        with_files program interface (fun run written ->
            ends 0 (run "-verify");
            assert_equal ~printer:Fun.id interface (written ());
            let _, out as updated = run "-update" in
            ends 0 updated;
            assert_bool out (not (contains out "does not keep"));
            ends 0 (run "-verify"))) in
  let refused label program interface ours theirs =
    label >:: (fun () ->
        with_files program interface (fun run written ->
            let _, out as verified = run "-verify" in
            ends 2 verified;
            let lines = Printf.sprintf "\n  interface: %s\n  program: %s" ours theirs in
            assert_bool out (contains out "declare type " && contains out lines);
            assert_equal ~printer:Fun.id interface (written ());
            let _, out as updated = run "-update" in
            ends 0 updated;
            assert_bool out (contains out "does not keep" && contains out lines);
            assert_bool (written ()) (contains (written ()) theirs);
            ends 0 (run "-verify"))) in
  let written_by_the_tool =
    list_line ^ "\ndatacons LNil : ∀a. List (a, 0)\n\
                 datacons LCons : ∀n, a[0 ≤ n].a * List (a, n) ⟶ List (a, n + 1)\n" in
  [ accepted "as the program writes it" (list ^ id) (list ^ val_id);
    accepted "as the tool writes it" (list ^ id) (written_by_the_tool ^ val_id);
    accepted "with other names" (list ^ id) ("datatype List : ∀b, k [0 ≤ k]. List (b, k)\n" ^ val_id);
    accepted "without the datatype" (list ^ id)
      ("datacons LCons : ∀n, a. a * List (a, n) ⟶ List (a, n + 1)\n" ^ val_id);
    accepted "sorts for names without a constraint"
      ("datatype List : ∀a, n. List (a, n)\n" ^ id) ("datatype List : type * int\n" ^ val_id);
    accepted "names without a constraint for sorts"
      ("datatype List : type * int\n" ^ id) ("datatype List : ∀a, n. List (a, n)\n" ^ val_id);
    accepted "a constraint that prints in another way"
      ("datatype T : ∀n [0 ≤ n + n ∧ 0 ≤ n + n]. T n\n" ^ id) ("datatype T : ∀n[0 ≤ 2 n]. T n\n" ^ val_id);
    accepted "an equation that prints in another way"
      ("datatype T : ∀a [a = Integer (1 + 0)]. T a\ndatacons A : ∀a. a ⟶ T a\n" ^ id)
      ("datatype T : ∀a[a = (Integer 1)]. T a\ndatacons A : Integer 1 ⟶ T (Integer 1)\n" ^ val_id);
    refused "without the invariant" (list ^ id) ("datatype List : type * int\n" ^ val_id)
      "datatype List : type * int" list_line;
    refused "with an invariant that the program lacks" ("datatype List : type * int\n" ^ id)
      (list_line ^ "\n" ^ val_id) list_line "datatype List : type * int";
    refused "with another invariant" (list ^ id) ("datatype List : ∀a, n[1 ≤ n]. List (a, n)\n" ^ val_id)
      "datatype List : ∀a, n[1 ≤ n]. List (a, n)" list_line;
    refused "with the indices swapped" ("datatype T : ∀n, k [n ≤ k]. T (n, k)\n" ^ id)
      ("datatype T : ∀n, k[n ≤ k]. T (k, n)\n" ^ val_id)
      "datatype T : ∀n, k[n ≤ k]. T (k, n)" "datatype T : ∀n, k[n ≤ k]. T (n, k)";
    refused "with the conditions in another order"
      ("datatype T : ∀n [0 ≤ n ∧ n ≤ 9]. T n\n" ^ id) ("datatype T : ∀n[n ≤ 9 ∧ 0 ≤ n]. T n\n" ^ val_id)
      "datatype T : ∀n[n ≤ 9 ∧ 0 ≤ n]. T n" "datatype T : ∀n[0 ≤ n ∧ n ≤ 9]. T n";
    (* The program makes [T] unary, so the parser first reads one tuple. *)
    refused "with more indices than the program" ("datatype T : type\n" ^ id)
      ("datatype T : ∀a, n[0 ≤ n]. T (a, n)\n" ^ val_id)
      "datatype T : ∀a, n[0 ≤ n]. T (a, n)" "datatype T : type";
    (* The invariant of the program does not fit this field, which is read
       without the program. *)
    "a constructor of a stale interface with fewer indices" >:: (fun () ->
        with_files (list ^ id) ("datacons LCons : ∀a. a * List a ⟶ List a\n" ^ val_id)
          (fun run _ ->
             let _, out as verified = run "-verify" in
             ends 2 verified;
             assert_bool out (contains out "declare datacons LCons differently");
             ends 0 (run "-update");
             ends 0 (run "-verify")));
  ]

let examples = List.map (fun name ->
    name ^ " has the types of the program it rewrites" >:: (fun () ->
        let values name =
          reset_state ();
          List.filter_map (function
              | PrimVal (_, x, sch, _, _) -> Some (x ^ " : " ^ pr_to_str pr_typscheme sch)
              | _ -> None)
            (Parser.signature Lexer.token
               (Lexing.from_string (input_file (example_path name ^ ".gadti.target")))) in
        assert_equal ~printer:(String.concat "\n") (values name) (values (name ^ "_invariant"))))
    ["avl_tree"; "flatten_pairs"]

let numbers = "\nexternal let one : Int = \"1\"\nexternal let two : Int = \"2\"\n"

let tests = "DatatypeInvariant" >::: [
    "#983: as written out" >::: List.map same_as_written_out pairs;
    "#983: refused declarations" >::: List.map refused_declaration refused_declarations;
    "#983: other refusals" >::: [
      "a field with a wrong sort" >:: (fun () ->
          refused_program ~line:2 "Sort mismatch for T: expected int, found type"
            "datatype T : ∀a, n [0 ≤ n]. T (a, n)\ndatacons A : ∀a. T (a, Bool) ⟶ T (a, 1)\n");
      "a field with a wrong number of indices" >:: (fun () ->
          refused_program ~line:2 "Type arity mismatch for T"
            "datatype T : ∀a, n [0 ≤ n]. T (a, n)\ndatacons A : ∀a. T a ⟶ T (a, 1)\n");
      "a constructor before a lattice constant of the invariant" >:: (fun () ->
          refused_program ~line:1
            "Constructor A comes too early for the invariant of datatype T: Lattice constant IO"
            "datacons A : ∀e. T e\nlattice IO\ndatatype T : ∀e [IO ≤ e]. T e\n";
          ignore (parse "lattice IO\ndatacons A : ∀e. T e\ndatatype T : ∀e [IO ≤ e]. T e\n"));
      "an invariant before its lattice constant" >:: (fun () ->
          refused_program ~line:1 "Lattice constant IO used before its lattice declaration"
            "datatype T : ∀e [IO ≤ e]. T e\nlattice IO\n");
      "an invariant before the order" >:: (fun () ->
          refused_program ~line:2 "Order declaration must precede items that use the order sort"
            "datatype T : ∀o [o ≤ Low]. T o\norder Low <= High\n");
    ];
    "#983: a failed parse leaves no invariant behind" >:: (fun () ->
        refused_program ~line:2 "must end in" (positive ^ "datatype U : ∀n. T n\n");
        assert_equal ~printer:Fun.id "datatype T : int\ndatacons A : ∀n.Integer n ⟶ T n"
          (String.concat "\n" (List.filter ((<>) "") (String.split_on_char '\n'
             (printed (parse "datatype T : int\ndatacons A : ∀n. Integer n ⟶ T n\n"))))));
    "#983: blame" >::: blame;
    "#983: the checker" >::: checked;
    "#983: interfaces" >::: interfaces;
    "#983: examples" >::: examples;
    "#983: exported values" >::: List.map (fun (label, source, run_suffix) ->
        label >:: (fun () ->
            let _, annot = infer_source (source ()) in
            ignore (compile_exported_ml annot ~run_suffix))) [
      "append", (fun () -> list ^
        "let rec append = function LNil -> (fun l -> l)\n\
        \  | LCons (x, xs) -> (fun l -> LCons (x, append xs l))\n\
         let two = append (LCons (True, LNil)) (LCons (False, LNil))\n"),
      "let () = match two with LCons (true, LCons (false, LNil)) -> () | _ -> exit 1";
      "flatten_pairs_invariant", (fun () -> input_file (example_path "flatten_pairs_invariant" ^ ".gadt") ^
        numbers ^ "let four = flatten_pairs (LCons ((one, two), LCons ((two, one), LNil)))\n"),
      "let () = match four with LCons (1, LCons (2, LCons (2, LCons (1, LNil)))) -> () | _ -> exit 1";
      "avl_tree_invariant", (fun () -> input_file (example_path "avl_tree_invariant" ^ ".gadt") ^
        numbers ^
        "let found = let a = add one Empty in let b = add two a in mem one b, mem two b\n\
         let kept = let a = add one Empty in let b = add two a in\n\
        \  let c = remove one b in mem one c, mem two c\n"),
      "let () = if found <> (true, true) || kept <> (false, true) then exit 1"];
  ]
