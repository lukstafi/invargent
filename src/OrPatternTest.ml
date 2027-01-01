(** Or-patterns (#985): a program that has them against the same program with
    its clauses written out.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2026
*)

open OUnit
open Defs
open Terms
open InvarGenTTest

let prelude = {|datatype T : num
datacons K : T 1
datacons L : T 2
datacons M : T 3
datacons S : ∀n [1 ≤ n]. T n ⟶ T (n + 1)
external let pos : ∀n [2 ≤ n]. T n → String = "fun _ -> \"pos\""
external let name : ∀n. T n → String = "fun _ -> \"n\""
external let same : ∀n. T n → T n → T n = "fun x _ -> x"
|}

let indexed_types = {|datatype G : type
datacons GI : Int ⟶ G Int
datacons GS : Int ⟶ G String
datacons GA : ∀a. a ⟶ G a
datatype Pair : type * type
datacons Pair : ∀a, b. a * b ⟶ Pair (a, b)
datatype List : type * num
datacons LNil : ∀a. List (a, 0)
datacons LCons : ∀n, a [0 ≤ n]. a * List (a, n) ⟶ List (a, n + 1)
|}

(* Each program with or-patterns, and the same with its clauses written out. *)
let pairs = [
  (* The requirement of [g] moves into the branch that calls it (#1423). *)
  "a local function called in a branch of each alternative",
  {|external let need : ∀n [5 ≤ n]. Integer n → String = "fun _ -> \"n\""
let f t n = let g = fun k -> need k in match t with
  K | L -> (if 7 <= n then g n else "a") | _ -> "a"|},
  {|external let need : ∀n [5 ≤ n]. Integer n → String = "fun _ -> \"n\""
let f t n = let g = fun k -> need k in match t with
  K -> (if 7 <= n then g n else "a") | L -> (if 7 <= n then g n else "a") | _ -> "a"|};
  "function",
  {|let f = function K | L -> "a" | M | S _ -> "b"|},
  {|let f = function K -> "a" | L -> "a" | M -> "b" | S _ -> "b"|};
  "match",
  {|let f x = match x with K | L -> "a" | _ -> "b"|},
  {|let f x = match x with K -> "a" | L -> "a" | _ -> "b"|};
  "efunction",
  {|let f = efunction K | L -> M | M | S _ -> K|},
  {|let f = efunction K -> M | L -> M | M -> K | S _ -> K|};
  "ematch",
  {|let f x = ematch x with K | L -> M | M | S _ -> K|},
  {|let f x = ematch x with K -> M | L -> M | M -> K | S _ -> K|};
  "the binder's index differs",
  {|let f = efunction (L as x) | S x -> x | K | M -> K|},
  {|let f = efunction (L as x) -> x | S x -> x | K -> K | M -> K|};
  "nested in a constructor",
  {|let f = function S (K | L | S (K | M)) -> "a" | _ -> "b"|},
  {|let f = function S K -> "a" | S L -> "a" | S (S K) -> "a" | S (S M) -> "a" | _ -> "b"|};
  "nested in a tuple, the first component slowest",
  {|let f = function (K | L), (M | L) -> "a" | (_, _) -> "b"|},
  {|let f = function K, M -> "a" | K, L -> "a" | L, M -> "a" | L, L -> "a" | (_, _) -> "b"|};
  "the arguments of a constructor",
  {|let f = function Pair ((K, x) | (x, L)) -> "a" | Pair (_, _) -> "b"|},
  {|let f = function Pair (K, x) -> "a" | Pair (x, L) -> "a" | Pair (_, _) -> "b"|};
  "an alternative that takes every value",
  {|let f = function K | _ -> "a"|},
  {|let f = function K -> "a" | _ -> "a"|};
  "binding under as",
  {|let f = function (K | L) as x -> same x x | x -> x|},
  {|let f = function K as x -> same x x | L as x -> same x x | x -> x|};
  "as binds what is before it",
  {|let f = function K | L as x -> same x x | x -> x|},
  {|let f = function K as x -> same x x | L as x -> same x x | x -> x|};
  "a guard",
  {|let f : ∀i, j. Pair (Integer i, Integer j) → Integer i → Bool =
  fun p k -> match p with Pair (x, y) | Pair (y, x) when x <= k -> True | _ -> False|},
  {|let f : ∀i, j. Pair (Integer i, Integer j) → Integer i → Bool =
  fun p k -> match p with Pair (x, y) when x <= k -> True | Pair (y, x) when x <= k -> True
    | _ -> False|};
  "a Boolean guard",
  {|let f = fun p -> match p with Pair (x, y) | Pair (y, x) when x && y -> y | _ -> False|},
  {|let f = fun p -> match p with Pair (x, y) when x && y -> y | Pair (y, x) when x && y -> y
    | _ -> False|};
  "a test",
  {|let rec f = function K | L -> True | _ -> False
test (match f M with True | _ -> True)|},
  {|let rec f = function K -> True | L -> True | _ -> False
test (match f M with True -> True | _ -> True)|};
  "a local definition with a written type",
  {|let f x = match x with L | M -> let rec g : ∀n [2 ≤ n]. T n → String = fun y -> pos y in g x
  | _ -> "b"|},
  {|let f x = match x with L -> let rec g : ∀n [2 ≤ n]. T n → String = fun y -> pos y in g x
  | M -> let rec g : ∀n [2 ≤ n]. T n → String = fun y -> pos y in g x
  | _ -> "b"|};
  "a package opened in the body",
  {|let p = efunction K -> L | _ -> M
let f x = match x with K | M -> (let y = p x in pos y) | _ -> "b"|},
  {|let p = efunction K -> L | _ -> M
let f x = match x with K -> (let y = p x in pos y) | M -> (let y = p x in pos y) | _ -> "b"|};
  "a package made in the body",
  {|let f x z = match x with K | M -> (let y = ematch z with K -> L | _ -> M in pos y)
  | _ -> "b"|},
  {|let f x z = match x with K -> (let y = ematch z with K -> L | _ -> M in pos y)
  | M -> (let y = ematch z with K -> L | _ -> M in pos y) | _ -> "b"|};
  "a written package type in the body",
  {|let f = function K | L -> let rec g : Bool → ∃k. Integer k = efunction _ -> 1 in
    (let y = g True in "a") | _ -> "b"|},
  {|let f = function K -> let rec g : Bool → ∃k. Integer k = efunction _ -> 1 in
    (let y = g True in "a")
  | L -> let rec g : Bool → ∃k. Integer k = efunction _ -> 1 in
    (let y = g True in "a") | _ -> "b"|};
  "clauses inside the body",
  {|let f x y b = match x with
  | K | L -> if b then (match y with K | M -> "a" | _ -> "b") else "c"
  | _ -> "d"|},
  {|let f x y b = match x with
  | K -> if b then (match y with K -> "a" | M -> "a" | _ -> "b") else "c"
  | L -> if b then (match y with K -> "a" | M -> "a" | _ -> "b") else "c"
  | _ -> "d"|};
  "type indices",
  {|let f : ∀a. G a → Int → Int = fun t d -> match t with GI x | GS x -> x | GA _ -> d|},
  {|let f : ∀a. G a → Int → Int = fun t d -> match t with GI x -> x | GS x -> x | GA _ -> d|};
  "recursion on an existential index",
  {|let rec f = efunction LNil | LCons (_, LNil) -> LNil
  | LCons (x, (LCons (_, _) as r)) -> let s = f r in LCons (x, s)|},
  {|let rec f = efunction LNil -> LNil | LCons (_, LNil) -> LNil
  | LCons (x, (LCons (_, _) as r)) -> let s = f r in LCons (x, s)|};
]

let order_pair =
  {|order Low ≤ Mid ≤ High
datatype V : order
datacons Lo : V Low
datacons Mi : V Mid
datacons Hi : V High
|},
  {|let f = efunction Lo | Hi -> Mi | Mi -> Hi|},
  {|let f = efunction Lo -> Mi | Hi -> Mi | Mi -> Hi|}

(* The interface, the text with every clause written out and the checker's
   obligations. The numbers of the package types count from the first copy, so
   the programs of a pair can number them differently. *)
let results source =
  let _, annot = infer_source source in
  Checker.check_program annot;
  let interface = pr_to_str pr_signature annot in
  let text = pr_to_str
      (OCaml.pr_ml_without_or_patterns ~bind_types:true ~name_hidden:false ~funtys:true ~lettys:true) annot in
  Checker.fresh_id := 0;
  let clauses, _, _ = Horn.clauses annot in
  interface, text, String.concat "\n" (List.map (fun c -> c.Horn.text) clauses)

let assert_same_results prelude with_or written_out =
  let interface, text, obligations = results (prelude ^ with_or) in
  let interface', text', obligations' = results (prelude ^ written_out) in
  assert_equal ~msg:"interface" ~printer:Fun.id interface' interface;
  assert_equal ~msg:"export" ~printer:Fun.id text' text;
  assert_equal ~msg:"obligations" ~printer:Fun.id obligations' obligations

(* Each clause has its own package type, so two clauses cannot return one. *)
let refused_alike (label, with_or, written_out) = label >:: fun () ->
    let refusal source = match infer_source source with
      | _ -> assert_failure ("inference accepted the program:\n" ^ source)
      | exception (Contradiction _ | NoAnswer _ as exn) ->
        (* Without the places: the first line and the note. *)
        match String.split_on_char '\n' (pr_to_str pr_exception exn) with
        | _ :: lines -> String.concat "\n" (List.filter (fun line ->
            not (contains line "or-pattern")) lines)
        | [] -> "" in
    assert_equal ~printer:Fun.id (refusal written_out) (refusal with_or)

let escaping_packages = [
  "a written package type",
  {|let f = function True | False ->
  let rec g : Bool → ∃k. Integer k = efunction _ -> 1 in g|},
  {|let f = function True ->
  let rec g : Bool → ∃k. Integer k = efunction _ -> 1 in g
| False -> let rec g : Bool → ∃k. Integer k = efunction _ -> 1 in g|};
  "a package type inside another",
  {|let f = function True | False ->
  let rec g : Bool → ∃k. (Integer k, ∃i. Integer i) = efunction _ -> 1, 2 in g|},
  {|let f = function True ->
  let rec g : Bool → ∃k. (Integer k, ∃i. Integer i) = efunction _ -> 1, 2 in g
| False -> let rec g : Bool → ∃k. (Integer k, ∃i. Integer i) = efunction _ -> 1, 2 in g|};
]

let parsed source = pr_to_str pr_program (InvarGenT.parse (Lexing.from_string source))

(* Random patterns of the type T. Each is written with its or-patterns and as
   the list of its alternatives, which the generator expands on its own. *)
let random_clauses rnd =
  let rec pattern depth =
    match Random.State.int rnd (if depth = 0 then 4 else 7) with
    | 0 -> "K", ["K"] | 1 -> "L", ["L"] | 2 -> "M", ["M"] | 3 -> "_", ["_"]
    | 4 ->
      let p, ps = pattern (depth - 1) in
      "S (" ^ p ^ ")", List.map (fun p -> "S (" ^ p ^ ")") ps
    | _ ->
      let p, ps = pattern (depth - 1) and q, qs = pattern (depth - 1) in
      "(" ^ p ^ " | " ^ q ^ ")", ps @ qs in
  (* A pattern that binds [x]. The solver needs seconds for a clause whose [x] is
     a whole component of the pair, so [clause] puts it below a constructor. *)
  let rec binding depth =
    match Random.State.int rnd (if depth = 0 then 2 else 5) with
    | 0 -> "x", ["x"]
    | 1 ->
      let p, ps = pattern depth in
      "(" ^ p ^ " as x)", List.map (fun p -> "(" ^ p ^ " as x)") ps
    | 2 ->
      let p, ps = binding (depth - 1) in
      "S (" ^ p ^ ")", List.map (fun p -> "S (" ^ p ^ ")") ps
    | _ ->
      let p, ps = binding (depth - 1) and q, qs = binding (depth - 1) in
      "(" ^ p ^ " | " ^ q ^ ")", ps @ qs in
  let clause i =
    let binds = Random.State.bool rnd in
    let p, ps =
      if binds then
        let p, ps = binding 2 in
        "S (" ^ p ^ ")", List.map (fun p -> "S (" ^ p ^ ")") ps
      else pattern 2 in
    let q, qs = pattern 1 in
    let body = if binds then " -> name x" else Printf.sprintf " -> \"%d\"" i in
    p ^ ", " ^ q ^ body,
    List.concat_map (fun p -> List.map (fun q -> p ^ ", " ^ q ^ body) qs) ps in
  let clauses = List.init (1 + Random.State.int rnd 3) clause in
  let program cls = "let f = function " ^ String.concat "\n  | " (cls @ ["_, _ -> \"z\""]) in
  program (List.map fst clauses), program (List.concat_map snd clauses)

let refused_by_parser (label, source, line, first, last, expected) =
  label >:: fun () ->
    match InvarGenT.parse (Lexing.from_string source) with
    | _ -> assert_failure "the parser accepted the program"
    | exception Report_toplevel (msg, Some loc) ->
      assert_equal ~printer:Fun.id expected msg;
      let col (p : Lexing.position) = p.pos_cnum - p.pos_bol in
      assert_equal ~printer:(fun (l, a, b) -> Printf.sprintf "%d:%d-%d" l a b)
        (line, first, last) (loc.beg_pos.pos_lnum, col loc.beg_pos, col loc.end_pos)

let different_variables = "The alternatives of an or-pattern must bind the same variables. \
                           This one "
let not_allowed = "Syntax error: an or-pattern is allowed only in the clauses of match, \
                   ematch, function and efunction"
let cannot what = "Syntax error: a clause with an or-pattern cannot " ^ what
let no_empty_pattern = cannot "contain the pattern !"
let name_after_as = cannot "have a pattern other than a name after as"
let twice x = "This pattern binds " ^ x ^ " twice. A pattern can bind a variable only once"
let too_many = "This or-pattern makes its clause stand for more than 256 clauses. \
                Write some of its alternatives as clauses of their own, or use _"

let refusals = [
  "a variable is missing", "let f = function L | S x -> K", 1, 21, 24,
  different_variables ^ "also binds x";
  "a variable is missing on the right", "let f = function S x | L -> K", 1, 23, 24,
  different_variables ^ "does not bind x";
  "a component makes up for no variable",
  "let f = function P ((A x | B), x) -> x", 1, 27, 28, different_variables ^ "does not bind x";
  "a let", "let f = fun x -> let (K | L) = x in K", 1, 21, 28, not_allowed;
  "a toplevel let", "let (K | L) = K", 1, 4, 11, not_allowed;
  "a fun", "let f = fun (K | L) -> K", 1, 12, 19, not_allowed;
  "a nested pattern of a fun", "let f = fun (S (K | L)) -> K", 1, 12, 23, not_allowed;
  "the pattern !", "let f = function True | ! -> K", 1, 24, 25, no_empty_pattern;
  "the pattern ! inside an alternative", "let f = function (S !) | K -> K", 1, 20, 21,
  no_empty_pattern;
  "the pattern ! beside an or-pattern", "let f = function (K | L), ! -> K", 1, 26, 27,
  no_empty_pattern;
  "an or-pattern after as", "let f = function _ as (K | L) -> K", 1, 22, 29, name_after_as;
  "a choice between names after as", "let f = function K as (x | x) -> x", 1, 22, 29,
  name_after_as;
  "a constructor after as beside an or-pattern", "let f = function (K | L), (x as K) -> x",
  1, 32, 33, name_after_as;
  "x twice beside an or-pattern", "let f = function (K | L), (x, x) -> x", 1, 30, 31, twice "x";
  "x twice by as beside an or-pattern", "let f = function (K | L), (x as x) -> x", 1, 32, 33,
  twice "x";
  "x twice in the first alternative", "let f = function (x, x) | (K, x) -> x", 1, 21, 22, twice "x";
  "x twice in the last alternative", "let f = function (K, x) | (x, x) -> x", 1, 30, 31, twice "x";
  "x in an or-pattern and after it", "let f = function (A x | B x), x -> x", 1, 30, 31, twice "x";
  "x before an or-pattern and in it", "let f = function x, (A x | B x) -> x", 1, 23, 24, twice "x";
  "x twice in a let, as an integer and a Bool", "let f = let (x, x) = (1, True) in x",
  1, 16, 17, twice "x";
  "x twice in a let, as a Bool and an integer", "let f = let (x, x) = (True, 1) in x",
  1, 16, 17, twice "x";
  "x twice in a let, as two integers", "let f = let (x, x) = (1, 2) in x", 1, 16, 17, twice "x";
  "x twice in a toplevel let", "let (x, x) = (1, 2)", 1, 8, 9, twice "x";
  "x twice in the arguments of a constructor", "let f = function C (x, _, x) -> x", 1, 26, 27,
  twice "x";
  "x twice at different depths", "let f = fun (x, C (y, D x)) -> y", 1, 24, 25, twice "x";
  "x twice by as in a fun", "let f = fun (x as x) -> x", 1, 18, 19, twice "x";
  "x under as and after it", "let f = fun (C (y, x) as x) -> x", 1, 25, 26, twice "x";
  "x twice in the second parameter", "let f = fun x (x, x) -> x", 1, 18, 19, twice "x";
  "x twice in a parameter of a definition", "let f (x, x) = x", 1, 10, 11, twice "x";
  "x twice in a parameter of a recursive definition", "let rec f (x, x) = x", 1, 14, 15, twice "x";
  "x twice in a clause that asserts false", "let f = match K with L, x, x -> assert false",
  1, 27, 28, twice "x";
  "x before a pair that has it twice", "let f = function x, (x, x) -> x", 1, 21, 22, twice "x";
  "x before a tuple that has it and y twice", "let f = function x, (x, y, y) -> x", 1, 21, 22,
  twice "x";
  "x before a constructor that has it twice", "let f = fun (x, C (x, x)) -> x", 1, 19, 20, twice "x";
  "x before a pair that has it twice by as", "let f = function x, (x as x) -> x", 1, 21, 22,
  twice "x";
  "x before an alternative that has it twice", "let f = function x, ((x, x) | x) -> x", 1, 22, 23,
  twice "x";
  "x twice in an alternative and after it", "let f = function ((K, x) | (x, x)), x -> x", 1, 31, 32,
  twice "x";
  "two variables twice", "let f = function x, y, y, x -> x", 1, 23, 24, twice "y";
  "a field split", "let f = function S x | T x -> ?[x]", 1, 30, 34,
  "cannot split field x: the pattern of this arm is an or-pattern. Write its \
   alternatives as arms of their own";
]

(* 2 to the power [n] alternatives. *)
let choices n = String.concat ", " (List.init n (fun _ -> "(K | L)"))

let clause_total source =
  let rec total e =
    let count = ref (match e with
        | Lam (_, cls, _) | ExLam (_, cls, _) -> List.length cls
        | _ -> 0) in
    ignore (map_subexprs (fun e -> count := !count + total e; e) e);
    !count in
  match InvarGenT.parse (Lexing.from_string source) with
  | [LetVal (_, _, e, _, _)] -> total e
  | _ -> assert_failure "expected one definition"

let or_list n = String.concat " | " (List.init n (fun i -> Printf.sprintf "C%d" i))

let bounds =
  let fits (label, source, clauses) = label >:: fun () ->
      assert_equal ~printer:string_of_int clauses (clause_total source) in
  let exceeds (label, source) = label >:: fun () ->
      match InvarGenT.parse (Lexing.from_string source) with
      | _ -> assert_failure "the parser accepted the program"
      | exception Report_toplevel (msg, Some _) ->
        assert_equal ~printer:Fun.id too_many msg in
  let func p body = "let f = function " ^ p ^ " -> " ^ body in
  let nested n = "(function " ^ or_list n ^ " -> K)" in
  List.map fits [
    "256 alternatives", func (or_list 256) "K", 256;
    "a product of 256", func (choices 8) "K", 256;
    "256 clauses with those of the body", func (or_list 2) (nested 127), 256;
    "256 clauses with those of the guard",
    func (or_list 2 ^ " when " ^ nested 127 ^ " <= 1") "K", 256;
    "clauses that are written out do not count",
    "let f = function " ^ String.concat " | "
      (List.init 300 (fun i -> Printf.sprintf "C%d -> K" i)), 300;
    "each clause has its own bound",
    func (or_list 256) ("K | " ^ or_list 256 ^ " -> L"), 512;
  ] @ List.map exceeds [
    "257 alternatives", func (or_list 257) "K";
    "a product of 512", func (choices 9) "K";
    "a product that would overflow", func (choices 70) "K";
    "258 clauses with those of the body", func (or_list 2) (nested 128);
    "258 clauses with those of the guard",
    func (or_list 2 ^ " when " ^ nested 128 ^ " <= 1") "K";
  ]

(* These are refused only where the export prints them. *)
let ordinary_clauses () =
  ignore (parsed "let f = function K, ! -> K | _ as K, _ -> K | (K | L), _ -> K")

let no_export what = "An OCaml pattern cannot " ^ what ^
                    ", so this program has no export. To infer its types alone, use -no_ml"

(* A definition, the columns of the pattern that OCaml cannot write, and why
   (#1476). *)
let unwritable = [
  "the pattern !", {|let f = function ! -> "a" | _ -> "b"|}, 17, 18, "contain the pattern !";
  "a constructor after as", {|let f = function _ as True -> "a" | _ -> "b"|}, 22, 26,
  "have a pattern other than a name after as";
  "a wildcard after as", "let f = fun (x as _) -> x", 18, 19,
  "have a pattern other than a name after as";
  "a let", "let f = let ! = 1 in 2", 12, 13, "contain the pattern !";
  "a toplevel let", "let ! = 1", 4, 5, "contain the pattern !";
  "a test", "let rec f = fun x -> x test (function S ! -> False | _ -> True) (S K)", 40, 41,
  "contain the pattern !";
]

let has_no_export (label, source, first, last, what) = label >:: fun () ->
    let source = prelude ^ source in
    let status, out, _, produced = run_hole_cli source in
    assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 2) status;
    List.iter (fun part -> assert_bool (part ^ "\nis not in\n" ^ out) (contains out part))
      [Printf.sprintf "line %d, characters %d-%d:"
         (List.length (String.split_on_char '\n' prelude)) first last; no_export what];
    assert_equal ~printer:(String.concat ", ") [] produced;
    let status, out, _, produced = run_hole_cli ~args:["-no_ml"] source in
    assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 0) status;
    assert_equal ~printer:(String.concat ", ") [".gadti"] produced

(* The export drops a clause that asserts false, and one that OCaml's types
   exclude, so nothing of these patterns reaches it. The last component says if
   [-keep_assert_false] keeps the clause. *)
let dropped = [
  "! in a clause that asserts false", [],
  {|let f = function K, _ -> "a" | L, ! -> assert false|}, true;
  "a constructor after as in a clause that asserts false", [],
  {|let f : T 1 → String = function K -> "a" | _ as L -> assert false|}, true;
  "! alone in a clause that asserts false", ["-allow_dead_code"],
  {|let f : (T 1, T 1) → String = fun y ->
  match y with K, _ -> "a" | L, _ -> (match y with ! -> assert false | _ -> "u")|}, true;
  "! in a clause with another type", ["-allow_dead_code"],
  {|let f : (G Int, Int) → Int = function GI x, _ -> x | GS _, ! -> 0|}, false;
]

let keeps_its_export (label, args, source, kept) = label >:: fun () ->
    let source = prelude ^ indexed_types ^ source in
    let run args =
      let status, out, _, produced = run_hole_cli ~args source in
      status, out, produced in
    let exports (status, out, produced) =
      assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 0) status;
      assert_equal ~printer:(String.concat ", ") [".gadti"; ".ml"; ".cmi"; ".cmo"] produced in
    exports (run args);
    let status, out, produced = run ("-keep_assert_false" :: args) in
    if kept then begin
      assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 2) status;
      assert_bool out (contains out "An OCaml pattern cannot ");
      assert_equal ~printer:(String.concat ", ") [] produced
    end else exports (status, out, produced)

(* Without the types of functions, only a later text of the export knows the type
   that the clauses of a function in a tuple take. Each text drops the clauses
   that it knows to be impossible. *)
let later_texts =
  let run ?(args = []) source =
    run_hole_cli ~args:(["-allow_dead_code"; "-not_annotating_fun"] @ args)
      (prelude ^ indexed_types ^ source) in
  let writable_later = {|let pair : (((G Int, Int) → Int), ()) =
  ((function GI x, _ -> x | GS y, ! -> y), ())|} in
  let exports args produced = fun () ->
    let status, out, _, files = run ~args writable_later in
    assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 0) status;
    assert_bool out (not (contains out "An OCaml pattern cannot "));
    assert_equal ~printer:(String.concat ", ") produced files in
  [
    "only the first text has the pattern" >::
    exports [] [".gadti"; ".ml"; ".cmi"; ".cmo"];
    "only the first text has the pattern, and nothing is compiled" >::
    exports ["-no_verif"] [".gadti"; ".ml"];
    (* The first text fails for its type and is moved aside. *)
    "only a later text has the pattern" >:: (fun () ->
        let status, out, _, files = run {|let pair : (((G Int, T 1) → String), ()) =
  ((function GS _, _ -> "s" | GI _, (_ as L) -> assert false), ())|} in
        assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 2) status;
        assert_bool out (contains out "characters 42-43:");
        assert_bool out (contains out
                           (no_export "have a pattern other than a name after as"));
        assert_equal ~printer:(String.concat ", ") [".gadti"; ".ml.failed"] files);
    (* The guard can run, so the export keeps the clause. *)
    "a guarded clause that asserts false" >:: (fun () ->
        let status, out, _, files =
          run {|let f = function K, _ -> "a" | L, ! when 1 <= 0 -> assert false | _ -> "b"|} in
        assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 2) status;
        assert_bool out (contains out (no_export "contain the pattern !"));
        assert_equal ~printer:(String.concat ", ") [] files);
    "-ml_texts writes every text and changes nothing else" >:: (fun () ->
        with_export_dir (fun dir ->
            let path name = Filename.concat dir name in
            write_text_file (path "p.gadt") (prelude ^ indexed_types ^ writable_later);
            let run args =
              let _, out, err as result =
                run_cli ~streams:Split
                  (["-allow_dead_code"; "-not_annotating_fun"; "-no_verif"; "-overwrite_ml"]
                   @ args @ [path "p.gadt"]) in
              let files = List.map (fun name -> name, input_file (path name)) (listing dir) in
              List.iter (fun (name, _) ->
                  if name <> "p.gadt" then Sys.remove (path name)) files;
              assert_equal ~msg:(out ^ err) ~printer:Fun.id "" err;
              result, files in
            let plain, files = run [] in
            let with_texts, more = run ["-ml_texts"; path "texts"] in
            assert_equal plain with_texts;
            assert_equal files (List.remove_assoc "texts" more);
            let refused = "\"refused\": \"An OCaml pattern cannot contain the pattern !"
            (* The file has one more line feed than the text. *)
            and text =
              let ml = List.assoc "p.ml" files in
              "\"text\": " ^ Holes.json_string (String.sub ml 0 (String.length ml - 1)) in
            (* No text here has a brace of its own. *)
            let entries = List.tl (String.split_on_char '{' (List.assoc "texts" more)) in
            List.iter2 (fun entry (name, rest) ->
                let start = "\"name\": " ^ Holes.json_string name ^ ", " ^ rest in
                assert_bool (start ^ "\n" ^ entry) (String.starts_with ~prefix:start entry))
              entries
              ["plain", refused; "annotated", refused; "binding", text; "naming", text;
               "plain-split", refused; "annotated-split", refused;
               "binding-split", text; "naming-split", text];
            write_text_file (path "p.ml") "(* kept *)";
            List.iter (fun name ->
                let status, out, _ = run_cli ~streams:Split ["-ml_texts"; path name; path "p.gadt"] in
                assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 2) status;
                assert_bool out (contains out "-ml_texts cannot name the source, its interface or its export");
                assert_equal ~printer:pr_listing ["p.gadt"; "p.ml"] (listing dir);
                assert_equal ~printer:Fun.id "(* kept *)" (input_file (path "p.ml")))
              ["p.gadt"; "p.gadti"; "p.ml"];
            Sys.remove (path "p.ml");
            (* Names that are known for the same file only once it exists. *)
            let refused_absent name message links =
              List.iter (fun (target, link) -> Unix.symlink target (path link)) links;
              let status, out, _ =
                run_cli ~streams:Split
                  ["-allow_dead_code"; "-not_annotating_fun"; "-no_verif";
                   "-ml_texts"; path name; path "p.gadt"] in
              assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 2) status;
              assert_bool out (contains out message);
              assert_equal ~printer:pr_listing
                (List.sort compare ("p.gadt" :: List.map snd links)) (listing dir);
              List.iter (fun (_, link) -> Sys.remove (path link)) links in
            let one_file = "-ml_texts cannot name the source, its interface or its export" in
            refused_absent "./p.ml" one_file [];
            refused_absent "./p.gadti" one_file [];
            refused_absent "texts" "refusing non-atomic export through symbolic link"
              [path "p.ml", "texts"];
            refused_absent "texts" one_file [path "texts", "p.ml"];
            let _, only = run ["-no_ml"; "-no_sig"; "-ml_texts"; path "texts"] in
            assert_equal ~printer:pr_listing ["p.gadt"; "texts"] (List.map fst only);
            assert_equal ~printer:Fun.id (List.assoc "texts" more) (List.assoc "texts" only)));
  ]

let associates (label, with_or, written_out) = label >:: fun () ->
    assert_equal ~printer:Fun.id (parsed ("let f = function " ^ written_out))
      (parsed ("let f = function " ^ with_or))

let precedence = [
  "| groups to the left", "A | B | C -> K", "A -> K | B -> K | C -> K";
  "as is looser than |", "A | B as x -> x", "A as x -> x | B as x -> x";
  "as before |", "A as x | (B as x) -> x", "A as x -> x | B as x -> x";
  "| is looser than a comma", "A, B | C, D -> K", "A, B -> K | C, D -> K";
  "a first bar", "| A | B -> K", "A -> K | B -> K";
]

let checker_refuses (label, source, place) = label >:: fun () ->
    match CheckerTest.annotated_verdict (prelude ^ source) with
    | None -> assert_failure "the checker accepted the program"
    | Some (refuted, msg) ->
      assert_bool ("not refuted: " ^ msg) refuted;
      assert_bool msg (contains msg place)

(* The line of the first definition after [prelude]. *)
let line = List.length (String.split_on_char '\n' prelude)

let false_alternatives =
  let at first = Printf.sprintf "the arm at line %d, column 2 of the definition of f, for \
                                 the alternative at line %d, column %d"
      (line + 1) (line + 1) first in
  let local pattern = "let rec f : ∀n. T n → String = function\n  " ^ pattern in
  [
    "the first", local "K | L | M as x -> pos x | _ -> \"b\"", at 2;
    "the last", local "((L as x) | (M as x) | (K as x)) -> pos x | _ -> \"b\"", at 25;
    "one that takes every value", local "(S _ as x) | x -> pos x", at 15;
    "nested",
    "let rec f : ∀n. (T n, T n) → String = function\n\
    \  (_, ((L as x) | (K as x))) -> pos x | _ -> \"b\"", at 18;
    "a reachable assertion",
    "let rec f : T 2 → String = function\n  K | L -> assert false | _ -> \"ok\"", at 6;
    "a reachable assertion inside a constructor",
    "let rec f : T 2 → String = function\n  S L | S K -> assert false | _ -> \"ok\"", at 8;
  ]

let export (label, source, expected, run) = label >:: fun () ->
    let _, annot = infer_source source in
    Checker.check_program annot;
    let rendered = compile_exported_ml ~run_suffix:run annot in
    if not (contains rendered expected) then
      assert_equal ~printer:Fun.id expected rendered;
    (* The same with annotations, and with every clause written out. *)
    ignore (compile_exported_ml ~funtys:true ~lettys:true ~run_suffix:run annot);
    ignore (compile_exported_ml ~drop_assert_false:false ~run_suffix:run annot);
    let written_out = pr_to_str
        (OCaml.pr_ml_without_or_patterns ~bind_types:false ~name_hidden:false ~funtys:false ~lettys:false)
        annot in
    assert_bool written_out (not (contains written_out "K | L"))

let exports = [
  (* Each parameter is a pattern of its own, and the last one hides the others. *)
  "parameters with one name", prelude ^ "let f = fun x x -> x\nlet g (x, y) (y, x) = x",
  "fun x x -> x", {|let () = assert (f 1 "a" = "a" && g (1, 2) (3, 4) = 4)|};
  "an ordinary datatype", prelude ^ {|let f = function K | L -> "a" | M | S _ -> "b"|},
  {|(function K | L -> "a" | M | S _ -> "b")|},
  {|let () = assert (f K = "a" && f L = "a" && f M = "b" && f (S K) = "b")|};
  "nested", prelude ^ {|let f = function (K | L), S (K | L) -> "a" | (_, _) -> "b"|},
  {|(function ((K | L), S (K | L)) -> "a" | (_, _) -> "b")|},
  {|let () = assert (f (L, S K) = "a" && f (K, S L) = "a" && f (M, S L) = "b")|};
  "under as", prelude ^ {|let f x = match x with (K | L) as y -> same y x | y -> y|},
  {|(K | L) as y -> same y x|},
  {|let () = assert (f L = L && f M = M)|};
  "one constructor's arguments",
  prelude ^ indexed_types ^
  {|let f = function Pair ((K, x) | (x, L)) -> "a" | Pair (_, _) -> "b"|},
  {|(function Pair (K, x) | Pair (x, L) -> "a" | Pair (_, _) -> "b")|},
  {|let () = assert (f (Pair (M, L)) = "a" && f (Pair (M, K)) = "b")|};
  "type equations that the action does not use",
  indexed_types ^ {|let f : ∀a. G a → Int → Int =
  fun t d -> match t with GI x | GS x -> x | GA _ -> d|},
  {|GI x | GS x -> x|},
  {|let () = assert (f (GI 1) 2 = 1 && f (GS 1) 2 = 1 && f (GA 'a') 2 = 2)|};
  "type equations in the type of the action",
  indexed_types ^ {|let f : ∀a. G a → a → a =
  fun t d -> match t with GI _ | GS _ -> d | GA x -> x|},
  {|GI _ -> d | GS _ -> d|},
  {|let () = assert (f (GI 1) 2 = 2 && f (GS 1) "b" = "b" && f (GA 'a') 'b' = 'a')|};
  "type equations in the type of a variable",
  indexed_types ^ {|external let drop : ∀a. a → String = "fun _ -> \"d\""
let f : ∀a. G a → a → String = fun t d -> match t with GI _ | GS _ -> drop d | GA _ -> "b"|},
  {|GI _ -> drop d | GS _ -> drop d|},
  {|let () = assert (f (GI 1) 2 = "d" && f (GA 'a') 'b' = "b")|};
  (* OCaml tries the guard once, with the first alternative that matches. *)
  "a guard over alternatives that overlap",
  {|datatype Pair
datacons Pair : ∀i, j. Integer i * Integer j ⟶ Pair
let f : Pair → String =
  function Pair (x, y) | Pair (y, x) when x <= 0 -> "a" | Pair (_, _) -> "b"|},
  {|Pair (y, x) when|},
  {|let () = assert (f (Pair (1, -1)) = "a" && f (Pair (1, 1)) = "b")|};
  "a Boolean guard over alternatives that overlap",
  {|let f : (Bool, Bool) → String =
  function (x, y) | (y, x) when x -> "a" | (_, _) -> "b"|},
  {|(y, x) when|},
  {|let () = assert (f (false, true) = "a" && f (false, false) = "b")|};
  "a Boolean guard over disjoint alternatives",
  {|datatype Either
datacons Left : Bool ⟶ Either
datacons Right : Bool ⟶ Either
let f : Either → String = function Left x | Right x when x && 0 <= 1 -> "a" | _ -> "b"|},
  {|Left x | Right x when|},
  {|let () = assert (f (Left true) = "a" && f (Right true) = "a" && f (Right false) = "b")|};
  "a guard over disjoint alternatives",
  {|datatype Either
datacons Left : ∀i. Integer i ⟶ Either
datacons Right : ∀i. Integer i ⟶ Either
let f : Either → String = function Left x | Right x when x <= 0 -> "a" | _ -> "b"|},
  {|Left x | Right x when|},
  {|let () = assert (f (Left (-1)) = "a" && f (Right 1) = "b")|};
  "the constructor of an external type",
  {|external type Opt : type = "('a) option"
datacons None : ∀a. Opt a
datacons Some : ∀a. a ⟶ Opt a
let f = function None | Some None -> "a" | Some (Some _) -> "b"|},
  {|(function None -> "a" | Some (None : _ opt) -> "a"|},
  {|let () = assert (f (Some None) = "a" && f (Some (Some 1)) = "b")|};
  "wildcards of a match on () do not become an if",
  {|let f x = match x with () -> (match () with _ | _ -> "a")|},
  {|let _ = () in "a"|}, {|let () = assert (f () = "a")|};
  "an alternative of a bool match does not become an if",
  {|let f = function True | False -> "a"|},
  {|(function true | false -> "a")|}, {|let () = assert (f true = "a")|};
]

(* The export has an alternative only where the checker was given its clause. The
   parser cannot produce such programs: a clause is lost, or gives way to a copy
   of another, which keeps the number of clauses. On a value of the lost
   alternative the export then takes the last clause. The driver writes the first
   of these exports, and with [-no_verif] it stops there. The checker accepts
   them all, and the comparison with the source refuses them (#1475). *)
let loses_a_clause (label, source, values) = label >:: fun () ->
    let program, annot = SameProgramTest.inferred (prelude ^ source) in
    let changed change = List.map (function
        | ILetRecVal (d, x, Lam (ann, cls, l), sch, tests, ch, w, loc) ->
          ILetRecVal (d, x, Lam (ann, change cls, l), sch, tests, ch, w, loc)
        | item -> item) annot in
    let count = List.length values in
    let test change lost =
      let annot = changed change in
      Checker.check_program annot;
      if lost < count then SameProgramTest.assert_refused program (label, annot);
      let run = "let () = " ^ String.concat "; " (List.mapi (fun i value ->
          Printf.sprintf "assert (f (%s) = %S)" value (if i = lost then "b" else "a"))
          values) in
      ignore (compile_exported_ml ~run_suffix:run annot);
      List.iter (fun pr_ml ->
          ignore (compile_exported_ml ~pr_ml ~funtys:true ~lettys:true ~run_suffix:run annot))
        [OCaml.pr_ml_binding_types; OCaml.pr_ml_naming_types] in
    test Fun.id count;
    List.iteri (fun lost _ ->
        test (List.filteri (fun i _ -> i <> lost)) lost;
        let copied = (lost + 1) mod count in
        test (fun cls -> List.mapi (fun i cl ->
            if i = lost then List.nth cls copied else cl) cls) lost) values;
    SameProgramTest.refuses_all program annot

let lost_clauses = [
  "a choice", {|let rec f = function K | L | M -> "a" | _ -> "b"|}, ["K"; "L"; "M"];
  "a choice inside a constructor", {|let rec f = function S (K | L) -> "a" | _ -> "b"|},
  ["S K"; "S L"];
  "a product of choices", {|let rec f = function (K | L), S (K | L) -> "a" | _, _ -> "b"|},
  ["K, S K"; "K, S L"; "L, S K"; "L, S L"];
]

(* The driver tries the export with its or-patterns first, then with every clause
   written out, each time without annotations and then with them. *)
let failing_export () =
  with_export_dir (fun dir ->
      let base = Filename.concat dir "p" in
      write_text_file (base ^ ".gadt") (prelude ^ {|external let bad : ∀n. T n → String = "0"
let f = function K | L -> "a" | x -> bad x|});
      let status, out, _ = run_cli ~streams:Merged [base ^ ".gadt"] in
      assert_bool out (status <> Unix.WEXITED 0);
      let count part = List.length (List.filter (fun line -> contains line part)
                                      (String.split_on_char '\n' out)) in
      assert_equal ~msg:out ~printer:string_of_int 3 (count "Regenerated file");
      let failed = input_file (base ^ ".ml.failed") in
      assert_bool failed (contains failed {|K -> "a" | L -> "a"|}))

(* Each copy of the body names the type that its own pattern hides, so the export
   writes these alternatives out. The others stay together. *)
let hidden_types () =
  let prelude = {|datatype Eq : type * type
datacons Refl : ∀a. Eq (a, a)
datatype W : type
datacons W : ∀a, b. Eq (a, b) * a * b ⟶ W b
datacons V : ∀a, b. Eq (a, b) * a * b ⟶ W b
datacons N : ∀b. W b
datacons M : ∀b. W b
let f = fun w d -> match w with |} in
  let body = " -> let k = fun Refl z -> z in let r = k e x in y\n| " in
  let source = prelude ^ "W (e, x, y) | V (e, x, y)" ^ body ^ "N | M -> d" in
  assert_same_results prelude ("W (e, x, y) | V (e, x, y)" ^ body ^ "N | M -> d")
    ("W (e, x, y)" ^ body ^ "V (e, x, y)" ^ body ^ "N -> d | M -> d");
  with_export_dir (fun dir ->
      let base = Filename.concat dir "p" in
      write_text_file (base ^ ".gadt") source;
      let status, out, _ = run_cli ~streams:Merged [base ^ ".gadt"] in
      assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 0) status;
      let export = input_file (base ^ ".ml") in
      List.iter (fun part -> assert_bool export (contains export part))
        ["W (type b) ((e, x, y) : (b, _) eq * b * _)";
         "V (type c) ((e, x, y) : (c, _) eq * c * _)"; "N | M -> d"]);
  ignore (compile_exported_ml ~pr_ml:OCaml.pr_ml_naming_types ~funtys:true ~lettys:true
            ~run_suffix:"let () = assert (f (W (Refl, 1, 2)) 3 = 2 && f (V (Refl, 1, 2)) 3 = 2 \
                         && f M 3 = 3)" (snd (infer_source source)))

let occurrences part text =
  let n = String.length part in
  let rec count i found =
    if i + n > String.length text then found
    else if String.sub text i n = part then count (i + n) (found + 1)
    else count (i + 1) found in
  count 0 0

let hole_report (label, args, source, expected, count) = label >:: fun () ->
    let status, out, _, produced = run_hole_cli ~args source in
    assert_equal ~printer:pr_process_status (Unix.WEXITED 1) status;
    assert_equal ~printer:(String.concat ", ") [] produced;
    List.iter (fun part -> assert_bool (part ^ "\nis not in\n" ^ out) (contains out part))
      expected;
    (* A report starts with one of these, as text and as JSON. *)
    assert_equal ~msg:out ~printer:string_of_int count
      (occurrences "\nHole in " out + occurrences "\"item\": " out)

let holes =
  let note first last = Printf.sprintf
      "Note: this is for the or-pattern's alternative at line %d, characters %d-%d."
      line first last in
  [
    "alternatives with different indices", [],
    prelude ^ {|let f x = match x with S K | S L -> ? | _ -> "b"|},
    [incomplete_note 1], 2;
    "alternatives that agree have one report",
    [], {|datatype E
datacons A : E
datacons B : E
let f = function A | B -> ? | _ -> "b"|}, ["  goal: String"; incomplete_note 1], 1;
    "alternatives that differ have a report each", [],
    prelude ^ {|let f x = match x with K | L -> ? | _ -> "b"|},
    [note 23 24 ^ "\nHole in f : ∀x. T x → String\n  goal: String\n  given: x = 1";
     note 27 28 ^ "\nHole in f : ∀x. T x → String\n  goal: String\n  given: x = 2";
     incomplete_note 1], 2;
    "JSON names the alternatives", ["-holes_json"],
    prelude ^ {|let f x = match x with K | L -> ? | _ -> "b"|},
    [Printf.sprintf {|"alternatives": [[{"start": {"line": %d, "col": 23,|} line;
     Printf.sprintf {|"alternatives": [[{"start": {"line": %d, "col": 27,|} line], 2;
    "a split that the alternatives do not share", [],
    prelude ^ {|let f x = match x with K | L -> (match x with ?) | _ -> "b"|},
    ["replacement withheld: the alternatives of the or-pattern call for different edits"], 2;
    "a field split inside a copied body", [],
    {|datatype E
datacons A : E
datacons B : E
datacons C : E ⟶ E
let f x y = match x with A | B -> (match y with C z -> ?[z] | _ -> "a") | C _ -> "b"|},
    ["| C (A as z) -> ?"; "| C (C e_1 as z) -> ?"; incomplete_note 1], 1;
    "a guard that the alternatives share", [],
    {|datatype E
datacons A : E
datacons B : E
external let need : ∀k [1 ≤ k]. Integer k → String = "fun _ -> \"n\""
let f : ∀k. E → Integer k → String = fun x n -> match x with A | B -> if ? then need n else "b"|},
    ["suggest: 1 <= n"; incomplete_note 1], 1;
    "a when that the alternatives share", [],
    {|datatype E
datacons A : E
datacons B : E
external let need : ∀k [1 ≤ k]. Integer k → String = "fun _ -> \"n\""
let f : ∀k. E → Integer k → String =
  fun x n -> match x with A | B when ? -> need n | _ -> "b"|},
    ["suggest: 1 <= n"; incomplete_note 1], 1;
  ]

let cli_refusal (label, source, expected, absent) = label >:: fun () ->
    let status, out, _, _ = run_hole_cli source in
    assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 2) status;
    List.iter (fun part -> assert_bool (part ^ "\nis not in\n" ^ out) (contains out part))
      expected;
    List.iter (fun part -> assert_bool (part ^ "\nis in\n" ^ out) (not (contains out part)))
      absent

let errors =
  let same = prelude ^ {|external let eq : ∀n, m [n = m]. T n → T m → String = "fun _ _ -> \"e\""
|} in
  let line = line + 1 in
  let note first last = Printf.sprintf
      "Note: this is for the or-pattern's alternative at line %d, characters %d-%d."
      line first last in
  [
    "inference names the alternative",
    prelude ^ "let f : ∀n. T n → String =\n  function (M as x) | (K as x) -> pos x | _ -> \"b\"",
    [note 22 30], ["characters 11-19"];
    "an unreachable alternative",
    prelude ^ "let f : T 1 → String =\n  function S K | K -> \"a\"",
    ["Unreachable match arm"; note 11 14], [];
    (* An arm that cannot match is blamed on its pattern (#987), which is here
       one alternative in the copy for another. *)
    "a pattern that cannot match",
    prelude ^ "datatype D : type datacons DI : D Int datacons DS : D String let f = fun x ->\n\
      match x with DI | DS -> (match x with DS | DI -> \"a\")",
    [Printf.sprintf "line %d, characters 38-40:" line; "Type mismatch"; note 13 15], [];
    "a contract that fails in each alternative differently",
    same ^ {|let f x = match x with K | L -> let rec g : ∀n. T n → String = fun y -> eq x y in g x|},
    ["  n = 1\n"; "  n = 2\n"; note 23 24; note 27 28], [];
    "a contract that fails in each alternative alike",
    same ^ {|let f x z = match x with K | M -> let rec g : ∀n. T n → String = fun y -> eq L y in g z|},
    ["The written type of g"], ["Note: this is for"];
  ]

let one_equal_refusal () =
  let source = prelude ^ {|external let eq : ∀n, m [n = m]. T n → T m → String = "fun _ _ -> \"e\""
let f x z = match x with K | M -> let rec g : ∀n. T n → String = fun y -> eq L y in g z|} in
  let _, out, _, _ = run_hole_cli source in
  assert_equal ~msg:out ~printer:string_of_int 1 (occurrences "The written type of g" out)

(* An interface may leave out declarations of its program (#1433). A [val] is
   then read with the program's own, and it is the contract of every
   alternative. *)
let short_interfaces =
  let program = {|datatype T : num
datacons K : T 1
datacons L : T 2
datacons M : ∀n [3 ≤ n]. T n
datatype Box : type
datacons Box : ∀a. a ⟶ Box a
external let pos : ∀n [1 ≤ n]. T n → String = "fun _ -> \"pos\""
let f = fun b -> match b with Box (((K | L) as x), d) -> pos x | Box (M, d) -> d|}
  and contract = "val f : ∀n. Box (T n, String) → String\n" in
  let verify (label, interface, status, expected) = label >:: fun () ->
    with_export_dir (fun dir ->
        let base = Filename.concat dir "p" in
        write_text_file (base ^ ".gadt") program;
        write_text_file (base ^ ".gadti") interface;
        let ended, out, _ =
          run_cli ~streams:Merged ["-verify"; "-no_ml"; base ^ ".gadt"] in
        assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED status) ended;
        List.iter (fun part -> assert_bool out (contains out part)) expected) in
  List.map verify [
    "only the val", contract, 0, [];
    "a constructor of an alternative and the external",
    "datatype T : num\ndatacons L : T 2\n" ^ contract, 0, [];
    "the constructors", "external val pos : ∀n [1 ≤ n]. T n → String\n" ^ contract, 0, [];
    "a val that excludes one alternative", "val f : Box (T 1, String) → String\n", 2,
    ["Unreachable match arm";
     "Note: this is for the or-pattern's alternative at line 8, characters 41-42."];
  ]

let tests = "OrPattern" >::: [
    "pairs" >::: List.map (fun (label, with_or, written_out) ->
        label >:: fun () ->
          assert_same_results (prelude ^ indexed_types) with_or written_out) pairs;
    "an order index" >:: (fun () ->
        let prelude, with_or, written_out = order_pair in
        assert_same_results prelude with_or written_out);
    "random clauses parse as written out" >:: (fun () ->
        let rnd = Random.State.make [| 985 |] in
        for _ = 1 to 500 do
          let with_or, written_out = random_clauses rnd in
          assert_equal ~msg:with_or ~printer:Fun.id (parsed written_out) (parsed with_or)
        done);
    "random clauses give the same results" >:: (fun () ->
        let rnd = Random.State.make [| 1985 |] in
        for _ = 1 to 20 do
          let with_or, written_out = random_clauses rnd in
          assert_same_results prelude with_or written_out;
          ignore (compile_exported_ml (snd (infer_source (prelude ^ with_or))))
        done);
    "an export that does not compile" >:: failing_export;
    "an export that names hidden types" >:: hidden_types;
    "precedence" >::: List.map associates precedence;
    "refusals" >::: List.map refused_by_parser refusals;
    "bound" >::: bounds;
    "a false alternative is refused with its place" >:::
    List.map checker_refuses false_alternatives;
    "patterns without an or-pattern" >:: ordinary_clauses;
    "patterns that OCaml cannot write" >::: List.map has_no_export unwritable;
    "patterns that the export drops" >::: List.map keeps_its_export dropped;
    "patterns that some texts of the export drop" >::: later_texts;
    "export" >::: List.map export exports;
    "the export has only checked clauses" >::: List.map loses_a_clause lost_clauses;
    "holes" >::: List.map hole_report holes;
    "errors" >::: List.map cli_refusal errors;
    "an equal contract refusal appears once" >:: one_equal_refusal;
    "an interface that leaves out declarations" >::: short_interfaces;
    "a package type that leaves its clause" >::: List.map refused_alike escaping_packages;
  ]
