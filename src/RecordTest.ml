(** Records (#991): a program with records against the same program with a
    constructor in place of each record.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2027
*)

open OUnit
open Defs
open Terms
open InvarGenTTest

let externals = {|external let yes : String → Bool = "fun _ -> true"
external let size : ∀n [0 ≤ n]. Integer n → String = "string_of_int"
external let half : ∀n [0 ≤ n]. Integer n → ∃k [0 ≤ k ∧ k ≤ n]. Integer k = "fun n -> n / 2"
|}

let list = {|datatype List : ∀a, n [0 ≤ n]. List (a, n)
datacons LNil : ∀a. List (a, 0)
datacons LCons : ∀a, n. a * List (a, n) ⟶ List (a, n + 1)
|}

(* Two records that share the field [x]. *)
let points = {|type P = {x : Bool; y : String}
type Q = {x : String; z : String}
|}

(* Two records with the same fields: only a type can tell them apart. *)
let twins = "type P = {x : Bool}\ntype Q = {x : String}\n"
let twin_tags = twins ^ "datatype T : type\ndatacons A : T P\ndatacons B : T Q\n"

let vector = list ^ "type Vec : ∀a, n [0 ≤ n]. Vec (a, n) = {len : Integer n; data : List (a, n)}\n"
let vector_constructor = list ^ {|datatype Vec : ∀a, n [0 ≤ n]. Vec (a, n)
datacons V : ∀a, n. Integer n * List (a, n) ⟶ Vec (a, n)
|}

let tagged = "external let make : ∀n [0 ≤ n]. Integer n → ∃k [k ≤ n]. T k = \"fun _ -> assert false\"\n"

let positive = "type Pos : ∀n [1 ≤ n]. Pos n = {pos : Integer n}\n"
let positive_constructor = "datatype Pos : ∀n [1 ≤ n]. Pos n\ndatacons V : ∀n. Integer n ⟶ Pos n\n"

let hiding = "type Obj : ∀a, b. Obj a = {state : b; step : b → b; view : b → a}\n"
let hiding_constructor =
  "datatype Obj : type\ndatacons V : ∀a, b. b * (b → b) * (b → a) ⟶ Obj a\n"

let box = "type Box = {k : ∃n [0 ≤ n]. Integer n; name : String}\n"
let box_constructor = "datatype Box\ndatacons V : (∃n [0 ≤ n]. Integer n) * String ⟶ Box\n"

let values source =
  let gamma, annot = infer_source (externals ^ source) in
  Checker.check_program annot;
  String.concat "\n" (List.map (fun (x, sch) -> x ^ " : " ^ pr_to_str pr_typscheme sch) gamma), annot

let refusal source = match values source with
  | types, _ -> assert_failure ("accepted:\n" ^ types)
  | exception (Contradiction _ | NoAnswer _ as exn) ->
    (* The places differ. *)
    List.nth (String.split_on_char '\n' (pr_to_str pr_exception exn)) 1

(* {2 Against a constructor} *)

(* The declarations with a record, the same with the constructor [V], and the
   definitions in both forms. *)
let pairs = [
  "construction", vector, vector_constructor,
  "let f x l = {len = 1; data = LCons (x, LNil)}", "let f x l = V (1, LCons (x, LNil))";
  "fields in another order", vector, vector_constructor,
  "let f x = {data = LCons (x, LNil); len = 1}", "let f x = V (1, LCons (x, LNil))";
  "fields named alone", vector, vector_constructor,
  "let f len data = {len; data}", "let f n l = V (n, l)";
  "access", vector, vector_constructor,
  "let f v = v.len\nlet g v = v.data", "let f v = let V (n, _) = v in n\nlet g v = let V (_, l) = v in l";
  "an update of every field that has the index", vector, vector_constructor,
  "let f x v = {v with len = v.len + 1; data = LCons (x, v.data)}",
  {|let f x v = V ((let V (n, _) = v in n) + 1, LCons (x, let V (_, l) = v in l))|};
  "a pattern", vector, vector_constructor,
  "let f v = match v with {data = LNil; _} -> 0 | {len = n} -> n",
  "let f v = match v with V (_, LNil) -> 0 | V (n, _) -> n";
  "a pattern in let and fun", vector, vector_constructor,
  "let f = fun {len; data} -> len\nlet g v = let {data; _} = v in data",
  "let f = fun (V (len, data)) -> len\nlet g v = let V (_, data) = v in data";
  "an or-pattern", "type T = {a : Bool; b : Bool}\n", "datatype T\ndatacons V : Bool * Bool ⟶ T\n",
  {|let f = function {a = True; _} | {b = True} -> "one" | _ -> "none"|},
  {|let f = function V (True, _) | V (_, True) -> "one" | _ -> "none"|};
  "the constraint of a record", positive, positive_constructor,
  "external let need : ∀n [1 ≤ n]. Integer n → Bool = \"fun _ -> true\"\nlet f p = need p.pos",
  "external let need : ∀n [1 ≤ n]. Integer n → Bool = \"fun _ -> true\"\n\
   let f p = need (let V n = p in n)";
  "a hidden type", hiding, hiding_constructor,
  {|let f = fun {state; step; view} -> {state = step state; step; view}
let g = fun {state; view; _} -> view state
let h x = {state = x; step = (fun y -> y); view = (fun y -> y)}|},
  {|let f = fun (V (s, step, view)) -> V (step s, step, view)
let g = fun (V (s, _, view)) -> view s
let h x = V (x, (fun y -> y), (fun y -> y))|};
  (* A [match] would not open the package. *)
  "a record that is returned in a package", "type T : ∀n. T n = {size : Integer n; tag : String}\n" ^ tagged,
  "datatype T : int\ndatacons V : ∀n. Integer n * String ⟶ T n\n" ^ tagged,
  "let f n = (make n).tag\nlet g n = {(make n) with size = 1}",
  "let f n = let V (_, t) = make n in t\nlet g n = let V (_, t) = make n in V (1, t)";
  "a recursive record", "type T : ∀a. T a = {head : a; rest : List (T a, 1)}\n" ^ list,
  "datatype T : type\ndatacons V : ∀a. a * List (T a, 1) ⟶ T a\n" ^ list,
  "let f t = match t.rest with LCons (u, _) -> u.head",
  "let f t = match (let V (_, r) = t in r) with LCons (u, _) -> (let V (x, _) = u in x)";
  "an existential field that is read", box, box_constructor,
  "let f b = let n = b.k in size n", "let f b = let n = (let V (k, _) = b in k) in size n";
]

let as_constructor (label, record, constructor, with_record, with_constructor) = label >:: fun () ->
    let types, annot = values (record ^ with_record) in
    assert_equal ~printer:Fun.id (fst (values (constructor ^ with_constructor))) types;
    List.iter (fun (funtys, lettys) ->
        ignore (compile_exported_ml ~funtys ~lettys annot)) [false, false; true, true];
    (* The interface reads back as it is. *)
    let interface = pr_to_str pr_signature annot in
    let read = Interface.parse_string interface in
    assert_bool interface (List.exists (function
        | ValConstr (_, Record _, _, _, _, _, _, _) -> true
        | _ -> false) read.items)

let refused_pairs = [
  "an update that keeps a field with the index", vector, vector_constructor,
  "let f x v = {v with data = LCons (x, v.data)}",
  "let f x v = let V (n, l) = v in V (n, LCons (x, l))";
  "the index of a package leaves it", vector ^
  "external let filter : ∀a, n. Vec (a, n) → ∃k [0 ≤ k ∧ k ≤ n]. Vec (a, k) = \"fun v -> v\"\n",
  vector_constructor ^
  "external let filter : ∀a, n. Vec (a, n) → ∃k [0 ≤ k ∧ k ≤ n]. Vec (a, k) = \"fun v -> v\"\n",
  "let f v = (filter v).len", "let f v = let V (n, _) = filter v in n";
  "a hidden type leaves its record", hiding, hiding_constructor,
  "let f o = o.state", "let f o = let V (s, _, _) = o in s";
  "two accesses to one hidden type", hiding, hiding_constructor,
  "let f o = o.view o.state", "let f o = (let V (_, _, v) = o in v) (let V (s, _, _) = o in s)";
  (* A record pattern is no exception from the check for dead code. *)
  "dead code under a record pattern", positive, positive_constructor,
  "let f : ∀n [n = 0]. Pos n → Integer n = fun p -> p.pos",
  "let f : ∀n [n = 0]. Pos n → Integer n = fun p -> let V n = p in n";
  "a constraint that a value lacks", positive, positive_constructor,
  "let p = {pos = 0}", "let p = V 0";
  "a field of another type", vector, vector_constructor,
  {|let f = {len = 0; data = "a"}|}, {|let f = V (0, "a")|};
]

let refused_as_constructor (label, record, constructor, with_record, with_constructor) =
  label >:: fun () ->
    assert_equal ~printer:Fun.id (refusal (constructor ^ with_constructor))
      (refusal (record ^ with_record))

(* Random definitions on one record. Each is written with the record and with
   the constructor [V], whose arguments are in the order of the fields. *)
let random_definition rnd =
  let pick xs = List.nth xs (Random.State.int rnd (List.length xs)) in
  let fields = ["a"; "b"; "c"] in
  let position f = Option.get (List.find_index (( = ) f) fields) in
  let arguments f = "V (" ^ String.concat ", " (List.map f fields) ^ ")" in
  let shuffle xs = List.map snd (List.sort compare (List.map (fun x -> Random.State.bits rnd, x) xs)) in
  (* Each value is a list, and [r] is a record of lists of one length. *)
  let rec value depth = match Random.State.int rnd (if depth = 0 then 2 else 4) with
    | 0 -> "LNil", "LNil"
    | 1 -> let f = pick fields in
      "r." ^ f, "(let " ^ arguments (fun g -> if g = f then "q" else "_") ^ " = r in q)"
    | 2 -> let v, w = value (depth - 1) in "LCons (True, " ^ v ^ ")", "LCons (True, " ^ w ^ ")"
    | _ -> let f = pick fields in let v, w = record (depth - 1) in
      v ^ "." ^ f, "(let " ^ arguments (fun g -> if g = f then "q" else "_") ^ " = " ^ w ^ " in q)"
  and record depth = match Random.State.int rnd (if depth = 0 then 1 else 3) with
    | 0 -> "r", "r"
    | 1 ->
      let values = List.map (fun f -> f, value (depth - 1)) fields in
      "{" ^ String.concat "; " (List.map (fun (f, (v, _)) -> f ^ " = " ^ v) (shuffle values)) ^ "}",
      arguments (fun f -> snd (List.assoc f values))
    | _ ->
      let v, w = record (depth - 1) in
      let count = 1 + Random.State.int rnd 3 in
      let changed = List.filteri (fun i _ -> i < count) (shuffle fields) in
      let values = List.map (fun f -> f, value (depth - 1)) changed in
      let kept f = "k" ^ string_of_int (position f) ^ string_of_int depth in
      "{" ^ v ^ " with " ^ String.concat "; " (List.map (fun (f, (v, _)) -> f ^ " = " ^ v) values) ^ "}",
      "(let " ^ arguments (fun f -> if List.mem f changed then "_" else kept f) ^ " = " ^ w ^ " in "
      ^ arguments (fun f -> match List.assoc_opt f values with Some (_, w) -> w | None -> kept f) ^ ")" in
  let v, w = if Random.State.bool rnd then record 2 else value 2 in
  "let f r = " ^ v, "let f r = " ^ w

let random_pairs () =
  let header = " : ∀a, n. T (a, n)" in
  let record = list ^ "type T" ^ header
               ^ " = {a : List (a, n); b : List (a, n); c : List (a, n)}\n"
  and constructor = list ^ "datatype T" ^ header
                    ^ "\ndatacons V : ∀a, n. List (a, n) * List (a, n) * List (a, n) ⟶ T (a, n)\n" in
  let rnd = Random.State.make [| 991 |] and accepted = ref 0 and refused = ref 0 in
  for _ = 1 to 20 do
    let with_record, with_constructor = random_definition rnd in
    let verdict source = match values source with
      | types, annot -> incr accepted; ignore (compile_exported_ml annot); types
      | exception (Contradiction _ | NoAnswer _) -> incr refused; "refused" in
    assert_equal ~msg:with_record ~printer:Fun.id
      (verdict (constructor ^ with_constructor)) (verdict (record ^ with_record))
  done;
  assert_bool (Printf.sprintf "%d accepted, %d refused" !accepted !refused)
    (!accepted >= 10 && !refused >= 4)

(* {2 The record of a field name} *)

let type_of_f source = List.assoc "f" (fst (infer_source (externals ^ source)))

let resolves (label, source, expected) = label >:: fun () ->
    assert_equal ~printer:Fun.id expected (pr_to_str pr_typscheme (type_of_f source))

let box_of = "type Box : ∀a. Box a = {value : a; tag : String}\n"

let resolutions = List.map resolves [
    "the last record with the field", points ^ "let f r = r.x", "Q → String";
    "the last record with all fields of a pattern", points ^ "let f = fun {x; y} -> x", "P → Bool";
    "the last record with all fields of an update", points ^ {|let f r = {r with y = "a"; x = True}|}, "P → P";
    "the record with exactly the fields of a construction",
    points ^ "type R = {x : Bool; y : String; w : String}\nlet f x y = {x; y}",
    "Bool → String → P";
    "a written type", points ^ "let f : P → Bool = fun r -> r.x", "P → Bool";
    "a written type of a local function",
    points ^ "let f r = let rec g : P → Bool = fun r -> r.x in g r", "P → Bool";
    "the type of an external", points ^ "external let p : P = \"{x = true; y = \\\"\\\"}\"\nlet f u = p.x",
    "∀a. a → Bool";
    "the argument of a function with a written type",
    points ^ "type P2 = {x : Bool; y : String}\nexternal let g : P → Bool = \"fun _ -> true\"\n\
              let f y = g {x = True; y}", "String → Bool";
    "the result of a function with a written type",
    points ^ "external let g : Bool → P = \"fun x -> {x; y = \\\"\\\"}\"\nlet f y = (g y).x", "Bool → Bool";
    "a field", points ^ "type T = {p : P; q : Q}\nlet f t = t.p.x", "T → Bool";
    "the argument of a constructor", points ^ "datatype T\ndatacons C : P ⟶ T\nlet f = function C p -> p.x",
    "T → Bool";
    "a value built under a constructor",
    points ^ "type P2 = {x : Bool; y : String}\ndatatype T\ndatacons C : P ⟶ T\nlet f x y = C {x; y}",
    "Bool → String → T";
    "a parameter of a type", points ^ box_of ^ "let f : Box P → Bool = fun b -> b.value.x", "Box P → Bool";
    "a parameter that a value fixes",
    points ^ box_of ^ "external let p : P = \"{x = true; y = \\\"\\\"}\"\n\
                       let f t = let b = {value = p; tag = t} in b.value.x", "String → Bool";
    "a polymorphic function",
    points ^ "external let same : ∀a. a → a = \"fun x -> x\"\nlet f : P → Bool = fun p -> (same p).x",
    "P → Bool";
    "polymorphic functions whose types do not list the variable",
    points ^ "external let same : a → a = \"fun x -> x\"\nlet id : a → a = fun x -> x\n\
              let rec again : a → a = fun x -> x\nlet f : P → Bool = fun p -> (again (id (same p))).x",
    "P → Bool";
    "a constructor that does not list the variable",
    points ^ "datatype T : type\ndatacons C : a ⟶ T a\nlet f : P → Bool = fun p -> match C p with C q -> q.x",
    "P → Bool";
    "the written result of an update of a construction", twins ^ "let f : P = {{x = True} with x = False}", "P";
    "the written result of a call with more arguments",
    twins ^ "external let pick : ∀a. a → Bool → a = \"fun x _ -> x\"\nlet f : Bool → P = fun b -> pick {x = b} b",
    "Bool → P";
    "the written result of a call that returns its function",
    twins ^ "external let pick : ∀a. a → Bool → a = \"fun x _ -> x\"\nexternal let same : ∀a. a → a = \"fun x -> x\"\n\
             let f : P → Bool → P = fun p b -> same pick p b", "P → Bool → P";
    "arms that say what the written result is",
    twin_tags ^ "let f : ∀a. T a → a = function A -> {x = True} | B -> {x = \"b\"}", "∀a. T a → a";
    "arms that say what another argument is",
    twin_tags ^ "external let yes : String → Bool = \"fun _ -> true\"\n\
                 let f : ∀a. T a → a → Bool = function A -> (fun r -> r.x) | B -> (fun r -> yes r.x)",
    "∀a. T a → a → Bool";
    "arms that say what a hidden type is",
    twin_tags ^ "external let yes : String → Bool = \"fun _ -> true\"\n\
                 datatype W\ndatacons W : ∀a. T a * a ⟶ W\n\
                 let f = fun w -> let W (t, r) = w in match t with A -> r.x | B -> yes r.x", "W → Bool";
    "a local type variable with the name of an outer one",
    twin_tags ^ "external let yes : String → Bool = \"fun _ -> true\"\n\
                 let f : ∀a. T a → a → Bool = fun t r -> match t with\n\
                 | A -> (let rec g : ∀a. T a → a → Bool = function A -> (fun s -> s.x) | B -> (fun s -> yes s.x) in\n\
                         if r.x then g B {x = \"b\"} else g t r)\n\
                 | B -> yes r.x", "∀a. T a → a → Bool";
    "a local type that names an outer variable",
    twin_tags ^ "external let yes : String → Bool = \"fun _ -> true\"\n\
                 let f : ∀a. T a → a → Bool = fun t r ->\n\
                 let rec g : ∀b. T b → b → a → Bool = fun u s q -> match u with\n\
                 | A -> s.x\n| B -> (match t with A -> q.x | B -> yes q.x) in g t r r", "∀a. T a → a → Bool";
    "an equation between two variables",
    twins ^ "datatype Eq : type * type\ndatacons Refl : ∀a. Eq (a, a)\n\
             let f : ∀a, b. Eq (a, b) → Eq (b, P) → a → Bool = fun e e' r -> match (e, e') with (Refl, Refl) -> r.x",
    "∀a, b. Eq (a, b) → Eq (b, P) → a → Bool";
    "a toplevel value that is used at two types",
    points ^ "datatype T : type\ndatacons A : T P\ndatacons N : ∀a. T a\nlet n = N\n\
              external let yes : ∀a. T a → a → Bool = \"fun _ _ -> true\"\n\
              let f = match n with N -> True | A -> yes n {x = \"a\"; z = \"b\"}", "Bool";
    "a field after a pattern of the same record", points ^ "let f r = match r with {y} -> r.x", "P → Bool";
    "a parameter that a constraint fixes",
    points ^ "datatype T : ∀a [a = P]. T a\ndatacons C : ∀a. a ⟶ T a\nlet f = function C p -> p.x",
    "∀a. T a → Bool";
    "a component of a tuple", points ^ "let f : (P, Q) → Bool = fun (p, q) -> p.x", "(P, Q) → Bool";
    "a match on a known type",
    points ^ "let f : P → Bool = fun p -> match p with {x} -> x", "P → Bool";
    "a name after as", points ^ "let f = fun ({y; _} as p) -> p.x", "P → Bool";
    "a package is transparent",
    points ^ "type V : ∀n. V n = {x : Integer n; w : Bool}\ntype W = {x : Bool}\n\
              external let g : Bool → ∃n. V n = \"fun _ -> {x = 1; w = true}\"\nlet f b = (g b).w",
    "Bool → Bool";
    "a name hides the one with a known type",
    points ^ "let f : P → Q → String = fun p q -> match q with p -> p.x", "P → Q → String";
    "a record declared later does not count",
    "type P = {x : Bool; y : String}\nlet f r = r.x\ntype Q = {x : String; z : String}", "P → Bool";
    (* The arms refine [a] to different records, so nothing is known of it. *)
    "arms of different types",
    points ^ "datatype T : type\ndatacons A : P ⟶ T P\ndatacons B : Q ⟶ T Q\n\
              let f : ∀a. T a → a = function A p -> {x = p.x; y = p.y} | B q -> {x = q.x; z = q.z}",
    "∀a. T a → a";
    "a match whose arms have different types",
    points ^ "datatype T : type\ndatacons A : P ⟶ T P\ndatacons B : Q ⟶ T Q\n\
              let f : ∀a. T a → String = fun t -> let r = (match t with A p -> p | B q -> q) in\n\
              match t with A _ -> r.y | B _ -> r.z",
    "∀a. T a → String";
  ]

let refused_by_parser source line text message =
    match InvarGenT.parse (Lexing.from_string source) with
    | _ -> assert_failure "accepted"
    | exception Report_toplevel (msg, Some loc) ->
      assert_bool (msg ^ "\nis not\n" ^ message) (contains msg message);
      let first = loc.beg_pos.Lexing.pos_cnum in
      let shown = String.sub source first (loc.end_pos.Lexing.pos_cnum - first) in
      assert_equal ~msg ~printer:Fun.id text shown;
      assert_equal ~msg ~printer:string_of_int line loc.beg_pos.Lexing.pos_lnum
    | exception Report_toplevel (msg, None) -> assert_failure ("no place: " ^ msg)

let accepted source = ignore (InvarGenT.parse (Lexing.from_string source))

(* Each beside a program that is accepted. *)
let refusals = List.map (fun (label, source, line, text, message, neighbour) ->
    label >:: fun () ->
      refused_by_parser source line text message;
      accepted neighbour) [
    "an unknown field", points ^ "let f r = r.w", 3, "w", "No record type declared before has a field w",
    points ^ "let f r = r.z";
    "a field that the known type lacks", points ^ "let f : P → String = fun p -> p.z", 3, "z",
    "The record type P has no field z. Its fields are x, y", points ^ "let f : Q → String = fun p -> p.z";
    "fields of two records", points ^ "let f = fun {y; z} -> y", 3, "{y; z}",
    "No record type declared before has all of the fields y, z", points ^ "let f = fun {x; z} -> z";
    "a field of a type that is no record", points ^ "datatype L\nlet f : L → Bool = fun p -> p.x", 4, "x",
    "The type L is not a record type, so it has no field x", points ^ "datatype L\nlet f : P → Bool = fun p -> p.x";
    "a field of a tuple", points ^ "let f : (P, P) → Bool = fun p -> p.x", 3, "x", "A tuple has no field x",
    points ^ "let f : (P, P) → Bool = fun (p, _) -> p.x";
    "a field of a function", points ^ "let f : (P → P) → Bool = fun p -> p.x", 3, "x",
    "A function has no field x", points ^ "let f : (P → P) → P → Bool = fun p q -> (p q).x";
    "a construction without a field", points ^ "let f x = {y = x}", 3, "{y = x}",
    "This record of type P lacks the field x", points ^ "let f x = {y = x; x = True}";
    "a construction of a known type without fields", points ^ "type T = {a : P; b : P}\nlet f : T → T = fun t -> {}", 4, "}",
    "a record has at least one field", points ^ "type T = {a : P; b : P}\nlet f : T → T = fun t -> {t with a = t.b}";
    "a field given twice", points ^ "let f x = {x = x; y = x; x = x}", 3, "x",
    "The field x is given twice", points ^ "let f x = {x = x; y = x}";
    "a field given twice in a pattern", points ^ "let f = fun {x = a; x = b} -> a", 3, "x",
    "The field x is given twice", points ^ "let f = fun {x = a; z = b} -> a";
    "a field given twice in an update", points ^ "let f r = {r with x = True; x = False}", 3, "x",
    "The field x is given twice", points ^ "let f r = {r with x = True}";
    "a field declared twice", "type P = {x : Bool; x : Bool}", 1, "x", "The field x is given twice",
    "type P = {x : Bool; x' : Bool}";
    "a field with an unlisted variable", "type P : ∀a. P a = {x : a; y : b}", 1, "y",
    "The field y uses b, which the declaration of record P does not list", "type P : ∀a, b. P a = {x : a; y : b}";
    "a constraint with an unlisted variable", "type P : ∀n [n ≤ k]. P n = {x : Integer n}", 1, "n ≤ k",
    "The constraint uses k, which the declaration of record P does not list",
    "type P : ∀k, n [n ≤ k]. P n = {x : Integer n}";
    "a result with an unlisted variable", "type P : ∀a. P (a, b) = {x : a}", 1, "P (a, b)",
    "The declaration of record P does not list b", "type P : ∀a, b. P (a, b) = {x : a}";
    "a result with a term", "type P : ∀n. P (n + 1) = {x : Integer n}", 1, "P (n + 1)",
    "must name each index by a variable", "type P : ∀k, n [k = n + 1]. P k = {x : Integer n}";
    "a repeated index", "type P : ∀n. P (n, n) = {x : Integer n}", 1, "P (n, n)", "names two indices n",
    "type P : ∀k, n [k = n]. P (n, k) = {x : Integer n}";
    "a record without a field", "type P = {}", 1, "}", "a record has at least one field", "type P = {x : ()}";
    "a mutable field", "type P = {mutable x : Bool}", 1, "mutable", "mutable fields are not supported",
    "type P = {mutable : Bool}";
    "a polymorphic field", "type P = {x : ∀a. a → a}", 1, "∀", "a field cannot have a type with ∀",
    "type P : ∀a. P a = {x : a → a}";
    "a field of a number", twins ^ "let f = (1).x", 3, "x", "The type Integer is not a record type, so it has no field x",
    twins ^ "let f r = r.x";
    "a field of a constructor", "type P = {get : Bool}\nlet f a = Array.get a", 2, "get", "Syntax error",
    "type P = {get : Bool}\nlet f a = a.get";
    "a pattern without a field", points ^ "let f = fun {_} -> True", 3, "_",
    "a record pattern names at least one field", points ^ "let f = fun {x; _} -> True";
    "another constructor", "type P = {x : Bool}\ndatacons A : P", 2, "datacons A : P",
    "Cannot declare constructor A: P is a record type, so it has no other constructor",
    "type P = {x : Bool}\ndatatype R\ndatacons A : P ⟶ R";
    "another type of the same name", "type P = {x : Bool}\ndatatype P", 2, "P", "P is already declared",
    "type P = {x : Bool}\ndatatype P'";
    "a field of the value that a let rec defines",
    "type P = {x : Bool}\nlet rec p = {x = p.y}", 2, "y", "No record type declared before has a field y",
    "type P = {x : Bool}\nlet rec p = {x = True}";
    "a pattern that binds a name twice", points ^ "let f = fun {x = a; y = a} -> a", 3, "a",
    "This pattern binds a twice", points ^ "let f = fun {x = a; y = b} -> a";
  ]

(* The value of [let rec] has to be a value, and an access is none. *)
let recursive_value () =
  match infer_source "type P : ∀a. P a = {x : a; y : a}\nlet rec p = p.x" with
  | _ -> assert_failure "accepted"
  | exception Report_toplevel (msg, _) -> assert_bool msg (contains msg "let rec")

(* {2 Existential fields} *)

let packed = List.map (fun (label, source, expected) ->
    label >:: fun () ->
      let types, annot = values (box ^ source) in
      assert_bool types (List.mem ("f : " ^ expected) (String.split_on_char '\n' types));
      ignore (compile_exported_ml ~ocamlc_flags:"-w -25-26" annot)) [
    "a literal", {|let f x = {k = 7; name = x}|}, "String → Box";
    "a sum", "let f : ∀n [0 ≤ n]. Integer n → Box = fun n -> {k = n + 1; name = \"\"}",
    "∀n[0 ≤ n]. Integer n → Box";
    "a call that returns a package", {|let f n = {k = half n; name = ""}|}, "∀n[0 ≤ n]. Integer n → Box";
    "an opened package", {|let f n = let m = half n in {k = m; name = ""}|}, "∀n[0 ≤ n]. Integer n → Box";
    "an access", "let f b = {k = b.k; name = b.name}", "Box → Box";
    "the arms of an eif", {|let f x = {k = (eif x then 1 else 2); name = ""}|}, "Bool → Box";
    "a match", {|let f x = {k = (match x with True -> 1 | False -> 2); name = ""}|}, "Bool → Box";
    "a field of a constructor pattern",
    "datatype T\ndatacons C : (∃n [0 ≤ n]. Integer n) ⟶ T\nlet f = function C k -> {k; name = \"\"}",
    "T → Box";
    "a field that an update keeps", {|let f b = {b with name = "b"}|}, "Box → Box";
    "a field that an update replaces", "let f b = {b with k = 3}", "Box → Box";
    "a component of a tuple",
    "type T = {both : (∃n [0 ≤ n]. Integer n), String; w : Bool}\nlet f w = {both = 1, \"a\"; w}", "Bool → T";
    "a component of a tuple after a let and a match",
    "type T = {both : ((∃n [0 ≤ n]. Integer n), String), Bool; w : Bool}\n\
     let f w = {both = (let x = 1 in match w with True -> ((x, \"a\"), w) | False -> ((2, \"b\"), w)); w}",
    "Bool → T";
    "a tuple that a call returns",
    "type T = {both : (∃n [0 ≤ n]. Integer n), String; w : Bool}\n\
     external let pair : Bool → (Integer 1, String) = \"fun _ -> (1, \\\"a\\\")\"\n\
     let f w = {both = pair w; w}", "Bool → T";
    "a call of a field",
    "type S = {get : Bool → Integer 1; other : Bool}\ntype R = {inner : S; w : Bool}\n\
     let f r = {k = r.inner.get r.w; name = \"\"}", "R → Box";
    "a call of a function written in place", {|let f b = {k = (let u = True in fun x -> 1) b; name = ""}|}, "∀a. a → Box";
    "a call of an efunction written in place",
    {|let f b = {k = (let u = True in efunction x -> 1) b; name = ""}|}, "∀a. a → Box";
    "a call of a local function", {|let f b = {k = (let rec g = fun x -> 1 in g b); name = ""}|}, "∀a. a → Box";
    "a call in a tuple of a function written in place",
    "type T = {both : (∃n [0 ≤ n]. Integer n), Bool; w : Bool}\n\
     let f w = {both = ((let u = True in fun x -> 1) w, w); w}", "Bool → T";
    "a tuple from a function written in place",
    "type T = {both : (∃n [0 ≤ n]. Integer n), Bool; w : Bool}\n\
     let f w = {both = (let u = True in fun x -> (1, x)) w; w}", "Bool → T";
    "a function", "type T = {get : Bool → ∃n [0 ≤ n]. Integer n; w : Bool}\n\
                   let f w = {get = (efunction True -> 1 | False -> 2); w}", "Bool → T";
    "a function that returns another package",
    "type T : ∀n. T n = {get : Integer n → ∃k [0 ≤ k]. Integer k; w : Bool}\n\
     let f : ∀n [0 ≤ n]. Integer n → Bool → T n = fun n w -> {get = half; w}",
    "∀n[0 ≤ n]. Integer n → Bool → T n";
  ]

let refused_package () =
  (* The package needs a number that is not negative. *)
  assert_equal ~printer:Fun.id (refusal (box_constructor ^ "let f b = let n = half (-1) in n"))
    (refusal (box ^ {|let f x = {k = -1; name = x}|}))

(* Only a field packs such a call. The same program without a record is refused,
   as it was before records. *)
let call_without_record () =
  let line = refusal "let f : Bool → ∃n. Integer n = efunction b -> (let g = fun x -> 1 in g) b" in
  assert_bool line (contains line "Type mismatch")

(* The update changes the parameter of a package that it keeps. *)
let kept_package () =
  let types, annot = values
      "type T : ∀n. T n = {k : ∃k [k ≤ n]. Integer k; bound : Integer n}\n\
       let f : ∀n. T n → T (n + 1) = fun t -> {t with bound = t.bound + 1}" in
  assert_bool types (contains types "f : ∀n. T n → T (n + 1)");
  ignore (compile_exported_ml annot)

(* {2 The export} *)

let export (label, source, expected, run) = label >:: fun () ->
    let _, annot = values source in
    let rendered = compile_exported_ml ~run_suffix:run annot in
    List.iter (fun part ->
        if not (contains rendered part) then assert_equal ~printer:Fun.id part rendered) expected;
    ignore (compile_exported_ml ~funtys:true ~lettys:true ~run_suffix:run annot)

let exports = List.map export [
    "a record", "type T : ∀a. T a = {a : a; b : Bool}\nlet f t = {t with b = t.b}\nlet g a = {a; b = True}",
    ["type 'a t = (*∀'a.*) {a : 'a; b : bool}"; "{t with b = t.b}"; "{a; b = true}"],
    "let () = assert (f {a = 1; b = true} = {a = 1; b = true} && (g 'c').a = 'c')";
    "indices are comments", vector ^ "let f v = v.len\nlet g x = {len = 1; data = LCons (x, LNil)}", ["v.len"],
    "let () = assert (f (g 'a') = 1)";
    "fields that two records share",
    points ^ "let f : P → Bool = fun p -> p.x\nlet g : P → P = fun p -> {p with x = True}\n\
              let h : P → String = function {x = True; _} -> \"t\" | {y} -> y\nlet p x = {x; y = \"y\"}\n\
              let q : Q → String = fun q -> q.x",
    ["(p : p).x"; "{(p : p) with x = true}"; "{x = true; _} : p"],
    {|let () = assert (f (p true) && h (g (p false)) = "t" && h (p false) = "y" && q {x = "a"; z = "b"} = "a")|};
    "a shared field of a record with an index",
    "type V : ∀n. V n = {size : Integer n}\ntype W = {size : String; w : String}\n\
     let f : ∀n. V n → Integer n = fun v -> v.size\nlet g = {size = 3}", ["(v : v).size"],
    "let () = assert (f g = 3)";
    "a field that an external type has",
    "external type E = \"{a : int; b : int}\"\ntype T = {a : Bool; c : Bool}\n\
     external let e : E = \"{a = 1; b = 2}\"\nlet f t = t.a\nlet g t = {t with a = True}", ["(t : t).a"],
    "let () = assert (f (g {a = false; c = true}))";
    "fields with the names of keywords",
    "type T = {val : Bool; to : Bool; method : Bool}\nlet f t = {t with to = t.val}\n\
     let g = fun {val; to; method = m} -> {method = to; val = m; to = val}",
    [{|{\#val : bool; \#to : bool; \#method : bool}|}; {|{t with \#to = t.\#val}|}],
    {|let () = assert ((f {\#val = true; \#to = false; \#method = false}).\#to)|};
    "a hidden type, and a constructor with the name of the record",
    hiding ^ "datatype T\ndatacons Obj : Bool ⟶ T\nlet f = fun {state; view; _} -> view state\n\
              let g x = {state = x; step = (fun y -> y); view = (fun y -> y)}\nlet h = function Obj x -> x\n\
              let u o = {o with step = (fun y -> y)}",
    ["| Obj : bool -> t"; "| Obj' :"],
    "let () = assert (f (u (g 'a')) = 'a' && h (Obj true))";
    "constructors that could get one name",
    "datatype T\ndatacons Obj : T\ntype Obj : ∀b. Obj = {state : b}\ntype Obj' : ∀b. Obj' = {left : b; right : b}\n\
     type Ex1 : ∀b. Ex1 = {other : b}\ndatatype Ph : type\ntype Ph_phantom : ∀b. Ph_phantom = {last : b}\n\
     external let n : Bool → ∃n. Integer n = \"fun _ -> 1\"\n\
     let f x = (Obj, {state = x}, {left = x; right = x}, {other = x}, {last = x}, n x)",
    ["| Obj : t"; "| Obj' :"; "| Obj'' :"; "| Ex1 : (*∀'b.*)'b"; "| Ex1' :"; "ph = Ph_phantom'"; "| Ph_phantom :"],
    "let () = ignore (f true)";
    "sequences, and names that the program takes from OCaml",
    "type Unit = {u : Bool}\nexternal type Flag = \"true | false\"\n\
     type P = {x : Bool; n : (); first : Bool; failwith : String}\n\
     external let log : String → () = \"fun _ -> ()\"\n\
     let f = {x = (log \"a\"; True); n = (); first = False; failwith = \"no\"}\n\
     let g p = {p with x = (log p.failwith; p.first); n = log \"b\"}\n\
     let h = function {x = True; n = (); first; _} -> first | {failwith} -> runtime_failure failwith",
    ["type unit = {u : bool}"; "n : Stdlib.Unit.t"; "x = (log p.failwith ; p.first)"; "(Stdlib.failwith failwith)"],
    "let () = match h (g f) with _ -> assert (Stdlib.Bool.not (h f)) | exception Failure s -> assert (s = \"no\")";
    "a fixed parameter", "type T : ∀a, b [a = Bool]. T (a, b) = {a : a; b : b}\nlet f t = t.a\nlet g b = {a = True; b}",
    ["| T :"], "let () = assert (f (g 1))";
    "two equal parameters", "type T : ∀a, b [a = b]. T (a, b) = {a : a}\nlet f t = t.a\nlet g a = {a}",
    ["| T :"], "let () = assert (f (g 1) = 1)";
    "a call of a field", "type T : ∀a, b. T (a, b) = {f : a → b; x : a}\nlet f r = r.f r.x", ["r.f r.x"],
    "let () = assert (f {f = succ; x = 1} = 2)";
    "access and update of a call",
    "type T = {a : Bool; b : Bool}\nexternal let t : Bool → T = \"fun a -> {a; b = a}\"\n\
     let f x = (t x).a\nlet g x = {(t x) with a = False}", ["(t x).a"; "{(t x) with a = false}"],
    "let () = assert (f true && (g true).b)";
    (* OCaml warns about an update that keeps no field. *)
    "an update of every field", "type T = {a : Bool}\nlet f t = {t with a = True}", ["let {a = _} = t in {a = true}"],
    "let () = assert ((f {a = false}).a)";
    "the record of an update is evaluated first, and once",
    "type T = {a : String; b : String}\n\
                  external let say : String → String = \"let log = ref [] in fun s -> if s = \\\"?\\\" then \
                  String.concat \\\"\\\" !log else (log := !log @ [s]; s)\"\n\
                  let make s = let u = say s in {a = s; b = s}\n\
                  let f x = {(make \"1\") with a = say \"2\"}\nlet g x = {(make \"3\") with a = say \"4\"; b = \"\"}",
    [], {|let () = ignore (f 0); assert (say "?" = "12"); ignore (g 0); assert (say "?" = "1234")|};
  ]

(* {2 Interfaces} *)

let interfaces =
  let with_files program interface f =
    with_export_dir ~prefix:"invargent_991_" (fun dir ->
        let path name = Filename.concat dir name in
        write_text_file (path "p.gadt") program;
        write_text_file (path "p.gadti") interface;
        f (fun mode -> run_invargent_cli [mode; "-no_ml"; path "p.gadt"])
          (fun () -> input_file (path "p.gadti"))) in
  let ends expected (status, out) =
    assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED expected) status in
  let program = vector ^ "type P = {x : Bool; y : String}\nlet f v = v.len\n" in
  let accepted label interface = label >:: (fun () ->
      with_files program interface (fun run written ->
          ends 0 (run "-verify");
          assert_equal ~printer:Fun.id interface (written ());
          let _, out as updated = run "-update" in
          ends 0 updated;
          assert_bool out (not (contains out "does not keep"));
          ends 0 (run "-verify"))) in
  let refused ?(program = program) label ours theirs = label >:: (fun () ->
      with_files program (ours ^ "\n") (fun run written ->
          let lines = Printf.sprintf "\n  interface: %s\n  program: %s" ours theirs in
          let _, out as verified = run "-verify" in
          ends 2 verified;
          assert_bool (out ^ lines) (contains out "declare type " && contains out lines);
          let _, out as updated = run "-update" in
          ends 0 updated;
          assert_bool out (contains out "does not keep" && contains out lines);
          assert_bool (written ()) (contains (written ()) "datatype P");
          ends 0 (run "-verify"))) in
  let p = "datatype P = {x : Bool; y : String}" in
  let vec = "datatype Vec : ∀a, n[0 ≤ n]. Vec (a, n) = {len : Integer n; data : List (a, n)}" in
  let sorts = "datatype S : ∀o, n, a, e[o = High ∧ n = 2 ∧ a = String ∧ e = ⊥]. S (o, n, a, e) = \
               {v : Integer 2; w : String}" in
  let sorted = "order Low <= High\nlattice IO\n\
                type S : ∀o, k, a, e [o = High ∧ k = 2 ∧ a = String ∧ e = ⊥]. S (o, k, a, e) = {v : Integer k; w : a}\n\
                type P = {x : Bool}\n" in
  [ accepted "as the program writes it" (list ^ vec ^ "\n" ^ p ^ "\nval f : ∀a, n. Vec (a, n) → Integer n\n");
    accepted "with the keyword type" "type P = {x : Bool; y : String}\n";
    accepted "with other names of variables"
      (list ^ "datatype Vec : ∀b, k [0 ≤ k]. Vec (b, k) = {len : Integer k; data : List (b, k)}\n");
    refused "another field name" "datatype P = {x : Bool; z : String}" p;
    refused "another order of the fields" "datatype P = {y : String; x : Bool}" p;
    refused "another type of a field" "datatype P = {x : Bool; y : Bool}" p;
    refused "without a field" "datatype P = {x : Bool}" p;
    refused "no record" "datatype P" p;
    refused "a record for a datatype" ~program:"datatype P\ndatacons P : Bool ⟶ P\n"
      "datatype P = {x : Bool}" "datatype P";
    "another field of an indexed record" >:: (fun () ->
        with_files program (list ^ "datatype Vec : ∀a, n[0 ≤ n]. Vec (a, n) = {size : Integer n; data : List (a, n)}\n")
          (fun run _ ->
             let _, out as verified = run "-verify" in
             ends 2 verified;
             assert_bool out (contains out ("program: " ^ vec))));
    (* Solving puts a term in the place of each variable. *)
    "solved parameters of each sort" >:: (fun () ->
        with_files sorted "" (fun run written ->
            ends 0 (run "-update");
            assert_bool (written ()) (contains
                (String.concat " " (List.filter (( <> ) "")
                   (String.split_on_char ' ' (String.map (function '\n' -> ' ' | c -> c) (written ())))))
                sorts);
            ends 0 (run "-verify");
            let _, out as updated = run "-update" in
            ends 0 updated;
            assert_bool out (not (contains out "does not keep"))));
  ]

(* {2 Holes} *)

let holes =
  let split label source patterns fills = label >:: fun () ->
      assert_available_split_cli ~run:true ~expected_patterns:patterns ~fills source in
  let withheld label source pattern = label >:: fun () ->
      let status, out, _, _ = run_hole_cli ~args:["-holes_json"] (source "let make b = {x = b}") in
      assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 1) status;
      assert_bool out (contains out "the source does not say that this is a P, so the pattern {x} would be \
                                     read as a Q; write the type first"
                       && contains out "\"replacement\": null");
      assert_available_split_cli ~run:true ~expected_patterns:[pattern] ~fills:["-> ?", "-> x"]
        (source "let make : Bool → P = fun b -> {x = b}") in
  let two = "type P = {x : Bool; y : Bool}\ntype T = {p : P; q : P}\n" in
  [
    split "the fields are the binders" (two ^ "let f : P → Bool = fun r -> match r with ?") ["{x; y}"] ["-> ?", "-> x"];
    split "a field whose name is taken"
      (two ^ "let x = True\nlet f : P → Bool = fun r -> match r with ?") ["{x = bool_1; y}"] ["-> ?", "-> bool_1"];
    split "a field named alone" (two ^ "let f : T → Bool = fun r -> match r with {p; _} -> ?[p]") ["{p = ({x; y} as p); _}"] ["-> ?", "-> x"];
    split "a field named alone after another" (two ^ "let f : T → Bool = fun r -> match r with {q; (* c *) p} -> ?[p]") ["{p = ({x; y} as p); q}"] ["-> ?", "-> x"];
    split "a field with its variable" (two ^ "let f : T → Bool = fun r -> match r with {p = p; _} -> ?[p]") ["{p = ({x; y} as p); _}"] ["-> ?", "-> x"];
    split "a function with cases" (two ^ "let f : P → Bool = function ?") ["{x; y}"] ["-> ?", "-> y"];
    (* Inference knows the type of [make b], but the parser does not. *)
    withheld "a split that would be read as another record" (fun make ->
        "type P = {x : Bool}\n" ^ make ^ "\ntype Q = {x : String}\n\
         let f : Bool → Bool = fun b -> match make b with ?") "{x}";
    withheld "a field split that would be read as another record" (fun make ->
        "type P = {x : Bool}\n" ^ make ^ "\ntype Q = {x : String}\n\
         let f : Bool → Bool = fun b -> match (make b, b) with (r, _) -> ?[r]") "(({x} as r), _)";
    (* The names of the kept fields cannot be written. *)
    "an update shows no name of its own" >:: (fun () ->
        let status, out, _, _ = run_hole_cli (two ^ "let f : T → T = fun t -> {t with p = {t.q with x = ?}}") in
        assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 1) status;
        assert_bool out (contains out "goal: Bool\n  t : T\n" && not (contains out "_q") && not (contains out "_y")));
    "holes are reported in the order of the source" >:: (fun () ->
        let status, out, _, _ = run_hole_cli
            "type T = {a : Bool; b : String}\nlet f : Bool → T = fun t -> {b = ?; a = ?}" in
        assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 1) status;
        let goals = List.filter (fun line -> contains line "goal: ") (String.split_on_char '\n' out) in
        assert_equal ~printer:(String.concat ";") ["  goal: String"; "  goal: Bool"] goals);
  ]

(* {2 Errors} *)

let update_note =
  let refused source expected absent () =
    let status, out = run_invargent_cli_on_source ["-no_ml"] source in
    assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 2) status;
    assert_bool out (not expected || contains out "Note: This update keeps the field len with its type. \
                                                   If that is the cause, replace it too.");
    assert_bool out (not absent || not (contains out "This update keeps")) in
  [
    "a kept field with the index" >::
    refused (vector ^ "let f x v = {v with data = LCons (x, v.data)}") true false;
    "no kept field depends on the new one" >::
    refused (points ^ "let f : P → P = fun r -> {r with y = r.x}") false true;
    "an error elsewhere" >::
    refused (vector ^ "let f x v = {v with len = v.len}\nlet g : Bool = \"a\"") false true;
  ]

(* The constraint links the kept field to the new one in either order. Inference takes
   half a minute to refuse the update, so the test asks for its note alone. *)
let linked_indices () =
  List.iter (fun constraints ->
      let program = InvarGenT.parse (Lexing.from_string
          ("type Pair : ∀n, k, i [" ^ constraints ^ "]. Pair (n, i) = {len : Integer n; size : Integer i}\n\
            let bump p = {p with size = p.size + 1}")) in
      match List.nth program (List.length program - 1) with
      | LetVal (_, _, Lam (_, [_, _, update], _), _, _) ->
        let note = pr_to_str Records.pr_notes (expr_loc update) in
        assert_bool note (contains note "This update keeps the field len")
      | _ -> assert_failure "no function")
    ["n = k ∧ k = i"; "k = i ∧ n = k"]

let field_note (label, source, place, note) = label >:: fun () ->
    let status, out = run_invargent_cli_on_source ["-no_ml"] source in
    assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 2) status;
    assert_bool out (contains out (place ^ ":\nNote: This is " ^ note ^ ".\n"))

let field_notes = List.map field_note [
    "the value in a construction", "type P = {x : Bool}\nlet a = {x = \"bad\"}", "line 2, characters 13-18",
    "the value of the field x of P, declared as Bool";
    "the value in an update", "type P = {x : Bool}\nlet a = fun p -> {p with x = \"bad\"}", "line 2, characters 29-34",
    "the value of the field x of P, declared as Bool";
    "a value by cases", "type P = {x : Bool}\nlet a b = {x = (match b with True -> \"s\" | False -> \"t\")}",
    "line 2, characters 16-55", "the value of the field x of P, declared as Bool";
    "a number outside an existential type", "type P = {k : ∃n [1 ≤ n]. Integer n}\nlet a = {k = 0}",
    "line 2, characters 13-14", "the value of the field k of P, declared as ∃n[1 ≤ n].Integer n";
    "a pattern", "type P = {x : String}\nlet a = fun {x = True} -> 1", "line 2, characters 17-21",
    "the field x of P, declared as String";
    "the inner one of two records", "type P = {x : Bool}\ntype R = {p : P}\nlet a = {p = {x = \"bad\"}}",
    "line 3, characters 18-23", "the value of the field x of P, declared as Bool";
  ]

(* A constraint of a record has notes of its own. *)
let constraint_notes () =
  let status, out = run_invargent_cli_on_source ["-no_ml"]
      "type T : ∀n [n ≤ 5]. T n = {a : Integer n}\nlet x = {a = 6}" in
  assert_equal ~msg:out ~printer:pr_process_status (Unix.WEXITED 2) status;
  assert_bool out (contains out "Note: The record declares this constraint here.")

(* A program prints as it is written. *)
let prints (source, expected) = source >:: fun () ->
    let printed = pr_to_str pr_program (InvarGenT.parse (Lexing.from_string (points ^ source))) in
    assert_bool printed (contains printed expected)

(* This pattern has to keep its wildcard: [r.x] would read a [Q]. *)
let prints_explicit_let () =
  let program = "let f r = let {x; y = _} = r in x" in
  let parsed = InvarGenT.parse (Lexing.from_string (points ^ program)) in
  let printed = pr_to_str pr_program [List.nth parsed (List.length parsed - 1)] in
  let type_of source = pr_to_str pr_typscheme (type_of_f (points ^ source)) in
  assert_equal ~msg:printed ~printer:Fun.id "P → Bool" (type_of program);
  assert_equal ~msg:printed ~printer:Fun.id "P → Bool" (type_of printed)

let tests = "Record" >::: [
    "as a constructor" >::: List.map as_constructor pairs;
    "refused as a constructor" >::: List.map refused_as_constructor refused_pairs;
    "random definitions" >:: random_pairs;
    "the record of a field" >::: resolutions;
    "refusals" >::: refusals;
    "a let rec that reads its own field" >:: recursive_value;
    "existential fields" >::: packed;
    "an existential field that is refused" >:: refused_package;
    "a call that no record holds" >:: call_without_record;
    "a kept package whose parameter changes" >:: kept_package;
    "export" >::: exports;
    "interfaces" >::: interfaces;
    "holes" >::: holes;
    "the note on an update" >::: update_note;
    "the note on an update with linked indices" >:: linked_indices;
    "the note on a field" >::: field_notes;
    "the notes on a constraint" >:: constraint_notes;
    "an explicit let prints with its wildcard" >:: prints_explicit_let;
    "printing" >::: List.map prints [
      "let f r = r.x", "fun r -> r.x";
      "let f r = {r with x = True; y = \"a\"}", "{r with x = True; y = \"a\"}";
      "let f = function {y = z; x = True; _} -> {y = z; x = False} | {y} -> {x = True; y}",
      "{x = True; y = z} -> {x = False; y = z}\n     | {y; _} -> {x = True; y}";
      (* Without its wildcard the pattern would be one of [Q]. *)
      "let f = fun {x; y = _} -> x", "fun {x; y = _} -> x"
    ];
  ]
