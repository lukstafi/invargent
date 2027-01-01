(** Boolean expressions in [when] clauses (#992): what they ask for, what their
    clause may not learn from them, and how their export runs.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2027
*)

open OUnit
open Defs
open Terms
open InvarGenTTest

let eq = "external let eq : ∀a. a → a → Bool = \"(=)\"\n"

let zero = {|external let is_zero : ∀n. Integer n → Bool = "(fun n -> n = 0)"
external let need_zero : Integer 0 → Bool = "(fun n -> assert (n = 0); true)"
|}

let positive = {|external let need_pos : ∀k [1 ≤ k]. Integer k → Bool = "(fun k -> assert (1 <= k); k > 5)"
|}

let inferred source =
  let sigs, annot = infer_source ~on_written_schemes:Contract.refuse source in
  Checker.check_program annot;
  sigs, annot

let has_type name expected source () =
  let sigs, _ = inferred source in
  assert_equal ~printer:Fun.id expected (pr_to_str pr_typscheme (List.assoc name sigs))

let accepts source () = ignore (inferred source)

let refuses source () =
  match infer_source ~on_written_schemes:Contract.refuse source with
  | _ -> assert_failure "inference accepted the program"
  | exception Report_toplevel (msg, _) ->
    assert_bool msg (contains msg "The written type of f is a contract")

(* With and without types in the export. *)
let runs ?preamble source run_suffix () =
  let _, annot = inferred source in
  List.iter (fun annotated ->
      ignore (compile_exported_ml ?preamble ~funtys:annotated ~lettys:annotated ~run_suffix annot))
    [false; true]

(* {2 A Boolean guard is no premise} *)

let zero_when guard = Printf.sprintf {|%slet rec f : ∀n. Integer n → Bool = function
  | x when %s -> need_zero x
  | _ -> False
|} zero guard

(* Two bounds tell the body that [x] is zero. [is_zero x] does not, wherever it
   stands beside them. *)
let premises =
  let sufficient = [
    "0 <= x && x <= 0";
    "is_zero x && 0 <= x && x <= 0";
    "0 <= x && is_zero x && x <= 0";
    "0 <= x && x <= 0 && is_zero x"]
  and insufficient = [
    "is_zero x";
    "is_zero x && is_zero x";
    "is_zero x && 0 <= x";
    "0 <= x && is_zero x";
    "is_zero x && x <= 0";
    "x <= 0 && is_zero x"] in
  List.concat_map (fun guard ->
      let source = zero_when guard in
      [guard >:: accepts source;
       guard ^ ", checker" >:: CheckerTest.accepts_annotated source]) sufficient
  @ List.concat_map (fun guard ->
      let source = zero_when guard in
      [guard >:: refuses source;
       guard ^ ", checker" >:: CheckerTest.refutes_annotated source "= 0 does not follow"])
    insufficient
  @ ["an inferred type asks the caller" >:: has_type "f" "Integer 0 → Bool"
       (zero ^ "let f = function x when is_zero x -> need_zero x | _ -> False")]

(* Inference gives a definition one type whether or not a Boolean expression that
   asks for nothing stands beside its comparisons. *)
let random_guards () =
  let rnd = Random.State.make [| 992 |] in
  let pick choices = List.nth choices (Random.State.int rnd (List.length choices)) in
  let comparison () =
    let bound = pick ["v"; "v"; "0"; "1"; "3"; "v + 1"] in
    if Random.State.bool rnd then "y <= " ^ bound else bound ^ " <= y" in
  let clause () =
    let comparisons = List.init (1 + Random.State.int rnd 3) (fun _ -> comparison ()) in
    let body = pick ["need_pos y"; "need_pos v"; "below y v"; "below v y"; "True"; "assert false"] in
    let at = Random.State.int rnd (List.length comparisons + 1) in
    let text guards = "y when " ^ String.concat " && " guards ^ " -> " ^ body in
    text comparisons,
    text (List.concat (List.mapi (fun i c ->
        if i = at then ["ready"; c] else [c]) comparisons)
          @ if at = List.length comparisons then ["ready"] else []) in
  let result source =
    match infer_source source with
    | sigs, annot ->
      Checker.check_program annot;
      Some (pr_to_str pr_typscheme (List.assoc "f" sigs))
    | exception Report_toplevel _ | exception Contradiction _ | exception NoAnswer _ -> None in
  let typed = ref 0 in
  for _ = 1 to 40 do
    let clauses = List.init (1 + Random.State.int rnd 2) (fun _ -> clause ()) in
    let program cls = positive
      ^ "external let below : ∀i, j [i ≤ j]. Integer i → Integer j → Bool = \"(<=)\"\n\
         external let ready : Bool = \"true\"\n\
         let f = fun u v -> match u with "
      ^ String.concat " | " cls ^ " | _ -> True" in
    let comparisons = program (List.map fst clauses) in
    let expected = result comparisons in
    if expected <> None then incr typed;
    assert_equal ~msg:comparisons ~printer:(Option.value ~default:"refused")
      expected (result (program (List.map snd clauses)))
  done;
  assert_bool (string_of_int !typed) (!typed >= 20)

(* The search reads the bounds of an assertion from its comparisons. *)
let search_bounds () =
  let source = input_file (example_path "state_dependent_interval" ^ ".gadt") in
  let run source = pr_to_str pr_typscheme (List.assoc "run" (fst (inferred source))) in
  assert_equal ~printer:Fun.id (run source)
    (run (replace_once ~sub:"when 2 <= r && r <= 4" ~by:"when True && 2 <= r && True && r <= 4" source))

(* {2 A guard is checked like any other expression} *)

let calls =
  let source scheme clause = Printf.sprintf {|%slet rec f : %s = function
  | %s -> True
  | _ -> False
|} positive scheme clause in
  let any = "∀k. Integer k → Bool" in
  let both label accepted source = [
    label >:: (if accepted then accepts source else refuses source);
    label ^ ", checker" >::
    if accepted then CheckerTest.accepts_annotated source
    else CheckerTest.refutes_annotated source "requirement of need_pos"] in
  let boxed = {|datatype Box : int
datacons Box : ∀k [1 ≤ k]. Integer k ⟶ Box k
|} in
  both "a call that can fail" false (source any "x when need_pos x")
  @ both "the precondition of the function" true
    (source "∀k [1 ≤ k]. Integer k → Bool" "x when need_pos x")
  @ both "the facts of the pattern" true
    (boxed ^ source "∀k. Box k → Bool" "Box x when need_pos x")
  (* As in the operands of a later comparison. *)
  @ both "a comparison before the call" false (source any "x when 1 <= x && need_pos x")
  @ both "a comparison after the call" false (source any "x when need_pos x && 1 <= x")
  @ ["an inferred precondition" >:: has_type "f" "∀n[1 ≤ n]. Integer n → Bool"
       (positive ^ "let f = function x when need_pos x -> True | _ -> False");
     "an integer" >:: (fun () ->
         assert_cli_blames ~span:"line 1, characters 24-25"
           ~text:"Contradiction in type: Type mismatch"
           "let f = function x when 1 -> True | _ -> False")]

(* The guard alone, or the body alone, asks for a [Cap] above [A]. Inference has
   to give the checker such an index for [MkC]. The guard [b] is no premise, so
   it does not excuse the body. *)
let witness arm () =
  let items, uses = CheckerTest.attach_solved_index_witnesses (CheckerTest.annotated ({|
lattice A, B
datatype Cap : lattice
datacons MkC : ∀e. Cap e
external let above : ∀e [A ≤ e]. Cap e → Bool = "fun _ -> true"
let rec f : Bool → Bool = fun b ->
  let x = MkC in
  match b with |} ^ arm ^ {| | _ -> False
|})) in
  assert_equal ~printer:string_of_int 1
    (List.length (List.filter (fun ((k, _), _) -> k = "MkC") uses));
  Checker.check_program items

(* {2 The export} *)

(* [say] records that it was called. *)
let log = {|external let say : String → Bool → Bool = "(fun s b -> print_endline s; b)"
|}

let exports = [
  "a call of an equality" >::
  runs (eq ^ {|let same = fun x b -> match x with y when eq y b -> "same" | _ -> "other"|})
    {|let () = assert (same 1 1 = "same" && same 1 2 = "other" && same "a" "a" = "same")|};
  "beside comparisons" >::
  runs (eq ^ {|let f = fun b x -> match x with
  | y when 1 <= y && eq b True && y <= 5 -> "in"
  | y when eq b True && y <= 0 -> "low"
  | _ -> "no"|})
    {|let () = List.iter (fun (b, x, s) -> assert (f b x = s))
  [true, 0, "low"; true, 1, "in"; true, 5, "in"; true, 6, "no"; false, 1, "no"; false, 0, "no"]|};
  (* Without parentheses the [let] would take in the next guard, and its [k]
     would hide the parameter. *)
  "a let in a guard" >::
  runs (eq ^ {|let f = fun k -> match k with
  | _ when (let k = 0 in k) <= 0 && k <= 5 -> "a"
  | _ when (let k = 9 in eq k 9) && k <= 8 -> "b"
  | _ when 0 <= (let k = 1 in k) && k <= 11 -> "c"
  | _ -> "d"|})
    {|let () = assert (List.map f [5; 8; 11; 12] = ["a"; "b"; "c"; "d"])|};
  (* Exported as an [if], whose first branch is the one for [True]. *)
  "a match on False first" >::
  runs {|let f = fun b -> match b with False -> "no" | True -> "yes"
let g = fun b -> match b with
  | _ when (match b with False -> True | True -> False) -> "no"
  | _ -> "yes"|}
    {|let () = assert (List.map f [false; true] = ["no"; "yes"] && List.map g [false; true] = ["no"; "yes"])|};
  "a match and an if in a guard" >::
  runs {|let f = fun a b -> match a with
  | _ when (match a with True -> b | False -> False) && (if b then a else False) -> "both"
  | _ when if a then True else b -> "one"
  | _ -> "none"|}
    {|let () = assert (f true true = "both" && f true false = "one" && f false true = "one"
  && f false false = "none")|};
]

(* What [print_endline] prints goes to [seen]. *)
let trace = {|let seen = Buffer.create 9
let print_endline s = Buffer.add_string seen s|}

(* The guards run from the left, each once, up to the first that fails. *)
let order_of_evaluation () =
  let _, annot = inferred (log ^ {|let f = fun a b n -> match a with
  | _ when say "1" a && n <= 3 && say "2" b -> "x"
  | _ when say "3" b -> "y"
  | _ -> "z"|}) in
  ignore (compile_exported_ml ~preamble:trace ~run_suffix:{|let () = List.iter (fun (a, b, n, s, calls) ->
    Buffer.clear seen; assert (f a b n = s); assert (Buffer.contents seen = calls))
  [true, true, 3, "x", "12"; true, true, 4, "y", "13"; true, false, 3, "z", "123";
   false, true, 3, "y", "13"; false, false, 3, "z", "13"]|} annot)

(* What [call] has to print, as a line of OCaml after the export. *)
let traced (call, printed) = Printf.sprintf
    "let () = Buffer.clear seen; ignore (%s); assert (Buffer.contents seen = %S)" call printed

(* An [if] evaluates its comparison once. Two clauses with opposite comparisons
   evaluate both (#1558). Each case gives what a call for the first branch and a
   call for the second print: [!] for each operand evaluated, and the branch. *)
let opposite_comparisons =
  let count = {|external let count : ∀n. Integer n → Integer n = "fun n -> print_endline \"!\"; n"
|} in
  let prints label source calls = label >:: runs ~preamble:trace source
      (String.concat "\n" (List.map traced calls)) in
  let case label body low high =
    prints label (log ^ count ^ "let f = fun x -> " ^ body) ["f 3", low; "f 7", high] in
  let low = {|say "low" True|} and high = {|say "high" True|} in
  let clauses keyword first second = Printf.sprintf "%s () with _ when %s -> %s | _ when %s -> %s"
      keyword first low second high
  and conditional keyword = Printf.sprintf "%s count x <= 3 then %s else %s" keyword low high in [
    case "clauses of a match" (clauses "match" "count x <= 3" "3 + 1 <= count x") "!low" "!!high";
    case "clauses of an ematch" (clauses "ematch" "count x <= 3" "3 + 1 <= count x") "!low" "!!high";
    case "clauses, the first with another comparison"
      (clauses "match" "count x <= 3 && 0 <= count x" "3 + 1 <= count x") "!!low" "!!high";
    case "clauses, the second with another comparison"
      (clauses "match" "count x <= 3" "3 + 1 <= count x && 0 <= count x") "!low" "!!!high";
    case "if" (conditional "if") "!low" "!high";
    case "eif" (conditional "eif") "!low" "!high";
    (* Each alternative has a copy of the [if]. *)
    case "an if under an or-pattern"
      ("let g = fun b -> match b with (True | False) -> " ^ conditional "if" ^ " in g True")
      "!low" "!high";
    (* Inference names the function in the condition, with another name in each
       copy of the comparison. *)
    prints "an if whose condition has a function with a name of its own"
      (let value = "(let t = (match state with A -> 0 | B -> 1) in obs t)" in
       log ^ (input_file (example_path "observed_coordinate" ^ ".gadt")
              |> replace_once ~sub:{|"fun n -> n"|} ~by:{|"fun n -> print_endline \"!\"; n"|}
              |> replace_once ~sub:value
                ~by:(Printf.sprintf {|let _ = say (if %s <= 0 then "low" else "high") True in %s|}
                       value value)))
      ["run A Z", "!low!"; "run B Z", "!high!"];
    (* Without positions, the [1] of the source would have the location that
       marks the [1] of an [if]. *)
    "a source without positions" >:: (fun () ->
        reset_state ();
        match InvarGenT.parse (Lexing.from_string ~with_positions:false
            {|let f = fun x -> match () with _ when x <= 3 -> "low" | _ when 8 + 1 <= x -> "high"|}) with
        | exception Invalid_argument _ -> ()
        | program ->
          let _, annot = infer_program program in
          assert_failure (pr_to_str (OCaml.pr_ml ~funtys:false ~lettys:false) annot));
  ]

(* An [if] runs its comparisons from the left, each once, up to the first that is
   false (#1563). A later one can raise an exception or run forever, so the order
   decides whether the program has a result. *)

let marks = {|external let mark : ∀n. String → Integer n → Integer n = "fun s n -> print_endline s; n"
external let bad : ∀n. Integer n → Integer n = "fun _ -> failwith \"evaluated\""
external let tick : ∀n. Integer n → Integer n = "let fuel = ref 1000 in fun n -> decr fuel; if !fuel = 0 then failwith \"no end\"; n"
let rec spin : ∀n. Integer n → Integer n = fun n -> spin (tick n)
|}

(* [calls] has arguments of [f], with what the call prints. *)
let prints body calls = runs ~preamble:trace (marks ^ log ^ "let f = fun x y -> " ^ body)
    (String.concat "\n" (List.map (fun (args, printed) -> traced ("f " ^ args, printed)) calls))

let conditions =
  let arms = {| then say "L" True else say "H" True|}
  and functions = {| then (fun z -> say "L" True) else (fun z -> say "H" True)) 0|} in
  let two = {|mark "a" x <= 3 && 0 <= mark "b" y|} in
  let two_calls = ["7 0", "aH"; "3 (-1)", "abH"; "3 0", "abL"] in
  List.map (fun (label, body, calls) -> label >:: prints body calls) [
    "if", "if " ^ two ^ arms, two_calls;
    "eif", "eif " ^ two ^ arms, two_calls;
    "three comparisons", {|if mark "a" x <= 3 && 0 <= mark "b" y && mark "c" y <= 5|} ^ arms,
    ["7 9", "aH"; "3 (-1)", "abH"; "3 9", "abcH"; "3 0", "abcL"];
    "a later comparison that fails", "if x <= 3 && 0 <= bad y" ^ arms, ["7 0", "H"];
    "a later comparison that does not end", "if x <= 3 && 0 <= spin y" ^ arms, ["7 0", "H"];
    "if in a guard", {|match () with
  | _ when (if |} ^ two ^ {| then False else True) && mark "c" x <= 9 -> say "L" True
  | _ -> say "H" True|}, ["7 0", "acL"; "3 0", "abH"; "11 0", "acH"];
    "applied, one comparison", {|(if mark "a" x <= 3|} ^ functions, ["3 0", "aL"; "7 0", "aH"];
    "applied, two comparisons", "(if " ^ two ^ functions, two_calls;
    "applied to two arguments", {|(if mark "a" x <= 3
  then (fun z t -> say "L" True) else (fun z t -> say "H" True)) 0 1|}, ["3 0", "aL"; "7 0", "aH"];
    "applied, a Boolean condition", {|(if say "a" (say "b" True)|} ^ functions, ["3 0", "baL"];
    "applied match", "(match x with _ when " ^ two ^ {| -> (fun z -> say "L" True)
  | _ -> (fun z -> say "H" True)) 0|}, two_calls;
    "applied function", "(function _ when " ^ two ^ {| -> (fun z -> say "L" True)
  | _ -> (fun z -> say "H" True)) x 0|}, two_calls;
    (* On [()], these two print as an [if], and the third as two clauses. *)
    "applied match on ()", "(match () with _ when " ^ two ^ {| -> (fun z -> say "L" True)
  | _ -> (fun z -> say "H" True)) 0|}, two_calls;
    "applied function on ()", "(function _ when " ^ two ^ {| -> (fun z -> say "L" True)
  | _ -> (fun z -> say "H" True)) () 0|}, two_calls;
    "applied match on (), opposite comparisons", {|(match () with
  | _ when mark "a" x <= 3 -> (fun z -> say "L" True)
  | _ when 3 + 1 <= mark "b" x -> (fun z -> say "H" True)) 0|}, ["3 0", "aL"; "7 0", "abH"]]

(* OCaml needs the type of each function here, which the last text of the export
   states. *)
let applied_with_a_type_match () =
  with_export_dir (fun dir ->
      let path ext = Filename.concat dir ("p" ^ ext) in
      write_text_file (path ".gadt") (marks ^ {|datatype T : type
datacons TI : T Int
datacons TB : T Bool
external let inc : Int → Int = "fun n -> n + 1"
let f : ∀a, n. T a → Integer n → a → a = fun t x v ->
  (if mark "a" x <= 3 then (fun w -> match t with TI -> inc w | TB -> False) else (fun w -> w)) v|});
      let status, out, _ = run_cli ~streams:Merged [path ".gadt"] in
      assert_equal ~msg:out (Unix.WEXITED 0) status;
      let export = input_file (path ".ml") in
      assert_equal ~msg:export ~printer:string_of_int 1
        (List.length (List.filter (fun line -> contains line {|mark ("a")|})
                        (String.split_on_char '\n' export))))

(* Nested conditions of random shape against a model of what they print. A path
   compares each argument at most once, so every branch can be reached. *)
let random_conditions () =
  let rnd = Random.State.make [| 1563 |] in
  let names = ["a"; "b"; "c"; "d"; "e"] in
  let marks_drawn = ref 0 in
  let fresh prefix = incr marks_drawn; prefix ^ string_of_int !marks_drawn ^ " " in
  let shuffled l = List.map snd (List.sort compare (List.map (fun x -> Random.State.bits rnd, x) l)) in
  let rec condition ~top names =
    let leaf () = let m = fresh "r" in Printf.sprintf "say %S True" m, fun _ -> [m] in
    let count = min (List.length names) (1 + Random.State.int rnd 3) in
    if count = 0 || not top && Random.State.int rnd 3 = 0 then leaf () else
      let names = shuffled names in
      let compared = List.filteri (fun i _ -> i < count) names
      and others = List.filteri (fun i _ -> i >= count) names in
      let parts = List.map (fun x ->
          let m = fresh x and bound = Random.State.int rnd 10 in
          if Random.State.bool rnd
          then Printf.sprintf "mark %S %s <= %d" m x bound, (m, fun env -> List.assoc x env <= bound)
          else Printf.sprintf "%d <= mark %S %s" bound m x, (m, fun env -> bound <= List.assoc x env))
          compared in
      let yes, yes_prints = condition ~top:false others in
      let no, no_prints = condition ~top:false others in
      let guards = String.concat " && " (List.map fst parts) in
      let text = match Random.State.int rnd 3 with
        | 0 -> Printf.sprintf "((if %s then (fun z -> %s) else (fun z -> %s)) 0)" guards yes no
        | 1 when top -> Printf.sprintf "(eif %s then %s else %s)" guards yes no
        | _ -> Printf.sprintf "(if %s then %s else %s)" guards yes no in
      text, fun env ->
        let rec run = function
          | [] -> yes_prints env
          | (m, holds) :: rest -> m :: if holds env then run rest else no_prints env in
        run (List.map snd parts) in
  let drawn = List.init 20 (fun i ->
      let body, prints = condition ~top:true names in
      Printf.sprintf "let f%d = fun %s -> %s" i (String.concat " " names) body,
      List.init 12 (fun _ ->
          let env = List.map (fun x -> x, Random.State.int rnd 11) names in
          traced (Printf.sprintf "f%d %s" i
                    (String.concat " " (List.map (fun (_, v) -> string_of_int v) env)),
                  String.concat "" (prints env)))) in
  runs ~preamble:trace (marks ^ log ^ String.concat "\n" (List.map fst drawn))
    (String.concat "\n" (List.concat_map snd drawn)) ()

(* {2 The clauses after a guarded one} *)

(* A clause with a guard leaves those after it in place, also where the guard
   always holds. *)
let later_clauses () =
  reset_state ();
  let clauses source =
    match Parser.program Lexer.token (Lexing.from_string source) with
    | [LetVal (_, _, Lam (_, cls, _), _, _)] -> List.map catches_all cls
    | _ -> assert_failure source in
  assert_equal ~printer:(fun l -> String.concat " " (List.map string_of_bool l))
    [false; false; false; true]
    (clauses {|let f = function x when True -> "a" | _ when 0 <= 1 -> "b"
  | _ when True && 0 <= 1 -> "c" | _ -> "d"|})

(* So their bodies are checked. *)
let later_body = has_type "f" "∀n[1 ≤ n]. Integer n → Bool"
    (positive ^ "let f = function x when True -> True | y -> need_pos y")

let asserted =
  let source scheme clause = Printf.sprintf
      "%slet rec f : %s = function %s -> assert false | _ -> True" zero scheme clause in
  let any = "∀n. Integer n → Bool" and negative = "∀n [n + 1 ≤ 0]. Integer n → Bool" in
  let mixed = "x when 0 <= x && is_zero x" in [
    "the comparison refutes it" >:: accepts (source negative mixed);
    "the comparison refutes it, checker" >:: CheckerTest.accepts_annotated (source negative mixed);
    "the comparison gives the precondition" >::
    has_type "f" "∀n[n + 1 ≤ 0]. Integer n → Bool"
      (zero ^ "let f = function " ^ mixed ^ " -> assert false | _ -> True");
    (* Inference refutes the comparison with what it knows of an opened package. *)
    "the comparison with an opened package" >:: (fun () ->
        let root = "external let root : ∀n. Integer n → ∃k [0 ≤ k]. Integer k = \"fun n -> abs n\"\n" in
        List.iter (fun guard ->
            has_type "f" "∀k, n[n + 1 ≤ 0]. Integer k → Integer n → Bool"
              (zero ^ root ^ "let f = fun u v -> let y = root u in match y with x when "
               ^ guard ^ " -> assert false | _ -> True") ())
          ["y <= v"; "y <= v && is_zero x"; "is_zero x && y <= v"]);
    "nothing refutes it" >:: refuses (source any mixed);
    "nothing refutes it, checker" >::
    CheckerTest.refutes_annotated (source any mixed) "assert false";
    "a Boolean alone" >:: (fun () ->
        assert_cli_blames ~span:"line 3, characters 37-49"
          ~text:"No answer in type: assert false is reachable"
          (zero ^ "let f = function x when is_zero x -> assert false | _ -> True"))]

(* {2 Holes} *)

let callbacks = {|external let positive : ∀n[0 ≤ n]. Integer n → Bool = "fun _ -> true"
|}

let hole_reports =
  let report label source expected = label >:: fun () ->
      assert_hole_report (callbacks ^ source ^ "\n") expected in [
    (* The guard after it does not hide what this one asks. *)
    report "in the first of two guards"
      "let f = fun u -> match (fun cb x -> cb x) with k when k (fun z -> positive z) ? && u <= 10 -> True | _ -> False"
      {|File "<src>", line 2, characters 78-79:
Hole in f : ∀n. Integer n → Bool
  goal: Integer i
  requires: 0 ≤ i
  u : Integer n
  k : (Integer i → Bool) → Integer i → Bool
  in scope:
    positive : ∀n[0 ≤ n]. Integer n → Bool
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|};
    report "after a Boolean guard"
      "let f = fun u -> match (fun cb x -> cb x) with k when positive u && k (fun z -> positive z) ? -> True | _ -> False"
      {|File "<src>", line 2, characters 92-93:
Hole in f : ∀n[0 ≤ n]. Integer n → Bool
  goal: Integer i
  given: 0 ≤ n
  requires: 0 ≤ i
  u : Integer n
  k : (Integer i → Bool) → Integer i → Bool
  in scope:
    positive : ∀n[0 ≤ n]. Integer n → Bool
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|};
    (* The guard could not use the comparison, so it is no fact here. *)
    report "after a comparison"
      "let f = fun u -> match (fun cb x -> cb x) with k when u <= 10 && k (fun z -> positive z) ? -> True | _ -> False"
      {|File "<src>", line 2, characters 89-90:
Hole in f : ∀n. Integer n → Bool
  goal: Integer i
  requires: 0 ≤ i
  u : Integer n
  k : (Integer i → Bool) → Integer i → Bool
  in scope:
    positive : ∀n[0 ≤ n]. Integer n → Bool
InvarGenT: 1 typed hole; the program is incomplete, so it was not checked and no file was written.
|};
    (* No guard may use [0 <= u], so the split leaves the arm for [Negative]
       open. Filled in, the edit has to type. *)
    "a split after a comparison" >:: (fun () ->
        List.iter (fun (guard, number) ->
            let source = {|datatype Signed : int
datacons Negative : ∀n [n + 1 ≤ 0]. Signed n
datacons Other : ∀n [0 ≤ n]. Signed n
let f : ∀n. Signed n → Integer n → Bool = fun s u ->
  match u with x when |} ^ guard ^ {| -> True | _ -> False
|} in
            let _, _, arms, _, spliced = decode_and_splice_split_cli source in
            assert_equal ~msg:guard ~printer:(fun l -> String.concat " " (List.map string_of_bool l))
              [false; false] (List.map snd arms);
            accepts (replace_all spliced ~sub:"?" ~by:(if number then "1" else "True")) ())
          ["0 <= u && (match s with ?)", false;
           "0 <= u && (match s with ?) <= 1", true;
           "0 <= u && True && (match s with ?) <= 1", true;
           "0 <= u && True && (match (s, ()) with (t, _) -> ?[t]) <= 1", true]);
    (* Only a bare [when ?] asks for a guard. *)
    "a parenthesised hole" >:: (fun () ->
        let reported guard =
          let _, out, _, _ = run_hole_cli
              ("let f = fun x -> match x with True when " ^ guard ^ " -> True | _ -> False\n") in
          contains out "guard (when):", contains out "goal: Bool" in
        List.iter (fun (guard, expected) ->
            assert_equal ~msg:guard expected (reported guard))
          ["?", (true, true); "(?)", (false, true); "? && True", (false, true)])]

(* {2 Printing} *)

let printed source () =
  let parse text = Parser.program Lexer.token (Lexing.from_string text) in
  reset_state ();
  let clauses = function
    | [LetVal (_, _, Lam (_, cls, _), _, _)] -> cls
    | _ -> assert_failure source in
  (* A guard that takes in the next one shows in their number. *)
  let guards program = List.concat_map (fun (_, guards, _) ->
      (if guard_hole_of_guards guards = None then "guards" else "a guard hole")
      :: List.map (fun guard ->
          String.concat " <= " (List.map (pr_to_str pr_uexpr) (guard_operands [guard])))
        guards) (clauses program) in
  let program = parse source in
  let text = pr_to_str pr_program program in
  assert_equal ~msg:text ~printer:(String.concat " && ") (guards program) (guards (parse text))

(* {2 The comparison with the source} *)

let changed_guards =
  let source = zero ^ {|let rec f = function x when is_zero x && 0 <= x && is_zero x -> "a" | _ -> "b"|} in
  let guard = "the guard of this clause is not the one in the source" in
  List.map (fun (label, change) -> label >:: fun () ->
      let program, annot = SameProgramTest.inferred source in
      ignore (SameProgram.check program annot);
      SameProgramTest.assert_refused ~what:guard ~source program
        ~at:{|x when is_zero x && 0 <= x && is_zero x -> "a"|}
        (label, SameProgramTest.with_clauses 0 (function
             | (p, guards, e) :: cls -> (p, change guards, e) :: cls
             | [] -> assert false) annot)) [
    "a lost Boolean guard", List.tl;
    "another order", (function [a; b; c] -> [b; a; c] | _ -> assert false);
    "a comparison in place of a Boolean", List.map (function
        | Guard_bool e -> Guard_leq (e, e) | guard -> guard);
    "a Boolean in place of a comparison", List.map (function
        | Guard_leq (e, _) -> Guard_bool e | guard -> guard)]

let tests = "WhenGuard" >::: [
    "a Boolean guard is no premise" >::: premises;
    "random guards" >:: random_guards;
    "the bounds that guide the search" >:: search_bounds;
    "a guard is checked like any other expression" >::: calls;
    "an index that only a guard asks for" >:: witness "True when above x -> True";
    "an index that only the body asks for" >:: witness "True when b -> above x";
    "export" >::: exports;
    "the order of evaluation" >:: order_of_evaluation;
    "opposite comparisons" >::: opposite_comparisons;
    "the conditions of an if" >::: conditions;
    "an applied if whose branches match on a type" >:: applied_with_a_type_match;
    "random conditions" >:: random_conditions;
    "which clauses catch everything" >:: later_clauses;
    "a clause after a guard that holds" >:: later_body;
    "a guarded assertion" >::: asserted;
    "holes" >::: hole_reports;
    "the comparison with the source" >::: changed_guards;
    "printing" >::: List.map (fun guard ->
        guard >:: printed ("let f = function x when " ^ guard ^ " -> True | _ -> False")) [
      "eq x True";
      "(let y = x in y) && x";
      "1 <= (let y = 2 in y) && x && (let y = 2 in y) <= 3";
      "(match x with True -> True | False -> False) && x";
      "(if x then x else True) && (if 1 <= 2 then x else True)";
      "(assert num 1 <= 2; x) && x";
      "(?)"; "?"; "(?) && x"; "x && ? <= 1"]
  ]
