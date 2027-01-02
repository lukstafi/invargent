(** The OCaml export of each form of expression in each place for one (#1564).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2027
*)

open OUnit
open Defs
open Terms
open InvarGenTTest
open WhenGuardTest

(* [v] is a variable of the type that the place asks for. A form compares [n], and
   a place compares [m], so that no branch contradicts another. [say] prints its
   first argument and returns the second. Beside each text stands what it prints,
   in the order of the source, where [!] is an exception. *)
let forms = [
  "a variable", "v", "";
  "a call", {|say "1" v|}, "1";
  "let", {|let k = say "1" v in say "2" k|}, "12";
  "let rec", {|let rec g = fun k -> say "1" k in g v|}, "1";
  "match", {|match b with True -> say "1" v | False -> v|}, "1";
  "if", {|if say "1" b then say "2" v else v|}, "12";
  "if with one comparison", {|if say "1" n <= 3 then say "2" v else v|}, "12";
  "if with two comparisons", {|if say "1" n <= 3 && 0 <= say "2" n then say "3" v else v|}, "123";
  "if over a package", {|if (let k = eif say "1" b then 1 else 2 in second k n) <= 3 then say "2" v else v|}, "12";
  "if over an efunction",
  {|if (let g = efunction True -> 1 | False -> 2 in let k = g (say "1" b) in second k n) <= 3 then say "2" v else v|}, "12";
  "a sequence", {|say "1" (); say "2" v|}, "12";
  "a function", {|(fun k -> say "1" k) v|}, "1";
  "a function with clauses", {|(function k when say "1" b -> say "2" k | k -> k) v|}, "12";
  "assert num", {|assert num n ≤ n + 1; say "1" v|}, "1";
  "assert type", {|assert type n = n; say "1" v|}, "1";
  "a field", {|{field = say "1" v; other = ()}.field|}, "1";
  "an update", {|{{field = v; other = ()} with field = say "1" v}.field|}, "1";
  "runtime_failure", {|runtime_failure "v"|}, "!";
  "runtime_failure of a let", {|runtime_failure (let k = say "1" "v" in k)|}, "1!"]

type operand = Any | Number | Boolean | Text | Unit | Function

(* [$] is the operand. *)
let places = [
  "the body of a function", Any, "$", "$";
  "an argument", Any, {|say "a" $|}, "$a";
  "the argument of a function", Any, {|(fun k -> say "a" k) $|}, "$a";
  "the argument of a constructor", Any, {|match Box $ with Box k -> say "a" k|}, "$a";
  "a component of a tuple", Any, {|match ($, 0) with (k, _) -> say "a" k|}, "$a";
  "the last component of a tuple", Any, {|match (0, $) with (_, k) -> say "a" k|}, "$a";
  "a field", Any, {|{field = $; other = ()}.field|}, "$";
  "a field of an update", Any, {|{{field = v; other = ()} with field = $}.field|}, "$";
  "a let", Any, {|let k = $ in say "a" k|}, "$a";
  "the scope of a let", Any, {|let _ = say "a" v in $|}, "a$";
  "a let rec", Any, "let rec g = fun _ -> $ in g 0", "$";
  "the scope of a let rec", Any, "let rec g = fun k -> k in $", "$";
  "a match", Any, {|match $ with k when b -> say "a" k | k -> k|}, "$a";
  "a clause", Any, "match b with True -> $ | False -> v", "$";
  "the last clause", Any, "match b with False -> v | True -> $", "$";
  "then", Any, {|if say "a" m <= 3 then $ else v|}, "a$";
  "else", Any, {|if 3 <= say "a" m then v else $|}, "a$";
  "the end of a sequence", Any, {|say "a" (); $|}, "a$";
  "after an assertion", Any, "assert num n ≤ n + 1; $", "$";
  "the start of a sequence", Unit, {|$; say "a" v|}, "$a";
  "the middle of a sequence", Unit, {|say "a" (); $; say "b" v|}, "a$b";
  "a condition", Boolean, {|if $ then say "a" v else v|}, "$a";
  "a guard", Boolean, {|match m with _ when $ -> say "a" v | _ -> v|}, "$a";
  "the first guard", Boolean, {|match m with _ when $ && 0 <= say "a" m -> say "b" v | _ -> v|}, "$ab";
  "the last guard", Boolean, {|match m with _ when 0 <= say "a" m && $ -> say "b" v | _ -> v|}, "a$b";
  "a comparison", Number, {|if $ <= 3 then say "a" v else v|}, "$a";
  "the right of a comparison", Number, {|if 0 <= $ then say "a" v else v|}, "$a";
  "the first comparison", Number, {|if $ <= 3 && 0 <= say "a" m then say "b" v else v|}, "$ab";
  "the last comparison", Number, {|if 0 <= say "a" m && $ <= 3 then say "b" v else v|}, "a$b";
  "a comparison in a guard", Number, {|match m with _ when $ <= 3 && say "a" b -> say "b" v | _ -> v|}, "$ab";
  "a summand", Number, "$ + 0", "$";
  "the last summand", Number, "0 + $", "$";
  "a factor", Number, "1 * $", "$";
  "the message of a failure", Text, "runtime_failure $", "$!";
  "the head of a call", Function, "$ n", "$f"]

let preamble = {|let seen = Buffer.create 9
let say s x = Buffer.add_string seen s; x
let second _ n = n
let f x = say "f" x
let traced place expected run =
  Buffer.clear seen;
  (try run () with Failure message when message = "v" -> Buffer.add_string seen "!");
  if Buffer.contents seen <> expected then (
    prerr_endline (place ^ ": printed " ^ Buffer.contents seen ^ ", not " ^ expected);
    exit 1)|}

let declarations = {|external let say : ∀a. String → a → a = "say"
external let second : ∀k, n. Integer k → Integer n → Integer n = "second"
datatype Box : type
datacons Box : ∀a. a ⟶ Box a
type Pair : ∀a. Pair a = {field : a; other : ()}
|}

let of_type (name, operand) = name >:: fun () ->
    let value = match operand with
      | Any | Number -> "1" | Boolean -> "true" | Text -> {|"v"|} | Unit -> "()" | Function -> "f" in
    let programs = List.concat_map (fun (place, op, context, around) ->
        if op <> operand then [] else
          List.map (fun (form, text, printed) ->
              let printed = replace_all around ~sub:"$" ~by:printed in
              let printed = match String.index_opt printed '!' with
                | Some i -> String.sub printed 0 (i + 1)
                | None -> printed in
              Printf.sprintf "%s in %s" form place,
              replace_all context ~sub:"$" ~by:("(" ^ text ^ ")"), printed) forms) places in
    let source = String.concat "\n" (List.mapi (fun i (_, text, _) ->
        Printf.sprintf "let d%d = fun m n b v -> %s" i text) programs) in
    let run_suffix = String.concat "\n" (List.mapi (fun i (label, _, printed) ->
        Printf.sprintf "let () = traced %S %S (fun () -> ignore (d%d 1 1 true %s))" label printed i value)
        programs) in
    runs ~preamble (declarations ^ source) run_suffix ()

(* An [if] with one comparison is two clauses, and each has the condition, with
   one package for both copies. The search gives the parameters of the package to
   the result of one copy alone, so the export, which prints one copy, could name
   the type [_ ex1]. *)
let copied_condition () =
  let source = {|external let is_zero : ∀n. Integer n → Bool = "fun n -> n = 0"
external let second : ∀k, n. Integer k → Integer n → Integer n = "fun _ n -> n"
let f = fun u v ->
  if (let g = efunction True -> u | False -> u + 1 in let k = g (is_zero u) in second k 2) <= v
  then (fun z -> True) else (fun z -> False)
|} in
  let _, annot = inferred source in
  let text = compile_exported_ml ~pr_ml:OCaml.pr_ml_naming_types ~funtys:true ~lettys:true
      ~run_suffix:"let () = assert (f 0 2 () && not (f 0 1 ()))" annot in
  assert_bool text (contains text "bool -> (* k *) ex1")

(* With the parameters in the search for both copies, the guard was
   [1 ≤ k ∧ 1 ≤ n]. *)
let guard_around_a_copied_condition () =
  let _, annot = inferred {|external let second : ∀k, n. Integer k → Integer n → Integer n = "fun _ n -> n"
external let pos : ∀n[1 ≤ n]. Integer n → Bool = "fun _ -> true"
let f = fun u v ->
  if v <= (let k = eif True then v else v in second k u) then pos u else False
|} in
  let text = pr_to_str pr_signature annot in
  assert_bool text (contains text "val f : ∀k, n[1 ≤ n]. Integer k → Integer n → Bool")

(* The checker finds the witness for a call by its place, which both copies have,
   and looks up the pattern that the witness names. The parser rebuilds the
   patterns of an or-pattern's clause and of an expression with an alias, and
   an or-pattern's second clause has packages of its own. *)
let witness_in_a_copied_condition (clause, bound) =
  (if clause = "" then bound else clause ^ bound) >:: runs (Printf.sprintf {|lattice A
datatype Cap : lattice
external let make : Bool → ∃e. Cap e = "fun _ -> Obj.magic 0"
external let zero : ∀e, f[e ≤ f]. Cap e → Integer 0 = "fun _ -> 0"
external let second : ∀k, n. Integer k → Integer n → Integer n = "fun _ n -> n"
let f = fun b u v -> %s
  if (let g = efunction True -> make True | False -> make False in
      let %s = g b in second (zero k) u) <= v then True else False
|} clause bound) "let () = assert (f true 1 1 && not (f false 1 0))"

(* The export would otherwise end without a word about the type. *)
let declared_twice () =
  let _, annot = inferred {|external let pick : Int → ∃n. Integer n = "fun n -> n"|} in
  let package = List.filter (function ITypConstr (_, Extype _, _, _, _) -> true | _ -> false) annot in
  assert_equal ~printer:string_of_int 1 (List.length package);
  match pr_to_str (OCaml.pr_ml ~funtys:false ~lettys:false) (annot @ package) with
  | text -> assert_failure text
  | exception Report_toplevel (message, loc) ->
    assert_equal ~printer:Fun.id "The OCaml export got two declarations of the type Ex1" message;
    assert_bool "no location" (loc <> None)

let tests = "ExportForms" >::: [
    "each form in each place" >::: List.map of_type [
      "any type", Any; "a number", Number; "a Boolean", Boolean; "a string", Text;
      "unit", Unit; "a function", Function];
    "the packages of a copied condition" >:: copied_condition;
    "a guard around a copied condition" >:: guard_around_a_copied_condition;
    "a witness in a copied condition" >::: List.map witness_in_a_copied_condition [
      "", "k"; "", "(k as j)"; "match b with (True | False) -> ", "k"];
    "a type declared twice" >:: declared_twice]
