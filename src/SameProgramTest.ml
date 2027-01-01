(** The comparison of the annotated program with the parsed one (#1475).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2026
*)

open OUnit
open Defs
open Terms
open InvarGenTTest

(* The parsed program, and what inference makes of it. [infer_program] compares
   the two, so a program that this returns is one that the comparison accepts. *)
let inferred ?check source =
  Terms.reset_state ();
  Infer.reset_state ();
  let program = InvarGenT.parse (Lexing.from_string source) in
  let _, annot = infer_program ?check program in
  program, annot

let map_item f = function
  | ILetRecVal (d, x, e, sch, tests, ch, prov, loc) ->
    ILetRecVal (d, x, f e, sch, List.map f tests, ch, prov, loc)
  | ILetVal (d, p, e, sch, schs, ch, prov, loc) ->
    ILetVal (d, p, f e, sch, schs, ch, prov, loc)
  | item -> item

(* [f] applied to every expression, inner ones first. *)
let everywhere f =
  let rec visit e = f (map_subexprs visit e) in
  List.map (map_item visit)

(* The program with the clauses of its [n]-th function changed by [change]. *)
let with_clauses n change annot =
  let seen = ref (-1) in
  everywhere (function
      | Lam (ann, cls, loc) ->
        incr seen;
        Lam (ann, (if !seen = n then change cls else cls), loc)
      | e -> e) annot

let clause_counts annot =
  let counts = ref [] in
  ignore (everywhere (function
      | Lam (_, cls, _) as e -> counts := List.length cls :: !counts; e
      | e -> e) annot);
  List.rev !counts

let replace i y = List.mapi (fun j x -> if i = j then y else x)

(* Every program with one clause lost, repeated in the place of the next one or
   after itself, or exchanged with the next one. *)
let damaged annot =
  List.concat (List.mapi (fun n count ->
      let change what i f =
        Printf.sprintf "clause %d of function %d %s" (i + 1) (n + 1) what,
        with_clauses n f annot in
      List.concat (List.init count (fun i ->
          change "lost" i (List.filteri (fun j _ -> i <> j))
          :: change "added again" i (fun cls ->
              List.concat (List.mapi (fun j cl -> if i = j then [cl; cl] else [cl]) cls))
          :: if i = count - 1 then [] else [
              change "in the place of the next" i (fun cls ->
                  replace (i + 1) (List.nth cls i) cls);
              change "exchanged with the next" i (fun cls ->
                  let a = List.nth cls i and b = List.nth cls (i + 1) in
                  replace i b (replace (i + 1) a cls))])))
      (clause_counts annot))

let expressions annot =
  let count = ref 0 in
  ignore (everywhere (fun e -> incr count; e) annot);
  !count

(* Every program with one expression replaced, or with another name, number,
   string or constructor in it. *)
let changed_expressions annot =
  let loc = dummy_loc in
  let other = String ("another expression", loc) in
  let part = function
    | Var (x, l) -> Var (x ^ "'", l)
    | Arith (Num i, l) -> Arith (Num (i + 1), l)
    | String (s, l) -> String (s ^ "'", l)
    | Arith (NumCoef (i, e), l) -> Arith (NumCoef (i + 1, e), l)
    | Cons (CNam k, es, l) -> Cons (CNam (k ^ "'"), es, l)
    | Letrec (d, sch, x, f, e, l) -> Letrec (d, sch, x ^ "'", f, e, l)
    | Letin (d, p, f, e, l) -> Letin (d, PVar ("another", loc), f, e, l)
    | _ -> other in
  let at n change =
    let seen = ref (-1) in
    everywhere (fun e -> incr seen; if !seen = n then change e else e) annot in
  List.concat (List.init (expressions annot) (fun n -> [
        Printf.sprintf "expression %d replaced" n, at n (fun _ -> other);
        Printf.sprintf "a part of expression %d changed" n, at n part]))

let assert_refused ?what:expected ?at ?source program (label, annot) =
  match SameProgram.check program annot with
  | _ -> assert_failure ("accepted with " ^ label)
  | exception Changed_program (_, what, loc) ->
    Option.iter (fun expected -> assert_equal ~msg:label ~printer:Fun.id expected what) expected;
    match at, source with
    | Some at, Some source ->
      let first = loc.beg_pos.Lexing.pos_cnum and last = loc.end_pos.Lexing.pos_cnum in
      assert_equal ~msg:label ~printer:Fun.id at (String.sub source first (last - first))
    | _ -> ()

let written program =
  let count = ref 0 in
  let rec visit e = incr count; map_subexprs visit e in
  List.iter (function
      | LetRecVal (_, _, e, _, tests, _) -> List.iter (fun e -> ignore (visit e)) (e :: tests)
      | LetVal (_, _, e, _, _) -> ignore (visit e)
      | _ -> ()) program;
  !count

let refuses_all program annot =
  let all = damaged annot in
  assert_bool "no clause to damage" (all <> []);
  List.iter (assert_refused program) all;
  List.iter (assert_refused program) (changed_expressions annot)

(* Each step of the comparison leaves an expression of one of the programs
   behind, so the cost is linear. *)
let compares source () =
  let program, annot = inferred ~check:false source in
  let visited = SameProgram.check program annot and all = written program + expressions annot in
  assert_bool (Printf.sprintf "%d steps for %d expressions" visited all)
    (visited > 0 && visited <= all);
  refuses_all program annot

let types = {|datatype T : num
datacons K : T 1
datacons L : T 2
datacons M : T 3
external let need : ∀k [1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
external let name : ∀n. T n → String = "fun _ -> \"n\""
external let known : String → Bool = "fun _ -> true"
|}

let packages = {|external let keep : ∀n. Integer n → Bool = "fun _ -> true"
external let g : ∀n [1 ≤ n]. Integer n → ∃k [n ≤ k ∧ k ≤ n + 1]. Integer k = "fun n -> n"
external let pair : ∀n [1 ≤ n]. Integer n → (∃k [n ≤ k]. Integer k, Bool) = "fun n -> n, true"
|}

let finds shape annot =
  let found = ref false in
  ignore (everywhere (fun e -> if shape e then found := true; e) annot);
  !found

let binds x = finds (function
    | Letin (_, p, _, _, _) -> List.mem x (pat_vars [] p)
    | Letrec (_, _, y, _, _, _) -> x = y
    | _ -> false)

let example name = input_file (example_path name ^ ".gadt")

(* One program for each change that inference makes, and what shows that it
   still makes the change. *)
let rewritten = [
  "a value in a package", packages ^
  "let f = efunction x -> eif keep x then (match x with y -> y) else x + 1", binds "xcase";
  "a package that is packed again", packages ^
  {|let f : ∀n [1 ≤ n]. Bool → Integer n → ∃k [1 ≤ k]. Integer k = fun b x ->
  match b with True -> g x | False -> g (x + 1)|}, binds "xcase";
  "a function that returns a package", packages ^
  {|let f : ∀n [1 ≤ n]. Bool → Integer n → ∃k [1 ≤ k]. Integer k =
  function True -> g | False -> (fun x -> g x)|}, binds "xfun";
  "packages in a tuple", packages ^
  {|let f : ∀n [1 ≤ n]. Bool → Integer n → (∃k [1 ≤ k]. Integer k, Bool) = fun b x ->
  match b with True -> pair x | False -> pair (x + 1)|}, binds "xfield1";
  "packages in the arms of a match", example "packed_closure",
  finds (function
      | App (Lam (_, cls, _), Var ("s", _), _) ->
        List.for_all (function (_, _, Letin (_, PVar ("xcase", _), _, _, _)) -> true
                             | _ -> false) cls
      | _ -> false);
  "a function with a name of its own", example "observed_coordinate", binds "_match_result1";
  "a let over assert false", types ^
  {|let f : T 1 → String = function K -> "k"
  | L -> let x = assert false in (match x with K -> "a" | _ -> "b")|},
  (fun annot -> finds (function AssertFalse _ -> true | _ -> false) annot && not (binds "x" annot));
  "a let over runtime_failure", types ^
  {|let f = function K -> "k"
  | y -> let x = runtime_failure (match y with L -> "l" | _ -> "m") in
    (match x with K -> "a" | _ -> "b")|},
  (fun annot -> finds (function RuntimeFailure _ -> true | _ -> false) annot && not (binds "x" annot));
  "a type that a toplevel pattern hides", {|datatype P
datacons P : ∀a. (a → Bool) * a ⟶ P
let yes = fun x -> (match x with True -> False | False -> True)
let P (f, x) = (match True with True -> P (yes, True) | False -> P (yes, False))|},
  finds (function Cons (Extype _, [Var ("x", _)], _) -> true | _ -> false);
]

let accepts_rewriting (label, source, shown) = label >:: fun () ->
    assert_bool "inference no longer makes the change" (shown (snd (inferred ~check:false source)));
    compares source ()

(* These names of [Infer.forward_value] are ordinary names in a source program.
   A name like [_match_result1] is not: no source name starts with [_]. *)
let same_names = [
  "xcase", "let f = fun x -> let xcase = (match x with True -> False | False -> True) in xcase";
  "xfun", "let f = fun g -> let xfun = g in fun xarg -> xfun xarg";
  "xfield1", "let f = fun p -> let (xfield1, xfield2) = p in (xfield1, xfield2)";
  "a toplevel match", "let x = match True with x -> x";
  "a toplevel match on patterns that bind nothing", "let ! = match True with ! -> True";
  "clauses with the same text", "let f = function ! -> True | ! -> True";
  "a name that a hidden toplevel pattern binds twice",
  "datatype Hid\ndatacons Hid : ∀a. a ⟶ Hid\nlet (Hid w, k, k) = (Hid 1, 7, 7)";
  "a hidden name that a toplevel pattern binds twice",
  "datatype Hid\ndatacons Hid : ∀a. a ⟶ Hid\nlet (Hid w, Hid w) = (Hid 1, Hid True)";
]

(* Every form of expression but [assert false], [efunction] and holes. *)
let forms = types ^ {|let f = fun x y ->
  assert num x + 1 <= 9;
  assert type x = y;
  let z = 2 * y in
  let rec g = function True -> z + 1 | False -> 1 + z in
  (match known (name K) with
   | b when 1 <= x -> g b, "one"
   | _ -> runtime_failure "none")|}

(* Programs of [examples/] that infer fast without options. The suite compares
   every other one that it infers, but does not damage it. *)
let examples = [
  "affine_tag"; "avl_delmin_simpler"; "binomial_heap_nonrec"; "broader_guard";
  "capped_climb"; "choice_arms"; "coherent_negative_guards"; "compact_array";
  "concat_strings"; "equal1_wrong"; "equal_test"; "equal_triple"; "eval";
  "ex_config_pc"; "exported_max_precondition"; "extremum_split_live";
  "flatten_pairs"; "flatten_quadrs"; "fractional_guard_result";
  "impossible_maximum"; "issue2"; "joint_native_guard"; "lattice_security";
  "liquid_bcopy"; "liquid_bsearch"; "liquid_fft_ffor"; "liquid_gauss_rowSwap";
  "liquid_heapsort_heapsort"; "liquid_isort_simpler1"; "list_head";
  "local_guard_pair"; "local_let_assert_false"; "matrix_flatten";
  "max_capped_climb"; "mutual_simple_recursion_eval"; "non_pointwise_avl";
  "non_pointwise_avl_delmin"; "non_pointwise_split"; "oblique_guard";
  "order_security"; "packed_payload"; "pointwise_avl_ins";
  "pointwise_extract"; "pointwise_zip2"; "simple_when";
  "toplevel_pattern_hidden"; "transitive_cl_bounds"; "unreachable_payload";
  "written_callback"]

(* What each refusal says, and the place in the source that it names. *)
let refusals =
  let f = "function K when 1 <= 2 && 2 <= 3 -> \"k\" | L -> \"l\" | _ -> \"m\"" in
  let source = types ^ "let rec f = " ^ f ^ "\ntest (known (f K))\nlet g = f\nexternal let h : Int → Int = \"fun x -> x\"" in
  let first change = with_clauses 0 (function
      | cl :: cls -> change cl :: cls
      | [] -> assert false) in
  let items f annot = List.concat_map f annot in
  let exchange_bodies = function
    | [p1, g1, e1; p2, g2, e2; cl] -> [p1, g1, e2; p2, g2, e1; cl]
    | _ -> assert false in
  let clause = "a clause is missing, repeated or out of place here"
  and guard = "the guard of this clause is not the one in the source"
  and expr = "this expression is not the one in the source"
  and gone = "it is missing, or another definition is in its place"
  and k = "K when 1 <= 2 && 2 <= 3 -> \"k\"" in
  let rec_f = "let rec f = " ^ f ^ "\ntest (known (f K))" in
  List.map (fun (label, what, at, change) -> label >:: fun () ->
      let program, annot = inferred source in
      assert_refused ~what ~at ~source program (label, change annot)) [
    "a lost clause", clause, k, with_clauses 0 List.tl;
    "a lost last clause", clause, "_ -> \"m\"",
    with_clauses 0 (List.filteri (fun i _ -> i < 2));
    "a new last clause", clause, f, with_clauses 0 (fun cls -> cls @ [List.hd cls]);
    "exchanged bodies", expr, "\"k\"", with_clauses 0 exchange_bodies;
    "a lost guard", guard, k, first (fun (p, _, e) -> p, [], e);
    "a lost comparison", guard, k, first (fun (p, gs, e) -> p, List.tl gs, e);
    "exchanged operands", expr, "1", first (fun (p, gs, e) ->
        p, List.map (fun (Guard_leq (a, b)) -> Guard_leq (b, a)) gs, e);
    "another variable", expr, "f", everywhere (function
        | Var ("f", loc) -> Var ("g", loc) | e -> e);
    "a lost test", "its test clauses are not those in the source", rec_f,
    items (function
        | ILetRecVal (d, x, e, sch, _, ch, prov, loc) -> [ILetRecVal (d, x, e, sch, [], ch, prov, loc)]
        | item -> [item]);
    "a lost definition", gone, "let g = f", items (function ILetVal _ -> [] | item -> [item]);
    "a repeated definition", gone, "external let h : Int → Int = \"fun x -> x\"",
    items (function ILetVal _ as item -> [item; item] | item -> [item]);
    "a lost external", gone, "external let h : Int → Int = \"fun x -> x\"",
    items (function IPrimVal (_, "h", _, _, _) -> [] | item -> [item]);
    "another external", gone, "external let h : Int → Int = \"fun x -> x\"",
    items (function IPrimVal (d, "h", sch, _, loc) -> [IPrimVal (d, "h", sch, Left "succ", loc)]
                  | item -> [item]);
    "an external from another place", gone, "external let h : Int → Int = \"fun x -> x\"",
    items (function IPrimVal (d, "h", sch, code, _) -> [IPrimVal (d, "h", sch, code, dummy_loc)]
                  | item -> [item]);
    "a new definition", "the source does not have it here", "let g = f",
    (fun annot -> annot @ List.filter (function ILetVal _ -> true | _ -> false) annot);
  ]

(* The patterns stay where they are, so only the locations of the bodies show the
   exchange. *)
let exchanged_equal_bodies () =
  let program, annot = inferred "let f = function True -> 1 | False -> 1" in
  assert_refused program ("equal bodies in each other's place",
                          with_clauses 0 (function
                              | [p1, g1, e1; p2, g2, e2] -> [p1, g1, e2; p2, g2, e1]
                              | _ -> assert_failure "two clauses are expected") annot)

(* Code that looks like an addition of inference, and changes the program. *)
let false_additions =
  let source = types ^ "let f = fun x y -> name x" in
  let loc = dummy_loc in
  let var x = Var (x, loc) and pvar x = PVar (x, loc) in
  let instead_of_body change = everywhere (function
      | App (Var ("name", _), _, _) as e -> change e
      | e -> e) in
  let arg_of_name change = everywhere (function
      | App (Var ("name", _) as f, x, l) -> App (f, change x, l)
      | e -> e) in
  let bind x e rest = Letin (None, pvar x, e, rest, loc) in
  let pack e = Cons (Extype 1, [e], loc) in
  let named x f rest = Letrec (None, (([], [], TVar (VNam (Type_sort, "a"))), false, Inferred),
                               x, f, rest, loc) in
  let lam p e = Lam (None, [p, [], e], loc) in
  let of_name change = everywhere (function
      | Var ("name", _) as f -> change f
      | e -> e) in
  List.map (fun (label, fine, change) -> label >:: fun () ->
      let program, annot = inferred source in
      if fine then ignore (SameProgram.check program (change annot))
      else assert_refused program (label, change annot)) [
    "a package", true, arg_of_name (fun e -> bind "xcase" e (pack (var "xcase")));
    "a package around another variable", false,
    arg_of_name (fun e -> bind "xcase" e (pack (var "y")));
    "a package around another value", false,
    arg_of_name (fun _ -> bind "xcase" (var "y") (pack (var "xcase")));
    "a package around another nested value", false,
    arg_of_name (fun e -> bind "xcase" e (bind "z" (var "y") (pack (var "z"))));
    "a package around another variable after a nested value", false,
    arg_of_name (fun e -> bind "xcase" e (bind "z" (var "xcase") (pack (var "y"))));
    "a package without its let", false, arg_of_name pack;
    "a let that drops its value", false,
    instead_of_body (fun e -> bind "xcase" e (String ("", loc)));
    "a function that is one step longer", true,
    of_name (fun f -> bind "xfun" f (lam (pvar "xarg") (App (var "xfun", var "xarg", loc))));
    "a longer function that ignores its argument", false,
    of_name (fun f -> bind "xfun" f (lam (pvar "xarg") (App (var "xfun", var "x", loc))));
    "a longer function that hides itself", false,
    of_name (fun f -> bind "f" f (lam (pvar "f") (App (var "f", var "f", loc))));
    "a longer function that takes a constructor", false,
    of_name (fun f -> bind "xfun" f
                (lam (PCons (CNam "K", [], loc)) (App (var "xfun", var "xarg", loc))));
    "a delayed application", false,
    instead_of_body (function
        | App (f, x, _) -> bind "xfun" f (bind "xarg" x (lam (pvar "z")
                                                           (App (App (var "xfun", var "xarg", loc), var "z", loc))))
        | e -> e);
    "a name that is not a function", false,
    of_name (fun f -> named "_match_result1" f (var "_match_result1"));
  ]

(* A tuple that is taken apart and put together again, and a function with a
   name of its own. *)
let false_parts =
  let source = "let f = fun x -> (fun (a, b) -> (b, a)) (x, x)" in
  let loc = dummy_loc in
  let var x = Var (x, loc) and pvar x = PVar (x, loc) in
  let of_pair change = everywhere (function
      | Cons (CNam "Tuple", [Var ("x", _); Var ("x", _)], _) as e -> change e
      | e -> e) in
  let parts names rest e =
    Letin (None, PCons (tuple, List.map pvar names, loc), e, Cons (tuple, rest, loc), loc) in
  let named ?(x = "_match_result1") change = everywhere (function
      | App (Lam _ as f, arg, place) ->
        let sch = ([], [], TVar (VNam (Type_sort, "a"))), false, Inferred in
        Letrec (None, sch, x, f, change (fun arg -> App (var x, arg, place)) (var x) arg, loc)
      | e -> e) in
  List.map (fun (label, fine, change) -> label >:: fun () ->
      let program, annot = inferred source in
      if fine then ignore (SameProgram.check program (change annot))
      else assert_refused program (label, change annot)) [
    "the same parts", true, of_pair (parts ["p"; "q"] [var "p"; var "q"]);
    "exchanged parts", false, of_pair (parts ["p"; "q"] [var "q"; var "p"]);
    "a lost part", false, of_pair (parts ["p"; "q"] [var "p"]);
    "one name for two parts", false, of_pair (parts ["p"; "p"] [var "p"; var "p"]);
    "a named function", true, named (fun call _ arg -> call arg);
    "a named function that is not called", false, named (fun _ x _ -> x);
    "a named function that is used again", false,
    named (fun call x -> function
        | Cons (k, [e; _], place) -> call (Cons (k, [e; x], place))
        | e -> e);
    "a named function that hides a variable", false,
    named ~x:"x" (fun call _ arg -> call arg);
    "a named function that is dropped", false,
    named (fun _ _ _ -> String ("", loc));
  ]

type change_parts = { parts : 'a. 'a list -> 'a list }

(* The package of [x] is still made as inference makes it, but the pattern does
   not bind the variables of the source. *)
let other_variables () =
  let source = List.assoc "a type that a toplevel pattern hides"
      (List.map (fun (label, source, _) -> label, source) rewritten) in
  let program, annot = inferred source in
  let change { parts } = List.map (function
      | ILetVal (d, PCons (k, ps, l), App (Lam (ann, [q, [], Cons (k', es, l1)], l2), a, l3),
                 sch, schs, ch, prov, loc) ->
        ILetVal (d, PCons (k, parts ps, l),
                 App (Lam (ann, [q, [], Cons (k', parts es, l1)], l2), a, l3),
                 sch, schs, ch, prov, loc)
      | item -> item) annot in
  let test label (change_parts : change_parts) =
    let changed = change change_parts in
    assert_bool label (changed <> annot);
    assert_refused program (label, changed) in
  test "a lost variable" { parts = List.tl };
  test "a variable in the place of another" {
    parts = fun parts -> List.hd parts :: List.hd parts :: List.tl (List.tl parts) }

(* A clause that inference loses reaches the user as a fault of the tool, with
   the checker on and off. The layer stands for inference that goes wrong. *)
let losing = Proposer.make_layer [{
    Proposer.switch = None;
    ask = Proposer.On_answer (fun _ found ->
        Some (fun () ->
            let answer = Infer.finish_answer (Proposer.found_value found) in
            let items = with_clauses 0 List.tl answer.Proposer.items in
            Proposer.Answer (Infer.direct_answer { answer with Proposer.items })));
  }]

let three_clauses = types ^ "let f = function K -> \"k\" | L -> \"l\" | _ -> \"m\""

let is_a_fault ~file run = match run () with
  | _ -> assert_failure "the program without its first clause is accepted"
  | exception (Changed_program _ as exn) ->
    assert_bool "another attempt could hide the fault"
      (not (InvarGenT.is_auto_retryable ~timeout_active:false exn));
    assert_equal ~printer:Fun.id
      (Printf.sprintf "File %S, line 8, characters 17-25:\n\
       Internal error: inference changed the definition of f: a clause is missing, \
       repeated or out of place here.\n\
       This is a fault of InvarGenT, not of your program. Please report it." file)
      (String.trim (Format.asprintf "%a" pr_exception exn))

(* Inference takes the value of each arm apart, and packs its first field. Every
   other field is one more visit in each of the two arms. *)
let cost () =
  let visits fields =
    let list first other = String.concat ", " (first :: List.init fields (fun _ -> other)) in
    let types = list "∃k[1 ≤ k]. Integer k" "Bool" in
    let program, annot = inferred ~check:false (Printf.sprintf {|
external let g : ∀n [1 ≤ n]. Integer n → (%s) = "fun n -> n"
let f : ∀n [1 ≤ n]. Bool → Integer n → (%s) = fun b x ->
  match b with True -> g x | False -> g (x + 1)|} (list "∃k[n ≤ k]. Integer k" "Bool") types) in
    SameProgram.check program annot in
  List.iter (fun fields ->
      assert_equal ~msg:(Printf.sprintf "%d more fields" fields) ~printer:string_of_int
        (25 + 2 * fields) (visits fields)) [1; 2; 5; 20]

let faulty_inference check () =
  is_a_fault ~file:"" (fun () -> infer_source ~check ~extra_layers:[losing] three_clauses)

(* The driver compares before it writes the interface, the OCaml code or the Horn
   clauses. The log of the checker comes earlier, since the checker writes it
   while it runs. *)
let faulty_driver check () =
  with_export_dir (fun dir ->
      let file = Filename.concat dir "lost.gadt" in
      Out_channel.with_open_text file (fun ch -> output_string ch three_clauses);
      let saved = !current_file_name in
      let run ?extra_layers () =
        Terms.reset_state ();
        Infer.reset_state ();
        HornTest.with_settings ~output:(Filename.concat dir "lost.smt2") (fun () ->
            InvarGenT.process_file ~do_sig:true ~do_ml:true ~verif_ml:false ?check
              ?extra_layers file) in
      Fun.protect ~finally:(fun () -> current_file_name := saved) (fun () ->
          is_a_fault ~file (run ~extra_layers:[losing]);
          assert_equal ~printer:pr_listing ["lost.gadt"] (listing dir);
          ignore (run ()));
      assert_equal ~printer:pr_listing
        ["lost.gadt"; "lost.gadti"; "lost.ml"; "lost.smt2"] (listing dir))

let tests = "SameProgram" >::: [
    "what inference adds" >::: List.map accepts_rewriting rewritten;
    "names of the user" >::: List.map (fun (label, source) ->
        label >:: compares source) same_names;
    "forms of expression" >:: compares forms;
    "a toplevel pattern with other variables" >:: other_variables;
    "cost" >:: cost;
    "examples" >::: List.map (fun name -> name >:: fun () -> compares (example name) ()) examples;
    "refusals" >::: refusals;
    "equal bodies in each other's place" >:: exchanged_equal_bodies;
    "false additions" >::: false_additions @ false_parts;
    "inference that loses a clause" >::: [
      "checked" >:: faulty_inference true;
      "unchecked" >:: faulty_inference false;
      "the driver" >:: faulty_driver None;
      "the driver without the checker" >:: faulty_driver (Some ignore)];
  ]
