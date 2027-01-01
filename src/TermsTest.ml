(** Data structures, parsing and printing tests for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)
open OUnit
open Defs
open NumDefs
open Terms

(* A product of two sums of 65 rational variables, plus one. Its exact sort
   needs the 4,225-monomial expansion, which exceeds the limit (#439), so
   paths that promise to skip exact classification can be told apart. *)
let large_rational_product () =
  let xs, ys, _, product = TestFixtures.make_prod_source "x" "y" 65 in
  let source = product ^ " + 1" in
  let variable name = Lin (1, 1, VNam (Num_sort, name)) in
  let factor = function
    | name :: rest -> List.fold_left (fun t v -> add t (variable v)) (variable name) rest
    | [] -> assert false in
  let term = add (Mul [factor xs; factor ys]) (Cst (1, 1)) in
  assert_raises (Projection_limit Expansion)
    (fun () -> ignore (term_sort term));
  xs @ ys, source, term

let small_products =
  let n = VNam (Int_sort, "n") and x = VNam (Num_sort, "x") in
  let i name = Lin (1, 1, VNam (Int_sort, name))
  and q name = Lin (1, 1, VNam (Num_sort, name)) in
  [
    Mul [Add [Lin (2, 3, n); Lin (4, 3, VNam (Int_sort, "m"))];
         Add [Lin (3, 2, VNam (Int_sort, "k")); Lin (9, 2, VNam (Int_sort, "l"))]];
    Mul [Add [Lin (2, 3, n); Cst (4, 3)]; Add [Lin (3, 4, VNam (Int_sort, "k")); Cst (9, 4)]];
    Mul [Add [Lin (1, 2, n); Cst (1, 2)]; Cst (2, 1)];
    Mul [Add [Lin (1, 2, n); Cst (1, 3)]; Cst (6, 1)];
    Mul [Add [Lin (1, 2, n); Cst (1, 3)]; Cst (3, 1)];
    Mul [Add [q "x"; i "n"]; Add [q "x"; Lin (-1, 1, n)]];
    Mul [Add [i "n"; Lin (-1, 1, n)]; Lin (1, 2, x)];
    Mul [Cst (1, 2); Cst (4, 1); Lin (1, 2, n)];
    Mul [];
    Add [Mul [q "x"; q "y"]; Lin (1, 1, n)];
    Mul [Add [q "x"; Cst (1, 1)]; Add [q "y"; Cst (1, 1)]];
    Mul [q "x"; q "y"];
    Mul [q "y"; q "x"];
  ]

let assert_rigid_underscore_error parser_fn label source =
  let under_col = String.index source '_' in
  match parser_fn source with
  | _ -> assert_failure (label ^ ": expected syntax error on _")
  | exception Report_toplevel (msg, Some loc) ->
    assert_bool (label ^ ": unexpected message: " ^ msg)
      (Aux.contains msg "_ in a precondition needs a definition with a body");
    assert_equal ~msg:(label ^ ": location on _") ~printer:string_of_int
      under_col loc.beg_pos.Lexing.pos_cnum
  | exception Report_toplevel (msg, None) ->
    assert_failure (label ^ ": expected located error, got unlocated: " ^ msg)

let parse_program text =
  reset_state ();
  Parser.program Lexer.token (Lexing.from_string text)

let parse_single_binding text =
  match parse_program text with
  | [LetVal (_, _, body, _, _)] -> body
  | _ -> assert_failure ("expected one binding in " ^ text)

let round_trip_assertion source =
  Fun.protect ~finally:reset_state (fun () ->
      parse_single_binding (pr_to_str pr_program (parse_program source)))

let tests = "Terms" >::: [
  "#784: mapping reuses untouched types and siblings" >:: (fun () ->
      let x = VId (Type_sort, 1) and y = VId (Type_sort, 2) in
      let keep = TCons (CNam "Box", [Fun (TVar y, TCons (Extype 3, []))]) in
      let sb = VarMap.singleton x (TVar y, dummy_loc) in
      assert_bool "unchanged type" (subst_typ sb keep == keep);
      assert_bool "unchanged renaming" (hvsubst_typ (VarMap.singleton x y) keep == keep);
      let box args = TCons (CNam "Box", args) in
      assert_equal (box [keep; TVar y; keep])
        (subst_typ sb (box [keep; TVar x; keep]));
      match subst_typ sb (Fun (keep, TVar x)) with
      | Fun (left, TVar v) when v = y -> assert_bool "unchanged sibling" (left == keep)
      | _ -> assert_failure "missing substitution");

  "#1208: unify inspects the bindings that mention a new one, and shares the others" >:: (fun () ->
      let var i = VId (Type_sort, i) in
      let box t = TCons (CNam "Box", [t]) in
      let eq a b = Eqty (a, b, dummy_loc) in
      (* One order binds the innermost variable first. The other rewrites
         every earlier binding of the chain at each step. *)
      let chain = List.init 4 (fun i -> eq (TVar (var i)) (box (TVar (var (i+1))))) in
      List.iter (fun chain ->
          let solved = (unify ~use_quants:false empty_q chain).cnj_typ in
          List.iteri (fun i t ->
              assert_equal ~msg:(var_str (var i)) t (fst (VarMap.find (var i) solved)))
            [box (box (box (box (TVar (var 4))))); box (box (box (TVar (var 4))));
             box (box (TVar (var 4))); box (TVar (var 4))])
        [chain; List.rev chain];
      let n = 400 in
      let binding i = eq (TVar (var i)) (box (TVar (var (n+i)))) in
      let visited = ref 0 in
      let unify_counted = unify ~use_quants:false ~on_visit:(fun _ -> incr visited) empty_q in
      ignore (unify_counted (List.rev chain));
      assert_bool "the rewritten bindings of a chain are inspected" (!visited > 0);
      visited := 0;
      let solved = (unify_counted (List.init n binding)).cnj_typ in
      assert_equal ~printer:string_of_int n (VarMap.cardinal solved);
      assert_bool (Printf.sprintf "%d bindings inspected to solve %d apart" !visited n)
        (!visited <= n);
      let before = Gc.minor_words () in
      let more = unify ~use_quants:false ~sb:solved empty_q
          [eq (TVar (var n)) (TCons (CNam "Unit", []))] in
      let words = Gc.minor_words () -. before in
      assert_equal (box (TCons (CNam "Unit", []))) (fst (VarMap.find (var 0) more.cnj_typ));
      assert_bool
        (Printf.sprintf "%.0f words allocated to rewrite one of %d bindings" words n)
        (words < float n));

  "#1208: the subformulas among rows are those that subformula finds, in order" >:: (fun () ->
      let var s name = VNam (s, name) in
      let rng = Random.State.make [| 1208 |] in
      let pick xs = List.nth xs (Random.State.int rng (List.length xs)) in
      let loc () = pick [dummy_loc; {dummy_loc with beg_pos = {Lexing.dummy_pos with pos_lnum = 2}}] in
      let typ () = pick [TVar (var Type_sort "a"); TVar (var Type_sort "b"); ty_unit] in
      let num () = pick [Lin (1, 1, var Num_sort "n"); Cst (1, 1)] in
      let order () = OrderDefs.(pick [OVar (var Order_sort "o"); Top]) in
      let lattice () = LatticeDefs.(pick [LVar (var Lattice_sort "l"); Bot]) in
      (* [eq_atom] equates these two sorts of atoms only with themselves. *)
      let opaque = [NotEx (ty_unit, dummy_loc); NotEx (ty_unit, dummy_loc);
                    RetType (ty_unit, ty_unit, dummy_loc);
                    RetType (ty_unit, ty_unit, dummy_loc)] in
      let atom () =
        let lc = loc () in
        match Random.State.int rng 13 with
        | 0 -> Eqty (typ (), typ (), lc)
        | 1 -> CFalse lc
        | 2 -> PredVarU (pick [0; 1], typ (), lc)
        | 3 -> PredVarB (pick [0; 1], typ (), typ (), lc)
        | 4 -> pick opaque
        | 5 -> a_num (Eq (num (), num (), lc))
        | 6 -> a_num (Leq (num (), num (), lc))
        | 7 -> a_num (Opti (num (), num (), lc))
        | 8 -> a_num (Subopti (num (), num (), lc))
        | 9 -> A (Order_atom (OrderDefs.Eq (order (), order (), lc)))
        | 10 -> A (Order_atom (OrderDefs.Leq (order (), order (), lc)))
        | 11 -> A (Lattice_atom (LatticeDefs.Eq (lattice (), lattice (), lc)))
        | _ -> A (Lattice_atom (LatticeDefs.Leq (lattice (), lattice (), lc))) in
      let formula most = List.init (Random.State.int rng (most + 1)) (fun _ -> atom ()) in
      let found = ref 0 in
      for _ = 1 to 200 do
        let rows = List.init 12 (fun i -> formula 3, i) in
        let among = subformulas_among rows in
        List.iter (fun phi ->
            let expected = List.filter_map (fun (row, i) ->
                if subformula row phi then Some i else None) rows in
            List.iter (fun (row, _) ->
                if row <> [] && row != phi && subformula row phi then incr found) rows;
            assert_equal ~printer:(fun is -> String.concat " " (List.map string_of_int is))
              expected (among phi))
          (formula 40 :: List.map fst rows)
      done;
      assert_bool (Printf.sprintf "nonempty rows are found in other formulas: %d" !found)
        (!found > 200));

  "#784: callbacks visit each occurrence in order" >:: (fun () ->
      let seen = ref [] in
      let mapper = {typ_id_map with map_exty = fun i args ->
          seen := i :: !seen;
          TCons (Extype (i+1), args)} in
      let ex i = TCons (Extype i, []) in
      let shared = ex 1 in
      let box args = TCons (CNam "Box", args) in
      let mapped = typ_map mapper (box [shared; shared; ex 2]) in
      assert_equal [1; 1; 2] (List.rev !seen);
      assert_equal (box [ex 2; ex 2; ex 3]) mapped;
      let fail = {typ_id_map with map_exty = fun i _ -> failwith (string_of_int i)} in
      assert_raises (Failure "2") (fun () -> ignore (typ_map fail (Fun (ex 1, ex 2)))));

  "#784: unification revisits changed and stale children" >:: (fun () ->
      let x = VId (Type_sort, 1) and y = VId (Type_sort, 2) in
      let a = TCons (CNam "A", []) and b = TCons (CNam "B", []) in
      let f t = TCons (CNam "F", [t]) and g t = TCons (CNam "G", [t]) in
      let eq l r = Eqty (l, r, dummy_loc) in
      let sb = varmap_of_assoc [x, (f (TVar y), dummy_loc); y, (a, dummy_loc)] in
      let solved = unify ~sb empty_q [eq (g (TVar x)) (g (f a))] in
      assert_equal sb solved.cnj_typ;
      let fails msg l r run =
        assert_raises (Contradiction (Type_sort, msg, Some (l, r), dummy_loc)) run in
      let twice = Fun (TVar x, TVar x) in
      fails "Type mismatch" a b (fun () ->
          ignore (unify empty_q [eq twice (Fun (a, b))]));
      fails "Occurs check fail" (TVar x) (f (TVar x)) (fun () ->
          ignore (unify empty_q [eq (TVar x) (f (TVar x))]));
      (* The first child binds x to rigid y, reversing the usual orientation.
         The second must then reject y = A. *)
      let q = {empty_q with uni_v = (fun v -> v = y)} in
      fails "Quantifier violation" (TVar y) a (fun () ->
          ignore (unify ~use_quants:true q [eq (Fun (TVar y, TVar x)) (Fun (TVar x, a))])));

  "#784: fixed children avoid repeated variable substitution" >:: (fun () ->
      let v i = TVar (VId (Type_sort, i)) in
      let ground = TCons (CNam "A", []) in
      let rec nest n t = if n = 0 then t else nest (n-1) (Fun (v 0, t)) in
      let cost n =
        (* sep_unsolved processes the last equation first. A nonempty
           substitution allocates a variable wrapper even on a miss. *)
        let cnj = [Eqty (nest n (v 1), nest n ground, dummy_loc);
                   Eqty (v 2, ground, dummy_loc)] in
        let before = Gc.minor_words () in
        let solved = unify empty_q cnj in
        let words = Gc.minor_words () -. before in
        assert_equal ground (subst_typ solved.cnj_typ (v 1));
        words in
      let small = cost 128 and large = cost 1024 in
      assert_bool "allocation grew quadratically" (large < 16. *. small));

  "quantified bindings respect the prefix after composition" >::
    (fun () ->
      let x = VNam (Type_sort, "x") and u = VNam (Type_sort, "u")
      and z = VNam (Type_sort, "z") in
      let rank v = if v = x then 0 else if v = u then 1 else 2 in
      let q = {empty_q with uni_v = (fun v -> v = u);
               cmp_v = (fun a b -> if a = b then Same_quant
                        else if rank a < rank b then Left_of else Right_of)} in
      let eq a b = Eqty (a, b, dummy_loc) in
      let fx = TVar x and ru = TVar u and fz = TVar z in
      let box t = TCons (CNam "Box", [t]) in
      let solve cnj = (unify ~use_quants:true q cnj).cnj_typ in
      List.iter (fun atom ->
          let sb = solve [atom] in
          assert_equal ru (subst_typ sb fz);
          assert_bool "the universal remains rigid" (not (VarMap.mem u sb)))
        [eq ru fz; eq fz ru];
      let reject cnj =
        try ignore (solve cnj); assert_failure "late universal escaped"
        with Contradiction (Type_sort, "Quantifier violation", _, _) -> () in
      List.iter reject [[eq fx ru]; [eq ru fx];
                        [eq fx (box fz); eq fz ru];
                        [eq fz ru; eq fx (box fz)]];
      let partial = solve [eq fx (box fz)] in
      try ignore (unify ~use_quants:true ~sb:partial q [eq fz ru]);
          assert_failure "the earlier witness changed when its hole was filled"
      with Contradiction (Type_sort, "Quantifier violation", _, _) -> ());

  "#784: singleton updates find variables inside index terms" >:: (fun () ->
      let x = VId (Type_sort, 1) and n = VId (Int_sort, 2)
      and o = VId (Order_sort, 3) and e = VId (Lattice_sort, 4) in
      let unit = TCons (CNam "Unit", []) in
      let t = Fun (TVar x, TCons (Extype 1,
          [num (Mul [Lin (1,1,n)]); Alien (Order_term (OrderDefs.OVar o));
           Alien (Lattice_term (LatticeDefs.Join (LatticeDefs.Bot, LatticeDefs.LVar e)))])) in
      let key = VId (Type_sort, 5) in
      let sb = VarMap.singleton key (t, dummy_loc) in
      List.iter (fun (v, rhs) ->
          let binding = rhs, dummy_loc in
          let updated = VarMap.find key (update_one_sb v binding sb) in
          let expected = subst_typ (VarMap.singleton v binding) t in
          assert_equal expected (fst updated);
          assert_equal (VarSet.mem v (fvs_typ t)) (fst updated <> t))
        [x, unit; n, num (Cst (1,1)); o, Alien (Order_term OrderDefs.Top);
         e, Alien (Lattice_term LatticeDefs.Top); VId (Type_sort, 6), unit]);

  "#784: an absent variable needs no list of occurrence results" >:: (fun () ->
      let x = VId (Type_sort, 1) and y = VId (Type_sort, 2) in
      let leaf = TVar y in
      let wide = TCons (CNam "Wide", List.init 10000 (fun _ -> leaf)) in
      let key = VId (Type_sort, 3) in
      let sb = VarMap.singleton key (wide, dummy_loc) in
      let before = Gc.minor_words () in
      let updated = update_one_sb x (leaf, dummy_loc) sb in
      let words = Gc.minor_words () -. before in
      assert_bool "lost the untouched binding" (fst (VarMap.find key updated) == wide);
      assert_bool "allocated at least a word per argument" (words < 10000.));

  "subst_of_cnj and revert_renaming preserve numeric sorts" >:: (fun () ->
    let k = VNam (Int_sort, "k") and n = VNam (Int_sort, "n")
    and x = VNam (Num_sort, "x") in
    let half_n = Alien (Num_term (Lin (1, 2, n))) in
    let eq a b = Eqty (a, b, dummy_loc) in
    let sb, rest = subst_of_cnj empty_q [eq (TVar k) half_n] in
    assert_bool "integer variable is not bound to a fractional term"
      (VarMap.is_empty sb);
    assert_equal 1 (List.length rest);
    let sb, rest = subst_of_cnj empty_q [eq (TVar k) (TVar x)] in
    assert_bool "mixed equality binds the rational variable, never the integer one"
      (not (VarMap.mem k sb) && VarMap.mem x sb && rest = []);
    let q_uni_x = {empty_q with uni_v = (fun v -> v = x)} in
    let sb, rest = subst_of_cnj q_uni_x [eq (TVar k) (TVar x)] in
    assert_bool "universal rational cannot be bound and integer cannot take it"
      (VarMap.is_empty sb && List.length rest = 1);
    let sb, rest = subst_of_cnj empty_q [eq (TVar x) (TVar k); eq (TVar k) (TVar n)] in
    assert_bool "rational variable accepts integer term" (VarMap.mem x sb);
    assert_bool "integer variable accepts integer variable" (VarMap.mem k sb);
    assert_equal [] rest;
    let valid_inv = revert_renaming
        (varmap_of_assoc [k, (TVar n, dummy_loc); x, (Alien (Num_term (Lin (2, 1, VNam (Num_sort, "y")))), dummy_loc)]) in
    assert_bool "same-sort and rational inversions succeed"
      (VarMap.mem n valid_inv && VarMap.mem (VNam (Num_sort, "y")) valid_inv);
    let bad = VarMap.singleton x (Alien (Num_term (Lin (2, 1, k))), dummy_loc) in
    let rejected =
      try ignore (revert_renaming bad); false
      with Assert_failure _ -> true in
    assert_bool "inverting x := 2 k into k := (1/2) x fails" rejected);

  "documentation comments keep string escapes" >::
    (fun () ->
      let text = {| Example: "a \" b" |} in
      let input = Lexing.from_string ("(**" ^ text ^ "*) let x = 1") in
      (match Lexer.token input with
       | Parser.DOCUCOMMENT doc -> assert_equal ~printer:Fun.id text doc
       | _ -> assert_failure "expected a documentation comment");
      assert_equal Parser.LET (Lexer.token input));

  "#89: collapsed extrema can contain sums of zero" >:: (fun () ->
    let i = VNam (Int_sort, "i") in
    let loc = dummy_loc in
    let phi = [
      A (Num_atom (Opti (Add [Cst (0, 1)], Add [], loc)));
      A (Num_atom (Opti (Add [], Lin (-1, 1, i), loc)));
    ] in
    let item = IValConstr
        (None, CNam "P", [i], phi, [], CNam "Pair", [TVar i; TVar i], Written, loc) in
    let printed = Format.asprintf "%a" pr_signature [item] in
    assert_equal ~cmp:Aux.equal_modulo_layout ~printer:Fun.id
      "datacons P : ∀i, n[i = n ∧ 0 ≤ i]. Pair (i, n)"
      printed;
    let source = "datatype Pair : int * int\n" ^ printed in
    reset_state ();
    Fun.protect ~finally:reset_state (fun () ->
        ignore (InvarGenT.parse (Lexing.from_string source))));

  "#433: each printed extremum parses back to its atom" >:: (fun () ->
    let parse s = match Parser.formula Lexer.token (Lexing.from_string s) with
      | [A (Num_atom a)] -> a
      | _ -> assert_failure ("expected one numeric atom: " ^ s) in
    let zero = Cst (0, 1) in
    (* [max (t1, t2) = 0] with a zero term states that the other term is at
       most zero, so it may read back as a [Leq]. *)
    let equivalent original parsed = match original, parsed with
      | Opti (a1, a2, _), Opti (b1, b2, _)
      | Subopti (a1, a2, _), Subopti (b1, b2, _) -> same_poly a1 b1 && same_poly a2 b2
      | Opti (a1, a2, _), Leq (l, r, _) ->
        let t = NumDefs.diff l r in
        (same_poly a1 zero && same_poly a2 t) || (same_poly a2 zero && same_poly a1 t)
      | _ -> false in
    let check source expected =
      let original = parse source in
      let printed = Format.asprintf "%a" NumDefs.pr_atom original in
      assert_equal ~cmp:Aux.equal_modulo_layout ~printer:Fun.id
        ~msg:source expected printed;
      let parsed = parse printed in
      assert_bool (source ^ " printed as " ^ printed ^ " reads back otherwise")
        (equivalent original parsed);
      assert_equal ~cmp:Aux.equal_modulo_layout ~printer:Fun.id
        ~msg:("reprinted " ^ printed) printed
        (Format.asprintf "%a" NumDefs.pr_atom parsed) in
    (* Undirected atoms, written in the spellings the printer used before. *)
    check "min|max (0, k + -n)" "k ≤ n";
    check "min|max (k + -n + 1, 0)" "k + 1 ≤ n";
    check "min|max (0, -i)" "0 ≤ i";
    check "min|max (-i, i + -1)" "0=max (-i, i + -1)";
    check "min|max (-1, i)" "0=max (-1, i)";
    check "min||max (k, -n + 1)" "min (k, -n + 1) ≤ 0";
    check "min||max (0, i)" "min (0, i) ≤ 0";
    (* Zero as the parser builds it: a cancelled coefficient, a product. *)
    check "k=max (k, n)" "n ≤ k";
    check "min|max ((0 + 0)*i, n)" "n ≤ 0";
    check "1=max (1, n)" "n ≤ 1";
    check "min|max (k + -k, n)" "n ≤ 0";
    (* A constant sum that overflows when folded stays whole. *)
    let overflow = Printf.sprintf "%d + 1" max_int in
    check ("min|max (0, " ^ overflow ^ ")") (overflow ^ " ≤ 0");
    check ("min|max (" ^ overflow ^ ", 0)") (overflow ^ " ≤ 0");
    (* Directed atoms keep their forms. *)
    check "k=min (i, n)" "k=min (i, n)";
    check "k=max (i, n)" "k=max (i, n)";
    check "k≤max (i, n)" "k≤max (i, n)";
    check "min (i, n)≤k" "min (i, n)≤k");

  "signature keeps the first occurrence of a printed conjunct" >:: (fun () ->
    let i = VNam (Num_sort, "i") in
    let index = Lin (1, 1, i) in
    let bound left right = A (Num_atom (Leq (left, right, dummy_loc))) in
    let one = Cst (1, 1) in
    let phi = [bound one index; bound index (Cst (2, 1));
               bound (Add [Cst (0, 1); one]) index] in
    let item = IPrimVal (None, "bounded", ([i], phi, num index),
                         Right "bounded", dummy_loc) in
    assert_equal ~cmp:Aux.equal_modulo_layout ~printer:Fun.id
      "external val bounded : ∀i[1 ≤ i ∧ i ≤ 2]. i"
      (Format.asprintf "%a" pr_signature [item]));

  "parsing and printing" >::
    (fun () ->
      extype_id := 0;
      let prog = Parser.program Lexer.token
	(Lexing.from_string
"datatype Term : type

external let plus : Int → Int → Int = \"(+)\"
external let is_zero : Int → Bool = \"(=) 0\"

datacons Lit : Int ⟶ Term Int
datacons Plus : Term Int * Term Int ⟶ Term Int
datacons IsZero : Term Int ⟶ Term Bool
datacons If : ∀a. Term Bool * Term a * Term a ⟶ Term a
datacons Pair : ∀a, b. Term a * Term b ⟶ Term (a, b)
datacons Fst : ∀a, b. Term (a, b) ⟶ Term a
datacons Snd : ∀a, b. Term (a, b) ⟶ Term b

let rec eval = function
  | Lit i -> i
  | IsZero x -> is_zero (eval x)
  | Plus (x, y) -> plus (eval x) (eval y)
  | If (b, t, e) -> (match eval b with True -> eval t | False -> eval e)
  | Pair (x, y) -> eval x, eval y
  | Fst p -> (match eval p with x, y -> x)
  | Snd p -> (match eval p with x, y -> y)") in
      ignore (Format.flush_str_formatter ());
      pr_program Format.str_formatter prog;

      assert_equal ~cmp:Aux.equal_modulo_layout ~printer:(fun x -> x)
"datatype Term : type

external let plus : Int → Int → Int = \"(+)\"

external let is_zero : Int → Bool = \"(=) 0\"

datacons Lit : ∀a[Int = a].Int ⟶ Term a

datacons Plus : ∀a[Int = a].Term Int * Term Int ⟶ Term a

datacons IsZero : ∀a[Bool = a].Term Int ⟶ Term a

datacons If : ∀a.Term Bool * Term a * Term a ⟶ Term a

datacons Pair : ∀a, b, c[((a, b)) = c].Term a * Term b ⟶ Term c

datacons Fst : ∀a, b.Term ((a, b)) ⟶ Term a

datacons Snd : ∀a, b.Term ((a, b)) ⟶ Term b

let rec eval =
   (function Lit i -> i | IsZero x -> is_zero (eval x)
     | Plus (x, y) -> plus (eval x) (eval y)
     | If (b, t, e) -> (match eval b with True -> eval t | False -> eval e)
     | Pair (x, y) -> (eval x, eval y) | Fst p -> let (x, y) = eval p in x
     | Snd p -> let (x, y) = eval p in y)"
        (Format.flush_str_formatter ());
    );

  "parsing existentials" >::
    (fun () ->
      extype_id := 0;
      let prog = Parser.program Lexer.token
	(Lexing.from_string
"datatype List : type * int
datacons LNil : all a. List(a, 0)
datacons LCons : ∀n, a. a * List(a, n) ⟶ List(a, n+1)
external filter : ∀n, a. List (a, n) → ∃k [k≤n]. List (a, k) = \"filter\"") in
      ignore (Format.flush_str_formatter ());
      pr_program Format.str_formatter prog;

      assert_equal ~cmp:Aux.equal_modulo_layout ~printer:(fun x -> x)
"datatype List : type * int

datacons LNil : ∀n, a[0 = n]. List (a, n)

datacons LCons : ∀k, n, a[n + 1 = k].a * List (a, n) ⟶ List (a, k)

external filter : ∀n, a. List (a, n) → ∃k[k ≤ n].List (a, k) =
   \"filter\""
        (Format.flush_str_formatter ());
    );

  "#776: a sequence keeps its right operand outside the let" >:: (fun () ->
    let parse expr = parse_single_binding ("let a = " ^ expr) in
    Fun.protect ~finally:reset_state (fun () ->
        let printed = pr_to_str pr_uexpr (parse "((let z = 0 in ()); z)") in
        match parse printed with
        | App (App (Var (seq, _),
                    Letin (_, PVar ("z", _), Arith (Num 0, _), Cons (CNam "Tuple", [], _), _), _),
               Var ("z", _), _) when seq = builtin_progseq -> ()
        | _ -> assert_failure printed));

  "#777: assert num round-trips" >:: (fun () ->
    match round_trip_assertion "let a = assert num 1 <= (let n = 2 in n); 3" with
    | AssertLeq (Arith (Num 1, _), Letin (_, PVar ("n", _), Arith (Num 2, _), Var ("n", _), _),
                 Arith (Num 3, _), _) -> ()
    | e -> assert_failure (pr_to_str pr_uexpr e));

  "#777: assert type round-trips" >:: (fun () ->
    match round_trip_assertion "let a = assert type x = (let y = z in y); w" with
    | AssertEqty (Var ("x", _), Letin (_, PVar ("y", _), Var ("z", _), Var ("y", _), _),
                  Var ("w", _), _) -> ()
    | e -> assert_failure (pr_to_str pr_uexpr e));

  "existential signatures round-trip through source annotations" >::
    (fun () ->
      let parse ty =
        reset_state ();
        let source = "datatype Wrap : type\nexternal witness : " ^ ty in
        let prog = Parser.program Lexer.token (Lexing.from_string source) in
        let scheme = match List.rev prog with
          | PrimVal (_, _, scheme, _, _) :: _ -> scheme
          | _ -> assert_failure "missing external signature" in
        let packages = List.map (fun (id, _) ->
            let vs, phi, payload, _, params = Hashtbl.find sigma (Extype id) in
            vs, pr_to_str pr_formula phi, payload, params) !all_ex_types in
        scheme, packages in
      List.iter (fun ty ->
          let scheme, packages = parse ty in
          let printed = pr_to_str pr_typscheme scheme in
          assert_equal ~msg:printed (scheme, packages) (parse printed))
        ["∀b. b → ∃a.(a → b)";
         "∃a.(a → a)";
         "Wrap (∃a.a)";
         "∀b. Wrap (∃a.(a → b))";
         "(∃a.(a → a)) → Wrap (∃b.b)";
         "∃a[a = Bool].(a → Bool)";
         "∀b. b → ∃a.(a, Wrap (∃c.(c → a)))"];
      reset_state ());

  "zipper" >::
    (fun () ->
      let t = TCons (CNam "f", [TVar (VNam (Type_sort, "x"));
                                num (Add [Cst (1,1); Cst (2,1)])]) in
      let loc1 = Aux.unsome
        (Aux.bind_opt (typ_up {typ_sub=t; typ_ctx=[]}) typ_next) in
      assert_equal ~msg:"next (up `f (x, 1+2)`)"
        ~printer:(pr_to_str pr_typ_loc)
        {typ_sub=num (Add [Cst (1,1); Cst (2,1)]);
         typ_ctx=[TCons_dir (CNam "f", [TVar (VNam (Type_sort, "x"))],
                             [])]}
        loc1;
    );

  "#149: polynomial products parse, print, and keep constructor separators" >::
    (fun () ->
      reset_state ();
      let src =
"datatype Vec : type * int
datacons VNil : ∀a. Vec (a, 0)
datacons VCons : ∀n, a. a * Vec (a, n) ⟶ Vec (a, n + 1)
datatype Ext : type * int
type Ext += ECons : ∀n, m, a[n * m = k ∧ 1 + n * m ≤ (n + 1) * m]. a * Vec (a, n * m) ⟶ Ext (a, n * m * k)
external scale : ∀n, m. Integer n → Integer (2 * n) = \"scale\"
let double x = 2 * x" in
      let prog = Parser.program Lexer.token (Lexing.from_string src) in
      let printed = pr_to_str pr_program prog in
      assert_bool ("printed product missing:\n" ^ printed)
        (let n = String.length printed in
         let rec has i = i + 3 <= n && (String.sub printed i 3 = "n*m" || has (i + 1)) in
         has 0);
      (* Precedence: 1 + n * m parses as Add [1; Mul [n; m]], not Mul [1 + n; m]. *)
      let p_eq = Parser.formula Lexer.token (Lexing.from_string "k = 1 + n * m") in
      (match p_eq with
       | [A (Num_atom (NumDefs.Eq (_, rhs, _)))] ->
         let mons, cst = NumDefs.poly_of_term rhs in
         assert_equal ~printer:Num.string_of_num (Num.num_of_int 1) cst;
         let n = VNam (Int_sort, "n") and m = VNam (Int_sort, "m") in
         assert_equal ~printer:Num.string_of_num (Num.num_of_int 1)
           (NumDefs.MonMap.find (NumDefs.Mon.mul [n] [m]) mons)
       | _ -> assert_failure "expected single numeric equation");
      (* Sort of products, including cancellation of rational products to int. *)
      let n = VNam (Int_sort, "n") and m = VNam (Int_sort, "m") in
      let x = VNam (Num_sort, "x") and y = VNam (Num_sort, "y") in
      let nm = NumDefs.Mul [NumDefs.Lin (1, 1, n); NumDefs.Lin (1, 1, m)] in
      let xy = NumDefs.Mul [NumDefs.Lin (1, 1, x); NumDefs.Lin (1, 1, y)] in
      let neg_xy = NumDefs.Mul [NumDefs.Lin (-1, 1, x); NumDefs.Lin (1, 1, y)] in
      assert_equal Int_sort (NumDefs.term_sort nm);
      assert_equal Num_sort (NumDefs.term_sort xy);
      assert_equal Int_sort (NumDefs.term_sort (NumDefs.Add [xy; neg_xy]));
      reset_state ();
    );

  "order separation, declaration grammar, and elaboration errors" >::
    (fun () ->
      let parse_ok src =
        reset_state ();
        Parser.program Lexer.token (Lexing.from_string src) in
      let parse_err label src =
        reset_state ();
        match Parser.program Lexer.token (Lexing.from_string src) with
        | _ -> assert_failure ("expected error for: " ^ label)
        | exception (Defs.Report_toplevel _ | Parsing.Parse_error) -> () in

      (* Separation / reassembly round-trip with Order_sort Eqty and Order_atom. *)
      let o = VNam (Order_sort, "o") and p = VNam (Order_sort, "p") in
      let lc = dummy_loc in
      let atoms = [
        Eqty (TVar o, Alien (Order_term (OrderDefs.Const "Public")), lc);
        A (Order_atom (OrderDefs.Leq (OrderDefs.OVar o, OrderDefs.OVar p, lc)));
      ] in
      let sep = sep_formulas atoms in
      assert_equal 2 (List.length sep.cnj_ord);
      let back = unsep_formulas sep in
      assert_equal 2 (List.length back);

      (* Valid declarations: chains, isolated elements, repeated edges, ASCII/Unicode extrema,
         `bot` usable as a variable/binder, and `order` after unrelated items. *)
      let prog = parse_ok {|
datatype Unrelated
let bot = fun x -> x
order Solo, Low <= Mid <= High, Low ≤ High
datatype Level : order
datacons LLow : Level Low
external check_ext : ∀o[\bot <= o && o <= \top && o <= top && ⊥ ≤ o ∧ o ≤ ⊤]. Level o → Bool
|} in
      let poset = order_of_struct_items prog in
      assert_bool "Solo declared" (OrderDefs.poset_mem poset "Solo");
      assert_bool "Low <= High" (OrderDefs.poset_leq_term poset (OrderDefs.Const "Low") (OrderDefs.Const "High"));
      (* Numeric min/max still parses while legacy order zero/succ/min/max are rejected. *)
      ignore (parse_ok "external f : ∀n, m[m = min(n, 0) ∧ n = max(m, 1)]. Integer n → Integer m");

      (* Elaboration and parser rejection classes. *)
      parse_err "cyclic order" "order A <= B, B <= C, C <= A";
      parse_err "duplicate order" "order A <= B\norder C <= D";
      parse_err "order after Order_sort use" "datatype L : order\norder A <= B";
      parse_err "order after named order constant use"
        "external id : ∀a[Low = Low]. a → a\norder Low";
      parse_err "element collides with datatype" "order Foo <= Bar\ndatatype Foo";
      parse_err "element collides with built-in Int" "order Int <= High";
      parse_err "element collides with built-in Float" "order Float <= High";
      parse_err "element collides with built-in Array" "order Array <= High";
      parse_err "undeclared element in <=" "order Low <= High\nexternal f : ∀o[o <= Missing]. Bool";
      parse_err "applied element" "order Low <= High\ndatatype L : order\nexternal f : L (Low Int) → Bool";
      parse_err "explicit type variable equated to order element"
        "order Public <= Secret\ndatatype Level : order\nexternal f : ∀a[a = Public]. Level a → Bool";
      parse_err "legacy order zero"
        "datatype O : order\ndatacons Z : O zero";
      parse_err "legacy order succ"
        "datatype O : order\ndatacons S : ∀o. O o ⟶ O (succ o)";
      parse_err "legacy order min"
        "order A <= B\nexternal f : ∀o, p, q[o = min(p, q)]. Bool";
      reset_state ());

  "lattice separation, repeatable declarations, precedence, coexistence, and standalone parsers" >::
    (fun () ->
      let parse_ok src =
        reset_state ();
        Parser.program Lexer.token (Lexing.from_string src) in
      let parse_err label src =
        reset_state ();
        match Parser.program Lexer.token (Lexing.from_string src) with
        | _ -> assert_failure ("expected error for: " ^ label)
        | exception (Defs.Report_toplevel _ | Parsing.Parse_error) -> () in

      (* Separation / reassembly round-trip with Lattice_sort Eqty and Lattice_atom. *)
      let e = VNam (Lattice_sort, "e") and f = VNam (Lattice_sort, "f") in
      let lc = dummy_loc in
      let atoms = [
        Eqty (TVar e, Alien (Lattice_term (LatticeDefs.Join (LatticeDefs.Const "IO", LatticeDefs.Const "Exn"))), lc);
        A (Lattice_atom (LatticeDefs.Leq (LatticeDefs.LVar e, LatticeDefs.LVar f, lc)));
      ] in
      let sep = sep_formulas atoms in
      assert_equal 2 (List.length sep.cnj_lat);
      let back = unsep_formulas sep in
      assert_equal 2 (List.length back);

      (* Repeatable lattice declarations, e/f/g/h usable as value identifiers,
         meet tighter than join, Unicode & ASCII connectives, and coexistence with order. *)
      let prog = parse_ok {|
order OLow <= OHigh
lattice IO, Exn
datatype Eff : lattice
datatype Level : order
datacons EBot : Eff ⊥
datacons ETop : Eff ⊤
datacons LBot : Level ⊥
datacons LTop : Level ⊤
let e = fun f g h -> f
lattice Sub <= IO, Sub <= Exn
external check_lat : ∀e, f[e <= IO \/ Exn /\ Sub && \bot <= e && e <= \top && e ⊓ f ≤ e ⊔ f]. Eff (IO ⊔ Exn ⊓ Sub) → Level OLow → Bool
|} in
      let lat = lattice_of_struct_items prog in
      let ord = order_of_struct_items prog in
      assert_bool "Sub <= IO" (LatticeDefs.poset_leq_term lat (LatticeDefs.Const "Sub") (LatticeDefs.Const "IO"));
      assert_bool "Sub <= Exn" (LatticeDefs.poset_leq_term lat (LatticeDefs.Const "Sub") (LatticeDefs.Const "Exn"));
      assert_bool "OLow <= OHigh" (OrderDefs.poset_leq_term ord (OrderDefs.Const "OLow") (OrderDefs.Const "OHigh"));
      (* Verify meet binds tighter than join and prints with exact round-trip parens. *)
      let printed = pr_to_str pr_program prog in
      assert_bool ("printed program missing join/meet:\n" ^ printed)
        (let n = String.length printed and sub = "IO ⊔ Exn ⊓ Sub" in
         let m = String.length sub in
         let rec has i = i + m <= n && (String.sub printed i m = sub || has (i + 1)) in
         has 0);
      (* Explicit parens around join inside meet are preserved on print. *)
      let t_paren = LatticeDefs.Meet (LatticeDefs.Join (LatticeDefs.Const "IO", LatticeDefs.Const "Exn"),
                                      LatticeDefs.Const "Sub") in
      assert_equal ~printer:(fun x -> x) "(IO ⊔ Exn) ⊓ Sub"
        (pr_to_str LatticeDefs.pr_term t_paren);

      (* Standalone parser entrypoints remain intact. *)
      let _ = Parser.typ Lexer.token (Lexing.from_string "Eff (e ⊔ f ⊓ g)") in
      let _ = Parser.formula Lexer.token (Lexing.from_string "e ≤ f ⊔ g ∧ ⊥ ≤ e ∧ e ≤ ⊤") in
      let _ = Parser.cn_branches Lexer.token (Lexing.from_string "e ≤ f ⟹ g ≤ e ⊔ f") in

      (* Rejection classes. *)
      parse_err "cyclic lattice" "lattice A <= B, B <= C, C <= A";
      parse_err "direct relation between earlier constants" "lattice A, B\nlattice A <= B";
      parse_err "transitive bridge between earlier constants" "lattice A, B\nlattice A <= Mid <= B";
      parse_err "pre-declaration lattice constant use"
        "datatype E : lattice\ndatacons K : E Later\nlattice Later";
      parse_err "order/lattice constant collision" "order Shared\nlattice Shared";
      parse_err "lattice constant collides with datatype" "lattice Foo\ndatatype Foo";
      parse_err "lattice constant collides with built-in Int" "lattice Int";
      parse_err "order and lattice variable equated"
        "external f : ∀o, e[o = e]. Bool";
      reset_state ());

  "var_at_path resolves variables across all sorts and rejects invalid paths" >::
    (fun () ->
      let a = VNam (Type_sort, "a") in
      let n = VNam (Int_sort, "n") in
      let o = VNam (Order_sort, "o") in
      let e = VNam (Lattice_sort, "e") in
      let t_num = Alien (Num_term (NumDefs.Lin (1, 1, n))) in
      let t_ord = Alien (Order_term (OrderDefs.OVar o)) in
      let t_lat = Alien (Lattice_term (LatticeDefs.LVar e)) in
      let ty = Fun (TCons (CNam "T", [TVar a; t_num; t_ord]), t_lat) in
      assert_equal (Some a) (var_at_path ty [0; 0]);
      assert_equal (Some n) (var_at_path ty [0; 1]);
      assert_equal (Some o) (var_at_path ty [0; 2]);
      assert_equal (Some e) (var_at_path ty [1]);
      assert_equal None (var_at_path ty []);
      assert_equal None (var_at_path ty [0]);
      assert_equal None (var_at_path ty [0; -1]);
      assert_equal None (var_at_path ty [0; 3]);
      assert_equal None (var_at_path ty [2]);
      assert_equal None (var_at_path ty [1; 0]);
      assert_equal None (var_at_path (Alien (Num_term (NumDefs.Lin (2, 1, n)))) []);
      assert_equal None (var_at_path (Alien (Num_term (NumDefs.Lin (1, 2, n)))) []);
      assert_equal None (var_at_path (Alien (Num_term (NumDefs.Cst (1, 1)))) []);
      assert_equal None (var_at_path (Alien (Order_term (OrderDefs.Const "A"))) []);
      assert_equal None (var_at_path (Alien (Lattice_term (LatticeDefs.Const "A"))) []);
      (* A path leads into a compound lattice index, but not into a numeric one. *)
      let open LatticeDefs in
      let compound = TCons (CNam "T", [
          Alien (Lattice_term (Join (Const "A", Meet (LVar e, Const "B"))));
          Alien (Num_term (NumDefs.Add [NumDefs.Lin (1, 1, n); NumDefs.Cst (1, 1)]))]) in
      assert_equal (Some e) (var_at_path compound [0; 1; 0]);
      List.iter (fun path -> assert_equal None (var_at_path compound path))
        [[0]; [0; 0]; [0; 1]; [0; 1; 1]; [0; 1; 2]; [0; -1]; [0; 1; 0; 0]; [1]; [1; 0]]);

  "#338: num_term_of and numeric_guard_atom match numeric sorts without polynomial expansion" >::
    (fun () ->
      let loc = dummy_loc in
      let n = VNam (Int_sort, "n") in
      let x = VNam (Num_sort, "x") in
      let a = VNam (Type_sort, "a") in
      let o = VNam (Order_sort, "o") in
      let e = VNam (Lattice_sort, "e") in
      let normal_typs = [
        TVar n;
        TVar x;
        TVar a;
        TVar o;
        TVar e;
        TCons (CNam "Bool", []);
        TCons (integertype, [TVar n]);
        Fun (TVar a, TVar a);
        Alien (Num_term (Cst (3, 1)));
        Alien (Num_term (Cst (1, 2)));
        Alien (Num_term (Add [Lin (1, 1, n); Cst (1, 1)]));
        Alien (Num_term (Add [Lin (1, 1, x); Cst (1, 2)]));
        Alien (Order_term (OrderDefs.OVar o));
        Alien (Lattice_term (LatticeDefs.LVar e));
      ] in
      List.iter (fun t ->
          assert_equal
            ~msg:("num_term_of agrees with is_numeric_sort (typ_sort _) on " ^ pr_to_str pr_ty t)
            ~printer:string_of_bool
            (is_numeric_sort (typ_sort t))
            (num_term_of t <> None))
        normal_typs;
      let xs = List.init 65 (fun i -> Lin (1, 1, VNam (Num_sort, Printf.sprintf "x%d" i))) in
      let ys = List.init 65 (fun i -> Lin (1, 1, VNam (Num_sort, Printf.sprintf "y%d" i))) in
      (* #439: the product is classified from its factors. *)
      assert_equal Num_sort (typ_sort (Alien (Num_term (Mul [Add xs; Add ys]))));
      (* Adding one makes exact classification expand the product. *)
      let big_poly = add (Mul [Add xs; Add ys]) (Cst (1, 1)) in
      let big_typ = Alien (Num_term big_poly) in
      assert_raises (Projection_limit Expansion)
        (fun () -> ignore (typ_sort big_typ));
      assert_equal (Some big_poly) (num_term_of big_typ);
      assert_equal
        (Some (Guard_num (Eq (Lin (1, 1, x), big_poly, loc))))
        (numeric_guard_atom (Eqty (TVar x, big_typ, loc)));
      let leq = Leq (Cst (0, 1), Lin (1, 1, n), loc) in
      assert_equal (Some (Guard_num leq)) (numeric_guard_atom (A (Num_atom leq)));
      assert_equal (Some (Guard_false loc)) (numeric_guard_atom (CFalse loc));
      assert_equal
        (Some (Guard_num (Eq (Lin (1, 1, n), Lin (1, 1, x), loc))))
        (numeric_guard_atom (Eqty (TVar n, TVar x, loc)));
      List.iter (fun atom ->
          assert_equal ~msg:("dropped: " ^ pr_to_str pr_atom atom) None
            (numeric_guard_atom atom))
        [
          Eqty (TVar a, TCons (CNam "Bool", []), loc);
          Eqty (TVar n, TVar a, loc);
          Eqty (TVar a, TVar n, loc);
          Eqty (TCons (integertype, [TVar n]), TCons (integertype, [TVar n]), loc);
          Eqty (Fun (TVar a, TVar a), Fun (TVar a, TVar a), loc);
          Eqty (TVar o, Alien (Order_term OrderDefs.Bot), loc);
          Eqty (TVar e, Alien (Lattice_term LatticeDefs.Top), loc);
          A (Order_atom (OrderDefs.Leq (OrderDefs.OVar o, OrderDefs.Top, loc)));
          A (Lattice_atom (LatticeDefs.Leq (LatticeDefs.LVar e, LatticeDefs.Top, loc)));
          PredVarU (0, TVar a, loc);
          PredVarB (0, TVar a, TVar a, loc);
          NotEx (TVar a, loc);
          RetType (TVar a, TVar a, loc);
        ]);

  "#390: large rational product parses as a Num index" >::
    (fun () ->
      let vars, product, expected = large_rational_product () in
      let source = Printf.sprintf
          "let rec large : ∀%s. Num (%s) → Num (%s) = fun v -> v"
          (String.concat ", " vars) product product in
      reset_state ();
      let prog = Fun.protect ~finally:reset_state (fun () ->
          Parser.program Lexer.token (Lexing.from_string source)) in
      match prog with
      | [LetRecVal (_, "large", _, Some { scheme = (_, [], Fun (TCons (a, [left]), TCons (b, [right]))); _ }, _, _)]
        when a = numtype && b = numtype ->
        assert_equal (Some expected) (num_term_of left);
        assert_equal (Some expected) (num_term_of right)
      | _ -> assert_failure "expected a written Num-to-Num scheme");

  "#390: generic equality parses without expanding a large rational operand" >::
    (fun () ->
      let _, source, expected = large_rational_product () in
      (* A type variable takes the generic equality production. *)
      match Parser.formula Lexer.token (Lexing.from_string ("a = " ^ source)) with
      | [Eqty (TVar (VNam (Type_sort, "a")), right, _)] ->
        assert_equal (Some expected) (num_term_of right)
      | _ -> assert_failure "expected a generic equality");

  "#390: numeric equality separates without expanding a large rational operand" >::
    (fun () ->
      let _, _, product = large_rational_product () in
      let z = VNam (Num_sort, "z") in
      let atom = Eqty (num product, TVar z, dummy_loc) in
      let eq = Eq (product, Lin (1, 1, z), dummy_loc) in
      assert_equal [eq] (sep_formulas [atom]).cnj_num;
      assert_equal [eq] (unify empty_q [atom]).cnj_num;
      assert_equal [eq] (Infer.numeric_admission [atom]));

  "#390: sort mismatch in a type argument keeps the source diagnostic" >::
    (fun () ->
      let vars, product, _ = large_rational_product () in
      let source = Printf.sprintf "datatype Cell : type\nexternal large : ∀%s. Cell (%s)"
          (String.concat ", " vars) product in
      reset_state ();
      let parse () = Fun.protect ~finally:reset_state (fun () ->
          Parser.program Lexer.token (Lexing.from_string source)) in
      match parse () with
      | exception Report_toplevel ("Sort mismatch for Cell: expected type, found num", Some _) -> ()
      | _ -> assert_failure "expected a source diagnostic for the Cell argument");

  "#390: sort mismatch in a written equality keeps the source diagnostic" >::
    (fun () ->
      let vars, product, _ = large_rational_product () in
      let source = Printf.sprintf "external large : ∀%s[a = %s]. a"
          (String.concat ", " ("a" :: vars)) product in
      reset_state ();
      let parse () = Fun.protect ~finally:reset_state (fun () ->
          Parser.program Lexer.token (Lexing.from_string source)) in
      match parse () with
      | exception Report_toplevel ("Sort mismatch in equality: type vs num", Some _) -> ()
      | _ -> assert_failure "expected a source diagnostic for the written equality");

  "#390: sort mismatch in an equality atom uses the numeric class" >::
    (fun () ->
      let _, _, product = large_rational_product () in
      let left = num product and right = TVar (VNam (Type_sort, "a")) in
      assert_raises (Contradiction (Num_sort, "Sort mismatch", Some (left, right), dummy_loc))
        (fun () -> ignore (atom_sort (Eqty (left, right, dummy_loc)))));

  "#596: display substitution keeps an oversized coefficient factored" >::
    (fun () ->
      let n = VNam (Int_sort, "n") and k = VNam (Int_sort, "k") in
      let replacement = Lin (max_int, 1, k) in
      let sb = VarMap.singleton n (num replacement, dummy_loc) in
      let lhs = Lin (2, 1, n) and rhs = Cst (0, 1) in
      let comparison = Leq (lhs, rhs, dummy_loc) in
      TestFixtures.assert_overflow
        (fun () -> ignore (NumDefs.subst_atom num_v_unbox sb comparison));
      let scale j d = NumDefs.mul (Cst (j, d)) in
      let expected = Mul [Cst (2, 1); replacement] in
      assert_equal (Leq (expected, rhs, dummy_loc))
        (NumDefs.subst_atom ~scale num_v_unbox sb comparison);
      assert_equal (num expected) (subst_typ ~scale_num:scale sb (num lhs)));

  "#439: term_sort classifies a large product from its factors" >::
    (fun () ->
      let var sort prefix i = VNam (sort, Printf.sprintf "%s%d" prefix i) in
      let sum ?(j=1) ?(k=1) sort prefix =
        Add (List.init 65 (fun i -> Lin (j, k, var sort prefix i))) in
      let x = VNam (Num_sort, "x") and n = VNam (Int_sort, "n") in
      let cancelled = Add [Lin (1, 1, x); Lin (-1, 1, x)] in
      let sort_str = function Int_sort -> "int" | Num_sort -> "num" | _ -> "other" in
      List.iter (fun (label, expected, t) ->
          assert_equal ~msg:label ~printer:sort_str expected (term_sort t))
        [
          "rational variables", Num_sort, Mul [sum Num_sort "x"; sum Num_sort "y"];
          "halves times doubles", Int_sort,
          Mul [sum ~k:2 Int_sort "n"; sum ~j:2 Int_sort "m"];
          "halves times units", Num_sort,
          Mul [sum ~k:2 Int_sort "n"; sum Int_sort "m"];
          "a zero factor", Int_sort, Mul [sum Num_sort "x"; cancelled; sum Num_sort "y"];
          "a zero factor before one too large to expand", Int_sort,
          Mul [cancelled; Add [Mul [sum Num_sort "x"; sum Num_sort "y"];
                               Mul [sum Num_sort "u"; sum Num_sort "v"]]];
          "a rational variable cancelled in a factor", Int_sort,
          Mul [Add [cancelled; Lin (1, 1, n)]; sum Int_sort "m"; sum Int_sort "k"];
          "a nested product under a one-summand sum", Int_sort,
          Mul [Add [Mul [sum ~k:2 Int_sort "n"; sum Int_sort "m"]]; Cst (2, 1)];
        ];
      (* On products small enough to expand, the factored classification
         agrees with the expanded polynomial. *)
      List.iter (fun t ->
          let expanded = if integer_poly (poly_of_term t) then Int_sort else Num_sort in
          assert_equal ~msg:(pr_to_str pr_term t) ~printer:sort_str expanded (term_sort t))
        small_products);

  "#439: nonlinearity is read from degrees" >::
    (fun () ->
      let var sort prefix i = VNam (sort, Printf.sprintf "%s%d" prefix i) in
      let sum n prefix =
        Add (List.init n (fun i -> Lin (1, 1, var Num_sort prefix i))) in
      let x = VNam (Num_sort, "x") and y = VNam (Num_sort, "y")
      and z = VNam (Num_sort, "z") and n = VNam (Int_sort, "n")
      and m = VNam (Int_sort, "m") in
      let cancelled = Add [Lin (1, 1, x); Lin (-1, 1, x)] in
      let p65 = Mul [sum 65 "x"; sum 65 "y"] in
      let p65_other = Mul [sum 65 "u"; sum 65 "v"] in
      let p65_deg3 = Mul [sum 65 "x"; sum 65 "y"; Lin (1, 1, z)] in
      let expanded64 =
        List.concat_map (fun i ->
            List.init 64 (fun j ->
                Mul [Lin (1, 1, var Num_sort "x" i); Lin (1, 1, var Num_sort "y" j)]))
          (List.init 64 Fun.id) in
      let q_extra = Mul [Lin (1, 1, z); Lin (1, 1, z)] in
      let x0 = var Num_sort "x" 0 and y0 = var Num_sort "y" 0 in
      List.iter (fun (label, expected, t) ->
          assert_equal ~msg:label ~printer:string_of_bool expected (is_nonlinear_term t))
        [
          "65x65 product", true, p65;
          "linear plus 65x65 product", true, Add [Lin (1, 1, n); p65];
          "zero factor before 65x65 product", false, Mul [cancelled; p65];
          "scaled 65-term sum", false, Mul [Cst (2, 1); sum 65 "x"];
          "cancelling bilinear terms", false,
          Add [Mul [Lin (1, 1, x); Lin (1, 1, y)]; Mul [Lin (-1, 1, x); Lin (1, 1, y)]];
          "cancelling pair before 4096-monomial sum preserves order", true,
          Add (q_extra :: scale_term (-1) 1 q_extra :: expanded64);
          "nested cancelling pair after 4096-monomial sum preserves grouping", true,
          Add [Add expanded64; Add [q_extra; scale_term (-1) 1 q_extra]];
          "product affine part dropped before merging into 4096-monomial sum", true,
          Add [Lin (-1, 1, y0); Mul [Add [Lin (1, 1, x0); Cst (1, 1)]; Lin (1, 1, y0)];
               Add expanded64];
        ];
      List.iter (fun (label, expected, t1, t2) ->
          assert_equal ~msg:label ~printer:string_of_bool expected (is_nonlinear_diff t1 t2))
        [
          "linear minus 65x65 product", true, Lin (1, 1, n), p65;
          "65x65 product minus linear", true, p65, Lin (1, 1, n);
          "degree 3 product minus degree 2 product", true,
          p65_deg3, Mul [Lin (1, 1, x); Lin (1, 1, y)];
          "identical 65x65 products", false, p65, p65;
          "linear shift of identical 65x65 products", false,
          Add [Lin (1, 1, n); p65], Add [Lin (1, 1, m); p65];
          "expanded 64x64 sum minus linear variable", true,
          Add expanded64, Lin (1, 1, z);
          "pivoted monomial minus linear plus 4095 monomials", true,
          List.hd expanded64, Add (Lin (1, 1, z) :: List.tl expanded64);
          "commuted product cancellation", false,
          Mul [Lin (1, 1, x); Lin (1, 1, y)], Mul [Lin (1, 1, y); Lin (1, 1, x)];
          "nonlinear part cancels leaving linear", false,
          Mul [Add [Lin (1, 1, x); Cst (1, 1)]; Add [Lin (1, 1, y); Cst (1, 1)]],
          Mul [Lin (1, 1, x); Lin (1, 1, y)];
        ];
      (* On terms and pairs small enough to expand, degree-based checks
         agree with expanded polynomials. *)
      List.iter (fun t ->
          let expanded = is_nonlinear_poly (poly_of_term t) in
          assert_equal ~msg:(pr_to_str pr_term t) ~printer:string_of_bool
            expanded (is_nonlinear_term t))
        small_products;
      List.iter (fun a ->
          List.iter (fun b ->
              let diff = add_poly (poly_of_term a)
                  (scale_poly (Num.num_of_int (-1)) (poly_of_term b)) in
              let label = Printf.sprintf "%s - %s" (pr_to_str pr_term a) (pr_to_str pr_term b) in
              assert_equal ~msg:label ~printer:string_of_bool
                (is_nonlinear_poly diff) (is_nonlinear_diff a b))
            small_products)
        small_products;
      (* Two distinct products of equal degree >= 2 still expand, because
         their monomials could cancel. *)
      assert_raises (Projection_limit Expansion)
        (fun () -> ignore (is_nonlinear_term (Add [p65; p65_other])));
      assert_raises (Projection_limit Expansion)
        (fun () -> ignore (is_nonlinear_diff p65 p65_other)));

  "#439: a sum of large products still reaches the expansion limit" >::
    (fun () ->
      let sum prefix = Add (List.init 65 (fun i -> Lin (1, 1, VNam (Num_sort, Printf.sprintf "%s%d" prefix i)))) in
      (* Monomials of different summands can cancel, so the sum is expanded. *)
      let t = Add [Mul [sum "x"; sum "y"]; Mul [sum "u"; sum "v"]] in
      assert_raises (Projection_limit Expansion) (fun () -> ignore (term_sort t));
      (* A linear sum over more than max_poly_monomials distinct variables hits add_poly's cap. *)
      let many = Add (List.init (max_poly_monomials + 1)
                        (fun i -> Lin (1, 1, VNam (Int_sort, Printf.sprintf "n%d" i)))) in
      assert_raises (Projection_limit Expansion) (fun () -> ignore (poly_of_term many));
      (* Printing an undirected extremum falls back when its zero probe hits the cap. *)
      let printed = pr_to_str NumDefs.pr_atom (Opti (t, Cst (1, 1), dummy_loc)) in
      assert_bool ("expected factored max form, got: " ^ printed)
        (String.starts_with ~prefix:"0=max" printed));

  "#439: source sort checks report the expansion limit at the item" >::
    (fun () ->
      let vars, product, _ = large_rational_product () in
      let vars = String.concat ", " vars in
      let pre = "external let pre : Integer 0 = \"0\"\n" in
      let parse source =
        reset_state ();
        Fun.protect ~finally:reset_state (fun () ->
            Parser.program Lexer.token (Lexing.from_string source)) in
      let expected name =
        "numerical solving exceeded its expansion limit of 4096 monomials \
         in the definition of " ^ name in
      List.iter (fun (name, line, source) ->
          match parse source with
          | exception Report_toplevel (msg, Some loc) when msg = expected name ->
            assert_equal ~msg:name ~printer:string_of_int line loc.beg_pos.Lexing.pos_lnum
          | exception Report_toplevel (msg, _) ->
            assert_failure ("expected the located expansion limit for " ^ name ^ ", got: " ^ msg)
          | _ -> assert_failure ("expected the located expansion limit for " ^ name))
        [
          (* An integer index needs the exact sort of its rational operand. *)
          "zero", 2, Printf.sprintf
            "%slet rec zero : ∀%s. Num (%s) → Integer (%s + -1 * (%s)) = fun v -> assert false"
            pre vars product product product;
          (* A constructor's result parameter takes the exact sort of its index. *)
          "Mk", 3, Printf.sprintf "%sdatatype Box : num\ndatacons Mk : ∀%s. Box (%s)"
            pre vars product;
        ]);

  "#479: binary subtraction parses in numeric type indices and formulas" >::
    (fun () ->
      let var s name = Lin (1, 1, VNam (s, name)) in
      let n = var Int_sort "n" and m = var Int_sort "m"
      and k = var Int_sort "k" and l = var Int_sort "l"
      and x = var Num_sort "x" in
      let parse_rhs expr =
        match Parser.formula Lexer.token (Lexing.from_string ("i = " ^ expr)) with
        | [A (Num_atom (Eq (_, rhs, _)))] -> rhs
        | _ -> assert_failure ("expected numeric equation for: " ^ expr) in
      let assert_same_poly expr expected =
        let actual = parse_rhs expr in
        assert_bool
          (Printf.sprintf "%s parsed as %s, expected %s"
             expr (pr_to_str pr_term actual) (pr_to_str pr_term expected))
          (same_poly actual expected) in
      List.iter (fun (expr, expected) -> assert_same_poly expr expected)
        [
          "n - m", diff n m;
          "n - 1", diff n (Cst (1, 1));
          "(n) * (m) - (n) * (m)", Cst (0, 1);
          "(x + 1) * (y + 2) - (x + 1) * (y + 1)", add x (Cst (1, 1));
          "n - m - k", diff (diff n m) k;
          "n - m + k", add (diff n m) k;
          "n - (m - k)", add (diff n m) k;
          "n - 2 * m", diff n (Lin (2, 1, VNam (Int_sort, "m")));
          "n - 2 m", diff n (Lin (2, 1, VNam (Int_sort, "m")));
          "n * m - k * l", diff (Mul [n; m]) (Mul [k; l]);
          "n - 1/2", diff n (Cst (1, 2));
          "n - (1/2) * m", diff n (Lin (1, 2, VNam (Int_sort, "m")));
          "n - -m", add n m;
          "n - -1", add n (Cst (1, 1));
          "n - - 1", add n (Cst (1, 1));
          "n - -(m + k)", add n (add m k);
          "-n - m", diff (scale_term (-1) 1 n) m;
          "-(n) * (m) - (n) * (m)", Mul [Cst (-2, 1); n; m];
          Printf.sprintf "n - %d" min_int, add n (Add [Cst (max_int, 1); Cst (1, 1)]);
        ];
      (match Parser.formula Lexer.token (Lexing.from_string "n - m <= k - l") with
       | [A (Num_atom (Leq (lhs, rhs, _)))] ->
         assert_bool "leq lhs is n - m" (same_poly lhs (diff n m));
         assert_bool "leq rhs is k - l" (same_poly rhs (diff k l))
       | _ -> assert_failure "expected single numeric inequality");
      (match Parser.formula Lexer.token (Lexing.from_string "n - 1 = max (m - 1, k - 2)") with
       | [A (Num_atom (Opti (a, b, _)))] ->
         assert_bool "max arm 1 is m - n" (same_poly a (diff m n));
         assert_bool "max arm 2 is k - n - 1" (same_poly b (diff (diff k n) (Cst (1, 1))))
       | _ -> assert_failure "expected single Opti atom");
      (match Parser.formula Lexer.token (Lexing.from_string "n - 1 <= max (m - 1, k - 2)") with
       | [A (Num_atom (Subopti (a, b, _)))] ->
         assert_bool "leq max arm 1 is n - m" (same_poly a (diff n m));
         assert_bool "leq max arm 2 is n - k + 1" (same_poly b (add (diff n k) (Cst (1, 1))))
       | _ -> assert_failure "expected single Subopti atom for <= max");
      (match Parser.formula Lexer.token (Lexing.from_string "min (m - 1, k - 2) <= n - 1") with
       | [A (Num_atom (Subopti (a, b, _)))] ->
         assert_bool "min <= arm 1 is m - n" (same_poly a (diff m n));
         assert_bool "min <= arm 2 is k - n - 1" (same_poly b (diff (diff k n) (Cst (1, 1))))
       | _ -> assert_failure "expected single Subopti atom for min <=");
      (* Unparenthesised subtraction in constructor arguments keeps * as separator. *)
      reset_state ();
      let prog = Fun.protect ~finally:reset_state (fun () ->
          Parser.program Lexer.token (Lexing.from_string
            "datatype Box : int\n\
             datacons Mk : ∀n, m. Integer n - 1 * Integer m - n ⟶ Box (n - m)\n\
             let rec zero : ∀x, y. Num ((x) * (y)) → Integer ((x) * (y) - (x) * (y)) = fun _ -> 0")) in
      (match prog with
       | [TypConstr _;
          ValConstr (_, CNam "Mk", _, phi, [TCons (c1, [a1]); TCons (c2, [a2])], _, [res_v], _);
          LetRecVal (_, "zero", _, Some { scheme = (_, [], Fun (_, TCons (c3, [res_idx]))); _ }, _, _)]
         when c1 = integertype && c2 = integertype && c3 = integertype ->
         (match num_term_of a1, num_term_of a2, num_term_of res_idx with
          | Some t1, Some t2, Some t3 ->
            assert_bool "first arg index is n - 1" (same_poly t1 (diff n (Cst (1, 1))));
            assert_bool "second arg index is m - n" (same_poly t2 (diff m n));
            assert_bool "zero return index cancels to 0" (same_poly t3 (Cst (0, 1)))
          | _ -> assert_failure "expected numeric index arguments");
         assert_bool "Mk result index is n - m"
           (List.exists (function
               | Eqty (lhs, TVar v, _) when v = res_v ->
                 (match num_term_of lhs with
                  | Some t -> same_poly t (diff n m)
                  | None -> false)
               | _ -> false) phi)
       | _ -> assert_failure "expected Box, Mk with two arguments, and zero");
      (* The large parenthesised product difference from #479 parses in both Num and Integer. *)
      let _, _, vars, prod = TestFixtures.make_prod_source "x" "y" 65 in
      let parse_prog src =
        reset_state ();
        Fun.protect ~finally:reset_state (fun () ->
            Parser.program Lexer.token (Lexing.from_string src)) in
      ignore (parse_prog (Printf.sprintf
        "let rec id : ∀%s. Num (%s) → Num (%s - %s) = fun v -> v"
        vars prod prod prod));
      let pre = "external let pre : Integer 0 = \"0\"\n" in
      match parse_prog (Printf.sprintf
        "%slet rec zero : ∀%s. Num (%s) → Integer (%s - %s) = fun v -> assert false"
        pre vars prod prod prod) with
      | exception Report_toplevel (msg, Some loc)
        when msg = "numerical solving exceeded its expansion limit of 4096 \
                    monomials in the definition of zero" ->
        assert_equal ~printer:string_of_int 2 loc.beg_pos.Lexing.pos_lnum
      | exception Report_toplevel (msg, _) ->
        assert_failure ("expected located expansion limit rather than: " ^ msg)
      | _ -> assert_failure "expected located expansion limit rather than a syntax error");

  "an equality between integer variables has the numeric sort class" >::
    (fun () ->
      let n = VNam (Int_sort, "n") and m = VNam (Int_sort, "m") in
      let atom = Eqty (TVar n, TVar m, dummy_loc) in
      (* [atom_sort] reports the sort class, so [Int_sort] falls under [Num_sort]. *)
      assert_equal ~printer:sort_str Num_sort (atom_sort atom);
      assert_equal ~printer:(pr_to_str NumDefs.pr_formula)
        [Eq (Lin (1, 1, n), Lin (1, 1, m), dummy_loc)] (NumLogic.sort_formula [atom]));

  "#468: flexible precondition marker _ parses on definitions and fails on body-less declarations" >:::
    (let parse source =
       reset_state ();
       Fun.protect ~finally:reset_state (fun () ->
           Parser.program Lexer.token (Lexing.from_string source)) in
     let rigid_cases = [
       "external let", "external let f : ∀a[_]. a → a = \"fun x -> x\"";
       "external", "external f : ∀a[_]. a → a";
       "external with string", "external f : ∀a[_]. a → a = \"f\"";
       "datacons arrow", "datatype T : int\ndatacons C : ∀n[_]. Integer n ⟶ T n";
       "datacons nullary", "datatype T : int\ndatacons C : ∀n[_]. T n";
       "type += arrow", "type T = .. : int\ntype T += C : ∀n[_]. Integer n ⟶ T n";
       "type += nullary", "type T = .. : int\ntype T += C : ∀n[_]. T n";
     ] in
     [
       "accepted forms on definitions" >:: (fun () ->
         List.iter (fun (label, expected_phi_len, source) ->
             match parse source with
             | [LetRecVal (_, _, _, Some { scheme = (_, phi, _); flexible = true }, _, _)]
             | [LetVal (_, _, _, Some { scheme = (_, phi, _); flexible = true }, _)] ->
               assert_equal ~msg:label ~printer:string_of_int expected_phi_len (List.length phi)
             | _ -> assert_failure (label ^ ": expected a single flexible definition"))
           [
             "sole _", 0, "let id : ∀a[_]. a → a = fun x -> x";
             "trailing _", 1, "let rec f : ∀n[0 ≤ n ∧ _]. Integer n → Integer n = fun x -> x";
             "leading _", 1, "let rec f : ∀n[_ ∧ 0 ≤ n]. Integer n → Integer n = fun x -> x";
             "middle _", 2, "let rec f : ∀n, k[0 ≤ n ∧ _ ∧ n ≤ k]. Integer n → Integer k → Bool = fun _ _ -> True";
             "binderless _", 0, "let id : ∀[_]. a → a = fun x -> x";
           ];
         match parse "let g : ∀n. Integer n → Bool = fun x -> let rec loop : ∀[_]. Integer n → Bool = fun y -> True in loop x" with
         | [LetVal (_, _, Lam (_, [(_, _, Letrec (_, Some { scheme = ([], [], _); flexible = true }, "loop", _, _, _))], _),
                    Some { flexible = false; _ }, _)] -> ()
         | _ -> assert_failure "expected rigid outer g with flexible binderless local loop");
     ]
     @ List.map (fun (label, source) ->
         ("refused on " ^ label) >:: (fun () ->
           assert_rigid_underscore_error parse label source))
       rigid_cases
     @ [
       "refused on .gadti val" >:: (fun () ->
         let parse_sig source =
           reset_state ();
           Fun.protect ~finally:reset_state (fun () ->
               Parser.signature Lexer.token (Lexing.from_string source)) in
         assert_rigid_underscore_error parse_sig ".gadti val"
           "val f : ∀a[_]. a → a";
         assert_rigid_underscore_error parse_sig ".gadti external val"
           "external val f : ∀a[_]. a → a");
       "refused in existential types and Parser.formula" >:: (fun () ->
         let ex_src = "let f : ∀n. Integer n → ∃k[_]. Integer k = fun x -> x" in
         (match InvarGenT.parse (Lexing.from_string ex_src) with
          | _ -> assert_failure "existential [_] must be rejected"
          | exception Report_toplevel (msg, Some loc) ->
            assert_bool msg (Aux.contains msg "Syntax error");
            assert_equal ~printer:string_of_int (String.index ex_src '_')
              loc.beg_pos.Lexing.pos_cnum
          | exception Report_toplevel (_, None) ->
            assert_failure "expected located error for existential [_]");
         (match Parser.formula Lexer.token (Lexing.from_string "_") with
          | _ -> assert_failure "Parser.formula must reject _"
          | exception Parsing.Parse_error -> ()));
     ]);

  "#477: function types inside tuples and multi-argument constructors round-trip" >::
    (fun () ->
      let parse_val_typ prelude val_decl =
        reset_state ();
        Fun.protect ~finally:reset_state (fun () ->
            let items = InvarGenT.parse_signature
                (Lexing.from_string (prelude ^ "\n" ^ val_decl)) in
            match List.rev items with
            | PrimVal (_, _, (_, _, ty), _, _) :: _ -> ty, pr_to_str pr_ty ty
            | _ -> assert_failure ("expected val item in: " ^ val_decl)) in
      let a = TVar (VNam (Type_sort, "a"))
      and b = TVar (VNam (Type_sort, "b"))
      and c = TVar (VNam (Type_sort, "c")) in
      let prelude = "datatype Wrap : type\ndatatype Pair : type * type" in
      (* Single-argument constructor keeps one pair of parentheses. *)
      let ty_wrap = TCons (CNam "Wrap", [Fun (a, b)]) in
      let s_wrap = pr_to_str pr_ty ty_wrap in
      assert_equal ~printer:Fun.id "Wrap (a → b)" s_wrap;
      let parsed_wrap, _ = parse_val_typ prelude ("val f : ∀a, b. " ^ s_wrap) in
      assert_equal ~printer:(pr_to_str pr_ty) ty_wrap parsed_wrap;
      (* Multi-argument constructor and tuple parenthesize arrow arguments because
         COMMA binds more tightly than ARROW in the source grammar. *)
      let ty_pair = TCons (CNam "Pair", [Fun (a, b); Fun (b, c)]) in
      let s_pair = pr_to_str pr_ty ty_pair in
      assert_equal ~printer:Fun.id "Pair ((a → b), (b → c))" s_pair;
      let parsed_pair, _ = parse_val_typ prelude ("val f : ∀a, b, c. " ^ s_pair) in
      assert_equal ~printer:(pr_to_str pr_ty) ty_pair parsed_pair;
      let ty_tup = TCons (tuple, [Fun (a, b); c]) in
      let s_tup = pr_to_str pr_ty ty_tup in
      assert_equal ~printer:Fun.id "((a → b), c)" s_tup;
      let parsed_tup, _ = parse_val_typ prelude ("val f : ∀a, b, c. " ^ s_tup) in
      assert_equal ~printer:(pr_to_str pr_ty) ty_tup parsed_tup;
      (* Existential in a tuple stays distinct from an existential over a tuple. *)
      let parsed_ex_tup, s_ex_tup = parse_val_typ prelude "val f : ∀b. (∃a.a, b)" in
      (match parsed_ex_tup with
       | TCons (CNam "Tuple", [TCons (Extype _, _); TVar _]) -> ()
       | _ -> assert_failure ("expected tuple of existential and var, got: " ^ s_ex_tup));
      (* Signature parser accepts every printed item kind and rejects bad forms. *)
      let full_sig =
        "order Low ≤ High\n\
         lattice Read, Write\n\
         (** doc *)\n\
         datatype Box : type * int\n\
         external type Matrix : int * int\n\
         external type Token\n\
         datacons Mk : ∀a, n[0 ≤ n].a * Integer n ⟶ Box (a, n)\n\
         external raw : ∀n. Integer n → Token\n\
         external val prim : ∀n, e[0 ≤ n ∧ Read ≤ e]. Integer n → Matrix (n, n)\n\
         val run : ∀o, a[Low ≤ o]. Box (a, 0) → ((a → a), Token)" in
      reset_state ();
      Fun.protect ~finally:reset_state (fun () ->
          let items = InvarGenT.parse_signature (Lexing.from_string full_sig) in
          assert_bool "full signature yields items" (List.length items >= 9));
      let expect_sig_error label text =
        reset_state ();
        Fun.protect ~finally:reset_state (fun () ->
            match InvarGenT.parse_signature (Lexing.from_string text) with
            | _ -> assert_failure ("expected signature parse failure for " ^ label)
            | exception Report_toplevel _ -> ()) in
      (* Emitted FALSE guard round-trips through pr_signature and parse_signature. *)
      let false_item =
        IPrimVal (None, "never",
                  ([VNam (Type_sort, "a")], [CFalse dummy_loc],
                   Fun (a, TCons (CNam "Bool", []))),
                  Left "never", dummy_loc) in
      let false_sig = pr_to_str pr_signature [false_item] in
      assert_equal ~cmp:Aux.equal_modulo_layout ~printer:Fun.id
        "external never : ∀a[FALSE]. a → Bool" false_sig;
      reset_state ();
      Fun.protect ~finally:reset_state (fun () ->
          match InvarGenT.parse_signature (Lexing.from_string false_sig) with
          | [PrimVal (_, "never", (_, [CFalse _], _), _, _)] -> ()
          | _ -> assert_failure ("expected CFalse guard in: " ^ false_sig));
      (* A documented binding that exports no names emits no dangling doc comment. *)
      let keep_item =
        ILetVal (None, PVar ("x", dummy_loc),
                 Arith (Num 0, dummy_loc), ([], [], TCons (CNam "Int", [])),
                 ["x", ([], [], TCons (CNam "Int", []))],
                 no_choices, Written, dummy_loc) in
      let drop_item =
        ILetVal (Some " ignored ", One dummy_loc,
                 Cons (tuple, [], dummy_loc), ([], [], TCons (tuple, [])),
                 [], no_choices, Written, dummy_loc) in
      let trimmed_sig = pr_to_str pr_signature [keep_item; drop_item] in
      assert_equal ~cmp:Aux.equal_modulo_layout ~printer:Fun.id
        "val x : Int" trimmed_sig;
      reset_state ();
      Fun.protect ~finally:reset_state (fun () ->
          ignore (InvarGenT.parse_signature (Lexing.from_string trimmed_sig)));
      (* A program with no exported bindings emits an empty interface that parses to []. *)
      let empty_sig = pr_to_str pr_signature [drop_item] in
      assert_equal ~printer:Fun.id "" empty_sig;
      reset_state ();
      Fun.protect ~finally:reset_state (fun () ->
          assert_equal [] (InvarGenT.parse_signature (Lexing.from_string empty_sig)));
      expect_sig_error "non-val leading word" "var x : Int";
      expect_sig_error "non-val after external" "external var x : Int";
      expect_sig_error "unknown uppercase identifier in formula"
        "external bad : ∀a[BOGUS]. a → Bool";
      expect_sig_error "unparenthesized arrow in 2-arg constructor"
        "datatype Pair : type * type\ndatacons P : ∀a, b, c. Pair (a → b, b → c)";
      expect_sig_error "sort mismatch in signature"
        "datatype Box : int\nval f : ∀a. Box a");

  "#547: binderless constrained schemes ∀[φ]. τ and ∀[_]. τ parse and round-trip" >::
    (fun () ->
      let parse_prog src =
        reset_state ();
        Fun.protect ~finally:reset_state (fun () ->
            InvarGenT.parse (Lexing.from_string src)) in
      let parse_sig src =
        reset_state ();
        Fun.protect ~finally:reset_state (fun () ->
            InvarGenT.parse_signature (Lexing.from_string src)) in
      let bool_ty = TCons (CNam "Bool", []) in
      let zero = NumDefs.Cst (0, 1) in
      (* Printed binderless schemes round-trip through pr_signature and Parser.signature. *)
      let false_sch = ([], [CFalse dummy_loc], Fun (bool_ty, bool_ty)) in
      let false_printed = pr_to_str pr_typscheme false_sch in
      assert_equal ~cmp:Aux.equal_modulo_layout ~printer:Fun.id
        "∀[FALSE]. Bool → Bool" false_printed;
      let sig_items = [
        IOrderDecl (None, [["Low"; "High"]], dummy_loc);
        ILatticeDecl (None, [["Read"; "Write"]], dummy_loc);
        ITypConstr (None, CNam "T", [], None, dummy_loc);
        IValConstr (None, CNam "C", [], [CFalse dummy_loc], [], CNam "T", [], Written, dummy_loc);
        IPrimVal (None, "ext_false", false_sch, Left "ext_false", dummy_loc);
        IPrimVal (None, "ext_num",
                  ([], [A (Num_atom (NumDefs.Leq (zero, zero, dummy_loc)))], bool_ty),
                  Right "ext_num", dummy_loc);
        IPrimVal (None, "ext_ord",
                  ([], [A (Order_atom (OrderDefs.Leq (OrderDefs.Const "Low",
                                                      OrderDefs.Const "High", dummy_loc)))],
                   bool_ty),
                  Right "ext_ord", dummy_loc);
        IPrimVal (None, "ext_lat",
                  ([], [A (Lattice_atom (LatticeDefs.Leq (LatticeDefs.Const "Read",
                                                          LatticeDefs.Const "Write", dummy_loc)))],
                   bool_ty),
                  Right "ext_lat", dummy_loc);
        ILetVal (None, PVar ("v", dummy_loc), Cons (CNam "True", [], dummy_loc),
                 ([], [CFalse dummy_loc], bool_ty),
                 ["v", ([], [CFalse dummy_loc], bool_ty)],
                 no_choices, Written, dummy_loc);
      ] in
      let sig_text = pr_to_str pr_signature sig_items in
      assert_bool ("missing ∀[FALSE] in signature:\n" ^ sig_text)
        (Aux.contains sig_text "∀[FALSE].");
      assert_bool ("missing ∀[Low ≤ High] in signature:\n" ^ sig_text)
        (Aux.contains sig_text "∀[Low ≤ High].");
      assert_bool ("missing ∀[Read ≤ Write] in signature:\n" ^ sig_text)
        (Aux.contains sig_text "∀[Read ≤ Write].");
      let parsed_sig = parse_sig sig_text in
      (match parsed_sig with
       | [OrderDecl _; LatticeDecl _; TypConstr _;
          ValConstr (_, CNam "C", [], [CFalse _], [], CNam "T", [], _);
          PrimVal (_, "ext_false", (([], [CFalse _], Fun (TCons (CNam "Bool", []), TCons (CNam "Bool", []))) as sch_false), Left _, _);
          PrimVal (_, "ext_num", (([], [A (Num_atom (NumDefs.Leq _))], TCons (CNam "Bool", [])) as sch_num), Right _, _);
          PrimVal (_, "ext_ord", (([], [A (Order_atom (OrderDefs.Leq _))], TCons (CNam "Bool", [])) as sch_ord), Right _, _);
          PrimVal (_, "ext_lat", (([], [A (Lattice_atom (LatticeDefs.Leq _))], TCons (CNam "Bool", [])) as sch_lat), Right _, _);
          PrimVal (_, "v", ([], [CFalse _], TCons (CNam "Bool", [])), Right _, _)] ->
         assert_equal ~cmp:Aux.equal_modulo_layout ~printer:Fun.id
           false_printed (pr_to_str pr_typscheme sch_false);
         assert_equal ~cmp:Aux.equal_modulo_layout ~printer:Fun.id
           "∀[0 ≤ 0]. Bool" (pr_to_str pr_typscheme sch_num);
         assert_equal ~cmp:Aux.equal_modulo_layout ~printer:Fun.id
           "∀[Low ≤ High]. Bool" (pr_to_str pr_typscheme sch_ord);
         assert_equal ~cmp:Aux.equal_modulo_layout ~printer:Fun.id
           "∀[Read ≤ Write]. Bool" (pr_to_str pr_typscheme sch_lat)
       | _ -> assert_failure ("unexpected parsed signature AST:\n" ^ sig_text));
      (* Program declarations, multi-conjunct order, and rigid/flexible binderless definitions round-trip. *)
      let prog_src =
        "order Low ≤ High\n\
         lattice Read ≤ Write\n\
         datatype T\n\
         datacons C : ∀[0 ≤ 0]. T\n\
         datacons CArg : ∀[0 ≤ 0]. Bool ⟶ T\n\
         type E = ..\n\
         type E += EC : ∀[FALSE]. E\n\
         type E += ECArg : ∀[FALSE]. Bool ⟶ E\n\
         external ext_multi : ∀[0 ≤ 0 ∧ Low ≤ High ∧ Read ≤ Write]. Bool\n\
         external ext_str : ∀[FALSE]. Bool → Bool = \"ext_str\"\n\
         external let ext_false : ∀[FALSE]. Bool → Bool = \"fun x -> x\"\n\
         let rigid_top : ∀[0 ≤ 0]. Bool = True\n\
         let rec rigid_rec : ∀[0 ≤ 0]. Bool → Bool = fun x -> x\n\
         let flex_sole : ∀[_]. a → a = fun x -> x\n\
         let rec flex_rec : ∀[_]. a → a = fun x -> x\n\
         let flex_guard : ∀[0 ≤ 0 ∧ _]. Bool = True\n\
         let flex_leading : ∀[_ ∧ 0 ≤ 0]. Bool = True\n\
         let rec outer : ∀n[0 ≤ n]. Integer n → Bool = fun x ->\n\
        \  let rec local_rigid : ∀[0 ≤ n]. Integer n → Bool = fun y -> True in\n\
        \  let rec local_flex : ∀[0 ≤ n ∧ _]. Integer n → Bool = fun y -> local_rigid y in\n\
        \  local_flex x" in
      let assert_prog_ast stage = function
        | [OrderDecl _; LatticeDecl _; TypConstr _;
           ValConstr (_, CNam "C", [], [A (Num_atom _)], [], CNam "T", [], _);
           ValConstr (_, CNam "CArg", [], [A (Num_atom _)], [TCons (CNam "Bool", [])], CNam "T", [], _);
           TypConstr (_, CNam "E", [], _, _);
           ValConstr (_, CNam "EC", [], [CFalse _], [], CNam "E", [], _);
           ValConstr (_, CNam "ECArg", [], [CFalse _], [TCons (CNam "Bool", [])], CNam "E", [], _);
           PrimVal (_, "ext_multi", ([], [A (Num_atom _); A (Order_atom _); A (Lattice_atom _)], _), Left _, _);
           PrimVal (_, "ext_str", ([], [CFalse _], _), Left "ext_str", _);
           PrimVal (_, "ext_false", ([], [CFalse _], _), Right _, _);
           LetVal (_, PVar ("rigid_top", _), _, Some { scheme = ([], [A (Num_atom _)], _); flexible = false }, _);
           LetRecVal (_, "rigid_rec", _, Some { scheme = ([], [A (Num_atom _)], _); flexible = false }, _, _);
           LetVal (_, PVar ("flex_sole", _), _, Some { scheme = ([], [], _); flexible = true }, _);
           LetRecVal (_, "flex_rec", _, Some { scheme = ([], [], _); flexible = true }, _, _);
           LetVal (_, PVar ("flex_guard", _), _, Some { scheme = ([], [A (Num_atom _)], _); flexible = true }, _);
           LetVal (_, PVar ("flex_leading", _), _, Some { scheme = ([], [A (Num_atom _)], _); flexible = true }, _);
           LetRecVal (_, "outer",
                      Lam (_, [(_, _, Letrec (_, Some { scheme = ([], [A (Num_atom _)], _); flexible = false }, "local_rigid", _,
                                              Letrec (_, Some { scheme = ([], [A (Num_atom _)], _); flexible = true }, "local_flex", _, _, _), _))], _),
                      Some { flexible = false; _ }, _, _)] -> ()
        | _ -> assert_failure ("unexpected " ^ stage ^ " program AST for binderless schemes") in
      let parsed_prog = parse_prog prog_src in
      assert_prog_ast "parsed" parsed_prog;
      let printed_prog = pr_to_str pr_program parsed_prog in
      assert_bool ("missing ∀[0 ≤ 0] in printed program:\n" ^ printed_prog)
        (Aux.contains printed_prog "∀[0 ≤ 0].");
      assert_bool ("missing ∀[_] in printed program:\n" ^ printed_prog)
        (Aux.contains printed_prog "∀[_].");
      assert_bool ("missing ∀[0 ≤ 0 ∧ _] in printed program:\n" ^ printed_prog)
        (Aux.contains printed_prog "∀[0 ≤ 0 ∧ _].");
      assert_bool ("missing ∀[0 ≤ n] in printed program:\n" ^ printed_prog)
        (Aux.contains printed_prog "∀[0 ≤ n].");
      assert_bool ("missing ∀[0 ≤ n ∧ _] in printed program:\n" ^ printed_prog)
        (Aux.contains printed_prog "∀[0 ≤ n ∧ _].");
      let reparsed_prog = parse_prog printed_prog in
      assert_prog_ast "reparsed" reparsed_prog;
      let reprinted_prog = pr_to_str pr_program reparsed_prog in
      assert_equal ~cmp:Aux.equal_modulo_layout ~printer:Fun.id
        printed_prog reprinted_prog;
      (* Body-less declarations still refuse _ in binderless preconditions, pointing at _. *)
      List.iter (fun (label, src) -> assert_rigid_underscore_error parse_prog label src)
        [
          "external _", "external f : ∀[_]. Bool";
          "external with string _", "external f : ∀[_]. Bool = \"f\"";
          "external let _", "external let f : ∀[0 ≤ 0 ∧ _]. Bool = \"true\"";
          "datacons nullary _", "datatype T\ndatacons C : ∀[_]. T";
          "datacons arrow _", "datatype T\ndatacons C : ∀[_]. Bool ⟶ T";
          "type += nullary _", "type T = ..\ntype T += C : ∀[_]. T";
          "type += arrow _", "type T = ..\ntype T += C : ∀[_]. Bool ⟶ T";
        ];
      List.iter (fun (label, src) -> assert_rigid_underscore_error parse_sig label src)
        [
          "sig external _", "external f : ∀[_]. Bool";
          "sig val _", "val f : ∀[_]. Bool";
          "sig external val _", "external val f : ∀[FALSE ∧ _]. Bool";
        ];
      (* Malformed binderless forms stay rejected with located syntax errors. *)
      let assert_syntax_err parser_fn label expected_sub src =
        match parser_fn src with
        | _ -> assert_failure (label ^ ": expected syntax error")
        | exception Report_toplevel (msg, Some _) ->
          assert_bool (label ^ ": unexpected message: " ^ msg)
            (Aux.contains msg expected_sub)
        | exception Report_toplevel (msg, None) ->
          assert_failure (label ^ ": expected located error, got: " ^ msg) in
      assert_syntax_err parse_prog "empty brackets in let" "Syntax error"
        "let f : ∀[]. Bool = True";
      assert_syntax_err parse_prog "empty brackets in external" "Syntax error"
        "external f : ∀[]. Bool";
      assert_syntax_err parse_sig "empty brackets in sig" "Syntax error"
        "val f : ∀[]. Bool";
      assert_syntax_err parse_prog "unclosed bracket after _ in external" "unclosed \"[\""
        "external f : ∀[_. Bool";
      assert_syntax_err parse_prog "unclosed bracket after _ in let" "unclosed \"[\""
        "let f : ∀[_. Bool = True";
      assert_syntax_err parse_prog "unclosed bracket in external" "Syntax error"
        "external f : ∀[0 ≤ 0. Bool";
      assert_syntax_err parse_prog "unclosed bracket after FALSE in external" "Syntax error"
        "external f : ∀[FALSE. Bool";
      assert_syntax_err parse_prog "missing dot in external" "unclosed \"all\""
        "external f : ∀[FALSE] Bool";
      assert_syntax_err parse_prog "missing dot in let" "unclosed \"all\""
        "let f : ∀[0 ≤ 0] Bool = True";
      assert_syntax_err parse_prog "bare forall dot" "variables or [ expected"
        "external f : ∀. Bool");

  "#489: LEXER_ALIASES entries match Lexer.token and printer spellings" >::
    (fun () ->
      let eval_path = TestFixtures.fixture_path "bench" "evaluate.py" in
      let eval_text = In_channel.with_open_text eval_path In_channel.input_all in
      let marker = "\nLEXER_ALIASES = {\n" in
      let mlen = String.length marker and n = String.length eval_text in
      let rec find_sub sub i =
        let slen = String.length sub in
        if i + slen > n then failwith ("missing " ^ sub ^ " in " ^ eval_path)
        else if String.sub eval_text i slen = sub then i
        else find_sub sub (i + 1) in
      let body_start = find_sub marker 0 + mlen in
      let body_end = find_sub "\n}" body_start in
      let body = String.sub eval_text body_start (body_end - body_start) in
      (* Parse Python double-quoted "alias": "canonical" pairs fail-closed. *)
      let parse_py_string s i =
        let len = String.length s in
        if i >= len || s.[i] <> '"' then failwith ("expected '\"' in LEXER_ALIASES: " ^ s);
        let buf = Buffer.create 8 in
        let rec go j =
          if j >= len then failwith ("unterminated string in LEXER_ALIASES: " ^ s)
          else match s.[j] with
            | '"' -> Buffer.contents buf, j + 1
            | '\\' ->
              if j + 1 >= len then failwith ("dangling escape in LEXER_ALIASES: " ^ s)
              else (match s.[j + 1] with
                  | '\\' | '"' as c -> Buffer.add_char buf c; go (j + 2)
                  | c -> failwith (Printf.sprintf "unsupported escape \\%c in LEXER_ALIASES" c))
            | c -> Buffer.add_char buf c; go (j + 1) in
        go (i + 1) in
      let skip_ws s i =
        let len = String.length s in
        let rec go j =
          if j < len && (s.[j] = ' ' || s.[j] = '\t' || s.[j] = '\n' || s.[j] = '\r') then go (j + 1)
          else j in
        go i in
      let rec parse_pairs s i acc =
        let i = skip_ws s i in
        if i >= String.length s then List.rev acc
        else
          let k, i = parse_py_string s i in
          let i = skip_ws s i in
          if i >= String.length s || s.[i] <> ':' then failwith "expected ':' in LEXER_ALIASES";
          let v, i = parse_py_string s (skip_ws s (i + 1)) in
          let i = skip_ws s i in
          let i =
            if i < String.length s && s.[i] = ',' then i + 1
            else if i >= String.length s then i
            else failwith "expected ',' in LEXER_ALIASES" in
          parse_pairs s i ((k, v) :: acc) in
      let aliases = parse_pairs body 0 [] in
      assert_bool "LEXER_ALIASES must not be empty" (aliases <> []);
      let lex_all text =
        let buf = Lexing.from_string text in
        let rec go acc = match Lexer.token buf with
          | Parser.EOF -> List.rev acc
          | tok -> go (tok :: acc) in
        go [] in
      let lex_single label text =
        match lex_all text with
        | [tok] -> tok
        | toks ->
          assert_failure (Printf.sprintf "%s (%S) lexed to %d tokens, expected 1"
                            label text (List.length toks)) in
      (* Every alias and its canonical spelling must lex to the exact same token. *)
      let canonical_tokens = Hashtbl.create 16 in
      List.iter (fun (alias, canonical) ->
          let t_alias = lex_single "alias" alias in
          let t_canon = lex_single "canonical" canonical in
          assert_equal
            ~msg:(Printf.sprintf "Lexer.token disagrees on %S vs %S" alias canonical)
            t_canon t_alias;
          match Hashtbl.find_opt canonical_tokens canonical with
          | None -> Hashtbl.add canonical_tokens canonical t_canon
          | Some prev -> assert_equal prev t_canon)
        aliases;
      (* Distinct canonical spellings must map to distinct lexer tokens. *)
      let seen_tokens = Hashtbl.create 16 in
      Hashtbl.iter (fun canon tok ->
          match Hashtbl.find_opt seen_tokens tok with
          | None -> Hashtbl.add seen_tokens tok canon
          | Some other ->
            assert_failure (Printf.sprintf "canonical spellings %S and %S share a lexer token"
                              other canon))
        canonical_tokens;
      (* Every canonical spelling must appear in the OCaml printers' output and
         lex to the same token when scanned from printed text. *)
      let printed_text =
        reset_state ();
        Fun.protect ~finally:reset_state (fun () ->
            let src =
              "lattice A, B\n\
               datatype Box : type * int * lattice\n\
               datacons Mk : all a, n, e [0 <= n && \\bot <= e && e <= top && e <= A \\/ B && A /\\ B <= e]. \
                 a * Integer n --> Box (a, n, e)\n\
               external f : all a, n [0 <= n]. a -> ex k [k <= n]. Box (a, k, A)" in
            let prog = Parser.program Lexer.token (Lexing.from_string src) in
            let sig_str = pr_to_str pr_program prog in
            let imp_str =
              Format.asprintf "%a" Infer.pr_cnstrnt
                (Infer.Impl ([CFalse dummy_loc], Infer.A [])) in
            sig_str ^ "\n" ^ imp_str) in
      let printed_tokens = lex_all printed_text in
      Hashtbl.iter (fun canon tok ->
          assert_bool
            (Printf.sprintf "canonical spelling %S missing from printed output:\n%s"
               canon printed_text)
            (Aux.contains printed_text canon);
          assert_bool
            (Printf.sprintf "printed output does not lex canonical token for %S" canon)
            (List.mem tok printed_tokens))
        canonical_tokens);

  "#540: parsing keeps named constructors out of Terms.sigma" >::
    (fun () ->
      reset_state ();
      let src = "datatype A\ndatacons K : Bool ⟶ A\n" in
      ignore (Parser.program Lexer.token (Lexing.from_string src));
      assert_equal None (Hashtbl.find_opt sigma (CNam "K"));
      reset_state ());

  "#592: parser refuses constructor redeclarations at the identifier" >::
    (fun () ->
      let refuse = TestFixtures.assert_constructor_refused in
      refuse ~first:2 ~line:3 "K" "datatype T\ndatacons K : T\ndatacons K : T\n";
      refuse ~first:2 ~line:4 ~column:10 "K"
        "datatype T\ndatacons K : T\ndatatype U\ntype U += K : Bool ⟶ U\n";
      refuse ~first:2 ~first_column:10 ~line:3 "K"
        "datatype T\ntype T += K : T\ndatacons K : Bool ⟶ T\n";
      refuse ~first:2 ~first_column:10 ~line:3 ~column:10 "K"
        "datatype T\ntype T += K : T\ntype T += K : T\n";
      refuse ~line:2 ~column:10 "False" "datatype T\ntype T += False : T\n";
      refuse ~line:2 "True" "datatype T\ndatacons True : T\n");
  "#592: signature refuses duplicate and built-in constructors" >::
    (fun () ->
      let refuse = TestFixtures.assert_constructor_refused ~parse:Parser.signature in
      refuse ~first:2 ~line:4 "K" "datatype T\ndatacons K : T\ndatatype U\ndatacons K : U\n";
      refuse ~line:1 "False" "datacons False : Bool\n");
  "#592: constructor names are local to a parse, even after a failure" >::
    (fun () ->
      let source = "datatype T\ndatacons K : T\n" in
      List.iter (fun parse ->
          TestFixtures.assert_constructor_refused ~parse ~first:2 ~line:3 "K"
            (source ^ "datacons K : (∃n. Integer n) ⟶ T\n");
          let check () =
            match parse Lexer.token (Lexing.from_string source) with
            | [TypConstr (_, CNam "T", _, _, _); ValConstr (_, CNam "K", _, _, _, _, _, _)] -> ()
            | _ -> assert_failure "a previous parse left pending declarations" in
          check ();
          check ())
        [Parser.program; Parser.signature]);
  "#592: check_source_sorts refuses duplicate ValConstr items" >::
    (fun () ->
      TestFixtures.assert_duplicate_program (fun () ->
          check_source_sorts TestFixtures.duplicate_program));

  "#763: check_source_sorts refuses constructors of built-in types" >::
    (fun () -> TestFixtures.assert_builtin_result_refused check_source_sorts);
  "#763: signature refuses a constructor at its built-in result" >::
    (fun () ->
      Terms.reset_state ();
      let buf = Lexing.from_string "datacons NZero : Integer 0\n" in
      match Parser.signature Lexer.token buf with
      | _ -> assert_failure "accepted NZero in a signature"
      | exception Report_toplevel (msg, Some loc) ->
        assert_equal ~printer:Fun.id
          "Cannot declare constructor NZero: Integer is a built-in type" msg;
        assert_equal 17 loc.beg_pos.pos_cnum;
        assert_equal 26 loc.end_pos.pos_cnum);
  "#660: parser refuses type redeclarations at the identifier" >::
    (fun () ->
      let refuse = TestFixtures.assert_type_refused in
      refuse ~first:1 ~line:2 "A" "datatype A\ndatatype A\n";
      refuse ~first:1 ~line:2 ~column:5 "A" "datatype A\ntype A = ..\n";
      refuse ~first:1 ~first_column:5 ~line:2 "A" "type A = ..\ndatatype A\n";
      refuse ~first:1 ~first_column:5 ~line:2 ~column:5 "A"
        "type A = ..\ntype A = .. : int\n";
      refuse ~first:1 ~line:2 ~column:14 "A"
        "datatype A\nexternal type A = \"int\"\n";
      refuse ~first:1 ~first_column:14 ~line:2 "A"
        "external type A = \"int\"\ndatatype A\n";
      refuse ~first:1 ~first_column:14 ~line:2 ~column:14 "A"
        "external type A : type = \"'a list\"\nexternal type A = \"int\"\n";
      refuse ~first:1 ~line:2 "Array"
        "datatype Array : type * int\ndatatype Array : type\n";
      refuse ~first:1 ~line:2 ~column:14 "Array"
        "datatype Array : type\nexternal type Array : type = \"'a array\"\n";
      refuse ~first:2 ~line:3 "A"
        "datacons K : A\ndatatype A\ndatatype A\n");
  "#660: parser refuses built-in type declarations" >::
    (fun () ->
      let refuse = TestFixtures.assert_type_refused in
      List.iter (fun name ->
          refuse ~line:1 name ("datatype " ^ name ^ "\n");
          refuse ~line:1 ~column:5 name ("type " ^ name ^ " = ..\n");
          refuse ~line:1 ~column:14 name ("external type " ^ name ^ " = \"int\"\n"))
        ["Tuple"; "Num"; "Integer"; "Int"; "Float"; "Bytes"; "Char"; "Bool"; "String"];
      refuse ~line:1 ~column:14 "Array" "external type Array = \"int\"\n";
      refuse ~line:1 ~column:14 "Array" "external type Array : type * int = \"'a array\"\n";
      reset_state ();
      ignore (Parser.program Lexer.token (Lexing.from_string "datatype Array : type\n"));
      ignore (Parser.program Lexer.token (Lexing.from_string "datatype Array : type * int\n"));
      ignore (Parser.program Lexer.token (Lexing.from_string "datacons K : A\ndatatype A\n"));
      reset_state ());
  "#660: signature refuses duplicate and built-in types" >::
    (fun () ->
      let refuse = TestFixtures.assert_type_refused ~parse:Parser.signature in
      refuse ~first:1 ~line:2 "A" "datatype A\ndatatype A\n";
      refuse ~first:1 ~line:2 ~column:14 "A" "datatype A\nexternal type A\n";
      refuse ~first:1 ~first_column:14 ~line:2 "A" "external type A : type\ndatatype A\n";
      refuse ~first:1 ~first_column:14 ~line:2 ~column:14 "A"
        "external type A\nexternal type A : int\n";
      refuse ~first:1 ~line:2 "Array"
        "datatype Array : type * int\ndatatype Array : type\n";
      refuse ~first:1 ~line:2 ~column:14 "Array"
        "datatype Array : type\nexternal type Array : type\n";
      refuse ~line:1 "Bool" "datatype Bool\n";
      refuse ~line:1 ~column:14 "Bool" "external type Bool\n";
      refuse ~line:1 ~column:14 "Array" "external type Array : type * int\n";
      reset_state ();
      ignore (Parser.signature Lexer.token (Lexing.from_string "datatype Array : type * int\n"));
      ignore (Parser.signature Lexer.token (Lexing.from_string "datacons K : A\ndatatype A\n"));
      reset_state ());
  "#660: type names and unary arities are local to a parse, even after a failure" >::
    (fun () ->
      let source = "datatype T\ndatacons K : T\n" in
      List.iter (fun parse ->
          TestFixtures.assert_type_refused ~parse ~first:1 ~line:3 "T"
            (source ^ "datatype T\n");
          let check () =
            match parse Lexer.token (Lexing.from_string source) with
            | [TypConstr (_, CNam "T", _, _, _); ValConstr (_, CNam "K", _, _, _, _, _, _)] -> ()
            | _ -> assert_failure "a previous parse left pending type declarations" in
          check ();
          check ())
        [Parser.program; Parser.signature];
      (* A unary type from one parse must not make a binary type of the same
         name unary in the next parse without an intervening reset_state. *)
      reset_state ();
      let unary_src = "datatype Box : type\ndatacons U : Box (Bool, Bool)\n" in
      let binary_src = "datatype Box : type * type\ndatacons B : Box (Bool, Bool)\n" in
      ignore (Parser.program Lexer.token (Lexing.from_string unary_src));
      (match Parser.program Lexer.token (Lexing.from_string binary_src) with
       | [TypConstr (_, CNam "Box", [Type_sort; Type_sort], _, _);
          ValConstr (_, CNam "B", _, _, _, CNam "Box", [_; _], _)] -> ()
       | _ -> assert_failure "unary type arity leaked across parses");
      reset_state ());
  "#660: check_source_sorts refuses duplicate and built-in types" >::
    (fun () ->
      TestFixtures.assert_duplicate_type_program (fun () ->
          check_source_sorts TestFixtures.duplicate_type_program);
      TestFixtures.assert_duplicate_type_program (fun () ->
          check_source_sorts [
            TypConstr (None, CNam "A", [Type_sort], None, TestFixtures.fixture_loc 2);
            ValConstr (None, CNam "K", [], [],
                       [TCons (CNam "A", [TCons (booltype, [])])],
                       CNam "A", [VNam (Type_sort, "a")], dummy_loc);
            TypConstr (None, CNam "A", [], None, TestFixtures.fixture_loc 4);
          ]);
      TestFixtures.assert_duplicate_type_program (fun () ->
          check_source_sorts [
            TypConstr (None, CNam "A", [], None, TestFixtures.fixture_loc 2);
            PrimVal (None, "x", ([], [], TCons (CNam "A", [TCons (booltype, [])])),
                     Aux.Right "x", dummy_loc);
            TypConstr (None, CNam "A", [Type_sort], None, TestFixtures.fixture_loc 4);
          ]);
      TestFixtures.assert_duplicate_type_program (fun () ->
          check_source_sorts [
            PrimTyp (None, CNam "A", [], "int", TestFixtures.fixture_loc 2);
            TypConstr (None, CNam "A", [], None, TestFixtures.fixture_loc 4);
          ]);
      TestFixtures.assert_builtin_type_program "Bool" (fun () ->
          check_source_sorts TestFixtures.builtin_bool_program);
      TestFixtures.assert_builtin_type_program "Array" (fun () ->
          check_source_sorts TestFixtures.external_array_program);
      ignore (check_source_sorts [
          TypConstr (None, CNam "Array", [Type_sort; Int_sort], None, dummy_loc);
          ValConstr (None, CNam "K", [], [], [], CNam "A", [], dummy_loc);
          TypConstr (None, CNam "A", [], None, dummy_loc);
        ]));

  "#540: constructor arity across Cons and PCons" >::
    (fun () ->
      reset_state ();
      let src = {|
datatype A
datacons K : (Bool, Bool) ⟶ A
let f1 = fun (K (x1, x2)) -> K (x1, x2)
datatype A2
datacons K : (Bool, Bool) ⟶ A2
datatype B
datacons K : Bool * Bool ⟶ B
let f2 = fun (K (x1, x2)) -> K (x1, x2)
datatype C
type C += K : (Bool, Bool) ⟶ C
let f3 = fun (K (x1, x2)) -> K (x1, x2)
datatype D
type D += K : D
let f4 = fun (K ()) -> K ()
|} in
      TestFixtures.assert_constructor_refused ~first:3 ~line:6 "K" src;
      let src = {|
datatype A
datacons K : (Bool, Bool) ⟶ A
let f1 = fun (K (x1, x2)) -> K (x1, x2)
datatype B
datacons Pair : Bool * Bool ⟶ B
let f2 = fun (Pair (x1, x2)) -> Pair (x1, x2)
datatype C
type C += Single : (Bool, Bool) ⟶ C
let f3 = fun (Single (x1, x2)) -> Single (x1, x2)
datatype D
type D += Empty : D
let f4 = fun (Empty ()) -> Empty ()
|} in
      let prog = Parser.program Lexer.token (Lexing.from_string src) in
      let find_let name =
        match List.find_opt (function
            | LetVal (_, PVar (x, _), _, _, _) -> x = name
            | _ -> false) prog with
        | Some (LetVal (_, _, Lam (_, [pat, [], body], _), _, _)) -> pat, body
        | _ -> assert_failure ("expected lambda binding for " ^ name) in
      (match find_let "f1" with
       | PCons (CNam "K", [PCons (CNam "Tuple", [PVar ("x1", _); PVar ("x2", _)], _)], _),
         Cons (CNam "K", [Cons (CNam "Tuple", [Var ("x1", _); Var ("x2", _)], _)], _) -> ()
       | _ -> assert_failure "f1: expected unary K taking one tuple argument");
      (match find_let "f2" with
       | PCons (CNam "Pair", [PVar ("x1", _); PVar ("x2", _)], _),
         Cons (CNam "Pair", [Var ("x1", _); Var ("x2", _)], _) -> ()
       | _ -> assert_failure "f2: expected binary Pair taking two arguments");
      (match find_let "f3" with
       | PCons (CNam "Single", [PCons (CNam "Tuple", [PVar ("x1", _); PVar ("x2", _)], _)], _),
         Cons (CNam "Single", [Cons (CNam "Tuple", [Var ("x1", _); Var ("x2", _)], _)], _) -> ()
       | _ -> assert_failure "f3: expected unary Single via type += taking one tuple argument");
      (match find_let "f4" with
       | PCons (CNam "Empty", [], _), Cons (CNam "Empty", [], _) -> ()
       | _ -> assert_failure "f4: expected nullary Empty via type +=");
      reset_state ());

  "#540: parser and check_source_sorts refuse Tuple value constructors" >::
    (fun () ->
      let assert_tuple_rejected ~label ~expected_cols parse_fn text =
        reset_state ();
        match parse_fn (Lexing.from_string text) with
        | _ -> assert_failure (label ^ ": expected Tuple constructor to be refused")
        | exception Report_toplevel (msg, Some loc) ->
          assert_equal ~msg:label ~printer:Fun.id
            "Cannot declare constructor Tuple: Tuple is the built-in tuple constructor" msg;
          let col_beg = loc.beg_pos.Lexing.pos_cnum - loc.beg_pos.Lexing.pos_bol in
          let col_end = loc.end_pos.Lexing.pos_cnum - loc.end_pos.Lexing.pos_bol in
          assert_equal ~msg:(label ^ " line") ~printer:string_of_int 2 loc.beg_pos.Lexing.pos_lnum;
          assert_equal ~msg:(label ^ " cols")
            ~printer:(fun (a, b) -> Printf.sprintf "%d-%d" a b)
            expected_cols (col_beg, col_end)
        | exception Report_toplevel (msg, None) ->
          assert_failure (label ^ ": expected located error, got " ^ msg) in
      let parse_prog = Parser.program Lexer.token in
      let parse_sig = Parser.signature Lexer.token in
      assert_tuple_rejected ~label:"datacons nullary Tuple" ~expected_cols:(9, 14)
        parse_prog "datatype T\ndatacons Tuple : T\n";
      assert_tuple_rejected ~label:"datacons arg Tuple" ~expected_cols:(9, 14)
        parse_prog "datatype T\ndatacons Tuple : Bool ⟶ T\n";
      assert_tuple_rejected ~label:"type += nullary Tuple" ~expected_cols:(10, 15)
        parse_prog "datatype T\ntype T += Tuple : T\n";
      assert_tuple_rejected ~label:"type += arg Tuple" ~expected_cols:(10, 15)
        parse_prog "datatype T\ntype T += Tuple : Bool ⟶ T\n";
      assert_tuple_rejected ~label:"signature datacons Tuple" ~expected_cols:(9, 14)
        parse_sig "datatype T\ndatacons Tuple : T\n";
      (* Programmatic ValConstr named Tuple fails closed in check_source_sorts too. *)
      reset_state ();
      (match check_source_sorts [
           TypConstr (None, CNam "T", [], None, dummy_loc);
           ValConstr (None, CNam "Tuple", [], [], [], CNam "T", [], dummy_loc);
         ] with
       | _ -> assert_failure "check_source_sorts: expected Tuple constructor to be refused"
       | exception Report_toplevel (msg, _) ->
         assert_equal ~printer:Fun.id
           "Cannot declare constructor Tuple: Tuple is the built-in tuple constructor" msg);
      reset_state ());

  "#678: function ? and efunction ? preserve hole order and print-reparse structure" >::
    (fun () ->
      let parse_prog s =
        reset_state ();
        Parser.program Lexer.token (Lexing.from_string s) in
      let hole_offsets item =
        List.map (fun l -> l.beg_pos.Lexing.pos_cnum) (struct_item_holes item) in
      let order_src = {|
let f1 = (function ?) ?
let f2 = (efunction ?) ?
let f3 = match ? with ?
let f4 = ematch ? with ?
let f5 = fun x -> if x <= ? && ? <= x then 1 else 2
let f6 = fun x -> eif x <= ? && ? <= x then 1 else 2
|} in
      let order_prog = parse_prog order_src in
      assert_equal ~printer:string_of_int 6 (List.length order_prog);
      List.iter (fun item ->
          match hole_offsets item with
          | [a; b] ->
            assert_bool
              (Printf.sprintf "expected source order %d < %d" a b)
              (a < b)
          | offs ->
            assert_failure
              (Printf.sprintf "expected 2 holes, got %d" (List.length offs)))
        order_prog;
      let roundtrip_src = {|
let a = function ?
let b = efunction ?
let c = fun x -> function ?
let d = fun x -> efunction ?
let e = function | _ -> ?
let f = efunction | _ -> ?
let g = (function ?) ?
let h = (efunction ?) ?
let i = match ? with ?
let j = ematch ? with ?
let k = (match ? with ?) True
let l = (ematch ? with ?) True
let m = (if ? then (fun x -> x) else (fun x -> x)) True
|} in
      let prog1 = parse_prog roundtrip_src in
      let printed = Format.asprintf "%a" pr_program prog1 in
      assert_bool ("fun x -> function ? was flattened:\n" ^ printed)
        (Aux.contains printed "(fun x -> (function ?))");
      assert_bool ("fun x -> efunction ? lost efunction ?:\n" ^ printed)
        (Aux.contains printed "(fun x -> (efunction ?))");
      assert_bool ("an applied if ? became a function:\n" ^ printed)
        (Aux.contains printed "(if ? then");
      let prog2 = parse_prog printed in
      let classify item =
        let cases = struct_item_holes ~filter:(function Cases _ -> true | _ -> false) item in
        let fills = struct_item_holes ~filter:(function Fill -> true | _ -> false) item in
        List.length cases, List.length fills in
      let actual = List.map classify prog2 in
      assert_equal
        ~printer:(fun xs ->
            String.concat "; " (List.map (fun (c, f) -> Printf.sprintf "(%d,%d)" c f) xs))
        [1, 0; 1, 0; 1, 0; 1, 0; 0, 1; 0, 1; 1, 1; 1, 1; 1, 1; 1, 1; 1, 1; 1, 1; 0, 0]
        actual;
      (* Applied function splits keep Cases before Fill and span only the function,
         whereas explicit match splits keep Fill before Cases and span the whole App. *)
      let check_pair ~cases_first ~same_as_app item =
        let cases = struct_item_holes ~filter:(function Cases _ -> true | _ -> false) item in
        let fills = struct_item_holes ~filter:(function Fill -> true | _ -> false) item in
        (match cases, fills with
         | [c_loc], [f_loc] ->
           let c_pos = c_loc.beg_pos.Lexing.pos_cnum in
           let f_pos = f_loc.beg_pos.Lexing.pos_cnum in
           assert_bool "hole order after print-reparse"
             (if cases_first then c_pos < f_pos else f_pos < c_pos)
         | _ -> assert_failure "expected one Cases and one Fill hole");
        match item with
        | LetVal (_, _, App ((Lam (_, [One _, [], Hole (Cases whole, _)], _)
                             | ExLam (_, [One _, [], Hole (Cases whole, _)], _)), _, app_loc), _, _) ->
          assert_equal ~msg:"Cases span vs App span" ~printer:string_of_bool
            same_as_app (whole = app_loc)
        | _ -> assert_failure "expected App of split lambda after print-reparse" in
      let check_applied_match item =
        let cases = struct_item_holes ~filter:(function Cases _ -> true | _ -> false) item in
        let fills = struct_item_holes ~filter:(function Fill -> true | _ -> false) item in
        (match cases, fills with
         | [c_loc], [f_loc] ->
           assert_bool "applied match split keeps Fill before Cases"
             (f_loc.beg_pos.Lexing.pos_cnum < c_loc.beg_pos.Lexing.pos_cnum)
         | _ -> assert_failure "expected one Cases and one Fill hole");
        match item with
        | LetVal (_, _, App (
            App ((Lam (_, [One _, [], Hole (Cases whole, _)], _)
                 | ExLam (_, [One _, [], Hole (Cases whole, _)], _)),
                 Hole (Fill, _), inner_loc),
            Cons (CNam "True", [], _), outer_loc), _, _) ->
          assert_equal ~msg:"inner split Cases span equals inner App span" ~printer:string_of_bool
            true (whole = inner_loc);
          assert_equal ~msg:"inner split Cases span excludes outer arg" ~printer:string_of_bool
            false (whole = outer_loc)
        | _ -> assert_failure "expected App (explicit split, True) after print-reparse" in
      (match List.filteri (fun idx _ -> idx >= 6) prog2 with
       | [g; h; i; j; k; l; _] ->
         check_pair ~cases_first:true ~same_as_app:false g;
         check_pair ~cases_first:true ~same_as_app:false h;
         check_pair ~cases_first:false ~same_as_app:true i;
         check_pair ~cases_first:false ~same_as_app:true j;
         check_applied_match k;
         check_applied_match l
       | _ -> assert_failure "expected 6 application split items and an if");
      reset_state ());
  "#679: field split ?[name] parse, print-reparse, PAnd precedence, and syntax refusals" >:: (fun () ->
      let parse_prog src =
        reset_state ();
        Parser.program Lexer.token (Lexing.from_string src) in
      let roundtrip_src = {|
datatype Tree
datacons Leaf : Tree
datacons Branch : Tree * Tree ⟶ Tree
datatype Box : type
datacons Box : ∀a. a ⟶ Box a

let a = function | Branch (l, r) -> ?[l]
let b = function Branch (l, r) -> ?[l] | Leaf -> 0
let c = efunction | Branch (l, r) -> ?[l]
let d = fun t -> match t with | Branch (l, r) -> ?[l]
let e = fun t -> ematch t with | Branch (l, r) -> ?[l]
let f = fun a -> function Branch (l, r) -> ?[l]
let g = fun t -> match t with | (Branch (l, r)) -> ?[l]
let h = fun x t -> match t with | Branch (l, r) when x <= 1 -> ?[l] | Leaf -> 0
let i = fun t -> match t with | Branch (l, r) when ? -> ?[l] | Leaf -> 0
let j = fun p -> match p with | ((Leaf as l), r) -> l | _ -> Leaf
let k = fun t -> match t with | Branch ((Leaf as l), r) -> l | Leaf -> Leaf
let m = fun b -> match b with | Box ((Leaf as l), r) -> l | _ -> Leaf
let n = fun t -> match t with | Branch (((Leaf as l) as l2), r) -> l2 | Leaf -> Leaf
|} in
      let prog1 = parse_prog roundtrip_src in
      let printed = Format.asprintf "%a" pr_program prog1 in
      assert_bool ("single-arm function ?[l] turned into fun:\n" ^ printed)
        (not (Aux.contains printed "(fun (Branch (l, r)) -> ?[l])")
         && Aux.contains printed "(function Branch (l, r) -> ?[l])");
      assert_bool ("single-arm match ?[l] turned into let:\n" ^ printed)
        (not (Aux.contains printed "let Branch (l, r) = t in ?[l]")
         && Aux.contains printed "(match t with Branch (l, r) -> ?[l])");
      assert_bool ("fun a -> function Branch (l, r) -> ?[l] flattened:\n" ^ printed)
        (Aux.contains printed "(fun a -> (function Branch (l, r) -> ?[l]))");
      assert_bool ("tuple first-position PAnd missing parens:\n" ^ printed)
        (Aux.contains printed "((Leaf as l), r)");
      assert_bool ("constructor first-position PAnd missing parens:\n" ^ printed)
        (Aux.contains printed "Branch ((Leaf as l), r)");
      assert_bool ("unary-constructor tuple first-position PAnd missing parens:\n" ^ printed)
        (Aux.contains printed "Box ((Leaf as l), r)");
      assert_bool ("nested left PAnd missing parens:\n" ^ printed)
        (Aux.contains printed "Branch (((Leaf as l) as l2), r)");
      let prog2 = parse_prog printed in
      let count_field item =
        List.length (struct_item_holes
                       ~filter:(function Field_split _ -> true | _ -> false) item) in
      let count_guard item =
        List.length (struct_item_holes
                       ~filter:(function Guard _ -> true | _ -> false) item) in
      let val_items = List.filter (function LetVal _ -> true | _ -> false) prog2 in
      assert_equal
        ~printer:(fun xs ->
            String.concat "; " (List.map (fun (f, g) -> Printf.sprintf "(%d,%d)" f g) xs))
        [1, 0; 1, 0; 1, 0; 1, 0; 1, 0; 1, 0; 1, 0; 1, 0; 1, 1; 0, 0; 0, 0; 0, 0; 0, 0]
        (List.map (fun it -> count_field it, count_guard it) val_items);
      (* Syntax-level selection refusals. *)
      let assert_parse_refuses label needle src =
        try
          ignore (parse_prog src);
          assert_failure (label ^ ": expected parse refusal")
        with
        | Defs.Report_toplevel (msg, Some _) ->
          assert_bool (label ^ ": got " ^ msg) (Aux.contains msg needle)
        | Parsing.Parse_error when needle = "Syntax error" -> () in
      let tree_hdr = "datatype Tree\ndatacons Leaf : Tree\ndatacons Branch : Tree * Tree ⟶ Tree\n" in
      assert_parse_refuses "missing binder" "not bound by this arm's pattern"
        (tree_hdr ^ "let f = fun l t -> match t with | Branch (x, r) -> ?[l]\n");
      assert_parse_refuses "duplicate binder" "This pattern binds l twice"
        (tree_hdr ^ "let f = function | Branch (l, l) -> ?[l]\n");
      assert_parse_refuses "root binder" "at the root of the pattern"
        (tree_hdr ^ "let f = function | l -> ?[l]\n");
      assert_parse_refuses "root as-lhs binder" "at the root of the pattern"
        (tree_hdr ^ "let f = function | l as a -> ?[l]\n");
      assert_parse_refuses "as-rhs binder" "right-hand side of an as-pattern"
        (tree_hdr ^ "let f = function | Branch (x as l, r) -> ?[l]\n");
      assert_parse_refuses "fun rejects ?[x]" "must be the entire body of a match"
        "let f = fun (a, b) -> ?[a]\n";
      assert_parse_refuses "let rejects ?[x]" "must be the entire body of a match"
        "let f = fun p -> let (a, b) = p in ?[a]\n";
      assert_parse_refuses "trailing + 1 rejects ?[x]" "must be the entire body of a match"
        "let f = fun p -> match p with | (b, x) -> ?[b] + 1\n";
      assert_parse_refuses "trailing comma rejects ?[x]" "must be the entire body of a match"
        "let f = fun p -> match p with | (b, x) -> ?[b], 1\n";
      assert_parse_refuses "parenthesised (?[x]) rejected" "must be the entire body of a match"
        "let f = fun p -> match p with | (b, x) -> (?[b])\n";
      let delimited = parse_prog "let f = fun p -> (match p with | (b, x) -> ?[b]) + 1\n" in
      assert_equal ~msg:"delimited match + 1 keeps Field_split" ~printer:string_of_int 1
        (List.length (List.concat_map
                        (struct_item_holes ~filter:(function Field_split _ -> true | _ -> false))
                        delimited));
      reset_state ());

  "#989: Interface reader classifies val kinds, isolates registries, and validates schemes" >::
    (fun () ->
      let saved_fname = !Defs.current_file_name in
      Fun.protect ~finally:(fun () ->
          Defs.current_file_name := saved_fname;
          reset_state ()) @@ fun () ->
      reset_state ();
      let src_prog =
        "order Low <= High\n\
         lattice Read <= Write\n\
         datatype Box : type * int\n\
         datacons MkBox : ∀a, n[0 ≤ n]. a * Integer n ⟶ Box (a, n)\n\
         external mk_src : ∀n. Integer n → ∃k[0 ≤ k]. Integer k\n\
         let id x = x\n" in
      Defs.current_file_name := "source.gadt";
      let prog_items = Parser.program Lexer.token (Lexing.from_string src_prog) in
      let all_ex_before = !Terms.all_ex_types in
      let sigma_count_before = Hashtbl.length Terms.sigma in
      let extype_id_before = !Terms.extype_id in
      let order_before = OrderDefs.current_order () in
      let lattice_before = LatticeDefs.current_lattice () in
      let iface_text =
        "order Low <= High\n\
         lattice Read <= Write\n\
         datatype Box : type * int\n\
         external ext_f : ∀n. Integer n → ∃k[0 ≤ k]. Integer k\n\
         external val ext_v : ∀n. Integer n → ∃k[1 ≤ k]. Integer k\n\
         val keep : ∀a, n[0 ≤ n]. Box (a, n) → ∃k[0 ≤ k]. Integer k\n\
         val nested_ex : ∀n. Integer n → ∃k[0 ≤ k]. ∃j[k ≤ j]. Integer j\n" in
      let stale_iface_text =
        "order Low <= UnknownOrd\n\
         lattice Read <= UnknownLat\n\
         datatype Box : type\n\
         datatype Ghost\n\
         val bad_arity : Box Bool → Bool\n\
         val bad_type : Ghost → Bool\n\
         val bad_order : ∀o[o ≤ UnknownOrd]. Integer 0 → Bool\n\
         val bad_lattice : ∀e[UnknownLat ≤ e]. Integer 0 → Bool\n" in
      let iface = Interface.parse_string ~file:"source.gadti" iface_text in
      let stale_iface = Interface.parse_string ~file:"stale.gadti" stale_iface_text in
      (* Parsing the interface must not mutate global registries or posets,
         while advancing [extype_id] so package IDs stay disjoint. *)
      assert_equal ~msg:"current_file_name restored" ~printer:Fun.id
        "source.gadt" !Defs.current_file_name;
      assert_equal ~msg:"all_ex_types unchanged by Interface.parse_string"
        all_ex_before !Terms.all_ex_types;
      assert_equal ~msg:"sigma size unchanged by Interface.parse_string"
        ~printer:string_of_int sigma_count_before (Hashtbl.length Terms.sigma);
      assert_bool "extype_id must advance past source IDs"
        (!Terms.extype_id > extype_id_before);
      assert_equal ~msg:"order poset restored"
        (OrderDefs.poset_elements order_before)
        (OrderDefs.poset_elements (OrderDefs.current_order ()));
      assert_equal ~msg:"lattice poset restored"
        (LatticeDefs.poset_elements lattice_before)
        (LatticeDefs.poset_elements (LatticeDefs.current_lattice ()));
      let find_entry iface name =
        List.find (fun (e : Interface.val_entry) -> e.ve_name = name) iface.Interface.values in
      assert_equal ~msg:"external classified as Sig_external"
        Sig_external (find_entry iface "ext_f").ve_kind;
      assert_equal ~msg:"external val classified as Sig_external_val"
        Sig_external_val (find_entry iface "ext_v").ve_kind;
      assert_equal ~msg:"val classified as Sig_val"
        Sig_val (find_entry iface "keep").ve_kind;
      let nested_entry = find_entry iface "nested_ex" in
      assert_equal ~msg:"nested_ex carries two existential package pairs (4 items)"
        ~printer:string_of_int 4 (List.length nested_entry.ve_extypes);
      (* Compatibility validation against source declarations. *)
      let lookup = Terms.index_sorts (List.filter_map (function
          | TypConstr (_, name, sorts, _, _) | PrimTyp (_, name, sorts, _, _) ->
            Some (name, sorts)
          | _ -> None) prog_items) in
      let order = Terms.order_of_struct_items prog_items in
      let lattice = Terms.lattice_of_struct_items prog_items in
      let check iface name =
        Interface.validate_scheme_in_program ~whole:true ~lookup ~order ~lattice (find_entry iface name) in
      assert_equal ~msg:"keep validates" (Ok ()) (check iface "keep");
      assert_equal ~msg:"nested_ex validates" (Ok ()) (check iface "nested_ex");
      (match check stale_iface "bad_arity" with
       | Error msg -> assert_bool msg (Aux.contains msg "Type arity mismatch")
       | Ok () -> assert_failure "expected arity mismatch refusal");
      (match check stale_iface "bad_type" with
       | Error msg -> assert_bool msg (Aux.contains msg "Undeclared type constructor Ghost")
       | Ok () -> assert_failure "expected unknown type refusal");
      (match check stale_iface "bad_order" with
       | Error msg -> assert_bool msg (Aux.contains msg "Undeclared order element")
       | Ok () -> assert_failure "expected unknown order element refusal");
      (match check stale_iface "bad_lattice" with
       | Error msg -> assert_bool msg (Aux.contains msg "Undeclared lattice constant")
       | Ok () -> assert_failure "expected unknown lattice constant refusal");
      (* Activating [nested_ex] registers only its two packages. *)
      let spliced = Interface.activate_entry nested_entry in
      assert_equal ~printer:string_of_int 4 (List.length spliced);
      assert_equal ~printer:string_of_int
        (List.length all_ex_before + 2) (List.length !Terms.all_ex_types);
      assert_equal ~printer:string_of_int
        (sigma_count_before + 2) (Hashtbl.length Terms.sigma));

  "#1433: Interface reader takes what is left out from the context, and leaves nothing behind" >::
    (fun () ->
      let saved_fname = !Defs.current_file_name in
      Fun.protect ~finally:(fun () ->
          Defs.current_file_name := saved_fname;
          reset_state ()) @@ fun () ->
      reset_state ();
      Defs.current_file_name := "source.gadt";
      let context = Parser.program Lexer.token (Lexing.from_string
          "order Low <= High\n\
           lattice Read <= Write\n\
           datatype Box : type\n\
           datatype Level : order\n\
           datatype Mode : lattice\n\
           external f : Int → ∃k[0 ≤ k]. Integer k\n") in
      let state () =
        !Defs.current_file_name, !Terms.all_ex_types, Hashtbl.length Terms.sigma,
        OrderDefs.(poset_elements (current_order ())),
        LatticeDefs.(poset_elements (current_lattice ())), !Terms.parser_context in
      let before = state () in
      let types iface = List.map (fun (e : Interface.val_entry) ->
          pr_to_str pr_typscheme e.ve_scheme) iface.Interface.values in
      let read ?context text =
        let iface = Interface.parse_string ~file:"source.gadti" ?context text in
        assert_bool "state restored" (state () = before);
        iface in
      let assert_types = assert_equal ~printer:(String.concat "; ") in
      let iface = read ~context
          "datatype Bag : type\n\
           val pair : Box (Bool, Int) → Bag (Bool, Int)\n\
           val index : Level Low → Mode Write → Mode ⊥\n" in
      assert_types ["Box ((Bool, Int)) → Bag ((Bool, Int))"; "Level Low → Mode Write → Mode ⊥"]
        (types iface);
      (match iface.items with
       | [TypConstr (_, CNam "Bag", _, _, _); PrimVal _; PrimVal _] -> ()
       | _ -> assert_failure "the items must be those of the interface alone");
      let index = List.nth iface.values 1 in
      (match index.ve_scheme with
       | _, _, Fun (TCons (_, [Alien (Order_term _)]),
                    Fun (TCons (_, [Alien (Lattice_term _)]),
                         TCons (_, [Alien (Lattice_term _)]))) -> ()
       | _ -> assert_failure "the constants must be indices");
      (* One of the interface's own declarations hides the context's. *)
      assert_types ["Box (Bool, Int)"]
        (types (read ~context "datatype Box : type * type\nval pair : Box (Bool, Int)\n"));
      List.iter (fun (label, text) ->
          (match Interface.parse_string ~file:"bad.gadti" ~context text with
           | _ -> assert_failure (label ^ ": expected a refusal")
           | exception Defs.Report_toplevel _ -> ());
          assert_bool (label ^ ": state restored") (state () = before))
        ["syntax", "val pair : Box (Bool, Int) →\n";
         "sorts", "datatype Own : int\nval f : Own Bool → (∃k. Integer k)\n"];
      (* Without the context, the types are read as before. *)
      assert_types ["Box (Bool, Int)"] (types (read "val pair : Box (Bool, Int)\n")));

  "#1107: index arithmetic past the source range reads without an overflow" >:: (fun () ->
      (* The read-back of a regenerated interface expects only errors of the
         reader itself. [low] is [min_int], whose opposite does not fit. *)
      reset_state ();
      let low = Printf.sprintf "-2 * %d" (1 lsl 61) and high = string_of_int max_int in
      List.iter (fun atom ->
          let text = Printf.sprintf "val f : ∀k, n[%s]. Integer n → Integer k\n" atom in
          assert_equal ~msg:atom ~printer:string_of_int 1
            (List.length (Interface.parse_string text).Interface.values))
        ["k = n - " ^ low ^ " * n";
         "k = -(" ^ low ^ " * n)";
         "k = " ^ high ^ " n + " ^ high ^ " n";
         "k = " ^ high ^ " * " ^ high ^ " * n";
         "k = min (" ^ low ^ " * n, " ^ low ^ ")";
         "k ≤ max (" ^ low ^ " * n, " ^ high ^ " * " ^ high ^ ")"]);

  "#989: Interface scheme check matches existential arguments by role, not parameter order" >::
    (fun () ->
      let saved_fname = !Defs.current_file_name in
      Fun.protect ~finally:(fun () ->
          Defs.current_file_name := saved_fname;
          reset_state ()) @@ fun () ->
      reset_state ();
      (* Package parameters are sorted by name, so after swapping [m] and
         [n] they align by name but not by role; the ordinary arguments
         after the package fix the roles. *)
      let published_text =
        "val f : ∀m, n[n ≤ m]. (∃k[n ≤ k ∧ k ≤ m]. Integer k) → Integer m → Integer n → Integer m\n" in
      let written_text =
        "val f : ∀n, m[m ≤ n]. (∃k[m ≤ k ∧ k ≤ n]. Integer k) → Integer n → Integer m → Integer n\n" in
      let entry text file =
        List.hd (Interface.parse_string ~file text).Interface.values in
      let published = entry published_text "published.gadti" in
      let written = entry written_text "written.gadti" in
      ignore (Interface.activate_entry published);
      let outcome =
        Contract.check_interface_scheme
          ~written_packages:(Interface.packages_of_entry written)
          ~written:written.ve_scheme ~published:published.ve_scheme () in
      assert_bool "alpha-renamed scheme with an existential argument must be Satisfied"
        (outcome = Contract.Satisfied));

]

