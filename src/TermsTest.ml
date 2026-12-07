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

let tests = "Terms" >::: [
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
    assert_equal ~cmp:Aux.equal_modulo_layout ~printer:Fun.id
      "datacons P : ∀i, n[i = n ∧ min|max (0, -i)]. Pair (i, n)"
      (Format.asprintf "%a" pr_signature [item]));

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


]

