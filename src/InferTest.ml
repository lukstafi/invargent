(** Inferring and normalizing formulas tests for InvarGenT.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)
open OUnit
open Infer
open Aux

let tests = "Infer" >::: [

  "#754: package bounds use only the premises and surviving atoms" >:: (fun () ->
    let open Defs in
    let open Terms in
    let open NumDefs in
    let i = VNam (Int_sort, "i") and n = VNam (Int_sort, "n") in
    let x = Lin (1,1,i) and y = Lin (1,1,n) in
    let int k = Cst (k,1) in
    let atom a = A (Num_atom a) in
    let le a b = atom (Leq (a,b,dummy_loc)) in
    let simplify premise guard =
      let body = [i], guard, TVar i in
      let _, result, _ = Option.value ~default:body
          (Contract.simplify_package ~premise body) in
      result in
    let weak = le (int 3) x and strong = le (add y (int 3)) x in
    assert_equal [weak; strong] (simplify [] [weak; strong]);
    assert_equal [strong] (simplify [le (int 0) y] [weak; strong; strong]);
    let a = diff x y and b = diff x (int 1) in
    List.iter (fun extremum ->
        assert_equal [extremum] (simplify [] [extremum]))
      [atom (Opti (a,b,dummy_loc)); atom (Subopti (a,b,dummy_loc))];
    let larger = add a (int 1) in
    List.iter (fun (l,r) ->
        assert_equal [le x y] (simplify [] [atom (Subopti (l,r,dummy_loc))]);
        assert_equal [atom (Eq (add x (int 1),y,dummy_loc))]
          (simplify [] [atom (Opti (l,r,dummy_loc))]))
      [a,larger; larger,a]);

  "#754: coefficient overflow during package instantiation keeps the original guard" >:: (fun () ->
    let open Defs in
    let open Terms in
    let open NumDefs in
    let i = VNam (Int_sort, "i") and n = VNam (Int_sort, "n") in
    let bound = A (Num_atom (Leq (Cst (0,1), Lin (max_int,1,i), dummy_loc))) in
    let guard = [bound; bound] in
    let decl = [i], guard, [TVar i], Extype 1, [TVar i] in
    let instance scale =
      let args = [Alien (Num_term (Lin (scale,1,n)))] in
      ([n], [], TCons (Extype 1, args)), args in
    let scheme, args = instance 1 in
    (match package_view scheme args decl with
     | Some (_, [_], _) -> ()
     | _ -> assert_failure "the unscaled instance should drop one duplicate");
    let scheme, args = instance 2 in
    TestFixtures.assert_overflow (fun () -> package_body scheme args decl);
    assert_equal ~msg:"no replacement for the original guard" None (package_view scheme args decl));

  "#754: an outer premise cannot capture a hidden index" >:: (fun () ->
    let open Defs in
    let open Terms in
    let i = VNam (Int_sort, "i") in
    let premise = [A (Num_atom (NumDefs.Leq (Cst (0,1), Lin (1,1,i), dummy_loc)))] in
    match package_body ([i], premise, TVar i) []
            ([i], premise, [TVar i], Extype 1, []) with
    | Some ([j], guard, TVar k) ->
      assert_bool "fresh payload" (j = k && i <> j);
      assert_equal None (Contract.simplify_package ~premise ([j], guard, TVar k))
    | _ -> assert_failure "missing package");

  "#388: prenexize records an outer universal and its nested existential" >:: (fun () ->
    let open Defs in
    let k = VNam (Int_sort, "k") and n = VNam (Int_sort, "n") in
    let q, _ = prenexize (All (VarSet.singleton k, Ex (VarSet.singleton n, And []))) in
    assert_bool "k is universal" (q.uni_v k);
    assert_bool "n is existential" (not (q.uni_v n));
    assert_equal Left_of (q.cmp_v k n);
    assert_bool "k encloses n" (q.upward_of k n));

  "#1290: a universal encloses the ones below it in its block" >:: (fun () ->
    let open Defs in
    let index name = VNam (Int_sort, name) in
    let outer = index "outer" and inner = index "inner" and sibling = index "sibling" in
    let all v body = All (VarSet.singleton v, body) in
    let q, _ = prenexize (And [all sibling (And []); all outer (all inner (And []))]) in
    List.iter (fun v -> assert_equal Same_quant (q.cmp_v v inner)) [outer; sibling];
    assert_bool "outer encloses inner" (q.upward_of outer inner);
    assert_bool "inner does not enclose outer" (not (q.upward_of inner outer));
    assert_bool "a sibling encloses nothing" (not (q.upward_of sibling inner)));

  "#149: recursive_answer publishes held nonlinear residual equations on the interface" >::
    (fun () ->
      Terms.reset_state ();
      Infer.reset_state ();
      let open Defs in
      let open Terms in
      let open NumDefs in
      let loc = dummy_loc in
      let delta = Defs.delta in
      let n = VNam (Int_sort, "n") in
      let m = VNam (Int_sort, "m") in
      let local_k = VNam (Int_sort, "k") in
      let shape = TCons (CNam "Pair", [TVar n; TVar m]) in
      let iface_eq = A (Num_atom (Eq (Mul [Lin (1, 1, n); Lin (1, 1, m)], Cst (1, 1), loc))) in
      let local_eq = A (Num_atom (Eq (Mul [Lin (1, 1, n); Lin (1, 1, local_k)], Cst (2, 1), loc))) in
      let residual = [Eqty (TVar delta, shape, loc); iface_eq; local_eq] in
      let predicates = [0, ([delta], [])] in
      let _, _, _, (_, published_phi, published_ty) =
        recursive_answer [] loc 0 (empty_q, residual, predicates) in
      let num_phi =
        List.filter_map (function A (Num_atom a) -> Some a | _ -> None) published_phi in
      assert_bool "published scheme retains interface nonlinear equation n * m = 1"
        (num_phi <> [] &&
         NumLogic.implies_cnj (NumLogic.satisfiable_exn num_phi)
           [Eq (Mul [Lin (1, 1, n); Lin (1, 1, m)], Cst (1, 1), loc)]);
      assert_bool "branch-local nonlinear equation stays out of published scheme"
        (not (VarSet.mem local_k (Terms.fvs_formula published_phi)));
      assert_bool "published type preserves Pair shape"
        (match published_ty with TCons (CNam "Pair", [_; _]) -> true | _ -> false));

  "#594: recursive_answer keeps the written input when the result reuses its name" >::
    (fun () ->
      let open Defs in
      let open Terms in
      let open LatticeDefs in
      let lat = match extend_poset empty_poset [["A"]] with
        | Ok p -> p | Error msg -> assert_failure msg in
      with_lattice lat (fun () ->
        let e = VNam (Lattice_sort, "e") in
        let arg = VId (Lattice_sort, 1) and res = VId (Lattice_sort, 2) in
        let cap v = TCons (CNam "Cap", [TVar v]) in
        let leq a v = Terms.A (Lattice_atom (Leq (a, LVar v, dummy_loc))) in
        let written = [leq (Const "A") e] in
        let residual = [Terms.A (Lattice_atom (Eq (LVar e, LVar arg, dummy_loc)))] in
        (* Naming the result first gives it the written input's name. *)
        let answer = [res; arg],
          [Eqty (TVar delta, Fun (cap arg, cap res), dummy_loc);
           leq Top res; leq (Const "A") arg] in
        let q = { empty_q with uni_v = (fun v -> v = arg || v = res) } in
        let nice, residual_sb, sb, (_, _, ty) =
          recursive_answer ~written [e] dummy_loc 0 (q, residual, [0, answer]) in
        assert_equal ~msg:"result renamed to e" e (VarMap.find res nice);
        assert_equal ~msg:"residual maps e to the argument" (TVar arg) (subst_typ residual_sb (TVar e));
        let input = subst_typ sb (TVar e) in
        assert_equal ~msg:"result elimination overwrote the input" (TVar arg) input;
        assert_equal (Fun (TCons (CNam "Cap", [hvsubst_typ nice input]),
                           TCons (CNam "Cap", [Alien (Lattice_term Top)]))) ty;
        (* A compound input can leave e free in the image of another
           variable. Neither a published nor an eliminated name may capture it. *)
        let alias = VId (Lattice_sort, 3) in
        let residual = [Terms.A (Lattice_atom (Eq (LVar alias, LVar e, dummy_loc)))] in
        let nice, residual_sb, sb, _ =
          recursive_answer [e] dummy_loc 0 (q, residual, [0, answer]) in
        assert_equal (TVar e) (subst_typ residual_sb (TVar alias));
        assert_equal ~msg:"result elimination rewrote the residual image"
          (TVar e) (subst_typ sb (TVar alias));
        assert_bool "surviving e is reserved" (not (List.mem e (varmap_codom nice)))));

  "#539: recursive_answer keeps held nonlinear v = t equations on the interface" >::
    (fun () ->
      let open Defs in
      let open Terms in
      let open NumDefs in
      let loc = dummy_loc in
      let delta = Defs.delta in
      let right_of lhss others =
        {
          empty_q with
          uni_v = (fun v -> List.mem v lhss);
          cmp_v = (fun a b ->
              if a = b then Same_quant
              else if List.mem a lhss && List.mem b others then Right_of
              else if List.mem b lhss && List.mem a others then Left_of
              else Same_quant);
        } in
      let check_held_v_eq ~label ~written ~q ~pred_vs ~shape ~eq ~local_var ~extra_residual =
        Terms.reset_state ();
        Infer.reset_state ();
        let residual =
          Eqty (TVar delta, shape, loc) :: A (Num_atom eq) :: extra_residual in
        let predicates = [0, (delta :: pred_vs, [])] in
        let _, _, _, (_, published_phi, published_ty) =
          recursive_answer ~written [] loc 0 (q, residual, predicates) in
        let num_phi =
          List.filter_map (function A (Num_atom a) -> Some a | _ -> None) published_phi in
        assert_bool (label ^ ": published scheme retains held nonlinear v = t equation")
          (num_phi <> [] &&
           NumLogic.implies_cnj (NumLogic.satisfiable_exn num_phi) [eq]);
        Option.iter (fun lv ->
            assert_bool (label ^ ": branch-local nonlinear v = t stays out of published scheme")
              (not (VarSet.mem lv (Terms.fvs_formula published_phi))))
          local_var;
        assert_equal ~msg:(label ^ ": published type preserves shape")
          ~printer:(pr_to_str Terms.pr_ty) shape published_ty in
      (* Rational [x = y * z] held because [x] is universal and ordered before [y, z]. *)
      let x = VNam (Num_sort, "x")
      and y = VNam (Num_sort, "y")
      and z = VNam (Num_sort, "z")
      and local_w = VNam (Num_sort, "w") in
      check_held_v_eq
        ~label:"rational x = y * z"
        ~written:[]
        ~q:(right_of [x; local_w] [y; z])
        ~pred_vs:[x]
        ~shape:(TCons (CNam "Triple", [TVar x; TVar y; TVar z]))
        ~eq:(Eq (Lin (1, 1, x), Mul [Lin (1, 1, y); Lin (1, 1, z)], loc))
        ~local_var:(Some local_w)
        ~extra_residual:[
          A (Num_atom (Eq (Lin (1, 1, local_w), Mul [Lin (1, 1, y); Lin (1, 1, y)], loc)));
        ];
      (* Integer [k = n * m] held because [k] is universal and ordered before [n, m]. *)
      let k = VNam (Int_sort, "k")
      and n = VNam (Int_sort, "n")
      and m = VNam (Int_sort, "m")
      and local_j = VNam (Int_sort, "j") in
      check_held_v_eq
        ~label:"integer k = n * m"
        ~written:[]
        ~q:(right_of [k; local_j] [n; m])
        ~pred_vs:[k]
        ~shape:(TCons (CNam "Triple", [TVar k; TVar n; TVar m]))
        ~eq:(Eq (Lin (1, 1, k), Mul [Lin (1, 1, n); Lin (1, 1, m)], loc))
        ~local_var:(Some local_j)
        ~extra_residual:[
          A (Num_atom (Eq (Lin (1, 1, local_j), Mul [Lin (1, 1, n); Lin (1, 1, n)], loc)));
        ];
      (* Mixed-sort [k = x * y] held by sort restriction with [k] only in [written]. *)
      let q_mixed = { (right_of [k] [x; y]) with uni_v = (fun _ -> false) } in
      check_held_v_eq
        ~label:"mixed-sort k = x * y with k only in written"
        ~written:[A (Num_atom (Leq (Cst (0, 1), Lin (1, 1, k), loc)))]
        ~q:q_mixed
        ~pred_vs:[]
        ~shape:(TCons (CNam "Pair", [TVar x; TVar y]))
        ~eq:(Eq (Lin (1, 1, k), Mul [Lin (1, 1, x); Lin (1, 1, y)], loc))
        ~local_var:None
        ~extra_residual:[];
      (* Linear mixed-sort [k = x] stays retained; linear same-sort [x = y + 1] stays omitted. *)
      Terms.reset_state ();
      Infer.reset_state ();
      let lin_mixed = Eq (Lin (1, 1, k), Lin (1, 1, x), loc) in
      let _, _, _, (_, mixed_phi, _) =
        recursive_answer [] loc 0
          (q_mixed,
           [Eqty (TVar delta, TCons (CNam "Pair", [TVar k; TVar x]), loc);
            A (Num_atom lin_mixed)],
           [0, ([delta], [])]) in
      let mixed_num =
        List.filter_map (function A (Num_atom a) -> Some a | _ -> None) mixed_phi in
      assert_bool "linear mixed-sort k = x stays published"
        (mixed_num <> [] &&
         NumLogic.implies_cnj (NumLogic.satisfiable_exn mixed_num) [lin_mixed]);
      (* Coefficient-range fallback emits [k - x + min_int = 0] whose LHS is a
         sum, so the affine rule omits it just as before. *)
      Terms.reset_state ();
      Infer.reset_state ();
      let lin_min_int = Eq (Add [Lin (1, 1, k); Cst (min_int, 1)], Lin (1, 1, x), loc) in
      let _, _, _, (_, min_int_phi, _) =
        recursive_answer [] loc 0
          (q_mixed,
           [Eqty (TVar delta, TCons (CNam "Pair", [TVar k; TVar x]), loc);
            A (Num_atom lin_min_int)],
           [0, ([delta], [])]) in
      assert_equal ~msg:"linear mixed-sort k + min_int = x with sum LHS stays omitted"
        ~printer:(pr_to_str Terms.pr_formula) [] min_int_phi;
      Terms.reset_state ();
      Infer.reset_state ();
      let lin_same = Eq (Lin (1, 1, x), Add [Lin (1, 1, y); Cst (1, 1)], loc) in
      let _, _, _, (_, same_phi, _) =
        recursive_answer [] loc 0
          (right_of [x] [y],
           [Eqty (TVar delta, TCons (CNam "Pair", [TVar x; TVar y]), loc);
            A (Num_atom lin_same)],
           [0, ([delta; x], [])]) in
      assert_equal ~msg:"linear same-sort x = y + 1 is not added by integer_equations"
        ~printer:(pr_to_str Terms.pr_formula) [] same_phi;
      (* A 4097-monomial [x = t] is discarded when branch-local and retained
         when all variables stay on the interface, without hitting the
         4096-monomial polynomial expansion cap. *)
      let xs = List.init 64 (fun i -> VNam (Num_sort, Printf.sprintf "u%d" i))
      and ys = List.init 64 (fun j -> VNam (Num_sort, Printf.sprintf "v%d" j)) in
      let sum4097 =
        Mul [Lin (1, 1, y); Lin (1, 1, z)]
        :: List.concat_map (fun xi ->
            List.map (fun yj -> Mul [Lin (1, 1, xi); Lin (1, 1, yj)]) ys) xs in
      let eq4097 = Eq (Lin (1, 1, x), Add sum4097, loc) in
      let q_big = right_of [x] (y :: z :: xs @ ys) in
      Terms.reset_state ();
      Infer.reset_state ();
      let _, _, _, (_, big_phi, _) =
        recursive_answer [] loc 0
          (q_big,
           [Eqty (TVar delta, TCons (numtype, [TVar x]), loc);
            A (Num_atom eq4097)],
           [0, ([delta; x], [])]) in
      assert_equal ~msg:"4097-monomial branch-local x = t is discarded without expansion"
        ~printer:(pr_to_str Terms.pr_formula) [] big_phi;
      let all_shape =
        TCons (CNam "All", List.map (fun v -> TVar v) (x :: y :: z :: xs @ ys)) in
      check_held_v_eq
        ~label:"4097-monomial all-interface x = t"
        ~written:[]
        ~q:q_big
        ~pred_vs:[x]
        ~shape:all_shape
        ~eq:eq4097
        ~local_var:None
        ~extra_residual:[]);

  "#439: recursive_answer classifies a 4096-monomial residual equation without exceeding the cap" >::
    (fun () ->
      let open Defs in
      let open Terms in
      let open NumDefs in
      let loc = dummy_loc in
      let delta = Defs.delta in
      let z = VNam (Num_sort, "z") in
      let shape = TCons (numtype, [TVar z]) in
      let xs = List.init 64 (fun i -> VNam (Num_sort, Printf.sprintf "x%d" i))
      and ys = List.init 64 (fun j -> VNam (Num_sort, Printf.sprintf "y%d" j)) in
      let expanded64 =
        List.concat_map (fun xi ->
            List.map (fun yj -> Mul [Lin (1, 1, xi); Lin (1, 1, yj)]) ys) xs in
      let shapes = [
        "expanded sum minus linear variable",
        Eq (Add expanded64, Lin (1, 1, z), loc);
        "pivoted monomial equal to linear variable plus remaining monomials",
        Eq (List.hd expanded64,
            Add (Lin (1, 1, z) :: List.map (scale_term (-1) 1) (List.tl expanded64)), loc);
      ] in
      let q = {
        empty_q with
        cmp_v = (fun a b ->
            if a = b then Same_quant
            else if a = z then Left_of
            else if b = z then Right_of
            else Same_quant);
      } in
      List.iter (fun (label, eq) ->
          Terms.reset_state ();
          Infer.reset_state ();
          let residual = [Eqty (TVar delta, shape, loc); A (Num_atom eq)] in
          let predicates = [0, ([delta], [])] in
          let _, _, _, (_, published_phi, published_ty) =
            recursive_answer [z] loc 0 (q, residual, predicates) in
          assert_equal ~msg:label ~printer:(pr_to_str Terms.pr_formula) [] published_phi;
          assert_bool (label ^ ": preserves Num shape")
            (match published_ty with TCons (t, [TVar _]) when t = numtype -> true | _ -> false))
        shapes);

  "#1156: the copies of a chain of definitions stay within the budget" >:: (fun () ->
    let open Defs in
    let open Terms in
    Terms.reset_state ();
    Infer.reset_state ();
    let v i = TVar (VNam (Type_sort, "b" ^ string_of_int i)) in
    let call i t = PredVarU (i, t, dummy_loc) in
    let bool = TCons (CNam "Bool", []) in
    (* Each definition calls the last one twice, so the copies double. *)
    let chain n =
      List.concat (List.init n (fun i ->
          let own = call i (v i) in
          let inside a = (), Asserted [own], a in
          ((), Premise, own) ::
          if i = 0 then [inside (Eqty (v 0, bool, dummy_loc))]
          else [inside (call (i - 1) (v i)); inside (call (i - 1) (v i))]))
      @ [(), Asserted [], call (n - 1) bool] in
    let follow atoms = follow_calls ~known:[] ~bound:(fun _ -> VarSet.empty)
        ~local:(fun _ -> false) ~renamed:(fun _ _ -> ()) atoms in
    (* What the first definition needs reaches the call of the last one. *)
    let reached atoms = List.length (List.filter (function
        | (), Asserted [], Eqty (t, t', _) -> t = bool && t' = bool
        | _ -> false) (follow atoms)) in
    assert_bool "a short chain is followed" (reached (chain 3) >= 4);
    let long = chain 16 in
    let copied = List.length (follow long) - List.length long in
    assert_bool (Printf.sprintf "%d copied atoms" copied) (0 < copied && copied <= 1024));

  "#1151: Contract.has_witnesses" >::: List.map
    (fun (name, expected, facts, chosen, inner, later, clauses) ->
       name >:: (fun () ->
           Terms.reset_state ();
           Infer.reset_state ();
           assert_equal ~printer:string_of_bool expected
             (Contract.has_witnesses ~facts ~chosen:(Defs.vars_of_list chosen)
                ~inner:(Defs.vars_of_list inner) ~later:(Defs.vars_of_list later) clauses)))
    (let open Defs in
     let open Terms in
     let open NumDefs in
     let var s = VNam (Int_sort, s) in
     let k = var "k" and j = var "j" and n = var "n" and m = var "m" in
     let x = VNam (Num_sort, "x") in
     let v x = Lin (1, 1, x) and int c = Cst (c, 1) in
     let times c x = Lin (c, 1, x) in
     let atom a = A (Num_atom a) in
     let (<=) a b = atom (Leq (a, b, dummy_loc)) in
     let (=) a b = atom (Eq (a, b, dummy_loc)) in
     let max_is a b c = atom (Opti (diff b a, diff c a, dummy_loc)) in
     let min_is a b c = atom (Opti (diff a b, diff a c, dummy_loc)) in
     let always = List.map (fun a -> [], a) in
     [ "one side", true, [], [k], [], [], always [v n <= v k; v m <= v k];
       "both sides", false, [], [k], [], [], always [v n <= v k; v k <= v m];
       "both sides that a fact orders", true, [v n <= v m], [k], [], [],
       always [v n <= v k; v k <= v m];
       "a caller's index at a bound", false, [], [k], [], [], always [v k <= int 3; v n <= int 3];
       "an even index", false, [], [k], [], [], always [times 2 k = v n];
       "a half that two bounds round", true, [], [k], [], [],
       always [v n <= times 2 k; times 2 k <= add (v n) (int 1)];
       "a third in a gap that can miss it", false, [], [k], [], [],
       always [v n <= times 3 k; times 3 k <= add (v n) (int 1)];
       "a third in a gap that cannot", true, [], [k], [], [],
       always [v n <= times 3 k; times 3 k <= add (v n) (int 2)];
       "a half and a third at every index up to 15", true, [v n <= int 15], [k], [], [],
       always [v n <= add (times 2 k) (int 1); times 3 k <= add (v n) (int 7)];
       "a half and a third, but not at 16", false, [v n <= int 17], [k], [], [],
       always [v n <= add (times 2 k) (int 1); times 3 k <= add (v n) (int 7)];
       "a half and a third where another index is a value", true,
       [times 2 m <= v n; v n <= add (times 2 m) (int 1); times 3 m <= add (v n) (int 7)],
       [k], [], [], always [v n <= add (times 2 k) (int 1); times 3 k <= add (v n) (int 7)];
       "a half and a third where another index is one off", false,
       [times 2 m <= v n; v n <= add (times 2 m) (int 1); times 3 m <= add (v n) (int 8)],
       [k], [], [], always [v n <= add (times 2 k) (int 1); times 3 k <= add (v n) (int 7)];
       "a half with one side", true, [], [k], [], [], always [times 2 k <= v n];
       "a maximum", true, [], [k], [], [], always [max_is (v k) (v n) (int 0)];
       "a maximum under a bound", false, [], [k], [], [],
       always [max_is (v k) (v n) (int 0); v k <= int 3];
       "a minimum over a bound", false, [], [k], [], [],
       always [min_is (v k) (v n) (int 3); int 0 <= v k];
       "a minimum over a bound that a fact gives", true, [int 0 <= v n], [k], [], [],
       always [min_is (v k) (v n) (int 3); int 0 <= v k];
       (* The minimum meets this bound, but no step here shows it. *)
       "a minimum under a bound", false, [], [k], [], [],
       always [min_is (v k) (v n) (int 3); v k <= int 3];
       "a maximum of a rational index", false, [], [k], [], [],
       always [max_is (v k) (v x) (int 0)];
       "a bound that the value cancels out of", false, [], [k], [], [],
       always [add (v k) (v n) <= v k];
       "guards that overlap", false, [], [k], [], [],
       [[v n <= int 10], v k <= int 3; [int 5 <= v n], int 4 <= v k];
       "guards that do not overlap", true, [], [k], [], [],
       [[v n <= int 10], v k <= int 3; [int 11 <= v n], int 4 <= v k];
       "a guard on the value", false, [], [k], [], [], [[v k <= int 3], v n <= v k];
       "a later index", false, [], [k], [], [n], always [v n <= v k];
       "a later index and a value chosen after it", true, [], [k], [j], [n],
       always [v n <= v j];
       "a later index through a value chosen after it", false, [], [k], [j], [n],
       always [v n <= v j; v j <= v k];
       "a value defined by a later index", false, [], [k], [], [n], always [v k = v n];
     ]);

  "#1332: Contract.has_witnesses lets a failed lookup escape" >:: (fun () ->
      Terms.reset_state ();
      Infer.reset_state ();
      let open Defs in
      let open NumDefs in
      let k = VNam (Int_sort, "k") and n = VNam (Int_sort, "n") and m = VNam (Int_sort, "m") in
      let leq a b = [], Terms.A (Num_atom (Leq (a, b, dummy_loc))) in
      let times c x = Lin (c, 1, x) in
      let has_witnesses ?entails clauses =
        Contract.has_witnesses ?entails ~facts:[] ~chosen:VarSet.empty
          ~inner:(VarSet.singleton k) ~later:VarSet.empty clauses in
      let above = [leq (times 1 n) (times 1 k); leq (times 1 m) (times 1 k)] in
      assert_bool "a value above both" (has_witnesses above);
      (* The first two questions ask about the clauses themselves, and the
         third one about what the elimination leaves of them. *)
      let between = [leq (times 1 n) (times 1 k); leq (times 1 k) (times 1 m)] in
      List.iter (fun last ->
          let asked = ref 0 in
          assert_raises ~msg:(Printf.sprintf "a fault in question %d" last) Not_found (fun () ->
              has_witnesses between ~entails:(fun premise goal ->
                  incr asked;
                  if !asked = last then raise Not_found
                  else Contract.unimplied_checked ~round_int:true premise goal)))
        [1; 3];
      (* The two bounds combine to a constant that no source term can spell. *)
      assert_equal ~msg:"a coefficient out of range" ~printer:string_of_bool false
        (has_witnesses [leq (times 1 n) (times max_int k); leq (times max_int k) (times 1 m)]));

  "#1246: Contract.has_witnesses proves only integers that exist" >:: (fun () ->
      Terms.reset_state ();
      Infer.reset_state ();
      let open Defs in
      let open NumDefs in
      let k = VNam (Int_sort, "k") and n = VNam (Int_sort, "n") in
      let atom a = Terms.A (Num_atom a) in
      let leq a b = atom (Leq (a, b, dummy_loc)) in
      let times c x = Lin (c, 1, x) and int c = Cst (c, 1) in
      let proved = ref 0 in
      let range lo hi = List.init (hi - lo + 1) (fun i -> lo + i) in
      (* [c n <= a k] and [b k <= n + e], for [n] from 0 to 12. *)
      List.iter (fun a -> List.iter (fun b -> List.iter (fun c -> List.iter (fun e ->
          let clauses = [leq (times c n) (times a k); leq (times b k) (add (times 1 n) (int e))] in
          if Contract.has_witnesses ~facts:[leq (int 0) (times 1 n); leq (times 1 n) (int 12)]
              ~chosen:VarSet.empty ~inner:(VarSet.singleton k) ~later:VarSet.empty
              (List.map (fun a -> [], a) clauses)
          then begin
            incr proved;
            List.iter (fun n ->
                assert_bool (Printf.sprintf "%d n <= %d k, %d k <= n + %d at n = %d" c a b e n)
                  (List.exists (fun k -> c * n <= a * k && b * k <= n + e) (range 0 40)))
              (range 0 12)
          end) (range 0 8)) (range 1 2)) (range 2 4)) (range 2 4);
      assert_bool "some of them are proved" (!proved > 20);
      (* [a i + b j = n + e] and [a i + b j + c l = n + e], for any [n]. *)
      let i = VNam (Int_sort, "i") and l = VNam (Int_sort, "l") in
      let rec gcd a b = if b = 0 then abs a else gcd b (a mod b) in
      List.iter (fun a -> List.iter (fun b -> List.iter (fun c ->
          let sum = Add [times a i; times b k; times c l] in
          assert_equal ~msg:(Printf.sprintf "%d i + %d k + %d l" a b c) ~printer:string_of_bool
            (gcd (gcd a b) c = 1)
            (Contract.has_witnesses ~facts:[] ~chosen:VarSet.empty
               ~inner:(vars_of_list [i; k; l]) ~later:VarSet.empty
               [[], atom (Eq (sum, add (times 1 n) (int 5), dummy_loc))]))
          [0; 15; 14]) [-10; -3; 3; 9]) [2; 6; -7]);

  "#1337: Contract.project keeps exactly the values that leave a witness" >:: (fun () ->
      Terms.reset_state ();
      Infer.reset_state ();
      let open Defs in
      let open NumDefs in
      let k = VNam (Int_sort, "k") and n = VNam (Int_sort, "n") in
      let atom a = Terms.A (Num_atom a) in
      let leq a b = atom (Leq (a, b, dummy_loc)) in
      let times c x = Lin (c, 1, x) and int c = Cst (c, 1) in
      let project = Contract.project ~inner:(VarSet.singleton k) in
      let shown = Option.map (fun phi -> Format.asprintf "%a" Terms.pr_formula phi) in
      let expect wanted phi =
        assert_equal ~printer:(Option.value ~default:"undecided") wanted (shown (project phi)) in
      expect (Some "0 ≤ n") [leq (int 0) (times 1 k); leq (times 1 k) (times 1 n)];
      expect (Some "") [leq (int 0) (times 1 k)];
      expect (Some "n ≤ 3") [leq (times 1 n) (times 1 k); leq (times 1 k) (int 3)];
      (* No [int] is [max_int + 1], so the atom keeps its form. *)
      let far = leq (add (times 1 n) (int max_int)) (int (-1)) in
      assert_equal ~printer:(Option.value ~default:"undecided")
        (shown (Some [far])) (shown (project [far; leq (int 0) (times 1 k)]));
      (* Only an even [n] leaves a value, and no atom says so. *)
      expect None [atom (Eq (times 2 k, times 1 n, dummy_loc))];
      let decided = ref 0 and undecided = ref 0 in
      let range lo hi = List.init (hi - lo + 1) (fun i -> lo + i) in
      (* [c n <= a k] and [b k <= n + e]. *)
      List.iter (fun a -> List.iter (fun b -> List.iter (fun c -> List.iter (fun e ->
          match project [leq (times c n) (times a k);
                         leq (times b k) (add (times 1 n) (int e))] with
          | None -> incr undecided
          | Some phi ->
            incr decided;
            List.iter (fun at ->
                let holds = Result.is_ok (Infer.check_conjunction_sat empty_q
                    (atom (Eq (times 1 n, int at, dummy_loc)) :: phi)) in
                assert_equal ~printer:string_of_bool
                  ~msg:(Printf.sprintf "%d n <= %d k, %d k <= n + %d at n = %d" c a b e at)
                  (List.exists (fun k -> c * at <= a * k && b * k <= at + e) (range (-60) 60)) holds)
              (range (-8) 8)) (range (-3) 3)) (range 0 2)) (range 1 3)) (range 1 3);
      assert_bool "some are decided" (!decided > 20);
      assert_bool "some are not" (!undecided > 0));

  "#1246: Contract.integral_bounds keeps a rational witness integral" >:: (fun () ->
      Terms.reset_state ();
      Infer.reset_state ();
      let open Defs in
      let open NumDefs in
      let k = VNam (Int_sort, "k") and j = VNam (Int_sort, "j") and n = VNam (Int_sort, "n") in
      let integral = Contract.integral_bounds ~inner:(vars_of_list [j; k]) in
      let atom a = Terms.A (Num_atom a) in
      let side (a, b, c) = Add [Lin (a, 1, k); Lin (b, 1, n); Cst (c, 1)] in
      let sides = List.concat_map (fun a -> List.concat_map (fun b ->
          List.map (fun c -> a, b, c) [-1; 0]) [0; 1; 2]) [-2; -1; 1; 2] in
      (* [k] is counted in quarters, which are fine enough for these sides. *)
      let value n q (a, b, c) = a * q + 4 * (b * n + c) in
      let quarters = List.init 81 (fun i -> i - 40) in
      let shown = ref 0 in
      List.iter (fun s1 -> List.iter (fun s2 -> List.iter (fun s3 ->
          List.iter (fun (extremum, holds) ->
              if integral [atom (extremum (side s1, side s2, dummy_loc));
                           atom (Leq (side s3, Cst (0, 1), dummy_loc))]
              then (
                incr shown;
                List.iter (fun n ->
                    let meets q = holds (value n q s1) (value n q s2) && value n q s3 <= 0 in
                    if List.exists meets quarters then
                      assert_bool "an integer meets the atoms"
                        (List.exists (fun q -> q mod 4 = 0 && meets q) quarters))
                  [-2; -1; 0; 1; 2]))
            [(fun (a, b, l) -> Opti (a, b, l)), (fun a b -> max a b = 0);
             (fun (a, b, l) -> Subopti (a, b, l)), (fun a b -> min a b <= 0)])
          sides) sides) sides;
      assert_bool "some of them are shown" (!shown > 1000);
      List.iter (fun (expected, a, b) ->
          assert_equal ~printer:string_of_bool expected
            (integral [atom (Leq (Add [Lin (a, 1, j); Lin (b, 1, k); Lin (3, 1, n)],
                                  Cst (0, 1), dummy_loc))]))
        [true, 1, -1; false, 1, 1; false, 2, -2; false, 1, -2]);

  "#1246: recursive_answer publishes a private integer it cannot eliminate" >::: List.map
    (fun (name, expected, unconditional, atoms) ->
       name >:: (fun () ->
           Terms.reset_state ();
           Infer.reset_state ();
           let open Defs in
           let n = VNam (Int_sort, "n") in
           let shape = Terms.(Eqty (TVar delta, TCons (CNam "Cell", [TVar n]), dummy_loc)) in
           let _, _, _, (vs, phi, ty) =
             recursive_answer ~unconditional:(vars_of_list unconditional) [] dummy_loc 0
               (empty_q, atoms, [0, ([n], [shape])]) in
           assert_equal ~printer:Fun.id expected
             (Terms.(pr_to_str pr_typscheme) (vs, phi, ty))))
    (let open Defs in
     let open NumDefs in
     let var s = VId (Int_sort, s) in
     let n = VNam (Int_sort, "n") and j = var 101 and k = var 102 in
     let x = VId (Num_sort, 103) in
     let v x = Lin (1, 1, x) and times c x = Lin (c, 1, x) and int c = Cst (c, 1) in
     let (<=) a b = Terms.A (Num_atom (Leq (a, b, dummy_loc))) in
     let half k = [times 2 k <= v n; v n <= times 2 k] in
     ["a private half", "∀k. Cell (2 k)", [k], half k;
      "one under a premise", "∀n. Cell n", [], half k;
      "a rational half", "∀n. Cell n", [x], half x;
      "one with a value", "∀n. Cell n", [k], [v n <= v k];
      "one that no published index bounds", "∀n. Cell n", [k],
      [times 2 k <= int 1; int 1 <= times 2 k];
      "an indirect bound", "∀i, k[1 ≤ k ∧ k ≤ i]. Cell (2 i)", [j; k], [int 1 <= v j; v j <= v k] @ half k]);

  "#183: Contract.covers_written_domain uses max_rows instead of a fixed extremum count cap" >::
    (fun () ->
      Terms.reset_state ();
      Infer.reset_state ();
      let open Defs in
      let open Terms in
      let open NumDefs in
      let loc = dummy_loc in
      let mk_scheme k goal_atoms =
        let x0 = VNam (Num_sort, "x0") in
        let pairs = List.init k (fun i ->
            let s = string_of_int (i + 1) in
            VNam (Num_sort, "x" ^ s), VNam (Num_sort, "y" ^ s)) in
        let vars = x0 :: List.concat_map (fun (a, b) -> [a; b]) pairs in
        let ty = TCons (CNam "Tuple", List.map (fun v -> TVar v) vars) in
        let optis = List.map (fun (a, b) ->
            A (Num_atom (Opti (Lin (1, 1, a), Add [Lin (1, 1, a); Lin (-1, 1, b)], loc)))) pairs in
        let lin = A (Num_atom (Leq (Lin (1, 1, x0), Cst (5, 1), loc))) in
        let lin_weaker = A (Num_atom (Leq (Lin (1, 1, x0), Cst (6, 1), loc))) in
        let a1, b1 = List.hd pairs in
        (* Non-syntactic consequence of [List.hd optis]: [max(2 a1, 2 a1 - 2 b1) = 0]
           is equivalent to [max(a1, a1 - b1) = 0] and forces premise branch splitting. *)
        let ext_conseq =
          A (Num_atom (Opti (Lin (2, 1, a1), Add [Lin (2, 1, a1); Lin (-2, 1, b1)], loc))) in
        let written = vars, lin :: optis, ty in
        let inferred = vars, goal_atoms (lin, lin_weaker, optis, ext_conseq), ty in
        written, inferred in
      (* 7 written extrema with a branch-splitting goal fit inside max_rows = 4096. *)
      let w7, i7 = mk_scheme 7 (fun (lin, _, _, ext_conseq) -> [lin; ext_conseq]) in
      assert_bool "7 written extrema should be covered without max_extrema cap"
        (Contract.covers_written_domain w7 i7);
      (* 15 written extrema with a linear consequence prove without splitting all branches. *)
      let w15_lin, i15_lin = mk_scheme 15 (fun (_, lin_weaker, _, _) -> [lin_weaker]) in
      assert_bool "15 written extrema with linear consequence should be covered"
        (Contract.covers_written_domain w15_lin i15_lin);
      (* 15 written extrema with an identical extremum pass via syntactic pre-filtering. *)
      let w15_same, i15_same = mk_scheme 15 (fun (lin, _, optis, _) -> [lin; List.hd optis]) in
      assert_bool "15 written extrema with syntactically identical extremum should be covered"
        (Contract.covers_written_domain w15_same i15_same);
      (* 15 written extrema with a non-syntactic extremum goal exceed max_rows = 4096 and fail closed. *)
      let w15_ext, i15_ext = mk_scheme 15 (fun (lin, _, _, ext_conseq) -> [lin; ext_conseq]) in
      assert_bool "15 written extrema requiring branch splits should hit max_rows and fail closed"
        (not (Contract.covers_written_domain w15_ext i15_ext));
      (* A strengthened numeric guard is not covered. *)
      let n = VNam (Int_sort, "n") in
      let int_ty = TCons (integertype, [TVar n]) in
      let leq_5 = A (Num_atom (Leq (Lin (1, 1, n), Cst (5, 1), loc))) in
      let geq_0 = A (Num_atom (Leq (Cst (0, 1), Lin (1, 1, n), loc))) in
      assert_bool "strengthened numeric guard must not be covered"
        (not (Contract.covers_written_domain ([n], [leq_5], int_ty) ([n], [geq_0; leq_5], int_ty)));
      (* Coefficient overflow during matching substitution fails closed instead of raising. *)
      let big = 1 lsl 40 in
      let n1 = VNam (Int_sort, "n1") and n2 = VNam (Int_sort, "n2") in
      let w_ovf =
        [n2],
        [A (Num_atom (Leq (Lin (1, 1, n2), Cst (0, 1), loc)))],
        TCons (integertype, [Alien (Num_term (Lin (big, 1, n2)))]) in
      let p_ovf =
        [n1],
        [A (Num_atom (Leq (Lin (big, 1, n1), Cst (0, 1), loc)))],
        TCons (integertype, [TVar n1]) in
      assert_bool "coefficient overflow during substitution must fail closed"
        (not (Contract.covers_written_domain w_ovf p_ovf));
      (match Contract.lacks ~ambient:[] ~written:w_ovf ~published:p_ovf () with
       | Contract.Undetermined "numeric coefficient overflow", _, _ -> ()
       | _ -> assert_failure "expected Undetermined on coefficient overflow in Contract.lacks"));

  "#338: Infer.numeric_guard and Checker.numeric agree on all guard atoms" >::
    (fun () ->
      let open Defs in
      let open Terms in
      let open NumDefs in
      let loc = dummy_loc in
      let n = VNam (Int_sort, "n") in
      let x = VNam (Num_sort, "x") in
      let a = VNam (Type_sort, "a") in
      let o = VNam (Order_sort, "o") in
      let e = VNam (Lattice_sort, "e") in
      let xs = List.init 65 (fun i -> Lin (1, 1, VNam (Num_sort, Printf.sprintf "x%d" i))) in
      let ys = List.init 65 (fun i -> Lin (1, 1, VNam (Num_sort, Printf.sprintf "y%d" i))) in
      let big_poly = Mul [Add xs; Add ys] in
      let num_leq = A (Num_atom (Leq (Cst (0, 1), Lin (1, 1, n), loc))) in
      let mixed_eq = Eqty (TVar n, TVar x, loc) in
      let big_eq = Eqty (TVar x, Alien (Num_term big_poly), loc) in
      let cfalse = CFalse loc in
      let dropped = [
        Eqty (TVar a, TCons (CNam "Bool", []), loc);
        Eqty (TVar n, TVar a, loc);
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
      ] in
      let guard = num_leq :: mixed_eq :: big_eq :: cfalse :: dropped in
      assert_equal [num_leq; mixed_eq; big_eq; cfalse] (Checker.numeric guard);
      assert_equal
        [
          Leq (Cst (0, 1), Lin (1, 1, n), loc);
          Eq (Lin (1, 1, n), Lin (1, 1, x), loc);
          Eq (Lin (1, 1, x), big_poly, loc);
          Leq (Cst (1, 1), Cst (0, 1), loc);
        ]
        (Infer.numeric_guard guard));

  "#1153: a check without the information to decide refuses the report" >:: (fun () ->
    let open Defs in
    let open Terms in
    let v sort name = VNam (sort, name) in
    let a = v Type_sort "a" and n = v Int_sort "n" in
    let bool = TCons (CNam "Bool", []) in
    let is t = Eqty (TVar a, t, dummy_loc) in
    let nonnegative = A (Num_atom NumDefs.(Leq (Cst (0, 1), Lin (1, 1, n), dummy_loc))) in
    let check msg expected answer = assert_equal ~msg ~printer:string_of_bool expected answer in
    let solutions = [1, ([], [is bool]); 2, ([], [nonnegative])] in
    check "a solution with a type equation alone" false (hides_bound solutions 1);
    check "a solution with a bound" true (hides_bound solutions 2);
    check "no solution" true (hides_bound solutions 3));

  "#1211: an index counts as picked unless the constraint proves it" >:: (fun () ->
    let open Defs in
    let open Terms in
    let v sort name = VNam (sort, name) in
    let n = v Int_sort "n" and k = v Int_sort "k" in
    let integer t = TCons (integertype, [t]) in
    let is t = Eqty (TVar (v Type_sort "a"), t, dummy_loc) in
    let lin c x = NumDefs.Lin (c, 1, x) and cst c = NumDefs.Cst (c, 1) in
    let leq s t = A (Num_atom (NumDefs.Leq (s, t, dummy_loc))) in
    let answer = List.fold_left (fun sb (v, t) ->
        VarMap.add v (num t, dummy_loc) sb) VarMap.empty in
    let picks_in ?binders goal sb msg expected ?(given = []) atoms =
      assert_equal ~msg ~printer:string_of_bool expected
        (picks_index ?binders atoms sb ~given ~locals:[integer (TVar k)] goal) in
    let picks msg expected ?given atoms sb =
      picks_in (integer (TVar n)) (answer sb) msg expected ?given atoms in
    let sure a = Asserted [], a and under p a = Asserted p, a in
    let zero = [n, cst 0] and low = leq (cst 0) (lin 1 n) and high = leq (lin 1 n) (cst 0) in
    let open_k = leq (lin 1 k) (cst 3) in
    let m = v Int_sort "m" in
    let eq s t = A (Num_atom (NumDefs.Eq (s, t, dummy_loc))) in
    picks "an index that stays open" false [sure low] [];
    picks "a new name for an index" false [sure low] [n, lin (-1) (v Int_sort "m")];
    picks "a number that the bounds allow" true [sure low] zero;
    picks "a number that the bounds prove" false [sure low; sure high] zero;
    let other_k = leq (cst 4) (lin 1 k) in
    (* The filling [3 - k] suits both arms, and [4 - k] suits the next two. *)
    picks "a number that two arms bound" true
      [under [open_k] low; under [other_k] high] zero;
    picks "a number that two arms bound apart" true
      [under [open_k] (leq (cst 1) (lin 1 n)); under [other_k] high] zero;
    picks "a number that either arm proves" false
      [sure low; under [open_k] high; under [other_k] high] zero;
    picks "a number that one of three arms proves" false
      [sure low; under [leq (lin 1 k) (cst 0)] high; under [other_k] high;
       under [leq (cst 1) (lin 1 k); open_k] high] zero;
    (* A solver that ignores the product takes the arm for possible. *)
    picks "a number that an arm with a product proves" true
      [sure low; under [leq (NumDefs.Mul [lin 1 k; lin 1 k]) (cst (-1))] high] zero;
    picks "a number that one value of the hole would escape" true
      [sure low; under [leq (lin 1 n) (cst 5)] high] zero;
    picks "an index that a premise given at the hole proves" false ~given:[open_k]
      [sure (leq (lin 1 k) (lin 1 n)); under [open_k] (leq (lin 1 n) (lin 1 k))] [n, lin 1 k];
    picks "a number that a fact at the hole proves" false ~given:[high] [sure low] zero;
    picks "a number beside an index that has one value" false
      [sure low; sure high; sure (leq (lin 1 k) (lin 1 n))] ((k, cst (-2)) :: zero);
    picks "the index of a variable in scope" true
      [sure (leq (lin 1 k) (lin 1 n))] [n, lin 1 k];
    picks "a number for an index that bounds the hole's" true
      [sure (leq (lin 1 k) (lin 1 n))] [k, cst 2];
    picks "a number for an unrelated index" false [sure low; sure open_k] [k, cst 2];
    let bool = TCons (CNam "Bool", []) in
    let beside name t = Eqty (TVar (v Type_sort name), t, dummy_loc) in
    picks_in (TVar (v Type_sort "a")) (VarMap.singleton (v Type_sort "a")
        (integer (TVar n), dummy_loc))
      "contradictory equations" true [sure (is bool); sure (is (integer (TVar n)))];
    picks "contradictory equations beside the hole" true
      [sure low; under [beside "b" bool] open_k; Premise, beside "b" bool;
       Premise, beside "b" (integer (TVar k))] zero;
    picks "a number that an arm for one type proves" true
      [sure low; under [beside "b" (integer (TVar k))] high; Premise, beside "b" bool;
       Premise, beside "b" (integer (TVar k))] zero;
    picks_in bool VarMap.empty "contradictory equations and no index" false
      [Premise, beside "b" bool; Premise, beside "b" (integer (TVar k))];
    picks "a number that an arm for no input proves" true
      [sure low; under [Eqty (bool, TCons (CNam "Int", []), dummy_loc)] high] zero;
    picks "a number that one value of a variable in scope would prove" true
      [sure low; sure (leq (lin 1 n) (lin 1 k));
       under [A (Num_atom (NumDefs.Eq (lin 1 k, cst 0, dummy_loc)))] high] zero;
    picks "a number that only an arm out of reach proves" true
      [sure low; sure (leq (lin 1 k) (cst 0)); under [leq (cst 1) (lin 1 k)] high] zero;
    picks "an index of an arm that the arm's premise proves" false
      [sure low; under [eq (lin 1 k) (cst 0)] (eq (lin 1 m) (NumDefs.Add [lin 1 n; lin 1 k]))]
      [m, lin 1 n];
    picks "an even number, by an arm for one input" true
      [sure (leq (lin 1 k) (lin 1 n)); under [eq (lin 1 k) (cst 0)] (eq (lin 1 n) (lin 2 m))]
      [n, lin 2 m];
    picks "an even number, by an arm that contradicts the rest" true
      (sure (leq (lin 1 k) (lin 1 n)) :: sure open_k
       :: List.map (under [leq (cst 4) (lin 1 k)]) [eq (lin 1 m) (cst 0); leq (cst 4) (lin 1 k)])
      [n, lin 2 m];
    picks "a number that an arm for one value of a later input proves" true
      [sure low; under [eq (lin 1 m) (cst 0)] high] zero;
    let m' = v Int_sort "m'" and x = v Int_sort "x" in
    picks "one name for the indices of two arms" false
      [under [open_k] (leq (lin 1 n) (lin 1 m));
       under [leq (cst 2) (lin 1 k)] (leq (lin 1 m') (lin 1 n))]
      [m, lin 1 x; m', lin 1 x];
    picks "the index of one arm as the name in another" false
      [under [open_k] (leq (lin 1 n) (lin 1 m));
       under [leq (cst 2) (lin 1 k)] (leq (lin 1 m') (lin 1 n))]
      [m', lin 1 m];
    picks "one name for two indices of an arm" true
      [under [open_k] (leq (lin 1 n) (lin 1 m)); under [open_k] (leq (lin 1 m') (lin 1 n))]
      [m, lin 1 x; m', lin 1 x];
    picks "the name of an index in scope that nothing connects" true
      [sure low] [n, lin 1 x; k, lin 1 x];
    (* The rules of [read_types], and what they do not explain. *)
    let int = TCons (CNam "Int", []) and b = TVar (v Type_sort "b") in
    let pair s t = TCons (tuple, [s; t]) in
    let tag t = TCons (CNam "Tag", [t]) in
    let one_tag = [sure low; under [beside "b" bool] high; Premise, beside "b" bool] in
    picks "a bound for one type beside an arm for another" true
      (one_tag @ [Premise, beside "b" int]) zero;
    picks "a bound for one type beside a wildcard" true one_tag zero;
    picks "a bound for one type around the hole" false ~given:[beside "b" bool] one_tag zero;
    picks "a bound for a type that is known" false (sure (beside "b" bool) :: one_tag) zero;
    picks "a bound for a type that an enclosing arm knows" false
      [sure low; under [open_k] (beside "b" bool); under [beside "b" bool; open_k] high;
       under [beside "b" bool; other_k] high; under [other_k] (beside "b" bool)] zero;
    picks "a bound for a type that another arm knows" true
      [sure low; under [open_k] (beside "b" bool); under [beside "b" bool; other_k] high;
       under [open_k] high] zero;
    let c = v Type_sort "c" and d = v Type_sort "d" in
    let pattern = Eqty (pair (TVar c) (TVar d), pair (integer (TVar n)) b, dummy_loc) in
    let bound_by_pattern = [sure low; under [pattern] high] in
    let pattern_picks ?(vs = [c; d]) ?(premise = pattern) msg expected atoms =
      picks_in ~binders:[premise, vars_of_list vs] (integer (TVar n)) (answer zero)
        msg expected atoms in
    pattern_picks "a bound beneath a pattern that names the parts of a pair" false bound_by_pattern;
    picks "the same where the names are not the pattern's" true bound_by_pattern zero;
    let refining = Eqty (pair (TVar c) (tag bool), pair (integer (TVar n)) b, dummy_loc) in
    pattern_picks ~premise:refining "a bound beneath a pattern that also fixes a type" true
      [sure low; under [refining] high];
    pattern_picks "a bound beneath an arm that refines the type of the pattern around it" true
      [sure low; under [Eqty (TVar d, bool, dummy_loc); pattern] high];
    (* A pattern's index has every value, and each arm beneath the pattern can
       be about another one. *)
    let i = v Int_sort "i" and y = v Int_sort "y" in
    let is_zero = eq (lin 1 i) (cst 0) and natural = leq (cst 0) (lin 1 i) in
    pattern_picks ~vs:[i] ~premise:is_zero "a bound beneath a pattern that defines its index"
      false [sure low; under [is_zero] high];
    pattern_picks ~vs:[i] ~premise:natural "a bound beneath a pattern whose index has a value"
      false [sure low; under [natural] high];
    pattern_picks ~vs:[i] ~premise:natural "a bound beneath a pattern whose index can have none"
      true [sure low; under [leq (lin 1 i) (lin 1 k); natural] high];
    pattern_picks ~vs:[i] ~premise:natural "a bound through two arms that refine one index" true
      [sure low; under [is_zero; natural] (leq (lin 1 n) (lin 1 y));
       under [eq (lin 1 i) (cst 1); natural] (leq (lin 1 y) (cst 0))];
    let a = v Type_sort "a" in
    let zero_typ = integer (num (cst 0)) in
    let open_type = picks_in (TVar a) (VarMap.singleton a (zero_typ, dummy_loc)) in
    open_type "a number in a type that an arm leaves open" true
      [under [open_k] (is (integer (TVar (v Int_sort "m"))))];
    open_type "a number in a type that an arm fixes for some inputs" true
      [under [open_k] (is zero_typ)];
    open_type "a number in a type that both arms fix" false
      [under [open_k] (is zero_typ); under [other_k] (is zero_typ)];
    open_type "a number where the plain equations contradict each other" true
      [sure (is bool); sure (is (integer (TVar n)))];
    open_type "a number in a type that only an alternative links" true
      [Alternative, beside "b" (TVar a); sure (beside "b" (integer (TVar n))); sure low];
    open_type "a number in a type that an arm links to another" true
      [under [open_k] (beside "b" (TVar a)); sure (beside "b" zero_typ)];
    open_type "the same where the other arm names an index of its own" true
      [under [open_k] (beside "b" (TVar a)); sure (beside "b" zero_typ);
       under [other_k] (is (integer (TVar n)))];
    let o = v Order_sort "o" in
    let level = picks_in (TCons (CNam "Level", [TVar o]))
        (VarMap.singleton o (Alien (Order_term OrderDefs.Bot), dummy_loc)) in
    let at_most t = A (Order_atom (OrderDefs.Leq (OrderDefs.OVar o, t, dummy_loc))) in
    level "an order index that nothing fixes" true [sure (at_most OrderDefs.Top)];
    level "an order index that a bound proves" false [sure (at_most OrderDefs.Bot)];
    let l = v Lattice_sort "l" in
    picks_in (TCons (CNam "Label", [TVar l]))
      (VarMap.singleton l (Alien (Lattice_term LatticeDefs.Bot), dummy_loc))
      "a lattice index that nothing fixes" true []);

  "#1254: what the arms of a packed match have in common counts as picked" >:: (fun () ->
    let open Defs in
    let open Terms in
    let v sort name = VNam (sort, name) in
    let n = v Int_sort "n" and k = v Int_sort "k" and m = v Int_sort "m" in
    let a = v Type_sort "a" and arm = v Type_sort "arm" and c = v Type_sort "c" in
    let integer t = TCons (integertype, [t]) in
    let is v t = Asserted [], Eqty (TVar v, t, dummy_loc) in
    let lin x = NumDefs.Lin (1, 1, x) in
    let sb = List.fold_left (fun sb (v, t) -> VarMap.add v (t, dummy_loc) sb) VarMap.empty in
    let picks msg expected ?branches ?(locals = [integer (TVar k)]) atoms answer goal =
      assert_equal ~msg ~printer:string_of_bool expected
        (picks_index ?branches atoms (sb answer) ~given:[] ~locals goal) in
    let hole = integer (TVar n) and branches = [TVar arm] in
    let same_name = [n, TVar k; m, TVar k; arm, integer (TVar k)] in
    let equal = Asserted [], A (Num_atom (NumDefs.Eq (lin n, lin k, dummy_loc))) in
    picks "an arm that shares nothing with the hole" false ~branches
      [is arm (integer (TVar m))] [arm, integer (TVar m)] hole;
    picks "an arm whose index only the answer equates with the hole's" true ~branches
      [equal; is arm (integer (TVar m))] same_name hole;
    picks "the same without the arms" false
      [equal; is arm (integer (TVar m))] same_name hole;
    picks "an arm that returns the hole's value" false ~branches
      [equal; is arm hole] same_name hole;
    picks "an arm whose index is a sum" true ~branches
      [equal; is arm (integer (num (NumDefs.Add [lin m; NumDefs.Cst (1, 1)])))]
      [n, TVar k; arm, integer (TVar k)] hole;
    picks "an arm whose type only the answer shows" true ~branches
      [equal] same_name hole;
    let branches = [] and u = v Type_sort "u" in
    picks "a type that nothing else has" false ~branches [] [a, TVar c] (TVar a);
    picks "the type of a variable in scope" true ~branches ~locals:[TVar u]
      [] [a, TVar c; u, TVar c] (TVar a);
    picks "the same type where the constraint proves it" false ~branches ~locals:[TVar u]
      [is a (TVar u)] [a, TVar c; u, TVar c] (TVar a);
    picks "one type for two parts" true ~branches ~locals:[]
      [] [a, TVar c; u, TVar c] (Fun (TVar a, TVar u));
    picks "one of the two names for both" true ~branches ~locals:[]
      [] [a, TVar u] (Fun (TVar a, TVar u));
    picks "the same where the constraint proves it" false ~branches ~locals:[]
      [is a (TVar u)] [a, TVar c; u, TVar c] (Fun (TVar a, TVar u)));

  "#1110: an alias that repeats its source's scheme is covered without projection" >:: (fun () ->
    let open Defs in
    let v sort name = VNam (sort, name) in
    let lin k v = NumDefs.Lin (k, 1, v) and cst c = NumDefs.Cst (c, 1) in
    let leq a b = Terms.A (Num_atom (NumDefs.Leq (a, b, dummy_loc))) in
    (* ∀n, k, m[2 m ≤ 3 k + top ∧ n ≤ 2 m ∧ 3 k ≤ n]. Cell n: projecting the
       integers [k] and [m] exactly is outside the solver's reach. *)
    let cell ?(sort = Int_sort) ?(top = 1) n k m =
      let n = v Int_sort n and k = v Int_sort k and m = v sort m in
      [n; k; m],
      leq (lin 2 m) (NumDefs.Add [lin 3 k; cst top]) :: leq (lin 1 n) (lin 2 m)
      :: [leq (lin 3 k) (lin 1 n)],
      Terms.(TCons (CNam "Cell", [TVar n])) in
    let covers actual written = covers_numeric_alias actual written dummy_loc in
    assert_bool "renamed" (covers (cell "n" "k" "m") (cell "i" "a" "b"));
    assert_bool "binders that swap names" (covers (cell "n" "k" "m") (cell "k" "m" "n"));
    assert_bool "another constant is not a renaming"
      (not (covers (cell "n" "k" "m") (cell ~top:2 "i" "a" "b")));
    assert_bool "a rational witness is not an integer one"
      (not (covers (cell "n" "k" "m") (cell ~sort:Num_sort "i" "a" "b")));
    let empty = [leq (cst 1) (cst 0)] in
    let vs, phi, ty = cell "n" "k" "m" in
    assert_bool "an empty contract is no evidence"
      (not (covers (vs, empty @ phi, ty) (vs, empty @ phi, ty))));

  "Contract.lacks: renaming, entailment, written equalities, guard-only binders, and limits" >::
    (fun () ->
      let open Defs in
      let open Terms in
      Terms.reset_state ();
      Infer.reset_state ();
      let iv name = VNam (Int_sort, name) in
      let nv name = VNam (Num_sort, name) in
      let tv name = VNam (Type_sort, name) in
      let ov name = VNam (Order_sort, name) in
      let lv name = VNam (Lattice_sort, name) in
      let int_ty v = TCons (integertype, [TVar v]) in
      let num_ty v = TCons (numtype, [TVar v]) in
      let bool_ty = TCons (booltype, []) in
      let lin v = NumDefs.Lin (1, 1, v) in
      let cst c = NumDefs.Cst (c, 1) in
      let leq a b = Terms.A (Num_atom (NumDefs.Leq (a, b, dummy_loc))) in
      let eq a b = Terms.A (Num_atom (NumDefs.Eq (a, b, dummy_loc))) in
      let opti a b = Terms.A (Num_atom (NumDefs.Opti (a, b, dummy_loc))) in
      let assert_satisfied msg written published ?(ambient = []) ?(binder_images = []) () =
        let outcome, _, _ =
          Contract.lacks ~binder_images ~ambient ~written ~published () in
        match outcome with
        | Contract.Satisfied -> ()
        | Contract.Strengthened (ws, atoms) ->
          assert_failure (msg ^ ": unexpected Strengthened: "
                          ^ Contract.format_strengthened ws atoms)
        | Contract.Undetermined r ->
          assert_failure (msg ^ ": unexpected Undetermined: " ^ r) in
      (* Renamed published scheme lacks nothing. *)
      let n = iv "n" and k = iv "k" and m = iv "m" in
      assert_satisfied "renaming"
        ([n], [], Fun (int_ty n, int_ty n))
        ([k], [], Fun (int_ty k, int_ty k)) ();
      (* Written 0 <= n entails published 0 <= n + 1. *)
      assert_satisfied "weakened bound"
        ([n], [leq (cst 0) (lin n)], Fun (int_ty n, bool_ty))
        ([k], [leq (cst 0) (NumDefs.Add [lin k; cst 1])], Fun (int_ty k, bool_ty)) ();
      (* Written type equalities entail matching substitutions. *)
      let a = tv "a" and b = tv "b" and c = tv "c" in
      assert_satisfied "written a = b"
        ([a; b], [Eqty (TVar a, TVar b, dummy_loc)], Fun (TVar a, TVar b))
        ([c], [], Fun (TVar c, TVar c)) ();
      assert_satisfied "written a = Bool"
        ([a], [Eqty (TVar a, bool_ty, dummy_loc)], Fun (TVar a, TVar a))
        ([], [], Fun (bool_ty, bool_ty)) ();
      assert_satisfied "written a = Integer n"
        ([a; n], [Eqty (TVar a, int_ty n, dummy_loc)], Fun (TVar a, int_ty n))
        ([k], [], Fun (int_ty k, int_ty k)) ();
      (* Integer rounding: 0 <= n /\ 2*n <= 1 entails n = 0. *)
      assert_satisfied "integer rounding"
        ([n], [leq (cst 0) (lin n); leq (NumDefs.Lin (2, 1, n)) (cst 1)],
         Fun (int_ty n, bool_ty))
        ([], [], Fun (TCons (integertype, [Alien (Num_term (cst 0))]), bool_ty)) ();
      (* Syntactic nonlinear written atom lacks nothing. *)
      let nl = eq (NumDefs.Mul [lin n; lin m]) (lin k) in
      assert_satisfied "syntactic nonlinear atom"
        ([n; m; k], [nl], Fun (int_ty n, Fun (int_ty m, int_ty k)))
        ([n; m; k], [nl], Fun (int_ty n, Fun (int_ty m, int_ty k))) ();
      (* #129 guard-only k preserved vs specialized to 0. *)
      let w_129 = ([n; k], [leq (lin n) (lin k); leq (lin k) (cst 0)],
                   Fun (int_ty n, bool_ty)) in
      let n' = iv "n1" and k' = iv "k1" in
      let p_129_ok = ([k'; n'], [leq (lin n') (cst 0); leq (lin n') (lin k'); leq (lin k') (cst 0)],
                      Fun (int_ty n', bool_ty)) in
      assert_satisfied "#129 guard-only k preserved"
        ~binder_images:[n, TVar n'; k, TVar k'] w_129 p_129_ok ();
      let p_129_spec = ([n'], [leq (lin n') (cst 0)], Fun (int_ty n', bool_ty)) in
      (match Contract.lacks
               ~binder_images:[n, TVar n'; k, Alien (Num_term (cst 0))]
               ~ambient:[] ~written:w_129 ~published:p_129_spec () with
       | Contract.Strengthened (_, atoms), _, _ ->
         let s = Terms.pr_to_str Terms.pr_formula atoms in
         assert_bool ("expected k = 0, got: " ^ s) (Aux.contains s "k = 0")
       | Contract.Satisfied, _, _ ->
         assert_failure "expected specialization of guard-only k to be refused"
       | Contract.Undetermined r, _, _ ->
         assert_failure ("unexpected Undetermined: " ^ r));
      (* Rational existential projected cleanly. *)
      let x = nv "x" and y = nv "y" in
      assert_satisfied "rational existential projection"
        ([x], [leq (cst 0) (lin x)], Fun (num_ty x, bool_ty))
        ([x; y], [leq (cst 0) (lin y); leq (lin y) (lin x)], Fun (num_ty x, bool_ty)) ();
      (* Unwitnessed integer existential yields Undetermined, not Strengthened. *)
      let j = iv "j" in
      (match Contract.lacks ~ambient:[]
               ~written:([n], [leq (cst 0) (lin n)], Fun (int_ty n, bool_ty))
               ~published:([n; j], [leq (cst 0) (lin j); leq (lin j) (lin n);
                                    leq (NumDefs.Lin (2, 1, j)) (lin n)],
                           Fun (int_ty n, bool_ty)) () with
       | Contract.Undetermined _ , _, _ -> ()
       | Contract.Satisfied, _, _ ->
         (* If instance_opening finds a valid integer witness such as j=0, that is also sound. *)
         ()
       | Contract.Strengthened (ws, atoms), _, _ ->
         assert_failure ("unwitnessed integer existential leaked as Strengthened: "
                         ^ Contract.format_strengthened ws atoms));
      (* Truly unwitnessed integer existential: 0 <= n, exists j. 2*j = n (not always even). *)
      (match Contract.lacks ~ambient:[]
               ~written:([n], [leq (cst 0) (lin n)], Fun (int_ty n, bool_ty))
               ~published:([n; j], [eq (NumDefs.Lin (2, 1, j)) (lin n)],
                           Fun (int_ty n, bool_ty)) () with
       | Contract.Undetermined _, _, _ -> ()
       | Contract.Satisfied, _, _ ->
         assert_failure "2*j = n must not be satisfied for all 0 <= n"
       | Contract.Strengthened (ws, atoms), _, _ ->
         assert_failure ("private variable j must not leak into Strengthened: "
                         ^ Contract.format_strengthened ws atoms));
      (* Order witnessable vs interpolation Undetermined (OrderSTest.ml:325). *)
      let chain = match OrderDefs.build_poset [["Low"; "Mid"; "High"]] with
        | Ok p -> p | Error msg -> failwith msg in
      OrderDefs.with_order chain (fun () ->
        let o = ov "o" and p = ov "p" and q = ov "q" in
        let ord_ty v = TCons (CNam "O", [TVar v]) in
        let oleq a b = Terms.A (Order_atom (OrderDefs.Leq (a, b, dummy_loc))) in
        let oc s = OrderDefs.Const s and ovt v = OrderDefs.OVar v in
        assert_satisfied "order constant witness"
          ([o], [], Fun (ord_ty o, bool_ty))
          ([o; q], [oleq (oc "Low") (ovt q)], Fun (ord_ty o, bool_ty)) ();
        match Contract.lacks ~ambient:[]
                ~written:([o; p],
                          [oleq (ovt o) (oc "High"); oleq (oc "Low") (ovt p);
                           oleq (ovt o) (ovt p)],
                          Fun (ord_ty o, Fun (ord_ty p, bool_ty)))
                ~published:([o; p; q],
                            [oleq (oc "Low") (ovt q); oleq (ovt o) (ovt q);
                             oleq (ovt q) (ovt p); oleq (ovt q) (oc "High")],
                            Fun (ord_ty o, Fun (ord_ty p, bool_ty))) () with
        | Contract.Undetermined reason, _, _ ->
          assert_bool reason (Aux.contains reason "order")
        | Contract.Satisfied, _, _ ->
          assert_failure "expected Undetermined on order interpolation"
        | Contract.Strengthened (ws, atoms), _, _ ->
          assert_failure ("order interpolation leaked private var: "
                          ^ Contract.format_strengthened ws atoms));
      (* Lattice witnessable case. *)
      let lat = match LatticeDefs.extend_poset LatticeDefs.empty_poset [["A"; "B"]] with
        | Ok p -> p | Error msg -> failwith msg in
      LatticeDefs.with_lattice lat (fun () ->
        let e = lv "e" and f = lv "f" in
        let lat_ty v = TCons (CNam "L", [TVar v]) in
        let lleq a b = Terms.A (Lattice_atom (LatticeDefs.Leq (a, b, dummy_loc))) in
        assert_satisfied "lattice witness"
          ([e], [lleq (LatticeDefs.Const "A") (LatticeDefs.LVar e)],
           Fun (lat_ty e, bool_ty))
          ([e; f], [lleq (LatticeDefs.Const "A") (LatticeDefs.LVar f);
                    lleq (LatticeDefs.LVar f) (LatticeDefs.LVar e)],
           Fun (lat_ty e, bool_ty)) ());
      (* bad: k = max(m, n) against inferred k' <= n', Integer n' -> Integer k' -> Integer n'. *)
      let w_bad =
        ([m; n; k],
         [opti (NumDefs.diff (lin m) (lin k)) (NumDefs.diff (lin n) (lin k))],
         Fun (int_ty m, Fun (int_ty n, int_ty k))) in
      let p_bad =
        ([k'; n'],
         [opti (cst 0) (NumDefs.diff (lin k') (lin n'))],
         Fun (int_ty n', Fun (int_ty k', int_ty n'))) in
      (match Contract.lacks ~ambient:[] ~written:w_bad ~published:p_bad () with
       | Contract.Strengthened (_, atoms), _, _ ->
         let s = Terms.pr_to_str Terms.pr_formula atoms in
         assert_bool ("expected n ≤ m for bad, got: " ^ s) (Aux.contains s "n ≤ m")
       | Contract.Satisfied, _, _ -> assert_failure "expected bad to fail"
       | Contract.Undetermined r, _, _ -> assert_failure ("unexpected Undetermined: " ^ r));
      (* Order diamond finite-domain entailment: Lo <= o /\ o <= A /\ o <= B |= o <= Lo (#468 review). *)
      let diamond = match OrderDefs.build_poset [["Lo"; "A"; "Hi"]; ["Lo"; "B"; "Hi"]] with
        | Ok p -> p | Error msg -> failwith msg in
      OrderDefs.with_order diamond (fun () ->
        let o = ov "o" in
        let ord_ty v = TCons (CNam "O", [TVar v]) in
        let oleq a b = Terms.A (Order_atom (OrderDefs.Leq (a, b, dummy_loc))) in
        let oc s = OrderDefs.Const s and ovt v = OrderDefs.OVar v in
        assert_satisfied "order diamond finite-domain entailment"
          ([o], [oleq (oc "Lo") (ovt o); oleq (ovt o) (oc "A"); oleq (ovt o) (oc "B")],
           Fun (ord_ty o, bool_ty))
          ([o], [oleq (ovt o) (oc "Lo")], Fun (ord_ty o, bool_ty)) ());
      (* Integer parity contradiction (2*k = 2*m + 1) makes type specialization vacuous (#468 review). *)
      assert_satisfied "integer parity unsat discharges type strengthening"
        ([a; k; m],
         [eq (NumDefs.Lin (2, 1, k)) (NumDefs.Add [NumDefs.Lin (2, 1, m); cst 1])],
         Fun (int_ty k, Fun (int_ty m, Fun (TVar a, TVar a))))
        ([k; m],
         [eq (NumDefs.Lin (2, 1, k)) (NumDefs.Add [NumDefs.Lin (2, 1, m); cst 1])],
         Fun (int_ty k, Fun (int_ty m, Fun (bool_ty, bool_ty)))) ();
      (* Nonlinear tautology 0 <= x * x must return Undetermined, never Strengthened (#468 review). *)
      (match Contract.lacks ~ambient:[]
               ~written:([x], [], Fun (num_ty x, bool_ty))
               ~published:([x], [leq (cst 0) (NumDefs.Mul [lin x; lin x])],
                           Fun (num_ty x, bool_ty)) () with
       | Contract.Undetermined reason, _, _ ->
         assert_bool reason (Aux.contains reason "nonlinear")
       | Contract.Satisfied, _, _ ->
         assert_failure "expected Undetermined on unproved nonlinear 0 <= x * x"
       | Contract.Strengthened (ws, atoms), _, _ ->
         assert_failure ("0 <= x * x must not be reported as Strengthened: "
                         ^ Contract.format_strengthened ws atoms));
      (* Type specialization exposing constrained index keeps witness linked across type and index (#468 review). *)
      (match Contract.lacks ~ambient:[]
               ~written:([a], [], Fun (TVar a, bool_ty))
               ~published:([y], [leq (cst 0) (lin y)], Fun (num_ty y, bool_ty)) () with
       | Contract.Strengthened (ws, atoms), _, _ ->
         assert_equal ~printer:string_of_int 1 (List.length ws);
         let formatted = Contract.format_strengthened ws atoms in
         let w_name = var_str (List.hd ws) in
         assert_bool ("expected explicit binder in: " ^ formatted)
           (Aux.contains formatted ("∃" ^ w_name ^ "."));
         assert_bool ("expected linked Num " ^ w_name ^ " in: " ^ formatted)
           (Aux.contains formatted ("a = (Num " ^ w_name ^ ")"));
         assert_bool ("expected linked 0 ≤ " ^ w_name ^ " in: " ^ formatted)
           (Aux.contains formatted ("0 ≤ " ^ w_name))
       | Contract.Satisfied, _, _ ->
         assert_failure "expected Strengthened on a -> Bool vs Num y [0 <= y] -> Bool"
       | Contract.Undetermined r, _, _ ->
         assert_failure ("unexpected Undetermined: " ^ r));
      (* Linked witness with undecided nonlinear guard returns Undetermined, never incomplete Strengthened (#468 confirm). *)
      (match Contract.lacks ~ambient:[]
               ~written:([a], [], Fun (TVar a, bool_ty))
               ~published:([n], [leq (cst 1) (NumDefs.Mul [lin n; lin n])],
                           Fun (int_ty n, bool_ty)) () with
       | Contract.Undetermined reason, _, _ ->
         assert_bool reason (Aux.contains reason "nonlinear")
       | Contract.Satisfied, _, _ ->
         assert_failure "expected Undetermined on linked nonlinear 1 <= n * n"
       | Contract.Strengthened (ws, atoms), _, _ ->
         assert_failure ("dropped linked nonlinear guard into incomplete Strengthened: "
                         ^ Contract.format_strengthened ws atoms));
      (* Linked witness with >64-element order returns Undetermined, never incomplete Strengthened (#468 confirm). *)
      let big_chain = List.init 65 (Printf.sprintf "E%d") in
      let big_order = match OrderDefs.build_poset [big_chain] with
        | Ok p -> p | Error msg -> failwith msg in
      OrderDefs.with_order big_order (fun () ->
        let o = ov "o" in
        let ord_ty v = TCons (CNam "Lvl", [TVar v]) in
        let oleq a b = Terms.A (Order_atom (OrderDefs.Leq (a, b, dummy_loc))) in
        match Contract.lacks ~ambient:[]
                ~written:([a], [], Fun (TVar a, bool_ty))
                ~published:([o], [oleq (OrderDefs.Const "E64") (OrderDefs.OVar o)],
                            Fun (ord_ty o, bool_ty)) () with
        | Contract.Undetermined reason, _, _ ->
          assert_bool reason (Aux.contains reason "order")
        | Contract.Satisfied, _, _ ->
          assert_failure "expected Undetermined on >64-element linked order guard"
        | Contract.Strengthened (ws, atoms), _, _ ->
          assert_failure ("dropped >64-element linked order guard into incomplete Strengthened: "
                          ^ Contract.format_strengthened ws atoms));
      (* Linked witness with unwitnessed private integer existential returns Undetermined (#468 confirm). *)
      (match Contract.lacks ~ambient:[]
               ~written:([a], [], Fun (TVar a, bool_ty))
               ~published:([n; j], [eq (NumDefs.Lin (2, 1, j)) (lin n)],
                           Fun (int_ty n, bool_ty)) () with
       | Contract.Undetermined _, _, _ -> ()
       | Contract.Satisfied, _, _ ->
         assert_failure "expected Undetermined on linked unwitnessed 2*j = n"
       | Contract.Strengthened (ws, atoms), _, _ ->
         assert_failure ("dropped linked private existential into incomplete Strengthened: "
                         ^ Contract.format_strengthened ws atoms));
      (* Written type equality exposes constructor argument before matching (#468 local review P2). *)
      let box_ty t = TCons (CNam "Box", [t]) in
      let a = tv "a" and b = tv "b" and c = tv "c" in
      assert_satisfied "written type equality before match"
        ([a; b], [Eqty (TVar a, box_ty (TVar b), dummy_loc)], Fun (TVar a, bool_ty))
        ([c], [], Fun (box_ty (TVar c), bool_ty)) ();
      (* Open-world lattice: unnamed element between A⊔B and C⊓D violates added e ≤ A⊔B (#468 round 2). *)
      let open_lat = match LatticeDefs.extend_poset LatticeDefs.empty_poset
          [["A"; "C"]; ["A"; "D"]; ["B"; "C"]; ["B"; "D"]] with
        | Ok p -> p | Error msg -> failwith msg in
      LatticeDefs.with_lattice open_lat (fun () ->
        let e = lv "e" in
        let lat_ty v = TCons (CNam "L", [TVar v]) in
        let lleq a b = Terms.A (Lattice_atom (LatticeDefs.Leq (a, b, dummy_loc))) in
        let lc s = LatticeDefs.Const s and lvt v = LatticeDefs.LVar v in
        let prem = [
          lleq (lc "A") (lvt e); lleq (lc "B") (lvt e);
          lleq (lvt e) (lc "C"); lleq (lvt e) (lc "D");
        ] in
        let extra = lleq (lvt e) (LatticeDefs.Join (lc "A", lc "B")) in
        match Contract.lacks ~ambient:[]
                ~written:([e], prem, Fun (lat_ty e, bool_ty))
                ~published:([e], extra :: prem, Fun (lat_ty e, bool_ty)) () with
        | Contract.Strengthened (_, atoms), _, _ ->
          assert_bool "expected e ≤ A ⊔ B" (atoms <> [])
        | Contract.Satisfied, _, _ ->
          assert_failure "open-world lattice must not prove e ≤ A ⊔ B by constant enumeration"
        | Contract.Undetermined r, _, _ ->
          assert_failure ("unexpected Undetermined on open-world lattice: " ^ r));
      (* Opti (max(n, m) = 0) complement checks all three violation branches (#468 round 2). *)
      let subopti a b = Terms.A (Num_atom (NumDefs.Subopti (a, b, dummy_loc))) in
      (match Contract.lacks ~ambient:[]
               ~written:([n; m], [leq (lin n) (cst 0); leq (lin m) (cst 0)],
                         Fun (int_ty n, Fun (int_ty m, bool_ty)))
               ~published:([n; m],
                           [leq (lin n) (cst 0); leq (lin m) (cst 0);
                            opti (lin n) (lin m)],
                           Fun (int_ty n, Fun (int_ty m, bool_ty))) () with
       | Contract.Strengthened (_, atoms), _, _ ->
         assert_bool "expected Opti strengthening" (atoms <> [])
       | Contract.Satisfied, _, _ ->
         assert_failure "n <= 0 /\\ m <= 0 must not entail 0 = max(n, m)"
       | Contract.Undetermined r, _, _ ->
         assert_failure ("unexpected Undetermined on Opti complement: " ^ r));
      assert_satisfied "Subopti (min(n, m) <= 0) entailed by n <= 0 /\\ m <= 0"
        ([n; m], [leq (lin n) (cst 0); leq (lin m) (cst 0)],
         Fun (int_ty n, Fun (int_ty m, bool_ty)))
        ([n; m], [leq (lin n) (cst 0); leq (lin m) (cst 0); subopti (lin n) (lin m)],
         Fun (int_ty n, Fun (int_ty m, bool_ty))) ();
      (* Unsatisfiable index premise discharges type-only strengthening (#468 local review P2). *)
      assert_satisfied "unsat index premise discharges type strengthening"
        ([a; n], [leq (cst 0) (lin n); leq (lin n) (cst (-1))],
         Fun (int_ty n, Fun (TVar a, TVar a)))
        ([n], [leq (cst 0) (lin n); leq (lin n) (cst (-1))],
         Fun (int_ty n, Fun (bool_ty, bool_ty))) ();
      (* Nested check_item keeps outer published-only binder IDs disjoint from inner binders (#468 local review P1). *)
      let outer_k = iv "k" and inner_y = iv "y" in
      let loc1 = { dummy_loc with beg_pos = { dummy_loc.beg_pos with Lexing.pos_lnum = 1; pos_cnum = 1 } } in
      let loc2 = { dummy_loc with beg_pos = { dummy_loc.beg_pos with Lexing.pos_lnum = 2; pos_cnum = 10 } } in
      let outer_w = [n], [], Fun (int_ty n, bool_ty) in
      let outer_p = [n; outer_k], [leq (cst 0) (lin outer_k)], Fun (int_ty n, bool_ty) in
      let inner_w = [inner_y], [], Fun (int_ty inner_y, bool_ty) in
      let inner_p = [inner_y], [eq (lin inner_y) (lin outer_k)], Fun (int_ty inner_y, bool_ty) in
      let src_item =
        LetRecVal (None, "outer",
                   Letrec (None, Some { scheme = inner_w; flexible = false },
                           "inner", Var ("x", loc2), Var ("x", loc2), loc2),
                   Some { scheme = outer_w; flexible = true }, [], loc1) in
      let ann_item =
        ILetRecVal (None, "outer",
                    Letrec (None, (inner_p, false, Written),
                            "inner", Var ("x", loc2), Var ("x", loc2), loc2),
                    outer_p, [], no_choices, Written, loc1) in
      match Contract.check_item src_item [ann_item] with
      | [inner_v; _outer_v] ->
        assert_equal ~printer:Fun.id "inner" inner_v.Contract.name;
        (match inner_v.Contract.outcome with
         | Contract.Strengthened (_, _) -> ()
         | Contract.Satisfied ->
           assert_failure "inner y = k collided with outer published-only binder ID"
         | Contract.Undetermined r ->
           assert_failure ("unexpected Undetermined on inner y = k: " ^ r))
      | vs ->
        assert_failure (Printf.sprintf "expected 2 verdicts, got %d" (List.length vs)));
  "#1241: a refusal names two indices apart when generated names print like written ones" >:: (fun () ->
      let open Defs in
      let open Terms in
      Terms.preserving_fresh_ids @@ fun () ->
      let iv s = VNam (Int_sort, s) in
      let lin v = NumDefs.Lin (1, 1, v) in
      let leq a b = A (Num_atom (NumDefs.Leq (a, b, dummy_loc))) in
      let fn v = Fun (TCons (CNam "Integer", [Alien (Num_term (lin v))]),
                      TCons (CNam "Bool", [])) in
      let at line = { dummy_loc with beg_pos = {
          dummy_loc.beg_pos with Lexing.pos_lnum = line; pos_cnum = line } } in
      let body = Var ("x", at 2) in
      (* The names [n1] and [n2] of the generated indices, and every letter for
         an index, are taken. *)
      Terms.reset_state ();
      let i1 = fresh_var Int_sort in
      let i2 = fresh_var Int_sort in
      let names = List.map iv ["n"; "k"; "i"; "j"; "m"; "l"] in
      let outer = names, [], fn (iv "n") in
      let inner own bounds =
        let k = iv "k" in
        let published = [k], List.map (fun u -> leq (lin k) (lin u)) bounds, fn k in
        let source = LetRecVal (None, "outer",
            Letrec (None, Some { scheme = [own], [], fn own; flexible = false },
                    "inner", body, body, at 2),
            Some { scheme = outer; flexible = true }, [], at 1) in
        let annotated = ILetRecVal (None, "outer",
            Letrec (None, (published, false, Written), "inner", body, body, at 2),
            outer, [], no_choices, Written, at 1) in
        match Contract.check_item source [annotated] with
        | { Contract.outcome = Contract.Strengthened (_, atoms); _ } :: _ ->
          List.map var_str (VarSet.elements (fvs_formula atoms))
        | _ -> assert_failure "the inner contract is not refused" in
      List.iter (fun own ->
          let shown = inner (iv own) [i1; i2] in
          assert_equal ~msg:own ~printer:string_of_int 3
            (List.length (Aux.unique_sorted shown)))
        ["n1"; "n2"; "a"]);

  "#658: dead-arm opening ancestry" >::: (
    let open Defs in
    let open Terms in
    let loc = dummy_loc in
    let bool_t = TCons (booltype, []) in
    let str_t = TCons (stringtype, []) in
    let noop () = () in
    let run cn =
      let q, cn = prenexize cn in
      ignore (normalize_with_arms ~allow_dead:true q cn) in
    let assert_mismatch label cn =
      match run cn with
      | () ->
        assert_failure (label ^ ": expected Type mismatch, but dead-arm validation accepted")
      | exception Contradiction (Type_sort, msg, _, _) ->
        assert_equal ~printer:Fun.id "Type mismatch" msg
      | exception exn ->
        assert_failure (label ^ ": unexpected exception " ^ Printexc.to_string exn) in
    let assert_multi label cn =
      match run cn with
      | () ->
        assert_failure (label ^ ": expected multiple enclosing branches refusal")
      | exception Report_toplevel (msg, _) ->
        assert_equal ~printer:Fun.id
          "Dead-arm validation cannot combine multiple enclosing branches" msg
      | exception exn ->
        assert_failure (label ^ ": unexpected exception " ^ Printexc.to_string exn) in
    let lin v = NumDefs.Lin (1, 1, v) and cst n = NumDefs.Cst (n, 1) in
    let le x y = Terms.A (Num_atom (NumDefs.Leq (x, y, loc))) in
    let eq x y = Terms.A (Num_atom (NumDefs.Eq (x, y, loc))) in
    let tv name = VNam (Type_sort, name) in
    let iv name = VNam (Int_sort, name) in
    [
      "sibling openings with identical premises reject mismatch" >:: (fun () ->
          let s = tv "s" and v = tv "v" and p_var = tv "p" in
          let b1 = tv "b1" and b2 = tv "b2" in
          let p = Eqty (TVar p_var, bool_t, loc) in
          let clash = Eqty (TVar s, str_t, loc) in
          let mk dead_ty =
            Ex (VarSet.of_list [s; v; p_var],
                And [
                  A [Eqty (TVar s, bool_t, loc)];
                  Or (b1, [VarSet.empty, A [], [p], noop],
                      A [Eqty (TVar v, bool_t, loc)]);
                  Or (b2, [VarSet.empty, A [], [p], noop],
                      Impl ([clash], A [Eqty (TVar v, dead_ty, loc)]));
                ]) in
          assert_mismatch "conflicting sibling" (mk str_t);
          run (mk bool_t));
      "sibling opening with empty premise rejects mismatch" >:: (fun () ->
          let s = tv "s" and v = tv "v" and b1 = tv "b1" in
          let clash = Eqty (TVar s, str_t, loc) in
          let mk dead_ty =
            Ex (VarSet.of_list [s; v],
                And [
                  A [Eqty (TVar s, bool_t, loc)];
                  Or (b1, [VarSet.empty, A [], [], noop],
                      A [Eqty (TVar v, bool_t, loc)]);
                  Impl ([clash], A [Eqty (TVar v, dead_ty, loc)]);
                ]) in
          assert_mismatch "empty-premise sibling" (mk str_t);
          run (mk bool_t));
      "sibling opening with subset premise under shared implication rejects mismatch" >:: (fun () ->
          let s = tv "s" and v = tv "v" and p_var = tv "p" and q_var = tv "q" in
          let b1 = tv "b1" in
          let p = Eqty (TVar p_var, bool_t, loc) in
          let q_atom = Eqty (TVar q_var, bool_t, loc) in
          let clash = Eqty (TVar s, str_t, loc) in
          let cn =
            Ex (VarSet.of_list [s; v; p_var; q_var],
                Impl ([q_atom],
                      And [
                        A [Eqty (TVar s, bool_t, loc)];
                        Or (b1, [VarSet.empty, A [], [p], noop],
                            A [Eqty (TVar v, bool_t, loc)]);
                        Impl ([p; clash], A [Eqty (TVar v, str_t, loc)]);
                      ])) in
          assert_mismatch "subset-premise sibling" cn);
      "nested and deferred ancestor openings do not double-count" >:: (fun () ->
          let s = tv "s" and p1_var = tv "p1" and p2_var = tv "p2" and ps_var = tv "ps" in
          let b1 = tv "b1" and b2 = tv "b2" in
          let k1 = iv "k1" and k2 = iv "k2" and n = iv "n" in
          let p1 = Eqty (TVar p1_var, bool_t, loc) in
          let p2 = Eqty (TVar p2_var, bool_t, loc) in
          let ps = Eqty (TVar ps_var, bool_t, loc) in
          let clash = Eqty (TVar s, str_t, loc) in
          let sum = eq (lin n) (NumDefs.Add [lin k1; lin k2]) in
          let cn =
            Ex (VarSet.of_list [s; p1_var; p2_var; ps_var; k1; k2; n],
                And [
                  A [Eqty (TVar s, bool_t, loc); sum];
                  Or (b1, [VarSet.empty, A [], [p1], noop],
                      And [
                        A [le (lin k1) (cst 0)];
                        Or (b2, [VarSet.empty, A [], [p2], noop],
                            And [
                              A [le (lin k1) (cst 0)];
                              Impl ([ps], A [le (lin k1) (cst 0)]);
                              Impl ([clash], A [le (cst 1) (lin n)]);
                            ]);
                      ]);
                ]) in
          run cn);
      "nested dead arm excludes ancestor inner branch but keeps siblings" >:: (fun () ->
          let s1 = tv "s1" and s2 = tv "s2" in
          let p_anc = tv "pa" and p_s1 = tv "ps1" and p_s2 = tv "ps2" in
          let k1 = iv "k1" and k2 = iv "k2" and n = iv "n" in
          let clash1 = Eqty (TVar s1, str_t, loc) in
          let clash2 = Eqty (TVar s2, str_t, loc) in
          let sum = eq (lin n) (NumDefs.Add [lin k1; lin k2]) in
          let mk extra_sib =
            Ex (VarSet.of_list [s1; s2; p_anc; p_s1; p_s2; k1; k2; n],
                And [
                  A [Eqty (TVar s1, bool_t, loc); Eqty (TVar s2, bool_t, loc); sum];
                  Impl ([clash1],
                        And ([
                          Impl ([Eqty (TVar p_s1, bool_t, loc)], A [le (lin k1) (cst 0)]);
                          Impl ([Eqty (TVar p_anc, bool_t, loc)],
                                And [
                                  A [le (lin k1) (cst 5)];
                                  Impl ([clash2], A [le (cst 1) (lin n)]);
                                ]);
                        ] @ extra_sib));
                ]) in
          run (mk []);
          assert_multi "two inner siblings"
            (mk [Impl ([Eqty (TVar p_s2, bool_t, loc)], A [le (lin k2) (cst 0)])]));
      "live-only shared variable prevents subsumption of disagreeing branches" >:: (fun () ->
          let s = tv "s" and r = tv "r" and w = tv "w" in
          let x = tv "x" and y = tv "y" and z = tv "z" in
          let p1 = tv "p1" and p2 = tv "p2" in
          let clash = Eqty (TVar s, str_t, loc) in
          let cn =
            Ex (VarSet.of_list [s; r; w; x; y; z; p1; p2],
                And [
                  A [Eqty (TVar s, bool_t, loc)];
                  Impl ([Eqty (TVar p1, bool_t, loc)],
                        A [Eqty (TVar r, bool_t, loc); Eqty (TVar z, TVar x, loc)]);
                  Impl ([Eqty (TVar p2, bool_t, loc)],
                        A [Eqty (TVar r, bool_t, loc); Eqty (TVar z, TVar y, loc)]);
                  Impl ([clash],
                        A [Eqty (TVar r, TVar w, loc);
                           Eqty (TVar x, bool_t, loc);
                           Eqty (TVar y, str_t, loc)]);
                ]) in
          assert_multi "live-shared z mismatch" cn);
      "nested dead arms keep inherited obligation count constant" >:: (fun () ->
          let s = tv "s" in
          let clash = Eqty (TVar s, str_t, loc) in
          let rec nest depth body =
            if depth <= 0 then [], body
            else
              let si = tv ("s" ^ string_of_int depth) in
              let vs, inner = nest (depth - 1) body in
              si :: vs,
              And [
                A [Eqty (TVar si, bool_t, loc)];
                Impl ([Eqty (TVar si, str_t, loc)], inner);
              ] in
          let measure_obls cn =
            let peak = ref 0 in
            let q, cn = prenexize cn in
            ignore (normalize_with_arms ~allow_dead:true ~dead_arm_obl_max:peak q cn);
            !peak in
          let check_const label mk =
            let shallow = measure_obls (mk 2) in
            let deep = measure_obls (mk 12) in
            assert_bool (label ^ ": expected positive obligation count") (shallow > 0);
            assert_equal ~msg:(label ^ ": obligation count grew with nesting")
              ~printer:string_of_int shallow deep in
          (* Numeric obligation inside outer dead arm, inherited through nested dead arms. *)
          let n = iv "n" and k = iv "k" in
          check_const "numeric" (fun d ->
              let svs, inner = nest d (A [Eqty (bool_t, bool_t, loc)]) in
              Ex (VarSet.of_list (s :: n :: k :: svs),
                  And [
                    A [Eqty (TVar s, bool_t, loc)];
                    Impl ([clash],
                          And [
                            A [eq (lin k) (lin n)];
                            inner;
                          ]);
                  ]));
          (* Order obligation inside outer dead arm, inherited through nested dead arms. *)
          let ord_poset = match OrderDefs.build_poset [["P"; "Q"]] with
            | Ok p -> p | Error msg -> assert_failure msg in
          let o1 = VNam (Order_sort, "o1") and o2 = VNam (Order_sort, "o2") in
          OrderDefs.with_order ord_poset (fun () ->
              check_const "order" (fun d ->
                  let svs, inner = nest d (A [Eqty (bool_t, bool_t, loc)]) in
                  Ex (VarSet.of_list (s :: o1 :: o2 :: svs),
                      And [
                        A [Eqty (TVar s, bool_t, loc)];
                        Impl ([clash],
                              And [
                                A [Terms.A (Order_atom (OrderDefs.Eq (OrderDefs.OVar o2, OrderDefs.OVar o1, loc)))];
                                inner;
                              ]);
                      ])));
          (* Lattice obligation inside outer dead arm, inherited through nested dead arms. *)
          let lat_poset = match LatticeDefs.extend_poset LatticeDefs.empty_poset [["P"; "Q"]] with
            | Ok p -> p | Error msg -> assert_failure msg in
          let e1 = VNam (Lattice_sort, "e1") and e2 = VNam (Lattice_sort, "e2") in
          LatticeDefs.with_lattice lat_poset (fun () ->
              check_const "lattice" (fun d ->
                  let svs, inner = nest d (A [Eqty (bool_t, bool_t, loc)]) in
                  Ex (VarSet.of_list (s :: e1 :: e2 :: svs),
                      And [
                        A [Eqty (TVar s, bool_t, loc)];
                        Impl ([clash],
                              And [
                                A [Terms.A (Lattice_atom (LatticeDefs.Eq (LatticeDefs.LVar e2, LatticeDefs.LVar e1, loc)))];
                                inner;
                              ]);
                      ]))));
    ]);

  "#1208: simplify merges each branch into the next one with an equivalent premise" >:: (fun () ->
      let open Defs in
      let open Terms in
      let open NumDefs in
      let ty name = TVar (VNam (Type_sort, name)) and x = VNam (Num_sort, "x") in
      let con name = TCons (CNam name, []) in
      let eq a b = Eqty (a, b, dummy_loc) in
      let bound k = a_num (Leq (Cst (k, 1), Lin (1, 1, x), dummy_loc)) in
      let clash = [eq (ty "a") (con "Int"); eq (ty "a") (con "Bool")] in
      let brs = [
        [eq (ty "a") (con "Int")], [bound 1];
        clash, [bound 2];
        [eq (ty "b") (con "Int")], [bound 3];
        [eq (con "Int") (ty "a")], [bound 4];
        clash, [bound 5];
        [eq (ty "a") (con "Int")], [bound 6]] in
      (* Solving a conclusion reverses its numeric atoms. *)
      let merged =
        List.map (fun (_, concl) ->
            map_some (function
                | A (Num_atom (Leq (Cst (k, 1), _, _))) -> Some k
                | _ -> None) concl)
          (simplify (vars_of_list [VNam (Type_sort, "a"); VNam (Type_sort, "b"); x])
             empty_q brs) in
      assert_equal ~msg:"a contradictory premise stays apart"
        ~printer:(fun rows -> String.concat "; " (List.map (fun row ->
            String.concat "," (List.map string_of_int row)) rows))
        [[3]; [6;4;1]; [2]; [5]] merged);

  "#1208: simplify solves each premise once" >:: (fun () ->
      (* [unify] asks [cmp_v] to orient each equation between two variables.
         As with the calls to a local function, each premise holds the earlier
         ones, so twice the branches have four times the equations. *)
      let open Defs in
      let open Terms in
      let oriented branches =
        let var i = VId (Type_sort, i) in
        let eq i = Eqty (TVar (var (2*i)), TVar (var (2*i+1)), dummy_loc) in
        let concl i = Eqty (TVar (var (2*branches+i)), ty_unit, dummy_loc) in
        let brs = List.init branches (fun n -> List.init (n+1) eq, [concl n]) in
        let asked = ref 0 in
        let q = {empty_q with cmp_v = (fun _ _ -> incr asked; Same_quant)} in
        let preserve = vars_of_list (List.init (3*branches) var) in
        assert_equal ~msg:"no two premises are equivalent" ~printer:string_of_int
          branches (List.length (simplify preserve q brs));
        !asked in
      let once = oriented 20 and twice = oriented 40 in
      assert_bool
        (Printf.sprintf
           "expected under 5 times the oriented equations for twice the branches, got %d and %d"
           once twice)
        (0 < once && twice < 5 * once));

  "observer: prenex prefix and pre-simplify merge visibility" >::
    (fun () ->
      Terms.reset_state ();
      Infer.reset_state ();
      let loc = Defs.dummy_loc in
      let tv name = Defs.VNam (Defs.Type_sort, name) in
      let a = tv "a" and u = tv "u" and b = tv "b" and c = tv "c" in
      let t_a = Terms.TVar a and t_u = Terms.TVar u
      and t_b = Terms.TVar b and t_c = Terms.TVar c in
      let int_t = Terms.TCons (Terms.CNam "Int", []) in
      (* Three alternating blocks: Exists {a}, Forall {u}, Exists {b, c}.
         Two branches share the exact same premise [t_u = int_t] and mention [a];
         a third branch is a detached singleton mentioning only [c]. *)
      let cn =
        Ex (Defs.VarSet.singleton a,
            All (Defs.VarSet.singleton u,
                 Ex (Defs.VarSet.of_list [b; c],
                     And [
                       Impl ([Terms.Eqty (t_u, int_t, loc)],
                             A [Terms.Eqty (t_a, t_b, loc)]);
                       Impl ([Terms.Eqty (t_u, int_t, loc)],
                             A [Terms.Eqty (t_a, int_t, loc)]);
                       Impl ([],
                             A [Terms.Eqty (t_c, int_t, loc)]);
                     ]))) in
      let q_ops, prefix, cn' = prenexize_with_prefix cn in
      assert_equal ~msg:"expected 3 alternating prefix blocks" ~printer:string_of_int
        3 (List.length prefix);
      let block_tags = List.map (function
          | NumQuery.Exists vs -> "E", Defs.VarSet.cardinal vs
          | NumQuery.Forall vs -> "A", Defs.VarSet.cardinal vs) prefix in
      assert_equal ~msg:"expected E(1), A(1), E(2)"
        [("E", 1); ("A", 1); ("E", 2)] block_tags;
      let _, pre_brs, _ = normalize_with_arms q_ops cn' in
      assert_equal ~msg:"pre-simplify must keep all 3 branches distinct" ~printer:string_of_int
        3 (List.length pre_brs);
      let post_brs = simplify (Defs.VarSet.of_list [a; b; c]) q_ops pre_brs in
      assert_equal ~msg:"post-simplify merges the two identical-premise branches"
        ~printer:string_of_int
        2 (List.length post_brs);
      let degree v =
        List.fold_left (fun acc (p, k) ->
            let vs = Defs.VarSet.union (Terms.fvs_formula p) (Terms.fvs_formula k) in
            if Defs.VarSet.mem v vs then acc + 1 else acc) 0 pre_brs in
      assert_equal ~msg:"shared existential a appears in 2 branches" ~printer:string_of_int
        2 (degree a);
      assert_equal ~msg:"local existential b appears in 1 branch" ~printer:string_of_int
        1 (degree b);
      assert_equal ~msg:"detached existential c appears in 1 branch" ~printer:string_of_int
        1 (degree c));

  "observer: infer_prog item events and parity with unobserved run" >::
    (fun () ->
      let src =
        "datatype T : type * type\n\
         datacons K : ∀a. a ⟶ T (a, a)\n\
         let id_k = function K x -> x\n" in
      let run_plain () =
        Terms.reset_state ();
        Infer.reset_state ();
        let parsed = InvarGenT.parse (Lexing.from_string src) in
        InvarGenT.infer_parsed (InvarGenT.infer ~check:false) parsed in
      let events = ref [] in
      let norms = ref [] in
      let run_observed () =
        Terms.reset_state ();
        Infer.reset_state ();
        let parsed = InvarGenT.parse (Lexing.from_string src) in
        InvarGenT.infer_parsed
          (InvarGenT.infer ~check:false
             ~on_item_event:(fun ev -> events := ev :: !events)
             ~on_normalized:(fun nc -> norms := nc :: !norms))
          parsed in
      let _, annot_plain = run_plain () in
      let _, annot_obs = run_observed () in
      let sig_plain = Terms.pr_to_str Terms.pr_signature annot_plain in
      let sig_obs = Terms.pr_to_str Terms.pr_signature annot_obs in
      assert_equal ~msg:"observed inference must match plain signature"
        ~printer:(fun x -> x) sig_plain sig_obs;
      let evs = List.rev !events in
      assert_bool "expected Item_declarations event"
        (List.exists (function Item_declarations _ -> true | _ -> false) evs);
      assert_bool "expected Item_enter for id_k"
        (List.exists (function
            | Item_enter { name = "id_k"; kind = Item_let_var; diagnostic_retry = false; _ } -> true
            | _ -> false) evs);
      assert_bool "expected committed Item_done for id_k"
        (List.exists (function
            | Item_done { name = "id_k"; committed = true; diagnostic_retry = false; _ } -> true
            | _ -> false) evs);
      assert_equal ~msg:"expected 1 normalized constraint observation"
        ~printer:string_of_int 1 (List.length !norms);
      let nc = List.hd !norms in
      assert_bool "expected non-empty pre_simplify branches"
        (match nc.InvarGenT.nc_pre_simplify with Some (_ :: _) -> true | _ -> false);
      assert_bool "expected non-empty prefix"
        (nc.InvarGenT.nc_prefix <> []));

  "HoleObs.Make direct graph tests: repeated emission, unresolved choices, partial coverage and sequence frames" >:: (fun () ->
      let module HO = HoleObs.Make (struct
        type cnstrnt = Terms.formula
        let shallow_atoms acc f = List.rev_append f acc
      end) in
      let next_id = ref 0 in
      let mk_oe ?(fvs = []) ~lo ~hi oe_kind =
        incr next_id;
        { HO.oe_id = !next_id; oe_fvs = fvs; oe_lo = lo; oe_hi = hi; oe_kind } in
      let mk_hole hole_id =
        {
          HO.hole_id;
          hole_loc = Defs.dummy_loc;
          hole_goal = TVar (Defs.VNam (Defs.Type_sort, "a"));
          hole_scope = [];
          hole_requires = ref [];
          hole_arm_requires = ref [];
          hole_let_bodies = ref [];
          hole_obs_unavailable = ref None;
          hole_recursive_use = ref false;
          hole_unproved = ref false;
          hole_gamma = [];
          hole_outer = [];
          hole_cases = None;
          hole_split_outer = None;
          hole_guard = None;
          hole_in_body = true;
          hole_seq_eligible = ref false;
        } in
      let mk_arm ?(vars = []) ?(guarded = false) ?(has_prem = false) ?(pattern = []) oa_body =
        {
          HO.oa_whole = vars;
          oa_other = [];
          oa_vars = vars;
          oa_ignores_argument = not (List.exists (fun x -> List.mem x oa_body.HO.oe_fvs) vars);
          oa_guarded = guarded;
          oa_first_guard = None;
          oa_later_guards = [];
          oa_body;
          oa_dead = None;
          oa_has_prem = has_prem;
          oa_binders = Defs.VarSet.empty;
          oa_pattern = pattern;
          oa_premise = if has_prem then None else Some [];
        } in
      let atom1 =
        Terms.A (Terms.Num_atom (NumDefs.Leq (NumDefs.Cst (0, 1), NumDefs.Cst (1, 1), Defs.dummy_loc))) in
      let atom2 =
        Terms.A (Terms.Num_atom (NumDefs.Leq (NumDefs.Cst (1, 1), NumDefs.Cst (2, 1), Defs.dummy_loc))) in
      (* 1. Repeated emission of one Oe_cns via a local straight-line closure
         invoked twice deduplicates by oe_id and keeps the hole available. *)
      let h1 = mk_hole 1 in
      let cns1 = mk_oe ~lo:max_int ~hi:0 (HO.Oe_cns [[atom1]]) in
      let cns2 = mk_oe ~lo:max_int ~hi:0 (HO.Oe_cns [[atom2]]) in
      let var_x = mk_oe ~fvs:["x"] ~lo:max_int ~hi:0 (HO.Oe_var ("x", None)) in
      let lam_body = mk_oe ~fvs:["x"] ~lo:max_int ~hi:0 (HO.Oe_seq ([cns1], Some var_x)) in
      let lam_f = mk_oe ~lo:max_int ~hi:0 (HO.Oe_lam ([], [mk_arm ~vars:["x"] lam_body], [])) in
      let hole1_oe = mk_oe ~lo:1 ~hi:1 (HO.Oe_hole h1) in
      let var_f = mk_oe ~fvs:["f"] ~lo:max_int ~hi:0 (HO.Oe_var ("f", None)) in
      let app1 = mk_oe ~fvs:["f"] ~lo:1 ~hi:1 (HO.Oe_app (var_f, hole1_oe)) in
      let app2 = mk_oe ~fvs:["f"] ~lo:1 ~hi:1 (HO.Oe_app (var_f, app1)) in
      let seq_body = mk_oe ~fvs:["f"] ~lo:1 ~hi:1 (HO.Oe_seq ([cns2], Some app2)) in
      let let_f = mk_oe ~lo:1 ~hi:1 (HO.Oe_let (["f"], [], lam_f, seq_body, false, false)) in
      let root1 = mk_oe ~lo:1 ~hi:1 (HO.Oe_attach ([h1], [], [], let_f)) in
      HO.run_obs_graph [h1] root1;
      assert_equal ~msg:"repeated emission must keep hole available"
        None !(h1.hole_obs_unavailable);
      assert_equal ~msg:"same Oe_cns emitted twice must appear once alongside cns2"
        ~printer:string_of_int 2 (List.length !(h1.hole_requires));
      assert_bool "requires must contain atom1" (List.mem atom1 !(h1.hole_requires));
      assert_bool "requires must contain atom2" (List.mem atom2 !(h1.hole_requires));
      (* 2. Passing an outer hole to a two-arm choice lambda marks the hole
         unavailable with obs_ambiguous_msg and leaves requirements empty. *)
      let h2 = mk_hole 2 in
      let hole2_oe = mk_oe ~lo:2 ~hi:2 (HO.Oe_hole h2) in
      let arm1_body = mk_oe ~fvs:["y"] ~lo:max_int ~hi:0 (HO.Oe_var ("y", None)) in
      let arm2_body = mk_oe ~lo:max_int ~hi:0 (HO.Oe_cns [[atom1]]) in
      let choice_lam =
        mk_oe ~lo:max_int ~hi:0
          (HO.Oe_lam ([], [mk_arm ~vars:["y"] arm1_body; mk_arm ~vars:["y"] arm2_body], [])) in
      let choice_app = mk_oe ~lo:2 ~hi:2 (HO.Oe_app (choice_lam, hole2_oe)) in
      let root2 = mk_oe ~lo:2 ~hi:2 (HO.Oe_attach ([h2], [], [], choice_app)) in
      HO.run_obs_graph [h2] root2;
      assert_equal ~msg:"unresolved choice must mark hole unavailable"
        (Some HO.obs_ambiguous_msg) !(h2.hole_obs_unavailable);
      assert_equal ~msg:"unavailable hole must emit no requirements"
        [] !(h2.hole_requires);
      (* A refutable first arm keeps what it requires beside its premise. *)
      let refutable premise =
        let h = mk_hole 2 in
        let arm = {(mk_arm ~vars:["y"] ~has_prem:true ~pattern:[atom2] arm2_body)
                   with HO.oa_premise = premise} in
        let lam = mk_oe ~lo:max_int ~hi:0
            (HO.Oe_lam ([], [arm; mk_arm ~vars:["y"] ~has_prem:true arm1_body], [])) in
        let app = mk_oe ~lo:2 ~hi:2 (HO.Oe_app (lam, mk_oe ~lo:2 ~hi:2 (HO.Oe_hole h))) in
        HO.run_obs_graph [h] (mk_oe ~lo:2 ~hi:2 (HO.Oe_attach ([h], [], [], app)));
        assert_equal ~msg:"refutable arm keeps the hole available" None !(h.hole_obs_unavailable);
        assert_equal ~msg:"refutable arm states no plain requirement" [] !(h.hole_requires);
        List.map (fun r -> r.HO.ar_premise, r.HO.ar_atoms) !(h.hole_arm_requires) in
      assert_equal ~msg:"readable premise" [Some [atom2], [atom1]] (refutable (Some []));
      assert_equal ~msg:"unknown premise" [None, [atom1]] (refutable None);
      (* 3. The outer pass serves both endpoints. Only the middle hole
         needs the inner collection, which cannot supply the outer atom. *)
      let left = mk_hole 1 and middle = mk_hole 2 and right = mk_hole 3 in
      let holes = [left; middle; right] in
      let nodes = List.map (fun (h : HO.hole_observation) ->
          mk_oe ~lo:h.hole_id ~hi:h.hole_id (HO.Oe_hole h)) holes in
      let node kind = mk_oe ~lo:1 ~hi:3 kind in
      let inner = node (HO.Oe_attach (holes, [], [], node (HO.Oe_bag (cns1 :: nodes)))) in
      let outer = node (HO.Oe_attach ([left; right], [], [], node (HO.Oe_bag [cns2; inner]))) in
      HO.run_obs_graph holes outer;
      List.iter (fun (h : HO.hole_observation) ->
          assert_equal ~msg:"partial coverage keeps all holes available"
            None !(h.hole_obs_unavailable);
          assert_equal ~msg:"each hole gets the inner atom exactly once"
            [atom1] (List.filter ((=) atom1) !(h.hole_requires));
          assert_equal ~msg:"only the endpoints get the outer atom"
            (if h == middle then [] else [atom2])
            (List.filter ((=) atom2) !(h.hole_requires)))
        holes;
      (* 4. A guard reached in one arm at an unused sequence tail (#968) or in
         a discarded operand (#1038) keeps its report and takes no requirement
         from the other arm. An attachment targeting it from that arm is the
         leak this would see. *)
      let frame_case scope_kind sibling =
        let h = { (mk_hole 1) with HO.hole_seq_eligible = ref true } in
        let guard = mk_oe ~lo:1 ~hi:1 (HO.Oe_hole h) in
        let choice = mk_oe ~lo:1 ~hi:1
            (HO.Oe_lam ([], [mk_arm guard; mk_arm (sibling h)], [])) in
        let unit = mk_oe ~lo:max_int ~hi:0 (HO.Oe_cns []) in
        let call = mk_oe ~lo:1 ~hi:1 (HO.Oe_app (choice, unit)) in
        let frame = mk_oe ~lo:1 ~hi:1 (HO.Oe_arg_scope ([], scope_kind, call)) in
        let operands, tail =
          if scope_kind = HO.Seq_discard_scope then [frame], unit else [unit], frame in
        HO.run_obs_graph [h] (mk_oe ~lo:1 ~hi:1 (HO.Oe_seq (operands, Some tail)));
        h in
      let callback = mk_oe ~lo:max_int ~hi:0 (HO.Oe_cns [[atom1]]) in
      List.iter (fun (label, scope_kind) ->
          let h = frame_case scope_kind (fun _ -> callback) in
          assert_equal ~msg:("a guard stays available: " ^ label)
            None !(h.hole_obs_unavailable);
          assert_equal ~msg:("the other arm charges the guard nothing: " ^ label)
            [] !(h.hole_requires);
          let leaked = frame_case scope_kind (fun h ->
              mk_oe ~lo:1 ~hi:1 (HO.Oe_attach ([h], [], [], callback))) in
          assert_equal ~msg:("an attachment in the other arm would charge the guard: " ^ label)
            [atom1] !(leaked.hole_requires))
        ["unused tail", HO.Seq_tail_scope; "discarded operand", HO.Seq_discard_scope]);

  (* FIXME: write some very simple test -- verifiable by reading. *)
(*
  "constraints: eval" >::
    (fun () ->
      Terms.reset_state ();
      Infer.reset_state ();
      let prog = (normalize_program % Parser.program Lexer.token)
	(Lexing.from_string
"") in
      try
        let preserve, cn = infer_prog_mockup prog in
        (*[* Format.printf "cn:@\n%a@\n" pr_cnstrnt cn; *)
        let cmp_v, uni_v, brs = normalize cn in
        let uni_v v =
          try Hashtbl.find uni_v v with Not_found -> false in
        let sbrs = simplify preserve cmp_v uni_v brs in
        ignore (Format.flush_str_formatter ());
        pr_brs Format.str_formatter sbrs;
        assert_equal ~printer:(fun x -> x)
""
          (Format.flush_str_formatter ());
      with (Terms.Report_toplevel _ | Terms.Contradiction _) as exn ->
        ignore (Format.flush_str_formatter ());
        Terms.pr_exception Format.str_formatter exn;
        assert_failure (Format.flush_str_formatter ())
    );
*)
]
