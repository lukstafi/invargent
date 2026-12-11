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

  "#388: prenexize records an outer universal and its nested existential" >:: (fun () ->
    let open Defs in
    let k = VNam (Int_sort, "k") and n = VNam (Int_sort, "n") in
    let q, _ = prenexize (All (VarSet.singleton k, Ex (VarSet.singleton n, And []))) in
    assert_bool "k is universal" (q.uni_v k);
    assert_bool "n is existential" (not (q.uni_v n));
    assert_equal Left_of (q.cmp_v k n);
    assert_bool "k encloses n" (q.upward_of k n));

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
         NumS.implies_cnj (NumS.satisfiable_exn num_phi)
           [Eq (Mul [Lin (1, 1, n); Lin (1, 1, m)], Cst (1, 1), loc)]);
      assert_bool "branch-local nonlinear equation stays out of published scheme"
        (not (VarSet.mem local_k (Terms.fvs_formula published_phi)));
      assert_bool "published type preserves Pair shape"
        (match published_ty with TCons (CNam "Pair", [_; _]) -> true | _ -> false));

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

  "#183: covers_written_domain uses max_rows instead of a fixed extremum count cap" >::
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
        let written = vars, lin :: optis, ty in
        let inferred = vars, goal_atoms (lin, optis), ty in
        written, inferred in
      (* 7 written extrema with a branch-splitting goal fit inside max_rows = 4096. *)
      let w7, i7 = mk_scheme 7 (fun (lin, optis) -> [lin; List.hd optis]) in
      assert_bool "7 written extrema should be covered without max_extrema cap"
        (covers_written_domain w7 i7 loc);
      (* 15 written extrema with a linear goal prove without splitting all branches. *)
      let w15_lin, i15_lin = mk_scheme 15 (fun (lin, _) -> [lin]) in
      assert_bool "15 written extrema with linear goal should be covered"
        (covers_written_domain w15_lin i15_lin loc);
      (* 15 written extrema with an extremum goal exceed max_rows = 4096 and fail closed. *)
      let w15_ext, i15_ext = mk_scheme 15 (fun (lin, optis) -> [lin; List.hd optis]) in
      assert_bool "15 written extrema requiring branch splits should hit max_rows and fail closed"
        (not (covers_written_domain w15_ext i15_ext loc)));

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
