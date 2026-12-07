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
