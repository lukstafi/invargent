(* Static purity check for [invargent_search] (src/search/*.ml).

   Scope and boundary (closed, syntactic parsetree check):
   - Reads every [.ml] file passed on the command line (src/search/*.ml).
   - Walks every module structure item across top-level modules, submodules,
     included/opened structures, and functor bodies (Pmod_structure,
     Pmod_functor, Pmod_constraint, Pstr_include, Pstr_open).
   - Rejects at module/functor structure-item evaluation level (outside
     function bodies Pexp_function):
       * calls to [ref], [Stdlib.ref], [Hashtbl.create], [Atomic.make],
         [Array.make], [Array.init], [Array.of_list], [Array.create_matrix],
         [Array.make_matrix], [Array.make_float],
         [Bytes.create], [Bytes.make], [Bytes.init], [Bytes.of_string];
       * array literals ([| ... |], Pexp_array).
   - Rejects anywhere in the file (inside function bodies too):
       * any identifier referencing a global [Defs.*_flag] or
         [Defs.{save_solver_flags,restore_solver_flags,clear_solver_flags,
         clear_abduction_flags}], qualified or unqualified.
   - Deliberately permits:
       * per-call [Hashtbl.create] and local [ref] allocated inside function
         bodies (such as [Quantifier.create]);
       * [mutable] fields in record type declarations;
       * does not perform interprocedural effect analysis on arbitrary helper
         functions. *)
open Asttypes
open Longident
open Parsetree

let forbidden_alloc_paths = [
  "ref";
  "Stdlib.ref";
  "Hashtbl.create";
  "Atomic.make";
  "Array.make";
  "Array.init";
  "Array.of_list";
  "Array.create_matrix";
  "Array.make_matrix";
  "Array.make_float";
  "Bytes.create";
  "Bytes.make";
  "Bytes.init";
  "Bytes.of_string";
]

let forbidden_flag_names = [
  "deadcode_flag";
  "term_abd_timeout_flag";
  "term_abd_fail_flag";
  "num_abd_timeout_flag";
  "num_abd_candidates_flag";
  "num_abd_fail_flag";
  "order_abd_timeout_flag";
  "order_abd_fail_flag";
  "iter_timeout_flag";
  "unfinished_postcond_flag";
  "save_solver_flags";
  "restore_solver_flags";
  "clear_solver_flags";
  "clear_abduction_flags";
]

let rec longident_to_string = function
  | Lident s -> s
  | Ldot (l, s) -> longident_to_string l.txt ^ "." ^ s.txt
  | Lapply (l1, l2) ->
    longident_to_string l1.txt ^ "(" ^ longident_to_string l2.txt ^ ")"

let last_ident = function
  | Lident s -> Some s
  | Ldot (_, s) -> Some s.txt
  | Lapply _ -> None

let format_loc { Location.loc_start = pos; _ } =
  Printf.sprintf "%s:%d:%d" pos.pos_fname pos.pos_lnum
    (pos.pos_cnum - pos.pos_bol)

let check_ast ast =
  let errors = ref [] in
  let report loc msg =
    errors := Printf.sprintf "%s: %s" (format_loc loc) msg :: !errors in
  (* Pass 1: forbid Defs global flag references anywhere in the file. *)
  let flag_iter = {
    Ast_iterator.default_iterator with
    expr = (fun self expr ->
        (match expr.pexp_desc with
         | Pexp_ident { txt; loc } ->
           (match last_ident txt with
            | Some name when List.mem name forbidden_flag_names ->
              report loc
                (Printf.sprintf "forbidden global solver-flag reference %S"
                   (longident_to_string txt))
            | _ -> ())
         | _ -> ());
        Ast_iterator.default_iterator.expr self expr);
  } in
  flag_iter.structure flag_iter ast;
  (* Pass 2: forbid top-level mutable allocations in structure-item expressions
     (including inside nested modules and functor bodies, stopping at function
     abstractions). *)
  let rec check_top_expr expr =
    match expr.pexp_desc with
    | Pexp_function _ -> ()
    | Pexp_array _ ->
      report expr.pexp_loc "forbidden top-level array literal"
    | Pexp_ident { txt; loc } ->
      let path = longident_to_string txt in
      if List.mem path forbidden_alloc_paths then
        report loc
          (Printf.sprintf "forbidden top-level mutable allocation %S" path)
    | Pexp_apply (fn, args) ->
      check_top_expr fn;
      List.iter (fun (_, a) -> check_top_expr a) args
    | Pexp_let (_, bindings, body) ->
      List.iter (fun vb -> check_top_expr vb.pvb_expr) bindings;
      check_top_expr body
    | Pexp_tuple es -> List.iter (fun (_, e) -> check_top_expr e) es
    | Pexp_sequence (e1, e2) -> check_top_expr e1; check_top_expr e2
    | Pexp_construct (_, Some e)
    | Pexp_variant (_, Some e)
    | Pexp_field (e, _)
    | Pexp_constraint (e, _)
    | Pexp_coerce (e, _, _)
    | Pexp_lazy e
    | Pexp_assert e ->
      check_top_expr e
    | Pexp_struct_item (si, e) ->
      check_structure [si];
      check_top_expr e
    | Pexp_record (fields, base) ->
      List.iter (fun (_, e) -> check_top_expr e) fields;
      Option.iter check_top_expr base
    | Pexp_ifthenelse (e1, e2, e3) ->
      check_top_expr e1;
      check_top_expr e2;
      Option.iter check_top_expr e3
    | Pexp_match (e, cases) | Pexp_try (e, cases) ->
      check_top_expr e;
      List.iter (fun c ->
          Option.iter check_top_expr c.pc_guard;
          check_top_expr c.pc_rhs) cases
    | Pexp_pack (me, _) ->
      check_module_expr me
    | Pexp_setfield _ | Pexp_setinstvar _ | Pexp_for _ | Pexp_while _ ->
      report expr.pexp_loc "forbidden top-level imperative construct"
    | _ -> ()
  and check_module_expr me =
    match me.pmod_desc with
    | Pmod_structure items -> check_structure items
    | Pmod_functor (_, body) -> check_module_expr body
    | Pmod_constraint (inner, _) -> check_module_expr inner
    | Pmod_apply (m1, m2) -> check_module_expr m1; check_module_expr m2
    | Pmod_apply_unit m -> check_module_expr m
    | Pmod_unpack e -> check_top_expr e
    | Pmod_ident _ | Pmod_extension _ -> ()
  and check_structure items =
    List.iter (fun item ->
        match item.pstr_desc with
        | Pstr_value (_, bindings) ->
          List.iter (fun vb -> check_top_expr vb.pvb_expr) bindings
        | Pstr_eval (e, _) -> check_top_expr e
        | Pstr_module mb -> check_module_expr mb.pmb_expr
        | Pstr_recmodule mbs ->
          List.iter (fun mb -> check_module_expr mb.pmb_expr) mbs
        | Pstr_include incl -> check_module_expr incl.pincl_mod
        | Pstr_open od -> check_module_expr od.popen_expr
        | _ -> ()) items in
  check_structure ast;
  List.rev !errors

let parse_string ~name code =
  let lexbuf = Lexing.from_string code in
  Location.init lexbuf name;
  Parse.implementation lexbuf

let check_file path =
  In_channel.with_open_text path (fun input ->
      let lexbuf = Lexing.from_channel input in
      Location.init lexbuf path;
      check_ast (Parse.implementation lexbuf))

let run_self_tests () =
  let must_reject label code =
    match check_ast (parse_string ~name:label code) with
    | [] ->
      Printf.eprintf "CheckSearchPurity self-test failed: accepted %s\n" label;
      exit 1
    | _ :: _ -> () in
  let must_accept label code =
    match check_ast (parse_string ~name:label code) with
    | [] -> ()
    | errs ->
      Printf.eprintf "CheckSearchPurity self-test failed: rejected %s:\n%s\n"
        label (String.concat "\n" errs);
      exit 1 in
  must_reject "top-level ref" "let x = ref 0";
  must_reject "functor-body ref" "module F (X : sig end) = struct let r = ref false end";
  must_reject "top-level array literal" "let a = [| 1; 2 |]";
  must_reject "top-level Hashtbl.create" "let h = Hashtbl.create 4";
  must_reject "included struct ref" "include struct let cache = ref [] end";
  must_reject "opened struct ref" "open struct let cache = ref [] end";
  must_reject "global Defs flag read" "let f () = !Defs.deadcode_flag";
  must_reject "global Defs save_solver_flags" "let f () = Defs.save_solver_flags ()";
  must_accept "function-local Hashtbl.create"
    "let make () = let h = Hashtbl.create 8 in h";
  must_accept "per-solve mutable record type"
    "type t = { mutable count : int }\nlet make () = { count = 0 }"

let () =
  run_self_tests ();
  let files = List.tl (Array.to_list Sys.argv) in
  if files = [] then (
    Printf.eprintf "CheckSearchPurity: expected at least one .ml file\n";
    exit 1);
  let failures = ref 0 in
  List.iter (fun path ->
      List.iter (fun err ->
          incr failures;
          Printf.eprintf "%s\n" err) (check_file path)) files;
  if !failures <> 0 then exit 1
