(* Static purity check for [invargent_search] (src/search/*.ml) and the
   stateless shared sort kernels ([OrderLogic], [LatticeLogic], [NumLogic],
   [NumLinear], [NumQuery]).

   Scope and boundary (closed, syntactic parsetree check):
   - Reads every [.ml] file passed on the command line (src/search/*.ml and
     the stateless shared sort kernels).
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
         clear_abduction_flags,clear_num_abd_flags}], qualified or unqualified;
       * any path that names the module [Trace] (#349: the search reports
         trace events through observers in [Settings.t]): value, constructor,
         field, type and class paths qualified by it, module expressions and
         module types naming it (aliases, [include], functor arguments),
         [with] constraints on either side, [module M := Trace], package
         types and their constraints, rebound exception constructors, class
         expressions and class types, and [open Trace], [let open Trace in]
         and [Trace.( ... )].
   - Deliberately permits:
       * per-call [Hashtbl.create] and local [ref] allocated inside function
         bodies (such as [Quantifier.create]);
       * [mutable] fields in record type declarations;
       * does not perform interprocedural effect analysis on arbitrary helper
         functions;
       * does not resolve names: [Trace] now also lives in [invargent_infer]
         outside [invargent_shared], so Dune enforces its absence from
         [invargent_search] at compile time as well. *)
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
  "unmet_postcond_flag";
  "save_solver_flags";
  "restore_solver_flags";
  "clear_solver_flags";
  "clear_abduction_flags";
  "clear_num_abd_flags";
]

let forbidden_modules = [ "Trace" ]

let rec longident_to_string = function
  | Lident s -> s
  | Ldot (l, s) -> longident_to_string l.txt ^ "." ^ s.txt
  | Lapply (l1, l2) ->
    longident_to_string l1.txt ^ "(" ^ longident_to_string l2.txt ^ ")"

let last_ident = function
  | Lident s -> Some s
  | Ldot (_, s) -> Some s.txt
  | Lapply _ -> None

(* Every component of a module path. *)
let rec module_path_names = function
  | Lident s -> [s]
  | Ldot (l, s) -> module_path_names l.txt @ [s.txt]
  | Lapply (l1, l2) -> module_path_names l1.txt @ module_path_names l2.txt

(* The modules qualifying a value, constructor, field, type or class path. *)
let qualifier_names = function
  | Lident _ -> []
  | Ldot (l, _) -> module_path_names l.txt
  | Lapply _ as l -> module_path_names l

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
  (* Pass 3: forbid any path that names a forbidden module, anywhere in the
     file. *)
  let check_names names { txt; loc } =
    match List.find_opt (fun m -> List.mem m forbidden_modules) names with
    | Some m ->
      report loc
        (Printf.sprintf "forbidden reference %S to module %s"
           (longident_to_string txt) m)
    | None -> () in
  let qualified lid = check_names (qualifier_names lid.txt) lid in
  let module_path lid = check_names (module_path_names lid.txt) lid in
  let dflt = Ast_iterator.default_iterator in
  let module_iter = {
    dflt with
    expr = (fun self expr ->
        (match expr.pexp_desc with
         | Pexp_ident lid | Pexp_construct (lid, _) | Pexp_field (_, lid)
         | Pexp_setfield (_, lid, _) | Pexp_new lid ->
           qualified lid
         | Pexp_record (fields, _) -> List.iter (fun (lid, _) -> qualified lid) fields
         | _ -> ());
        dflt.expr self expr);
    pat = (fun self pat ->
        (match pat.ppat_desc with
         | Ppat_construct (lid, _) | Ppat_type lid -> qualified lid
         | Ppat_record (fields, _) -> List.iter (fun (lid, _) -> qualified lid) fields
         | Ppat_open (lid, _) -> module_path lid
         | _ -> ());
        dflt.pat self pat);
    typ = (fun self typ ->
        (match typ.ptyp_desc with
         | Ptyp_constr (lid, _) | Ptyp_class (lid, _) -> qualified lid
         | Ptyp_open (lid, _) -> module_path lid
         | _ -> ());
        dflt.typ self typ);
    type_extension = (fun self ext ->
        qualified ext.ptyext_path;
        dflt.type_extension self ext);
    module_expr = (fun self me ->
        (match me.pmod_desc with Pmod_ident lid -> module_path lid | _ -> ());
        dflt.module_expr self me);
    module_type = (fun self mt ->
        (match mt.pmty_desc with
         | Pmty_ident lid -> qualified lid
         | Pmty_alias lid -> module_path lid
         | _ -> ());
        dflt.module_type self mt);
    open_description = (fun self od ->
        module_path od.popen_expr;
        dflt.open_description self od);
    with_constraint = (fun self wc ->
        (match wc with
         | Pwith_type (lid, _) | Pwith_typesubst (lid, _)
         | Pwith_modtype (lid, _) | Pwith_modtypesubst (lid, _) -> qualified lid
         | Pwith_module (l1, l2) | Pwith_modsubst (l1, l2) ->
           module_path l1; module_path l2);
        dflt.with_constraint self wc);
    module_substitution = (fun self ms ->
        module_path ms.pms_manifest;
        dflt.module_substitution self ms);
    package_type = (fun self pt ->
        qualified pt.ppt_path;
        List.iter (fun (lid, _) -> qualified lid) pt.ppt_constraints;
        dflt.package_type self pt);
    extension_constructor = (fun self ec ->
        (match ec.pext_kind with Pext_rebind lid -> qualified lid | Pext_decl _ -> ());
        dflt.extension_constructor self ec);
    class_expr = (fun self ce ->
        (match ce.pcl_desc with Pcl_constr (lid, _) -> qualified lid | _ -> ());
        dflt.class_expr self ce);
    class_type = (fun self ct ->
        (match ct.pcty_desc with Pcty_constr (lid, _) -> qualified lid | _ -> ());
        dflt.class_type self ct);
  } in
  module_iter.structure module_iter ast;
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
  must_reject "global Defs clear_num_abd_flags" "let f () = Defs.clear_num_abd_flags ()";
  must_reject "Trace call" "let f () = Trace.solve_begin ()";
  must_reject "Trace constructor" "let k = Trace.Pre";
  must_reject "Trace type" "let f (k : Trace.answer_kind) = k";
  must_reject "Trace pattern" "let f = function Trace.Pre -> 0 | _ -> 1";
  must_reject "open Trace" "open Trace\nlet f () = solve_begin ()";
  must_reject "let open Trace" "let f () = let open Trace in solve_begin ()";
  must_reject "Trace local open" "let f () = Trace.(solve_begin ())";
  must_reject "Trace pattern local open" "let f = function Trace.(Pre) -> 0 | _ -> 1";
  must_reject "Trace type local open" "let f (k : Trace.(answer_kind)) = k";
  must_reject "Trace module alias" "module T = Trace";
  must_reject "Trace module type" "module type S = module type of Trace";
  must_reject "Trace on the right of with module"
    "module type S = sig module Log : sig end end with module Log = Trace";
  must_reject "Trace on the left of with type"
    "module type T = sig module Trace : sig type t end end\n\
     module type S = T with type Trace.t = int";
  must_reject "Trace in a module substitution"
    "module type S = sig module Log := Trace end";
  must_reject "Trace package type" "type packed = (module Trace.S)";
  must_reject "Trace in a package constraint"
    "module type S = sig type t end\ntype packed = (module S with type Trace.t = int)";
  must_reject "Trace exception rebind" "exception Stop = Trace.Stop";
  must_reject "Trace class expression" "class c = Trace.c";
  must_reject "Trace class type" "class type c = Trace.c";
  must_accept "Settings observer call"
    "let f (s : Settings.t) = s.on_solve_begin (); s.on_pass ~pass_count:0 ~restart:false ~retry:false ~supplier:false 0";
  must_accept "trace as a value name" "let trace = Settings.default.answers_traced ()";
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
