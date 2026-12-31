let assert_subst_equiv msg input sb residual =
  let open NumLogic in
  let output = sort_of_subst sb @ residual in
  OUnit.assert_bool (msg ^ ": output implies input")
    (implies_cnj (satisfiable_exn output) input);
  OUnit.assert_bool (msg ^ ": input implies output")
    (implies_cnj (satisfiable_exn input) output)

(* The constraint that the overflow names is not compared: its location
   depends on how the test built its input. *)
let assert_overflow f =
  match f () with
  | exception NumDefs.Coefficient_overflow _ -> ()
  | _ -> OUnit.assert_failure "expected NumDefs.Coefficient_overflow"

let fixture_dir dir probe =
  let local = Filename.concat "." dir in
  if Sys.file_exists (Filename.concat local probe) then local
  else Filename.concat ".." dir

let fixture_path ?(check_file=false) dir name =
  let probe = if check_file then name ^ ".gadt" else "" in
  Filename.concat (fixture_dir dir probe) name

let example_path = fixture_path ~check_file:true "examples"

(** Replaces every occurrence of [sub] in [text], failing if there is none.
    Use this for fixture edits so a stale fragment does not pass silently. *)
let replace_all text ~sub ~by =
  let n = String.length text and m = String.length sub in
  if m = 0 then invalid_arg "TestFixtures.replace_all: empty pattern";
  let buf = Buffer.create n in
  let rec go i found =
    if i + m > n then (
      Buffer.add_string buf (String.sub text i (n - i));
      if not found then failwith ("no " ^ sub))
    else if String.sub text i m = sub then (Buffer.add_string buf by; go (i + m) true)
    else (Buffer.add_char buf text.[i]; go (i + 1) found) in
  go 0 false;
  Buffer.contents buf

(* The checker keeps both calls in the fixture test. Inference uses one call
   for the triangle and singleton domains. *)
module Review43 = struct
  type variants = {
    b : string;
    b_const_succ : string;
    b_captured : string;
    neg1 : string;
    stage1 : string;
    shifted : string;
    min_tri_c : string;
    min_tri_b : string;
    min_single_c : string;
    min_single_b : string;
  }

  let lower = replace_all ~sub:"∃l[l≤1" ~by:"∃l[0≤l ∧ l≤1"

  let variants ~minimal base =
    let b = lower base in
    let b_const_succ = replace_all ~sub:"r -> next x r" ~by:"_ -> x" b in
    let b_captured = replace_all ~sub:"∃l[0≤l" ~by:"∃l[l=i ∧ 0≤l" b in
    let neg1 = replace_all ~sub:"∃l[l≤1" ~by:"∃l[(-1)≤l ∧ l≤1" base in
    let stage1 = replace_all ~sub:"≤0]. Integer l"
        ~by:"≤0 ∧ min(x + -l + -1,1 + -x)≤0]. Integer l" neg1 in
    let shifted = base
      |> replace_all ~sub:"Integer (2 j + -i)" ~by:"Integer (2 j + -i + 1)"
      |> replace_all ~sub:"2*r-x" ~by:"2*r-x+1" in
    let tri_base =
      replace_all
        ~sub:"0≤i ∧ i≤1 ∧ 0≤x ∧ x≤1 ∧ min(i+x + -1,2 + -i + -x)≤0"
        ~by:"0≤i ∧ i≤1 ∧ 0≤x ∧ x≤1 ∧ i+x≤1" minimal in
    let min_tri_c = replace_all ~sub:"l≤1 ∧ min(x+l + -1,1 + -x)≤0" ~by:"x+l≤1" tri_base in
    let min_tri_b = replace_all ~sub:"l≤1 ∧ min(x+l + -1,1 + -x)≤0" ~by:"0≤l ∧ x+l≤1" tri_base in
    let single_base =
      replace_all
        ~sub:"0≤i ∧ i≤1 ∧ 0≤x ∧ x≤1 ∧ min(i+x + -1,2 + -i + -x)≤0"
        ~by:"0≤i ∧ i≤1 ∧ x=i" minimal in
    let min_single_c = replace_all ~sub:"l≤1 ∧ min(x+l + -1,1 + -x)≤0" ~by:"l≤x" single_base in
    let min_single_b = replace_all ~sub:"l≤1 ∧ min(x+l + -1,1 + -x)≤0" ~by:"0≤l ∧ l≤x" single_base in
    {b; b_const_succ; b_captured; neg1; stage1; shifted;
     min_tri_c; min_tri_b; min_single_c; min_single_b}
end

(** Replaces every occurrence of [sub] in [s], allowing [sub] to be absent.
    Use this for normalizing output; fixture edits must use {!replace_all}. *)
let substitute_all ~sub ~by s =
  let n = String.length sub in
  let buf = Buffer.create (String.length s) in
  let rec go i =
    if i > String.length s - n then Buffer.add_string buf (String.sub s i (String.length s - i))
    else if String.sub s i n = sub then (Buffer.add_string buf by; go (i + n))
    else (Buffer.add_char buf s.[i]; go (i + 1)) in
  if n = 0 then s else (go 0; Buffer.contents buf)

(** Runs [f ()] under [Strategy.without []] (clearing and restoring the
    reached-strategy log while preserving any enclosing disabled set) and
    returns its result together with the strategies reached during [f ()]. *)
let reached_during f =
  Strategy.without [] (fun () ->
      let res = f () in
      res, Strategy.reached ())

(** Build source-text binders and product
    [(p1_0 + ... + p1_{n-1}) * (p2_0 + ... + p2_{n-1})], returning
    [(vs1, vs2, binders, product)]. *)
let make_prod_source p1 p2 n =
  let vs1 = List.init n (Printf.sprintf "%s%d" p1)
  and vs2 = List.init n (Printf.sprintf "%s%d" p2) in
  vs1, vs2,
  String.concat ", " (vs1 @ vs2),
  Printf.sprintf "(%s) * (%s)" (String.concat " + " vs1) (String.concat " + " vs2)

(** An identity function whose written guard equates a 65 × 65 product of
    sums with zero (#873). *)
module Oversized_guard = struct
  (** The first factor's variables, the binders and the product. *)
  let ns, vars, prod =
    let ns, _, vars, prod = make_prod_source "n" "m" 65 in
    ns, vars, prod

  let guard = "[0 = " ^ prod ^ "]"

  (** The source with precondition [pre] and result [Integer result]. *)
  let identity pre result = Printf.sprintf
      "let rec large_guard : ∀%s%s. Integer (%s) → Integer %d = fun v -> v"
      vars pre prod result
end

(** Build an integer product AST
    [(p1_0 + ... + p1_{n-1}) * (p2_0 + ... + p2_{n-1})], returning
    [(vs1, vs2, term)]. *)
let make_int_prod_term p1 p2 n =
  let open Defs in
  let vs1 = List.init n (fun i -> VNam (Int_sort, Printf.sprintf "%s%d" p1 i))
  and vs2 = List.init n (fun j -> VNam (Int_sort, Printf.sprintf "%s%d" p2 j)) in
  vs1, vs2,
  NumDefs.Mul [
    NumDefs.Add (List.map (fun v -> NumDefs.Lin (1, 1, v)) vs1);
    NumDefs.Add (List.map (fun v -> NumDefs.Lin (1, 1, v)) vs2);
  ]

(** Each 46 × 46 index fits by itself. Comparing the two disjoint products
    exceeds the 4,096-monomial cap. *)
let oversized_invariant_pair lc2 =
  let open Defs in
  let open Terms in
  let inv_vs1a, inv_vs1b, inv_p1 = make_int_prod_term "n" "m" 46 in
  let inv_vs2a, inv_vs2b, inv_p2 = make_int_prod_term "k" "l" 46 in
  let pair_cns = CNam "Pair" in
  [
    ITypConstr (None, pair_cns, [Int_sort; Int_sort], None, dummy_loc);
    (* The impossible premise clears the single-index bounds so invariant
       derivation reaches the comparison of the two products. *)
    IValConstr (None, CNam "MkPair", inv_vs1a @ inv_vs1b @ inv_vs2a @ inv_vs2b,
                [A (Num_atom (NumDefs.Leq (NumDefs.Cst (1, 1), NumDefs.Cst (0, 1), lc2)))],
                [], pair_cns,
                [Alien (Num_term inv_p1); Alien (Num_term inv_p2)],
                Written, lc2);
  ]

let fixture_loc line =
  let pos col = {Lexing.dummy_pos with pos_lnum = line; pos_bol = 0; pos_cnum = col} in
  Defs.make_loc (pos 9) (pos 10)

let duplicate_k =
  "Cannot declare constructor K: K is already declared at line 2, characters 9-10"

let duplicate_program =
  let open Terms in
  let k line = ValConstr (None, CNam "K", [], [], [], CNam "T", [], fixture_loc line) in
  [TypConstr (None, CNam "T", [], None, Defs.dummy_loc); k 2; k 4]

let assert_duplicate_program run =
  match run () with
  | _ -> OUnit.assert_failure "accepted the second declaration of K"
  | exception Defs.Report_toplevel (msg, Some loc) ->
    OUnit.assert_equal ~printer:Fun.id duplicate_k msg;
    OUnit.assert_equal (fixture_loc 4) loc

let assert_decl_refused ~kind ~builtin_detail ?(parse=Parser.program)
    ?(column=9) ?(first_column=9) ?first ~line name source =
  Terms.reset_state ();
  let detail = match first with
    | None -> builtin_detail
    | Some n ->
      Printf.sprintf "is already declared at line %d, characters %d-%d"
        n first_column (first_column + String.length name) in
  let expected = Printf.sprintf "Cannot declare %s %s: %s %s" kind name name detail in
  match parse Lexer.token (Lexing.from_string source) with
  | _ -> OUnit.assert_failure (Printf.sprintf "accepted declaration of %s %s in %s" kind name source)
  | exception Defs.Report_toplevel (msg, Some loc) ->
    OUnit.assert_equal ~msg:source ~printer:Fun.id expected msg;
    let check p col =
      OUnit.assert_equal ~msg:source ~printer:string_of_int line p.Lexing.pos_lnum;
      OUnit.assert_equal ~msg:source ~printer:string_of_int col (p.pos_cnum - p.pos_bol) in
    check loc.beg_pos column;
    check loc.end_pos (column + String.length name)

let assert_constructor_refused ?parse ?column ?first_column ?first ~line name source =
  assert_decl_refused ~kind:"constructor"
    ~builtin_detail:"is a constructor of the built-in Bool"
    ?parse ?column ?first_column ?first ~line name source

let duplicate_a =
  "Cannot declare type A: A is already declared at line 2, characters 9-10"

let duplicate_type_program =
  let open Terms in
  let a line = TypConstr (None, CNam "A", [], None, fixture_loc line) in
  [a 2; a 4]

let builtin_bool_program =
  let open Terms in
  [TypConstr (None, CNam "Bool", [], None, fixture_loc 2)]

let assert_builtin_result_refused run =
  let open Terms in
  let loc = fixture_loc 2 in
  CNames.iter (fun parent ->
      let item = ValConstr (None, CNam "K", [], [], [], parent, [], loc) in
      match run [item] with
      | _ -> OUnit.assert_failure ("accepted constructor of " ^ cns_str parent)
      | exception Defs.Report_toplevel (msg, Some at) ->
        OUnit.assert_equal ~printer:Fun.id
          ("Cannot declare constructor K: " ^ cns_str parent ^ " is a built-in type") msg;
        OUnit.assert_equal loc at) init_types

let external_array_program =
  let open Terms in
  [PrimTyp (None, CNam "Array", [Defs.Type_sort], "'a array", fixture_loc 2)]

let assert_duplicate_type_program run =
  match run () with
  | _ -> OUnit.assert_failure "accepted the second declaration of type A"
  | exception Defs.Report_toplevel (msg, Some loc) ->
    OUnit.assert_equal ~printer:Fun.id duplicate_a msg;
    OUnit.assert_equal (fixture_loc 4) loc

let assert_builtin_type_program name run =
  let expected = Printf.sprintf "Cannot declare type %s: %s is a built-in type" name name in
  match run () with
  | _ -> OUnit.assert_failure ("accepted declaration of built-in type " ^ name)
  | exception Defs.Report_toplevel (msg, Some loc) ->
    OUnit.assert_equal ~printer:Fun.id expected msg;
    OUnit.assert_equal (fixture_loc 2) loc

let assert_type_refused ?parse ?column ?first_column ?first ~line name source =
  assert_decl_refused ~kind:"type" ~builtin_detail:"is a built-in type"
    ?parse ?column ?first_column ?first ~line name source
